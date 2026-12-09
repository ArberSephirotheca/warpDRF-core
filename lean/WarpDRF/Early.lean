import WarpDRF.Barriers

/-
Early visibility. No Rocq counterpart.

`Agree` has a target on which a write is visible to every thread at once,
`Delayed` one on which it stays pending until its thread takes part in a
primitive that orders memory. A device may do anything in between. Here a
pending write may become visible at any moment: a step of the machine moves
one pending write to the memory every thread reads. It may move a write
when no older pending write is to the same location, so the writes to one
location reach memory in the order in which they were made; writes to
different locations may overtake each other.

With no such step the machine is the one of `Delayed`; with one right after
every write it is the one of `Agree` (`delayed_early`, `immediate_early`).
It also has executions that neither has: a thread may see the second of two
writes of another thread and miss the first (`EarlyTests`).

The guarantee holds for it as it does for the two: a pending write is still
one that no other thread may touch, by the reference's memory DRF, so
making it visible changes nothing that a thread can read (`early_agreement`
for one warp). The same step is added to the target with asynchronous
copies (`async_early_agreement_from`), to the device with levels
(`native_early_guarantee`) and to the device with the barrier of PTX
(`ptx_early_guarantee`); there a write held by a copy in flight may become
visible before its thread waits for the copy.
-/

namespace WarpDRF

open Mode Code

/-! The step. -/

/-- The `k`-th pending write, counted from the newest, becomes visible to
every thread, if no older pending write is to its location. -/
def early (k : Nat) (d : DState) : Option DState :=
  match d.pending[k]? with
  | some w =>
      if (d.pending.drop (k + 1)).all (fun w' => w'.location != w.location) then
        some ⟨d.dcodes, Mem.add w.location w.contents d.committed, d.pending.eraseIdx k⟩
      else none
  | none => none

theorem early_view {k : Nat} {d d' : DState} (h : early k d = some d') :
    ∃ w, d.pending[k]? = some w ∧
      (∀ w', w' ∈ d.pending.drop (k + 1) → w'.location ≠ w.location) ∧
      d' = ⟨d.dcodes, Mem.add w.location w.contents d.committed, d.pending.eraseIdx k⟩ := by
  unfold early at h
  cases hw : d.pending[k]? with
  | none => simp [hw] at h
  | some w =>
      simp only [hw] at h
      by_cases hall : (d.pending.drop (k + 1)).all (fun w' => w'.location != w.location) = true
      · rw [if_pos hall] at h
        refine ⟨w, rfl, ?_, (Option.some.inj h).symm⟩
        intro w' hin
        have := List.all_eq_true.mp hall w' hin
        simpa using this
      · rw [if_neg hall] at h
        cases h

theorem early_build {k : Nat} {d : DState} {w : PendingWrite} (hw : d.pending[k]? = some w)
    (hold : ∀ w', w' ∈ d.pending.drop (k + 1) → w'.location ≠ w.location) :
    early k d =
      some ⟨d.dcodes, Mem.add w.location w.contents d.committed, d.pending.eraseIdx k⟩ := by
  unfold early
  simp only [hw]
  rw [if_pos]
  apply List.all_eq_true.mpr
  intro w' hin
  simpa using hold w' hin

/-- Publishing all pending writes gives the same memory whether or not one
of them, with no older write to its location, was moved to memory first. -/
theorem load_publish_erase (input : Nat → Nat) : ∀ (writes : List PendingWrite) (k : Nat)
    (w : PendingWrite) (m : Mem) (a : Nat), writes[k]? = some w →
    (∀ w', w' ∈ writes.drop (k + 1) → w'.location ≠ w.location) →
    load input (publish (writes.eraseIdx k) (Mem.add w.location w.contents m)) a =
      load input (publish writes m) a := by
  intro writes
  induction writes with
  | nil => intro k w m a hw; simp at hw
  | cons x rest ih =>
      intro k w m a hw hold
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hw
          subst hw
          simp only [List.eraseIdx_cons_zero, publish, load_add]
          have hold' : ∀ w', w' ∈ rest → w'.location ≠ x.location := by
            intro w' hin
            exact hold w' (by simpa using hin)
          by_cases hloc : x.location = a
          · subst hloc
            rw [if_pos rfl, load_publish_untouched input rest _ _ hold', load_add, if_pos rfl]
          · rw [if_neg hloc]
            exact load_publish_equiv input rest (by rw [load_add, if_neg hloc])
      | succ j =>
          simp only [List.getElem?_cons_succ] at hw
          simp only [List.eraseIdx_cons_succ, publish, load_add]
          rw [ih j w m a hw (fun w' hin => hold w' (by simpa using hin))]

theorem early_codes {k : Nat} {d d' : DState} (h : early k d = some d') :
    d'.dcodes = d.dcodes := by
  obtain ⟨w, _, _, rfl⟩ := early_view h
  rfl

theorem early_logical (input : Nat → Nat) {k : Nat} {d d' : DState} (h : early k d = some d')
    (a : Nat) : load input (logical d') a = load input (logical d) a := by
  obtain ⟨w, hw, hold, rfl⟩ := early_view h
  exact load_publish_erase input d.pending k w d.committed a hw hold

theorem early_pending {k : Nat} {d d' : DState} (h : early k d = some d') :
    d'.pending.Sublist d.pending := by
  obtain ⟨w, _, _, rfl⟩ := early_view h
  exact List.eraseIdx_sublist _ _

/-! One warp. -/

inductive EAction where
  | Step (a : Action)
  | Publish (k : Nat)

def eadvance (input : Nat → Nat) (a : EAction) (d : DState) : Option (Option Event × DState) :=
  match a with
  | EAction.Step a => dadvance input a d
  | EAction.Publish k => (early k d).map (fun d' => (none, d'))

inductive eexecution (input : Nat → Nat) : DState → List Event → DState → Prop where
  | eexecution_refl : ∀ d, eexecution input d [] d
  | eexecution_step : ∀ a d e d' trace last,
      eadvance input a d = some (e, d') →
      eexecution input d' trace last →
      eexecution input d (emit_event e trace) last

/-- A completed run; the observed final memory has every write published. -/
def early_completed (input : Nat → Nat) (programs : List Code) (trace : List Event)
    (last : State) : Prop :=
  ∃ d, eexecution input (dinitial programs) trace d ∧
    last = ⟨logical d, d.dcodes⟩ ∧ finished last

/-- Run a schedule; fails if an action is not enabled. -/
def erun (input : Nat → Nat) : List EAction → DState → Option (List Event × DState)
  | [], d => some ([], d)
  | a :: rest, d =>
      match eadvance input a d with
      | some (e, d') =>
          match erun input rest d' with
          | some (trace, last) => some (emit_event e trace, last)
          | none => none
      | none => none

theorem erun_sound {input : Nat → Nat} : ∀ (schedule : List EAction) {d : DState}
    {trace : List Event} {last : DState},
    erun input schedule d = some (trace, last) → eexecution input d trace last := by
  intro schedule
  induction schedule with
  | nil =>
      intro d trace last hrun
      simp only [erun, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact eexecution.eexecution_refl _
  | cons a rest ih =>
      intro d trace last hrun
      simp only [erun] at hrun
      cases hstep : eadvance input a d with
      | none => simp [hstep] at hrun
      | some r =>
          obtain ⟨e, d'⟩ := r
          cases hrest : erun input rest d' with
          | none => simp [hstep, hrest] at hrun
          | some r' =>
              obtain ⟨tail, final⟩ := r'
              simp only [hstep, hrest, Option.some.injEq, Prod.mk.injEq] at hrun
              obtain ⟨rfl, rfl⟩ := hrun
              exact eexecution.eexecution_step a d e d' tail _ hstep (ih hrest)

/-- A pending write that becomes visible leaves the state matched with the
same state of the reference. -/
theorem related_early {input : Nat → Nat} {history : List Event} {d d' : DState} {s : State}
    {k : Nat} (hrel : related input history d s) (h : early k d = some d') :
    related input history d' s := by
  obtain ⟨hcodes, hmem, hsupp, hdisj⟩ := hrel
  have hsub := (early_pending h).subset
  refine ⟨(early_codes h).trans hcodes, fun a => (early_logical input h a).trans (hmem a),
    fun w hw => hsupp w (hsub hw), fun w1 w2 h1 h2 => hdisj w1 w2 (hsub h1) (hsub h2)⟩

theorem early_simulation {input : Nat → Nat} {programs : List Code}
    {reference_trace : List Event} {reference_last : State}
    (href : execution input (initial programs) reference_trace reference_last)
    (hrefdone : finished reference_last) (hrefdrf : MemDRF reference_trace)
    {d : DState} {trace : List Event} {d_last : DState}
    (hexec : eexecution input d trace d_last) :
    ∀ history s,
      execution input (initial programs) history s → related input history d s →
      ∃ s_last, execution input s trace s_last ∧
        related input (history ++ trace) d_last s_last := by
  induction hexec with
  | eexecution_refl d =>
      intro history s _ hrel
      exact ⟨s, execution.execution_refl s, by rw [List.append_nil]; exact hrel⟩
  | eexecution_step a d e d' trace d_last hstep _ ih =>
      intro history s hsso hrel
      cases a with
      | Step a =>
          obtain ⟨s', hstep', hrel'⟩ := dstep_matches href hrefdone hrefdrf hsso hrel hstep
          have hsso' : execution input (initial programs) (history ++ emit_event e []) s' :=
            execution_append hsso
              (execution.execution_step a s e s' [] s' hstep' (execution.execution_refl s'))
          obtain ⟨s_last, hrest, hrel_last⟩ := ih _ s' hsso' hrel'
          refine ⟨s_last, execution.execution_step a s e s' trace s_last hstep' hrest, ?_⟩
          have happ : history ++ emit_event e trace = (history ++ emit_event e []) ++ trace := by
            cases e <;> simp [emit_event]
          rw [happ]
          exact hrel_last
      | Publish k =>
          simp only [eadvance] at hstep
          cases hk : early k d with
          | none => simp [hk] at hstep
          | some d1 =>
              simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
              obtain ⟨rfl, rfl⟩ := hstep
              exact ih history s hsso (related_early hrel hk)

/-- Reference memory DRF alone suffices, as for the two targets this one
lies between. -/
theorem early_agreement_from_drf {programs : List Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : State}
    (hrun : run fuel input programs = some (reference_trace, reference_last))
    (hdrf : MemDRF reference_trace) {trace : List Event} {last : State}
    (hcomp : early_completed input programs trace last) :
    same_observations input reference_trace reference_last trace last := by
  obtain ⟨d, hexec, rfl, hdone⟩ := hcomp
  obtain ⟨_, href, hrefdone⟩ := run_sound hrun
  have hrel0 : related input [] (dinitial programs) (initial programs) :=
    ⟨rfl, fun a => rfl, fun w hw => by simp [dinitial] at hw,
      fun w1 w2 hw1 => by simp [dinitial] at hw1⟩
  obtain ⟨s_last, hsso, hcodes, hmem, _⟩ :=
    early_simulation href hrefdone hdrf hexec [] (initial programs)
      (execution.execution_refl _) hrel0
  have hfin : finished s_last := by
    unfold finished at hdone ⊢
    rw [← hcodes]
    exact hdone
  obtain ⟨hgroups, hreads, hfinal⟩ := agreement_from_drf hrun hdrf hsso hfin
  exact ⟨hgroups, hreads, fun a => (hfinal a).trans (hmem a).symm⟩

/-- The target on which a write becomes visible at any moment meets
WarpDRF's guarantee. -/
theorem early_agreement (c : ParticipationConfig) : Guarantee c early_completed := by
  intro programs fuel input reference_trace reference_last hrun hcond trace last hcomp
  exact early_agreement_from_drf hrun hcond.1 hcomp

/-! The two targets it lies between. -/

/-- With no write made visible early, the machine is the one of `Delayed`. -/
theorem delayed_early {input : Nat → Nat} {d : DState} {trace : List Event} {last : DState}
    (h : dexecution input d trace last) : eexecution input d trace last := by
  induction h with
  | dexecution_refl d => exact eexecution.eexecution_refl d
  | dexecution_step a d e d' trace last hstep _ ih =>
      exact eexecution.eexecution_step (EAction.Step a) d e d' trace last hstep ih

theorem delayed_completed_early {input : Nat → Nat} {programs : List Code}
    {trace : List Event} {last : State} (h : delayed_completed input programs trace last) :
    early_completed input programs trace last := by
  obtain ⟨d, hexec, hlast, hdone⟩ := h
  exact ⟨d, delayed_early hexec, hlast, hdone⟩

/-- With every write made visible at once, the machine is the one with
immediate visibility. -/
theorem immediate_early {input : Nat → Nat} {s : State} {trace : List Event} {last : State}
    (h : execution input s trace last) :
    eexecution input ⟨s.threads, s.memory, []⟩ trace ⟨last.threads, last.memory, []⟩ := by
  induction h with
  | execution_refl s => exact eexecution.eexecution_refl _
  | execution_step a s e s' trace last hstep _ ih =>
      cases a with
      | Thread tid =>
          simp only [advance] at hstep
          cases hc : s.threads[tid]? with
          | none => simp [hc] at hstep
          | some c =>
              cases hs : step tid input s.memory c with
              | none => simp [hc, hs] at hstep
              | some r =>
                  obtain ⟨o, m', c'⟩ := r
                  simp only [hc, hs, Option.some.injEq, Prod.mk.injEq] at hstep
                  obtain ⟨rfl, rfl⟩ := hstep
                  have hm : m' = effect o s.memory := (step_replay c hs).1
                  have hd : dadvance input (Action.Thread tid) ⟨s.threads, s.memory, []⟩ =
                      some (o.map Event.Memory,
                        ⟨replace_thread tid c' s.threads, s.memory, buffer o tid []⟩) := by
                    simp [dadvance, view, publish, hc, hs]
                  match o, hm, hd, ih with
                  | none, hm, hd, ih =>
                      subst hm
                      exact eexecution.eexecution_step (EAction.Step (Action.Thread tid)) _ _ _ _ _
                        hd ih
                  | some ⟨⟨t, index, m_read⟩, v⟩, hm, hd, ih =>
                      subst hm
                      exact eexecution.eexecution_step (EAction.Step (Action.Thread tid)) _ _ _ _ _
                        hd ih
                  | some ⟨⟨t, index, m_write⟩, v⟩, hm, hd, ih =>
                      subst hm
                      refine eexecution.eexecution_step (EAction.Step (Action.Thread tid)) _ _ _ _ _
                        hd ?_
                      exact eexecution.eexecution_step (EAction.Publish 0) _ none _ _ _
                        (by simp [eadvance, early, buffer, effect]) ih
      | Release i =>
          simp only [advance] at hstep
          cases harr : arrived i s.threads with
          | nil => simp [harr] at hstep
          | cons t group =>
              cases hunk : unknown i s.threads with
              | cons u rest => simp [harr, hunk] at hstep
              | nil =>
                  simp only [harr, hunk, Option.some.injEq, Prod.mk.injEq] at hstep
                  obtain ⟨rfl, rfl⟩ := hstep
                  refine eexecution.eexecution_step (EAction.Step (Action.Release i)) _ _ _ _ _
                    ?_ ih
                  simp only [eadvance, dadvance, harr, hunk, drelease]
                  cases site_sync i.1 <;> simp [publish]

theorem sso_completed_early {input : Nat → Nat} {programs : List Code}
    {trace : List Event} {last : State} (h : sso_completed input programs trace last) :
    early_completed input programs trace last :=
  ⟨⟨last.threads, last.memory, []⟩, immediate_early h.1, rfl, h.2⟩

/-! Asynchronous copies, levels and the barrier of PTX. The three devices
have one kind of state, so the step is added to all of them at once. -/

/-- An action of a machine with early visibility: an action of the machine
it is added to, or a pending write that becomes visible. -/
inductive Early (A : Type) where
  | Step (a : A)
  | Publish (k : Nat)

def with_early {A : Type} (adv : A → ADState → Option (Option Event × ADState))
    (a : Early A) (st : ADState) : Option (Option Event × ADState) :=
  match a with
  | Early.Step a => adv a st
  | Early.Publish k => (early k st.d).map (fun d' => (none, ⟨d', st.flights⟩))

inductive early_execution {A : Type} (adv : A → ADState → Option (Option Event × ADState)) :
    ADState → List Event → ADState → Prop where
  | early_refl : ∀ s, early_execution adv s [] s
  | early_step : ∀ a s e s' trace last,
      with_early adv a s = some (e, s') →
      early_execution adv s' trace last →
      early_execution adv s (emit_event e trace) last

theorem with_early_publish {A : Type} {adv : A → ADState → Option (Option Event × ADState)}
    {k : Nat} {st : ADState} {e : Option Event} {st' : ADState}
    (h : with_early adv (Early.Publish k) st = some (e, st')) :
    e = none ∧ ∃ d', early k st.d = some d' ∧ st' = ⟨d', st.flights⟩ := by
  simp only [with_early] at h
  cases hk : early k st.d with
  | none => simp [hk] at h
  | some d1 =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, d1, rfl, h.2.symm⟩

/-- A machine whose steps are steps of another has its executions with
early visibility among the other's. -/
theorem early_execution_mono {A : Type}
    {adv adv' : A → ADState → Option (Option Event × ADState)}
    (hsub : ∀ a st e st', adv a st = some (e, st') → adv' a st = some (e, st'))
    {st : ADState} {trace : List Event} {last : ADState}
    (h : early_execution adv st trace last) : early_execution adv' st trace last := by
  induction h with
  | early_refl s => exact early_execution.early_refl s
  | early_step a s e s' trace last hstep _ ih =>
      refine early_execution.early_step a s e s' trace last ?_ ih
      cases a with
      | Step a => exact hsub a s e s' hstep
      | Publish k => exact hstep

/-! Asynchronous copies. -/

/-- A completed run of the target with copies and early visibility. -/
def async_early_completed (input : Nat → Nat) (programs : List Code) (trace : List Event)
    (last : State) : Prop :=
  ∃ st, early_execution (adadvance input) (adinitial programs) trace st ∧
    last = ⟨logical st.d, st.d.dcodes⟩ ∧ finished last ∧
    ∀ tid, tid < st.d.dcodes.length → st.flights tid = []

theorem adexecution_early {input : Nat → Nat} {st : ADState} {trace : List Event}
    {last : ADState} (h : adexecution input st trace last) :
    early_execution (adadvance input) st trace last := by
  induction h with
  | adexecution_refl s => exact early_execution.early_refl s
  | adexecution_step a s e s' trace last hstep _ ih =>
      exact early_execution.early_step (Early.Step a) s e s' trace last hstep ih

theorem async_completed_early {input : Nat → Nat} {programs : List Code}
    {trace : List Event} {last : State} (h : async_completed input programs trace last) :
    async_early_completed input programs trace last := by
  obtain ⟨st, hexec, hlast, hdone, hnof⟩ := h
  exact ⟨st, adexecution_early hexec, hlast, hdone, hnof⟩

/-- A pending write that becomes visible, also one held by a copy in
flight, leaves the state matched with the same state of the reference. -/
theorem arelated_early {input : Nat → Nat} {n : Nat} {history : List Event} {st : ADState}
    {s : AState} {k : Nat} {d' : DState} (hrel : arelated input n history st s)
    (h : early k st.d = some d') : arelated input n history ⟨d', st.flights⟩ s := by
  obtain ⟨hcodes, hflights, hlen, hmem, hheld, hpair, hland⟩ := hrel
  have hsub := early_pending h
  have hc := early_codes h
  refine ⟨hc.trans hcodes, hflights, by rw [hc]; exact hlen,
    fun a => (early_logical input h a).trans (hmem a), fun w hw => hheld w (hsub.subset hw),
    hpair.sublist hsub, fun w hw => hland w (hsub.subset hw)⟩

theorem async_early_simulation {input : Nat → Nat} {programs : List Code}
    {reference_trace : List Event} {reference_last : AState}
    (href : aexecution input (ainitial programs) reference_trace reference_last)
    (hrefdone : afinished reference_last) (hrefdrf : MemDRF reference_trace)
    {n : Nat} {st : ADState} {trace : List Event} {st_last : ADState}
    (hexec : early_execution (adadvance input) st trace st_last) :
    ∀ history s,
      aexecution input (ainitial programs) history s → arelated input n history st s →
      ∃ s_last, aexecution input s trace s_last ∧
        arelated input n (history ++ trace) st_last s_last := by
  induction hexec with
  | early_refl st =>
      intro history s _ hrel
      exact ⟨s, aexecution.aexecution_refl s, by rw [List.append_nil]; exact hrel⟩
  | early_step a st e st' trace st_last hstep _ ih =>
      intro history s hsso hrel
      cases a with
      | Step a =>
          obtain ⟨s', hstep', hrel'⟩ := adstep_matches href hrefdone hrefdrf hsso hrel hstep
          have hsso' : aexecution input (ainitial programs) (history ++ emit_event e []) s' :=
            aexecution_append hsso
              (aexecution.aexecution_step a s e s' [] s' hstep' (aexecution.aexecution_refl s'))
          obtain ⟨s_last, hrest, hrel_last⟩ := ih _ s' hsso' hrel'
          refine ⟨s_last, aexecution.aexecution_step a s e s' trace s_last hstep' hrest, ?_⟩
          have happ : history ++ emit_event e trace = (history ++ emit_event e []) ++ trace := by
            cases e <;> simp [emit_event]
          rw [happ]
          exact hrel_last
      | Publish k =>
          obtain ⟨rfl, d', hk, rfl⟩ := with_early_publish hstep
          exact ih history s hsso (arelated_early hrel hk)

/-- With copies that run at any time and writes that become visible at any
moment: the trace of a completed run is a reordering of the trace of any
completed execution of the reference that has no race, and the final
memories agree. -/
theorem async_early_reorders_from {programs : List Code} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : AState}
    (href : aexecution input (ainitial programs) reference_trace reference_last)
    (hrefdone : afinished reference_last) (hdrf : MemDRF reference_trace)
    {trace : List Event} {last : State}
    (hcomp : async_early_completed input programs trace last) :
    reorders reference_trace trace ∧
      ∀ a, load input reference_last.base.memory a = load input last.memory a := by
  obtain ⟨st, hdexec, rfl, hdone, hnof⟩ := hcomp
  have hrel0 : arelated input programs.length [] (adinitial programs) (ainitial programs) :=
    ⟨rfl, rfl, rfl, fun a => rfl, fun w hw => by simp [adinitial, dinitial] at hw,
      List.Pairwise.nil, fun w hw => by simp [adinitial, dinitial] at hw⟩
  obtain ⟨s_last, hsso, hcodes, hflights, hlen, hmem, _⟩ :=
    async_early_simulation href hrefdone hdrf hdexec [] (ainitial programs)
      (aexecution.aexecution_refl _) hrel0
  have hfin : afinished s_last := by
    constructor
    · have h1 : finished ⟨logical st.d, st.d.dcodes⟩ := hdone
      unfold finished at h1 ⊢
      rw [← hcodes]
      exact h1
    · intro tid hlt
      rw [← hflights]
      apply hnof
      rw [hcodes]
      exact hlt
  obtain ⟨hequiv, horder⟩ :=
    acompleted_agreement (awf_initial programs) hsso hfin href hrefdone hdrf
  refine ⟨horder, ?_⟩
  intro a
  exact (hequiv.1.2 a).trans (hmem a).symm

/-- So every completed run has the observations of that execution. -/
theorem async_early_agreement_from {programs : List Code} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : AState}
    (href : aexecution input (ainitial programs) reference_trace reference_last)
    (hrefdone : afinished reference_last) (hdrf : MemDRF reference_trace)
    {trace : List Event} {last : State}
    (hcomp : async_early_completed input programs trace last) :
    same_observations input reference_trace reference_last.base trace last := by
  obtain ⟨horder, hmem⟩ := async_early_reorders_from href hrefdone hdrf hcomp
  exact ⟨fun i => reorders_groups_at horder i, fun tid => reorders_read_history horder tid,
    hmem⟩

/-- The guarantee for asynchronous copies, with early visibility. -/
theorem async_early_agreement {programs : List Code} {fuel : Nat} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : AState}
    (hrun : arun fuel input programs = some (reference_trace, reference_last))
    (hdrf : MemDRF reference_trace) {trace : List Event} {last : State}
    (hcomp : async_early_completed input programs trace last) :
    same_observations input reference_trace reference_last.base trace last := by
  obtain ⟨_, href, hrefdone⟩ := arun_sound hrun
  exact async_early_agreement_from href hrefdone hdrf hcomp

/-! Levels. -/

/-- Relabelling the kernels does not touch memory or the pending writes. -/
theorem early_placed (g : Geometry) {k : Nat} {st : ADState} {d' : DState}
    (h : early k st.d = some d') :
    early k (adplaced g st).d = some (adplaced g ⟨d', st.flights⟩).d := by
  obtain ⟨w, hw, hold, rfl⟩ := early_view h
  exact early_build (d := (adplaced g st).d) hw hold

/-- A completed execution of the device with levels and early visibility. -/
def early_device_completed (g : Geometry) (L : Layout) (input : Nat → Nat) (c : Code)
    (trace : List Event) (last : State) : Prop :=
  ∃ st, early_execution (ndadvance g L input) (ndinitial g c) trace st ∧
    last = ⟨logical st.d, st.d.dcodes⟩ ∧ finished last ∧
    ∀ tid, tid < st.d.dcodes.length → st.flights tid = []

theorem early_device_embeds_from {g : Geometry} {L : Layout} {input : Nat → Nat}
    {st : ADState} {trace : List Event} {last : ADState}
    (hexec : early_execution (ndadvance g L input) st trace last)
    (hlen : st.d.dcodes.length = g.threads) :
    early_execution (adadvance input) (adplaced g st) trace (adplaced g last) ∧
      last.d.dcodes.length = g.threads := by
  induction hexec with
  | early_refl s => exact ⟨early_execution.early_refl _, hlen⟩
  | early_step a s e s' trace last hstep _ ih =>
      cases a with
      | Step a =>
          obtain ⟨⟨a', hflat⟩, hlen'⟩ := ndadvance_embeds hlen hstep
          obtain ⟨hrest, hlast⟩ := ih hlen'
          exact ⟨early_execution.early_step (Early.Step a') _ e _ trace _ hflat hrest, hlast⟩
      | Publish k =>
          obtain ⟨rfl, d', hk, rfl⟩ := with_early_publish hstep
          obtain ⟨hrest, hlast⟩ := ih (by rw [early_codes hk]; exact hlen)
          refine ⟨early_execution.early_step (Early.Publish k) _ none _ trace _ ?_ hrest, hlast⟩
          simp only [with_early, early_placed g hk, Option.map_some]
          rfl

/-- An execution of the device with levels and early visibility is one of
the embedding's device with early visibility. -/
theorem early_device_embeds {g : Geometry} {L : Layout} {c : Code} {input : Nat → Nat}
    {trace : List Event} {last : ADState}
    (hexec : early_execution (ndadvance g L input) (ndinitial g c) trace last) :
    early_execution (adadvance input) (adinitial (g.launch c)) trace (adplaced g last) := by
  rw [← adplaced_initial]
  exact (early_device_embeds_from hexec (ndinitial_length g c)).1

theorem early_device_completed_embeds {g : Geometry} {L : Layout} {input : Nat → Nat}
    {c : Code} {trace : List Event} {last : State}
    (h : early_device_completed g L input c trace last) :
    async_early_completed input (g.launch c) trace
      ⟨last.memory, placed g.threads g.scope last.threads⟩ := by
  obtain ⟨st, hexec, rfl, hdone, hnof⟩ := h
  refine ⟨adplaced g st, early_device_embeds hexec, rfl, ?_, ?_⟩
  · exact (placed_finished g.threads g.scope _ _ _).mpr hdone
  · intro tid hlt
    simp only [adplaced, placed_length] at hlt
    exact hnof tid hlt

theorem ndexecution_early {g : Geometry} {L : Layout} {input : Nat → Nat} {st : ADState}
    {trace : List Event} {last : ADState} (h : ndexecution g L input st trace last) :
    early_execution (ndadvance g L input) st trace last := by
  induction h with
  | ndexecution_refl s => exact early_execution.early_refl s
  | ndexecution_step a s e s' trace last hstep _ ih =>
      exact early_execution.early_step (Early.Step a) s e s' trace last hstep ih

theorem device_completed_early {g : Geometry} {L : Layout} {input : Nat → Nat} {c : Code}
    {trace : List Event} {last : State} (h : device_completed g L input c trace last) :
    early_device_completed g L input c trace last := by
  obtain ⟨st, hexec, hlast, hdone, hnof⟩ := h
  exact ⟨st, ndexecution_early hexec, hlast, hdone, hnof⟩

/-- The guarantee with levels and early visibility. If one completed
execution of the reference has no race, every completed execution of the
device has its groups, its reads and its final memory. -/
theorem native_early_guarantee {g : Geometry} {L : Layout} {input : Nat → Nat} {c : Code}
    {reference_trace : List Event} {reference_last : AState}
    (href : native_completed g L input c reference_trace reference_last)
    (hdrf : MemDRF reference_trace) {trace : List Event} {last : State}
    (hdev : early_device_completed g L input c trace last) :
    same_observations input reference_trace reference_last.base trace last := by
  obtain ⟨hgroups, hreads, hmem⟩ :=
    async_early_agreement_from (native_completed_embeds href).1
      (native_completed_embeds href).2 hdrf (early_device_completed_embeds hdev)
  exact ⟨hgroups, hreads, hmem⟩

/-- The same from the reference run of the launch. -/
theorem launch_native_early_agreement {g : Geometry} {L : Layout} {c : Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : AState}
    (hreference : arun fuel input (g.launch c) = some (reference_trace, reference_last))
    (hdrf : MemDRF reference_trace) {trace : List Event} {last : State}
    (hdev : early_device_completed g L input c trace last) :
    same_observations input reference_trace reference_last.base trace last := by
  obtain ⟨_, href, hrefdone⟩ := arun_sound hreference
  obtain ⟨hgroups, hreads, hmem⟩ :=
    async_early_agreement_from href hrefdone hdrf (early_device_completed_embeds hdev)
  exact ⟨hgroups, hreads, hmem⟩

/-! The barrier of PTX. -/

/-- A completed execution of the device with the barrier of PTX and early
visibility. -/
def ptx_early_completed (g : Geometry) (L : Layout) (input : Nat → Nat) (c : Code)
    (trace : List Event) (last : State) : Prop :=
  ∃ st, early_execution (pdadvance g L input) (ndinitial g c) trace st ∧
    last = ⟨logical st.d, st.d.dcodes⟩ ∧ finished last ∧
    ∀ tid, tid < st.d.dcodes.length → st.flights tid = []

theorem pdexecution_early {g : Geometry} {L : Layout} {input : Nat → Nat} {st : ADState}
    {trace : List Event} {last : ADState} (h : pdexecution g L input st trace last) :
    early_execution (pdadvance g L input) st trace last := by
  induction h with
  | pdexecution_refl s => exact early_execution.early_refl s
  | pdexecution_step a s e s' trace last hstep _ ih =>
      exact early_execution.early_step (Early.Step a) s e s' trace last hstep ih

theorem ptx_completed_early {g : Geometry} {L : Layout} {input : Nat → Nat} {c : Code}
    {trace : List Event} {last : State} (h : ptx_completed g L input c trace last) :
    ptx_early_completed g L input c trace last := by
  obtain ⟨st, hexec, hlast, hdone, hnof⟩ := h
  exact ⟨st, pdexecution_early hexec, hlast, hdone, hnof⟩

/-- An execution of the device with levels is one with the barrier of PTX,
with early visibility as without. -/
theorem early_strict_ptx {g : Geometry} {L : Layout} {input : Nat → Nat} {st : ADState}
    {trace : List Event} {last : ADState}
    (h : early_execution (ndadvance g L input) st trace last) :
    early_execution (pdadvance g L input) st trace last :=
  early_execution_mono (fun _ _ _ _ hstep => ndadvance_pdadvance hstep) h

theorem ptx_early_strict_from {g : Geometry} {L : Layout} {c : Code} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : AState}
    (href : aexecution input (ainitial (g.launch c)) reference_trace reference_last)
    (hrefdone : afinished reference_last) (hdrf : MemDRF reference_trace)
    (hwhole : barriers_whole g reference_trace)
    {n : Nat} {st : ADState} {trace : List Event} {last : ADState}
    (hexec : early_execution (pdadvance g L input) st trace last) :
    ∀ history s, aexecution input (ainitial (g.launch c)) history s →
      arelated input n history (adplaced g st) s → st.d.dcodes.length = g.threads →
      early_execution (ndadvance g L input) st trace last := by
  induction hexec with
  | early_refl s => intro _ _ _ _ _; exact early_execution.early_refl s
  | early_step a st e st' trace last hstep _ ih =>
      intro history s hhist hrel hlen
      cases a with
      | Step a =>
          have hcodes : s.base.threads = placed g.threads g.scope st.d.dcodes := hrel.1.symm
          have hn := pdadvance_strict href hrefdone hdrf hwhole hhist hcodes hlen hstep
          obtain ⟨⟨a', hflat⟩, hlen'⟩ := ndadvance_embeds hlen hn
          obtain ⟨s', hstep', hrel'⟩ := adstep_matches href hrefdone hdrf hhist hrel hflat
          have hhist' :
              aexecution input (ainitial (g.launch c)) (history ++ emit_event e []) s' :=
            aexecution_append hhist
              (aexecution.aexecution_step a' _ e _ [] _ hstep' (aexecution.aexecution_refl _))
          exact early_execution.early_step (Early.Step a) st e st' trace last hn
            (ih _ s' hhist' hrel' hlen')
      | Publish k =>
          obtain ⟨rfl, d', hk, rfl⟩ := with_early_publish hstep
          have hrel' : arelated input n history (adplaced g ⟨d', st.flights⟩) s :=
            arelated_early (st := adplaced g st) hrel (early_placed g hk)
          exact early_execution.early_step (Early.Publish k) st none _ trace last hstep
            (ih history s hhist hrel' (by rw [early_codes hk]; exact hlen))

/-- For a kernel whose reference run has no race and has the whole class at
every barrier, an execution with the barrier of PTX and early visibility is
one of the device with levels and early visibility. -/
theorem ptx_early_strict {g : Geometry} {L : Layout} {c : Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : AState}
    (hreference : arun fuel input (g.launch c) = some (reference_trace, reference_last))
    (hdrf : MemDRF reference_trace) (hwhole : barriers_whole g reference_trace)
    {trace : List Event} {last : ADState}
    (hexec : early_execution (pdadvance g L input) (ndinitial g c) trace last) :
    early_execution (ndadvance g L input) (ndinitial g c) trace last := by
  obtain ⟨_, href, hrefdone⟩ := arun_sound hreference
  refine ptx_early_strict_from (n := (g.launch c).length) href hrefdone hdrf hwhole hexec []
    (ainitial (g.launch c)) (aexecution.aexecution_refl _) ?_ (ndinitial_length g c)
  rw [adplaced_initial]
  exact ⟨rfl, rfl, rfl, fun a => rfl, fun w hw => by simp [adinitial, dinitial] at hw,
    List.Pairwise.nil, fun w hw => by simp [adinitial, dinitial] at hw⟩

/-- The guarantee for the device with the barrier of PTX, copies that run at
any time between their issue and their wait, and writes that become visible
at any moment before the barrier that would publish them. A kernel whose
reference run has no race, and has the whole class at every barrier of a
block or a cluster: every completed execution has that run's groups, reads
and final memory. -/
theorem ptx_early_guarantee {g : Geometry} {L : Layout} {c : Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : AState}
    (hreference : arun fuel input (g.launch c) = some (reference_trace, reference_last))
    (hdrf : MemDRF reference_trace) (hwhole : barriers_whole g reference_trace)
    {trace : List Event} {last : State}
    (hdev : ptx_early_completed g L input c trace last) :
    same_observations input reference_trace reference_last.base trace last := by
  obtain ⟨st, hexec, hlast, hdone, hnof⟩ := hdev
  exact launch_native_early_agreement hreference hdrf
    ⟨st, ptx_early_strict hreference hdrf hwhole hexec, hlast, hdone, hnof⟩

/-! Schedules, to exhibit executions. -/

/-- Run a schedule; fails if an action is not enabled. -/
def early_run {A : Type} (adv : A → ADState → Option (Option Event × ADState)) :
    List (Early A) → ADState → Option (List Event × ADState)
  | [], st => some ([], st)
  | a :: rest, st =>
      match with_early adv a st with
      | some (e, st') =>
          match early_run adv rest st' with
          | some (trace, last) => some (emit_event e trace, last)
          | none => none
      | none => none

theorem early_run_sound {A : Type} {adv : A → ADState → Option (Option Event × ADState)} :
    ∀ (schedule : List (Early A)) {st : ADState} {trace : List Event} {last : ADState},
    early_run adv schedule st = some (trace, last) → early_execution adv st trace last := by
  intro schedule
  induction schedule with
  | nil =>
      intro st trace last hrun
      simp only [early_run, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact early_execution.early_refl _
  | cons a rest ih =>
      intro st trace last hrun
      simp only [early_run] at hrun
      cases hstep : with_early adv a st with
      | none => simp [hstep] at hrun
      | some r =>
          obtain ⟨e, st'⟩ := r
          cases hrest : early_run adv rest st' with
          | none => simp [hstep, hrest] at hrun
          | some r' =>
              obtain ⟨tail, final⟩ := r'
              simp only [hstep, hrest, Option.some.injEq, Prod.mk.injEq] at hrun
              obtain ⟨rfl, rfl⟩ := hrun
              exact early_execution.early_step a st e st' tail _ hstep (ih hrest)

/-- The schedule on which every write is visible at once: the oldest
pending write becomes visible before anything else moves; otherwise the
first enabled action of `cands` runs, until `done`. -/
def eager {A : Type} (adv : A → ADState → Option (Option Event × ADState))
    (cands : ADState → List A) (done : ADState → Bool) :
    Nat → ADState → Option (List Event × ADState)
  | 0, _ => none
  | fuel + 1, st =>
      match early (st.d.pending.length - 1) st.d with
      | some d' => eager adv cands done fuel ⟨d', st.flights⟩
      | none =>
          if done st then some ([], st) else
          match (cands st).find? (fun a => (adv a st).isSome) with
          | some a =>
              match adv a st with
              | some (e, st') =>
                  match eager adv cands done fuel st' with
                  | some (trace, last) => some (emit_event e trace, last)
                  | none => none
              | none => none
          | none => none

theorem eager_sound {A : Type} {adv : A → ADState → Option (Option Event × ADState)}
    {cands : ADState → List A} {done : ADState → Bool} :
    ∀ (fuel : Nat) {st : ADState} {trace : List Event} {last : ADState},
    eager adv cands done fuel st = some (trace, last) →
    early_execution adv st trace last ∧ done last = true := by
  intro fuel
  induction fuel with
  | zero => intro st trace last h; simp [eager] at h
  | succ fuel ih =>
      intro st trace last hrun
      simp only [eager] at hrun
      cases hk : early (st.d.pending.length - 1) st.d with
      | some d' =>
          simp only [hk] at hrun
          obtain ⟨hexec, hdone⟩ := ih hrun
          exact ⟨early_execution.early_step (Early.Publish (st.d.pending.length - 1)) st none
            ⟨d', st.flights⟩ trace last (by simp [with_early, hk]) hexec, hdone⟩
      | none =>
          simp only [hk] at hrun
          by_cases hdone : done st = true
          · rw [if_pos hdone] at hrun
            simp only [Option.some.injEq, Prod.mk.injEq] at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            exact ⟨early_execution.early_refl _, hdone⟩
          · rw [if_neg hdone] at hrun
            cases hn : (cands st).find? (fun a => (adv a st).isSome) with
            | none => simp [hn] at hrun
            | some a =>
                cases hstep : adv a st with
                | none => simp [hn, hstep] at hrun
                | some r =>
                    obtain ⟨e, st'⟩ := r
                    cases hrest : eager adv cands done fuel st' with
                    | none => simp [hn, hstep, hrest] at hrun
                    | some r' =>
                        obtain ⟨tail, final⟩ := r'
                        simp only [hn, hstep, hrest, Option.some.injEq, Prod.mk.injEq] at hrun
                        obtain ⟨rfl, rfl⟩ := hrun
                        obtain ⟨hexec, hfin⟩ := ih hrest
                        exact ⟨early_execution.early_step (Early.Step a) st e st' tail _
                          hstep hexec, hfin⟩

end WarpDRF
