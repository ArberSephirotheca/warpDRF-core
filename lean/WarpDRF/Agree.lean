import WarpDRF.Commute

/-
`src/Warp/Agree.v`. Every completed SSO run of a kernel whose reference
execution is memory-DRF has the reference's observations (Theorem 1 of the
paper for SSO).
-/

namespace WarpDRF

open Mode Code

/-- Move an enabled action to the front of a completed DRF execution. Each
reordering preserves DRF; other schedules are not assumed to be DRF. -/
theorem pull_enabled {input : Nat → Nat} {s : State} {trace : List Event} {last : State}
    (hexec : execution input s trace last) :
    finished last → MemDRF trace → ∀ a, enabled input a s →
    ∃ e s' tail final,
      advance input a s = some (e, s') ∧
      execution input s' tail final ∧ finished final ∧
      state_equiv input last final ∧ reorders trace (emit_event e tail) := by
  induction hexec with
  | execution_refl s =>
      intro hdone _ a henabled
      exact absurd henabled (finished_not_enabled hdone)
  | execution_step b s e s1 trace last hstep hexec ih =>
      intro hdone hdrf a henabled
      by_cases hba : b = a
      · subst hba
        exact ⟨e, s1, trace, last, hstep, hexec, hdone, state_equiv_refl input last,
          reorders.reorders_refl _⟩
      · have hnext : enabled input a s1 :=
          enabled_after_distinct (fun h => hba h.symm) henabled hstep
        have htail : MemDRF trace := memory_drf_emit_tail hdrf
        obtain ⟨f, s1', tail, final, hfirst, hrest, hfinished, hequiv, horder⟩ :=
          ih hdone htail a hnext
        have hreordered : MemDRF (emit_event e (emit_event f tail)) :=
          reorders_memory_drf (reorders_emit e horder) hdrf
        obtain ⟨s0', s2', hfront, hsecond, hsame, hswap⟩ :=
          steps_swap_actions tail hba hstep hfirst henabled hreordered
        obtain ⟨final', hrest', hfinal⟩ := execution_equiv hrest s2' hsame
        refine ⟨f, s0', emit_event e tail, final', hfront,
          execution.execution_step b s0' e s2' tail final' hsecond hrest',
          finished_equiv hfinal hfinished, state_equiv_trans hequiv hfinal, ?_⟩
        exact reorders.reorders_trans _ _ _ (reorders_emit e horder) hswap

theorem finished_execution {input : Nat → Nat} {s : State} {trace : List Event}
    {last : State} (hdone : finished s) (hexec : execution input s trace last) :
    trace = [] ∧ last = s := by
  cases hexec with
  | execution_refl => exact ⟨rfl, rfl⟩
  | execution_step a _ e s' trace' _ hstep _ =>
      exact absurd ⟨e, s', hstep⟩ (finished_not_enabled hdone)

theorem emit_event_app (e : Option Event) (trace rest : List Event) :
    emit_event e (trace ++ rest) = emit_event e trace ++ rest := by
  cases e <;> rfl

/-- Any execution, finished or not, matches the start of a completed DRF one:
the target schedule supplies the next action, and pulling it to the front of
the reference aligns the two executions one step at a time. The rest of the
rearranged reference then completes the target run. -/
theorem prefix_agreement {input : Nat → Nat} {s : State} {trace : List Event}
    {last : State} (htarget : execution input s trace last) :
    ∀ reference_trace reference_last,
      execution input s reference_trace reference_last →
      finished reference_last → MemDRF reference_trace →
      ∃ rest final,
        execution input last rest final ∧ finished final ∧
        state_equiv input reference_last final ∧
        reorders reference_trace (trace ++ rest) := by
  induction htarget with
  | execution_refl s =>
      intro rt rl href hrefdone _
      exact ⟨rt, rl, href, hrefdone, state_equiv_refl input rl, reorders.reorders_refl _⟩
  | execution_step a s e s' trace last hstep _ ih =>
      intro rt rl href hrefdone hdrf
      have henabled : enabled input a s := ⟨e, s', hstep⟩
      obtain ⟨f, next, tail, final, hfront, hrest, hfinished, hequiv, horder⟩ :=
        pull_enabled href hrefdone hdrf a henabled
      rw [hstep] at hfront
      simp only [Option.some.injEq, Prod.mk.injEq] at hfront
      obtain ⟨rfl, rfl⟩ := hfront
      have htail : MemDRF tail := memory_drf_emit_tail (reorders_memory_drf horder hdrf)
      obtain ⟨rest, final', hcomplete, hdone, hequiv', horder'⟩ :=
        ih tail final hrest hfinished htail
      refine ⟨rest, final', hcomplete, hdone, state_equiv_trans hequiv hequiv', ?_⟩
      rw [← emit_event_app]
      exact reorders.reorders_trans _ _ _ horder (reorders_emit _ horder')

/-- A finished execution has nothing left to complete. -/
theorem completed_agreement {input : Nat → Nat} {s : State} {trace : List Event}
    {last : State} (htarget : execution input s trace last) (hdone : finished last)
    {reference_trace : List Event} {reference_last : State}
    (href : execution input s reference_trace reference_last)
    (hrefdone : finished reference_last) (hdrf : MemDRF reference_trace) :
    state_equiv input reference_last last ∧ reorders reference_trace trace := by
  obtain ⟨rest, final, hcomplete, _, hequiv, horder⟩ :=
    prefix_agreement htarget _ _ href hrefdone hdrf
  obtain ⟨rfl, rfl⟩ := finished_execution hdone hcomplete
  rw [List.append_nil] at horder
  exact ⟨hequiv, horder⟩

/-! The reference execution: run the lowest runnable thread; release an
instance only when no thread can run. Loops can run forever, so the run
takes a step budget. -/

def finishedb (st : State) : Bool :=
  st.threads.all (fun c => match c with | Skip => true | Return => true | _ => false)

theorem finishedb_spec {st : State} : finishedb st = true ↔ finished st := by
  simp only [finishedb, finished, List.all_eq_true]
  constructor
  · intro h c hin
    have := h c hin
    cases c <;> first | exact Or.inl rfl | exact Or.inr rfl | simp at this
  · intro h c hin
    rcases h c hin with rfl | rfl <;> rfl

def waiting_instances (codes : List Code) : List Instance :=
  codes.flatMap (fun c =>
    match at_collective c with
    | some (i, _, _) => [i]
    | none => [])

def next (input : Nat → Nat) (st : State) : Option Action :=
  ((List.range st.threads.length).map Action.Thread ++
    (waiting_instances st.threads).map Action.Release).find?
    (fun a => match advance input a st with | some _ => true | none => false)

theorem next_enabled {input : Nat → Nat} {st : State} {a : Action}
    (h : next input st = some a) : ∃ e st', advance input a st = some (e, st') := by
  have hp := List.find?_some h
  cases hadv : advance input a st with
  | none => simp [hadv] at hp
  | some r => exact ⟨r.1, r.2, rfl⟩

def evaluate : Nat → (Nat → Nat) → State → Option (List Event × State)
  | 0, _, _ => none
  | fuel + 1, input, st =>
      if finishedb st then some ([], st) else
      match next input st with
      | some a =>
          match advance input a st with
          | some (e, st') =>
              match evaluate fuel input st' with
              | some (trace, last) => some (emit_event e trace, last)
              | none => none
          | none => none
      | none => none

theorem evaluate_sound : ∀ (fuel : Nat) {input : Nat → Nat} {st : State}
    {trace : List Event} {last : State},
    evaluate fuel input st = some (trace, last) →
    execution input st trace last ∧ finished last := by
  intro fuel
  induction fuel with
  | zero => intro input st trace last h; simp [evaluate] at h
  | succ fuel ih =>
      intro input st trace last hrun
      simp only [evaluate] at hrun
      by_cases hdone : finishedb st = true
      · rw [if_pos hdone] at hrun
        simp only [Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        exact ⟨execution.execution_refl _, finishedb_spec.mp hdone⟩
      · rw [if_neg hdone] at hrun
        cases hn : next input st with
        | none => simp [hn] at hrun
        | some a =>
            cases hstep : advance input a st with
            | none => simp [hn, hstep] at hrun
            | some r =>
                obtain ⟨e, st'⟩ := r
                cases hrest : evaluate fuel input st' with
                | none => simp [hn, hstep, hrest] at hrun
                | some r' =>
                    obtain ⟨events, final⟩ := r'
                    simp only [hn, hstep, hrest, Option.some.injEq, Prod.mk.injEq] at hrun
                    obtain ⟨rfl, rfl⟩ := hrun
                    obtain ⟨hexec, hfin⟩ := ih hrest
                    exact ⟨execution.execution_step a st e st' events _ hstep hexec, hfin⟩

def nodup_sites : List Site → Bool
  | [] => true
  | s :: rest => !(rest.any (site_eqb s)) && nodup_sites rest

theorem nodup_sites_spec (l : List Site) : nodup_sites l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodup_sites]
  | cons s rest ih =>
      have hany : rest.any (site_eqb s) = false ↔ s ∉ rest := by
        rw [List.any_eq_false]
        constructor
        · intro h hin
          exact h s hin (site_eqb_true.mpr rfl)
        · intro h x hx hxs
          exact h (site_eqb_true.mp hxs ▸ hx)
      simp only [nodup_sites, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons]
      rw [hany, ih]

/-- The collective sites of a program, each occurrence once; a loop body's
sites are counted once, not once per iteration. -/
def sites : Code → List Site
  | Prim n sync full _ _ _ body => ⟨n, sync, full⟩ :: sites body
  | Wait n sync full _ _ _ body => ⟨n, sync, full⟩ :: sites body
  | Read _ _ body => sites body
  | Loop body => sites body
  | Local _ _ _ body => sites body
  | Code.Seq first rest => sites first ++ sites rest
  | Cond _ first rest => sites first ++ sites rest
  | Iter _ rest body => sites rest ++ sites body
  | Write _ _ => []
  | Break => []
  | Continue => []
  | Skip => []
  | Return => []
  | Issue _ _ => []
  | Commit => []
  | Await _ => []

/-- Source programs: `Iter` and `Wait` are runtime forms. -/
def static : Code → Bool
  | Iter _ _ _ => false
  | Wait _ _ _ _ _ _ _ => false
  | Read _ _ body => static body
  | Loop body => static body
  | Prim _ _ _ _ _ _ body => static body
  | Local _ _ _ body => static body
  | Code.Seq first rest => static first && static rest
  | Cond _ first rest => static first && static rest
  | Write _ _ => true
  | Break => true
  | Continue => true
  | Skip => true
  | Return => true
  | Issue _ _ => true
  | Commit => true
  | Await _ => true

/-- Distinct sites name distinct collectives: no thread's code names a site
twice, so a site together with its iteration counts is one dynamic block. -/
def well_sited (programs : List Code) : Prop :=
  ∀ c ∈ programs, static c = true ∧ (sites c).Nodup

def run (fuel : Nat) (input : Nat → Nat) (programs : List Code) :
    Option (List Event × State) :=
  if programs.all (fun c => static c && nodup_sites (sites c)) then
    evaluate fuel input (initial programs)
  else none

theorem run_sound {fuel : Nat} {input : Nat → Nat} {programs : List Code}
    {trace : List Event} {last : State}
    (hrun : run fuel input programs = some (trace, last)) :
    well_sited programs ∧ execution input (initial programs) trace last ∧ finished last := by
  unfold run at hrun
  by_cases hsites : programs.all (fun c => static c && nodup_sites (sites c)) = true
  · rw [if_pos hsites] at hrun
    refine ⟨?_, evaluate_sound fuel hrun⟩
    intro c hin
    have := List.all_eq_true.mp hsites c hin
    simp only [Bool.and_eq_true] at this
    exact ⟨this.1, (nodup_sites_spec _).mp this.2⟩
  · rw [if_neg hsites] at hrun
    cases hrun

/-! The contract. As in the paper, condition 2 checks the group of every
instance in the reference execution. The full-warp configuration requires
every executed collective to include the whole warp; the structured partial
configuration also admits the partial groups the reference forms, except for
a primitive that requires the whole warp (req(p) = full). -/

inductive ParticipationConfig where
  | FullWarp
  | StructuredPartial

def UnambiguousParticipation (c : ParticipationConfig) (programs : List Code)
    (reference_trace : List Event) : Prop :=
  ∀ i group, Event.Sync i group ∈ reference_trace →
    group ≠ [] ∧ group.Nodup ∧ (∀ tid ∈ group, tid < programs.length) ∧
    match c with
    | ParticipationConfig.FullWarp => group = List.range programs.length
    | ParticipationConfig.StructuredPartial =>
        site_full i.1 = true → group = List.range programs.length

def conditions (c : ParticipationConfig) (programs : List Code)
    (reference_trace : List Event) : Prop :=
  MemDRF reference_trace ∧ UnambiguousParticipation c programs reference_trace

def same_observations (input : Nat → Nat) (reference_trace : List Event)
    (reference_last : State) (trace : List Event) (last : State) : Prop :=
  (∀ i, groups_at i reference_trace = groups_at i trace) ∧
  (∀ tid, read_history tid reference_trace = read_history tid trace) ∧
  (∀ address,
    load input reference_last.memory address = load input last.memory address)

/-- Reference memory DRF alone suffices: the group of every instance is a
conclusion. -/
theorem agreement_from_drf {programs : List Code} {fuel : Nat} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : State}
    (hreference : run fuel input programs = some (reference_trace, reference_last))
    (hdrf : MemDRF reference_trace) {trace : List Event} {last : State}
    (htarget : execution input (initial programs) trace last) (hdone : finished last) :
    same_observations input reference_trace reference_last trace last := by
  obtain ⟨_, href, hrefdone⟩ := run_sound hreference
  obtain ⟨⟨_, hmemory⟩, horder⟩ := completed_agreement htarget hdone href hrefdone hdrf
  exact ⟨fun i => reorders_groups_at horder i,
    fun tid => reorders_read_history horder tid, hmemory⟩

/-- WarpDRF's guarantee for configuration `c` on a target whose completed
runs are described by `completed`: every completed run of a kernel that
meets both conditions has the reference's observations. -/
def Guarantee (c : ParticipationConfig)
    (completed : (Nat → Nat) → List Code → List Event → State → Prop) : Prop :=
  ∀ (programs : List Code) (fuel : Nat) (input : Nat → Nat)
    (reference_trace : List Event) (reference_last : State),
    run fuel input programs = some (reference_trace, reference_last) →
    conditions c programs reference_trace →
    ∀ trace last, completed input programs trace last →
    same_observations input reference_trace reference_last trace last

/-- A completed SSO run. -/
def sso_completed (input : Nat → Nat) (programs : List Code) (trace : List Event)
    (last : State) : Prop :=
  execution input (initial programs) trace last ∧ finished last

/-- Theorem 1 of the paper for SSO, under either configuration. -/
theorem sso_agreement (c : ParticipationConfig) : Guarantee c sso_completed := by
  intro programs fuel input reference_trace reference_last hreference hcond trace last
    hcompleted
  exact agreement_from_drf hreference hcond.1 hcompleted.1 hcompleted.2

theorem target_memory_drf {programs : List Code} {fuel : Nat} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : State} {trace : List Event}
    {last : State}
    (hreference : run fuel input programs = some (reference_trace, reference_last))
    (hdrf : MemDRF reference_trace)
    (htarget : execution input (initial programs) trace last) (hdone : finished last) :
    MemDRF trace := by
  obtain ⟨_, href, hrefdone⟩ := run_sound hreference
  obtain ⟨_, horder⟩ := completed_agreement htarget hdone href hrefdone hdrf
  exact reorders_memory_drf horder hdrf

/-- Every recorded group is nonempty, has no duplicates, and names threads
of the warp. Steps keep the number of threads. -/
theorem execution_groups_valid {input : Nat → Nat} {s : State} {trace : List Event}
    {last : State} (hexec : execution input s trace last) :
    ∀ i group, Event.Sync i group ∈ trace →
      group ≠ [] ∧ group.Nodup ∧ (∀ tid ∈ group, tid < s.threads.length) := by
  induction hexec with
  | execution_refl s => intro i group hin; simp at hin
  | execution_step a s e s' trace last hstep _ ih =>
      intro x group hin
      cases a with
      | Thread tid =>
          obtain ⟨c, o, m', c', _, _, rfl, rfl⟩ := thread_view hstep
          have ih' := ih
          simp only [replace_thread_length] at ih'
          cases o with
          | none => exact ih' x group hin
          | some o =>
              have hin' : Event.Sync x group ∈ trace := by simpa [emit_event] using hin
              exact ih' x group hin'
      | Release y =>
          obtain ⟨harrived, _, rfl, rfl⟩ := release_view hstep
          have ih' := ih
          simp only [release_length] at ih'
          simp only [emit_event, List.mem_cons] at hin
          rcases hin with heq | hin
          · cases heq
            exact ⟨harrived, select_nodup _ _, fun tid htid => select_bound htid⟩
          · exact ih' x group hin

/-- A reference run passes the StructuredPartial check as soon as every
primitive that requires the whole warp got it; the other groups the
reference forms are always valid. -/
theorem reference_structured_partial {programs : List Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : State}
    (hreference : run fuel input programs = some (reference_trace, reference_last))
    (hfull : ∀ i group, Event.Sync i group ∈ reference_trace → site_full i.1 = true →
      group = List.range programs.length) :
    UnambiguousParticipation ParticipationConfig.StructuredPartial programs
      reference_trace := by
  intro i group hin
  obtain ⟨_, href, _⟩ := run_sound hreference
  obtain ⟨hne, hnodup, hbound⟩ := execution_groups_valid href i group hin
  exact ⟨hne, hnodup, hbound, hfull i group hin⟩

end WarpDRF
