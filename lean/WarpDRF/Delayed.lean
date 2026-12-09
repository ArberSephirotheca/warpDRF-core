import WarpDRF.Agree

/-
`src/Warp/Delayed.v`. A target with delayed visibility, after GPUVerify's
synchronous, delayed visibility semantics. A thread's write stays pending,
visible only to that thread, until the thread takes part in a primitive that
orders memory; the release of such a primitive publishes the pending writes
of its participants. A primitive that does not order memory publishes
nothing. Kernel completion publishes the remaining writes before final
memory is observed. Control is SSO's.
-/

namespace WarpDRF

open Mode Code

structure PendingWrite where
  owner : Nat
  location : Nat
  contents : Nat
  deriving DecidableEq, Repr

structure DState where
  dcodes : List Code
  committed : Mem
  pending : List PendingWrite

def dinitial (programs : List Code) : DState := ⟨programs, Mem.empty, []⟩

/-- Newest writes first; publishing folds from the right, so the newest wins. -/
def publish : List PendingWrite → Mem → Mem
  | [], m => m
  | w :: rest, m => Mem.add w.location w.contents (publish rest m)

def own (tid : Nat) (w : PendingWrite) : Bool := w.owner == tid

/-- What a thread reads: committed memory with its own pending writes. -/
def view (tid : Nat) (d : DState) : Mem :=
  publish (d.pending.filter (own tid)) d.committed

/-- Memory with every pending write published. -/
def logical (d : DState) : Mem := publish d.pending d.committed

def in_group (group : List Nat) (w : PendingWrite) : Bool :=
  group.any (fun t => w.owner == t)

/-- A write becomes pending; other steps leave the pending writes alone. -/
def buffer (o : Option Observation) (tid : Nat) (writes : List PendingWrite) :
    List PendingWrite :=
  match o with
  | some ⟨a, v⟩ =>
      match a.av_mode with
      | m_write => ⟨tid, a.av_index, v⟩ :: writes
      | m_read => writes
  | none => writes

def drelease (i : Instance) (group : List Nat) (d : DState) : DState :=
  if site_sync i.1 then
    ⟨release i d.dcodes,
      publish (d.pending.filter (in_group group)) d.committed,
      d.pending.filter (fun w => !in_group group w)⟩
  else ⟨release i d.dcodes, d.committed, d.pending⟩

theorem drelease_sync {i : Instance} (group : List Nat) (d : DState)
    (h : site_sync i.1 = true) :
    drelease i group d =
      ⟨release i d.dcodes,
        publish (d.pending.filter (in_group group)) d.committed,
        d.pending.filter (fun w => !in_group group w)⟩ := by
  simp [drelease, h]

theorem drelease_nosync {i : Instance} (group : List Nat) (d : DState)
    (h : site_sync i.1 = false) :
    drelease i group d = ⟨release i d.dcodes, d.committed, d.pending⟩ := by
  simp [drelease, h]

def dadvance (input : Nat → Nat) (a : Action) (d : DState) :
    Option (Option Event × DState) :=
  match a with
  | Action.Thread tid =>
      match d.dcodes[tid]? with
      | some c =>
          match step tid input (view tid d) c with
          | some (o, _, c') =>
              some (o.map Event.Memory,
                ⟨replace_thread tid c' d.dcodes, d.committed, buffer o tid d.pending⟩)
          | none => none
      | none => none
  | Action.Release i =>
      match arrived i d.dcodes, unknown i d.dcodes with
      | t :: group, [] =>
          some (some (Event.Sync i (t :: group)), drelease i (t :: group) d)
      | _, _ => none

inductive dexecution (input : Nat → Nat) : DState → List Event → DState → Prop where
  | dexecution_refl : ∀ d, dexecution input d [] d
  | dexecution_step : ∀ a d e d' trace last,
      dadvance input a d = some (e, d') →
      dexecution input d' trace last →
      dexecution input d (emit_event e trace) last

/-- Run a schedule; fails if an action is not enabled. -/
def drun (input : Nat → Nat) : List Action → DState → Option (List Event × DState)
  | [], d => some ([], d)
  | a :: rest, d =>
      match dadvance input a d with
      | some (e, d') =>
          match drun input rest d' with
          | some (trace, last) => some (emit_event e trace, last)
          | none => none
      | none => none

theorem drun_sound {input : Nat → Nat} : ∀ (schedule : List Action) {d : DState}
    {trace : List Event} {last : DState},
    drun input schedule d = some (trace, last) → dexecution input d trace last := by
  intro schedule
  induction schedule with
  | nil =>
      intro d trace last hrun
      simp only [drun, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact dexecution.dexecution_refl _
  | cons a rest ih =>
      intro d trace last hrun
      simp only [drun] at hrun
      cases hstep : dadvance input a d with
      | none => simp [hstep] at hrun
      | some r =>
          obtain ⟨e, d'⟩ := r
          cases hrest : drun input rest d' with
          | none => simp [hstep, hrest] at hrun
          | some r' =>
              obtain ⟨tail, final⟩ := r'
              simp only [hstep, hrest, Option.some.injEq, Prod.mk.injEq] at hrun
              obtain ⟨rfl, rfl⟩ := hrun
              exact dexecution.dexecution_step a d e d' tail _ hstep (ih hrest)

/-- A completed run; the observed final memory has every write published. -/
def delayed_completed (input : Nat → Nat) (programs : List Code) (trace : List Event)
    (last : State) : Prop :=
  ∃ d, dexecution input (dinitial programs) trace d ∧
    last = ⟨logical d, d.dcodes⟩ ∧ finished last

/-! Publishing. -/

theorem load_add (input : Nat → Nat) (m : Mem) (a v b : Nat) :
    load input (Mem.add a v m) b = if a = b then v else load input m b := by
  by_cases h : a = b
  · subst h
    simp [load_after_write]
  · simp [h, load_add_neq input m v h]

theorem load_publish_equiv (input : Nat → Nat) (writes : List PendingWrite) {m n : Mem}
    {a : Nat} (h : load input m a = load input n a) :
    load input (publish writes m) a = load input (publish writes n) a := by
  induction writes with
  | nil => exact h
  | cons w rest ih =>
      simp only [publish, load_add]
      rw [ih]

theorem load_publish_untouched (input : Nat → Nat) (writes : List PendingWrite) (m : Mem)
    (a : Nat) (h : ∀ w, w ∈ writes → w.location ≠ a) :
    load input (publish writes m) a = load input m a := by
  induction writes with
  | nil => rfl
  | cons w rest ih =>
      simp only [publish, load_add]
      rw [if_neg (h w (by simp))]
      exact ih (fun x hx => h x (by simp [hx]))

theorem load_publish_filter (input : Nat → Nat) (p : PendingWrite → Bool)
    (writes : List PendingWrite) (m : Mem) (a : Nat)
    (h : ∀ w, w ∈ writes → w.location = a → p w = true) :
    load input (publish (writes.filter p) m) a = load input (publish writes m) a := by
  induction writes with
  | nil => rfl
  | cons w rest ih =>
      have ih' := ih (fun x hx => h x (by simp [hx]))
      cases hp : p w with
      | true =>
          rw [List.filter_cons_of_pos hp]
          simp only [publish, load_add]
          rw [ih']
      | false =>
          rw [List.filter_cons_of_neg (by simp [hp])]
          simp only [publish, load_add]
          by_cases hloc : w.location = a
          · have := h w (by simp) hloc
            rw [hp] at this
            cases this
          · rw [if_neg hloc]
            exact ih'

/-- Publishing one part of the pending writes before the other gives the
same memory when writes to one location all fall in the same part. -/
theorem load_publish_split (input : Nat → Nat) (q : PendingWrite → Bool)
    (writes : List PendingWrite) (m : Mem) (a : Nat)
    (hq : ∀ w1 w2, w1 ∈ writes → w2 ∈ writes → w1.location = w2.location → q w1 = q w2) :
    load input
      (publish (writes.filter (fun w => !q w)) (publish (writes.filter q) m)) a =
    load input (publish writes m) a := by
  by_cases hex : ∃ w0, w0 ∈ writes ∧ w0.location = a ∧ q w0 = true
  · obtain ⟨w0, hw0, hloc, hq0⟩ := hex
    rw [load_publish_untouched]
    · apply load_publish_filter
      intro w hw hwloc
      rw [hq w w0 hw hw0 (hwloc.trans hloc.symm)]
      exact hq0
    · intro w hw hwloc
      obtain ⟨hw', hneg⟩ := List.mem_filter.mp hw
      rw [hq w w0 hw' hw0 (hwloc.trans hloc.symm), hq0] at hneg
      simp at hneg
  · have hnone : ∀ w, w ∈ writes → w.location = a → q w = false := by
      intro w hw hwloc
      cases hqw : q w with
      | false => rfl
      | true => exact absurd ⟨w, hw, hwloc, hqw⟩ hex
    have h1 : load input
        (publish (writes.filter (fun w => !q w)) (publish (writes.filter q) m)) a =
        load input (publish (writes.filter (fun w => !q w)) m) a := by
      apply load_publish_equiv
      apply load_publish_untouched
      intro w hw hwloc
      obtain ⟨hw', hqw⟩ := List.mem_filter.mp hw
      rw [hnone w hw' hwloc] at hqw
      cases hqw
    have h2 : load input (publish (writes.filter (fun w => !q w)) m) a =
        load input (publish writes m) a := by
      apply load_publish_filter
      intro w hw hwloc
      simp [hnone w hw hwloc]
    exact h1.trans h2

theorem view_logical (input : Nat → Nat) (tid : Nat) (d : DState) (a : Nat)
    (h : ∀ w, w ∈ d.pending → w.location = a → w.owner = tid) :
    load input (view tid d) a = load input (logical d) a := by
  unfold view logical
  apply load_publish_filter
  intro w hw hloc
  simp [own, h w hw hloc]

theorem publish_buffer (o : Option Observation) (tid : Nat) (writes : List PendingWrite)
    (m : Mem) : publish (buffer o tid writes) m = effect o (publish writes m) := by
  match o with
  | none => rfl
  | some ⟨⟨_, _, m_read⟩, _⟩ => rfl
  | some ⟨⟨_, _, m_write⟩, _⟩ => rfl

theorem in_group_spec (group : List Nat) (w : PendingWrite) :
    in_group group w = true ↔ w.owner ∈ group := by
  unfold in_group
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, hin, heq⟩
    have : w.owner = t := by simpa using heq
    rw [this]
    exact hin
  · intro hin
    exact ⟨w.owner, hin, by simp⟩

/-! Pending writes and memory DRF. -/

def write_event (w : PendingWrite) : Event :=
  Event.Memory ⟨av_write w.owner w.location, w.contents⟩

/-- The write was issued, and no later event other than a memory access has
included its owner: no primitive that orders memory, and no link. -/
def unpublished (trace : List Event) (w : PendingWrite) : Prop :=
  ∃ before after,
    trace = before ++ write_event w :: after ∧
    ∀ e, e ∈ after → (∀ o, e ≠ Event.Memory o) → ¬ involves e w.owner

theorem unpublished_append {trace tail : List Event} {w : PendingWrite}
    (h : unpublished trace w)
    (htail : ∀ e, e ∈ tail → (∀ o, e ≠ Event.Memory o) → ¬ involves e w.owner) :
    unpublished (trace ++ tail) w := by
  obtain ⟨before, after, rfl, hafter⟩ := h
  refine ⟨before, after ++ tail, by simp, ?_⟩
  intro e hin
  rcases List.mem_append.mp hin with hin | hin
  · exact hafter e hin
  · exact htail e hin

/-- A memory access, or a step with no event, publishes nothing. -/
theorem unpublished_emit_memory {trace : List Event} {w : PendingWrite}
    (o : Option Observation) (h : unpublished trace w) :
    unpublished (trace ++ emit_event (o.map Event.Memory) []) w :=
  unpublished_append h (fun e hin hnm => by
    cases o with
    | none => simp [emit_event] at hin
    | some x =>
        simp [emit_event] at hin
        exact absurd hin (hnm x))

/-- Happens-before cannot leave a thread that takes part in no primitive
that orders memory. -/
theorem hb_quiet {trace : List Event} {u p q : Nat}
    (hstart : ∀ e t, trace[p]? = some e → involves e t → t = u)
    (hhb : hb trace p q) :
    (∀ (k : Nat) e, p < k → k ≤ q → trace[k]? = some e → (∀ o, e ≠ Event.Memory o) →
      ¬ involves e u) →
    ∀ e t, trace[q]? = some e → involves e t → t = u := by
  unfold hb at hhb
  induction hhb with
  | single hstep =>
      intro hquiet e t hq ht
      obtain ⟨hlt, e0, f, t0, he0, hf, ht0, hft0⟩ := hstep
      rw [hq] at hf
      cases hf
      have h0 : t0 = u := hstart _ _ he0 ht0
      cases e with
      | Memory o =>
          exact (show o.access.av_owner = t from ht).symm.trans
            ((show o.access.av_owner = t0 from hft0).trans h0)
      | Sync i g =>
          exact absurd (h0 ▸ hft0)
            (hquiet _ _ hlt (Nat.le_refl _) hq (fun o h => nomatch h))
      | Link actors =>
          exact absurd (h0 ▸ hft0)
            (hquiet _ _ hlt (Nat.le_refl _) hq (fun o h => nomatch h))
  | @tail y _ hhb hstep ih =>
      intro hquiet e t hq ht
      obtain ⟨hlt, e0, f, t0, he0, hf, ht0, hft0⟩ := hstep
      rw [hq] at hf
      cases hf
      have hpy : p < y := hb_lt hhb
      have h0 : t0 = u :=
        ih (fun k e hk1 hk2 => hquiet k e hk1 (by omega)) _ _ he0 ht0
      cases e with
      | Memory o =>
          exact (show o.access.av_owner = t from ht).symm.trans
            ((show o.access.av_owner = t0 from hft0).trans h0)
      | Sync i g =>
          exact absurd (h0 ▸ hft0)
            (hquiet _ _ (by omega) (Nat.le_refl _) hq (fun o h => nomatch h))
      | Link actors =>
          exact absurd (h0 ▸ hft0)
            (hquiet _ _ (by omega) (Nat.le_refl _) hq (fun o h => nomatch h))

/-- In a memory-DRF trace, an access right after the history cannot conflict
with another thread's write that is still unpublished. -/
theorem unpublished_no_conflict {history rest : List Event} {w : PendingWrite}
    {o : Observation} (hunp : unpublished history w)
    (hdrf : MemDRF ((history ++ [Event.Memory o]) ++ rest))
    (howner : o.access.av_owner ≠ w.owner) (hindex : o.access.av_index = w.location) :
    False := by
  obtain ⟨before, after, rfl, hafter⟩ := hunp
  have htrace : ((before ++ write_event w :: after) ++ [Event.Memory o]) ++ rest =
      before ++ write_event w :: (after ++ Event.Memory o :: rest) := by simp
  rw [htrace] at hdrf
  generalize htr : before ++ write_event w :: (after ++ Event.Memory o :: rest) = trace
    at hdrf
  have hp : trace[before.length]? = some (write_event w) := by
    rw [← htr]
    exact getElem?_append_length before _ _
  have hq : trace[before.length + (after.length + 1)]? = some (Event.Memory o) := by
    rw [← htr, List.getElem?_append_right (by omega)]
    have : before.length + (after.length + 1) - before.length = after.length + 1 := by
      omega
    rw [this, List.getElem?_cons_succ]
    exact getElem?_append_length after _ _
  have hconflict : Conflict (av_write w.owner w.location) o.access :=
    Conflict.conflict_l (fun h => howner h.symm) hindex.symm rfl
  rcases hdrf _ _ _ _ hp hq hconflict with hhb | hhb
  · apply howner
    refine hb_quiet (u := w.owner) ?_ hhb ?_ (Event.Memory o) _ hq rfl
    · intro e t he ht
      rw [hp] at he
      cases he
      exact (show w.owner = t from ht).symm
    · intro k e hk1 hk2 hk hnm hinv
      have hkq : k ≠ before.length + (after.length + 1) := by
        intro h
        rw [h, hq] at hk
        exact hnm o (Option.some.inj hk).symm
      rw [← htr, List.getElem?_append_right (by omega)] at hk
      obtain ⟨j, hj⟩ : ∃ j, k - before.length = j + 1 :=
        ⟨k - before.length - 1, by omega⟩
      rw [hj, List.getElem?_cons_succ, List.getElem?_append_left (by omega)] at hk
      exact hafter e (List.mem_of_getElem? hk) hnm hinv
  · have := hb_lt hhb
    omega

/-! Steps. -/

theorem step_access : ∀ (c : Code) {tid : Nat} {input : Nat → Nat} {ma mb : Mem}
    {e : Option Observation} {ma' : Mem} {ca : Code} {f : Option Observation} {mb' : Mem}
    {cb : Code},
    step tid input ma c = some (e, ma', ca) → step tid input mb c = some (f, mb', cb) →
    e.map Observation.access = f.map Observation.access := by
  intro c
  induction c with
  | Read x address body _ =>
      intro tid input ma mb e ma' ca f mb' cb h1 h2
      simp only [step] at h1 h2
      cases ha : n_step tid address with
      | none => simp [ha] at h1
      | some a =>
          simp only [ha, Option.some.injEq, Prod.mk.injEq] at h1 h2
          obtain ⟨rfl, _, _⟩ := h1
          obtain ⟨rfl, _, _⟩ := h2
          rfl
  | Write address contents =>
      intro tid input ma mb e ma' ca f mb' cb h1 h2
      simp only [step] at h1 h2
      cases ha : n_step tid address with
      | none => simp [ha] at h1
      | some a =>
          cases hv : n_step tid contents with
          | none => simp [ha, hv] at h1
          | some v =>
              simp only [ha, hv, Option.some.injEq, Prod.mk.injEq] at h1 h2
              obtain ⟨rfl, _, _⟩ := h1
              obtain ⟨rfl, _, _⟩ := h2
              rfl
  | Seq first rest ih1 _ =>
      intro tid input ma mb e ma' ca f mb' cb h1 h2
      cases hend : ender first with
      | true =>
          cases first <;> simp [ender] at hend <;> simp [step] at h1 h2 <;>
            (obtain ⟨rfl, _, _⟩ := h1; obtain ⟨rfl, _, _⟩ := h2; rfl)
      | false =>
          rw [step_seq_other hend] at h1 h2
          cases s1 : step tid input ma first with
          | none => simp [s1] at h1
          | some r1 =>
              cases s2 : step tid input mb first with
              | none => simp [s2] at h2
              | some r2 =>
                  obtain ⟨e1, m1, f1⟩ := r1
                  obtain ⟨e2, m2, f2⟩ := r2
                  simp only [s1, s2, Option.some.injEq, Prod.mk.injEq] at h1 h2
                  obtain ⟨rfl, _, _⟩ := h1
                  obtain ⟨rfl, _, _⟩ := h2
                  exact ih1 s1 s2
  | Cond test yes no _ _ =>
      intro tid input ma mb e ma' ca f mb' cb h1 h2
      simp only [step] at h1 h2
      cases ht : b_step tid test with
      | none => simp [ht] at h1
      | some b =>
          simp only [ht, Option.some.injEq, Prod.mk.injEq] at h1 h2
          obtain ⟨rfl, _, _⟩ := h1
          obtain ⟨rfl, _, _⟩ := h2
          rfl
  | Loop body _ =>
      intro tid input ma mb e ma' ca f mb' cb h1 h2
      simp only [step, Option.some.injEq, Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, _, _⟩ := h1
      obtain ⟨rfl, _, _⟩ := h2
      rfl
  | Iter k rest body ih1 _ =>
      intro tid input ma mb e ma' ca f mb' cb h1 h2
      cases hend : ender rest with
      | true =>
          cases rest <;> simp [ender] at hend <;> simp [step] at h1 h2 <;>
            (obtain ⟨rfl, _, _⟩ := h1; obtain ⟨rfl, _, _⟩ := h2; rfl)
      | false =>
          rw [step_iter_other hend] at h1 h2
          cases s1 : step tid input ma rest with
          | none => simp [s1] at h1
          | some r1 =>
              cases s2 : step tid input mb rest with
              | none => simp [s2] at h2
              | some r2 =>
                  obtain ⟨e1, m1, f1⟩ := r1
                  obtain ⟨e2, m2, f2⟩ := r2
                  simp only [s1, s2, Option.some.injEq, Prod.mk.injEq] at h1 h2
                  obtain ⟨rfl, _, _⟩ := h1
                  obtain ⟨rfl, _, _⟩ := h2
                  exact ih1 s1 s2
  | Break => intro tid input ma mb e ma' ca f mb' cb h1; simp [step] at h1
  | Continue => intro tid input ma mb e ma' ca f mb' cb h1; simp [step] at h1
  | Prim n sync full fn args x body _ =>
      intro tid input ma mb e ma' ca f mb' cb h1 h2
      simp only [step] at h1 h2
      cases harg : eval_all tid args with
      | none => simp [harg] at h1
      | some vs =>
          simp only [harg, Option.some.injEq, Prod.mk.injEq] at h1 h2
          obtain ⟨rfl, _, _⟩ := h1
          obtain ⟨rfl, _, _⟩ := h2
          rfl
  | Wait n sync full fn w x body _ =>
      intro tid input ma mb e ma' ca f mb' cb h1; simp [step] at h1
  | Skip => intro tid input ma mb e ma' ca f mb' cb h1; simp [step] at h1
  | Local x fn args body _ =>
      intro tid input ma mb e ma' ca f mb' cb h1 h2
      simp only [step] at h1 h2
      cases harg : eval_all tid args with
      | none => simp [harg] at h1
      | some vs =>
          simp only [harg, Option.some.injEq, Prod.mk.injEq] at h1 h2
          obtain ⟨rfl, _, _⟩ := h1
          obtain ⟨rfl, _, _⟩ := h2
          rfl
  | Return => intro tid input ma mb e ma' ca f mb' cb h1; simp [step] at h1
  | Issue _ _ => intro tid input ma mb e ma' ca f mb' cb h1; simp [step] at h1
  | Commit => intro tid input ma mb e ma' ca f mb' cb h1; simp [step] at h1
  | Await _ => intro tid input ma mb e ma' ca f mb' cb h1; simp [step] at h1

theorem execution_append {input : Nat → Nat} {s : State} {h1 : List Event} {m : State}
    (H1 : execution input s h1 m) :
    ∀ {h2 : List Event} {last : State},
      execution input m h2 last → execution input s (h1 ++ h2) last := by
  induction H1 with
  | execution_refl s => intro h2 last H2; exact H2
  | execution_step a s e s' h1 m hstep _ ih =>
      intro h2 last H2
      rw [← emit_event_app]
      exact execution.execution_step a s e s' _ last hstep (ih H2)

/-- Any run that starts like a completed memory-DRF run from the same state
extends to a memory-DRF trace. -/
theorem prefix_drf {input : Nat → Nat} {programs : List Code}
    {reference_trace : List Event} {reference_last : State} {history : List Event}
    {s : State}
    (href : execution input (initial programs) reference_trace reference_last)
    (hdone : finished reference_last) (hdrf : MemDRF reference_trace)
    (hexec : execution input (initial programs) history s) :
    ∃ rest, MemDRF (history ++ rest) := by
  obtain ⟨rest, final, _, _, _, horder⟩ := prefix_agreement hexec _ _ href hdone hdrf
  exact ⟨rest, reorders_memory_drf horder hdrf⟩

/-- A delayed state matches an SC state after the same history: the same
code, the same memory once every pending write is published, pending writes
that are still unpublished in the history, and no two threads with pending
writes to one location. -/
def related (input : Nat → Nat) (history : List Event) (d : DState) (s : State) : Prop :=
  d.dcodes = s.threads ∧
  (∀ a, load input (logical d) a = load input s.memory a) ∧
  (∀ w, w ∈ d.pending → unpublished history w) ∧
  (∀ w1 w2, w1 ∈ d.pending → w2 ∈ d.pending →
    w1.location = w2.location → w1.owner = w2.owner)

/-- Each delayed step is the SC step with the same action and event. -/
theorem dstep_matches {input : Nat → Nat} {programs : List Code}
    {reference_trace : List Event} {reference_last : State}
    (href : execution input (initial programs) reference_trace reference_last)
    (hrefdone : finished reference_last) (hrefdrf : MemDRF reference_trace)
    {history : List Event} {s : State} {d : DState} {a : Action} {e : Option Event}
    {d' : DState}
    (hsso : execution input (initial programs) history s)
    (hrel : related input history d s)
    (hd : dadvance input a d = some (e, d')) :
    ∃ s', advance input a s = some (e, s') ∧
      related input (history ++ emit_event e []) d' s' := by
  obtain ⟨hcodes, hmem, hsupp, hdisj⟩ := hrel
  cases a with
  | Thread tid =>
      simp only [dadvance] at hd
      cases hc : d.dcodes[tid]? with
      | none => simp [hc] at hd
      | some c =>
          cases hstep : step tid input (view tid d) c with
          | none => simp [hc, hstep] at hd
          | some r =>
              obtain ⟨o, mv, c'⟩ := r
              simp only [hc, hstep, Option.some.injEq, Prod.mk.injEq] at hd
              obtain ⟨rfl, rfl⟩ := hd
              rw [hcodes] at hc
              obtain ⟨o', m', c'', hsc⟩ := step_enabled_memory c s.memory hstep
              have hexec1 : execution input (initial programs)
                  (history ++ emit_event (o'.map Event.Memory) [])
                  ⟨m', replace_thread tid c'' s.threads⟩ :=
                execution_append hsso
                  (execution.execution_step _ _ _ _ _ _ (thread_build hc hsc)
                    (execution.execution_refl _))
              obtain ⟨rest, hdrf1⟩ := prefix_drf href hrefdone hrefdrf hexec1
              have hacc := step_access c hstep hsc
              obtain ⟨_, hr, howner, hreplay⟩ := step_replay c hstep
              have hlocal : ∀ acc v, o = some ⟨acc, v⟩ →
                  ∀ w, w ∈ d.pending → w.location = acc.av_index → w.owner = tid := by
                intro acc v ho w hw hloc
                subst ho
                cases o' with
                | none => simp at hacc
                | some o' =>
                    simp only [Option.map_some, Option.some.injEq] at hacc
                    have hown : acc.av_owner = tid := howner ⟨acc, v⟩ rfl
                    by_cases heq : w.owner = tid
                    · exact heq
                    · exfalso
                      apply unpublished_no_conflict (history := history) (rest := rest)
                        (w := w) (o := o') (hsupp w hw) hdrf1
                      · rw [← hacc, hown]
                        exact fun h => heq h.symm
                      · rw [← hacc]
                        exact hloc.symm
              have hread : readable input s.memory o := by
                cases o with
                | none => trivial
                | some obs =>
                    obtain ⟨⟨ow, ix, md⟩, v⟩ := obs
                    cases md with
                    | m_write => trivial
                    | m_read =>
                        show load input s.memory ix = v
                        have hr' : load input (view tid d) ix = v := hr
                        rw [← hr', ← hmem]
                        exact (view_logical input tid d ix (hlocal _ v rfl)).symm
              have hsc2 := hreplay s.memory hread
              rw [hsc2] at hsc
              simp only [Option.some.injEq, Prod.mk.injEq] at hsc
              obtain ⟨rfl, rfl, rfl⟩ := hsc
              refine ⟨⟨effect o s.memory, replace_thread tid c' s.threads⟩,
                thread_build hc hsc2, ?_, ?_, ?_, ?_⟩
              · show replace_thread tid c' d.dcodes = replace_thread tid c' s.threads
                rw [hcodes]
              · intro a
                show load input (publish (buffer o tid d.pending) d.committed) a =
                  load input (effect o s.memory) a
                rw [publish_buffer]
                exact effect_equiv input _ _ o hmem a
              · intro w hw
                have hw' : w ∈ buffer o tid d.pending := hw
                cases o with
                | none => exact unpublished_emit_memory none (hsupp w hw')
                | some obs =>
                    obtain ⟨⟨ow, ix, md⟩, v⟩ := obs
                    cases md with
                    | m_read => exact unpublished_emit_memory (some _) (hsupp w hw')
                    | m_write =>
                        have hw'' : w = ⟨tid, ix, v⟩ ∨ w ∈ d.pending := by
                          simpa [buffer] using hw'
                        rcases hw'' with rfl | hw''
                        · have hown : ow = tid := howner _ rfl
                          subst hown
                          exact ⟨history, [], rfl, fun e hin => by simp at hin⟩
                        · exact unpublished_emit_memory (some _) (hsupp w hw'')
              · intro w1 w2 hw1 hw2 hloc
                have hw1' : w1 ∈ buffer o tid d.pending := hw1
                have hw2' : w2 ∈ buffer o tid d.pending := hw2
                cases o with
                | none => exact hdisj w1 w2 hw1' hw2' hloc
                | some obs =>
                    obtain ⟨⟨ow, ix, md⟩, v⟩ := obs
                    cases md with
                    | m_read => exact hdisj w1 w2 hw1' hw2' hloc
                    | m_write =>
                        have hl := hlocal ⟨ow, ix, m_write⟩ v rfl
                        have h1 : w1 = ⟨tid, ix, v⟩ ∨ w1 ∈ d.pending := by
                          simpa [buffer] using hw1'
                        have h2 : w2 = ⟨tid, ix, v⟩ ∨ w2 ∈ d.pending := by
                          simpa [buffer] using hw2'
                        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
                        · rfl
                        · exact (hl w2 h2 hloc.symm).symm
                        · exact hl w1 h1 hloc
                        · exact hdisj w1 w2 h1 h2 hloc
  | Release i =>
      simp only [dadvance] at hd
      cases harr : arrived i d.dcodes with
      | nil => simp [harr] at hd
      | cons t g =>
          cases hunk : unknown i d.dcodes with
          | cons u us => simp [harr, hunk] at hd
          | nil =>
              simp only [harr, hunk, Option.some.injEq, Prod.mk.injEq] at hd
              obtain ⟨rfl, rfl⟩ := hd
              rw [hcodes] at harr hunk
              have hsc : advance input (Action.Release i) s =
                  some (some (Event.Sync i (t :: g)),
                    ⟨s.memory, release i s.threads⟩) := by
                rw [release_build (by rw [harr]; simp) hunk, harr]
              refine ⟨⟨s.memory, release i s.threads⟩, hsc, ?_⟩
              cases hsync : site_sync i.1 with
              | true =>
                  rw [drelease_sync _ _ hsync]
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · show release i d.dcodes = release i s.threads
                    rw [hcodes]
                  · intro a
                    have hsplit := load_publish_split input (in_group (t :: g)) d.pending
                      d.committed a (by
                        intro w1 w2 hw1 hw2 hloc
                        simp only [in_group, hdisj w1 w2 hw1 hw2 hloc])
                    exact hsplit.trans (hmem a)
                  · intro w hw
                    have hw' : w ∈ d.pending.filter (fun w => !in_group (t :: g) w) := hw
                    obtain ⟨hw'', hout⟩ := List.mem_filter.mp hw'
                    apply unpublished_append (hsupp w hw'')
                    intro e hin _
                    simp only [emit_event, List.mem_singleton] at hin
                    subst hin
                    rintro ⟨_, hin2⟩
                    rw [(in_group_spec _ _).mpr hin2] at hout
                    simp at hout
                  · intro w1 w2 hw1 hw2 hloc
                    have hw1' : w1 ∈ d.pending.filter (fun w => !in_group (t :: g) w) := hw1
                    have hw2' : w2 ∈ d.pending.filter (fun w => !in_group (t :: g) w) := hw2
                    exact hdisj w1 w2 (List.mem_filter.mp hw1').1 (List.mem_filter.mp hw2').1
                      hloc
              | false =>
                  rw [drelease_nosync _ _ hsync]
                  refine ⟨?_, hmem, ?_, hdisj⟩
                  · show release i d.dcodes = release i s.threads
                    rw [hcodes]
                  · intro w hw
                    apply unpublished_append (hsupp w hw)
                    intro e hin _
                    simp only [emit_event, List.mem_singleton] at hin
                    subst hin
                    rintro ⟨hs, _⟩
                    rw [hsync] at hs
                    cases hs

theorem delayed_simulation {input : Nat → Nat} {programs : List Code}
    {reference_trace : List Event} {reference_last : State}
    (href : execution input (initial programs) reference_trace reference_last)
    (hrefdone : finished reference_last) (hrefdrf : MemDRF reference_trace)
    {d : DState} {trace : List Event} {d_last : DState}
    (hdexec : dexecution input d trace d_last) :
    ∀ history s,
      execution input (initial programs) history s → related input history d s →
      ∃ s_last, execution input s trace s_last ∧
        related input (history ++ trace) d_last s_last := by
  induction hdexec with
  | dexecution_refl d =>
      intro history s _ hrel
      exact ⟨s, execution.execution_refl s, by rw [List.append_nil]; exact hrel⟩
  | dexecution_step a d e d' trace d_last hstep _ ih =>
      intro history s hsso hrel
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

/-- Reference memory DRF alone suffices, as for SSO. -/
theorem delayed_agreement_from_drf {programs : List Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : State}
    (hrun : run fuel input programs = some (reference_trace, reference_last))
    (hdrf : MemDRF reference_trace) {trace : List Event} {last : State}
    (hcomp : delayed_completed input programs trace last) :
    same_observations input reference_trace reference_last trace last := by
  obtain ⟨d, hdexec, rfl, hdone⟩ := hcomp
  obtain ⟨_, href, hrefdone⟩ := run_sound hrun
  have hrel0 : related input [] (dinitial programs) (initial programs) :=
    ⟨rfl, fun a => rfl, fun w hw => by simp [dinitial] at hw,
      fun w1 w2 hw1 => by simp [dinitial] at hw1⟩
  obtain ⟨s_last, hsso, hcodes, hmem, _⟩ :=
    delayed_simulation href hrefdone hdrf hdexec [] (initial programs)
      (execution.execution_refl _) hrel0
  have hfin : finished s_last := by
    unfold finished at hdone ⊢
    rw [← hcodes]
    exact hdone
  obtain ⟨hgroups, hreads, hfinal⟩ := agreement_from_drf hrun hdrf hsso hfin
  exact ⟨hgroups, hreads, fun a => (hfinal a).trans (hmem a).symm⟩

/-- The target with delayed visibility meets WarpDRF's guarantee: on a
kernel that meets both conditions, every completed run has the reference's
observations. -/
theorem delayed_agreement (c : ParticipationConfig) : Guarantee c delayed_completed := by
  intro programs fuel input reference_trace reference_last hrun hcond trace last hcomp
  exact delayed_agreement_from_drf hrun hcond.1 hcomp

end WarpDRF
