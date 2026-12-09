import WarpDRF.Check

/-
`src/Warp/Spec.v`. Spec is SIMT-Step's speculative target. SSO fires a
collective only when no thread may still run it. Spec waits only for the
threads known to run it, those whose every path reaches it. It does not wait
for a thread that may still take a branch away from the collective,
SIMT-Step's unknown threads; it bets that such a thread will not come.
SIMT-Step discards a run in which an unknown thread joins the collective's
dynamic block after the firing. We approximate this by letting Spec fire
each instance at most once: a thread that joins late waits at the collective
forever, so the run never completes, and the theorems, which are about
completed runs, never count it. Thread steps are the SSO thread steps.

Spec conforms to neither configuration: on a kernel that is WarpDRF for
both, which threads join a collective depends on the schedule, even in
completed runs.
-/

namespace WarpDRF

open NExp BExp Mode Code NRelOp Action

/- The results compared by `decide` are nested products; finding their
decidable equality needs more than the default instance size. -/
set_option synthInstance.maxSize 1024

/-- A `Break` or `Continue` that leaves the innermost loop around the code. -/
def has_jump : Code → Bool
  | Break => true
  | Continue => true
  | Read _ _ body => has_jump body
  | Prim _ _ _ _ _ _ body => has_jump body
  | Wait _ _ _ _ _ _ body => has_jump body
  | Local _ _ _ body => has_jump body
  | Code.Seq first rest => has_jump first || has_jump rest
  | Cond _ first rest => has_jump first || has_jump rest
  | Write _ _ => false
  | Loop _ => false
  | Iter _ _ _ => false
  | Skip => false
  | Return => false
  | Issue _ _ => false
  | Commit => false
  | Await _ => false

/-- A `Return` anywhere in the code, which ends the thread. -/
def can_return : Code → Bool
  | Return => true
  | Read _ _ body => can_return body
  | Loop body => can_return body
  | Prim _ _ _ _ _ _ body => can_return body
  | Wait _ _ _ _ _ _ body => can_return body
  | Local _ _ _ body => can_return body
  | Code.Seq first rest => can_return first || can_return rest
  | Cond _ first rest => can_return first || can_return rest
  | Iter _ rest body => can_return rest || can_return body
  | Write _ _ => false
  | Break => false
  | Continue => false
  | Skip => false
  | Issue _ _ => false
  | Commit => false
  | Await _ => false

/-- A thread must reach an instance when every path of its remaining code
runs it: a conditional must reach it in both branches, and the code after a
part is reached only if that part can neither jump out nor return. The
threads that must reach a collective are the ones SIMT-Step knows to be in
its dynamic block. -/
def must_reach : Code → Site → List Nat → Bool
  | Read _ _ body, s, v => must_reach body s v
  | Local _ _ _ body, s, v => must_reach body s v
  | Code.Seq first rest, s, v =>
      must_reach first s v ||
      (!has_jump first && !can_return first && must_reach rest s v)
  | Cond _ yes no, s, v => must_reach yes s v && must_reach no s v
  | Loop body, s, v =>
      match v with
      | 0 :: v' => must_reach body s v'
      | _ => false
  | Iter k rest _, s, v =>
      match v with
      | j :: v' => j == k && must_reach rest s v'
      | [] => false
  | Prim n sync full _ _ _ body, s, v =>
      (site_eqb s ⟨n, sync, full⟩ && is_nil v) || must_reach body s v
  | Wait n sync full _ _ _ body, s, v =>
      (site_eqb s ⟨n, sync, full⟩ && is_nil v) || must_reach body s v
  | Write _ _, _, _ => false
  | Break, _, _ => false
  | Continue, _, _ => false
  | Skip, _, _ => false
  | Return, _, _ => false
  | Issue _ _, _, _ => false
  | Commit, _, _ => false
  | Await _, _, _ => false

/-- Threads known to run an instance that have not arrived at it. -/
def absent (i : Instance) (codes : List Code) : List Nat :=
  select (fun c => must_reach c i.1 i.2 && !waits_at i c) codes

structure SpecState where
  base : State
  released : List Instance

def spec_initial (programs : List Code) : SpecState := ⟨initial programs, []⟩

def spec_advance (input : Nat → Nat) (a : Action) (s : SpecState) :
    Option (Option Event × SpecState) :=
  match a with
  | Thread tid =>
      match advance input (Thread tid) s.base with
      | some (e, st') => some (e, ⟨st', s.released⟩)
      | none => none
  | Release i =>
      if s.released.any (instance_eqb i) then none else
      match arrived i s.base.threads, absent i s.base.threads with
      | t :: group, [] =>
          some (some (Event.Sync i (t :: group)),
            ⟨⟨s.base.memory, release i s.base.threads⟩, i :: s.released⟩)
      | _, _ => none

inductive spec_execution (input : Nat → Nat) :
    SpecState → List Event → SpecState → Prop where
  | spec_refl : ∀ s, spec_execution input s [] s
  | spec_step : ∀ a s e s' trace last,
      spec_advance input a s = some (e, s') →
      spec_execution input s' trace last →
      spec_execution input s (emit_event e trace) last

/-- Run a schedule; fails if an action is not enabled. -/
def spec_run (input : Nat → Nat) : List Action → SpecState →
    Option (List Event × SpecState)
  | [], s => some ([], s)
  | a :: rest, s =>
      match spec_advance input a s with
      | some (e, s') =>
          match spec_run input rest s' with
          | some (trace, last) => some (emit_event e trace, last)
          | none => none
      | none => none

theorem spec_run_sound {input : Nat → Nat} : ∀ (schedule : List Action) {s : SpecState}
    {trace : List Event} {last : SpecState},
    spec_run input schedule s = some (trace, last) → spec_execution input s trace last := by
  intro schedule
  induction schedule with
  | nil =>
      intro s trace last hrun
      simp only [spec_run, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact spec_execution.spec_refl _
  | cons a rest ih =>
      intro s trace last hrun
      simp only [spec_run] at hrun
      cases hstep : spec_advance input a s with
      | none => simp [hstep] at hrun
      | some r =>
          obtain ⟨e, s'⟩ := r
          cases hrest : spec_run input rest s' with
          | none => simp [hstep, hrest] at hrun
          | some r' =>
              obtain ⟨tail, final⟩ := r'
              simp only [hstep, hrest, Option.some.injEq, Prod.mk.injEq] at hrun
              obtain ⟨rfl, rfl⟩ := hrun
              exact spec_execution.spec_step a s e s' tail _ hstep (ih hrest)

/-- A Spec run whose trace, summary and released instances are known ends in
a known state. -/
theorem spec_result_final {o : Option (List Event × SpecState)} {trace : List Event}
    {m : Mem} {bs : List Bool} {done : List Instance}
    (h : o.map (fun r => (r.1, summary r.2.base, r.2.released)) =
      some (trace, (m, bs.map some), done)) :
    o = some (trace, ⟨⟨m, bs.map of_final⟩, done⟩) := by
  obtain ⟨⟨t, base, released⟩, rfl, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq] at hr
  obtain ⟨rfl, hbase, rfl⟩ := hr
  rw [state_of_summary hbase]

/-! `single_writer`: both threads read a flag and, when it is zero, meet at
`AddZero`; afterwards thread 0 sets the flag. -/

def zero_input (_ : Nat) : Nat := 0
def flag : Var := Var.variable "flag"

def single_writer : Code :=
  Read flag (NNum 0)
    (Cond (NRel NEquals (NVar flag) (NNum 0))
      (Code.Seq (AddZero 0)
        (Cond (NRel NEquals NTid (NNum 0)) (Write (NNum 0) (NNum 1)) Skip))
      Skip)

def single_writer_reference_trace : List Event :=
  [Event.Memory ⟨av_read 0 0, 0⟩, Event.Memory ⟨av_read 1 0, 0⟩,
   Event.Sync (AddSite 0, []) [0, 1], Event.Memory ⟨av_write 0 0, 1⟩]

/-- The reference orders thread 1's read before thread 0's write through the
collective, which both threads join. -/
theorem single_writer_memory_drf : MemDRF single_writer_reference_trace :=
  drf_check_sound (by decide +kernel)

/-- Under Spec thread 1 may arrive in time: both threads wait when the
collective fires, and the run is the reference run. -/
def on_time_schedule : List Action :=
  [Thread 0, Thread 0, Thread 0, Thread 1, Thread 1, Thread 1, Release (AddSite 0, []),
   Thread 0, Thread 0, Thread 0, Thread 0, Thread 1, Thread 1, Thread 1]

theorem single_writer_on_time :
    ∃ last,
      run 100 zero_input [single_writer, single_writer] =
        some (single_writer_reference_trace, last) ∧
      spec_run zero_input on_time_schedule (spec_initial [single_writer, single_writer]) =
        some (single_writer_reference_trace, ⟨last, [(AddSite 0, [])]⟩) ∧
      finished last :=
  ⟨⟨[(0, 1)], [Skip, Skip]⟩,
    result_final (bs := [true, true]) (by decide +kernel),
    spec_result_final (bs := [true, true]) (by decide +kernel),
    finishedb_spec.mp rfl⟩

/-- Or thread 0 fires the collective alone while thread 1, which has not yet
taken the branch, is unknown. Thread 0 sets the flag; thread 1 then reads 1
and skips the collective, so the bet wins. -/
def early_schedule : List Action :=
  [Thread 0, Thread 0, Thread 0, Release (AddSite 0, []),
   Thread 0, Thread 0, Thread 0, Thread 0, Thread 1, Thread 1]

def early_trace : List Event :=
  [Event.Memory ⟨av_read 0 0, 0⟩, Event.Sync (AddSite 0, []) [0],
   Event.Memory ⟨av_write 0 0, 1⟩, Event.Memory ⟨av_read 1 0, 1⟩]

theorem single_writer_early :
    ∃ last,
      spec_run zero_input early_schedule (spec_initial [single_writer, single_writer]) =
        some (early_trace, last) ∧ finished last.base :=
  ⟨⟨⟨[(0, 1)], [Skip, Skip]⟩, [(AddSite 0, [])]⟩,
    spec_result_final (bs := [true, true]) (by decide +kernel),
    finishedb_spec.mp rfl⟩

/-- In the reference both threads join the collective, so `single_writer` is
WarpDRF for either configuration. -/
theorem single_writer_full_warp :
    UnambiguousParticipation ParticipationConfig.FullWarp [single_writer, single_writer]
      single_writer_reference_trace := by
  intro i group hin
  simp [single_writer_reference_trace] at hin
  obtain ⟨rfl, rfl⟩ := hin
  exact ⟨by decide, by decide, by decide, rfl⟩

theorem single_writer_conditions (c : ParticipationConfig) {fuel : Nat}
    {reference_last : State}
    (hrun : run fuel zero_input [single_writer, single_writer] =
      some (single_writer_reference_trace, reference_last)) :
    conditions c [single_writer, single_writer] single_writer_reference_trace := by
  refine ⟨single_writer_memory_drf, ?_⟩
  cases c with
  | FullWarp => exact single_writer_full_warp
  | StructuredPartial =>
      exact reference_structured_partial hrun
        (fun i group hin _ => (single_writer_full_warp i group hin).2.2.2)

/-- `single_writer` is WarpDRF for either configuration, yet under Spec the
group of its collective is not fixed: the reference and one completed Spec
run form `[0, 1]`, and another completed Spec run forms `[0]` and disagrees
with the reference. -/
theorem spec_grouping_depends_on_schedule (c : ParticipationConfig) :
    ∃ programs fuel input reference_trace reference_last,
      run fuel input programs = some (reference_trace, reference_last) ∧
      conditions c programs reference_trace ∧
      groups_at (AddSite 0, []) reference_trace = [[0, 1]] ∧
      (∃ trace last,
        spec_execution input (spec_initial programs) trace last ∧ finished last.base ∧
        groups_at (AddSite 0, []) trace = [[0, 1]] ∧
        same_observations input reference_trace reference_last trace last.base) ∧
      (∃ trace last,
        spec_execution input (spec_initial programs) trace last ∧ finished last.base ∧
        groups_at (AddSite 0, []) trace = [[0]] ∧
        ¬ same_observations input reference_trace reference_last trace last.base) := by
  obtain ⟨reference_last, hrun, hon_time, hdone⟩ := single_writer_on_time
  obtain ⟨last, hearly, hearly_done⟩ := single_writer_early
  refine ⟨[single_writer, single_writer], 100, zero_input, single_writer_reference_trace,
    reference_last, hrun, single_writer_conditions c hrun, by decide, ?_, ?_⟩
  · exact ⟨single_writer_reference_trace, ⟨reference_last, [(AddSite 0, [])]⟩,
      spec_run_sound _ hon_time, hdone, by decide, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · refine ⟨early_trace, last, spec_run_sound _ hearly, hearly_done, by decide, ?_⟩
    intro hsame
    exact absurd (hsame.1 (AddSite 0, [])) (by decide)

/-- A completed Spec run; `last` is its final state. -/
def spec_completed (input : Nat → Nat) (programs : List Code) (trace : List Event)
    (last : State) : Prop :=
  ∃ s, spec_execution input (spec_initial programs) trace s ∧
    finished s.base ∧ last = s.base

/-- So the guarantee `sso_agreement` proves for SSO does not hold for Spec,
in either configuration. -/
theorem warpdrf_fails_under_spec (c : ParticipationConfig) :
    ¬ Guarantee c spec_completed := by
  intro hagree
  obtain ⟨programs, fuel, input, reference_trace, reference_last, hrun, hconditions, _, _,
    trace, last, hexec, hdone, _, hdiffer⟩ := spec_grouping_depends_on_schedule c
  exact hdiffer (hagree programs fuel input reference_trace reference_last hrun
    hconditions trace last.base ⟨last, hexec, hdone, rfl⟩)

/-- Spec still waits for a thread known to run the collective. In `late`,
each thread writes its own cell and then calls `AddZero`, with no branch
between: Spec cannot fire the collective with thread 0 alone. -/
def late : Code := Code.Seq (Write NTid (NNum 1)) (AddZero 0)

theorem late_waits :
    spec_run zero_input [Thread 0, Thread 0, Thread 0, Release (AddSite 0, [])]
      (spec_initial [late, late]) = none :=
  eq_none_of_isSome (by decide +kernel)

end WarpDRF
