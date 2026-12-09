import WarpDRF.Delayed
import WarpDRF.Check

/-
`src/Warp/Tests.v`. Example kernels. Each statement about every completed
execution follows from one reference run, evaluated in the kernel, and the
agreement theorem.
-/

namespace WarpDRF.Tests

open NExp BExp Mode Code NBinOp NRelOp Action

/- The results compared by `decide` are nested products; finding their
decidable equality needs more than the default instance size. -/
set_option synthInstance.maxSize 1024

def zero_input (_ : Nat) : Nat := 0
def tid_is (n : Nat) : BExp := NRel NEquals NTid (NNum n)
def tid_below (n : Nat) : BExp := NRel NLt NTid (NNum n)
def plus1 (e : NExp) : NExp := NBin NPlus e (NNum 1)

/-- Each thread keeps its loop counters in its own memory cells. -/
def counter : NExp := NBin NPlus (NNum 10) NTid
def inner_counter : NExp := NBin NPlus (NNum 20) NTid
def i_var : Var := Var.variable "i"
def j_var : Var := Var.variable "j"

/-- A completed, conflict-free reference run fixes the group of an instance
in every completed execution. -/
theorem group_in_every_execution (fuel : Nat) {programs : List Code} {i : Instance}
    {expected : List (List Nat)}
    (h : (run fuel zero_input programs).map
      (fun r => (conflict_free r.1, groups_at i r.1)) = some (true, expected))
    {trace : List Event} {last : State}
    (hexec : execution zero_input (initial programs) trace last) (hdone : finished last) :
    groups_at i trace = expected := by
  obtain ⟨⟨reference_trace, reference_last⟩, hrun, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq] at hr
  rw [← (agreement_from_drf hrun (conflict_free_drf hr.1) hexec hdone).1 i]
  exact hr.2

/-! Loop-free programs. -/

/-- Threads 0 and 1 meet at barrier 1; inside, thread 0 alone runs barrier 2;
all three threads meet at barrier 3. Each site gets its own group. -/
def nested : Code :=
  Code.Seq
    (Cond (tid_below 2) (Code.Seq (Barrier 1) (Cond (tid_is 0) (Barrier 2) Skip)) Skip)
    (Barrier 3)

theorem nested_groups : ∀ trace last,
    execution zero_input (initial [nested, nested, nested]) trace last → finished last →
    groups_at (BarrierSite 1, []) trace = [[0, 1]] ∧
    groups_at (BarrierSite 2, []) trace = [[0]] ∧
    groups_at (BarrierSite 3, []) trace = [[0, 1, 2]] :=
  fun _ _ hexec hdone =>
    ⟨group_in_every_execution 100 (by decide +kernel) hexec hdone,
     group_in_every_execution 100 (by decide +kernel) hexec hdone,
     group_in_every_execution 100 (by decide +kernel) hexec hdone⟩

/-- Two independent collectives: the halves of the warp meet at different
sites, whatever order the releases happen in. -/
def halves : Code := Cond (tid_below 2) (Barrier 1) (Barrier 2)

theorem halves_groups : ∀ trace last,
    execution zero_input (initial [halves, halves, halves, halves]) trace last →
    finished last →
    groups_at (BarrierSite 1, []) trace = [[0, 1]] ∧
    groups_at (BarrierSite 2, []) trace = [[2, 3]] :=
  fun _ _ hexec hdone =>
    ⟨group_in_every_execution 100 (by decide +kernel) hexec hdone,
     group_in_every_execution 100 (by decide +kernel) hexec hdone⟩

/-- Thread 0 publishes x and meets thread 1 at barrier 1; thread 1 then meets
thread 2 at barrier 2, and thread 2 reads x. No collective contains both
threads 0 and 2: the write reaches the read only through the relay, which is
why condition 1 uses the transitive happens-before. -/
def relay : List Code :=
  [Code.Seq (Write (NNum 0) (NNum 1)) (Barrier 1),
   Code.Seq (Barrier 1) (Barrier 2),
   Code.Seq (Barrier 2) (Read (Var.variable "r") (NNum 0) Skip)]

def relay_trace : List Event :=
  [Event.Memory ⟨av_write 0 0, 1⟩,
   Event.Sync (BarrierSite 1, []) [0, 1],
   Event.Sync (BarrierSite 2, []) [1, 2],
   Event.Memory ⟨av_read 2 0, 1⟩]

theorem relay_reference :
    ∃ last, run 100 zero_input relay = some (relay_trace, last) ∧ finished last :=
  run_reference (by decide +kernel)

theorem relay_memory_drf : MemDRF relay_trace := drf_check_sound (by decide +kernel)

theorem relay_reads_published_value : ∀ trace last,
    execution zero_input (initial relay) trace last → finished last →
    read_history 2 trace = [⟨av_read 2 0, 1⟩] := by
  intro trace last hexec hdone
  obtain ⟨reference_last, hrun, _⟩ := relay_reference
  rw [← (agreement_from_drf hrun relay_memory_drf hexec hdone).2.1 2]
  decide

/-- Two threads wait at different sites, each still able to reach the
other's: neither release is ever enabled, so SSO reports the deadlock. -/
def crossed : List Code :=
  [Code.Seq (Barrier 1) (Barrier 2), Code.Seq (Barrier 2) (Barrier 1)]

theorem crossed_reference_fails : run 100 zero_input crossed = none :=
  eq_none_of_isSome (by decide +kernel)

/-- A run stays within states satisfying `P`; if none of them is finished, no
run finishes. -/
theorem never_finishes (P : State → Prop) (input : Nat → Nat)
    (hnot : ∀ s, P s → ¬ finished s)
    (hclosed : ∀ s a e s', P s → advance input a s = some (e, s') → P s')
    {s : State} {trace : List Event} {last : State} (hs : P s)
    (hexec : execution input s trace last) : ¬ finished last := by
  induction hexec with
  | execution_refl s => exact hnot s hs
  | execution_step a s e s' trace last hstep _ ih => exact ih (hclosed _ _ _ _ hs hstep)

/-- A thread that has arrived at `Barrier n`. -/
def arrived_at (n : Nat) : Code := Wait n true false (fun _ _ => 0) [] unused Skip

/-- Each thread is before or at its first barrier. -/
def crossed_state (s : State) : Prop :=
  ∃ x y, s.threads = [x, y] ∧
    (x = Code.Seq (Barrier 1) (Barrier 2) ∨ x = Code.Seq (arrived_at 1) (Barrier 2)) ∧
    (y = Code.Seq (Barrier 2) (Barrier 1) ∨ y = Code.Seq (arrived_at 2) (Barrier 1))

theorem crossed_closed : ∀ s a e s',
    crossed_state s → advance zero_input a s = some (e, s') → crossed_state s' := by
  intro s a e s' ⟨x, y, hthreads, hx, hy⟩ hstep
  cases a with
  | Thread tid =>
      obtain ⟨c, o, m', c', hc, hthread, _, rfl⟩ := thread_view hstep
      rw [hthreads] at hc
      rcases tid with _ | _ | tid
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
        subst hc
        rcases hx with rfl | rfl
        · have hs : step 0 zero_input s.memory (Code.Seq (Barrier 1) (Barrier 2)) =
              some (none, s.memory, Code.Seq (arrived_at 1) (Barrier 2)) := rfl
          rw [hs] at hthread
          simp only [Option.some.injEq, Prod.mk.injEq] at hthread
          obtain ⟨rfl, rfl, rfl⟩ := hthread
          refine ⟨Code.Seq (arrived_at 1) (Barrier 2), y, ?_, Or.inr rfl, hy⟩
          show replace_thread 0 _ s.threads = _
          rw [hthreads]
          rfl
        · have hs : step 0 zero_input s.memory (Code.Seq (arrived_at 1) (Barrier 2)) =
              none := rfl
          rw [hs] at hthread
          cases hthread
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hc
        subst hc
        rcases hy with rfl | rfl
        · have hs : step 1 zero_input s.memory (Code.Seq (Barrier 2) (Barrier 1)) =
              some (none, s.memory, Code.Seq (arrived_at 2) (Barrier 1)) := rfl
          rw [hs] at hthread
          simp only [Option.some.injEq, Prod.mk.injEq] at hthread
          obtain ⟨rfl, rfl, rfl⟩ := hthread
          refine ⟨x, Code.Seq (arrived_at 2) (Barrier 1), ?_, hx, Or.inr rfl⟩
          show replace_thread 1 _ s.threads = _
          rw [hthreads]
          rfl
        · have hs : step 1 zero_input s.memory (Code.Seq (arrived_at 2) (Barrier 1)) =
              none := rfl
          rw [hs] at hthread
          cases hthread
      · simp at hc
  | Release i =>
      obtain ⟨harrived, hunknown, _, _⟩ := release_view hstep
      exfalso
      rw [hthreads] at harrived hunknown
      by_cases h1 : i = (⟨1, true, false⟩, [])
      · subst h1
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> revert hunknown <;> decide
      · by_cases h2 : i = (⟨2, true, false⟩, [])
        · subst h2
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> revert hunknown <;>
            decide
        · refine harrived (select_nil.mpr (fun t c hc => ?_))
          rcases t with _ | _ | t
          · simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
            subst hc
            rcases hx with rfl | rfl
            · rfl
            · exact instance_eqb_false.mpr h1
          · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq] at hc
            subst hc
            rcases hy with rfl | rfl
            · rfl
            · exact instance_eqb_false.mpr h2
          · simp at hc

theorem crossed_never_finishes : ∀ trace last,
    ¬ (execution zero_input (initial crossed) trace last ∧ finished last) := by
  intro trace last ⟨hexec, hdone⟩
  refine never_finishes crossed_state zero_input ?_ crossed_closed ?_ hexec hdone
  · intro s ⟨x, y, hthreads, hx, _⟩ hfinished
    have hfx := hfinished x (by rw [hthreads]; simp)
    rcases hx with rfl | rfl <;> rcases hfx with h | h <;> cases h
  · exact ⟨_, _, rfl, Or.inl rfl, Or.inl rfl⟩

/-- One conditional per thread and one collective in its true branch: only
thread 0 meets at `AddZero`. (`partial` is a keyword in Lean, hence the
quotes.) -/
def «partial» : Code := Cond (tid_is 0) (AddZero 0) Skip

theorem partial_reference :
    ∃ last,
      run 100 zero_input [«partial», «partial», «partial»] =
        some ([Event.Sync (AddSite 0, []) [0]], last) ∧
      finished last :=
  run_reference (by decide +kernel)

theorem partial_groups : ∀ trace last,
    execution zero_input (initial [«partial», «partial», «partial»]) trace last →
    finished last →
    groups_at (AddSite 0, []) trace = [[0]] :=
  fun _ _ hexec hdone => group_in_every_execution 100 (by decide +kernel) hexec hdone

/-- Two `AddZero` calls in one thread's code, with different labels, are two
collectives, each met by both threads. -/
def two_adds : Code := Code.Seq (AddZero 0) (AddZero 1)

theorem two_adds_groups : ∀ trace last,
    execution zero_input (initial [two_adds, two_adds]) trace last → finished last →
    groups_at (AddSite 0, []) trace = [[0, 1]] ∧
    groups_at (AddSite 1, []) trace = [[0, 1]] :=
  fun _ _ hexec hdone =>
    ⟨group_in_every_execution 100 (by decide +kernel) hexec hdone,
     group_in_every_execution 100 (by decide +kernel) hexec hdone⟩

/-! Primitive results and memory ordering. -/

theorem memory_in_every_execution (fuel : Nat) {programs : List Code}
    {address expected : Nat}
    (h : (run fuel zero_input programs).map
      (fun r => (conflict_free r.1, load zero_input r.2.memory address)) =
      some (true, expected))
    {trace : List Event} {last : State}
    (hexec : execution zero_input (initial programs) trace last) (hdone : finished last) :
    load zero_input last.memory address = expected := by
  obtain ⟨⟨reference_trace, reference_last⟩, hrun, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq] at hr
  rw [← (agreement_from_drf hrun (conflict_free_drf hr.1) hexec hdone).2.2 address]
  exact hr.2

def sum_values (values : List (Nat × List Nat)) (_ : Nat) : Nat :=
  values.foldr (fun p total => p.2.headD 0 + total) 0

def total : Var := Var.variable "total"

/-- Each thread adds tid + 1 with a reduction that does not order memory,
and thread 0 stores the sum it receives. -/
def reduce : Code :=
  Prim 0 false false sum_values [plus1 NTid] total
    (Cond (tid_is 0) (Write (NNum 0) (NVar total)) Skip)

theorem reduce_result : ∀ trace last,
    execution zero_input (initial [reduce, reduce, reduce]) trace last → finished last →
    load zero_input last.memory 0 = 6 :=
  fun _ _ hexec hdone => memory_in_every_execution 100 (by decide +kernel) hexec hdone

/-- Thread 0 writes a cell, both threads meet at a primitive, and thread 1
then reads the cell. A primitive that orders memory orders the write before
the read; one that does not leaves them racing. -/
def handoff (sync : Bool) : List Code :=
  [Code.Seq (Write (NNum 0) (NNum 1)) (Prim 0 sync false (fun _ _ => 0) [] unused Skip),
   Prim 0 sync false (fun _ _ => 0) [] unused (Read (Var.variable "r") (NNum 0) Skip)]

def handoff_trace (sync : Bool) : List Event :=
  [Event.Memory ⟨av_write 0 0, 1⟩, Event.Sync (⟨0, sync, false⟩, []) [0, 1],
   Event.Memory ⟨av_read 1 0, 1⟩]

theorem handoff_reference : ∀ sync,
    ∃ last, run 100 zero_input (handoff sync) = some (handoff_trace sync, last) ∧
      finished last := by
  intro sync
  cases sync <;> exact run_reference (by decide +kernel)

theorem sync_handoff_drf : MemDRF (handoff_trace true) :=
  drf_check_sound (by decide +kernel)

theorem sync_handoff_reads : ∀ trace last,
    execution zero_input (initial (handoff true)) trace last → finished last →
    read_history 1 trace = [⟨av_read 1 0, 1⟩] := by
  intro trace last hexec hdone
  obtain ⟨reference_last, hrun, _⟩ := handoff_reference true
  rw [← (agreement_from_drf hrun sync_handoff_drf hexec hdone).2.1 1]
  decide

/-- A chain of happens-before steps starts with one. -/
theorem hb_first {trace : List Event} {i j : Nat} (h : hb trace i j) :
    ∃ y, hb_step trace i y := by
  induction h with
  | single hstep => exact ⟨_, hstep⟩
  | tail _ _ ih => exact ih

theorem nosync_handoff_race : ¬ MemDRF (handoff_trace false) := by
  intro hdrf
  have hconflict : Conflict (av_write 0 0) (av_read 1 0) :=
    Conflict.conflict_l (by decide) rfl rfl
  have hno : ∀ y, ¬ hb_step (handoff_trace false) 0 y := by
    rintro y ⟨hlt, e, f, t, he, hf, het, hft⟩
    simp only [handoff_trace, List.getElem?_cons_zero, Option.some.injEq] at he
    subst he
    have ht : t = 0 := (show (0 : Nat) = t from het).symm
    subst ht
    rcases y with _ | _ | _ | y
    · omega
    · simp only [handoff_trace, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hf
      subst hf
      exact absurd hft.1 (by decide)
    · simp only [handoff_trace, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hf
      subst hf
      exact absurd (show (1 : Nat) = 0 from hft) (by decide)
    · simp [handoff_trace] at hf
  rcases hdrf 0 2 ⟨av_write 0 0, 1⟩ ⟨av_read 1 0, 1⟩ rfl rfl hconflict with hhb | hhb
  · obtain ⟨y, hstep⟩ := hb_first hhb
    exact hno y hstep
  · have := hb_lt hhb
    omega

/-- Under delayed visibility (`Delayed`), a write stays pending until its
thread takes part in a primitive that orders memory. On the same schedule,
the handoff without ordering reads the stale 0 where SSO reads 1; with
ordering, every completed run reads 1, as under SSO. -/
def handoff_schedule (sync : Bool) : List Action :=
  [Thread 0, Thread 0, Thread 0, Thread 1, Release (⟨0, sync, false⟩, []),
   Thread 1, Thread 1, Thread 0]

theorem nosync_handoff_delayed_stale : ∃ trace last,
    delayed_completed zero_input (handoff false) trace last ∧
    read_history 1 trace = [⟨av_read 1 0, 0⟩] ∧
    read_history 1 (handoff_trace false) = [⟨av_read 1 0, 1⟩] := by
  have h : (drun zero_input (handoff_schedule false) (dinitial (handoff false))).map
      (fun r => (read_history 1 r.1, finishedb ⟨Mem.empty, r.2.dcodes⟩)) =
      some ([⟨av_read 1 0, 0⟩], true) := by decide +kernel
  obtain ⟨⟨trace, d⟩, hrun, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq] at hr
  exact ⟨trace, ⟨logical d, d.dcodes⟩,
    ⟨d, drun_sound _ hrun, rfl, finishedb_spec.mp hr.2⟩, hr.1, by decide⟩

theorem sync_handoff_delayed_reads : ∀ trace last,
    delayed_completed zero_input (handoff true) trace last →
    read_history 1 trace = [⟨av_read 1 0, 1⟩] := by
  intro trace last hdone
  obtain ⟨reference_last, hrun, _⟩ := handoff_reference true
  rw [← (delayed_agreement_from_drf hrun sync_handoff_drf hdone).2.1 1]
  decide

/-- A primitive with two arguments: each thread supplies tid and tid + 1,
and every participant receives the sum of the products; thread 0 stores it. -/
def dot_values (values : List (Nat × List Nat)) (_ : Nat) : Nat :=
  values.foldr (fun p total =>
    match p.2 with
    | [a, b] => a * b + total
    | _ => total) 0

def dot : Code :=
  Prim 0 false false dot_values [NTid, plus1 NTid] total
    (Cond (tid_is 0) (Write (NNum 0) (NVar total)) Skip)

theorem dot_result : ∀ trace last,
    execution zero_input (initial [dot, dot, dot]) trace last → finished last →
    load zero_input last.memory 0 = 8 :=
  fun _ _ hexec hdone => memory_in_every_execution 100 (by decide +kernel) hexec hdone

/-- A primitive that requires the whole warp (req(p) = full), run by thread 0
alone: the structured partial configuration rejects the kernel. -/
def lone_full : Code :=
  Cond (tid_is 0) (Prim 0 true true (fun _ _ => 0) [] unused Skip) Skip

theorem lone_full_rejected : ∀ trace last,
    run 100 zero_input [lone_full, lone_full] = some (trace, last) →
    ¬ UnambiguousParticipation ParticipationConfig.StructuredPartial
      [lone_full, lone_full] trace := by
  intro trace last hrun hpart
  have h : (run 100 zero_input [lone_full, lone_full]).map (fun r => r.1) =
      some [Event.Sync (⟨0, true, true⟩, []) [0]] := by decide +kernel
  rw [hrun] at h
  simp only [Option.map_some, Option.some.injEq] at h
  subst h
  have hfull := (hpart (⟨0, true, true⟩, []) [0] (by simp)).2.2.2
  exact absurd (hfull rfl) (by decide)

/-! Local statements, return and switch. -/

def double : Var := Var.variable "double"

/-- Each thread computes double := 2 * tid locally and stores it in its own
cell. -/
def doubled : Code :=
  Local double (fun vs => 2 * vs.headD 0) [NTid] (Write NTid (NVar double))

theorem doubled_result : ∀ trace last,
    execution zero_input (initial [doubled, doubled, doubled]) trace last →
    finished last →
    load zero_input last.memory 2 = 4 :=
  fun _ _ hexec hdone => memory_in_every_execution 100 (by decide +kernel) hexec hdone

/-- Thread 1 returns before the barrier, so barrier 1 is met by threads 0
and 2 in every completed execution. -/
def early_return : Code := Code.Seq (Cond (tid_is 1) Return Skip) (Barrier 1)

theorem early_return_groups : ∀ trace last,
    execution zero_input (initial [early_return, early_return, early_return]) trace last →
    finished last →
    groups_at (BarrierSite 1, []) trace = [[0, 2]] :=
  fun _ _ hexec hdone => group_in_every_execution 100 (by decide +kernel) hexec hdone

/-- Each thread picks a barrier by its thread identifier. -/
def switched : Code := Switch NTid [(0, Barrier 1), (1, Barrier 2)] (Barrier 3)

theorem switch_groups : ∀ trace last,
    execution zero_input (initial [switched, switched, switched]) trace last →
    finished last →
    groups_at (BarrierSite 1, []) trace = [[0]] ∧
    groups_at (BarrierSite 2, []) trace = [[1]] ∧
    groups_at (BarrierSite 3, []) trace = [[2]] :=
  fun _ _ hexec hdone =>
    ⟨group_in_every_execution 100 (by decide +kernel) hexec hdone,
     group_in_every_execution 100 (by decide +kernel) hexec hdone,
     group_in_every_execution 100 (by decide +kernel) hexec hdone⟩

/-! Loops. -/

/-- Thread 1 breaks out of the loop from inside a conditional. Thread 0 meets
no one at barrier 1: thread 1 can no longer reach it. After the loop both
meet at barrier 2. An unknown set must drop the thread that broke out. -/
def break_early : Code :=
  Code.Seq (Loop (Code.Seq (Cond (tid_is 1) Break Skip) (Code.Seq (Barrier 1) Break)))
    (Barrier 2)

def break_trace : List Event :=
  [Event.Sync (BarrierSite 1, [0]) [0], Event.Sync (BarrierSite 2, []) [0, 1]]

theorem break_reference :
    ∃ last, run 200 zero_input [break_early, break_early] = some (break_trace, last) ∧
      finished last :=
  run_reference (by decide +kernel)

theorem break_groups : ∀ trace last,
    execution zero_input (initial [break_early, break_early]) trace last → finished last →
    groups_at (BarrierSite 1, [0]) trace = [[0]] ∧
    groups_at (BarrierSite 2, []) trace = [[0, 1]] :=
  fun _ _ hexec hdone =>
    ⟨group_in_every_execution 200 (by decide +kernel) hexec hdone,
     group_in_every_execution 200 (by decide +kernel) hexec hdone⟩

/-- Thread 1 skips the rest of iteration 0 with `Continue`. Once it is in
iteration 1 it can no longer reach barrier 1 of iteration 0, so thread 0
meets no one there. -/
def continue_body : Code :=
  Read i_var counter
    (Cond (NRel NLt (NVar i_var) (NNum 1))
      (Code.Seq (Write counter (plus1 (NVar i_var)))
        (Code.Seq (Cond (tid_is 1) Continue Skip) (Barrier 1)))
      Break)

def continue_early : Code := Code.Seq (Loop continue_body) (Barrier 2)

theorem continue_groups : ∀ trace last,
    execution zero_input (initial [continue_early, continue_early]) trace last →
    finished last →
    groups_at (BarrierSite 1, [0]) trace = [[0]] ∧
    groups_at (BarrierSite 2, []) trace = [[0, 1]] :=
  fun _ _ hexec hdone =>
    ⟨group_in_every_execution 200 (by decide +kernel) hexec hdone,
     group_in_every_execution 200 (by decide +kernel) hexec hdone⟩

/-- Thread 1 leaves in iteration 0, thread 0 in iteration 1. The collective
after the loop waits for thread 0, which may still reach it, so both meet
there in every schedule. -/
def exit_body : Code :=
  Code.Seq (Cond (tid_is 1) Break Skip)
    (Read i_var counter
      (Cond (NRel NLt (NVar i_var) (NNum 1)) (Write counter (plus1 (NVar i_var))) Break))

def split_exit : Code := Code.Seq (Loop exit_body) (Barrier 2)

theorem split_exit_groups : ∀ trace last,
    execution zero_input (initial [split_exit, split_exit]) trace last → finished last →
    groups_at (BarrierSite 2, []) trace = [[0, 1]] :=
  fun _ _ hexec hdone => group_in_every_execution 200 (by decide +kernel) hexec hdone

/-- Thread t runs t + 1 iterations with a barrier in each: iteration k of the
barrier is its own dynamic block, met by the threads still iterating. -/
def iterations_body : Code :=
  Read i_var counter
    (Cond (NRel NLe (NVar i_var) NTid)
      (Code.Seq (Write counter (plus1 (NVar i_var))) (Barrier 1))
      Break)

def iterations : Code := Loop iterations_body

theorem iteration_groups : ∀ trace last,
    execution zero_input (initial [iterations, iterations, iterations]) trace last →
    finished last →
    groups_at (BarrierSite 1, [0]) trace = [[0, 1, 2]] ∧
    groups_at (BarrierSite 1, [1]) trace = [[1, 2]] ∧
    groups_at (BarrierSite 1, [2]) trace = [[2]] :=
  fun _ _ hexec hdone =>
    ⟨group_in_every_execution 500 (by decide +kernel) hexec hdone,
     group_in_every_execution 500 (by decide +kernel) hexec hdone,
     group_in_every_execution 500 (by decide +kernel) hexec hdone⟩

/-- Nested loops: two outer iterations, each with one inner iteration. A
barrier in the inner loop is named by both counts, outermost first; the
barrier after the inner loop by the outer count alone. -/
def inner_body : Code :=
  Read j_var inner_counter
    (Cond (NRel NLt (NVar j_var) (NNum 1))
      (Code.Seq (Write inner_counter (plus1 (NVar j_var))) (Barrier 2))
      Break)

def outer_body : Code :=
  Read i_var counter
    (Cond (NRel NLt (NVar i_var) (NNum 2))
      (Code.Seq (Write counter (plus1 (NVar i_var)))
        (Code.Seq (Write inner_counter (NNum 0))
          (Code.Seq (Loop inner_body) (Barrier 3))))
      Break)

def nested_loops : Code := Loop outer_body

theorem nested_loop_groups : ∀ trace last,
    execution zero_input (initial [nested_loops, nested_loops]) trace last →
    finished last →
    groups_at (BarrierSite 2, [0, 0]) trace = [[0, 1]] ∧
    groups_at (BarrierSite 3, [0]) trace = [[0, 1]] ∧
    groups_at (BarrierSite 2, [1, 0]) trace = [[0, 1]] ∧
    groups_at (BarrierSite 3, [1]) trace = [[0, 1]] :=
  fun _ _ hexec hdone =>
    ⟨group_in_every_execution 500 (by decide +kernel) hexec hdone,
     group_in_every_execution 500 (by decide +kernel) hexec hdone,
     group_in_every_execution 500 (by decide +kernel) hexec hdone,
     group_in_every_execution 500 (by decide +kernel) hexec hdone⟩

/-- The reference run rejects a thread whose code contains the same
collective twice. -/
theorem repeated_site_rejected :
    run 100 zero_input [Loop (Code.Seq (Barrier 0) (Code.Seq (Barrier 0) Break))] = none :=
  eq_none_of_isSome (by decide +kernel)

end WarpDRF.Tests
