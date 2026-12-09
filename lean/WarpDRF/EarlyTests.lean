import WarpDRF.Early
import WarpDRF.Explore
import WarpDRF.BarriersTests

/-
Example kernels with early visibility (`Early`). No Rocq counterpart.

A kernel with a race shows what the machine adds: in one of its executions
a thread sees the second of two writes and misses the first, which it does
in no execution with stores visible at once and in none with stores that
stay pending. Two writes to one cell become visible in their order only.
An accepted kernel has the reads of its reference run, on one warp and on
the device with the barrier of PTX, and both have executions in which a
write is visible early.
-/

namespace WarpDRF.Tests

open NExp BExp Mode Code NBinOp NRelOp Action

set_option synthInstance.maxSize 1024

/-! One warp: a later write overtakes an earlier one. -/

/-- Thread 0 writes cell 0 and then cell 1; thread 1 reads cell 1 and then
cell 0. Nothing orders the two threads. -/
def overtake : List Code :=
  [Code.Seq (Write (NNum 0) (NNum 1)) (Write (NNum 1) (NNum 1)),
   Read (Var.variable "a") (NNum 1) (Read (Var.variable "b") (NNum 0) Skip)]

/-- Thread 1 sees the second write and misses the first. -/
def overtaken : List Observation := [⟨av_read 1 1, 1⟩, ⟨av_read 1 0, 0⟩]

/-- The second write becomes visible while the first is pending. -/
theorem overtake_early : ∃ trace last,
    early_completed zero_input overtake trace last ∧ read_history 1 trace = overtaken := by
  have h : (erun zero_input
      [EAction.Step (Thread 0), EAction.Step (Thread 0), EAction.Step (Thread 0),
       EAction.Publish 0, EAction.Step (Thread 1), EAction.Step (Thread 1)]
      (dinitial overtake)).map
      (fun r => (read_history 1 r.1, finishedb ⟨Mem.empty, r.2.dcodes⟩)) =
      some (overtaken, true) := by decide +kernel
  obtain ⟨⟨trace, d⟩, hrun, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq] at hr
  exact ⟨trace, ⟨logical d, d.dcodes⟩,
    ⟨d, erun_sound _ hrun, rfl, finishedb_spec.mp hr.2⟩, hr.1⟩

/-- With stores visible at once, the first write is visible whenever the
second is. -/
theorem overtake_never_immediate : ∀ trace last,
    execution zero_input (initial overtake) trace last → finished last →
    read_history 1 trace ≠ overtaken := by
  intro trace last hexec hdone
  have h := every_completed_sound (fuel := 5)
    (p := fun t => read_history 1 t != overtaken) (by decide +kernel) hexec hdone
  simpa using h

/-- With stores that stay pending, thread 1 sees neither write. -/
theorem overtake_never_delayed : ∀ trace last,
    delayed_completed zero_input overtake trace last →
    read_history 1 trace ≠ overtaken := by
  intro trace last hdone
  have h := every_delayed_completed_sound (fuel := 5)
    (p := fun t => read_history 1 t != overtaken) (by decide +kernel) hdone
  simpa using h

/-! One warp: the writes to one cell keep their order. -/

/-- One thread writes cell 0 twice. -/
def twice : List Code := [Code.Seq (Write (NNum 0) (NNum 1)) (Write (NNum 0) (NNum 2))]

/-- After both writes, the second cannot become visible while the first is
pending. In their order both can, and the cell holds the second. -/
theorem twice_in_order :
    (erun zero_input
      [EAction.Step (Thread 0), EAction.Step (Thread 0), EAction.Step (Thread 0),
       EAction.Publish 0] (dinitial twice)).isNone = true ∧
    (erun zero_input
      [EAction.Step (Thread 0), EAction.Step (Thread 0), EAction.Step (Thread 0),
       EAction.Publish 1, EAction.Publish 0] (dinitial twice)).map
      (fun r => (load zero_input r.2.committed 0, r.2.pending.length)) = some (2, 0) := by
  decide +kernel

/-! One warp: an accepted kernel. -/

theorem sync_handoff_early_reads : ∀ trace last,
    early_completed zero_input (handoff true) trace last →
    read_history 1 trace = [⟨av_read 1 0, 1⟩] := by
  intro trace last hdone
  obtain ⟨reference_last, hrun, _⟩ := handoff_reference true
  rw [← (early_agreement_from_drf hrun sync_handoff_drf hdone).2.1 1]
  decide

/-- One such execution: the write is visible before the primitive that
would publish it. -/
theorem sync_handoff_early_run :
    ∃ trace last, early_completed zero_input (handoff true) trace last := by
  have h : (erun zero_input
      [EAction.Step (Thread 0), EAction.Publish 0, EAction.Step (Thread 0),
       EAction.Step (Thread 0), EAction.Step (Thread 1),
       EAction.Step (Release (⟨0, true, false⟩, [])), EAction.Step (Thread 1),
       EAction.Step (Thread 1), EAction.Step (Thread 0)]
      (dinitial (handoff true))).map
      (fun r => finishedb ⟨Mem.empty, r.2.dcodes⟩) = some true := by decide +kernel
  obtain ⟨⟨trace, d⟩, hrun, hr⟩ := option_map_some h
  exact ⟨trace, ⟨logical d, d.dcodes⟩, d, erun_sound _ hrun, rfl, finishedb_spec.mp hr⟩

/-! Copies: the write of a copy is visible before its issuer waits. -/

/-- `peer_without_barrier`: thread 0 copies cell 0 to cell 100 and waits;
thread 1 reads cell 100. In this execution the copy's write (by the copy's
agent, 202) becomes visible at once: thread 1 reads the copied 7 before
thread 0 commits and waits. -/
theorem peer_reads_before_await : ∃ trace last,
    async_early_completed ramp peer_without_barrier trace last ∧
    trace =
      [Event.Link [0, 202], Event.Memory ⟨av_read 202 0, 7⟩,
       Event.Memory ⟨av_write 202 100, 7⟩, Event.Memory ⟨av_read 1 100, 7⟩,
       Event.Link [0], Event.Link [0, 202]] := by
  have h : (early_run (adadvance ramp)
      [Early.Step (AAction.Thread 0), Early.Step (AAction.Copy 0 100 false),
       Early.Step (AAction.Copy 0 100 true), Early.Publish 0,
       Early.Step (AAction.Thread 1), Early.Step (AAction.Thread 0),
       Early.Step (AAction.Thread 0), Early.Step (AAction.Thread 0),
       Early.Step (AAction.Thread 0)]
      (adinitial peer_without_barrier)).map
      (fun r => (r.1, adfinishedb r.2)) =
      some ([Event.Link [0, 202], Event.Memory ⟨av_read 202 0, 7⟩,
        Event.Memory ⟨av_write 202 100, 7⟩, Event.Memory ⟨av_read 1 100, 7⟩,
        Event.Link [0], Event.Link [0, 202]], true) := by decide +kernel
  obtain ⟨⟨trace, st⟩, hrun, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq, adfinishedb, Bool.and_eq_true] at hr
  exact ⟨trace, ⟨logical st.d, st.d.dcodes⟩,
    ⟨st, early_run_sound _ hrun, rfl, finishedb_spec.mp hr.2.1, no_flights_spec.mp hr.2.2⟩,
    hr.1⟩

/-! The device with the barrier of PTX. -/

/-- A kernel whose reference run has no race and whole barriers: every
completed execution of the device with the barrier of PTX and early
visibility has the reads and the `out` of that run. -/
theorem ptx_early_result (fuel : Nat) {c : Code} {tid : Nat} {reads : List Observation}
    {values : List Nat}
    (h : (arun fuel ramp (grid.launch c)).map
      (fun r => (drf_check r.1, barriers_wholeb grid r.1, read_history tid r.1,
        out_cells.map (load ramp r.2.base.memory))) = some (true, true, reads, values))
    {trace : List Event} {last : State}
    (hdone : ptx_early_completed grid shared_layout ramp c trace last) :
    read_history tid trace = reads ∧ out_cells.map (load ramp last.memory) = values := by
  obtain ⟨⟨reference_trace, reference_last⟩, hrun, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq] at hr
  obtain ⟨hdrf, hwhole, hreads, hvalues⟩ := hr
  obtain ⟨_, hsame, hmem⟩ :=
    ptx_early_guarantee hrun (drf_check_sound hdrf) (barriers_wholeb_spec.mp hwhole) hdone
  refine ⟨?_, ?_⟩
  · rw [← hsame tid]
    exact hreads
  · rw [← hvalues]
    exact List.map_congr_left (fun a _ => (hmem a).symm)

theorem rotate_async_ptx_early : ∀ trace last,
    ptx_early_completed grid shared_layout ramp (rotate_async (Await 0) (SyncThreads 1))
      trace last →
    read_history 1 trace = [⟨av_read 1 102, 9⟩] ∧
    out_cells.map (load ramp last.memory) = [8, 9, 10, 7, 12, 13, 14, 11] :=
  fun _ _ hdone => ptx_early_result 300 (tid := 1) (by decide +kernel) hdone

/-- The steps of the copies in flight, then those of `pcandidates`. -/
def device_candidates (st : ADState) : List NAction :=
  (List.range st.d.dcodes.length).flatMap (fun tid =>
    (st.flights tid).flatMap (fun f =>
      [NAction.Copy tid f.dst false, NAction.Copy tid f.dst true])) ++
    pcandidates grid st.d.dcodes

/-- One such execution, by the schedule of `eager`: every write, that of a
copy included, is visible at once. -/
theorem rotate_async_eager : ∃ trace last,
    ptx_early_completed grid shared_layout ramp (rotate_async (Await 0) (SyncThreads 1))
      trace last := by
  have h : (eager (pdadvance grid shared_layout ramp) device_candidates adfinishedb 400
      (ndinitial grid (rotate_async (Await 0) (SyncThreads 1)))).map
      (fun r => r.2.d.pending.length) = some 0 := by decide +kernel
  obtain ⟨⟨trace, st⟩, hrun, _⟩ := option_map_some h
  obtain ⟨hexec, hdone⟩ := eager_sound _ hrun
  simp only [adfinishedb, Bool.and_eq_true] at hdone
  exact ⟨trace, ⟨logical st.d, st.d.dcodes⟩, st, hexec, rfl, finishedb_spec.mp hdone.1,
    no_flights_spec.mp hdone.2⟩

end WarpDRF.Tests
