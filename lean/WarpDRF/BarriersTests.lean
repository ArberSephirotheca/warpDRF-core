import WarpDRF.Barriers
import WarpDRF.LevelsTests

/-
Example kernels with the barrier of PTX, on the grid of `GridTests`. No
Rocq counterpart.

An accepted kernel has, on the device with the barrier of PTX, the reads
and the memory of its reference run. The others show what the barrier of
PTX does outside complete participation, and why a checker has to
establish it: a barrier that half a block skips fires once that half has
exited; two different barriers fire as one; and a kernel whose reference
run has no race reads, on the device, a value that no execution of the
embedding reads.
-/

namespace WarpDRF.Tests

open NExp BExp Mode Code NBinOp NRelOp

set_option synthInstance.maxSize 1024

/-- A kernel whose reference run has no race and whole barriers: every
completed execution of the device with the barrier of PTX has the reads
and the `out` of that run. -/
theorem ptx_result (fuel : Nat) {c : Code} {tid : Nat} {reads : List Observation}
    {values : List Nat}
    (h : (arun fuel ramp (grid.launch c)).map
      (fun r => (drf_check r.1, barriers_wholeb grid r.1, read_history tid r.1,
        out_cells.map (load ramp r.2.base.memory))) = some (true, true, reads, values))
    {trace : List Event} {last : State}
    (hdone : ptx_completed grid shared_layout ramp c trace last) :
    read_history tid trace = reads ∧ out_cells.map (load ramp last.memory) = values := by
  obtain ⟨⟨reference_trace, reference_last⟩, hrun, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq] at hr
  obtain ⟨hdrf, hwhole, hreads, hvalues⟩ := hr
  obtain ⟨_, hsame, hmem⟩ :=
    ptx_guarantee hrun (drf_check_sound hdrf) (barriers_wholeb_spec.mp hwhole) hdone
  refine ⟨?_, ?_⟩
  · rw [← hsame tid]
    exact hreads
  · rw [← hvalues]
    exact List.map_congr_left (fun a _ => (hmem a).symm)

/-- An execution of the reference with the barrier of PTX, by the schedule
of `pevaluate`. -/
theorem ptx_run {c : Code} {fuel : Nat} {α : Type} {f : List Event × AState → α} {x : α}
    (h : (pevaluate grid shared_layout fuel ramp (ninitial grid c)).map f = some x) :
    ∃ trace last, pexecution grid shared_layout ramp (ninitial grid c) trace last ∧
      afinished last ∧ f (trace, last) = x := by
  obtain ⟨⟨trace, last⟩, hrun, hr⟩ := option_map_some h
  obtain ⟨hexec, hdone⟩ := pevaluate_sound fuel hrun
  exact ⟨trace, last, hexec, hdone, hr⟩

/-! An accepted kernel. -/

theorem rotate_async_ptx : ∀ trace last,
    ptx_completed grid shared_layout ramp (rotate_async (Await 0) (SyncThreads 1)) trace last →
    read_history 1 trace = [⟨av_read 1 102, 9⟩] ∧
    out_cells.map (load ramp last.memory) = [8, 9, 10, 7, 12, 13, 14, 11] :=
  fun _ _ hdone => ptx_result 300 (tid := 1) (by decide +kernel) hdone

/-! A barrier waits for the threads that have not exited. -/

/-- `half_barrier` is stuck in `Levels`. Here threads 2 and 3 exit, and
the barrier of block 0 fires with threads 0 and 1, as it does in the
embedding. -/
theorem half_barrier_ptx :
    ∃ trace last, pexecution grid shared_layout ramp (ninitial grid half_barrier) trace last ∧
      afinished last ∧
      (groups_at (grid.barrier_at Level.block 1 0) trace,
        out_cells.map (load ramp last.base.memory)) = ([[0, 1]], [1, 1, 1, 1, 1, 1, 1, 1]) := by
  have h : (pevaluate grid shared_layout 200 ramp (ninitial grid half_barrier)).map
      (fun r => (groups_at (grid.barrier_at Level.block 1 0) r.1,
        out_cells.map (load ramp r.2.base.memory))) =
      some ([[0, 1]], [1, 1, 1, 1, 1, 1, 1, 1]) := by decide +kernel
  exact ptx_run h

/-! A barrier is a numbered resource of the block, not a place in the
kernel. -/

/-- `if (threadIdx < 2) __syncthreads(); else __syncthreads(); out[tid] = 1`:
two barriers in the kernel, one barrier on the device. -/
def mixed_barrier : Code :=
  Code.Seq (Cond (NRel NLt grid.threadIdx (NNum 2)) (SyncThreads 1) (SyncThreads 2))
    (Write out_cell (NNum 1))

/-- The four threads of block 0 are released together, two from each
barrier of the kernel. In the embedding the first barrier releases threads
0 and 1 only. -/
theorem mixed_barrier_ptx :
    (∃ trace last, pexecution grid shared_layout ramp (ninitial grid mixed_barrier) trace last ∧
      afinished last ∧ groups_at (grid.barrier_at Level.block 1 0) trace = [[0, 1, 2, 3]]) ∧
    ∀ trace last, aexecution ramp (ainitial (grid.launch mixed_barrier)) trace last →
      afinished last → groups_at (grid.barrier_at Level.block 1 0) trace = [[0, 1]] := by
  have hptx : (pevaluate grid shared_layout 200 ramp (ninitial grid mixed_barrier)).map
      (fun r => groups_at (grid.barrier_at Level.block 1 0) r.1) = some [[0, 1, 2, 3]] := by
    decide +kernel
  refine ⟨ptx_run hptx, ?_⟩
  intro trace last hexec hdone
  have h : (arun 200 ramp (grid.launch mixed_barrier)).map
      (fun r => (drf_check r.1, groups_at (grid.barrier_at Level.block 1 0) r.1)) =
      some (true, [[0, 1]]) := by decide +kernel
  obtain ⟨⟨reference_trace, reference_last⟩, hrun, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq] at hr
  rw [← (async_immediate_agreement hrun (drf_check_sound hr.1) hexec hdone).1]
  exact hr.2

/-! Memory DRF of the reference is not enough for the barrier of PTX. -/

/-- Thread 1: `__syncthreads(); out[tid] = s[0]; __syncthreads();`, the
second barrier being the one that thread 0 executes before `s[0] = 5`. In
the embedding thread 1 is released from its first barrier alone, reads
`s[0]` and joins thread 0 at the second, so the load is before the store.
On a device threads 0 and 1 wait at one barrier and are released
together: the load and the store are not ordered. -/
def two_barriers : Code :=
  Code.Seq
    (Cond (NRel NEquals grid.threadIdx (NNum 1))
      (Code.Seq (SyncThreads 2) (Read r_var (s_cell (NNum 0)) (Write out_cell (NVar r_var))))
      Skip)
    (Code.Seq (Cond (NRel NLt grid.threadIdx (NNum 2)) (SyncThreads 1) Skip)
      (Cond (NRel NEquals grid.threadIdx (NNum 0)) (Write (s_cell (NNum 0)) (NNum 5)) Skip))

/-- The reference run has no race, so thread 1 reads the initial value of
`s[0]` in every completed execution of the embedding. Its barriers are not
whole, and with the barrier of PTX there is an execution in which thread 1
reads the 5 that thread 0 stored. -/
theorem two_barriers_unordered :
    (∃ reference_trace reference_last,
      arun 300 ramp (grid.launch two_barriers) = some (reference_trace, reference_last) ∧
        MemDRF reference_trace ∧ ¬ barriers_whole grid reference_trace) ∧
    (∀ trace last, aexecution ramp (ainitial (grid.launch two_barriers)) trace last →
      afinished last → read_history 1 trace = [⟨av_read 1 100, 107⟩]) ∧
    (∃ trace last, pexecution grid shared_layout ramp (ninitial grid two_barriers) trace last ∧
      afinished last ∧ read_history 1 trace = [⟨av_read 1 100, 5⟩]) := by
  have h : (arun 300 ramp (grid.launch two_barriers)).map
      (fun r => (drf_check r.1, barriers_wholeb grid r.1, read_history 1 r.1)) =
      some (true, false, [⟨av_read 1 100, 107⟩]) := by decide +kernel
  obtain ⟨⟨reference_trace, reference_last⟩, hrun, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq] at hr
  obtain ⟨hdrf, hwhole, hreads⟩ := hr
  have hptx : (pevaluate grid shared_layout 300 ramp (ninitial grid two_barriers)).map
      (fun r => read_history 1 r.1) = some [⟨av_read 1 100, 5⟩] := by decide +kernel
  refine ⟨⟨reference_trace, reference_last, hrun, drf_check_sound hdrf, ?_⟩, ?_, ptx_run hptx⟩
  · intro hw
    rw [barriers_wholeb_spec.mpr hw] at hwhole
    cases hwhole
  · intro trace last hexec hdone
    rw [← (async_immediate_agreement hrun (drf_check_sound hdrf) hexec hdone).2.1 1]
    exact hreads

end WarpDRF.Tests
