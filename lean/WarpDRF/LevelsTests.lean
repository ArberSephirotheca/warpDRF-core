import WarpDRF.Levels
import WarpDRF.GridTests

/-
Example kernels in the model with levels, on the grid of `GridTests`: two
blocks of four threads, warps of two threads, four cells of shared memory
per block from address 100 on. No Rocq counterpart.

A kernel whose reference run of the embedding has no race, whole barriers
and private accesses completes with levels, and every completed execution
of the device has that run's reads and memory. A kernel in which half a
block executes a barrier, or a thread stores to the shared memory of the
other block, completes in the embedding and is stuck with levels.
A warp primitive that one thread of the warp executes fires with that
thread.
-/

namespace WarpDRF.Tests

open NExp BExp Mode Code NBinOp NRelOp

set_option synthInstance.maxSize 1024

/-- The shared memories of the grid: global cells below 100, four cells per
block. -/
def shared_layout : Layout := ⟨100, 4⟩

/-- A kernel whose reference run passes the three checks completes with
levels, and every completed execution of the device has the reads and the
`out` of that run. -/
theorem levels_result (fuel : Nat) {c : Code} {tid : Nat} {reads : List Observation}
    {values : List Nat}
    (h : (arun fuel ramp (grid.launch c)).map
      (fun r => (drf_check r.1, barriers_wholeb grid r.1,
        private_traceb grid shared_layout r.1, read_history tid r.1,
        out_cells.map (load ramp r.2.base.memory))) = some (true, true, true, reads, values)) :
    (∃ trace last, native_completed grid shared_layout ramp c trace last ∧ MemDRF trace) ∧
    ∀ trace last, device_completed grid shared_layout ramp c trace last →
      read_history tid trace = reads ∧ out_cells.map (load ramp last.memory) = values := by
  obtain ⟨⟨reference_trace, reference_last⟩, hrun, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq] at hr
  obtain ⟨hdrf, hwhole, hpriv, hreads, hvalues⟩ := hr
  obtain ⟨nl, hnative, hlast⟩ :=
    reference_native hrun (barriers_wholeb_spec.mp hwhole) (private_traceb_spec.mp hpriv)
  subst hlast
  refine ⟨⟨reference_trace, nl, hnative, drf_check_sound hdrf⟩, ?_⟩
  intro trace last hdev
  obtain ⟨_, hsame, hmem⟩ := native_guarantee hnative (drf_check_sound hdrf) hdev
  refine ⟨?_, ?_⟩
  · rw [← hsame tid]
    exact hreads
  · rw [← hvalues]
    exact List.map_congr_left (fun a _ => (hmem a).symm)

/-- A kernel that completes in the embedding without a race and fails one
of the two checks does not complete with levels. -/
theorem levels_stuck (fuel : Nat) {c : Code}
    (h : (arun fuel ramp (grid.launch c)).map
      (fun r => (drf_check r.1,
        barriers_wholeb grid r.1 && private_traceb grid shared_layout r.1)) =
      some (true, false)) :
    (∃ reference_trace reference_last,
      arun fuel ramp (grid.launch c) = some (reference_trace, reference_last) ∧
        MemDRF reference_trace) ∧
    (∀ trace last, ¬ native_completed grid shared_layout ramp c trace last) ∧
    (∀ trace last, ¬ device_completed grid shared_layout ramp c trace last) := by
  obtain ⟨⟨reference_trace, reference_last⟩, hrun, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq, Bool.and_eq_false_iff] at hr
  obtain ⟨hdrf, hfail⟩ := hr
  refine ⟨⟨reference_trace, reference_last, hrun, drf_check_sound hdrf⟩, ?_⟩
  rcases hfail with hwhole | hpriv
  · refine partial_barrier_stuck hrun (drf_check_sound hdrf) ?_
    intro hw
    rw [barriers_wholeb_spec.mpr hw] at hwhole
    cases hwhole
  · refine foreign_access_stuck hrun (drf_check_sound hdrf) ?_
    intro hp
    rw [private_traceb_spec.mpr hp] at hpriv
    cases hpriv

/-! Accepted kernels: the reference run is an execution with levels. -/

/-- `rotate` with a block barrier. Thread 1 reads what thread 2 stored. -/
theorem rotate_levels :
    (∃ trace last,
      native_completed grid shared_layout ramp (rotate (SyncThreads 1)) trace last ∧
        MemDRF trace) ∧
    ∀ trace last, device_completed grid shared_layout ramp (rotate (SyncThreads 1)) trace last →
      read_history 1 trace = [⟨av_read 1 1, 8⟩, ⟨av_read 1 102, 9⟩] ∧
      out_cells.map (load ramp last.memory) = [8, 9, 10, 7, 12, 13, 14, 11] :=
  levels_result 200 (tid := 1) (by decide +kernel)

/-- `rotate` with its first store as a copy, awaited before the barrier. -/
theorem rotate_async_levels :
    (∃ trace last,
      native_completed grid shared_layout ramp (rotate_async (Await 0) (SyncThreads 1)) trace
        last ∧ MemDRF trace) ∧
    ∀ trace last,
      device_completed grid shared_layout ramp (rotate_async (Await 0) (SyncThreads 1)) trace
        last →
      read_history 1 trace = [⟨av_read 1 102, 9⟩] ∧
      out_cells.map (load ramp last.memory) = [8, 9, 10, 7, 12, 13, 14, 11] :=
  levels_result 300 (tid := 1) (by decide +kernel)

/-! A warp primitive waits only for the threads that may reach it. -/

/-- `if (threadIdx % 2 == 0) out[tid] = sum over the warp of tid`. One
thread of each warp executes the primitive and the other never reaches it:
the primitive fires with that thread, and the sum is its own `tid`. -/
def lone_sum : Code :=
  Cond (NRel NEquals (NBin NMod grid.threadIdx (NNum 2)) (NNum 0)) warp_sum Skip

theorem lone_sum_levels :
    (∃ trace last, native_completed grid shared_layout ramp lone_sum trace last ∧
      MemDRF trace) ∧
    ∀ trace last, device_completed grid shared_layout ramp lone_sum trace last →
      read_history 0 trace = [] ∧
      out_cells.map (load ramp last.memory) = [0, 58, 2, 60, 4, 62, 6, 64] :=
  levels_result 200 (tid := 0) (by decide +kernel)

/-! A barrier of a block waits for the whole block. -/

/-- `if (threadIdx < 2) __syncthreads(); out[tid] = 1`. Half of each block
executes the barrier. -/
def half_barrier : Code :=
  Code.Seq (Cond (NRel NLt grid.threadIdx (NNum 2)) (SyncThreads 1) Skip)
    (Write out_cell (NNum 1))

/-- The embedding releases the barrier of block 0 with threads 0 and 1, and
the kernel completes without a race. -/
theorem half_barrier_embedding :
    (arun 200 ramp (grid.launch half_barrier)).map
      (fun r => (drf_check r.1, groups_at (grid.barrier_at Level.block 1 0) r.1,
        out_cells.map (load ramp r.2.base.memory))) =
      some (true, [[0, 1]], [1, 1, 1, 1, 1, 1, 1, 1]) := by
  decide +kernel

/-- With the strict rule threads 0 and 1 wait for threads 2 and 3, which
have finished: the kernel is stuck, on the reference and on the device. -/
theorem half_barrier_stuck :
    (∀ trace last, ¬ native_completed grid shared_layout ramp half_barrier trace last) ∧
    (∀ trace last, ¬ device_completed grid shared_layout ramp half_barrier trace last) :=
  (levels_stuck 200 (by decide +kernel)).2

/-! Shared memory is the block's. -/

def other_block : NExp := NBin NMod (plus1 grid.blockIdx) (NNum 2)

/-- `s_of_the_other_block[threadIdx] = 1`. In the embedding this is a store
to a cell like any other, and no two threads store to one cell. -/
def foreign_store : Code :=
  Write (NBin NPlus (NNum 100) (NBin NPlus (NBin NMult other_block (NNum 4)) grid.threadIdx))
    (NNum 1)

/-- With levels a thread has no such cell: the kernel does not complete. -/
theorem foreign_store_stuck :
    (∃ reference_trace reference_last,
      arun 200 ramp (grid.launch foreign_store) = some (reference_trace, reference_last) ∧
        MemDRF reference_trace) ∧
    (∀ trace last, ¬ native_completed grid shared_layout ramp foreign_store trace last) ∧
    (∀ trace last, ¬ device_completed grid shared_layout ramp foreign_store trace last) :=
  levels_stuck 200 (by decide +kernel)

end WarpDRF.Tests
