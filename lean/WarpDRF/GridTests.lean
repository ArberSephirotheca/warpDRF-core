import WarpDRF.AsyncPhases
import WarpDRF.AsyncTests

/-
Example kernels on a grid: two blocks of four threads, warps of two
threads. Global cells are the addresses below 100; the shared array `s` has
four cells per block, from address 100 on. An accepted kernel has a
reference run whose trace passes the DRF check; the agreement theorems then
fix what every completed execution reads and leaves in memory. A rejected
kernel has a reference trace with a race.
-/

namespace WarpDRF.Tests

open NExp BExp Mode Code NBinOp NRelOp

set_option synthInstance.maxSize 1024

def grid : Geometry := ⟨2, 1, 4, 2⟩

/-- `s[e]`, the shared array of the thread's block. -/
def s_cell (e : NExp) : NExp := grid.shared 100 4 e

/-- `out[blockIdx * blockDim + threadIdx]`, a global array at address 50. -/
def out_cell : NExp := NBin NPlus (NNum 50) NTid

def neighbour : NExp := NBin NMod (plus1 grid.threadIdx) (NNum 4)

def out_cells : List Nat := [50, 51, 52, 53, 54, 55, 56, 57]

/-- What a thread reads and what `out` holds at the end, in every completed
execution of a launch, with stores visible at once or late. -/
theorem launch_result (fuel : Nat) {programs : List Code} {tid : Nat}
    {reads : List Observation} {values : List Nat}
    (h : (run fuel ramp programs).map
      (fun r => (drf_check r.1, read_history tid r.1,
        out_cells.map (load ramp r.2.memory))) = some (true, reads, values))
    {trace : List Event} {last : State}
    (hdone : sso_completed ramp programs trace last ∨
      delayed_completed ramp programs trace last) :
    read_history tid trace = reads ∧ out_cells.map (load ramp last.memory) = values := by
  obtain ⟨⟨reference_trace, reference_last⟩, hrun, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq] at hr
  have hagree : same_observations ramp reference_trace reference_last trace last := by
    rcases hdone with hd | hd
    · exact agreement_from_drf hrun (drf_check_sound hr.1) hd.1 hd.2
    · exact delayed_agreement_from_drf hrun (drf_check_sound hr.1) hd
  obtain ⟨_, hreads, hmem⟩ := hagree
  refine ⟨?_, ?_⟩
  · rw [← hreads tid]
    exact hr.2.1
  · rw [← hr.2.2]
    exact List.map_congr_left (fun a _ => (hmem a).symm)

/-- The group of an instance in every completed execution of a launch. -/
theorem launch_group (fuel : Nat) {programs : List Code} {i : Instance}
    {expected : List (List Nat)}
    (h : (run fuel ramp programs).map
      (fun r => (drf_check r.1, groups_at i r.1)) = some (true, expected))
    {trace : List Event} {last : State}
    (hexec : execution ramp (initial programs) trace last) (hdone : finished last) :
    groups_at i trace = expected := by
  obtain ⟨⟨reference_trace, reference_last⟩, hrun, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq] at hr
  rw [← (agreement_from_drf hrun (drf_check_sound hr.1) hexec hdone).1 i]
  exact hr.2

/-- The reference execution of a launch has a race. -/
def launch_race (programs : List Code) : Prop :=
  ∃ reference_trace reference_last,
    run 200 ramp programs = some (reference_trace, reference_last) ∧
    ¬ MemDRF reference_trace

theorem launch_race_found {programs : List Code}
    (h : (run 200 ramp programs).map (fun r => drf_check r.1) = some false) :
    launch_race programs := by
  obtain ⟨⟨reference_trace, reference_last⟩, hrun, hr⟩ := option_map_some h
  exact ⟨reference_trace, reference_last, hrun, drf_check_refutes hr⟩

/-! A block barrier joins the warps of a block, and only them. -/

/-- `s[threadIdx] = x[tid]; __syncthreads(); out[tid] = s[(threadIdx + 1) % 4]`.
Each block rotates its four cells of `x` through its own copy of `s`. -/
def rotate (barrier : Code) : Code :=
  Code.Seq (Read r_var NTid (Write (s_cell grid.threadIdx) (NVar r_var)))
    (Code.Seq barrier (Read r_var (s_cell neighbour) (Write out_cell (NVar r_var))))

/-- Thread 1 reads what thread 2, of the other warp of its block, stored;
thread 7 reads what thread 4 stored. `x[a]` starts as `a + 7`. -/
theorem rotate_result : ∀ trace last,
    sso_completed ramp (grid.launch (rotate (SyncThreads 1))) trace last ∨
      delayed_completed ramp (grid.launch (rotate (SyncThreads 1))) trace last →
    read_history 1 trace = [⟨av_read 1 1, 8⟩, ⟨av_read 1 102, 9⟩] ∧
    out_cells.map (load ramp last.memory) = [8, 9, 10, 7, 12, 13, 14, 11] :=
  fun _ _ hdone => launch_result 200 (tid := 1) (by decide +kernel) hdone

/-- The barrier of each block releases its four threads together. -/
theorem rotate_groups : ∀ trace last,
    execution ramp (initial (grid.launch (rotate (SyncThreads 1)))) trace last →
    finished last →
    groups_at (grid.barrier_at Level.block 1 0) trace = [[0, 1, 2, 3]] ∧
    groups_at (grid.barrier_at Level.block 1 1) trace = [[4, 5, 6, 7]] :=
  fun _ _ hexec hdone =>
    ⟨launch_group 200 (by decide +kernel) hexec hdone,
     launch_group 200 (by decide +kernel) hexec hdone⟩

/-- Every execution has complete participation: each barrier is executed
by a whole block. -/
theorem rotate_participation : ∀ trace last,
    execution ramp (initial (grid.launch (rotate (SyncThreads 1)))) trace last →
    finished last →
    ScopedParticipation grid.threads grid.scope (rotate (SyncThreads 1)) trace := by
  intro trace last hexec hdone
  have h : (run 200 ramp (grid.launch (rotate (SyncThreads 1)))).map
      (fun r => (drf_check r.1,
        scoped_complete grid.threads grid.scope (rotate (SyncThreads 1)) r.1)) =
      some (true, true) := by decide +kernel
  obtain ⟨⟨reference_trace, reference_last⟩, hrun, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq] at hr
  exact grid_participation hrun (drf_check_sound hr.1) (scoped_complete_sound hr.2) hexec
    hdone

/-- With a warp barrier in its place, the two warps of a block are not
ordered: thread 1 reads the cell that thread 2 stores to. -/
theorem rotate_warp_barrier_race : launch_race (grid.launch (rotate (SyncWarp 1))) :=
  launch_race_found (by decide +kernel)

/-! The same guarantee from footprints, as a checker has them. -/

/-- The footprints of `rotate`: in block phase 0 a thread loads `x[tid]` and
stores to its cell of `s`; in block phase 1 it loads its neighbour's cell
and stores to `out[tid]`. -/
def rotate_wr (_ bp _ t a : Nat) : Bool :=
  (bp == 0 && a == 100 + (t / 4 * 4 + t % 4)) || (bp == 1 && a == 50 + t)

def rotate_rd (_ bp _ t a : Nat) : Bool :=
  (bp == 0 && a == t) || (bp == 1 && a == 100 + (t / 4 * 4 + (t % 4 + 1) % 4))

theorem rotate_race_free : race_free grid (Footprint.of rotate_wr rotate_rd) := by
  intro t1 cp1 bp1 wp1 t2 cp2 bp2 wp2 a ht1 ht2 hne hblock hwr hacc hconc
  obtain ⟨_, hbp, _⟩ := hconc
  have hb : t1 / 4 = t2 / 4 := hblock
  have h8a : t1 < 8 := ht1
  have h8b : t2 < 8 := ht2
  simp only [Footprint.of, Footprint.acc, rotate_wr, rotate_rd, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq] at hwr hacc
  omega

theorem rotate_grid_free : grid_free grid (Footprint.of rotate_wr rotate_rd) := by
  intro t1 cp1 bp1 wp1 t2 cp2 bp2 wp2 a ht1 ht2 hblock hwr hacc
  exfalso
  have hb : t1 / 4 ≠ t2 / 4 := hblock
  have h8a : t1 < 8 := ht1
  have h8b : t2 < 8 := ht2
  simp only [Footprint.of, Footprint.acc, rotate_wr, rotate_rd, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq] at hwr hacc
  omega

/-- `rotate_result` again, this time without a look at the happens-before
of the reference trace: the reference stays inside the footprints and has
complete participation, and the footprints meet Condition 1. -/
theorem rotate_result_from_footprints : ∀ trace last,
    sso_completed ramp (grid.launch (rotate (SyncThreads 1))) trace last ∨
      delayed_completed ramp (grid.launch (rotate (SyncThreads 1))) trace last →
    out_cells.map (load ramp last.memory) = [8, 9, 10, 7, 12, 13, 14, 11] := by
  intro trace last hdone
  have h : (run 200 ramp (grid.launch (rotate (SyncThreads 1)))).map
      (fun r => (scoped_complete grid.threads grid.scope (rotate (SyncThreads 1)) r.1,
        conformsb grid rotate_wr rotate_rd r.1,
        out_cells.map (load ramp r.2.memory))) =
      some (true, true, [8, 9, 10, 7, 12, 13, 14, 11]) := by decide +kernel
  obtain ⟨⟨reference_trace, reference_last⟩, hrun, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq] at hr
  obtain ⟨_, _, hmem⟩ :=
    footprint_agreement hrun (scoped_complete_sound hr.1) (conformsb_sound hr.2.1)
      rotate_race_free rotate_grid_free hdone
  rw [← hr.2.2]
  exact List.map_congr_left (fun a _ => (hmem a).symm)

/-! Nothing joins two blocks. -/

/-- `if (threadIdx == 0) s[0] = blockIdx + 1; __syncthreads(); out[tid] = s[0]`.
Thread 0 of each block stores to cell 0 of its block's copy of `s`. -/
def broadcast (cell : NExp) : Code :=
  Code.Seq
    (Cond (NRel NEquals grid.threadIdx (NNum 0)) (Write cell (plus1 grid.blockIdx)) Skip)
    (Code.Seq (SyncThreads 1) (Read r_var cell (Write out_cell (NVar r_var))))

theorem broadcast_result : ∀ trace last,
    sso_completed ramp (grid.launch (broadcast (s_cell (NNum 0)))) trace last ∨
      delayed_completed ramp (grid.launch (broadcast (s_cell (NNum 0)))) trace last →
    read_history 6 trace = [⟨av_read 6 104, 2⟩] ∧
    out_cells.map (load ramp last.memory) = [1, 1, 1, 1, 2, 2, 2, 2] :=
  fun _ _ hdone => launch_result 200 (tid := 6) (by decide +kernel) hdone

/-- The same kernel with one global cell for the scratch: the two blocks
store to it, and no barrier orders them. -/
theorem broadcast_global_race : launch_race (grid.launch (broadcast (NNum 0))) :=
  launch_race_found (by decide +kernel)

/-! A warp primitive joins the threads of a warp. -/

/-- `out[tid] = sum over the warp of tid`. -/
def warp_sum : Code :=
  WarpPrim 1 true false sum_values [NTid] r_var (Write out_cell (NVar r_var))

theorem warp_sum_result : ∀ trace last,
    sso_completed ramp (grid.launch warp_sum) trace last ∨
      delayed_completed ramp (grid.launch warp_sum) trace last →
    read_history 0 trace = [] ∧
    out_cells.map (load ramp last.memory) = [1, 1, 5, 5, 9, 9, 13, 13] :=
  fun _ _ hdone => launch_result 200 (tid := 0) (by decide +kernel) hdone

/-! Asynchronous copies in a block. -/

/-- What a thread reads and what `out` holds at the end, in every completed
run of the target with asynchronous copies. -/
theorem launch_async_result (fuel : Nat) {programs : List Code} {tid : Nat}
    {reads : List Observation} {values : List Nat}
    (h : (arun fuel ramp programs).map
      (fun r => (drf_check r.1, read_history tid r.1,
        out_cells.map (load ramp r.2.base.memory))) = some (true, reads, values))
    {trace : List Event} {last : State}
    (hdone : async_completed ramp programs trace last) :
    read_history tid trace = reads ∧ out_cells.map (load ramp last.memory) = values := by
  obtain ⟨⟨reference_trace, reference_last⟩, hrun, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq] at hr
  obtain ⟨_, hreads, hmem⟩ :=
    async_agreement programs fuel ramp reference_trace reference_last hrun
      (drf_check_sound hr.1) trace last hdone
  refine ⟨?_, ?_⟩
  · rw [← hreads tid]
    exact hr.2.1
  · rw [← hr.2.2]
    exact List.map_congr_left (fun a _ => (hmem a).symm)

/-- `cp_async(&s[threadIdx], &x[tid]); commit; wait; __syncthreads();
out[tid] = s[(threadIdx + 1) % 4]`: `rotate` with the first store as a copy. -/
def rotate_async (wait barrier : Code) : Code :=
  Code.Seq (Issue (s_cell grid.threadIdx) NTid)
    (Code.Seq Commit
      (Code.Seq wait
        (Code.Seq barrier
          (Code.Seq (Read r_var (s_cell neighbour) (Write out_cell (NVar r_var)))
            (Await 0)))))

theorem rotate_async_result : ∀ trace last,
    async_completed ramp (grid.launch (rotate_async (Await 0) (SyncThreads 1))) trace last →
    read_history 1 trace = [⟨av_read 1 102, 9⟩] ∧
    out_cells.map (load ramp last.memory) = [8, 9, 10, 7, 12, 13, 14, 11] :=
  fun _ _ hdone => launch_async_result 300 (tid := 1) (by decide +kernel) hdone

/-- The barrier before the wait: the copy of thread 2 may land after
thread 1 has read its destination. -/
theorem rotate_async_late_wait_race :
    ∃ reference_trace reference_last,
      arun 300 ramp (grid.launch (rotate_async Skip (SyncThreads 1))) =
        some (reference_trace, reference_last) ∧ ¬ MemDRF reference_trace := by
  have h : (arun 300 ramp (grid.launch (rotate_async Skip (SyncThreads 1)))).map
      (fun r => drf_check r.1) = some false := by decide +kernel
  obtain ⟨⟨reference_trace, reference_last⟩, hrun, hr⟩ := option_map_some h
  exact ⟨reference_trace, reference_last, hrun, drf_check_refutes hr⟩

/-! The same three kernels, judged by footprints. -/

/-- `rotate_async_result` without a look at the happens-before of the
reference trace: the reference follows the rule of copies for the
footprints of `rotate`, which meet Condition 1. The copy of a thread is in
flight in block phase 0 only, where its destination is the thread's to
store to. -/
theorem rotate_async_result_from_footprints : ∀ trace last,
    async_completed ramp (grid.launch (rotate_async (Await 0) (SyncThreads 1))) trace last →
    out_cells.map (load ramp last.memory) = [8, 9, 10, 7, 12, 13, 14, 11] := by
  intro trace last hdone
  have h : (arun 300 ramp (grid.launch (rotate_async (Await 0) (SyncThreads 1)))).map
      (fun r =>
        (scoped_complete grid.threads grid.scope (rotate_async (Await 0) (SyncThreads 1)) r.1,
          async_conformsb grid rotate_wr rotate_rd r.1,
          out_cells.map (load ramp r.2.base.memory))) =
      some (true, true, [8, 9, 10, 7, 12, 13, 14, 11]) := by decide +kernel
  obtain ⟨⟨reference_trace, reference_last⟩, hrun, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq] at hr
  obtain ⟨_, _, hmem⟩ :=
    async_footprint_agreement hrun (scoped_complete_sound hr.1)
      (async_conformsb_sound (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) hr.2.1)
      rotate_race_free rotate_grid_free hdone
  rw [← hr.2.2]
  exact List.map_congr_left (fun a _ => (hmem a).symm)

/-- The barrier before the wait, with the footprints of `rotate`: the copy
is still in flight in block phase 1, where its destination is not declared. -/
theorem rotate_async_late_wait_undeclared :
    (arun 300 ramp (grid.launch (rotate_async Skip (SyncThreads 1)))).map
      (fun r => async_conformsb grid rotate_wr rotate_rd r.1) = some false := by
  decide +kernel

/-- The footprints of `rotate` with the destination and the source of the
copy declared in both block phases. -/
def rotate_wide_wr (_ bp _ t a : Nat) : Bool :=
  a == 100 + (t / 4 * 4 + t % 4) || (bp == 1 && a == 50 + t)

def rotate_wide_rd (_ bp _ t a : Nat) : Bool :=
  a == t || (bp == 1 && a == 100 + (t / 4 * 4 + (t % 4 + 1) % 4))

/-- With the copy declared for its whole flight the late wait follows the
rule, and the footprints no longer meet Condition 1: in block phase 1
thread 2 may store to `s[2]`, which thread 1 loads. -/
theorem rotate_async_late_wait_declared :
    (arun 300 ramp (grid.launch (rotate_async Skip (SyncThreads 1)))).map
      (fun r => async_conformsb grid rotate_wide_wr rotate_wide_rd r.1) = some true ∧
    ¬ race_free grid (Footprint.of rotate_wide_wr rotate_wide_rd) := by
  refine ⟨by decide +kernel, ?_⟩
  intro h
  exact h 2 0 1 0 1 0 1 0 102 (by decide) (by decide) (by decide) (by decide)
    (by show rotate_wide_wr 0 1 0 2 102 = true; decide)
    (Or.inr (by show rotate_wide_rd 0 1 0 1 102 = true; decide)) ⟨rfl, rfl, Or.inr rfl⟩

end WarpDRF.Tests
