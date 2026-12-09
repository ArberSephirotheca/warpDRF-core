import WarpDRF.AsyncAgree
import WarpDRF.Tests

/-
Example kernels with asynchronous copies. A kernel is accepted when its
reference run completes and its trace passes the DRF check; `async_agreement`
then fixes what every completed run of the target reads and leaves in
memory. Each rejected kernel fails one of the two, and where the target can
complete, one of its runs is shown to read a different value.
-/

namespace WarpDRF.Tests

open NExp BExp Mode Code NBinOp NRelOp

set_option synthInstance.maxSize 1024

/-- Cell `a` starts with `a + 7`, so a stale read shows which cell it came
from. -/
def ramp (a : Nat) : Nat := a + 7

def r_var : Var := Var.variable "r"

/-- Wait for every copy the thread has issued (`cp.async.wait_all`). -/
def AwaitAll : Code := Code.Seq Commit (Await 0)

/-- What a thread reads, and two cells of the final memory, in every
completed run of the target. -/
theorem async_result (fuel : Nat) {programs : List Code} {tid : Nat}
    {reads : List Observation} {cell100 cell101 : Nat}
    (h : (arun fuel ramp programs).map
      (fun r => (drf_check r.1, read_history tid r.1,
        load ramp r.2.base.memory 100, load ramp r.2.base.memory 101)) =
      some (true, reads, cell100, cell101))
    {trace : List Event} {last : State}
    (hdone : async_completed ramp programs trace last) :
    read_history tid trace = reads ∧
    load ramp last.memory 100 = cell100 ∧ load ramp last.memory 101 = cell101 := by
  obtain ⟨⟨reference_trace, reference_last⟩, hrun, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq] at hr
  obtain ⟨_, hreads, hmem⟩ :=
    async_agreement programs fuel ramp reference_trace reference_last hrun
      (drf_check_sound hr.1) trace last hdone
  refine ⟨?_, ?_, ?_⟩
  · rw [← hreads tid]
    exact hr.2.1
  · rw [← hmem 100]
    exact hr.2.2.1
  · rw [← hmem 101]
    exact hr.2.2.2

/-- The target completes under the schedule that runs copies first
(`late = false`) or last (`late = true`). -/
theorem async_completes (late : Bool) (fuel : Nat) {programs : List Code}
    (h : (adrun late fuel ramp programs).isSome = true) :
    ∃ trace last, async_completed ramp programs trace last := by
  cases hrun : adrun late fuel ramp programs with
  | none => rw [hrun] at h; cases h
  | some r => exact ⟨r.1, _, adrun_completed hrun⟩

/-- The reference trace of a kernel is not memory DRF, and one completed run
of the target reads `target_reads` where the reference reads
`reference_reads`. -/
def async_race (programs : List Code) (tid : Nat)
    (reference_reads target_reads : List Observation) : Prop :=
  (∃ reference_trace reference_last,
    arun 100 ramp programs = some (reference_trace, reference_last) ∧
    ¬ MemDRF reference_trace ∧ read_history tid reference_trace = reference_reads) ∧
  ∃ trace last, async_completed ramp programs trace last ∧
    read_history tid trace = target_reads

theorem async_race_found (late : Bool) {programs : List Code} {tid : Nat}
    {reference_reads target_reads : List Observation}
    (href : (arun 100 ramp programs).map (fun r => (drf_check r.1, read_history tid r.1)) =
      some (false, reference_reads))
    (htarget : (adrun late 100 ramp programs).map (fun r => read_history tid r.1) =
      some target_reads) :
    async_race programs tid reference_reads target_reads := by
  obtain ⟨⟨reference_trace, reference_last⟩, hrun, hr⟩ := option_map_some href
  simp only [Prod.mk.injEq] at hr
  obtain ⟨⟨trace, st⟩, hdrun, hreads⟩ := option_map_some htarget
  exact ⟨⟨reference_trace, reference_last, hrun, drf_check_refutes hr.1, hr.2⟩,
    trace, _, adrun_completed hdrun, hreads⟩

/-! Accepted kernels. -/

/-- Each thread copies its own cell into its slot, waits for the copy, meets
the other thread at a barrier, and reads the other thread's slot. The await
makes the copy the thread's own; the barrier publishes it. -/
def pipeline_thread : Code :=
  Code.Seq (Issue (NBin NPlus (NNum 100) NTid) NTid)
    (Code.Seq AwaitAll
      (Code.Seq (Barrier 1) (Read r_var (NBin NMinus (NNum 101) NTid) Skip)))

def pipeline : List Code := [pipeline_thread, pipeline_thread]

theorem pipeline_completes : ∃ trace last, async_completed ramp pipeline trace last :=
  async_completes true 100 (by decide +kernel)

theorem pipeline_reads : ∀ trace last, async_completed ramp pipeline trace last →
    read_history 0 trace = [⟨av_read 0 101, 8⟩] ∧
    read_history 1 trace = [⟨av_read 1 100, 7⟩] ∧
    load ramp last.memory 100 = 7 ∧ load ramp last.memory 101 = 8 :=
  fun _ _ hdone =>
    ⟨(async_result 100 (tid := 0) (reads := [⟨av_read 0 101, 8⟩]) (cell100 := 7)
        (cell101 := 8) (by decide +kernel) hdone).1,
     async_result 100 (tid := 1) (reads := [⟨av_read 1 100, 7⟩]) (cell100 := 7)
        (cell101 := 8) (by decide +kernel) hdone⟩

/-- The issuer writes the source before it issues the copy: the copy sees
the issuer's own pending write. -/
def own_write : List Code :=
  [Code.Seq (Write (NNum 0) (NNum 5))
     (Code.Seq (Issue (NNum 100) (NNum 0)) (Code.Seq AwaitAll (Barrier 1))),
   Code.Seq (Barrier 1) (Read r_var (NNum 100) Skip)]

theorem own_write_completes : ∃ trace last, async_completed ramp own_write trace last :=
  async_completes true 100 (by decide +kernel)

theorem own_write_reads : ∀ trace last, async_completed ramp own_write trace last →
    read_history 1 trace = [⟨av_read 1 100, 5⟩] ∧
    load ramp last.memory 100 = 5 ∧ load ramp last.memory 101 = 108 :=
  fun _ _ hdone => async_result 100 (by decide +kernel) hdone

/-- A second copy reads the destination of the first one after its await. -/
def chained_ok : List Code :=
  [Code.Seq (Issue (NNum 100) (NNum 0))
     (Code.Seq AwaitAll
       (Code.Seq (Issue (NNum 101) (NNum 100))
         (Code.Seq AwaitAll (Read r_var (NNum 101) Skip))))]

theorem chained_ok_completes : ∃ trace last, async_completed ramp chained_ok trace last :=
  async_completes true 100 (by decide +kernel)

theorem chained_ok_reads : ∀ trace last, async_completed ramp chained_ok trace last →
    read_history 0 trace = [⟨av_read 0 101, 7⟩] ∧
    load ramp last.memory 100 = 7 ∧ load ramp last.memory 101 = 7 :=
  fun _ _ hdone => async_result 100 (by decide +kernel) hdone

/-- Two groups in flight, as in a loop that fetches one tile ahead: each
thread copies into its first slot, commits, copies into its second slot and
commits. `Await 1` waits for the first group only; after the barrier the
other thread's first slot can be read. `Await 0` then waits for the second
group. -/
def r2_var : Var := Var.variable "r2"

def prefetch_thread (first_read : NExp) : Code :=
  Code.Seq (Issue (NBin NPlus (NNum 100) NTid) NTid)
    (Code.Seq Commit
      (Code.Seq (Issue (NBin NPlus (NNum 200) NTid) (NBin NPlus (NNum 10) NTid))
        (Code.Seq Commit
          (Code.Seq (Await 1)
            (Code.Seq (Barrier 1)
              (Read r_var first_read
                (Code.Seq (Await 0)
                  (Code.Seq (Barrier 2)
                    (Read r2_var (NBin NMinus (NNum 201) NTid) Skip)))))))))

def prefetch : List Code :=
  [prefetch_thread (NBin NMinus (NNum 101) NTid), prefetch_thread (NBin NMinus (NNum 101) NTid)]

theorem prefetch_completes : ∃ trace last, async_completed ramp prefetch trace last :=
  async_completes true 100 (by decide +kernel)

theorem prefetch_reads : ∀ trace last, async_completed ramp prefetch trace last →
    read_history 0 trace = [⟨av_read 0 101, 8⟩, ⟨av_read 0 201, 18⟩] ∧
    read_history 1 trace = [⟨av_read 1 100, 7⟩, ⟨av_read 1 200, 17⟩] :=
  fun _ _ hdone =>
    ⟨(async_result 100 (tid := 0) (reads := [⟨av_read 0 101, 8⟩, ⟨av_read 0 201, 18⟩])
        (cell100 := 7) (cell101 := 8) (by decide +kernel) hdone).1,
     (async_result 100 (tid := 1) (reads := [⟨av_read 1 100, 7⟩, ⟨av_read 1 200, 17⟩])
        (cell100 := 7) (cell101 := 8) (by decide +kernel) hdone).1⟩

/-! Rejected kernels. -/

/-- The prefetch kernel reading the second slot after `Await 1`: its group
has not been waited for. -/
def prefetch_early : List Code :=
  [prefetch_thread (NBin NMinus (NNum 201) NTid), prefetch_thread (NBin NMinus (NNum 201) NTid)]

theorem prefetch_early_races :
    async_race prefetch_early 0 [⟨av_read 0 201, 18⟩, ⟨av_read 0 201, 18⟩]
      [⟨av_read 0 201, 208⟩, ⟨av_read 0 201, 18⟩] :=
  async_race_found false (by decide +kernel) (by decide +kernel)

/-- An await before the commit does not wait for the copy: its group is
still open. -/
def await_before_commit : List Code :=
  [Code.Seq (Issue (NNum 100) (NNum 0))
     (Code.Seq (Await 0) (Read r_var (NNum 100) (Code.Seq Commit (Await 0))))]

theorem await_before_commit_races :
    async_race await_before_commit 0 [⟨av_read 0 100, 7⟩] [⟨av_read 0 100, 107⟩] :=
  async_race_found false (by decide +kernel) (by decide +kernel)

/-- A copy whose group is never committed is never waited for. -/
def uncommitted : List Code :=
  [Code.Seq (Issue (NNum 100) (NNum 0)) (Code.Seq (Await 0) (Read r_var (NNum 100) Skip))]

theorem uncommitted_rejected : arun 100 ramp uncommitted = none := by
  have h : (arun 100 ramp uncommitted).isSome = false := by decide +kernel
  cases hrun : arun 100 ramp uncommitted with
  | none => rfl
  | some r => rw [hrun] at h; cases h

/-- The issuer reads the destination before the await: it can see the old
contents. -/
def read_before_await : List Code :=
  [Code.Seq (Issue (NNum 100) (NNum 0)) (Code.Seq (Read r_var (NNum 100) Skip) AwaitAll)]

theorem read_before_await_races :
    async_race read_before_await 0 [⟨av_read 0 100, 7⟩] [⟨av_read 0 100, 107⟩] :=
  async_race_found false (by decide +kernel) (by decide +kernel)

/-- The issuer overwrites the source before the await: the copy can carry
the new value. -/
def reuse_before_await : List Code :=
  [Code.Seq (Issue (NNum 100) (NNum 0))
     (Code.Seq (Write (NNum 0) (NNum 9)) (Code.Seq AwaitAll (Read r_var (NNum 100) Skip)))]

theorem reuse_before_await_races :
    async_race reuse_before_await 0 [⟨av_read 0 100, 7⟩] [⟨av_read 0 100, 9⟩] :=
  async_race_found true (by decide +kernel) (by decide +kernel)

/-- Another thread reads the destination with no barrier after the await. -/
def peer_without_barrier : List Code :=
  [Code.Seq (Issue (NNum 100) (NNum 0)) AwaitAll, Read r_var (NNum 100) Skip]

theorem peer_without_barrier_races :
    async_race peer_without_barrier 1 [⟨av_read 1 100, 7⟩] [⟨av_read 1 100, 107⟩] :=
  async_race_found false (by decide +kernel) (by decide +kernel)

/-- The barrier comes before the await: it does not publish a copy that its
issuer has not awaited. -/
def barrier_before_await : List Code :=
  [Code.Seq (Issue (NNum 100) (NNum 0)) (Code.Seq (Barrier 1) AwaitAll),
   Code.Seq (Barrier 1) (Read r_var (NNum 100) Skip)]

theorem barrier_before_await_races :
    async_race barrier_before_await 1 [⟨av_read 1 100, 7⟩] [⟨av_read 1 100, 107⟩] :=
  async_race_found false (by decide +kernel) (by decide +kernel)

/-- A second copy reads the destination of the first one while both are in
flight. -/
def chained : List Code :=
  [Code.Seq (Issue (NNum 100) (NNum 0))
     (Code.Seq (Issue (NNum 101) (NNum 100)) (Code.Seq AwaitAll (Read r_var (NNum 101) Skip)))]

theorem chained_races :
    async_race chained 0 [⟨av_read 0 101, 7⟩] [⟨av_read 0 101, 107⟩] :=
  async_race_found false (by decide +kernel) (by decide +kernel)

/-- A copy that is never awaited: the kernel has no completed reference
run. -/
def missing_wait : List Code := [Issue (NNum 100) (NNum 0)]

theorem missing_wait_rejected : arun 100 ramp missing_wait = none := by
  have h : (arun 100 ramp missing_wait).isSome = false := by decide +kernel
  cases hrun : arun 100 ramp missing_wait with
  | none => rfl
  | some r => rw [hrun] at h; cases h

/-- A second copy to a destination whose first copy is still in flight. -/
def double_issue : List Code :=
  [Code.Seq (Issue (NNum 100) (NNum 0)) (Code.Seq (Issue (NNum 100) (NNum 1)) AwaitAll)]

theorem double_issue_rejected : arun 100 ramp double_issue = none := by
  have h : (arun 100 ramp double_issue).isSome = false := by decide +kernel
  cases hrun : arun 100 ramp double_issue with
  | none => rfl
  | some r => rw [hrun] at h; cases h

end WarpDRF.Tests
