import WarpDRF.Scopes

/-
The launch of a kernel on a grid, as an instance of `Scopes`. No Rocq
counterpart.

A geometry is `gdim` blocks of `bdim` threads, in clusters of `cdim` blocks,
with warps of `wsize` threads (32 on a device; the examples use small
ones). Thread `tid` of the model is thread `tid % bdim` of block
`tid / bdim`. A collective is of one of three levels, which its label
carries: a warp primitive joins the threads of a warp, a block barrier
those of a block, a cluster barrier those of a cluster. Nothing joins two
clusters.

Memory is one address space. A global cell is its address. A shared array
has one copy per block: `Geometry.shared base size e` is cell `e` of the
copy of the thread's block, laid out from `base` on.
-/

namespace WarpDRF

open NExp BExp Mode Code NBinOp

structure Geometry where
  gdim : Nat
  cdim : Nat
  bdim : Nat
  wsize : Nat
  deriving DecidableEq, Repr

inductive Level where
  | warp
  | block
  | cluster
  deriving DecidableEq, Repr

def level_code : Level → Nat
  | Level.warp => 0
  | Level.block => 1
  | Level.cluster => 2

/-- The label of collective `n` of level `l`. -/
def level_label (l : Level) (n : Nat) : Nat := 3 * n + level_code l

def level_of (label : Nat) : Level :=
  if label % 3 = 0 then Level.warp else if label % 3 = 1 then Level.block else Level.cluster

theorem level_of_label (l : Level) (n : Nat) : level_of (level_label l n) = l := by
  cases l
  · have h : (3 * n + 0) % 3 = 0 := by omega
    simp [level_of, level_label, level_code]
  · have h : (3 * n + 1) % 3 = 1 := by omega
    simp [level_of, level_label, level_code, h]
  · have h : (3 * n + 2) % 3 = 2 := by omega
    simp [level_of, level_label, level_code, h]

namespace Geometry

def threads (g : Geometry) : Nat := g.gdim * g.bdim

/-- `blockIdx` and `threadIdx` of a thread of the model. -/
def block (g : Geometry) (tid : Nat) : Nat := tid / g.bdim
def thread (g : Geometry) (tid : Nat) : Nat := tid % g.bdim

def cluster (g : Geometry) (tid : Nat) : Nat := g.block tid / g.cdim

/-- A number for the thread's warp: the first thread of its block plus the
index of the warp in the block. -/
def warp (g : Geometry) (tid : Nat) : Nat := g.block tid * g.bdim + g.thread tid / g.wsize

/-- The class of a thread for a collective: by the level of its label. -/
def scope (g : Geometry) (label tid : Nat) : Nat :=
  match level_of label with
  | Level.warp => g.warp tid
  | Level.block => g.block tid
  | Level.cluster => g.cluster tid

theorem warp_le (g : Geometry) (tid : Nat) : g.warp tid ≤ tid := by
  unfold warp block thread
  have h1 := Nat.div_add_mod tid g.bdim
  have h2 : tid % g.bdim / g.wsize ≤ tid % g.bdim := Nat.div_le_self _ _
  have h3 : tid / g.bdim * g.bdim = g.bdim * (tid / g.bdim) := Nat.mul_comm _ _
  omega

theorem block_le (g : Geometry) (tid : Nat) : g.block tid ≤ tid := Nat.div_le_self _ _

theorem cluster_le (g : Geometry) (tid : Nat) : g.cluster tid ≤ tid :=
  Nat.le_trans (Nat.div_le_self _ _) (g.block_le tid)

theorem scope_bounded (g : Geometry) : bounded g.threads g.scope := by
  intro n tid htid
  unfold scope
  cases level_of n
  · exact Nat.lt_of_le_of_lt (g.warp_le tid) htid
  · exact Nat.lt_of_le_of_lt (g.block_le tid) htid
  · exact Nat.lt_of_le_of_lt (g.cluster_le tid) htid

/-- A warp lies inside a block. -/
theorem warp_block (g : Geometry) {t u : Nat} (h : g.warp t = g.warp u) :
    g.block t = g.block u := by
  by_cases hb : g.bdim = 0
  · simp [block, hb]
  · have hpos : 0 < g.bdim := Nat.pos_of_ne_zero hb
    have ht : g.thread t / g.wsize < g.bdim :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ hpos)
    have hu : g.thread u / g.wsize < g.bdim :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ hpos)
    exact (scoped_label_inj ht hu h).1

/-- A block lies inside a cluster. -/
theorem block_cluster (g : Geometry) {t u : Nat} (h : g.block t = g.block u) :
    g.cluster t = g.cluster u := by
  simp [cluster, h]

/-- The programs of the threads of a launch. -/
def launch (g : Geometry) (c : Code) : List Code := WarpDRF.launch g.threads g.scope c

/-- `threadIdx.x` and `blockIdx.x`. -/
def threadIdx (g : Geometry) : NExp := NBin NMod NTid (NNum g.bdim)
def blockIdx (g : Geometry) : NExp := NBin NDiv NTid (NNum g.bdim)

/-- Cell `e` of a shared array of `size` cells, in the copy of the thread's
block. The copies lie one after the other from `base` on. -/
def shared (g : Geometry) (base size : Nat) (e : NExp) : NExp :=
  NBin NPlus (NNum base) (NBin NPlus (NBin NMult g.blockIdx (NNum size)) e)

theorem shared_value (g : Geometry) (base size : Nat) {e : NExp} {tid v : Nat}
    (h : n_step tid e = some v) :
    n_step tid (g.shared base size e) = some (base + (g.block tid * size + v)) := by
  simp [shared, blockIdx, n_step, h, eval_nbin, block]

/-- Two blocks do not share a cell of a shared array, and a cell below
`base` is none. -/
theorem shared_local {base size b v b' v' : Nat} (hv : v < size) (hv' : v' < size)
    (h : base + (b * size + v) = base + (b' * size + v')) : b = b' ∧ v = v' :=
  scoped_label_inj hv hv' (Nat.add_left_cancel h)

end Geometry

/-- `__syncthreads()`, a warp barrier and a cluster barrier. -/
def SyncThreads (n : Nat) : Code := Barrier (level_label Level.block n)
def SyncWarp (n : Nat) : Code := Barrier (level_label Level.warp n)
def SyncCluster (n : Nat) : Code := Barrier (level_label Level.cluster n)

/-- A warp primitive: `Prim` with a label of the warp level. -/
def WarpPrim (n : Nat) (sync full : Bool) (f : List (Nat × List Nat) → Nat → Nat)
    (args : List NExp) (x : Var) (body : Code) : Code :=
  Prim (level_label Level.warp n) sync full f args x body

/-- The instance of barrier `n` of level `l` for class `k`, outside loops. -/
def Geometry.barrier_at (g : Geometry) (l : Level) (n k : Nat) : Instance :=
  (⟨scoped_label g.threads (level_label l n) k, true, false⟩, [])

/-- No collective of the kernel is a cluster barrier. -/
def block_levels (c : Code) : Prop := ∀ s ∈ sites c, level_of s.n ≠ Level.cluster

/-- Every collective of the kernel is a warp primitive. -/
def warp_levels (c : Code) : Prop := ∀ s ∈ sites c, level_of s.n = Level.warp

/-! What a launch means. -/

/-- The members of a group are of one class of the collective's level: one
warp, one block or one cluster. -/
theorem grid_groups {g : Geometry} {c : Code} {input : Nat → Nat} {trace : List Event}
    {last : State} (hexec : execution input (initial (g.launch c)) trace last) :
    ∀ i group, Event.Sync i group ∈ trace →
      ∃ s0 ∈ sites c, ∃ k, i.1 = ⟨scoped_label g.threads s0.n k, s0.sync, s0.full⟩ ∧
        ∀ t ∈ group, t < g.threads ∧ g.scope s0.n t = k :=
  scoped_groups_class g.scope_bounded hexec

/-- Nothing orders two clusters: a launch without a race has no conflict
between them. -/
theorem grid_drf_within_cluster {g : Geometry} {c : Code} {input : Nat → Nat}
    {trace : List Event} {last : State}
    (hexec : execution input (initial (g.launch c)) trace last) (hdrf : MemDRF trace)
    {i j : Nat} {e f : Observation}
    (hi : trace[i]? = some (Event.Memory e)) (hj : trace[j]? = some (Event.Memory f))
    (hconf : Conflict e.access f.access) :
    g.cluster e.access.av_owner = g.cluster f.access.av_owner := by
  refine launch_drf_within (P := g.cluster) g.scope_bounded ?_ hexec hdrf hi hj hconf
  intro s _ t u _ _ h
  unfold Geometry.scope at h
  cases hl : level_of s.n <;> rw [hl] at h
  · exact g.block_cluster (g.warp_block h)
  · exact g.block_cluster h
  · exact h

/-- Without cluster barriers nothing orders two blocks: a launch without a
race has no conflict between them. -/
theorem grid_drf_within_block {g : Geometry} {c : Code} {input : Nat → Nat}
    {trace : List Event} {last : State} (hlevels : block_levels c)
    (hexec : execution input (initial (g.launch c)) trace last) (hdrf : MemDRF trace)
    {i j : Nat} {e f : Observation}
    (hi : trace[i]? = some (Event.Memory e)) (hj : trace[j]? = some (Event.Memory f))
    (hconf : Conflict e.access f.access) :
    g.block e.access.av_owner = g.block f.access.av_owner := by
  refine launch_drf_within (P := g.block) g.scope_bounded ?_ hexec hdrf hi hj hconf
  intro s hs t u _ _ h
  unfold Geometry.scope at h
  cases hl : level_of s.n <;> rw [hl] at h
  · exact g.warp_block h
  · exact h
  · exact absurd hl (hlevels s hs)

/-- With warp primitives only, nothing orders two warps. -/
theorem grid_drf_within_warp {g : Geometry} {c : Code} {input : Nat → Nat}
    {trace : List Event} {last : State} (hlevels : warp_levels c)
    (hexec : execution input (initial (g.launch c)) trace last) (hdrf : MemDRF trace)
    {i j : Nat} {e f : Observation}
    (hi : trace[i]? = some (Event.Memory e)) (hj : trace[j]? = some (Event.Memory f))
    (hconf : Conflict e.access f.access) :
    g.warp e.access.av_owner = g.warp f.access.av_owner := by
  refine launch_drf_within (P := g.warp) g.scope_bounded ?_ hexec hdrf hi hj hconf
  intro s hs t u _ _ h
  unfold Geometry.scope at h
  rw [hlevels s hs] at h
  exact h

/-- Complete participation in a launch whose reference execution has no
race: if every group of the reference is a whole warp, block or cluster,
so is every group of every completed execution. -/
theorem grid_participation {g : Geometry} {c : Code} {fuel : Nat} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : State}
    (hreference : run fuel input (g.launch c) = some (reference_trace, reference_last))
    (hdrf : MemDRF reference_trace)
    (hcomplete : ScopedParticipation g.threads g.scope c reference_trace)
    {trace : List Event} {last : State}
    (hexec : execution input (initial (g.launch c)) trace last) (hdone : finished last) :
    ScopedParticipation g.threads g.scope c trace :=
  scoped_participation_transfers (agreement_from_drf hreference hdrf hexec hdone).1 hcomplete

/-! The guarantee, for a launch. These are the theorems of `Agree`,
`Delayed` and `AsyncAgree` at the programs of the launch: they hold for any
programs. -/

/-- A launch whose reference execution has no race: every completed
execution has the reference's groups, reads and final memory. -/
theorem grid_agreement {g : Geometry} {c : Code} {fuel : Nat} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : State}
    (hreference : run fuel input (g.launch c) = some (reference_trace, reference_last))
    (hdrf : MemDRF reference_trace) {trace : List Event} {last : State}
    (hexec : execution input (initial (g.launch c)) trace last) (hdone : finished last) :
    same_observations input reference_trace reference_last trace last :=
  agreement_from_drf hreference hdrf hexec hdone

/-- The same when stores become visible late. -/
theorem grid_delayed_agreement {g : Geometry} {c : Code} {fuel : Nat} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : State}
    (hreference : run fuel input (g.launch c) = some (reference_trace, reference_last))
    (hdrf : MemDRF reference_trace) {trace : List Event} {last : State}
    (hcompleted : delayed_completed input (g.launch c) trace last) :
    same_observations input reference_trace reference_last trace last :=
  delayed_agreement_from_drf hreference hdrf hcompleted

/-- The same with asynchronous copies, which run at any time between their
issue and the wait that covers their group. -/
theorem grid_async_agreement {g : Geometry} {c : Code} {fuel : Nat} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : AState}
    (hreference : arun fuel input (g.launch c) = some (reference_trace, reference_last))
    (hdrf : MemDRF reference_trace) {trace : List Event} {last : State}
    (hcompleted : async_completed input (g.launch c) trace last) :
    same_observations input reference_trace reference_last.base trace last :=
  async_agreement (g.launch c) fuel input reference_trace reference_last hreference hdrf
    trace last hcompleted

end WarpDRF
