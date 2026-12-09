import WarpDRF.PlaceSteps
import WarpDRF.AsyncAgree

/-
The model with levels: a grid of blocks, blocks of warps. No Rocq
counterpart.

`Grid` launches a kernel on a grid by giving every thread its own copy of
the kernel, relabelled so that a collective is shared by the threads of one
class, and running the copies in the model of one warp. That model releases
a collective as soon as no thread may still reach it, whoever has arrived.
For a warp primitive this is the rule of the device. A barrier of a block
is another thing: `__syncthreads()` is for the whole block.

Here the levels are in the rules. Every thread runs the kernel as it is
written. A collective is an instance of the kernel together with a class of
its level, a warp, a block or a cluster:

* a warp primitive fires when no thread of the warp may still reach it;
* a barrier of a block or a cluster fires when every thread of the block or
  the cluster has arrived at it;
* a thread, or a copy it issued, uses a global cell or a cell of the shared
  memory of its own block, and nothing else.

`nadvance` is the reference, with immediate visibility; `ndadvance` is the
device, on which a store is seen by other threads only after a barrier and
a copy runs between its issue and its wait. A thread's own step is the step
of `Async`.

The rule for barriers is strict: it is the use that a kernel has to make of
a barrier, complete participation, and a kernel that makes another use of
one is stuck. It is not what a device does with such a kernel; `Barriers`
has the rule of PTX and proves that the two agree for the kernels that a
checker accepts.

The theorems connect this model and the embedding. An execution with levels
is an execution of the embedding (`native_embeds`, `device_embeds`), so
every theorem about the embedding's executions holds here:
`native_guarantee`. The executions with levels are exactly those of the
embedding in which every barrier of a block or a cluster has its whole
class and every access is to a cell the thread may use
(`native_iff_embedding`, `device_iff_embedding`). A kernel whose reference
run has a barrier with a part of its class does not complete here
(`partial_barrier_stuck`), nor does one that uses the shared memory of
another block (`foreign_access_stuck`).
-/

namespace WarpDRF

open NExp BExp Mode Code

/-! The programs of the embedding, for the codes of the threads. -/

def placed (N : Nat) (scope : Nat → Nat → Nat) (codes : List Code) : List Code :=
  codes.mapIdx (fun tid c => place N scope tid c)

theorem placed_length (N : Nat) (scope : Nat → Nat → Nat) (codes : List Code) :
    (placed N scope codes).length = codes.length := by
  simp [placed]

theorem placed_nth (N : Nat) (scope : Nat → Nat → Nat) (codes : List Code) (tid : Nat) :
    (placed N scope codes)[tid]? = (codes[tid]?).map (place N scope tid) := by
  simp [placed]

theorem placed_replicate (N : Nat) (scope : Nat → Nat → Nat) (c : Code) :
    placed N scope (List.replicate N c) = launch N scope c := by
  apply List.ext_getElem?
  intro tid
  rw [placed_nth, List.getElem?_replicate]
  unfold launch
  rw [List.getElem?_map]
  by_cases h : tid < N
  · simp [h]
  · simp [h]

theorem placed_replace (N : Nat) (scope : Nat → Nat → Nat) (tid : Nat) (c : Code)
    (codes : List Code) :
    placed N scope (replace_thread tid c codes) =
      replace_thread tid (place N scope tid c) (placed N scope codes) := by
  simp [placed, replace_thread, List.mapIdx_set]

theorem placed_finished (N : Nat) (scope : Nat → Nat → Nat) (m m' : Mem) (codes : List Code) :
    finished ⟨m, placed N scope codes⟩ ↔ finished ⟨m', codes⟩ := by
  simp only [finished]
  constructor
  · intro h c hc
    obtain ⟨tid, htid⟩ := List.mem_iff_getElem?.mp hc
    have hp : (placed N scope codes)[tid]? = some (place N scope tid c) := by
      rw [placed_nth, htid]; rfl
    exact (place_done N scope tid c).mp (h _ (List.mem_iff_getElem?.mpr ⟨tid, hp⟩))
  · intro h c hc
    obtain ⟨tid, htid⟩ := List.mem_iff_getElem?.mp hc
    rw [placed_nth] at htid
    cases hc0 : codes[tid]? with
    | none => simp [hc0] at htid
    | some c0 =>
        simp only [hc0, Option.map_some, Option.some.injEq] at htid
        subst htid
        exact (place_done N scope tid c0).mpr (h _ (List.mem_iff_getElem?.mpr ⟨tid, hc0⟩))

/-! A class of threads. -/

/-- The threads of class `k` of the collective labelled `n` whose code
satisfies `p`. -/
def pick (scope : Nat → Nat → Nat) (n k : Nat) (p : Code → Bool) (codes : List Code) :
    List Nat :=
  (List.range codes.length).filter (fun tid =>
    decide (scope n tid = k) &&
      match codes[tid]? with
      | some c => p c
      | none => false)

theorem pick_spec {scope : Nat → Nat → Nat} {n k : Nat} {p : Code → Bool} {codes : List Code}
    {tid : Nat} :
    tid ∈ pick scope n k p codes ↔ scope n tid = k ∧ ∃ c, codes[tid]? = some c ∧ p c = true := by
  simp only [pick, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hk, hp⟩
    cases hc : codes[tid]? with
    | none => simp [hc] at hp
    | some c => exact ⟨hk, c, rfl, by simpa [hc] using hp⟩
  · rintro ⟨hk, c, hc, hp⟩
    exact ⟨nth_error_Some_lt hc, hk, by simp [hc, hp]⟩

theorem pick_nil {scope : Nat → Nat → Nat} {n k : Nat} {p : Code → Bool} {codes : List Code} :
    pick scope n k p codes = [] ↔
      ∀ (tid : Nat) c, scope n tid = k → codes[tid]? = some c → p c = false := by
  constructor
  · intro hnil tid c hk hc
    cases hp : p c with
    | false => rfl
    | true =>
        have hin : tid ∈ pick scope n k p codes := pick_spec.mpr ⟨hk, c, hc, hp⟩
        rw [hnil] at hin
        cases hin
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro tid hin
    obtain ⟨hk, c, hc, hp⟩ := pick_spec.mp hin
    rw [h tid c hk hc] at hp
    cases hp

/-- The threads of a class in the embedding's programs: selecting by a
property of the placed code that holds only in class `k`. -/
theorem select_placed {N : Nat} {scope : Nat → Nat → Nat} {codes : List Code}
    (hlen : codes.length = N) (n k : Nat) (p q : Code → Bool)
    (hpq : ∀ tid c, tid < N → p (place N scope tid c) = (decide (scope n tid = k) && q c)) :
    select p (placed N scope codes) = pick scope n k q codes := by
  unfold select pick
  rw [placed_length]
  apply List.filter_congr
  intro tid htid
  rw [List.mem_range] at htid
  rw [placed_nth]
  cases hc : codes[tid]? with
  | none => simp
  | some c => exact hpq tid c (by omega)

theorem arrived_placed {N : Nat} {scope : Nat → Nat → Nat} (hb : bounded N scope)
    {codes : List Code} (hlen : codes.length = N) {k : Nat} (hk : k < N) (i : Instance) :
    arrived (named N i k) (placed N scope codes) = pick scope i.1.n k (waits_at i) codes :=
  select_placed hlen i.1.n k _ _ (fun _ c htid => waits_at_place hb htid hk i c)

theorem unknown_placed {N : Nat} {scope : Nat → Nat → Nat} (hb : bounded N scope)
    {codes : List Code} (hlen : codes.length = N) {k : Nat} (hk : k < N) (i : Instance) :
    unknown (named N i k) (placed N scope codes) =
      pick scope i.1.n k (fun c => may_reach i c && !waits_at i c) codes := by
  refine select_placed hlen i.1.n k _ _ ?_
  intro tid c htid
  rw [may_reach_place hb htid hk, waits_at_place hb htid hk]
  cases decide (scope i.1.n tid = k) <;> simp

/-- The values the waiting threads of class `k` supply. -/
def class_values (scope : Nat → Nat → Nat) (i : Instance) (k : Nat) (codes : List Code) :
    List (Nat × List Nat) :=
  (List.range codes.length).flatMap (fun tid =>
    if scope i.1.n tid = k then
      match codes[tid]? with
      | some c => supply i tid c
      | none => []
    else [])

theorem supplied_placed {N : Nat} {scope : Nat → Nat → Nat} (hb : bounded N scope)
    {codes : List Code} (hlen : codes.length = N) {k : Nat} (hk : k < N) (i : Instance) :
    supplied (named N i k) (placed N scope codes) = class_values scope i k codes := by
  unfold supplied class_values
  rw [placed_length, List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro tid htid
  rw [List.mem_range] at htid
  rw [placed_nth]
  cases hc : codes[tid]? with
  | none => simp
  | some c => exact supply_place hb (by omega) hk i c

/-- The release of class `k`: each waiting thread of the class gets its
result and resumes. -/
def release_class (scope : Nat → Nat → Nat) (i : Instance) (k : Nat) (codes : List Code) :
    List Code :=
  codes.mapIdx (fun tid c =>
    if scope i.1.n tid = k then release_one i (class_values scope i k codes) tid c else c)

theorem release_class_length (scope : Nat → Nat → Nat) (i : Instance) (k : Nat)
    (codes : List Code) : (release_class scope i k codes).length = codes.length := by
  simp [release_class]

theorem release_placed {N : Nat} {scope : Nat → Nat → Nat} (hb : bounded N scope)
    {codes : List Code} (hlen : codes.length = N) {k : Nat} (hk : k < N) (i : Instance) :
    release (named N i k) (placed N scope codes) =
      placed N scope (release_class scope i k codes) := by
  apply List.ext_getElem?
  intro tid
  rw [release_nth, placed_nth, placed_nth, supplied_placed hb hlen hk]
  unfold release_class
  rw [List.getElem?_mapIdx]
  cases hc : codes[tid]? with
  | none => rfl
  | some c =>
      have htid : tid < N := by rw [← hlen]; exact nth_error_Some_lt hc
      simp only [Option.map_some]
      rw [release_one_place hb htid hk]

/-! The rule of each level. -/

/-- The threads of class `k` that have arrived at instance `i`. -/
def Geometry.present (g : Geometry) (i : Instance) (k : Nat) (codes : List Code) : List Nat :=
  pick g.scope i.1.n k (waits_at i) codes

/-- The threads the collective still waits for. A warp primitive waits for
the threads of the warp that may reach it and have not arrived (SIMT-Step's
unknown set). A barrier of a block or a cluster waits for every thread of
the block or the cluster that has not arrived. -/
def Geometry.missing (g : Geometry) (i : Instance) (k : Nat) (codes : List Code) : List Nat :=
  match level_of i.1.n with
  | Level.warp => pick g.scope i.1.n k (fun c => may_reach i c && !waits_at i c) codes
  | _ => pick g.scope i.1.n k (fun c => !waits_at i c) codes

/-- The collective of instance `i` in class `k` fires when somebody has
arrived and nobody is missing: its group, and the codes after it. -/
def Geometry.fire (g : Geometry) (i : Instance) (k : Nat) (codes : List Code) :
    Option (List Nat × List Code) :=
  match g.present i k codes, g.missing i k codes with
  | t :: group, [] => some (t :: group, release_class g.scope i k codes)
  | _, _ => none

theorem fire_view {g : Geometry} {i : Instance} {k : Nat} {codes : List Code}
    {group : List Nat} {codes' : List Code} (h : g.fire i k codes = some (group, codes')) :
    g.present i k codes = group ∧ group ≠ [] ∧ g.missing i k codes = [] ∧
      codes' = release_class g.scope i k codes := by
  unfold Geometry.fire at h
  cases hp : g.present i k codes with
  | nil => simp [hp] at h
  | cons t rest =>
      cases hm : g.missing i k codes with
      | cons u more => simp [hp, hm] at h
      | nil =>
          simp only [hp, hm, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, by simp, rfl, rfl⟩

theorem fire_build {g : Geometry} {i : Instance} {k : Nat} {codes : List Code}
    (hp : g.present i k codes ≠ []) (hm : g.missing i k codes = []) :
    g.fire i k codes = some (g.present i k codes, release_class g.scope i k codes) := by
  unfold Geometry.fire
  rw [hm]
  cases hpres : g.present i k codes with
  | nil => exact absurd hpres hp
  | cons t rest => rfl

/-- Nobody missing: no thread of the class may reach the instance without
having arrived. -/
theorem missing_nil_unknown {g : Geometry} {i : Instance} {k : Nat} {codes : List Code}
    (hm : g.missing i k codes = []) :
    pick g.scope i.1.n k (fun c => may_reach i c && !waits_at i c) codes = [] := by
  unfold Geometry.missing at hm
  cases hl : level_of i.1.n <;> rw [hl] at hm
  · exact hm
  all_goals
    apply pick_nil.mpr
    intro tid c hk hc
    have := pick_nil.mp hm tid c hk hc
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false] at this
    simp [this]

/-- A firing collective is a release of the embedding. -/
theorem fire_placed {g : Geometry} {i : Instance} {k : Nat} {codes : List Code}
    {group : List Nat} {codes' : List Code} (hlen : codes.length = g.threads)
    (h : g.fire i k codes = some (group, codes')) :
    k < g.threads ∧
    arrived (named g.threads i k) (placed g.threads g.scope codes) = group ∧ group ≠ [] ∧
    unknown (named g.threads i k) (placed g.threads g.scope codes) = [] ∧
    release (named g.threads i k) (placed g.threads g.scope codes) =
      placed g.threads g.scope codes' := by
  obtain ⟨hp, hne, hm, rfl⟩ := fire_view h
  have hk : k < g.threads := by
    cases group with
    | nil => exact absurd rfl hne
    | cons t rest =>
        have hin : t ∈ g.present i k codes := by rw [hp]; simp
        obtain ⟨hs, c, hc, _⟩ := pick_spec.mp hin
        have ht : t < g.threads := by rw [← hlen]; exact nth_error_Some_lt hc
        rw [← hs]
        exact g.scope_bounded _ t ht
  refine ⟨hk, ?_, hne, ?_, release_placed g.scope_bounded hlen hk i⟩
  · rw [arrived_placed g.scope_bounded hlen hk]; exact hp
  · rw [unknown_placed g.scope_bounded hlen hk]; exact missing_nil_unknown hm

/-! Shared memory. -/

/-- Where the shared memories lie: cells below `base` are global, and block
`b` has the `size` cells from `base + b * size` on. -/
structure Layout where
  base : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- May a thread of block `b` use cell `a`? -/
def Layout.admits (L : Layout) (b a : Nat) : Bool :=
  decide (a < L.base) ||
    (decide (L.base + b * L.size ≤ a) && decide (a < L.base + (b + 1) * L.size))

/-- The thread behind an actor of a trace: a thread is itself, and the
agent of a copy is the thread that issued it. -/
def Geometry.thread_of (g : Geometry) (actor : Nat) : Nat := actor % g.threads

theorem thread_of_thread {g : Geometry} {tid : Nat} (h : tid < g.threads) :
    g.thread_of tid = tid := Nat.mod_eq_of_lt h

theorem thread_of_agent {g : Geometry} {tid : Nat} (h : tid < g.threads) (dst : Nat) :
    g.thread_of (agent g.threads tid dst) = tid := by
  unfold Geometry.thread_of agent
  rw [Nat.add_mul_mod_self_left, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt h

/-- An access must be to a cell its thread may use. -/
def Geometry.allows (g : Geometry) (L : Layout) (e : Option Event) : Bool :=
  match e with
  | some (Event.Memory o) =>
      L.admits (g.block (g.thread_of o.access.av_owner)) o.access.av_index
  | _ => true

/-- A step that is taken only if its event passes. -/
def guard {S : Type} (ok : Option Event → Bool) (r : Option (Option Event × S)) :
    Option (Option Event × S) :=
  match r with
  | some (e, s) => if ok e then some (e, s) else none
  | none => none

theorem guard_some {S : Type} {ok : Option Event → Bool} {r : Option (Option Event × S)}
    {e : Option Event} {s : S} :
    guard ok r = some (e, s) ↔ r = some (e, s) ∧ ok e = true := by
  unfold guard
  cases r with
  | none => simp
  | some p =>
      obtain ⟨e', s'⟩ := p
      by_cases h : ok e' = true
      · simp only [h, if_true, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, h⟩
        · rintro ⟨⟨rfl, rfl⟩, _⟩; exact ⟨rfl, rfl⟩
      · simp only [h, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq]
        constructor
        · intro hf; cases hf
        · rintro ⟨⟨rfl, rfl⟩, h'⟩; exact absurd h' h

/-! The reference: immediate visibility. -/

/-- A step of a thread, a collective of an instance in a class, or a step
of the copy that thread `tid` issued to `dst`. -/
inductive NAction where
  | Thread (tid : Nat)
  | Collective (i : Instance) (k : Nat)
  | Copy (tid dst : Nat) (land : Bool)
  deriving DecidableEq, Repr

def nadvance (g : Geometry) (L : Layout) (input : Nat → Nat) (a : NAction) (st : AState) :
    Option (Option Event × AState) :=
  match a with
  | NAction.Thread tid => guard (g.allows L) (aadvance input (AAction.Thread tid) st)
  | NAction.Copy tid dst land =>
      guard (g.allows L) (aadvance input (AAction.Copy tid dst land) st)
  | NAction.Collective i k =>
      match g.fire i k st.base.threads with
      | some (group, codes) =>
          some (some (Event.Sync (named g.threads i k) group),
            ⟨⟨st.base.memory, codes⟩, st.flights⟩)
      | none => none

inductive nexecution (g : Geometry) (L : Layout) (input : Nat → Nat) :
    AState → List Event → AState → Prop where
  | nexecution_refl : ∀ s, nexecution g L input s [] s
  | nexecution_step : ∀ a s e s' trace last,
      nadvance g L input a s = some (e, s') →
      nexecution g L input s' trace last →
      nexecution g L input s (emit_event e trace) last

/-- Every thread of the grid starts with the kernel. -/
def ninitial (g : Geometry) (c : Code) : AState := ainitial (List.replicate g.threads c)

/-- A state of the embedding: the codes placed. -/
def aplaced (g : Geometry) (st : AState) : AState :=
  ⟨⟨st.base.memory, placed g.threads g.scope st.base.threads⟩, st.flights⟩

theorem aplaced_initial (g : Geometry) (c : Code) :
    aplaced g (ninitial g c) = ainitial (g.launch c) := by
  simp [aplaced, ninitial, ainitial, initial, placed_replicate, Geometry.launch]

theorem aplaced_finished (g : Geometry) (st : AState) :
    afinished (aplaced g st) ↔ afinished st := by
  unfold afinished aplaced
  simp only [placed_length]
  rw [placed_finished g.threads g.scope st.base.memory st.base.memory st.base.threads]

/-! An execution with levels is an execution of the embedding. -/

theorem advance_thread_placed (N : Nat) (scope : Nat → Nat → Nat) (input : Nat → Nat)
    (tid : Nat) (m : Mem) (codes : List Code) :
    advance input (Action.Thread tid) ⟨m, placed N scope codes⟩ =
      (advance input (Action.Thread tid) ⟨m, codes⟩).map
        (fun r => (r.1, (⟨r.2.memory, placed N scope r.2.threads⟩ : State))) := by
  simp only [advance]
  rw [placed_nth]
  cases hc : codes[tid]? with
  | none => rfl
  | some c =>
      simp only [Option.map_some]
      rw [step_place]
      cases hs : step tid input m c with
      | none => rfl
      | some r => simp [place_result, placed_replace]

theorem aadvance_thread_placed (g : Geometry) (input : Nat → Nat) (tid : Nat) (st : AState) :
    aadvance input (AAction.Thread tid) (aplaced g st) =
      (aadvance input (AAction.Thread tid) st).map (fun r => (r.1, aplaced g r.2)) := by
  obtain ⟨⟨m, codes⟩, fl⟩ := st
  simp only [aadvance, aplaced]
  rw [placed_nth]
  cases hc : codes[tid]? with
  | none => rfl
  | some c =>
      simp only [Option.map_some, at_async_place]
      cases hat : at_async c with
      | some op =>
          simp only [placed_length]
          cases hs : async_step codes.length tid op (fl tid) with
          | none => rfl
          | some r => simp [pass_async_place, placed_replace]
      | none =>
          simp only []
          rw [advance_thread_placed]
          cases hadv : advance input (Action.Thread tid) ⟨m, codes⟩ with
          | none => rfl
          | some r => rfl

theorem aadvance_copy_placed (g : Geometry) (input : Nat → Nat) (tid dst : Nat) (land : Bool)
    (st : AState) :
    aadvance input (AAction.Copy tid dst land) (aplaced g st) =
      (aadvance input (AAction.Copy tid dst land) st).map (fun r => (r.1, aplaced g r.2)) := by
  obtain ⟨⟨m, codes⟩, fl⟩ := st
  simp only [aadvance, aplaced, placed_length]
  by_cases h : tid < codes.length
  · simp only [h, if_true]
    cases hs : copy_step input m (agent codes.length tid dst) dst land (fl tid) with
    | none => rfl
    | some r => rfl
  · simp [h]

theorem advance_length {input : Nat → Nat} {a : Action} {st : State} {e : Option Event}
    {st' : State} (h : advance input a st = some (e, st')) :
    st'.threads.length = st.threads.length := by
  cases a with
  | Thread tid =>
      obtain ⟨c, o, m', c', _, _, _, rfl⟩ := thread_view h
      exact replace_thread_length _ _ _
  | Release i =>
      obtain ⟨_, _, _, rfl⟩ := release_view h
      exact release_length _ _

/-- A step of a thread or of a copy keeps the number of threads, and its
event is not a collective. -/
theorem aadvance_thread_facts {input : Nat → Nat} {tid : Nat} {s : AState}
    {e : Option Event} {s' : AState} (h : aadvance input (AAction.Thread tid) s = some (e, s')) :
    s'.base.threads.length = s.base.threads.length ∧
      ∀ i group, e ≠ some (Event.Sync i group) := by
  simp only [aadvance] at h
  cases hc : s.base.threads[tid]? with
  | none => simp [hc] at h
  | some c =>
      simp only [hc] at h
      cases hat : at_async c with
      | some op =>
          simp only [hat] at h
          cases hs : async_step s.base.threads.length tid op (s.flights tid) with
          | none => simp [hs] at h
          | some r =>
              simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨replace_thread_length _ _ _, fun i group hne => by cases hne⟩
      | none =>
          simp only [hat] at h
          cases hadv : advance input (Action.Thread tid) s.base with
          | none => simp [hadv] at h
          | some r =>
              simp only [hadv, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨advance_length hadv, ?_⟩
              obtain ⟨c, o, m', c', _, _, he, _⟩ := thread_view hadv
              intro i group hne
              rw [he] at hne
              cases o <;> cases hne

theorem aadvance_copy_facts {input : Nat → Nat} {tid dst : Nat} {land : Bool} {s : AState}
    {e : Option Event} {s' : AState}
    (h : aadvance input (AAction.Copy tid dst land) s = some (e, s')) :
    s'.base.threads.length = s.base.threads.length ∧
      ∀ i group, e ≠ some (Event.Sync i group) := by
  simp only [aadvance] at h
  by_cases hlt : tid < s.base.threads.length
  · simp only [hlt, if_true] at h
    cases hs : copy_step input s.base.memory (agent s.base.threads.length tid dst) dst land
        (s.flights tid) with
    | none => simp [hs] at h
    | some r =>
        simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, fun i group hne => by cases hne⟩
  · simp [hlt] at h

theorem nadvance_embeds {g : Geometry} {L : Layout} {input : Nat → Nat} {a : NAction}
    {st : AState} {e : Option Event} {st' : AState}
    (hlen : st.base.threads.length = g.threads)
    (h : nadvance g L input a st = some (e, st')) :
    (∃ a', aadvance input a' (aplaced g st) = some (e, aplaced g st')) ∧
      st'.base.threads.length = g.threads := by
  cases a with
  | Thread tid =>
      simp only [nadvance] at h
      obtain ⟨h, _⟩ := guard_some.mp h
      refine ⟨⟨AAction.Thread tid, ?_⟩, ?_⟩
      · rw [aadvance_thread_placed, h]; rfl
      · rw [(aadvance_thread_facts h).1]; exact hlen
  | Copy tid dst land =>
      simp only [nadvance] at h
      obtain ⟨h, _⟩ := guard_some.mp h
      refine ⟨⟨AAction.Copy tid dst land, ?_⟩, ?_⟩
      · rw [aadvance_copy_placed, h]; rfl
      · rw [(aadvance_copy_facts h).1]; exact hlen
  | Collective i k =>
      simp only [nadvance] at h
      cases hf : g.fire i k st.base.threads with
      | none => simp [hf] at h
      | some r =>
          obtain ⟨group, codes'⟩ := r
          simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨_, harr, hne, hunk, hrel⟩ := fire_placed hlen hf
          refine ⟨⟨AAction.Release (named g.threads i k), ?_⟩, ?_⟩
          · simp only [aadvance, aplaced]
            rw [release_build
              (st := ⟨st.base.memory, placed g.threads g.scope st.base.threads⟩)
              (by rw [harr]; exact hne) hunk]
            simp [harr, hrel]
          · obtain ⟨_, _, _, rfl⟩ := fire_view hf
            rw [release_class_length]; exact hlen

theorem native_embeds_from {g : Geometry} {L : Layout} {input : Nat → Nat} {st : AState}
    {trace : List Event} {last : AState} (hexec : nexecution g L input st trace last)
    (hlen : st.base.threads.length = g.threads) :
    aexecution input (aplaced g st) trace (aplaced g last) ∧
      last.base.threads.length = g.threads := by
  induction hexec with
  | nexecution_refl s => exact ⟨aexecution.aexecution_refl _, hlen⟩
  | nexecution_step a s e s' trace last hstep _ ih =>
      obtain ⟨⟨a', hflat⟩, hlen'⟩ := nadvance_embeds hlen hstep
      obtain ⟨hrest, hlast⟩ := ih hlen'
      exact ⟨aexecution.aexecution_step a' _ e _ trace _ hflat hrest, hlast⟩

theorem ninitial_length (g : Geometry) (c : Code) :
    (ninitial g c).base.threads.length = g.threads := by
  simp [ninitial, ainitial, initial]

/-- An execution of the reference with levels is an execution of the
embedding, with the same trace and memory. -/
theorem native_embeds {g : Geometry} {L : Layout} {c : Code} {input : Nat → Nat}
    {trace : List Event} {last : AState}
    (hexec : nexecution g L input (ninitial g c) trace last) :
    aexecution input (ainitial (g.launch c)) trace (aplaced g last) := by
  rw [← aplaced_initial]
  exact (native_embeds_from hexec (ninitial_length g c)).1

/-! What the levels add: whole barriers and private shared memory. -/

/-- Every barrier of a block or a cluster has its whole class. -/
def barriers_whole (g : Geometry) (trace : List Event) : Prop :=
  ∀ i k group, Event.Sync (named g.threads i k) group ∈ trace →
    level_of i.1.n ≠ Level.warp →
    ∀ t, t < g.threads → g.scope i.1.n t = k → t ∈ group

/-- Every access is to a global cell or to the shared memory of the block
of its thread. -/
def private_trace (g : Geometry) (L : Layout) (trace : List Event) : Prop :=
  ∀ e ∈ trace, g.allows L (some e) = true

theorem mem_emit_event {e : Option Event} {trace : List Event} {x : Event} :
    x ∈ emit_event e trace ↔ e = some x ∨ x ∈ trace := by
  cases e with
  | none => simp [emit_event]
  | some y => simp [emit_event, eq_comm]

theorem nadvance_allows {g : Geometry} {L : Layout} {input : Nat → Nat} {a : NAction}
    {st : AState} {e : Option Event} {st' : AState}
    (h : nadvance g L input a st = some (e, st')) : g.allows L e = true := by
  cases a with
  | Thread tid => simp only [nadvance] at h; exact (guard_some.mp h).2
  | Copy tid dst land => simp only [nadvance] at h; exact (guard_some.mp h).2
  | Collective i k =>
      simp only [nadvance] at h
      cases hf : g.fire i k st.base.threads with
      | none => simp [hf] at h
      | some r =>
          simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          rfl

/-- Nobody missing at a barrier of a block or a cluster: the whole class
has arrived. -/
theorem missing_nil_whole {g : Geometry} {i : Instance} {k : Nat} {codes : List Code}
    (hlen : codes.length = g.threads) (hm : g.missing i k codes = [])
    (hl : level_of i.1.n ≠ Level.warp) {t : Nat} (ht : t < g.threads)
    (hs : g.scope i.1.n t = k) : t ∈ g.present i k codes := by
  have hnil : pick g.scope i.1.n k (fun c => !waits_at i c) codes = [] := by
    unfold Geometry.missing at hm
    cases hlv : level_of i.1.n <;> rw [hlv] at hm
    · exact absurd hlv hl
    · exact hm
    · exact hm
  obtain ⟨c, hc⟩ : ∃ c, codes[t]? = some c := by
    have hlt : t < codes.length := by omega
    exact ⟨codes[t], List.getElem?_eq_getElem hlt⟩
  have hw := pick_nil.mp hnil t c hs hc
  simp only [Bool.not_eq_eq_eq_not, Bool.not_false] at hw
  exact pick_spec.mpr ⟨hs, c, hc, hw⟩

theorem nadvance_whole {g : Geometry} {L : Layout} {input : Nat → Nat} {a : NAction}
    {st : AState} {e : Option Event} {st' : AState}
    (hlen : st.base.threads.length = g.threads)
    (h : nadvance g L input a st = some (e, st')) :
    ∀ i k group, e = some (Event.Sync (named g.threads i k) group) →
      level_of i.1.n ≠ Level.warp →
      ∀ t, t < g.threads → g.scope i.1.n t = k → t ∈ group := by
  intro i k group he hl t ht hs
  cases a with
  | Thread tid =>
      simp only [nadvance] at h
      exact absurd he ((aadvance_thread_facts (guard_some.mp h).1).2 _ _)
  | Copy tid dst land =>
      simp only [nadvance] at h
      exact absurd he ((aadvance_copy_facts (guard_some.mp h).1).2 _ _)
  | Collective i0 k0 =>
      simp only [nadvance] at h
      cases hf : g.fire i0 k0 st.base.threads with
      | none => simp [hf] at h
      | some r =>
          obtain ⟨group0, codes'⟩ := r
          simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          simp only [Option.some.injEq, Event.Sync.injEq] at he
          obtain ⟨hname, rfl⟩ := he
          obtain ⟨hk0, _, _, _, _⟩ := fire_placed hlen hf
          have hk : k < g.threads := by rw [← hs]; exact g.scope_bounded _ t ht
          obtain ⟨rfl, rfl⟩ := named_inj hk0 hk hname
          obtain ⟨hp, _, hm, _⟩ := fire_view hf
          rw [← hp]
          exact missing_nil_whole hlen hm hl ht hs

/-- With levels, a barrier of a block or a cluster always has its whole
class. -/
theorem native_whole_from {g : Geometry} {L : Layout} {input : Nat → Nat} {st : AState}
    {trace : List Event} {last : AState} (hexec : nexecution g L input st trace last)
    (hlen : st.base.threads.length = g.threads) : barriers_whole g trace := by
  induction hexec with
  | nexecution_refl s => intro i k group hin; cases hin
  | nexecution_step a s e s' trace last hstep _ ih =>
      intro i k group hin hl t ht hs
      rcases mem_emit_event.mp hin with he | hin
      · exact nadvance_whole hlen hstep i k group he hl t ht hs
      · exact ih (nadvance_embeds hlen hstep).2 i k group hin hl t ht hs

/-- With levels, no thread uses the shared memory of another block. -/
theorem native_private_from {g : Geometry} {L : Layout} {input : Nat → Nat} {st : AState}
    {trace : List Event} {last : AState} (hexec : nexecution g L input st trace last) :
    private_trace g L trace := by
  induction hexec with
  | nexecution_refl s => intro e hin; cases hin
  | nexecution_step a s e s' trace last hstep _ ih =>
      intro x hin
      rcases mem_emit_event.mp hin with he | hin
      · rw [← he]; exact nadvance_allows hstep
      · exact ih x hin

/-! An execution of the embedding with whole barriers and private accesses
is an execution with levels. -/

/-- A release of the embedding, with the whole class if it is a barrier of
a block or a cluster, is a collective that fires. -/
theorem release_fire {g : Geometry} {codes : List Code} {i' : Instance}
    (hlen : codes.length = g.threads)
    (harr : arrived i' (placed g.threads g.scope codes) ≠ [])
    (hunk : unknown i' (placed g.threads g.scope codes) = [])
    (hwhole : ∀ i k, i' = named g.threads i k → level_of i.1.n ≠ Level.warp →
      ∀ t, t < g.threads → g.scope i.1.n t = k →
        t ∈ arrived i' (placed g.threads g.scope codes)) :
    ∃ i k, i' = named g.threads i k ∧
      g.fire i k codes =
        some (arrived i' (placed g.threads g.scope codes), release_class g.scope i k codes) ∧
      release i' (placed g.threads g.scope codes) =
        placed g.threads g.scope (release_class g.scope i k codes) := by
  -- somebody waits at the instance: it is an instance of the kernel in a class
  obtain ⟨t, rest, hgroup⟩ := List.exists_cons_of_ne_nil harr
  have ht : t ∈ arrived i' (placed g.threads g.scope codes) := by rw [hgroup]; simp
  obtain ⟨pc, hpc, hwait⟩ := select_spec.mp ht
  rw [placed_nth] at hpc
  cases hc : codes[t]? with
  | none => simp [hc] at hpc
  | some c =>
      simp only [hc, Option.map_some, Option.some.injEq] at hpc
      subst hpc
      have htlt : t < g.threads := by rw [← hlen]; exact nth_error_Some_lt hc
      obtain ⟨value, fn, hat⟩ := waits_at_true.mp hwait
      rw [at_collective_place] at hat
      cases hat0 : at_collective c with
      | none => simp [hat0] at hat
      | some r0 =>
          obtain ⟨i0, value0, fn0⟩ := r0
          simp only [hat0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hat
          obtain ⟨hi', _, _⟩ := hat
          rw [place_instance_named] at hi'
          subst hi'
          have hk : g.scope i0.1.n t < g.threads := g.scope_bounded _ t htlt
          have hwhole' := hwhole i0 (g.scope i0.1.n t) rfl
          rw [arrived_placed g.scope_bounded hlen hk] at harr hwhole' ⊢
          rw [unknown_placed g.scope_bounded hlen hk] at hunk
          have hmiss : g.missing i0 (g.scope i0.1.n t) codes = [] := by
            unfold Geometry.missing
            cases hl : level_of i0.1.n
            · exact hunk
            all_goals
              apply pick_nil.mpr
              intro u cu hsu hcu
              have hult : u < g.threads := by rw [← hlen]; exact nth_error_Some_lt hcu
              have hin := hwhole' (by rw [hl]; simp) u hult hsu
              obtain ⟨_, cu', hcu', hw⟩ := pick_spec.mp hin
              rw [hcu] at hcu'
              simp only [Option.some.injEq] at hcu'
              subst hcu'
              simp [hw]
          exact ⟨i0, g.scope i0.1.n t, rfl, fire_build harr hmiss,
            release_placed g.scope_bounded hlen hk i0⟩

theorem aadvance_native {g : Geometry} {L : Layout} {input : Nat → Nat} {a' : AAction}
    {st : AState} {e : Option Event} {s' : AState}
    (hlen : st.base.threads.length = g.threads)
    (h : aadvance input a' (aplaced g st) = some (e, s'))
    (hok : g.allows L e = true)
    (hwhole : ∀ i k group, e = some (Event.Sync (named g.threads i k) group) →
      level_of i.1.n ≠ Level.warp → ∀ t, t < g.threads → g.scope i.1.n t = k → t ∈ group) :
    ∃ a st', nadvance g L input a st = some (e, st') ∧ s' = aplaced g st' ∧
      st'.base.threads.length = g.threads := by
  cases a' with
  | Thread tid =>
      rw [aadvance_thread_placed] at h
      cases hadv : aadvance input (AAction.Thread tid) st with
      | none => simp [hadv] at h
      | some r =>
          obtain ⟨e', st'⟩ := r
          simp only [hadv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨NAction.Thread tid, st', ?_, rfl, ?_⟩
          · simp only [nadvance]; exact guard_some.mpr ⟨hadv, hok⟩
          · rw [(aadvance_thread_facts hadv).1]; exact hlen
  | Copy tid dst land =>
      rw [aadvance_copy_placed] at h
      cases hadv : aadvance input (AAction.Copy tid dst land) st with
      | none => simp [hadv] at h
      | some r =>
          obtain ⟨e', st'⟩ := r
          simp only [hadv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨NAction.Copy tid dst land, st', ?_, rfl, ?_⟩
          · simp only [nadvance]; exact guard_some.mpr ⟨hadv, hok⟩
          · rw [(aadvance_copy_facts hadv).1]; exact hlen
  | Release i' =>
      obtain ⟨⟨m, codes⟩, fl⟩ := st
      simp only [aadvance, aplaced] at h
      simp only at hlen
      cases hadv : advance input (Action.Release i') ⟨m, placed g.threads g.scope codes⟩ with
      | none => simp [hadv] at h
      | some r =>
          obtain ⟨e', base'⟩ := r
          simp only [hadv, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨harr, hunk, rfl, rfl⟩ := release_view hadv
          simp only at harr hunk
          obtain ⟨i0, k, rfl, hfire, hrel⟩ := release_fire hlen harr hunk
            (fun i k hi => hwhole i k _ (by rw [hi]))
          refine ⟨NAction.Collective i0 k, ⟨⟨m, release_class g.scope i0 k codes⟩, fl⟩,
            ?_, ?_, ?_⟩
          · simp only [nadvance, hfire]
          · simp only [aplaced, hrel]
          · simp only [release_class_length]; exact hlen

theorem embedding_native_from {g : Geometry} {L : Layout} {input : Nat → Nat} {s : AState}
    {trace : List Event} {last : AState} (hexec : aexecution input s trace last) :
    ∀ st, s = aplaced g st → st.base.threads.length = g.threads →
      barriers_whole g trace → private_trace g L trace →
      ∃ nl, nexecution g L input st trace nl ∧ last = aplaced g nl := by
  induction hexec with
  | aexecution_refl s =>
      intro st hs _ _ _
      exact ⟨st, nexecution.nexecution_refl st, hs⟩
  | aexecution_step a s e s' trace last hstep _ ih =>
      intro st hs hlen hwhole hpriv
      subst hs
      have hok : g.allows L e = true := by
        cases e with
        | none => rfl
        | some x => exact hpriv x (mem_emit_event.mpr (Or.inl rfl))
      obtain ⟨na, st', hn, hs', hlen'⟩ := aadvance_native hlen hstep hok
        (fun i k group he => hwhole i k group (mem_emit_event.mpr (Or.inl he)))
      obtain ⟨nl, hrest, hlast⟩ := ih st' hs' hlen'
        (fun i k group hin => hwhole i k group (mem_emit_event.mpr (Or.inr hin)))
        (fun x hin => hpriv x (mem_emit_event.mpr (Or.inr hin)))
      exact ⟨nl, nexecution.nexecution_step na st e st' trace nl hn hrest, hlast⟩

/-- The executions with levels are the executions of the embedding in which
every barrier of a block or a cluster has its whole class and every access
is to a cell its thread may use. -/
theorem native_iff_embedding {g : Geometry} {L : Layout} {c : Code} {input : Nat → Nat}
    {trace : List Event} {last : AState} :
    (∃ nl, nexecution g L input (ninitial g c) trace nl ∧ last = aplaced g nl) ↔
      (aexecution input (ainitial (g.launch c)) trace last ∧ barriers_whole g trace ∧
        private_trace g L trace) := by
  constructor
  · rintro ⟨nl, hexec, rfl⟩
    exact ⟨native_embeds hexec, native_whole_from hexec (ninitial_length g c),
      native_private_from hexec⟩
  · rintro ⟨hexec, hwhole, hpriv⟩
    exact embedding_native_from hexec (ninitial g c) (aplaced_initial g c).symm
      (ninitial_length g c) hwhole hpriv

/-! The device: delayed visibility. A store is pending, seen by its thread
only, until the thread takes part in a collective that orders memory; a
copy runs between its issue and its wait, and the wait hands its store to
the thread (`Async`). -/

/-- The state after a collective: one that orders memory publishes the
pending stores of its group. -/
def dfired (i : Instance) (group : List Nat) (codes : List Code) (d : DState) : DState :=
  if site_sync i.1 then
    ⟨codes, publish (d.pending.filter (in_group group)) d.committed,
      d.pending.filter (fun w => !in_group group w)⟩
  else ⟨codes, d.committed, d.pending⟩

def ndadvance (g : Geometry) (L : Layout) (input : Nat → Nat) (a : NAction) (st : ADState) :
    Option (Option Event × ADState) :=
  match a with
  | NAction.Thread tid => guard (g.allows L) (adadvance input (AAction.Thread tid) st)
  | NAction.Copy tid dst land =>
      guard (g.allows L) (adadvance input (AAction.Copy tid dst land) st)
  | NAction.Collective i k =>
      match g.fire i k st.d.dcodes with
      | some (group, codes) =>
          some (some (Event.Sync (named g.threads i k) group),
            ⟨dfired i group codes st.d, st.flights⟩)
      | none => none

inductive ndexecution (g : Geometry) (L : Layout) (input : Nat → Nat) :
    ADState → List Event → ADState → Prop where
  | ndexecution_refl : ∀ s, ndexecution g L input s [] s
  | ndexecution_step : ∀ a s e s' trace last,
      ndadvance g L input a s = some (e, s') →
      ndexecution g L input s' trace last →
      ndexecution g L input s (emit_event e trace) last

def ndinitial (g : Geometry) (c : Code) : ADState := adinitial (List.replicate g.threads c)

def adplaced (g : Geometry) (st : ADState) : ADState :=
  ⟨⟨placed g.threads g.scope st.d.dcodes, st.d.committed, st.d.pending⟩, st.flights⟩

theorem adplaced_initial (g : Geometry) (c : Code) :
    adplaced g (ndinitial g c) = adinitial (g.launch c) := by
  simp [adplaced, ndinitial, adinitial, dinitial, placed_replicate, Geometry.launch]

theorem ndinitial_length (g : Geometry) (c : Code) :
    (ndinitial g c).d.dcodes.length = g.threads := by
  simp [ndinitial, adinitial, dinitial]

theorem dadvance_thread_placed (N : Nat) (scope : Nat → Nat → Nat) (input : Nat → Nat)
    (tid : Nat) (codes : List Code) (committed : Mem) (pending : List PendingWrite) :
    dadvance input (Action.Thread tid) ⟨placed N scope codes, committed, pending⟩ =
      (dadvance input (Action.Thread tid) ⟨codes, committed, pending⟩).map
        (fun r => (r.1, (⟨placed N scope r.2.dcodes, r.2.committed, r.2.pending⟩ : DState))) := by
  simp only [dadvance]
  rw [placed_nth]
  cases hc : codes[tid]? with
  | none => rfl
  | some c =>
      simp only [Option.map_some]
      have hview : view tid ⟨placed N scope codes, committed, pending⟩ =
          view tid ⟨codes, committed, pending⟩ := rfl
      rw [hview, step_place]
      cases hs : step tid input (view tid ⟨codes, committed, pending⟩) c with
      | none => rfl
      | some r => simp [place_result, placed_replace]

theorem adadvance_thread_placed (g : Geometry) (input : Nat → Nat) (tid : Nat)
    (st : ADState) :
    adadvance input (AAction.Thread tid) (adplaced g st) =
      (adadvance input (AAction.Thread tid) st).map (fun r => (r.1, adplaced g r.2)) := by
  obtain ⟨⟨codes, committed, pending⟩, fl⟩ := st
  simp only [adadvance, adplaced]
  rw [placed_nth]
  cases hc : codes[tid]? with
  | none => rfl
  | some c =>
      simp only [Option.map_some, at_async_place]
      cases hat : at_async c with
      | some op =>
          simp only [placed_length]
          cases hs : async_step codes.length tid op (fl tid) with
          | none => rfl
          | some r => simp [pass_async_place, placed_replace]
      | none =>
          simp only []
          rw [dadvance_thread_placed]
          cases hadv : dadvance input (Action.Thread tid) ⟨codes, committed, pending⟩ with
          | none => rfl
          | some r => rfl

theorem adadvance_copy_placed (g : Geometry) (input : Nat → Nat) (tid dst : Nat)
    (land : Bool) (st : ADState) :
    adadvance input (AAction.Copy tid dst land) (adplaced g st) =
      (adadvance input (AAction.Copy tid dst land) st).map (fun r => (r.1, adplaced g r.2)) := by
  obtain ⟨⟨codes, committed, pending⟩, fl⟩ := st
  simp only [adadvance, adplaced, placed_length]
  by_cases h : tid < codes.length
  · simp only [h, if_true]
    have hview : view tid ⟨placed g.threads g.scope codes, committed, pending⟩ =
        view tid ⟨codes, committed, pending⟩ := rfl
    rw [hview]
    cases hs : copy_step input (view tid ⟨codes, committed, pending⟩)
        (agent codes.length tid dst) dst land (fl tid) with
    | none => rfl
    | some r => rfl
  · simp [h]

theorem dadvance_thread_facts {input : Nat → Nat} {tid : Nat} {d : DState}
    {e : Option Event} {d' : DState} (h : dadvance input (Action.Thread tid) d = some (e, d')) :
    d'.dcodes.length = d.dcodes.length ∧ ∀ i group, e ≠ some (Event.Sync i group) := by
  simp only [dadvance] at h
  cases hc : d.dcodes[tid]? with
  | none => simp [hc] at h
  | some c =>
      simp only [hc] at h
      cases hs : step tid input (view tid d) c with
      | none => simp [hs] at h
      | some r =>
          obtain ⟨o, m', c'⟩ := r
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨replace_thread_length _ _ _, fun i group hne => by cases o <;> cases hne⟩

theorem adadvance_thread_facts {input : Nat → Nat} {tid : Nat} {s : ADState}
    {e : Option Event} {s' : ADState}
    (h : adadvance input (AAction.Thread tid) s = some (e, s')) :
    s'.d.dcodes.length = s.d.dcodes.length ∧ ∀ i group, e ≠ some (Event.Sync i group) := by
  simp only [adadvance] at h
  cases hc : s.d.dcodes[tid]? with
  | none => simp [hc] at h
  | some c =>
      simp only [hc] at h
      cases hat : at_async c with
      | some op =>
          simp only [hat] at h
          cases hs : async_step s.d.dcodes.length tid op (s.flights tid) with
          | none => simp [hs] at h
          | some r =>
              simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨replace_thread_length _ _ _, fun i group hne => by cases hne⟩
      | none =>
          simp only [hat] at h
          cases hadv : dadvance input (Action.Thread tid) s.d with
          | none => simp [hadv] at h
          | some r =>
              simp only [hadv, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact dadvance_thread_facts hadv

theorem adadvance_copy_facts {input : Nat → Nat} {tid dst : Nat} {land : Bool}
    {s : ADState} {e : Option Event} {s' : ADState}
    (h : adadvance input (AAction.Copy tid dst land) s = some (e, s')) :
    s'.d.dcodes.length = s.d.dcodes.length ∧ ∀ i group, e ≠ some (Event.Sync i group) := by
  simp only [adadvance] at h
  by_cases hlt : tid < s.d.dcodes.length
  · simp only [hlt, if_true] at h
    cases hs : copy_step input (view tid s.d) (agent s.d.dcodes.length tid dst) dst land
        (s.flights tid) with
    | none => simp [hs] at h
    | some r =>
        simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, fun i group hne => by cases hne⟩
  · simp [hlt] at h

theorem dadvance_release_build {input : Nat → Nat} {i : Instance} {d : DState}
    {group : List Nat} (harr : arrived i d.dcodes = group) (hne : group ≠ [])
    (hunk : unknown i d.dcodes = []) :
    dadvance input (Action.Release i) d =
      some (some (Event.Sync i group), drelease i group d) := by
  simp only [dadvance, harr, hunk]
  cases group with
  | nil => exact absurd rfl hne
  | cons t rest => rfl

theorem dadvance_release_view {input : Nat → Nat} {i : Instance} {d : DState}
    {e : Option Event} {d' : DState} (h : dadvance input (Action.Release i) d = some (e, d')) :
    arrived i d.dcodes ≠ [] ∧ unknown i d.dcodes = [] ∧
      e = some (Event.Sync i (arrived i d.dcodes)) ∧
      d' = drelease i (arrived i d.dcodes) d := by
  simp only [dadvance] at h
  cases ha : arrived i d.dcodes with
  | nil => simp [ha] at h
  | cons t rest =>
      cases hu : unknown i d.dcodes with
      | cons u more => simp [ha, hu] at h
      | nil =>
          simp only [ha, hu, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨by simp, rfl, rfl, rfl⟩

theorem dfired_codes (i : Instance) (group : List Nat) (codes : List Code) (d : DState) :
    (dfired i group codes d).dcodes = codes := by
  unfold dfired
  by_cases h : site_sync i.1 = true <;> simp [h]

theorem drelease_placed {N : Nat} {scope : Nat → Nat → Nat} {i : Instance} {k : Nat}
    {codes codes' : List Code} (group : List Nat) (committed : Mem)
    (pending : List PendingWrite)
    (hrel : release (named N i k) (placed N scope codes) = placed N scope codes') :
    drelease (named N i k) group ⟨placed N scope codes, committed, pending⟩ =
      ⟨placed N scope (dfired i group codes' ⟨codes, committed, pending⟩).dcodes,
        (dfired i group codes' ⟨codes, committed, pending⟩).committed,
        (dfired i group codes' ⟨codes, committed, pending⟩).pending⟩ := by
  unfold drelease dfired
  rw [named_sync]
  by_cases h : site_sync i.1 = true <;> simp [h, hrel]

theorem ndadvance_embeds {g : Geometry} {L : Layout} {input : Nat → Nat} {a : NAction}
    {st : ADState} {e : Option Event} {st' : ADState}
    (hlen : st.d.dcodes.length = g.threads)
    (h : ndadvance g L input a st = some (e, st')) :
    (∃ a', adadvance input a' (adplaced g st) = some (e, adplaced g st')) ∧
      st'.d.dcodes.length = g.threads := by
  cases a with
  | Thread tid =>
      simp only [ndadvance] at h
      obtain ⟨h, _⟩ := guard_some.mp h
      refine ⟨⟨AAction.Thread tid, ?_⟩, ?_⟩
      · rw [adadvance_thread_placed, h]; rfl
      · rw [(adadvance_thread_facts h).1]; exact hlen
  | Copy tid dst land =>
      simp only [ndadvance] at h
      obtain ⟨h, _⟩ := guard_some.mp h
      refine ⟨⟨AAction.Copy tid dst land, ?_⟩, ?_⟩
      · rw [adadvance_copy_placed, h]; rfl
      · rw [(adadvance_copy_facts h).1]; exact hlen
  | Collective i k =>
      simp only [ndadvance] at h
      cases hf : g.fire i k st.d.dcodes with
      | none => simp [hf] at h
      | some r =>
          obtain ⟨group, codes'⟩ := r
          simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨_, harr, hne, hunk, hrel⟩ := fire_placed hlen hf
          refine ⟨⟨AAction.Release (named g.threads i k), ?_⟩, ?_⟩
          · obtain ⟨⟨codes, committed, pending⟩, fl⟩ := st
            simp only [adadvance, adplaced]
            rw [dadvance_release_build
              (d := ⟨placed g.threads g.scope codes, committed, pending⟩) harr hne hunk,
              drelease_placed group committed pending hrel]
          · obtain ⟨_, _, _, rfl⟩ := fire_view hf
            simp only [dfired_codes, release_class_length]; exact hlen

theorem device_embeds_from {g : Geometry} {L : Layout} {input : Nat → Nat} {st : ADState}
    {trace : List Event} {last : ADState} (hexec : ndexecution g L input st trace last)
    (hlen : st.d.dcodes.length = g.threads) :
    adexecution input (adplaced g st) trace (adplaced g last) ∧
      last.d.dcodes.length = g.threads := by
  induction hexec with
  | ndexecution_refl s => exact ⟨adexecution.adexecution_refl _, hlen⟩
  | ndexecution_step a s e s' trace last hstep _ ih =>
      obtain ⟨⟨a', hflat⟩, hlen'⟩ := ndadvance_embeds hlen hstep
      obtain ⟨hrest, hlast⟩ := ih hlen'
      exact ⟨adexecution.adexecution_step a' _ e _ trace _ hflat hrest, hlast⟩

/-- An execution of the device with levels is an execution of the
embedding's device. -/
theorem device_embeds {g : Geometry} {L : Layout} {c : Code} {input : Nat → Nat}
    {trace : List Event} {last : ADState}
    (hexec : ndexecution g L input (ndinitial g c) trace last) :
    adexecution input (adinitial (g.launch c)) trace (adplaced g last) := by
  rw [← adplaced_initial]
  exact (device_embeds_from hexec (ndinitial_length g c)).1

theorem ndadvance_allows {g : Geometry} {L : Layout} {input : Nat → Nat} {a : NAction}
    {st : ADState} {e : Option Event} {st' : ADState}
    (h : ndadvance g L input a st = some (e, st')) : g.allows L e = true := by
  cases a with
  | Thread tid => simp only [ndadvance] at h; exact (guard_some.mp h).2
  | Copy tid dst land => simp only [ndadvance] at h; exact (guard_some.mp h).2
  | Collective i k =>
      simp only [ndadvance] at h
      cases hf : g.fire i k st.d.dcodes with
      | none => simp [hf] at h
      | some r =>
          simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          rfl

theorem ndadvance_whole {g : Geometry} {L : Layout} {input : Nat → Nat} {a : NAction}
    {st : ADState} {e : Option Event} {st' : ADState}
    (hlen : st.d.dcodes.length = g.threads)
    (h : ndadvance g L input a st = some (e, st')) :
    ∀ i k group, e = some (Event.Sync (named g.threads i k) group) →
      level_of i.1.n ≠ Level.warp →
      ∀ t, t < g.threads → g.scope i.1.n t = k → t ∈ group := by
  intro i k group he hl t ht hs
  cases a with
  | Thread tid =>
      simp only [ndadvance] at h
      exact absurd he ((adadvance_thread_facts (guard_some.mp h).1).2 _ _)
  | Copy tid dst land =>
      simp only [ndadvance] at h
      exact absurd he ((adadvance_copy_facts (guard_some.mp h).1).2 _ _)
  | Collective i0 k0 =>
      simp only [ndadvance] at h
      cases hf : g.fire i0 k0 st.d.dcodes with
      | none => simp [hf] at h
      | some r =>
          obtain ⟨group0, codes'⟩ := r
          simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          simp only [Option.some.injEq, Event.Sync.injEq] at he
          obtain ⟨hname, rfl⟩ := he
          obtain ⟨hk0, _, _, _, _⟩ := fire_placed hlen hf
          have hk : k < g.threads := by rw [← hs]; exact g.scope_bounded _ t ht
          obtain ⟨rfl, rfl⟩ := named_inj hk0 hk hname
          obtain ⟨hp, _, hm, _⟩ := fire_view hf
          rw [← hp]
          exact missing_nil_whole hlen hm hl ht hs

/-- On the device too, a barrier of a block or a cluster has its whole
class. -/
theorem device_whole_from {g : Geometry} {L : Layout} {input : Nat → Nat} {st : ADState}
    {trace : List Event} {last : ADState} (hexec : ndexecution g L input st trace last)
    (hlen : st.d.dcodes.length = g.threads) : barriers_whole g trace := by
  induction hexec with
  | ndexecution_refl s => intro i k group hin; cases hin
  | ndexecution_step a s e s' trace last hstep _ ih =>
      intro i k group hin hl t ht hs
      rcases mem_emit_event.mp hin with he | hin
      · exact ndadvance_whole hlen hstep i k group he hl t ht hs
      · exact ih (ndadvance_embeds hlen hstep).2 i k group hin hl t ht hs

/-- On the device too, no thread uses the shared memory of another block. -/
theorem device_private_from {g : Geometry} {L : Layout} {input : Nat → Nat} {st : ADState}
    {trace : List Event} {last : ADState} (hexec : ndexecution g L input st trace last) :
    private_trace g L trace := by
  induction hexec with
  | ndexecution_refl s => intro e hin; cases hin
  | ndexecution_step a s e s' trace last hstep _ ih =>
      intro x hin
      rcases mem_emit_event.mp hin with he | hin
      · rw [← he]; exact ndadvance_allows hstep
      · exact ih x hin

theorem adadvance_native {g : Geometry} {L : Layout} {input : Nat → Nat} {a' : AAction}
    {st : ADState} {e : Option Event} {s' : ADState}
    (hlen : st.d.dcodes.length = g.threads)
    (h : adadvance input a' (adplaced g st) = some (e, s'))
    (hok : g.allows L e = true)
    (hwhole : ∀ i k group, e = some (Event.Sync (named g.threads i k) group) →
      level_of i.1.n ≠ Level.warp → ∀ t, t < g.threads → g.scope i.1.n t = k → t ∈ group) :
    ∃ a st', ndadvance g L input a st = some (e, st') ∧ s' = adplaced g st' ∧
      st'.d.dcodes.length = g.threads := by
  cases a' with
  | Thread tid =>
      rw [adadvance_thread_placed] at h
      cases hadv : adadvance input (AAction.Thread tid) st with
      | none => simp [hadv] at h
      | some r =>
          obtain ⟨e', st'⟩ := r
          simp only [hadv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨NAction.Thread tid, st', ?_, rfl, ?_⟩
          · simp only [ndadvance]; exact guard_some.mpr ⟨hadv, hok⟩
          · rw [(adadvance_thread_facts hadv).1]; exact hlen
  | Copy tid dst land =>
      rw [adadvance_copy_placed] at h
      cases hadv : adadvance input (AAction.Copy tid dst land) st with
      | none => simp [hadv] at h
      | some r =>
          obtain ⟨e', st'⟩ := r
          simp only [hadv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨NAction.Copy tid dst land, st', ?_, rfl, ?_⟩
          · simp only [ndadvance]; exact guard_some.mpr ⟨hadv, hok⟩
          · rw [(adadvance_copy_facts hadv).1]; exact hlen
  | Release i' =>
      obtain ⟨⟨codes, committed, pending⟩, fl⟩ := st
      simp only [adadvance, adplaced] at h
      simp only at hlen
      cases hadv : dadvance input (Action.Release i')
          ⟨placed g.threads g.scope codes, committed, pending⟩ with
      | none => simp [hadv] at h
      | some r =>
          obtain ⟨e', d'⟩ := r
          simp only [hadv, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨harr, hunk, rfl, rfl⟩ := dadvance_release_view hadv
          simp only at harr hunk
          obtain ⟨i0, k, rfl, hfire, hrel⟩ := release_fire hlen harr hunk
            (fun i k hi => hwhole i k _ (by rw [hi]))
          refine ⟨NAction.Collective i0 k,
            ⟨dfired i0 (arrived (named g.threads i0 k) (placed g.threads g.scope codes))
              (release_class g.scope i0 k codes) ⟨codes, committed, pending⟩, fl⟩, ?_, ?_, ?_⟩
          · simp only [ndadvance, hfire]
          · simp only [adplaced]
            rw [drelease_placed _ committed pending hrel]
          · simp only [dfired_codes, release_class_length]; exact hlen

theorem embedding_device_from {g : Geometry} {L : Layout} {input : Nat → Nat} {s : ADState}
    {trace : List Event} {last : ADState} (hexec : adexecution input s trace last) :
    ∀ st, s = adplaced g st → st.d.dcodes.length = g.threads →
      barriers_whole g trace → private_trace g L trace →
      ∃ nl, ndexecution g L input st trace nl ∧ last = adplaced g nl := by
  induction hexec with
  | adexecution_refl s =>
      intro st hs _ _ _
      exact ⟨st, ndexecution.ndexecution_refl st, hs⟩
  | adexecution_step a s e s' trace last hstep _ ih =>
      intro st hs hlen hwhole hpriv
      subst hs
      have hok : g.allows L e = true := by
        cases e with
        | none => rfl
        | some x => exact hpriv x (mem_emit_event.mpr (Or.inl rfl))
      obtain ⟨na, st', hn, hs', hlen'⟩ := adadvance_native hlen hstep hok
        (fun i k group he => hwhole i k group (mem_emit_event.mpr (Or.inl he)))
      obtain ⟨nl, hrest, hlast⟩ := ih st' hs' hlen'
        (fun i k group hin => hwhole i k group (mem_emit_event.mpr (Or.inr hin)))
        (fun x hin => hpriv x (mem_emit_event.mpr (Or.inr hin)))
      exact ⟨nl, ndexecution.ndexecution_step na st e st' trace nl hn hrest, hlast⟩

/-- The same for the device. -/
theorem device_iff_embedding {g : Geometry} {L : Layout} {c : Code} {input : Nat → Nat}
    {trace : List Event} {last : ADState} :
    (∃ nl, ndexecution g L input (ndinitial g c) trace nl ∧ last = adplaced g nl) ↔
      (adexecution input (adinitial (g.launch c)) trace last ∧ barriers_whole g trace ∧
        private_trace g L trace) := by
  constructor
  · rintro ⟨nl, hexec, rfl⟩
    exact ⟨device_embeds hexec, device_whole_from hexec (ndinitial_length g c),
      device_private_from hexec⟩
  · rintro ⟨hexec, hwhole, hpriv⟩
    exact embedding_device_from hexec (ndinitial g c) (adplaced_initial g c).symm
      (ndinitial_length g c) hwhole hpriv

/-! The guarantee. -/

/-- A completed execution of the reference. -/
def native_completed (g : Geometry) (L : Layout) (input : Nat → Nat) (c : Code)
    (trace : List Event) (last : AState) : Prop :=
  nexecution g L input (ninitial g c) trace last ∧ afinished last

/-- A completed execution of the device; the observed final memory has
every store published. -/
def device_completed (g : Geometry) (L : Layout) (input : Nat → Nat) (c : Code)
    (trace : List Event) (last : State) : Prop :=
  ∃ st, ndexecution g L input (ndinitial g c) trace st ∧
    last = ⟨logical st.d, st.d.dcodes⟩ ∧ finished last ∧
    ∀ tid, tid < st.d.dcodes.length → st.flights tid = []

theorem native_completed_embeds {g : Geometry} {L : Layout} {input : Nat → Nat} {c : Code}
    {trace : List Event} {last : AState} (h : native_completed g L input c trace last) :
    aexecution input (ainitial (g.launch c)) trace (aplaced g last) ∧
      afinished (aplaced g last) :=
  ⟨native_embeds h.1, (aplaced_finished g last).mpr h.2⟩

theorem device_completed_embeds {g : Geometry} {L : Layout} {input : Nat → Nat} {c : Code}
    {trace : List Event} {last : State} (h : device_completed g L input c trace last) :
    async_completed input (g.launch c) trace
      ⟨last.memory, placed g.threads g.scope last.threads⟩ := by
  obtain ⟨st, hexec, rfl, hdone, hnof⟩ := h
  refine ⟨adplaced g st, device_embeds hexec, rfl, ?_, ?_⟩
  · exact (placed_finished g.threads g.scope _ _ _).mpr hdone
  · intro tid hlt
    simp only [adplaced, placed_length] at hlt
    exact hnof tid hlt

/-- The guarantee with levels. If one completed execution of the reference
has no race, every completed execution of the device has its groups, its
reads and its final memory. -/
theorem native_guarantee {g : Geometry} {L : Layout} {input : Nat → Nat} {c : Code}
    {reference_trace : List Event} {reference_last : AState}
    (href : native_completed g L input c reference_trace reference_last)
    (hdrf : MemDRF reference_trace) {trace : List Event} {last : State}
    (hdev : device_completed g L input c trace last) :
    same_observations input reference_trace reference_last.base trace last := by
  obtain ⟨hgroups, hreads, hmem⟩ :=
    async_agreement_from (native_completed_embeds href).1 (native_completed_embeds href).2 hdrf
      (device_completed_embeds hdev)
  exact ⟨hgroups, hreads, hmem⟩

/-- The same among the executions of the reference. -/
theorem native_immediate_agreement {g : Geometry} {L : Layout} {input : Nat → Nat} {c : Code}
    {reference_trace : List Event} {reference_last : AState}
    (href : native_completed g L input c reference_trace reference_last)
    (hdrf : MemDRF reference_trace) {trace : List Event} {last : AState}
    (h : native_completed g L input c trace last) :
    same_observations input reference_trace reference_last.base trace last.base := by
  obtain ⟨hequiv, horder⟩ := acompleted_agreement (awf_initial _) (native_completed_embeds h).1
    (native_completed_embeds h).2 (native_completed_embeds href).1
    (native_completed_embeds href).2 hdrf
  exact ⟨fun i => reorders_groups_at horder i, fun tid => reorders_read_history horder tid,
    fun a => hequiv.1.2 a⟩

/-- The guarantee from the reference run of the embedding, which is what a
checker looks at. -/
theorem launch_native_agreement {g : Geometry} {L : Layout} {c : Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : AState}
    (hreference : arun fuel input (g.launch c) = some (reference_trace, reference_last))
    (hdrf : MemDRF reference_trace) {trace : List Event} {last : State}
    (hdev : device_completed g L input c trace last) :
    same_observations input reference_trace reference_last.base trace last := by
  obtain ⟨hgroups, hreads, hmem⟩ :=
    grid_async_agreement hreference hdrf (device_completed_embeds hdev)
  exact ⟨hgroups, hreads, hmem⟩

/-- That run is itself a completed execution with levels when its barriers
are whole and its accesses private. -/
theorem reference_native {g : Geometry} {L : Layout} {c : Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : AState}
    (hreference : arun fuel input (g.launch c) = some (reference_trace, reference_last))
    (hwhole : barriers_whole g reference_trace) (hpriv : private_trace g L reference_trace) :
    ∃ nl, native_completed g L input c reference_trace nl ∧ reference_last = aplaced g nl := by
  obtain ⟨_, href, hrefdone⟩ := arun_sound hreference
  obtain ⟨nl, hexec, hlast⟩ := native_iff_embedding.mpr ⟨href, hwhole, hpriv⟩
  subst hlast
  exact ⟨nl, ⟨hexec, (aplaced_finished g nl).mp hrefdone⟩, rfl⟩

/-! What the embedding lets through and the levels do not. -/

theorem barriers_whole_of_groups {g : Geometry} {reference_trace trace : List Event}
    (hgroups : ∀ i, groups_at i reference_trace = groups_at i trace)
    (h : barriers_whole g trace) : barriers_whole g reference_trace := by
  intro i k group hin
  have hmem : group ∈ groups_at (named g.threads i k) reference_trace := mem_groups_at.mpr hin
  rw [hgroups] at hmem
  exact h i k group (mem_groups_at.mp hmem)

theorem private_trace_of_reorders {g : Geometry} {L : Layout}
    {reference_trace trace : List Event} (horder : reorders reference_trace trace)
    (h : private_trace g L trace) : private_trace g L reference_trace :=
  fun e hin => h e ((reorders_in horder e).mp hin)

/-- A kernel whose reference run has no race, and in which a barrier of a
block or a cluster is executed by a part of its class, does not complete:
neither on the reference nor on the device. The embedding releases such a
barrier; with the strict rule the threads that arrived wait for ever. -/
theorem partial_barrier_stuck {g : Geometry} {L : Layout} {c : Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : AState}
    (hreference : arun fuel input (g.launch c) = some (reference_trace, reference_last))
    (hdrf : MemDRF reference_trace) (hpartial : ¬ barriers_whole g reference_trace) :
    (∀ trace last, ¬ native_completed g L input c trace last) ∧
      (∀ trace last, ¬ device_completed g L input c trace last) := by
  constructor
  · intro trace last hcomp
    have hagree := async_immediate_agreement hreference hdrf (native_completed_embeds hcomp).1
      (native_completed_embeds hcomp).2
    exact hpartial (barriers_whole_of_groups hagree.1
      (native_whole_from hcomp.1 (ninitial_length g c)))
  · intro trace last hcomp
    have hagree := grid_async_agreement hreference hdrf (device_completed_embeds hcomp)
    obtain ⟨st, hexec, _, _, _⟩ := hcomp
    exact hpartial (barriers_whole_of_groups hagree.1
      (device_whole_from hexec (ndinitial_length g c)))

/-- The same for a kernel in which a thread uses the shared memory of
another block: with levels there is no such access, so the kernel does not
complete. -/
theorem foreign_access_stuck {g : Geometry} {L : Layout} {c : Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : AState}
    (hreference : arun fuel input (g.launch c) = some (reference_trace, reference_last))
    (hdrf : MemDRF reference_trace) (hforeign : ¬ private_trace g L reference_trace) :
    (∀ trace last, ¬ native_completed g L input c trace last) ∧
      (∀ trace last, ¬ device_completed g L input c trace last) := by
  obtain ⟨_, href, hrefdone⟩ := arun_sound hreference
  constructor
  · intro trace last hcomp
    obtain ⟨_, horder⟩ := acompleted_agreement (awf_initial _) (native_completed_embeds hcomp).1
      (native_completed_embeds hcomp).2 href hrefdone hdrf
    exact hforeign (private_trace_of_reorders horder (native_private_from hcomp.1))
  · intro trace last hcomp
    obtain ⟨horder, _⟩ := async_reorders_from href hrefdone hdrf (device_completed_embeds hcomp)
    obtain ⟨st, hexec, _, _, _⟩ := hcomp
    exact hforeign (private_trace_of_reorders horder (device_private_from hexec))

/-! Checks of a trace. -/

theorem scoped_label_div {N n k : Nat} (hk : k < N) : scoped_label N n k / N = n := by
  unfold scoped_label
  have hN : 0 < N := by omega
  rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hk, Nat.add_zero]

theorem scoped_label_mod {N n k : Nat} (hk : k < N) : scoped_label N n k % N = k := by
  unfold scoped_label
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk]

def whole_event (g : Geometry) (e : Event) : Bool :=
  match e with
  | Event.Sync j group =>
      level_of (j.1.n / g.threads) == Level.warp ||
        (List.range g.threads).all (fun t =>
          !(g.scope (j.1.n / g.threads) t == j.1.n % g.threads) || group.contains t)
  | _ => true

def barriers_wholeb (g : Geometry) (trace : List Event) : Bool := trace.all (whole_event g)

theorem barriers_wholeb_spec {g : Geometry} {trace : List Event} :
    barriers_wholeb g trace = true ↔ barriers_whole g trace := by
  constructor
  · intro h i k group hin hl t ht hs
    have hk : k < g.threads := by rw [← hs]; exact g.scope_bounded _ t ht
    have he := List.all_eq_true.mp h _ hin
    simp only [whole_event, named, scoped_label_div hk, scoped_label_mod hk, Bool.or_eq_true,
      beq_iff_eq, List.all_eq_true, List.mem_range] at he
    rcases he with hw | hall
    · exact absurd hw hl
    · have hthis := hall t ht
      simpa [hs] using hthis
  · intro h
    apply List.all_eq_true.mpr
    intro e hin
    cases e with
    | Sync j group =>
        simp only [whole_event, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
        by_cases hl : level_of (j.1.n / g.threads) = Level.warp
        · exact Or.inl hl
        · right
          intro t ht
          by_cases hs : g.scope (j.1.n / g.threads) t = j.1.n % g.threads
          · have hname : j = named g.threads (⟨j.1.n / g.threads, j.1.sync, j.1.full⟩, j.2)
                (j.1.n % g.threads) := by
              obtain ⟨⟨n, sync, full⟩, v⟩ := j
              simp [named, scoped_label, Nat.div_add_mod']
            rw [hname] at hin
            have hmem := h _ _ group hin hl t ht hs
            simp [hmem]
          · simp [hs]
    | Memory o => rfl
    | Link actors => rfl

def private_traceb (g : Geometry) (L : Layout) (trace : List Event) : Bool :=
  trace.all (fun e => g.allows L (some e))

theorem private_traceb_spec {g : Geometry} {L : Layout} {trace : List Event} :
    private_traceb g L trace = true ↔ private_trace g L trace := by
  simp [private_traceb, private_trace, List.all_eq_true]

end WarpDRF
