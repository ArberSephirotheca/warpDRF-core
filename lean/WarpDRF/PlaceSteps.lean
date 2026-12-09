import WarpDRF.Grid
import WarpDRF.Async

/-
Placing a kernel commutes with what a thread does. No Rocq counterpart.

`place` changes labels only. A step of a thread does not look at a label,
so the placed code steps as the code does, to the placed result
(`step_place`); the same holds for waiting, resuming and the statements of
asynchronous copies. A label matters when an instance is compared with
another: the placed code of thread `tid` waits at, or may reach, the
instance `i` of class `k` exactly when `tid` is of class `k` and its code
waits at, or may reach, `i` (`waits_at_place`, `may_reach_place`).
-/

namespace WarpDRF

open NExp BExp Mode Code

/-- The name, among `N` threads, of instance `i` in class `k`. -/
def named (N : Nat) (i : Instance) (k : Nat) : Instance :=
  (⟨scoped_label N i.1.n k, i.1.sync, i.1.full⟩, i.2)

/-- The instance of thread `tid`'s placed code for instance `i` of the kernel. -/
def place_instance (N : Nat) (scope : Nat → Nat → Nat) (tid : Nat) (i : Instance) : Instance :=
  (place_site N scope tid i.1, i.2)

theorem place_instance_named (N : Nat) (scope : Nat → Nat → Nat) (tid : Nat) (i : Instance) :
    place_instance N scope tid i = named N i (scope i.1.n tid) := rfl

theorem named_sync (N : Nat) (i : Instance) (k : Nat) :
    site_sync (named N i k).1 = site_sync i.1 := rfl

/-- Two names are equal only for one instance and one class. -/
theorem named_inj {N : Nat} {i i' : Instance} {k k' : Nat} (hk : k < N) (hk' : k' < N)
    (h : named N i k = named N i' k') : i = i' ∧ k = k' := by
  obtain ⟨⟨n, sync, full⟩, v⟩ := i
  obtain ⟨⟨n', sync', full'⟩, v'⟩ := i'
  simp only [named, Prod.mk.injEq, Site.mk.injEq] at h
  obtain ⟨⟨hl, rfl, rfl⟩, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := scoped_label_inj hk hk' hl
  exact ⟨rfl, rfl⟩

theorem named_eq_place {N : Nat} {scope : Nat → Nat → Nat} (hb : bounded N scope)
    {tid : Nat} (htid : tid < N) {k : Nat} (hk : k < N) (i i' : Instance) :
    named N i k = place_instance N scope tid i' ↔ scope i.1.n tid = k ∧ i = i' := by
  rw [place_instance_named]
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ := named_inj hk (hb _ tid htid) h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem instance_eqb_named {N : Nat} {scope : Nat → Nat → Nat} (hb : bounded N scope)
    {tid : Nat} (htid : tid < N) {k : Nat} (hk : k < N) (i i' : Instance) :
    instance_eqb (named N i k) (place_instance N scope tid i') =
      (decide (scope i.1.n tid = k) && instance_eqb i i') := by
  apply Bool.eq_iff_iff.mpr
  simp only [instance_eqb, decide_eq_true_eq, Bool.and_eq_true]
  exact named_eq_place hb htid hk i i'

theorem site_eqb_placed {N : Nat} {scope : Nat → Nat → Nat} (hb : bounded N scope)
    {tid : Nat} (htid : tid < N) {k : Nat} (hk : k < N) (s s' : Site) :
    site_eqb ⟨scoped_label N s.n k, s.sync, s.full⟩ (place_site N scope tid s') =
      (decide (scope s.n tid = k) && site_eqb s s') := by
  apply Bool.eq_iff_iff.mpr
  simp only [site_eqb, decide_eq_true_eq, Bool.and_eq_true]
  have h := named_eq_place hb htid hk (s, []) (s', [])
  simp only [named, place_instance, Prod.mk.injEq, and_true] at h
  exact h

/-! Steps. -/

theorem place_subst (N : Nat) (scope : Nat → Nat → Nat) (tid : Nat) (x : Var) (v : NExp)
    (c : Code) : place N scope tid (subst x v c) = subst x v (place N scope tid c) := by
  induction c with
  | Read y a body ih => by_cases h : x = y <;> simp [subst, place, h, ih]
  | Write a b => rfl
  | Seq first rest ih1 ih2 => simp [subst, place, ih1, ih2]
  | Cond t yes no ih1 ih2 => simp [subst, place, ih1, ih2]
  | Loop body ih => simp [subst, place, ih]
  | Iter k rest body ih1 ih2 => simp [subst, place, ih1, ih2]
  | Break => rfl
  | Continue => rfl
  | Prim n sync full f args y body ih => by_cases h : x = y <;> simp [subst, place, h, ih]
  | Wait n sync full f vs y body ih => by_cases h : x = y <;> simp [subst, place, h, ih]
  | Skip => rfl
  | Local y f args body ih => by_cases h : x = y <;> simp [subst, place, h, ih]
  | Return => rfl
  | Issue _ _ => rfl
  | Commit => rfl
  | Await _ => rfl

theorem ender_place (N : Nat) (scope : Nat → Nat → Nat) (tid : Nat) (c : Code) :
    ender (place N scope tid c) = ender c := by
  cases c <;> rfl

/-- The result of a step, with its code placed. -/
def place_result (N : Nat) (scope : Nat → Nat → Nat) (tid : Nat)
    (r : Option Observation × Mem × Code) : Option Observation × Mem × Code :=
  (r.1, r.2.1, place N scope tid r.2.2)

/-- The placed code steps as the code does. -/
theorem step_place (N : Nat) (scope : Nat → Nat → Nat) (tid u : Nat) (input : Nat → Nat)
    (m : Mem) (c : Code) :
    step u input m (place N scope tid c) =
      (step u input m c).map (place_result N scope tid) := by
  induction c with
  | Read x a body ih =>
      simp only [place, step]
      cases n_step u a with
      | none => rfl
      | some v => simp [place_result, place_subst]
  | Write a b =>
      simp only [place, step]
      cases n_step u a <;> cases n_step u b <;> simp [place_result, place]
  | Seq first rest ih1 ih2 =>
      cases hend : ender first with
      | true =>
          cases first <;> simp [ender] at hend <;> simp [place, step, place_result]
      | false =>
          have hend' : ender (place N scope tid first) = false := by
            rw [ender_place]; exact hend
          simp only [place]
          rw [step_seq_other hend', step_seq_other hend, ih1]
          cases step u input m first with
          | none => rfl
          | some r => simp [place_result, place]
  | Cond t yes no ih1 ih2 =>
      simp only [place, step]
      cases b_step u t with
      | none => rfl
      | some b => cases b <;> simp [place_result]
  | Loop body ih => simp [place, step, place_result]
  | Iter k rest body ih1 ih2 =>
      cases hend : ender rest with
      | true =>
          cases rest <;> simp [ender] at hend <;> simp [place, step, place_result]
      | false =>
          have hend' : ender (place N scope tid rest) = false := by
            rw [ender_place]; exact hend
          simp only [place]
          rw [step_iter_other hend', step_iter_other hend, ih1]
          cases step u input m rest with
          | none => rfl
          | some r => simp [place_result, place]
  | Break => rfl
  | Continue => rfl
  | Prim n sync full f args x body ih =>
      simp only [place, step]
      cases eval_all u args with
      | none => rfl
      | some vs => simp [place_result, place]
  | Wait n sync full f vs x body ih => rfl
  | Skip => rfl
  | Local x f args body ih =>
      simp only [place, step]
      cases eval_all u args with
      | none => rfl
      | some vs => simp [place_result, place_subst]
  | Return => rfl
  | Issue _ _ => rfl
  | Commit => rfl
  | Await _ => rfl

/-! Collectives. -/

theorem at_collective_place (N : Nat) (scope : Nat → Nat → Nat) (tid : Nat) (c : Code) :
    at_collective (place N scope tid c) =
      (at_collective c).map (fun r => (place_instance N scope tid r.1, r.2)) := by
  induction c with
  | Seq first rest ih1 _ => simp [place, at_collective, ih1]
  | Iter k rest body ih1 _ =>
      simp only [place, at_collective, ih1]
      cases at_collective rest with
      | none => rfl
      | some r => rfl
  | Wait n sync full f vs y body _ => rfl
  | _ => rfl

theorem resume_place (N : Nat) (scope : Nat → Nat → Nat) (tid : Nat) (c : Code) (r : Nat) :
    resume (place N scope tid c) r = place N scope tid (resume c r) := by
  induction c with
  | Seq first rest ih1 _ => simp [place, resume, ih1]
  | Iter k rest body ih1 _ => simp [place, resume, ih1]
  | Wait n sync full f vs y body _ => simp [place, resume, place_subst]
  | _ => rfl

theorem waits_at_place {N : Nat} {scope : Nat → Nat → Nat} (hb : bounded N scope)
    {tid : Nat} (htid : tid < N) {k : Nat} (hk : k < N) (i : Instance) (c : Code) :
    waits_at (named N i k) (place N scope tid c) =
      (decide (scope i.1.n tid = k) && waits_at i c) := by
  unfold waits_at
  rw [at_collective_place]
  cases at_collective c with
  | none => simp
  | some r => exact instance_eqb_named hb htid hk i r.1

theorem reach_place {N : Nat} {scope : Nat → Nat → Nat} (hb : bounded N scope)
    {tid : Nat} (htid : tid < N) {k : Nat} (hk : k < N) (s : Site) (c : Code) (v : List Nat) :
    reach (place N scope tid c) ⟨scoped_label N s.n k, s.sync, s.full⟩ v =
      (decide (scope s.n tid = k) && reach c s v) := by
  induction c generalizing v with
  | Read x a body ih => simpa [place, reach] using ih v
  | Write a b => simp [place, reach]
  | Seq first rest ih1 ih2 => simp [place, reach, ih1, ih2, Bool.and_or_distrib_left]
  | Cond t yes no ih1 ih2 => simp [place, reach, ih1, ih2, Bool.and_or_distrib_left]
  | Loop body ih => cases v <;> simp [place, reach, ih]
  | Iter j rest body ih1 ih2 =>
      cases v with
      | nil => simp [place, reach]
      | cons j' v' =>
          simp only [place, reach, ih1, ih2]
          cases decide (scope s.n tid = k) <;> simp
  | Break => simp [place, reach]
  | Continue => simp [place, reach]
  | Prim n' sync' full' f args x body ih =>
      have hs := site_eqb_placed hb htid hk s ⟨n', sync', full'⟩
      simp only [place_site] at hs
      simp only [place, reach, ih, hs]
      cases decide (scope s.n tid = k) <;> simp
  | Wait n' sync' full' f vs x body ih =>
      have hs := site_eqb_placed hb htid hk s ⟨n', sync', full'⟩
      simp only [place_site] at hs
      simp only [place, reach, ih, hs]
      cases decide (scope s.n tid = k) <;> simp
  | Skip => simp [place, reach]
  | Local x f args body ih => simpa [place, reach] using ih v
  | Return => simp [place, reach]
  | Issue _ _ => simp [place, reach]
  | Commit => simp [place, reach]
  | Await _ => simp [place, reach]

theorem may_reach_place {N : Nat} {scope : Nat → Nat → Nat} (hb : bounded N scope)
    {tid : Nat} (htid : tid < N) {k : Nat} (hk : k < N) (i : Instance) (c : Code) :
    may_reach (named N i k) (place N scope tid c) =
      (decide (scope i.1.n tid = k) && may_reach i c) :=
  reach_place hb htid hk i.1 c i.2

theorem supply_place {N : Nat} {scope : Nat → Nat → Nat} (hb : bounded N scope)
    {tid : Nat} (htid : tid < N) {k : Nat} (hk : k < N) (i : Instance) (c : Code) :
    supply (named N i k) tid (place N scope tid c) =
      if scope i.1.n tid = k then supply i tid c else [] := by
  unfold supply
  rw [at_collective_place]
  cases at_collective c with
  | none => simp
  | some r =>
      simp only [Option.map_some, instance_eqb_named hb htid hk i r.1]
      by_cases h : scope i.1.n tid = k <;> simp [h]

theorem release_one_place {N : Nat} {scope : Nat → Nat → Nat} (hb : bounded N scope)
    {tid : Nat} (htid : tid < N) {k : Nat} (hk : k < N) (i : Instance)
    (values : List (Nat × List Nat)) (c : Code) :
    release_one (named N i k) values tid (place N scope tid c) =
      place N scope tid (if scope i.1.n tid = k then release_one i values tid c else c) := by
  unfold release_one
  rw [at_collective_place]
  cases at_collective c with
  | none => simp
  | some r =>
      simp only [Option.map_some, instance_eqb_named hb htid hk i r.1]
      by_cases h : scope i.1.n tid = k
      · by_cases h' : instance_eqb i r.1 = true <;> simp [h, h', resume_place]
      · simp [h]

/-! Asynchronous copies. -/

theorem at_async_place (N : Nat) (scope : Nat → Nat → Nat) (tid : Nat) (c : Code) :
    at_async (place N scope tid c) = at_async c := by
  induction c with
  | Seq first rest ih1 _ => simp [place, at_async, ih1]
  | Iter k rest body ih1 _ => simp [place, at_async, ih1]
  | _ => rfl

theorem pass_async_place (N : Nat) (scope : Nat → Nat → Nat) (tid : Nat) (c : Code) :
    pass_async (place N scope tid c) = place N scope tid (pass_async c) := by
  induction c with
  | Seq first rest ih1 _ => simp [place, pass_async, ih1]
  | Iter k rest body ih1 _ => simp [place, pass_async, ih1]
  | _ => rfl

/-- Placing does not finish a thread, nor keep it from finishing. -/
theorem place_done (N : Nat) (scope : Nat → Nat → Nat) (tid : Nat) (c : Code) :
    (place N scope tid c = Skip ∨ place N scope tid c = Return) ↔ (c = Skip ∨ c = Return) := by
  cases c <;> simp [place]

end WarpDRF
