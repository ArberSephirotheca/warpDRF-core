import WarpDRF.Model

/-
`src/Warp/Order.v`. Happens-before on a trace, memory data-race freedom, and
reordering of adjacent independent events.
-/

namespace WarpDRF

open Mode Code

/-- A memory event belongs to its owner. A collective that orders memory
belongs to each participant; one that does not belongs to no thread, so it
adds no ordering between threads. -/
def involves (e : Event) (t : Nat) : Prop :=
  match e with
  | Event.Memory o => o.access.av_owner = t
  | Event.Sync i group => site_sync i.1 = true ∧ t ∈ group
  | Event.Link actors => t ∈ actors

/-- The paper's happens-before is the transitive closure of each thread's
program order, in which a collective that orders memory belongs to every
participant. One step relates two events that share a thread. With several
collectives, the closure matters: a relay thread can order two threads that
never meet. -/
def hb_step (trace : List Event) (i j : Nat) : Prop :=
  i < j ∧ ∃ e f t,
    trace[i]? = some e ∧ trace[j]? = some f ∧ involves e t ∧ involves f t

def hb (trace : List Event) : Nat → Nat → Prop := Relation.TransGen (hb_step trace)

def MemDRF (trace : List Event) : Prop :=
  ∀ (i j : Nat) (e f : Observation),
    trace[i]? = some (Event.Memory e) →
    trace[j]? = some (Event.Memory f) →
    Conflict e.access f.access →
    hb trace i j ∨ hb trace j i

theorem hb_lt {trace : List Event} {i j : Nat} (h : hb trace i j) : i < j := by
  induction h with
  | single hstep => exact hstep.1
  | tail _ hstep ih => have := hstep.1; omega

theorem conflict_owners {a b : AccessVal} (h : Conflict a b) : a.av_owner ≠ b.av_owner := by
  cases h <;> assumption

theorem adjacent_conflict_not_drf {trace : List Event} {i : Nat} {e f : Observation}
    (he : trace[i]? = some (Event.Memory e))
    (hf : trace[i + 1]? = some (Event.Memory f))
    (hconflict : Conflict e.access f.access) : ¬ MemDRF trace := by
  intro hdrf
  rcases hdrf i (i + 1) e f he hf hconflict with hhb | hhb
  · cases hhb with
    | single hstep =>
        obtain ⟨_, x, x', t, hx, hx', ht, ht'⟩ := hstep
        rw [he] at hx
        rw [hf] at hx'
        cases hx
        cases hx'
        exact conflict_owners hconflict (ht.trans ht'.symm)
    | tail hrest hstep =>
        have h1 := hb_lt hrest
        have h2 := hstep.1
        omega
  · have := hb_lt hhb
    omega

/-! Reordering adjacent events. -/

def swap_index : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, 1 => 0
  | 0, i + 2 => i + 2
  | _ + 1, 0 => 0
  | k + 1, i + 1 => swap_index k i + 1

theorem swap_index_involutive (k i : Nat) : swap_index k (swap_index k i) = i := by
  induction k generalizing i with
  | zero =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | i + 2 => rfl
  | succ k ih =>
      cases i with
      | zero => rfl
      | succ i => simp [swap_index, ih]

theorem swap_index_order (k i j : Nat) (h : i < j) :
    swap_index k i < swap_index k j ∨ (i = k ∧ j = k + 1) := by
  induction k generalizing i j with
  | zero =>
      match i, j with
      | 0, 0 => omega
      | 0, 1 => exact Or.inr ⟨rfl, rfl⟩
      | 0, j + 2 => left; simp [swap_index]
      | 1, 0 => omega
      | 1, 1 => omega
      | 1, j + 2 => left; simp [swap_index]
      | i + 2, 0 => omega
      | i + 2, 1 => omega
      | i + 2, j + 2 => left; simp only [swap_index]; omega
  | succ k ih =>
      cases i with
      | zero =>
          cases j with
          | zero => omega
          | succ j => left; simp [swap_index]
      | succ i =>
          cases j with
          | zero => omega
          | succ j =>
              rcases ih i j (by omega) with h | ⟨rfl, rfl⟩
              · left; simp only [swap_index]; omega
              · exact Or.inr ⟨rfl, rfl⟩

theorem nth_error_swap {α : Type} (pre : List α) (e f : α) (suf : List α) (i : Nat) :
    (pre ++ f :: e :: suf)[swap_index pre.length i]? = (pre ++ e :: f :: suf)[i]? := by
  induction pre generalizing i with
  | nil =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | i + 2 => rfl
  | cons head pre ih =>
      cases i with
      | zero => rfl
      | succ i => simpa [swap_index] using ih i

theorem getElem?_append_length {α : Type} (pre : List α) (e : α) (suf : List α) :
    (pre ++ e :: suf)[pre.length]? = some e := by
  induction pre with
  | nil => rfl
  | cons head pre ih => simp

theorem getElem?_append_length_succ {α : Type} (pre : List α) (e f : α) (suf : List α) :
    (pre ++ e :: f :: suf)[pre.length + 1]? = some f := by
  induction pre with
  | nil => rfl
  | cons head pre ih => simp

/-- Two events are independent when no thread takes part in both. -/
def independent (e f : Event) : Prop :=
  ∀ t, involves e t → involves f t → False

def swappable (e f : Event) : Prop :=
  independent e f ∧
  match e, f with
  | Event.Memory x, Event.Memory y => ¬ Conflict x.access y.access
  | Event.Sync i _, Event.Sync i' _ => i ≠ i'
  | _, _ => True

theorem hb_step_swap {pre : List Event} {e f : Event} {suf : List Event} {i j : Nat}
    (hind : independent e f)
    (h : hb_step (pre ++ e :: f :: suf) i j) :
    hb_step (pre ++ f :: e :: suf) (swap_index pre.length i) (swap_index pre.length j) := by
  obtain ⟨hlt, x, y, t, hx, hy, htx, hty⟩ := h
  rcases swap_index_order pre.length i j hlt with hlt' | ⟨rfl, rfl⟩
  · exact ⟨hlt', x, y, t, by rw [nth_error_swap]; exact hx,
      by rw [nth_error_swap]; exact hy, htx, hty⟩
  · exfalso
    rw [getElem?_append_length] at hx
    rw [getElem?_append_length_succ] at hy
    cases hx
    cases hy
    exact hind t htx hty

theorem hb_swap {pre : List Event} {e f : Event} {suf : List Event} {i j : Nat}
    (hind : independent e f)
    (h : hb (pre ++ e :: f :: suf) i j) :
    hb (pre ++ f :: e :: suf) (swap_index pre.length i) (swap_index pre.length j) := by
  induction h with
  | single hstep => exact Relation.TransGen.single (hb_step_swap hind hstep)
  | tail _ hstep ih => exact Relation.TransGen.tail ih (hb_step_swap hind hstep)

theorem independent_sym {e f : Event} (h : independent e f) : independent f e :=
  fun t hf he => h t he hf

theorem memory_drf_swap {pre : List Event} {e f : Event} {suf : List Event}
    (hind : independent e f) (hdrf : MemDRF (pre ++ e :: f :: suf)) :
    MemDRF (pre ++ f :: e :: suf) := by
  intro i j x y hx hy hconflict
  have hx' : (pre ++ e :: f :: suf)[swap_index pre.length i]? = some (Event.Memory x) := by
    rw [nth_error_swap pre f e suf i]; exact hx
  have hy' : (pre ++ e :: f :: suf)[swap_index pre.length j]? = some (Event.Memory y) := by
    rw [nth_error_swap pre f e suf j]; exact hy
  rcases hdrf _ _ _ _ hx' hy' hconflict with horder | horder
  · left
    have := hb_swap hind horder
    simpa [swap_index_involutive] using this
  · right
    have := hb_swap hind horder
    simpa [swap_index_involutive] using this

theorem hb_tail {e : Event} {trace : List Event} {i j : Nat}
    (h : hb (e :: trace) (i + 1) (j + 1)) : hb trace i j := by
  unfold hb at h ⊢
  generalize hy : j + 1 = y at h
  induction h generalizing j with
  | single hstep =>
      subst hy
      obtain ⟨hlt, a, b, t, ha, hb', hta, htb⟩ := hstep
      exact Relation.TransGen.single
        ⟨by omega, a, b, t, by simpa using ha, by simpa using hb', hta, htb⟩
  | @tail z _ hxz hzy ih =>
      subst hy
      cases z with
      | zero =>
          have : i + 1 < 0 := hb_lt hxz
          omega
      | succ z =>
          have h1 := ih (j := z) rfl
          obtain ⟨hlt, a, b, t, ha, hb', hta, htb⟩ := hzy
          exact Relation.TransGen.tail h1
            ⟨by omega, a, b, t, by simpa using ha, by simpa using hb', hta, htb⟩

theorem memory_drf_tail {e : Event} {trace : List Event} (h : MemDRF (e :: trace)) :
    MemDRF trace := by
  intro i j x y hx hy hconflict
  rcases h (i + 1) (j + 1) x y (by simpa using hx) (by simpa using hy) hconflict with
    horder | horder
  · exact Or.inl (hb_tail horder)
  · exact Or.inr (hb_tail horder)

theorem memory_drf_emit_tail {e : Option Event} {trace : List Event}
    (h : MemDRF (emit_event e trace)) : MemDRF trace := by
  cases e with
  | none => exact h
  | some e => exact memory_drf_tail h

/-! What an execution reveals: each thread's reads and each instance's groups. -/

def memory_events : List Event → List Observation
  | [] => []
  | Event.Memory o :: rest => o :: memory_events rest
  | Event.Sync _ _ :: rest => memory_events rest
  | Event.Link _ :: rest => memory_events rest

def is_read (o : Observation) : Bool :=
  match o.access.av_mode with
  | m_read => true
  | m_write => false

def read_history (tid : Nat) (trace : List Event) : List Observation :=
  (memory_events trace).filter (fun o => o.access.av_owner == tid && is_read o)

def groups_at (i : Instance) : List Event → List (List Nat)
  | [] => []
  | Event.Memory _ :: rest => groups_at i rest
  | Event.Sync i' group :: rest =>
      if instance_eqb i i' then group :: groups_at i rest else groups_at i rest
  | Event.Link _ :: rest => groups_at i rest

theorem memory_events_app (pre suf : List Event) :
    memory_events (pre ++ suf) = memory_events pre ++ memory_events suf := by
  induction pre with
  | nil => rfl
  | cons e pre ih => cases e <;> simp [memory_events, ih]

theorem groups_at_app (i : Instance) (pre suf : List Event) :
    groups_at i (pre ++ suf) = groups_at i pre ++ groups_at i suf := by
  induction pre with
  | nil => rfl
  | cons e pre ih =>
      cases e with
      | Memory o => simp [groups_at, ih]
      | Sync i' g => by_cases h : instance_eqb i i' = true <;> simp [groups_at, h, ih]
      | Link actors => simp [groups_at, ih]

theorem read_history_app (tid : Nat) (pre suf : List Event) :
    read_history tid (pre ++ suf) = read_history tid pre ++ read_history tid suf := by
  simp [read_history, memory_events_app]

theorem read_history_swap {pre : List Event} {e f : Event} {suf : List Event}
    (h : swappable e f) (tid : Nat) :
    read_history tid (pre ++ e :: f :: suf) = read_history tid (pre ++ f :: e :: suf) := by
  rw [read_history_app, read_history_app]
  congr 1
  obtain ⟨hind, _⟩ := h
  cases e with
  | Sync i g => cases f <;> rfl
  | Link actors => cases f <;> rfl
  | Memory x =>
      cases f with
      | Sync i g => rfl
      | Link actors => rfl
      | Memory y =>
          simp only [read_history, memory_events, List.filter_cons]
          by_cases hx : x.access.av_owner = tid
          · by_cases hy : y.access.av_owner = tid
            · exact (hind tid hx hy).elim
            · simp [hy]
          · simp [hx]

theorem groups_at_swap {pre : List Event} {e f : Event} {suf : List Event}
    (h : swappable e f) (i : Instance) :
    groups_at i (pre ++ e :: f :: suf) = groups_at i (pre ++ f :: e :: suf) := by
  rw [groups_at_app, groups_at_app]
  congr 1
  obtain ⟨_, hsites⟩ := h
  cases e with
  | Memory x => cases f <;> rfl
  | Link actors => cases f <;> rfl
  | Sync i1 g =>
      cases f with
      | Memory y => rfl
      | Link actors => rfl
      | Sync i2 h2 =>
          simp only [groups_at]
          by_cases h1 : instance_eqb i i1 = true
          · by_cases h2' : instance_eqb i i2 = true
            · exact absurd ((instance_eqb_true.mp h1).symm.trans (instance_eqb_true.mp h2'))
                hsites
            · simp [h1, h2']
          · simp [h1]

inductive reorders : List Event → List Event → Prop where
  | reorders_refl : ∀ trace, reorders trace trace
  | reorders_swap : ∀ pre e f suf,
      swappable e f → reorders (pre ++ e :: f :: suf) (pre ++ f :: e :: suf)
  | reorders_trans : ∀ a b c, reorders a b → reorders b c → reorders a c

theorem reorders_prefix {left right : List Event} (h : reorders left right)
    (pre : List Event) : reorders (pre ++ left) (pre ++ right) := by
  induction h with
  | reorders_refl trace => exact reorders.reorders_refl _
  | reorders_swap p e f suf hs =>
      rw [← List.append_assoc, ← List.append_assoc]
      exact reorders.reorders_swap _ _ _ _ hs
  | reorders_trans a b c _ _ ih1 ih2 => exact reorders.reorders_trans _ _ _ ih1 ih2

theorem reorders_emit (e : Option Event) {left right : List Event}
    (h : reorders left right) : reorders (emit_event e left) (emit_event e right) := by
  cases e with
  | none => exact h
  | some e => exact reorders_prefix h [e]

theorem reorders_memory_drf {left right : List Event} (h : reorders left right) :
    MemDRF left → MemDRF right := by
  induction h with
  | reorders_refl trace => exact id
  | reorders_swap p e f suf hs => exact memory_drf_swap hs.1
  | reorders_trans a b c _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)

theorem reorders_read_history {left right : List Event} (h : reorders left right)
    (tid : Nat) : read_history tid left = read_history tid right := by
  induction h with
  | reorders_refl trace => rfl
  | reorders_swap p e f suf hs => exact read_history_swap hs tid
  | reorders_trans a b c _ _ ih1 ih2 => rw [ih1, ih2]

theorem reorders_groups_at {left right : List Event} (h : reorders left right)
    (i : Instance) : groups_at i left = groups_at i right := by
  induction h with
  | reorders_refl trace => rfl
  | reorders_swap p e f suf hs => exact groups_at_swap hs i
  | reorders_trans a b c _ _ ih1 ih2 => rw [ih1, ih2]

theorem reorders_in {left right : List Event} (h : reorders left right) (e : Event) :
    e ∈ left ↔ e ∈ right := by
  induction h with
  | reorders_refl trace => exact Iff.rfl
  | reorders_swap p x y suf hs =>
      simp only [List.mem_append, List.mem_cons]
      constructor <;> (intro h; rcases h with h | h | h | h <;> simp [h])
  | reorders_trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

end WarpDRF
