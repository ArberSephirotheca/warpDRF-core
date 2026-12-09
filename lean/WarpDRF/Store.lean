import WarpDRF.Base

/-
`src/Warp/Store.v`. Shared memory. Writes are immediately visible; a fixed
input function supplies the initial value of every location. An observation
records one access and the value it read or wrote.
-/

namespace WarpDRF

open Mode

structure Observation where
  access : AccessVal
  value : Nat
  deriving DecidableEq, Repr

def load (input : Nat → Nat) (m : Mem) (address : Nat) : Nat :=
  match Mem.find address m with
  | some v => v
  | none => input address

theorem load_after_write (input : Nat → Nat) (m : Mem) (address v : Nat) :
    load input (Mem.add address v m) address = v := by
  simp [load, Mem.find_add_eq]

theorem load_add_neq (input : Nat → Nat) (m : Mem) {a b : Nat} (v : Nat) (h : b ≠ a) :
    load input (Mem.add b v m) a = load input m a := by
  simp [load, Mem.find_add_neq v m h]

/-- Replay an observed write; reads and control steps leave memory unchanged. -/
def effect (e : Option Observation) (m : Mem) : Mem :=
  match e with
  | some ⟨a, v⟩ =>
      match a.av_mode with
      | m_read => m
      | m_write => Mem.add a.av_index v m
  | none => m

/-- A read can be replayed in a memory that holds the value it observed. -/
def readable (input : Nat → Nat) (m : Mem) (e : Option Observation) : Prop :=
  match e with
  | some ⟨a, v⟩ =>
      match a.av_mode with
      | m_read => load input m a.av_index = v
      | m_write => True
  | none => True

theorem effect_equiv (input : Nat → Nat) (m n : Mem) (e : Option Observation)
    (heq : ∀ address, load input m address = load input n address) :
    ∀ address, load input (effect e m) address = load input (effect e n) address := by
  intro address
  match e with
  | none => exact heq address
  | some ⟨⟨t, index, m_read⟩, v⟩ => exact heq address
  | some ⟨⟨t, index, m_write⟩, v⟩ =>
      simp only [effect]
      by_cases h : index = address
      · subst h; simp [load_after_write]
      · simp [load_add_neq input _ v h, heq]

theorem readable_equiv (input : Nat → Nat) (m n : Mem) (e : Option Observation)
    (heq : ∀ address, load input m address = load input n address) :
    readable input m e → readable input n e := by
  match e with
  | none => exact id
  | some ⟨⟨t, index, m_read⟩, v⟩ => simp only [readable]; rw [heq]; exact id
  | some ⟨⟨t, index, m_write⟩, v⟩ => exact id

/-- Two accesses are compatible when they touch different locations or both
read. -/
def compatible (e f : Option Observation) : Prop :=
  ∀ x y, e = some x → f = some y →
    x.access.av_index ≠ y.access.av_index ∨
    (x.access.av_mode = m_read ∧ y.access.av_mode = m_read)

theorem compatible_sym {e f : Option Observation} (h : compatible e f) : compatible f e := by
  intro y x hy hx
  rcases h x y hx hy with h | ⟨h1, h2⟩
  · exact Or.inl (fun e => h e.symm)
  · exact Or.inr ⟨h2, h1⟩

theorem nonconflicting_compatible {t u : Nat} {e f : Option Observation}
    (hneq : t ≠ u)
    (he : ∀ x, e = some x → x.access.av_owner = t)
    (hf : ∀ y, f = some y → y.access.av_owner = u)
    (hsafe : ∀ x y, e = some x → f = some y → ¬ Conflict x.access y.access) :
    compatible e f := by
  intro x y hx hy
  have hx' := he x hx
  have hy' := hf y hy
  have hs := hsafe x y hx hy
  have hown : x.access.av_owner ≠ y.access.av_owner := by rw [hx', hy']; exact hneq
  by_cases hi : x.access.av_index = y.access.av_index
  · right
    constructor
    · cases hm : x.access.av_mode with
      | m_read => rfl
      | m_write => exact absurd (Conflict.conflict_l hown hi hm) hs
    · cases hm : y.access.av_mode with
      | m_read => rfl
      | m_write => exact absurd (Conflict.conflict_r hown hi hm) hs
  · exact Or.inl hi

theorem load_effect_other (input : Nat → Nat) (m : Mem) (e : Option Observation)
    (address : Nat)
    (h : ∀ o, e = some o → o.access.av_mode = m_write → address ≠ o.access.av_index) :
    load input (effect e m) address = load input m address := by
  match e with
  | none => rfl
  | some ⟨⟨t, index, m_read⟩, v⟩ => rfl
  | some ⟨⟨t, index, m_write⟩, v⟩ =>
      have := h ⟨⟨t, index, m_write⟩, v⟩ rfl rfl
      simp only [effect]
      exact load_add_neq input m v (fun e => this e.symm)

theorem readable_effect (input : Nat → Nat) (m : Mem) (e f : Option Observation)
    (h : compatible e f) :
    readable input (effect e m) f ↔ readable input m f := by
  match f with
  | none => exact Iff.rfl
  | some ⟨⟨owner, index, m_write⟩, v⟩ => exact Iff.rfl
  | some ⟨⟨owner, index, m_read⟩, v⟩ =>
      simp only [readable]
      rw [load_effect_other]
      intro o ho hwrite
      rcases h o ⟨⟨owner, index, m_read⟩, v⟩ ho rfl with h | ⟨h, _⟩
      · exact fun e => h e.symm
      · rw [hwrite] at h; cases h

theorem effects_commute (input : Nat → Nat) (m : Mem) (e f : Option Observation)
    (h : compatible e f) (address : Nat) :
    load input (effect e (effect f m)) address =
    load input (effect f (effect e m)) address := by
  match e, f with
  | none, _ => rfl
  | some ⟨⟨_, _, m_read⟩, _⟩, _ => rfl
  | some ⟨⟨_, _, m_write⟩, _⟩, none => rfl
  | some ⟨⟨_, _, m_write⟩, _⟩, some ⟨⟨_, _, m_read⟩, _⟩ => rfl
  | some ⟨⟨t, x, m_write⟩, v⟩, some ⟨⟨u, y, m_write⟩, w⟩ =>
      have hxy : x ≠ y := by
        rcases h ⟨⟨t, x, m_write⟩, v⟩ ⟨⟨u, y, m_write⟩, w⟩ rfl rfl with h | ⟨h, _⟩
        · exact h
        · cases h
      simp only [effect]
      by_cases hx : x = address
      · subst hx
        rw [load_after_write, load_add_neq input _ w (fun e => hxy e.symm), load_after_write]
      · by_cases hy : y = address
        · subst hy
          rw [load_add_neq input _ v hx, load_after_write, load_after_write]
        · rw [load_add_neq input _ v hx, load_add_neq input _ w hy,
            load_add_neq input _ w hy, load_add_neq input _ v hx]

end WarpDRF
