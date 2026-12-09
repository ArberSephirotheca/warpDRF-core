/-
The definitions that `src/Warp` takes from Faial's base libraries
(`Core/Var.v`, `Core/AVal.v`, `Core/Mem.v`, `Expr/SIMT/N/Exp.v`,
`Expr/SIMT/B/Exp.v`), restated here: variables, numeric and boolean
expressions over the thread id, accesses and their conflicts, and a finite
memory. Only what the warp development uses is kept.
-/

namespace WarpDRF

/-- `Core/Var.v`: a variable is a name. -/
inductive Var where
  | variable : String → Var
  deriving DecidableEq, Repr

/-- `Expr/Pure/N/Exp.v`, `nbin`. -/
inductive NBinOp where
  | NPlus | NMinus | NMult | NDiv | NMod
  deriving DecidableEq, Repr

def eval_nbin : NBinOp → Nat → Nat → Nat
  | .NPlus, a, b => a + b
  | .NMinus, a, b => a - b
  | .NMult, a, b => a * b
  | .NDiv, a, b => a / b
  | .NMod, a, b => a % b

/-- `Expr/SIMT/N/Exp.v`, `nexp`: numeric expressions that may name the
thread id. -/
inductive NExp where
  | NTid : NExp
  | NNum : Nat → NExp
  | NVar : Var → NExp
  | NBin : NBinOp → NExp → NExp → NExp
  deriving DecidableEq, Repr

open NExp

/-- Substitute the expression `v` for the variable `x`. -/
def n_subst (x : Var) (v : NExp) : NExp → NExp
  | NBin o e1 e2 => NBin o (n_subst x v e1) (n_subst x v e2)
  | NVar y => if x = y then v else NVar y
  | NNum n => NNum n
  | NTid => NTid

/-- The value of a closed expression in thread `tid`. -/
def n_step (tid : Nat) : NExp → Option Nat
  | NNum n => some n
  | NBin o e1 e2 =>
      match n_step tid e1, n_step tid e2 with
      | some n1, some n2 => some (eval_nbin o n1 n2)
      | _, _ => none
  | NVar _ => none
  | NTid => some tid

/-- `Expr/Pure/B/Exp.v`, `nrel` and `brel`. -/
inductive NRelOp where
  | NEquals | NLe | NLt
  deriving DecidableEq, Repr

inductive BRelOp where
  | BOr | BAnd
  deriving DecidableEq, Repr

def eval_nrel : NRelOp → Nat → Nat → Bool
  | .NEquals, a, b => a == b
  | .NLt, a, b => decide (a < b)
  | .NLe, a, b => decide (a ≤ b)

def eval_brel : BRelOp → Bool → Bool → Bool
  | .BOr, a, b => a || b
  | .BAnd, a, b => a && b

/-- `Expr/SIMT/B/Exp.v`, `bexp`. -/
inductive BExp where
  | BBool : Bool → BExp
  | NRel : NRelOp → NExp → NExp → BExp
  | BRel : BRelOp → BExp → BExp → BExp
  | BNot : BExp → BExp
  deriving DecidableEq, Repr

open BExp

def b_subst (x : Var) (v : NExp) : BExp → BExp
  | NRel o e1 e2 => NRel o (n_subst x v e1) (n_subst x v e2)
  | BRel o e1 e2 => BRel o (b_subst x v e1) (b_subst x v e2)
  | BNot b => BNot (b_subst x v b)
  | BBool b => BBool b

def b_step (tid : Nat) : BExp → Option Bool
  | BBool b => some b
  | NRel o e1 e2 =>
      match n_step tid e1, n_step tid e2 with
      | some n1, some n2 => some (eval_nrel o n1 n2)
      | _, _ => none
  | BRel o e1 e2 =>
      match b_step tid e1, b_step tid e2 with
      | some b1, some b2 => some (eval_brel o b1 b2)
      | _, _ => none
  | BNot e =>
      match b_step tid e with
      | some b => some (!b)
      | none => none

/-- `Core/AVal.v`. -/
inductive Mode where
  | m_read | m_write
  deriving DecidableEq, Repr

/-- One access: the thread, the location and whether it writes. -/
structure AccessVal where
  av_owner : Nat
  av_index : Nat
  av_mode : Mode
  deriving DecidableEq, Repr

open Mode

def av_write (owner index : Nat) : AccessVal := ⟨owner, index, m_write⟩
def av_read (owner index : Nat) : AccessVal := ⟨owner, index, m_read⟩

/-- Two accesses conflict when different threads touch one location and one
of them writes. -/
inductive Conflict (a1 a2 : AccessVal) : Prop where
  | conflict_l : a1.av_owner ≠ a2.av_owner → a1.av_index = a2.av_index →
      a1.av_mode = m_write → Conflict a1 a2
  | conflict_r : a1.av_owner ≠ a2.av_owner → a1.av_index = a2.av_index →
      a2.av_mode = m_write → Conflict a1 a2

/-- `Core/Mem.v`: a finite map from locations to values. The Rocq
development uses an AVL map and only its `empty`, `add` and `find`; a list
of bindings, newest first, has the same three operations and the same two
laws (`find_add_eq`, `find_add_neq`). -/
abbrev Mem := List (Nat × Nat)

namespace Mem

def empty : Mem := []

def add (address value : Nat) (m : Mem) : Mem := (address, value) :: m

def find (address : Nat) : Mem → Option Nat
  | [] => none
  | (b, v) :: m => if address = b then some v else find address m

theorem find_add_eq (a v : Nat) (m : Mem) : find a (add a v m) = some v := by
  simp [find, add]

theorem find_add_neq {a b : Nat} (v : Nat) (m : Mem) (h : b ≠ a) :
    find a (add b v m) = find a m := by
  have : ¬ a = b := fun e => h e.symm
  simp [find, add, this]

end Mem

end WarpDRF
