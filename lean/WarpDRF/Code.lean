import WarpDRF.Store

/-
`src/Warp/Code.v`. Kernel code with structured loops and warp primitives. A
loop repeats its body until a `Break` leaves it; `Continue` ends the current
iteration early; `Return` ends the thread. `Iter k rest body` is a loop in
progress: iteration `k`, with `rest` left to run in that iteration.

`Local x f args body` binds `x` to `f` applied to the values of `args`, for a
thread-local function `f`, and runs `body`.

`Prim n sync full f args x body` is a warp primitive with site label `n`.
Each participant supplies the values of `args` and receives `f` applied to
the participants' (thread, values) pairs and its own thread; the result is
bound to `x` in `body`. The functions are uninterpreted: every theorem holds
for every `f`. `sync` is the paper's ord(p): whether the primitive orders
memory among its participants. `full` is req(p): whether it requires the
whole warp. A thread that reaches a primitive evaluates `args` and then
waits as `Wait n sync full f values x body`. Source programs use `Loop` and
`Prim`; `Iter` and `Wait` appear as they run.

`Issue dst src` starts an asynchronous copy of the cell `src` to the cell
`dst`, `Commit` closes the group of the copies its thread has issued since
its last `Commit`, and `Await n` waits for the copies of every closed group
of its thread but the most recent `n`. They are not in the Rocq development. A thread does not step past them by itself: in the
model of this file and of `Model` they block, and `Async` gives them their
meaning.
-/

namespace WarpDRF

open NExp BExp Mode

inductive Code where
  | Read : Var → NExp → Code → Code
  | Write : NExp → NExp → Code
  | Seq : Code → Code → Code
  | Cond : BExp → Code → Code → Code
  | Loop : Code → Code
  | Iter : Nat → Code → Code → Code
  | Break : Code
  | Continue : Code
  | Prim : Nat → Bool → Bool → (List (Nat × List Nat) → Nat → Nat) → List NExp →
      Var → Code → Code
  | Wait : Nat → Bool → Bool → (List (Nat × List Nat) → Nat → Nat) → List Nat →
      Var → Code → Code
  | Skip : Code
  | Local : Var → (List Nat → Nat) → List NExp → Code → Code
  | Return : Code
  | Issue : NExp → NExp → Code
  | Commit : Code
  | Await : Nat → Code

open Code

def unused : Var := Var.variable ""

/-- A barrier orders memory and returns nothing. `AddZero` is subgroupAdd(0),
modeled as ordering memory, with its zero result unused. Neither requires
the whole warp. -/
def Barrier (n : Nat) : Code := Prim n true false (fun _ _ => 0) [] unused Skip
def AddZero (n : Nat) : Code := Prim n true false (fun _ _ => 0) [NNum 0] unused Skip

/-- `switch e { n1 => s1, ... } else default` runs the first case whose label
equals `e`. It is a chain of conditionals. -/
def Switch (e : NExp) : List (Nat × Code) → Code → Code
  | [], default => default
  | (n, s) :: rest, default => Cond (NRel .NEquals e (NNum n)) s (Switch e rest default)

/-- The values of a list of expressions in one thread. -/
def eval_all (tid : Nat) : List NExp → Option (List Nat)
  | [] => some []
  | a :: rest =>
      match n_step tid a, eval_all tid rest with
      | some v, some vs => some (v :: vs)
      | _, _ => none

/-- Substitute a value read into `x`. A binder of the same variable shadows
it. -/
def subst (x : Var) (v : NExp) : Code → Code
  | Read y address body =>
      Read y (n_subst x v address) (if x = y then body else subst x v body)
  | Write address contents => Write (n_subst x v address) (n_subst x v contents)
  | Code.Seq first rest => Code.Seq (subst x v first) (subst x v rest)
  | Cond test yes no => Cond (b_subst x v test) (subst x v yes) (subst x v no)
  | Loop body => Loop (subst x v body)
  | Iter k rest body => Iter k (subst x v rest) (subst x v body)
  | Break => Break
  | Continue => Continue
  | Prim n sync full f args y body =>
      Prim n sync full f (args.map (n_subst x v)) y
        (if x = y then body else subst x v body)
  | Wait n sync full f w y body =>
      Wait n sync full f w y (if x = y then body else subst x v body)
  | Skip => Skip
  | Local y f args body =>
      Local y f (args.map (n_subst x v)) (if x = y then body else subst x v body)
  | Return => Return
  | Issue dst src => Issue (n_subst x v dst) (n_subst x v src)
  | Commit => Commit
  | Await n => Await n

/-- One step of one thread. A `Break` or `Continue` drops the rest of its
sequence and ends the innermost iteration; the loop then exits or starts the
next iteration. A `Return` drops everything and ends the thread. A thread
that reaches a primitive evaluates its arguments and waits; the warp releases
it (`Model`). -/
def step (tid : Nat) (input : Nat → Nat) (m : Mem) :
    Code → Option (Option Observation × Mem × Code)
  | Read x address body =>
      match n_step tid address with
      | some a =>
          some (some ⟨av_read tid a, load input m a⟩, m,
            subst x (NNum (load input m a)) body)
      | none => none
  | Write address contents =>
      match n_step tid address, n_step tid contents with
      | some a, some v => some (some ⟨av_write tid a, v⟩, Mem.add a v m, Skip)
      | _, _ => none
  | Code.Seq first rest =>
      match first with
      | Skip => some (none, m, rest)
      | Break => some (none, m, Break)
      | Continue => some (none, m, Continue)
      | Return => some (none, m, Return)
      | _ =>
          match step tid input m first with
          | some (e, m', first') => some (e, m', Code.Seq first' rest)
          | none => none
  | Cond test yes no =>
      match b_step tid test with
      | some b => some (none, m, if b then yes else no)
      | none => none
  | Loop body => some (none, m, Iter 0 body body)
  | Iter k rest body =>
      match rest with
      | Skip => some (none, m, Iter (k + 1) body body)
      | Continue => some (none, m, Iter (k + 1) body body)
      | Break => some (none, m, Skip)
      | Return => some (none, m, Return)
      | _ =>
          match step tid input m rest with
          | some (e, m', rest') => some (e, m', Iter k rest' body)
          | none => none
  | Prim n sync full f args x body =>
      match eval_all tid args with
      | some vs => some (none, m, Wait n sync full f vs x body)
      | none => none
  | Local x f args body =>
      match eval_all tid args with
      | some vs => some (none, m, subst x (NNum (f vs)) body)
      | none => none
  | Break => none
  | Continue => none
  | Wait _ _ _ _ _ _ _ => none
  | Skip => none
  | Return => none
  | Issue _ _ => none
  | Commit => none
  | Await _ => none

/-- Codes that end an iteration or a sequence rather than step. -/
def ender : Code → Bool
  | Skip => true
  | Break => true
  | Continue => true
  | Return => true
  | _ => false

theorem step_ender {tid : Nat} {input : Nat → Nat} {m : Mem} {c : Code}
    (h : ender c = true) : step tid input m c = none := by
  cases c <;> simp [ender] at h <;> rfl

theorem step_seq_other {tid : Nat} {input : Nat → Nat} {m : Mem} {first rest : Code}
    (h : ender first = false) :
    step tid input m (Code.Seq first rest) =
      match step tid input m first with
      | some (e, m', first') => some (e, m', Code.Seq first' rest)
      | none => none := by
  cases first <;> first | rfl | simp [ender] at h

theorem step_iter_other {tid : Nat} {input : Nat → Nat} {m : Mem} {k : Nat}
    {rest body : Code} (h : ender rest = false) :
    step tid input m (Iter k rest body) =
      match step tid input m rest with
      | some (e, m', rest') => some (e, m', Iter k rest' body)
      | none => none := by
  cases rest <;> first | rfl | simp [ender] at h

theorem step_not_ender {tid : Nat} {input : Nat → Nat} {m : Mem} {c : Code}
    {e : Option Observation} {m' : Mem} {c' : Code}
    (h : step tid input m c = some (e, m', c')) : ender c = false := by
  cases hend : ender c with
  | false => rfl
  | true => rw [step_ender hend] at h; cases h

theorem step_seq_first {tid : Nat} {input : Nat → Nat} {m : Mem} {first rest : Code}
    {e : Option Observation} {m' : Mem} {first' : Code}
    (h : step tid input m first = some (e, m', first')) :
    step tid input m (Code.Seq first rest) = some (e, m', Code.Seq first' rest) := by
  rw [step_seq_other (step_not_ender h), h]

theorem step_iter_rest {tid : Nat} {input : Nat → Nat} {m : Mem} {k : Nat}
    {rest body : Code} {e : Option Observation} {m' : Mem} {rest' : Code}
    (h : step tid input m rest = some (e, m', rest')) :
    step tid input m (Iter k rest body) = some (e, m', Iter k rest' body) := by
  rw [step_iter_other (step_not_ender h), h]

theorem step_seq_view {tid : Nat} {input : Nat → Nat} {m : Mem} {first rest : Code}
    {e : Option Observation} {m' : Mem} {c' : Code}
    (h : step tid input m (Code.Seq first rest) = some (e, m', c')) :
    (first = Skip ∧ e = none ∧ m' = m ∧ c' = rest) ∨
    (first = Break ∧ e = none ∧ m' = m ∧ c' = Break) ∨
    (first = Continue ∧ e = none ∧ m' = m ∧ c' = Continue) ∨
    (first = Return ∧ e = none ∧ m' = m ∧ c' = Return) ∨
    (∃ first', step tid input m first = some (e, m', first') ∧ c' = Code.Seq first' rest) := by
  cases hend : ender first with
  | true =>
      cases first <;> simp [ender] at hend <;> simp [step] at h <;>
        (obtain ⟨rfl, rfl, rfl⟩ := h; simp)
  | false =>
      rw [step_seq_other hend] at h
      cases hf : step tid input m first with
      | none => simp [hf] at h
      | some r =>
          obtain ⟨ev, mem, f'⟩ := r
          simp [hf] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f', rfl, rfl⟩)))

theorem step_iter_view {tid : Nat} {input : Nat → Nat} {m : Mem} {k : Nat}
    {rest body : Code} {e : Option Observation} {m' : Mem} {c' : Code}
    (h : step tid input m (Iter k rest body) = some (e, m', c')) :
    ((rest = Skip ∨ rest = Continue) ∧ e = none ∧ m' = m ∧ c' = Iter (k + 1) body body) ∨
    (rest = Break ∧ e = none ∧ m' = m ∧ c' = Skip) ∨
    (rest = Return ∧ e = none ∧ m' = m ∧ c' = Return) ∨
    (∃ rest', step tid input m rest = some (e, m', rest') ∧ c' = Iter k rest' body) := by
  cases hend : ender rest with
  | true =>
      cases rest <;> simp [ender] at hend <;> simp [step] at h <;>
        (obtain ⟨rfl, rfl, rfl⟩ := h; simp)
  | false =>
      rw [step_iter_other hend] at h
      cases hf : step tid input m rest with
      | none => simp [hf] at h
      | some r =>
          obtain ⟨ev, mem, r'⟩ := r
          simp [hf] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact Or.inr (Or.inr (Or.inr ⟨r', rfl, rfl⟩))

/-- A step's next operation depends only on the code; only a read's result
depends on memory, and replaying that value reproduces the step. -/
theorem step_replay : ∀ (c : Code) {tid : Nat} {input : Nat → Nat} {m : Mem}
    {e : Option Observation} {m' : Mem} {c' : Code},
    step tid input m c = some (e, m', c') →
    m' = effect e m ∧ readable input m e ∧
    (∀ o, e = some o → o.access.av_owner = tid) ∧
    (∀ n, readable input n e → step tid input n c = some (e, effect e n, c')) := by
  intro c
  induction c with
  | Read x address body _ =>
      intro tid input m e m' c' h
      simp only [step] at h
      cases ha : n_step tid address with
      | none => simp [ha] at h
      | some a =>
          simp only [ha, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨rfl, rfl, ?_, ?_⟩
          · intro o ho; cases ho; rfl
          · intro other hread
            have hread' : load input other a = load input m a := hread
            simp only [step, ha, hread']
            rfl
  | Write address contents =>
      intro tid input m e m' c' h
      simp only [step] at h
      cases ha : n_step tid address with
      | none => simp [ha] at h
      | some a =>
          cases hv : n_step tid contents with
          | none => simp [ha, hv] at h
          | some v =>
              simp only [ha, hv, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              refine ⟨rfl, trivial, ?_, ?_⟩
              · intro o ho; cases ho; rfl
              · intro other _
                simp only [step, ha, hv]
                rfl
  | Seq first rest ih1 _ =>
      intro tid input m e m' c' h
      rcases step_seq_view h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨first', hfirst, rfl⟩
      · exact ⟨rfl, trivial, (fun o ho => nomatch ho), fun _ _ => rfl⟩
      · exact ⟨rfl, trivial, (fun o ho => nomatch ho), fun _ _ => rfl⟩
      · exact ⟨rfl, trivial, (fun o ho => nomatch ho), fun _ _ => rfl⟩
      · exact ⟨rfl, trivial, (fun o ho => nomatch ho), fun _ _ => rfl⟩
      · obtain ⟨hmem, hread, howner, hreplay⟩ := ih1 hfirst
        exact ⟨hmem, hread, howner, fun n hn => step_seq_first (hreplay n hn)⟩
  | Cond test yes no _ _ =>
      intro tid input m e m' c' h
      simp only [step] at h
      cases ht : b_step tid test with
      | none => simp [ht] at h
      | some b =>
          simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨rfl, trivial, (fun o ho => nomatch ho), ?_⟩
          intro other _
          simp only [step, ht]
          rfl
  | Loop body _ =>
      intro tid input m e m' c' h
      simp only [step, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, trivial, (fun o ho => nomatch ho), fun _ _ => rfl⟩
  | Iter k rest body ih1 _ =>
      intro tid input m e m' c' h
      rcases step_iter_view h with ⟨hr, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rest', hrest, rfl⟩
      · rcases hr with rfl | rfl
        · exact ⟨rfl, trivial, (fun o ho => nomatch ho), fun _ _ => rfl⟩
        · exact ⟨rfl, trivial, (fun o ho => nomatch ho), fun _ _ => rfl⟩
      · exact ⟨rfl, trivial, (fun o ho => nomatch ho), fun _ _ => rfl⟩
      · exact ⟨rfl, trivial, (fun o ho => nomatch ho), fun _ _ => rfl⟩
      · obtain ⟨hmem, hread, howner, hreplay⟩ := ih1 hrest
        exact ⟨hmem, hread, howner, fun n hn => step_iter_rest (hreplay n hn)⟩
  | Break => intro tid input m e m' c' h; simp [step] at h
  | Continue => intro tid input m e m' c' h; simp [step] at h
  | Prim n sync full f args x body _ =>
      intro tid input m e m' c' h
      simp only [step] at h
      cases harg : eval_all tid args with
      | none => simp [harg] at h
      | some vs =>
          simp only [harg, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨rfl, trivial, (fun o ho => nomatch ho), ?_⟩
          intro other _
          simp only [step, harg]
          rfl
  | Wait n sync full f w x body _ => intro tid input m e m' c' h; simp [step] at h
  | Skip => intro tid input m e m' c' h; simp [step] at h
  | Local x f args body _ =>
      intro tid input m e m' c' h
      simp only [step] at h
      cases harg : eval_all tid args with
      | none => simp [harg] at h
      | some vs =>
          simp only [harg, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨rfl, trivial, (fun o ho => nomatch ho), ?_⟩
          intro other _
          simp only [step, harg]
          rfl
  | Return => intro tid input m e m' c' h; simp [step] at h
  | Issue _ _ => intro tid input m e m' c' h; simp [step] at h
  | Commit => intro tid input m e m' c' h; simp [step] at h
  | Await _ => intro tid input m e m' c' h; simp [step] at h

theorem step_equiv {tid : Nat} {input : Nat → Nat} {m n : Mem} {c : Code}
    {e : Option Observation} {m' : Mem} {c' : Code}
    (heq : ∀ address, load input m address = load input n address)
    (hstep : step tid input m c = some (e, m', c')) :
    ∃ n', step tid input n c = some (e, n', c') ∧
      (∀ address, load input m' address = load input n' address) := by
  obtain ⟨rfl, hr, _, hreplay⟩ := step_replay c hstep
  exact ⟨effect e n, hreplay n (readable_equiv input m n e heq hr),
    effect_equiv input m n e heq⟩

theorem steps_swap {input : Nat → Nat} {t u : Nat} {m : Mem} {left right : Code}
    {e : Option Observation} {m1 : Mem} {left' : Code} {f : Option Observation}
    {m2 : Mem} {right' : Code}
    (hneq : t ≠ u)
    (hleft : step t input m left = some (e, m1, left'))
    (hright : step u input m1 right = some (f, m2, right'))
    (hsafe : ∀ x y, e = some x → f = some y → ¬ Conflict x.access y.access) :
    ∃ n1 n2,
      step u input m right = some (f, n1, right') ∧
      step t input n1 left = some (e, n2, left') ∧
      (∀ address, load input n2 address = load input m2 address) := by
  obtain ⟨hm1, he, howner, hleft'⟩ := step_replay left hleft
  obtain ⟨hm2, hf, howner', hright'⟩ := step_replay right hright
  have hcompat : compatible e f := nonconflicting_compatible hneq howner howner' hsafe
  subst hm1 hm2
  refine ⟨effect f m, effect e (effect f m), ?_, ?_, ?_⟩
  · exact hright' m ((readable_effect input m e f hcompat).mp hf)
  · exact hleft' _ ((readable_effect input m f e (compatible_sym hcompat)).mpr he)
  · exact effects_commute input m e f hcompat

theorem step_enabled_memory : ∀ (c : Code) {tid : Nat} {input : Nat → Nat} {m : Mem}
    {e : Option Observation} {m' : Mem} {c' : Code} (other : Mem),
    step tid input m c = some (e, m', c') →
    ∃ f n' next, step tid input other c = some (f, n', next) := by
  intro c
  induction c with
  | Read x address body _ =>
      intro tid input m e m' c' other h
      simp only [step] at h
      cases ha : n_step tid address with
      | none => simp [ha] at h
      | some a => simp only [step, ha]; exact ⟨_, _, _, rfl⟩
  | Write address contents =>
      intro tid input m e m' c' other h
      simp only [step] at h
      cases ha : n_step tid address with
      | none => simp [ha] at h
      | some a =>
          cases hv : n_step tid contents with
          | none => simp [ha, hv] at h
          | some v => simp only [step, ha, hv]; exact ⟨_, _, _, rfl⟩
  | Seq first rest ih1 _ =>
      intro tid input m e m' c' other h
      rcases step_seq_view h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨first', hfirst, rfl⟩
      · exact ⟨_, _, _, rfl⟩
      · exact ⟨_, _, _, rfl⟩
      · exact ⟨_, _, _, rfl⟩
      · exact ⟨_, _, _, rfl⟩
      · obtain ⟨f, n', next, hnext⟩ := ih1 other hfirst
        exact ⟨f, n', Code.Seq next rest, step_seq_first hnext⟩
  | Cond test yes no _ _ =>
      intro tid input m e m' c' other h
      simp only [step] at h
      cases ht : b_step tid test with
      | none => simp [ht] at h
      | some b => simp only [step, ht]; exact ⟨_, _, _, rfl⟩
  | Loop body _ => intro tid input m e m' c' other _; exact ⟨_, _, _, rfl⟩
  | Iter k rest body ih1 _ =>
      intro tid input m e m' c' other h
      rcases step_iter_view h with ⟨hr, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rest', hrest, rfl⟩
      · rcases hr with rfl | rfl
        · exact ⟨_, _, _, rfl⟩
        · exact ⟨_, _, _, rfl⟩
      · exact ⟨_, _, _, rfl⟩
      · exact ⟨_, _, _, rfl⟩
      · obtain ⟨f, n', next, hnext⟩ := ih1 other hrest
        exact ⟨f, n', Iter k next body, step_iter_rest hnext⟩
  | Break => intro tid input m e m' c' other h; simp [step] at h
  | Continue => intro tid input m e m' c' other h; simp [step] at h
  | Prim n sync full f args x body _ =>
      intro tid input m e m' c' other h
      simp only [step] at h
      cases harg : eval_all tid args with
      | none => simp [harg] at h
      | some vs => simp only [step, harg]; exact ⟨_, _, _, rfl⟩
  | Wait n sync full f w x body _ => intro tid input m e m' c' other h; simp [step] at h
  | Skip => intro tid input m e m' c' other h; simp [step] at h
  | Local x f args body _ =>
      intro tid input m e m' c' other h
      simp only [step] at h
      cases harg : eval_all tid args with
      | none => simp [harg] at h
      | some vs => simp only [step, harg]; exact ⟨_, _, _, rfl⟩
  | Return => intro tid input m e m' c' other h; simp [step] at h
  | Issue _ _ => intro tid input m e m' c' other h; simp [step] at h
  | Commit => intro tid input m e m' c' other h; simp [step] at h
  | Await _ => intro tid input m e m' c' other h; simp [step] at h

/-! Thread lists. -/

/-- Replace the code of thread `tid`. -/
def replace_thread (tid : Nat) (c : Code) (codes : List Code) : List Code :=
  codes.set tid c

theorem replace_thread_length (codes : List Code) (tid : Nat) (c : Code) :
    (replace_thread tid c codes).length = codes.length := by
  simp [replace_thread]

theorem replace_thread_other (codes : List Code) {tid other : Nat} (c : Code)
    (h : other ≠ tid) : (replace_thread tid c codes)[other]? = codes[other]? := by
  simp [replace_thread, List.getElem?_set_ne (fun e => h e.symm)]

theorem replace_thread_same (codes : List Code) {tid : Nat} (c : Code)
    (h : tid < codes.length) : (replace_thread tid c codes)[tid]? = some c := by
  simp [replace_thread, h]

theorem replace_threads_commute (codes : List Code) {t u : Nat} (c d : Code)
    (h : t ≠ u) :
    replace_thread u d (replace_thread t c codes) =
    replace_thread t c (replace_thread u d codes) := by
  simp [replace_thread, List.set_comm c d h]

theorem replace_thread_map (f : Code → Code) (codes : List Code) (tid : Nat) (c : Code) :
    (replace_thread tid c codes).map f = replace_thread tid (f c) (codes.map f) := by
  simp [replace_thread, List.map_set]

end WarpDRF
