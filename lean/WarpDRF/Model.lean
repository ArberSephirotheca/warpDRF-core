import WarpDRF.Code

/-
`src/Warp/Model.v`. The SSO model of one warp. A collective's dynamic block,
its instance, is its site together with the iteration counts of the loops
around it, outermost first. A collective after a loop drops that loop's
count, so threads leaving the loop in different iterations meet there.

The unknown set is computed from the code. `reach c s v` says whether a
thread with remaining code `c` may still execute site `s` at iteration
vector `v`: inside iteration `k` it may reach `k :: v'` through the rest of
the iteration, and any `j > k` through the loop body. Steps only shrink
`reach`, so a thread that has left an instance behind never comes back to it.
-/

namespace WarpDRF

open NExp BExp Mode Code

/-- A site names one primitive in the code by its label, and records whether
the primitive orders memory and whether it requires the whole warp. -/
structure Site where
  n : Nat
  sync : Bool
  full : Bool
  deriving DecidableEq, Repr

def site_sync (s : Site) : Bool := s.sync
def site_full (s : Site) : Bool := s.full

/-- The sites of `Barrier n` and `AddZero n`. -/
def BarrierSite (n : Nat) : Site := ⟨n, true, false⟩
def AddSite (n : Nat) : Site := ⟨n, true, false⟩

def site_eqb (a b : Site) : Bool := decide (a = b)

theorem site_eqb_true {a b : Site} : site_eqb a b = true ↔ a = b := by
  simp [site_eqb]

abbrev Instance := Site × List Nat

def instance_eqb (a b : Instance) : Bool := decide (a = b)

theorem instance_eqb_true {a b : Instance} : instance_eqb a b = true ↔ a = b := by
  simp [instance_eqb]

theorem instance_eqb_false {a b : Instance} : instance_eqb a b = false ↔ a ≠ b := by
  simp [instance_eqb]

def is_nil : List Nat → Bool
  | [] => true
  | _ => false

def reach : Code → Site → List Nat → Bool
  | Read _ _ body, s, v => reach body s v
  | Code.Seq first rest, s, v => reach first s v || reach rest s v
  | Cond _ yes no, s, v => reach yes s v || reach no s v
  | Loop _, _, [] => false
  | Loop body, s, _ :: v' => reach body s v'
  | Iter _ _ _, _, [] => false
  | Iter k rest body, s, j :: v' =>
      (j == k && reach rest s v') || (decide (k < j) && reach body s v')
  | Prim n sync full _ _ _ body, s, v =>
      (site_eqb s ⟨n, sync, full⟩ && is_nil v) || reach body s v
  | Wait n sync full _ _ _ body, s, v =>
      (site_eqb s ⟨n, sync, full⟩ && is_nil v) || reach body s v
  | Local _ _ _ body, s, v => reach body s v
  | Write _ _, _, _ => false
  | Break, _, _ => false
  | Continue, _, _ => false
  | Skip, _, _ => false
  | Return, _, _ => false
  | Issue _ _, _, _ => false
  | Commit, _, _ => false
  | Await _, _, _ => false

theorem reach_subst (c : Code) (x : Var) (value : NExp) (s : Site) (w : List Nat) :
    reach (subst x value c) s w = reach c s w := by
  induction c generalizing w with
  | Read y a body ih => by_cases h : x = y <;> simp [subst, reach, h, ih]
  | Write a b => simp [subst, reach]
  | Seq first rest ih1 ih2 => simp [subst, reach, ih1, ih2]
  | Cond t yes no ih1 ih2 => simp [subst, reach, ih1, ih2]
  | Loop body ih => cases w <;> simp [subst, reach, ih]
  | Iter k rest body ih1 ih2 => cases w <;> simp [subst, reach, ih1, ih2]
  | Break => rfl
  | Continue => rfl
  | Prim n sync full f args y body ih => by_cases h : x = y <;> simp [subst, reach, h, ih]
  | Wait n sync full f vs y body ih => by_cases h : x = y <;> simp [subst, reach, h, ih]
  | Skip => rfl
  | Local y f args body ih => by_cases h : x = y <;> simp [subst, reach, h, ih]
  | Return => rfl
  | Issue _ _ => simp [subst, reach]
  | Commit => rfl
  | Await _ => rfl

/-- A thread waits at a collective when it is its next instruction. The
instance records the iterations it is in; the thread also supplies a value
and its result function. -/
def at_collective :
    Code → Option (Instance × List Nat × (List (Nat × List Nat) → Nat → Nat))
  | Wait n sync full fn values _ _ => some ((⟨n, sync, full⟩, []), values, fn)
  | Code.Seq first _ => at_collective first
  | Iter k rest _ =>
      match at_collective rest with
      | some ((s, v), value, fn) => some ((s, k :: v), value, fn)
      | none => none
  | _ => none

/-- After a release, the waiting primitive gives way to its body with the
result bound, behind a `Skip`, so the thread is not at a collective. -/
def resume : Code → Nat → Code
  | Wait _ _ _ _ _ x body, r => Code.Seq Skip (subst x (NNum r) body)
  | Code.Seq first rest, r => Code.Seq (resume first r) rest
  | Iter k rest body, r => Iter k (resume rest r) body
  | c, _ => c

theorem at_collective_reach : ∀ (c : Code) {s : Site} {w : List Nat} {value : List Nat}
    {fn : List (Nat × List Nat) → Nat → Nat},
    at_collective c = some ((s, w), value, fn) → reach c s w = true := by
  intro c
  induction c with
  | Seq first rest ih1 _ =>
      intro s w value fn h
      simp only [at_collective] at h
      simp [reach, ih1 h]
  | Iter k rest body ih1 _ =>
      intro s w value fn h
      simp only [at_collective] at h
      cases hr : at_collective rest with
      | none => simp [hr] at h
      | some r =>
          obtain ⟨⟨s1, v1⟩, w1, f1⟩ := r
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
          simp [reach, ih1 hr]
  | Wait n sync full f vs y body _ =>
      intro s w value fn h
      simp only [at_collective, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
      simp [reach, site_eqb, is_nil]
  | _ => intro s w value fn h; simp [at_collective] at h

theorem resume_not_waiting : ∀ (c : Code) (r : Nat)
    {x : Instance × List Nat × (List (Nat × List Nat) → Nat → Nat)},
    at_collective c = some x → at_collective (resume c r) = none := by
  intro c
  induction c with
  | Seq first rest ih1 _ =>
      intro r x h
      simp only [at_collective] at h
      simp [resume, at_collective, ih1 r h]
  | Iter k rest body ih1 _ =>
      intro r x h
      simp only [at_collective] at h
      cases hr : at_collective rest with
      | none => simp [hr] at h
      | some y => simp [resume, at_collective, ih1 r hr]
  | Wait n sync full f vs y body _ => intro r x h; simp [resume, at_collective]
  | _ => intro r x h; simp [at_collective] at h

theorem at_collective_not_ender {c : Code}
    {x : Instance × List Nat × (List (Nat × List Nat) → Nat → Nat)}
    (h : at_collective c = some x) : ender c = false := by
  cases c <;> first | rfl | simp [at_collective] at h

theorem at_collective_blocks : ∀ (c : Code)
    {x : Instance × List Nat × (List (Nat × List Nat) → Nat → Nat)}
    (tid : Nat) (input : Nat → Nat) (m : Mem),
    at_collective c = some x → step tid input m c = none := by
  intro c
  induction c with
  | Seq first rest ih1 _ =>
      intro x tid input m h
      simp only [at_collective] at h
      rw [step_seq_other (at_collective_not_ender h), ih1 tid input m h]
  | Iter k rest body ih1 _ =>
      intro x tid input m h
      simp only [at_collective] at h
      cases hr : at_collective rest with
      | none => simp [hr] at h
      | some y => rw [step_iter_other (at_collective_not_ender hr), ih1 tid input m hr]
  | Wait n sync full f vs y body _ => intro x tid input m h; rfl
  | _ => intro x tid input m h; simp [at_collective] at h

/-- Steps never enlarge `reach`: a branch or a finished part is dropped, an
iteration ends, or a loop exits. -/
theorem step_reach : ∀ (c : Code) {tid : Nat} {input : Nat → Nat} {m : Mem}
    {e : Option Observation} {m' : Mem} {c' : Code} (s : Site) (w : List Nat),
    step tid input m c = some (e, m', c') → reach c' s w = true → reach c s w = true := by
  intro c
  induction c with
  | Read x address body _ =>
      intro tid input m e m' c' s w h hr
      simp only [step] at h
      cases ha : n_step tid address with
      | none => simp [ha] at h
      | some a =>
          simp only [ha, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          rw [reach_subst] at hr
          simpa [reach] using hr
  | Write address contents =>
      intro tid input m e m' c' s w h hr
      simp only [step] at h
      cases ha : n_step tid address with
      | none => simp [ha] at h
      | some a =>
          cases hv : n_step tid contents with
          | none => simp [ha, hv] at h
          | some v =>
              simp only [ha, hv, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, _, rfl⟩ := h
              simp [reach] at hr
  | Seq first rest ih1 _ =>
      intro tid input m e m' c' s w h hr
      rcases step_seq_view h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ |
        ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ | ⟨first', hfirst, rfl⟩
      · simp [reach, hr]
      · simp [reach] at hr
      · simp [reach] at hr
      · simp [reach] at hr
      · simp only [reach, Bool.or_eq_true] at hr ⊢
        rcases hr with hr | hr
        · exact Or.inl (ih1 s w hfirst hr)
        · exact Or.inr hr
  | Cond test yes no _ _ =>
      intro tid input m e m' c' s w h hr
      simp only [step] at h
      cases ht : b_step tid test with
      | none => simp [ht] at h
      | some b =>
          simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          cases b <;> simp at hr <;> simp [reach, hr]
  | Loop body _ =>
      intro tid input m e m' c' s w h hr
      simp only [step, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      cases w with
      | nil => simp [reach] at hr
      | cons j w' =>
          simp only [reach, Bool.or_eq_true, Bool.and_eq_true] at hr ⊢
          rcases hr with ⟨_, hr⟩ | ⟨_, hr⟩ <;> exact hr
  | Iter k rest body ih1 _ =>
      intro tid input m e m' c' s w h hr
      rcases step_iter_view h with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
        ⟨rest', hrest, rfl⟩
      · cases w with
        | nil => simp [reach] at hr
        | cons j w' =>
            simp only [reach, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
              decide_eq_true_eq] at hr ⊢
            right
            rcases hr with ⟨hj, hr⟩ | ⟨hj, hr⟩
            · exact ⟨by omega, hr⟩
            · exact ⟨by omega, hr⟩
      · simp [reach] at hr
      · simp [reach] at hr
      · cases w with
        | nil => simp [reach] at hr
        | cons j w' =>
            simp only [reach, Bool.or_eq_true, Bool.and_eq_true] at hr ⊢
            rcases hr with ⟨hj, hr⟩ | ⟨hj, hr⟩
            · exact Or.inl ⟨hj, ih1 s w' hrest hr⟩
            · exact Or.inr ⟨hj, hr⟩
  | Break => intro tid input m e m' c' s w h; simp [step] at h
  | Continue => intro tid input m e m' c' s w h; simp [step] at h
  | Prim n sync full f args x body _ =>
      intro tid input m e m' c' s w h hr
      simp only [step] at h
      cases harg : eval_all tid args with
      | none => simp [harg] at h
      | some vs =>
          simp only [harg, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          simpa [reach] using hr
  | Wait n sync full f vs x body _ => intro tid input m e m' c' s w h; simp [step] at h
  | Skip => intro tid input m e m' c' s w h; simp [step] at h
  | Local x f args body _ =>
      intro tid input m e m' c' s w h hr
      simp only [step] at h
      cases harg : eval_all tid args with
      | none => simp [harg] at h
      | some vs =>
          simp only [harg, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          rw [reach_subst] at hr
          simpa [reach] using hr
  | Return => intro tid input m e m' c' s w h; simp [step] at h
  | Issue _ _ => intro tid input m e m' c' s w h; simp [step] at h
  | Commit => intro tid input m e m' c' s w h; simp [step] at h
  | Await _ => intro tid input m e m' c' s w h; simp [step] at h

/-- Releasing a collective drops only the collective itself. -/
theorem resume_reach : ∀ (c : Code) (r : Nat)
    {x : Instance × List Nat × (List (Nat × List Nat) → Nat → Nat)} (s : Site)
    (w : List Nat),
    at_collective c = some x → reach (resume c r) s w = true → reach c s w = true := by
  intro c
  induction c with
  | Seq first rest ih1 _ =>
      intro r x s w h hr
      simp only [at_collective] at h
      simp only [resume, reach, Bool.or_eq_true] at hr ⊢
      rcases hr with hr | hr
      · exact Or.inl (ih1 r s w h hr)
      · exact Or.inr hr
  | Iter k rest body ih1 _ =>
      intro r x s w h hr
      simp only [at_collective] at h
      cases hrest : at_collective rest with
      | none => simp [hrest] at h
      | some y =>
          cases w with
          | nil => simp [resume, reach] at hr
          | cons j w' =>
              simp only [resume, reach, Bool.or_eq_true, Bool.and_eq_true] at hr ⊢
              rcases hr with ⟨hj, hr⟩ | ⟨hj, hr⟩
              · exact Or.inl ⟨hj, ih1 r s w' hrest hr⟩
              · exact Or.inr ⟨hj, hr⟩
  | Wait n sync full f vs y body _ =>
      intro r x s w h hr
      simp only [resume, reach, reach_subst, Bool.false_or] at hr
      simp [reach, hr]
  | _ => intro r x s w h; simp [at_collective] at h

structure State where
  memory : Mem
  threads : List Code

def initial (programs : List Code) : State := ⟨Mem.empty, programs⟩

/-- A thread is done when it has run out of code or returned. -/
def finished (st : State) : Prop := ∀ c ∈ st.threads, c = Skip ∨ c = Return

inductive Action where
  | Thread (tid : Nat)
  | Release (i : Instance)
  deriving DecidableEq, Repr

inductive Event where
  | Memory (access : Observation)
  | Sync (i : Instance) (group : List Nat)
  | Link (actors : List Nat)
  deriving DecidableEq, Repr

def waits_at (i : Instance) (c : Code) : Bool :=
  match at_collective c with
  | some (i', _, _) => instance_eqb i i'
  | none => false

def may_reach (i : Instance) (c : Code) : Bool := reach c i.1 i.2

def select (p : Code → Bool) (codes : List Code) : List Nat :=
  (List.range codes.length).filter
    (fun tid => match codes[tid]? with | some c => p c | none => false)

/-- The group of a release: the threads waiting at the instance. -/
def arrived (i : Instance) (codes : List Code) : List Nat := select (waits_at i) codes

/-- SIMT-Step's unknown set: threads that may still reach the instance but
have not arrived. A release waits until it is empty. -/
def unknown (i : Instance) (codes : List Code) : List Nat :=
  select (fun c => may_reach i c && !waits_at i c) codes

/-- The values the waiting threads supply, with their threads. -/
def supply (i : Instance) (tid : Nat) (c : Code) : List (Nat × List Nat) :=
  match at_collective c with
  | some (i', value, _) => if instance_eqb i i' then [(tid, value)] else []
  | none => []

def supplied (i : Instance) (codes : List Code) : List (Nat × List Nat) :=
  (List.range codes.length).flatMap
    (fun tid => match codes[tid]? with | some c => supply i tid c | none => [])

/-- A release gives each waiting thread its result, computed from the values
the whole group supplied, and resumes it. -/
def release_one (i : Instance) (values : List (Nat × List Nat)) (tid : Nat) (c : Code) :
    Code :=
  match at_collective c with
  | some (i', _, fn) => if instance_eqb i i' then resume c (fn values tid) else c
  | none => c

def release_from (i : Instance) (values : List (Nat × List Nat)) :
    Nat → List Code → List Code
  | _, [] => []
  | tid, c :: rest => release_one i values tid c :: release_from i values (tid + 1) rest

def release (i : Instance) (codes : List Code) : List Code :=
  release_from i (supplied i codes) 0 codes

def advance (input : Nat → Nat) (a : Action) (st : State) : Option (Option Event × State) :=
  match a with
  | Action.Thread tid =>
      match st.threads[tid]? with
      | some c =>
          match step tid input st.memory c with
          | some (o, m', c') =>
              some (o.map Event.Memory, ⟨m', replace_thread tid c' st.threads⟩)
          | none => none
      | none => none
  | Action.Release i =>
      match arrived i st.threads, unknown i st.threads with
      | t :: group, [] =>
          some (some (Event.Sync i (t :: group)), ⟨st.memory, release i st.threads⟩)
      | _, _ => none

def emit_event (e : Option Event) (trace : List Event) : List Event :=
  match e with
  | some e' => e' :: trace
  | none => trace

inductive execution (input : Nat → Nat) : State → List Event → State → Prop where
  | execution_refl : ∀ s, execution input s [] s
  | execution_step : ∀ a s e s' trace last,
      advance input a s = some (e, s') →
      execution input s' trace last →
      execution input s (emit_event e trace) last

/-! Views of the two kinds of step. -/

theorem thread_view {input : Nat → Nat} {tid : Nat} {st : State} {e : Option Event}
    {st' : State} (h : advance input (Action.Thread tid) st = some (e, st')) :
    ∃ c o m' c',
      st.threads[tid]? = some c ∧
      step tid input st.memory c = some (o, m', c') ∧
      e = o.map Event.Memory ∧
      st' = ⟨m', replace_thread tid c' st.threads⟩ := by
  simp only [advance] at h
  cases hc : st.threads[tid]? with
  | none => simp [hc] at h
  | some c =>
      cases hstep : step tid input st.memory c with
      | none => simp [hc, hstep] at h
      | some r =>
          obtain ⟨o, m', c'⟩ := r
          simp only [hc, hstep, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨c, o, m', c', rfl, hstep, rfl, rfl⟩

theorem thread_build {input : Nat → Nat} {tid : Nat} {st : State} {c : Code}
    {o : Option Observation} {m' : Mem} {c' : Code}
    (hc : st.threads[tid]? = some c)
    (hstep : step tid input st.memory c = some (o, m', c')) :
    advance input (Action.Thread tid) st =
      some (o.map Event.Memory, ⟨m', replace_thread tid c' st.threads⟩) := by
  simp [advance, hc, hstep]

theorem release_view {input : Nat → Nat} {i : Instance} {st : State} {e : Option Event}
    {st' : State} (h : advance input (Action.Release i) st = some (e, st')) :
    arrived i st.threads ≠ [] ∧ unknown i st.threads = [] ∧
    e = some (Event.Sync i (arrived i st.threads)) ∧
    st' = ⟨st.memory, release i st.threads⟩ := by
  simp only [advance] at h
  cases ha : arrived i st.threads with
  | nil => simp [ha] at h
  | cons t group =>
      cases hu : unknown i st.threads with
      | cons u us => simp [ha, hu] at h
      | nil =>
          simp only [ha, hu, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp

theorem release_build {input : Nat → Nat} {i : Instance} {st : State}
    (harrived : arrived i st.threads ≠ []) (hunknown : unknown i st.threads = []) :
    advance input (Action.Release i) st =
      some (some (Event.Sync i (arrived i st.threads)),
        ⟨st.memory, release i st.threads⟩) := by
  simp only [advance, hunknown]
  cases ha : arrived i st.threads with
  | nil => exact absurd ha harrived
  | cons t group => rfl

/-! Selecting threads. -/

theorem select_spec {p : Code → Bool} {codes : List Code} {tid : Nat} :
    tid ∈ select p codes ↔ ∃ c, codes[tid]? = some c ∧ p c = true := by
  simp only [select, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨_, hp⟩
    cases hc : codes[tid]? with
    | none => simp [hc] at hp
    | some c => exact ⟨c, rfl, by simpa [hc] using hp⟩
  · rintro ⟨c, hc, hp⟩
    refine ⟨?_, by simp [hc, hp]⟩
    obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp hc
    exact h

theorem select_nil {p : Code → Bool} {codes : List Code} :
    select p codes = [] ↔ ∀ (tid : Nat) c, codes[tid]? = some c → p c = false := by
  constructor
  · intro hnil tid c hc
    cases hp : p c with
    | false => rfl
    | true =>
        have hin : tid ∈ select p codes := select_spec.mpr ⟨c, hc, hp⟩
        rw [hnil] at hin
        cases hin
  · intro hnone
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro tid hin
    obtain ⟨c, hc, hp⟩ := select_spec.mp hin
    rw [hnone tid c hc] at hp
    cases hp

theorem select_ext {p q : Code → Bool} {codes codes' : List Code}
    (hlength : codes.length = codes'.length)
    (hext : ∀ (tid : Nat) c c', codes[tid]? = some c → codes'[tid]? = some c' → p c = q c') :
    select p codes = select q codes' := by
  unfold select
  rw [← hlength]
  apply List.filter_congr
  intro tid htid
  have hlt : tid < codes.length := List.mem_range.mp htid
  have hlt' : tid < codes'.length := hlength ▸ hlt
  have h1 : codes[tid]? = some codes[tid] := List.getElem?_eq_getElem hlt
  have h2 : codes'[tid]? = some codes'[tid] := List.getElem?_eq_getElem hlt'
  rw [h1, h2]
  exact hext tid _ _ h1 h2

theorem select_nodup (p : Code → Bool) (codes : List Code) : (select p codes).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

theorem nth_error_Some_lt {α : Type} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) : i < l.length := by
  obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp h
  exact h

theorem select_bound {p : Code → Bool} {codes : List Code} {tid : Nat}
    (hin : tid ∈ select p codes) : tid < codes.length := by
  simp only [select, List.mem_filter, List.mem_range] at hin
  exact hin.1

/-! Waiting and reaching. -/

theorem waits_at_true {i : Instance} {c : Code} :
    waits_at i c = true ↔ ∃ value fn, at_collective c = some (i, value, fn) := by
  unfold waits_at
  cases hat : at_collective c with
  | none => simp
  | some r =>
      obtain ⟨i', value, fn⟩ := r
      simp only [instance_eqb_true, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro rfl; exact ⟨value, fn, rfl, rfl, rfl⟩
      · rintro ⟨_, _, h, _⟩; exact h.symm

theorem waits_at_reaches {i : Instance} {c : Code} (h : waits_at i c = true) :
    may_reach i c = true := by
  obtain ⟨value, fn, h⟩ := waits_at_true.mp h
  obtain ⟨s, v⟩ := i
  exact at_collective_reach c h

theorem unknown_nil_waits {i : Instance} {codes : List Code} {tid : Nat} {c : Code}
    (hnil : unknown i codes = []) (hc : codes[tid]? = some c)
    (hreach : may_reach i c = true) : waits_at i c = true := by
  have := select_nil.mp hnil tid c hc
  simpa [hreach] using this

/-- A thread outside the group of an enabled release cannot reach it. -/
theorem enabled_release_excludes {i : Instance} {codes : List Code} {tid : Nat} {c : Code}
    (hnil : unknown i codes = []) (hc : codes[tid]? = some c)
    (hwait : waits_at i c = false) : may_reach i c = false := by
  cases hreach : may_reach i c with
  | false => rfl
  | true => rw [unknown_nil_waits hnil hc hreach] at hwait; cases hwait

theorem step_not_waiting (i : Instance) {c : Code} {tid : Nat} {input : Nat → Nat}
    {m : Mem} {e : Option Observation} {m' : Mem} {c' : Code}
    (hstep : step tid input m c = some (e, m', c')) : waits_at i c = false := by
  unfold waits_at
  cases hat : at_collective c with
  | none => rfl
  | some r => rw [at_collective_blocks c tid input m hat] at hstep; cases hstep

theorem step_may_reach (i : Instance) {c : Code} {tid : Nat} {input : Nat → Nat}
    {m : Mem} {e : Option Observation} {m' : Mem} {c' : Code}
    (h : step tid input m c = some (e, m', c')) :
    may_reach i c' = true → may_reach i c = true :=
  step_reach c i.1 i.2 h

theorem release_one_other {i : Instance} (values : List (Nat × List Nat)) (tid : Nat)
    {c : Code} (h : waits_at i c = false) : release_one i values tid c = c := by
  unfold release_one
  unfold waits_at at h
  cases hat : at_collective c with
  | none => rfl
  | some r =>
      obtain ⟨i', value, fn⟩ := r
      simp only [hat] at h
      simp [h]

theorem release_one_waiting {i : Instance} (values : List (Nat × List Nat)) (tid : Nat)
    {c : Code} {value : List Nat} {fn : List (Nat × List Nat) → Nat → Nat}
    (h : at_collective c = some (i, value, fn)) :
    release_one i values tid c = resume c (fn values tid) := by
  simp [release_one, h, instance_eqb]

theorem release_one_may_reach {i : Instance} (values : List (Nat × List Nat)) (tid : Nat)
    (j : Instance) {c : Code} (h : may_reach j (release_one i values tid c) = true) :
    may_reach j c = true := by
  unfold release_one at h
  cases hat : at_collective c with
  | none => simpa [hat] using h
  | some r =>
      obtain ⟨i', value, fn⟩ := r
      simp only [hat] at h
      cases hi : instance_eqb i i' with
      | false => simpa [hi] using h
      | true =>
          simp only [hi, if_true] at h
          exact resume_reach c _ j.1 j.2 hat h

theorem release_from_nth (i : Instance) (values : List (Nat × List Nat))
    (codes : List Code) (k tid : Nat) :
    (release_from i values k codes)[tid]? =
      (codes[tid]?).map (release_one i values (k + tid)) := by
  induction codes generalizing k tid with
  | nil => simp [release_from]
  | cons c codes ih =>
      cases tid with
      | zero => simp [release_from]
      | succ tid =>
          simp only [release_from, List.getElem?_cons_succ, ih]
          have : k + 1 + tid = k + (tid + 1) := by omega
          rw [this]

theorem release_nth (i : Instance) (codes : List Code) (tid : Nat) :
    (release i codes)[tid]? =
      (codes[tid]?).map (release_one i (supplied i codes) tid) := by
  simp [release, release_from_nth]

theorem release_from_length (i : Instance) (values : List (Nat × List Nat))
    (codes : List Code) (k : Nat) :
    (release_from i values k codes).length = codes.length := by
  induction codes generalizing k with
  | nil => rfl
  | cons c codes ih => simp [release_from, ih]

theorem release_length (i : Instance) (codes : List Code) :
    (release i codes).length = codes.length :=
  release_from_length i _ codes 0

end WarpDRF
