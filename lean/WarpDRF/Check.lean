import WarpDRF.Agree

/-
Computable checks for the examples in `Spec` and `Tests`. The Rocq
development proves its examples with `vm_compute` and by hand; here each
example evaluates a decidable statement in the kernel (`decide +kernel`,
which adds no axiom) and a lemma of this file turns the result into the
statement of the example.

`conflictb`, `conflict_free` and `conflict_free_drf` come from
`src/Warp/Tests.v`. The rest has no counterpart there: `drf_check` decides
memory DRF of a concrete trace through a computed happens-before, where the
Rocq proofs build each chain by hand; `final_code` and `summary` make the
result of a run comparable, since code holds functions and has no decidable
equality.
-/

namespace WarpDRF

open Mode Code

/-! Options. -/

theorem option_map_some {α β : Type} {o : Option α} {f : α → β} {b : β}
    (h : o.map f = some b) : ∃ a, o = some a ∧ f a = b := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, by simpa using h⟩

theorem eq_none_of_isSome {α : Type} {o : Option α} (h : o.isSome = false) : o = none := by
  cases o with
  | none => rfl
  | some a => simp at h

/-! A sufficient check for memory DRF: no two accesses conflict. -/

def is_write (a : AccessVal) : Bool :=
  match a.av_mode with
  | m_write => true
  | m_read => false

def conflictb (a b : AccessVal) : Bool :=
  !(a.av_owner == b.av_owner) && a.av_index == b.av_index && (is_write a || is_write b)

theorem conflictb_complete {a b : AccessVal} (h : Conflict a b) : conflictb a b = true := by
  cases h with
  | conflict_l hown hidx hmode => simp [conflictb, is_write, hown, hidx, hmode]
  | conflict_r hown hidx hmode => simp [conflictb, is_write, hown, hidx, hmode]

def conflict_free (trace : List Event) : Bool :=
  (memory_events trace).all (fun e =>
    (memory_events trace).all (fun f => !conflictb e.access f.access))

theorem memory_event_in {trace : List Event} {o : Observation}
    (h : Event.Memory o ∈ trace) : o ∈ memory_events trace := by
  induction trace with
  | nil => cases h
  | cons first rest ih =>
      cases first with
      | Memory f =>
          simp only [memory_events, List.mem_cons] at h ⊢
          rcases h with h | h
          · exact Or.inl (Event.Memory.inj h)
          · exact Or.inr (ih h)
      | Sync i g =>
          simp only [memory_events, List.mem_cons] at h ⊢
          rcases h with h | h
          · cases h
          · exact ih h
      | Link actors =>
          simp only [memory_events, List.mem_cons] at h ⊢
          rcases h with h | h
          · cases h
          · exact ih h

theorem conflict_free_drf {trace : List Event} (hfree : conflict_free trace = true) :
    MemDRF trace := by
  intro i j e f he hf hconflict
  exfalso
  have hc := conflictb_complete hconflict
  have he' := memory_event_in (List.mem_of_getElem? he)
  have hf' := memory_event_in (List.mem_of_getElem? hf)
  simp only [conflict_free, List.all_eq_true] at hfree
  have := hfree e he' f hf'
  simp [hc] at this

/-! A check for memory DRF that computes happens-before. -/

def involvesb (e : Event) (t : Nat) : Bool :=
  match e with
  | Event.Memory o => o.access.av_owner == t
  | Event.Sync i group => site_sync i.1 && group.contains t
  | Event.Link actors => actors.contains t

theorem involvesb_sound {e : Event} {t : Nat} (h : involvesb e t = true) : involves e t := by
  cases e with
  | Memory o => simpa [involvesb, involves] using h
  | Sync i group => simpa [involvesb, involves] using h
  | Link actors => simpa [involvesb, involves] using h

/-- The threads an event may belong to. -/
def event_threads : Event → List Nat
  | Event.Memory o => [o.access.av_owner]
  | Event.Sync _ group => group
  | Event.Link actors => actors

def hb_stepb (trace : List Event) (i j : Nat) : Bool :=
  decide (i < j) &&
  match trace[i]?, trace[j]? with
  | some e, some f => (event_threads e).any (fun t => involvesb e t && involvesb f t)
  | _, _ => false

theorem hb_stepb_sound {trace : List Event} {i j : Nat} (h : hb_stepb trace i j = true) :
    hb_step trace i j := by
  unfold hb_stepb at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlt, h⟩ := h
  cases he : trace[i]? with
  | none => simp [he] at h
  | some e =>
      cases hf : trace[j]? with
      | none => simp [he, hf] at h
      | some f =>
          simp only [he, hf, List.any_eq_true, Bool.and_eq_true] at h
          obtain ⟨t, _, het, hft⟩ := h
          exact ⟨hlt, e, f, t, he, hf, involvesb_sound het, involvesb_sound hft⟩

/-- The events below `n` that happen after event `i`, found left to right:
event `n` is one of them when `i`, or an event already found, steps to it. -/
def hb_from (trace : List Event) (i : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 =>
      if hb_stepb trace i n || (hb_from trace i n).any (fun k => hb_stepb trace k n) then
        n :: hb_from trace i n
      else hb_from trace i n

theorem hb_from_sound {trace : List Event} {i : Nat} : ∀ (n : Nat) {k : Nat},
    k ∈ hb_from trace i n → hb trace i k := by
  intro n
  induction n with
  | zero => intro k hk; simp [hb_from] at hk
  | succ n ih =>
      intro k hk
      simp only [hb_from] at hk
      split at hk
      · rename_i hcond
        simp only [List.mem_cons] at hk
        rcases hk with hk | hk
        · rw [hk]
          simp only [Bool.or_eq_true, List.any_eq_true] at hcond
          rcases hcond with hstep | ⟨m, hm, hstep⟩
          · exact Relation.TransGen.single (hb_stepb_sound hstep)
          · exact Relation.TransGen.tail (ih hm) (hb_stepb_sound hstep)
        · exact ih hk
      · exact ih hk

def hbb (trace : List Event) (i j : Nat) : Bool := (hb_from trace i (j + 1)).contains j

theorem hbb_sound {trace : List Event} {i j : Nat} (h : hbb trace i j = true) :
    hb trace i j :=
  hb_from_sound (j + 1) (by simpa [hbb] using h)

/-- Every pair of conflicting accesses is ordered one way or the other. -/
def drf_check (trace : List Event) : Bool :=
  (List.range trace.length).all fun i =>
    (List.range trace.length).all fun j =>
      match trace[i]?, trace[j]? with
      | some (Event.Memory e), some (Event.Memory f) =>
          !conflictb e.access f.access || hbb trace i j || hbb trace j i
      | _, _ => true

theorem drf_check_sound {trace : List Event} (h : drf_check trace = true) : MemDRF trace := by
  intro i j e f he hf hconflict
  have hi : i < trace.length := nth_error_Some_lt he
  have hj : j < trace.length := nth_error_Some_lt hf
  simp only [drf_check, List.all_eq_true, List.mem_range] at h
  have := h i hi j hj
  simp only [he, hf, conflictb_complete hconflict, Bool.not_true, Bool.false_or,
    Bool.or_eq_true] at this
  rcases this with h1 | h1
  · exact Or.inl (hbb_sound h1)
  · exact Or.inr (hbb_sound h1)

/-! The result of a run, in a form with decidable equality. -/

/-- The code of a thread that is done: `true` for `Skip`, `false` for
`Return`. -/
def final_code : Code → Option Bool
  | Skip => some true
  | Return => some false
  | _ => none

def of_final : Bool → Code
  | true => Skip
  | false => Return

theorem final_code_spec {c : Code} {b : Bool} (h : final_code c = some b) :
    c = of_final b := by
  cases c <;> simp [final_code] at h <;> subst h <;> rfl

theorem final_codes_spec : ∀ {codes : List Code} {bs : List Bool},
    codes.map final_code = bs.map some → codes = bs.map of_final := by
  intro codes
  induction codes with
  | nil =>
      intro bs h
      cases bs with
      | nil => rfl
      | cons b bs => simp at h
  | cons c codes ih =>
      intro bs h
      cases bs with
      | nil => simp at h
      | cons b bs =>
          simp only [List.map_cons, List.cons.injEq] at h ⊢
          exact ⟨final_code_spec h.1, ih h.2⟩

/-- The memory of a state and, for each thread, how it ended. -/
def summary (st : State) : Mem × List (Option Bool) :=
  (st.memory, st.threads.map final_code)

theorem state_of_summary {st : State} {m : Mem} {bs : List Bool}
    (h : summary st = (m, bs.map some)) : st = ⟨m, bs.map of_final⟩ := by
  obtain ⟨memory, threads⟩ := st
  simp only [summary, Prod.mk.injEq] at h
  rw [h.1, final_codes_spec h.2]

/-- A run whose trace and summary are known ends in a known state. -/
theorem result_final {o : Option (List Event × State)} {trace : List Event} {m : Mem}
    {bs : List Bool}
    (h : o.map (fun r => (r.1, summary r.2)) = some (trace, m, bs.map some)) :
    o = some (trace, ⟨m, bs.map of_final⟩) := by
  obtain ⟨⟨t, st⟩, rfl, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq] at hr
  rw [hr.1, state_of_summary hr.2]

/-- A reference run with a known trace that completes. -/
theorem run_reference {fuel : Nat} {input : Nat → Nat} {programs : List Code}
    {trace : List Event}
    (h : (run fuel input programs).map (fun r => (r.1, finishedb r.2)) = some (trace, true)) :
    ∃ last, run fuel input programs = some (trace, last) ∧ finished last := by
  obtain ⟨⟨t, last⟩, hrun, hr⟩ := option_map_some h
  simp only [Prod.mk.injEq] at hr
  exact ⟨last, by rw [hrun, hr.1], finishedb_spec.mp hr.2⟩

end WarpDRF
