import WarpDRF.Delayed

/-
Every execution of a kernel, by enumeration. No Rocq counterpart.

The agreement theorems say nothing about a kernel whose reference run has a
race. When no execution of a kernel has more than a given number of steps,
a statement about all of them is one evaluation: `explore` lists the
executions and `halts` checks that none is longer. Used by the tests to
show that a result does not occur.
-/

namespace WarpDRF

open Code

/-- The executions of a machine with states `S` and actions `A`. -/
inductive steps {S A : Type} (adv : A → S → Option (Option Event × S)) :
    S → List Event → S → Prop where
  | steps_refl : ∀ s, steps adv s [] s
  | steps_step : ∀ a s e s' trace last,
      adv a s = some (e, s') →
      steps adv s' trace last →
      steps adv s (emit_event e trace) last

/-- The executions of at most `fuel` steps, over the actions of `cands`. -/
def explore {S A : Type} (adv : A → S → Option (Option Event × S)) (cands : S → List A) :
    Nat → S → List (List Event × S)
  | 0, s => [([], s)]
  | fuel + 1, s =>
      ([], s) :: (cands s).flatMap (fun a =>
        match adv a s with
        | some (e, s') => (explore adv cands fuel s').map (fun r => (emit_event e r.1, r.2))
        | none => [])

/-- No execution over the actions of `cands` has more than `fuel` steps. -/
def halts {S A : Type} (adv : A → S → Option (Option Event × S)) (cands : S → List A) :
    Nat → S → Bool
  | 0, s => (cands s).all (fun a => (adv a s).isNone)
  | fuel + 1, s =>
      (cands s).all (fun a =>
        match adv a s with
        | some (_, s') => halts adv cands fuel s'
        | none => true)

/-- When `cands` has every enabled action, `explore` has every execution. -/
theorem explore_complete {S A : Type} {adv : A → S → Option (Option Event × S)}
    {cands : S → List A} (hc : ∀ a s r, adv a s = some r → a ∈ cands s) :
    ∀ (fuel : Nat) {s : S} {trace : List Event} {last : S},
    halts adv cands fuel s = true → steps adv s trace last →
    (trace, last) ∈ explore adv cands fuel s := by
  intro fuel
  induction fuel with
  | zero =>
      intro s trace last hb h
      cases h with
      | steps_refl => simp [explore]
      | steps_step a _ e s' rest _ hstep _ =>
          simp only [halts, List.all_eq_true] at hb
          have := hb a (hc a s _ hstep)
          simp [hstep] at this
  | succ fuel ih =>
      intro s trace last hb h
      cases h with
      | steps_refl => simp [explore]
      | steps_step a _ e s' rest _ hstep hrest =>
          have ha := hc a s _ hstep
          simp only [halts, List.all_eq_true] at hb
          have hb' := hb a ha
          simp only [hstep] at hb'
          simp only [explore]
          refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a, ha, ?_⟩)
          simp only [hstep]
          exact List.mem_map.mpr ⟨(rest, last), ih hb' hrest, rfl⟩

/-! The two machines of one warp. -/

/-- The actions that can be enabled: a step of each thread, and a release at
each instance where a thread waits. -/
def candidates (codes : List Code) : List Action :=
  (List.range codes.length).map Action.Thread ++
    (waiting_instances codes).map Action.Release

theorem arrived_waiting {i : Instance} {codes : List Code} {t : Nat}
    (h : t ∈ arrived i codes) : i ∈ waiting_instances codes := by
  simp only [arrived, select, List.mem_filter, List.mem_range] at h
  obtain ⟨_, hw⟩ := h
  cases hc : codes[t]? with
  | none => simp [hc] at hw
  | some c =>
      simp only [hc, waits_at] at hw
      cases hat : at_collective c with
      | none => simp [hat] at hw
      | some r =>
          obtain ⟨i', v, fn⟩ := r
          simp only [hat] at hw
          have heq := instance_eqb_true.mp hw
          subst heq
          refine List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, ?_⟩
          simp [hat]

theorem thread_candidate {codes : List Code} {tid : Nat} {c : Code}
    (h : codes[tid]? = some c) : Action.Thread tid ∈ candidates codes := by
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp h
  exact List.mem_append_left _ (List.mem_map.mpr ⟨tid, List.mem_range.mpr hlt, rfl⟩)

theorem release_candidate {codes : List Code} {i : Instance} {t : Nat} {group : List Nat}
    (h : arrived i codes = t :: group) : Action.Release i ∈ candidates codes :=
  List.mem_append_right _
    (List.mem_map.mpr ⟨i, arrived_waiting (t := t) (by simp [h]), rfl⟩)

theorem advance_candidate {input : Nat → Nat} (a : Action) (s : State)
    (r : Option Event × State) (h : advance input a s = some r) :
    a ∈ candidates s.threads := by
  cases a with
  | Thread tid =>
      simp only [advance] at h
      cases hc : s.threads[tid]? with
      | none => simp [hc] at h
      | some c => exact thread_candidate hc
  | Release i =>
      simp only [advance] at h
      cases ha : arrived i s.threads with
      | nil => simp [ha] at h
      | cons t group => exact release_candidate ha

theorem dadvance_candidate {input : Nat → Nat} (a : Action) (d : DState)
    (r : Option Event × DState) (h : dadvance input a d = some r) :
    a ∈ candidates d.dcodes := by
  cases a with
  | Thread tid =>
      simp only [dadvance] at h
      cases hc : d.dcodes[tid]? with
      | none => simp [hc] at h
      | some c => exact thread_candidate hc
  | Release i =>
      simp only [dadvance] at h
      cases ha : arrived i d.dcodes with
      | nil => simp [ha] at h
      | cons t group => exact release_candidate ha

theorem execution_steps {input : Nat → Nat} {s : State} {trace : List Event} {last : State}
    (h : execution input s trace last) : steps (advance input) s trace last := by
  induction h with
  | execution_refl s => exact steps.steps_refl s
  | execution_step a s e s' trace last hstep _ ih =>
      exact steps.steps_step a s e s' trace last hstep ih

theorem dexecution_steps {input : Nat → Nat} {d : DState} {trace : List Event}
    {last : DState} (h : dexecution input d trace last) :
    steps (dadvance input) d trace last := by
  induction h with
  | dexecution_refl d => exact steps.steps_refl d
  | dexecution_step a d e d' trace last hstep _ ih =>
      exact steps.steps_step a d e d' trace last hstep ih

/-- `p` holds of the trace of every completed execution with stores visible
at once; none has more than `fuel` steps. -/
def every_completed (fuel : Nat) (input : Nat → Nat) (programs : List Code)
    (p : List Event → Bool) : Bool :=
  halts (advance input) (fun s => candidates s.threads) fuel (initial programs) &&
    (explore (advance input) (fun s => candidates s.threads) fuel (initial programs)).all
      (fun r => !finishedb r.2 || p r.1)

theorem every_completed_sound {fuel : Nat} {input : Nat → Nat} {programs : List Code}
    {p : List Event → Bool} (h : every_completed fuel input programs p = true)
    {trace : List Event} {last : State}
    (hexec : execution input (initial programs) trace last) (hdone : finished last) :
    p trace = true := by
  simp only [every_completed, Bool.and_eq_true, List.all_eq_true] at h
  have hin := explore_complete (fun a s r => advance_candidate a s r) fuel h.1
    (execution_steps hexec)
  have := h.2 _ hin
  simpa [finishedb_spec.mpr hdone] using this

/-- The same for stores that stay pending (`Delayed`). -/
def every_delayed_completed (fuel : Nat) (input : Nat → Nat) (programs : List Code)
    (p : List Event → Bool) : Bool :=
  halts (dadvance input) (fun d => candidates d.dcodes) fuel (dinitial programs) &&
    (explore (dadvance input) (fun d => candidates d.dcodes) fuel (dinitial programs)).all
      (fun r => !finishedb ⟨Mem.empty, r.2.dcodes⟩ || p r.1)

theorem every_delayed_completed_sound {fuel : Nat} {input : Nat → Nat}
    {programs : List Code} {p : List Event → Bool}
    (h : every_delayed_completed fuel input programs p = true)
    {trace : List Event} {last : State}
    (hdone : delayed_completed input programs trace last) : p trace = true := by
  obtain ⟨d, hexec, rfl, hfin⟩ := hdone
  simp only [every_delayed_completed, Bool.and_eq_true, List.all_eq_true] at h
  have hin := explore_complete (fun a s r => dadvance_candidate a s r) fuel h.1
    (dexecution_steps hexec)
  have := h.2 _ hin
  have hb : finishedb ⟨Mem.empty, d.dcodes⟩ = true := finishedb_spec.mpr hfin
  simpa [hb] using this

end WarpDRF
