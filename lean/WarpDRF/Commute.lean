import WarpDRF.Order

/-
`src/Warp/Commute.v`. Independent steps commute: a release and a thread
step, two releases of different instances, and two thread steps whose
accesses do not conflict.
-/

namespace WarpDRF

open Mode Code

/-- Two states are interchangeable when every thread has the same code and
memory holds the same values. -/
def state_equiv (input : Nat → Nat) (s t : State) : Prop :=
  s.threads = t.threads ∧
  ∀ address, load input s.memory address = load input t.memory address

theorem state_equiv_refl (input : Nat → Nat) (s : State) : state_equiv input s s :=
  ⟨rfl, fun _ => rfl⟩

theorem state_equiv_trans {input : Nat → Nat} {s t u : State}
    (h1 : state_equiv input s t) (h2 : state_equiv input t u) : state_equiv input s u :=
  ⟨h1.1.trans h2.1, fun a => (h1.2 a).trans (h2.2 a)⟩

theorem finished_equiv {input : Nat → Nat} {s t : State}
    (h : state_equiv input s t) (hdone : finished s) : finished t := by
  unfold finished at *
  rw [← h.1]
  exact hdone

theorem advance_equiv {input : Nat → Nat} {a : Action} {s t : State} {e : Option Event}
    {s' : State} (heq : state_equiv input s t)
    (hstep : advance input a s = some (e, s')) :
    ∃ t', advance input a t = some (e, t') ∧ state_equiv input s' t' := by
  obtain ⟨m, codes⟩ := s
  obtain ⟨n, codes'⟩ := t
  obtain ⟨hcodes, hmem⟩ := heq
  have hcodes' : codes = codes' := hcodes
  subst hcodes'
  cases a with
  | Thread tid =>
      obtain ⟨c, o, m', c', hc, hthread, rfl, rfl⟩ := thread_view hstep
      obtain ⟨n', hother, hmem'⟩ := step_equiv hmem hthread
      exact ⟨⟨n', replace_thread tid c' codes⟩,
        thread_build (st := ⟨n, codes⟩) hc hother, rfl, hmem'⟩
  | Release i =>
      obtain ⟨harrived, hunknown, rfl, rfl⟩ := release_view hstep
      exact ⟨⟨n, release i codes⟩,
        release_build (st := ⟨n, codes⟩) harrived hunknown, rfl, hmem⟩

theorem execution_equiv {input : Nat → Nat} {s : State} {trace : List Event} {last : State}
    (hexec : execution input s trace last) :
    ∀ t, state_equiv input s t →
      ∃ final, execution input t trace final ∧ state_equiv input last final := by
  induction hexec with
  | execution_refl s => intro t heq; exact ⟨t, execution.execution_refl t, heq⟩
  | execution_step a s e s' trace last hstep _ ih =>
      intro t heq
      obtain ⟨t', hstep', heq'⟩ := advance_equiv heq hstep
      obtain ⟨final, hrun, hfinal⟩ := ih t' heq'
      exact ⟨final, execution.execution_step a t e t' trace final hstep' hrun, hfinal⟩

theorem select_replace {p : Code → Bool} {codes : List Code} {tid : Nat} {c c' : Code}
    (hc : codes[tid]? = some c) (hp : p c' = p c) :
    select p (replace_thread tid c' codes) = select p codes := by
  apply select_ext (replace_thread_length codes tid c')
  intro i d d' hd hd'
  by_cases hi : i = tid
  · subst hi
    rw [replace_thread_same codes c' (nth_error_Some_lt hc)] at hd
    rw [hc] at hd'
    cases hd
    cases hd'
    exact hp
  · rw [replace_thread_other codes c' hi] at hd
    rw [hd] at hd'
    cases hd'
    rfl

theorem select_release {p : Code → Bool} {i : Instance} {codes : List Code}
    (h : ∀ (tid : Nat) c, codes[tid]? = some c →
      p (release_one i (supplied i codes) tid c) = p c) :
    select p (release i codes) = select p codes := by
  apply select_ext (release_length i codes)
  intro tid c c' hc hc'
  rw [release_nth, hc'] at hc
  simp only [Option.map_some, Option.some.injEq] at hc
  subst hc
  exact h tid c' hc'

theorem flat_map_ext_in {α β : Type} (f g : α → List β) (l : List α)
    (h : ∀ a, a ∈ l → f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.flatMap_cons]
      rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem supply_other {i : Instance} {tid : Nat} {c : Code} (h : waits_at i c = false) :
    supply i tid c = [] := by
  unfold supply
  unfold waits_at at h
  cases hat : at_collective c with
  | none => rfl
  | some r =>
      obtain ⟨i', value, fn⟩ := r
      simp only [hat] at h
      simp [h]

theorem supplied_ext {i : Instance} {codes codes' : List Code}
    (hlength : codes.length = codes'.length)
    (hext : ∀ (tid : Nat) c c', codes[tid]? = some c → codes'[tid]? = some c' →
      supply i tid c = supply i tid c') :
    supplied i codes = supplied i codes' := by
  unfold supplied
  rw [← hlength]
  apply flat_map_ext_in
  intro tid htid
  have hlt : tid < codes.length := List.mem_range.mp htid
  have hlt' : tid < codes'.length := hlength ▸ hlt
  have h1 : codes[tid]? = some codes[tid] := List.getElem?_eq_getElem hlt
  have h2 : codes'[tid]? = some codes'[tid] := List.getElem?_eq_getElem hlt'
  rw [h1, h2]
  exact hext tid _ _ h1 h2

theorem supplied_release {i j : Instance} {codes : List Code}
    (h : ∀ (tid : Nat) c, codes[tid]? = some c →
      supply j tid (release_one i (supplied i codes) tid c) = supply j tid c) :
    supplied j (release i codes) = supplied j codes := by
  apply supplied_ext (release_length i codes)
  intro tid c c' hc hc'
  rw [release_nth, hc'] at hc
  simp only [Option.map_some, Option.some.injEq] at hc
  subst hc
  exact h tid c' hc'

theorem release_one_commute {i j : Instance} (vi vj : List (Nat × List Nat)) (tid : Nat)
    (c : Code) (hneq : i ≠ j) :
    release_one j vj tid (release_one i vi tid c) =
    release_one i vi tid (release_one j vj tid c) := by
  cases hat : at_collective c with
  | none =>
      have hfixed : ∀ x vx, release_one x vx tid c = c := by
        intro x vx
        simp [release_one, hat]
      rw [hfixed i vi, hfixed j vj, hfixed i vi]
  | some r =>
      obtain ⟨i0, value, fn⟩ := r
      have hfixed : ∀ x vx r, release_one x vx tid (resume c r) = resume c r := by
        intro x vx r
        simp [release_one, resume_not_waiting c r hat]
      have hother : ∀ x vx, x ≠ i0 → release_one x vx tid c = c := by
        intro x vx hx
        apply release_one_other
        simp [waits_at, hat, instance_eqb, hx]
      by_cases hi : i0 = i
      · subst hi
        rw [release_one_waiting vi tid hat, hfixed, hother j vj (fun e => hneq e.symm),
          release_one_waiting vi tid hat]
      · by_cases hj : i0 = j
        · subst hj
          rw [hother i vi (fun e => hi e.symm), release_one_waiting vj tid hat, hfixed]
        · rw [hother i vi (fun e => hi e.symm), hother j vj (fun e => hj e.symm),
            hother i vi (fun e => hi e.symm)]

/-- A release and a thread step commute. The stepping thread is not waiting
at the instance, and an enabled release leaves no thread outside its group
that may still reach it; steps never make it reachable again. The values the
group supplied do not change, so neither do the results. -/
theorem thread_release_diamond {input : Nat → Nat} {i : Instance} {st : State}
    {sync : Option Event} {sr : State} {tid : Nat} {e : Option Event} {stt : State}
    (hrelease : advance input (Action.Release i) st = some (sync, sr))
    (hthread : advance input (Action.Thread tid) st = some (e, stt)) :
    ∃ last,
      advance input (Action.Thread tid) sr = some (e, last) ∧
      advance input (Action.Release i) stt = some (sync, last) ∧
      (∀ o group, e = some (Event.Memory o) → sync = some (Event.Sync i group) →
        o.access.av_owner ∉ group) := by
  obtain ⟨m, codes⟩ := st
  obtain ⟨harrived, hunknown, rfl, rfl⟩ := release_view hrelease
  obtain ⟨c, o, m', c', hc, hstep, rfl, rfl⟩ := thread_view hthread
  dsimp only at harrived hunknown hc hstep
  have hwait : waits_at i c = false := step_not_waiting i hstep
  have hfar : may_reach i c = false := enabled_release_excludes hunknown hc hwait
  have hfar' : may_reach i c' = false := by
    cases hr : may_reach i c' with
    | false => rfl
    | true => rw [step_may_reach i hstep hr] at hfar; cases hfar
  have hwait' : waits_at i c' = false := by
    cases hw : waits_at i c' with
    | false => rfl
    | true => rw [waits_at_reaches hw] at hfar'; cases hfar'
  have hlt : tid < codes.length := nth_error_Some_lt hc
  have harrived' : arrived i (replace_thread tid c' codes) = arrived i codes :=
    select_replace hc (by rw [hwait, hwait'])
  have hunknown' : unknown i (replace_thread tid c' codes) = unknown i codes :=
    select_replace hc (by simp [hfar, hfar'])
  have hsupplied : supplied i (replace_thread tid c' codes) = supplied i codes := by
    apply supplied_ext (replace_thread_length codes tid c')
    intro t d d' hd hd'
    by_cases ht : t = tid
    · subst ht
      rw [replace_thread_same codes c' hlt] at hd
      rw [hc] at hd'
      cases hd
      cases hd'
      rw [supply_other hwait, supply_other hwait']
    · rw [replace_thread_other codes c' ht] at hd
      rw [hd] at hd'
      cases hd'
      rfl
  have hcodes : release i (replace_thread tid c' codes) =
      replace_thread tid c' (release i codes) := by
    apply List.ext_getElem?
    intro t
    rw [release_nth, hsupplied]
    by_cases ht : t = tid
    · subst ht
      rw [replace_thread_same codes c' hlt,
        replace_thread_same (release i codes) c' (by rw [release_length]; exact hlt)]
      simp [release_one_other _ _ hwait']
    · rw [replace_thread_other codes c' ht, replace_thread_other (release i codes) c' ht,
        release_nth]
  refine ⟨⟨m', replace_thread tid c' (release i codes)⟩, ?_, ?_, ?_⟩
  · apply thread_build (st := ⟨m, release i codes⟩) (c := c)
    · show (release i codes)[tid]? = some c
      rw [release_nth, hc]
      simp [release_one_other _ _ hwait]
    · exact hstep
  · rw [release_build (st := ⟨m', replace_thread tid c' codes⟩)
      (by dsimp only; rw [harrived']; exact harrived)
      (by dsimp only; rw [hunknown']; exact hunknown)]
    simp only [harrived', hcodes]
  · intro obs group hobs hgroup hin
    cases hgroup
    cases o with
    | none => cases hobs
    | some obs' =>
        cases hobs
        obtain ⟨_, _, howner, _⟩ := step_replay c hstep
        rw [howner _ rfl] at hin
        obtain ⟨d, hd, hw⟩ := select_spec.mp hin
        rw [hc] at hd
        cases hd
        rw [hwait] at hw
        cases hw

/-- Releases of different instances commute: no thread waits at both, a
thread waiting at one cannot also be unknown for the other, and neither
release changes the values the other group supplies. -/
theorem release_release_diamond {input : Nat → Nat} {i j : Instance} {st : State}
    {e : Option Event} {st1 : State} {f : Option Event} {st2 : State}
    (hneq : i ≠ j)
    (hfirst : advance input (Action.Release i) st = some (e, st1))
    (hsecond : advance input (Action.Release j) st = some (f, st2)) :
    ∃ last,
      advance input (Action.Release j) st1 = some (f, last) ∧
      advance input (Action.Release i) st2 = some (e, last) ∧
      (∀ g g', e = some (Event.Sync i g) → f = some (Event.Sync j g') →
        ∀ t, t ∈ g → t ∈ g' → False) := by
  obtain ⟨m, codes⟩ := st
  obtain ⟨harrived, hunknown, rfl, rfl⟩ := release_view hfirst
  obtain ⟨harrived', hunknown', rfl, rfl⟩ := release_view hsecond
  dsimp only at harrived hunknown harrived' hunknown'
  have hkeep : ∀ (x y : Instance) (vx : List (Nat × List Nat)), x ≠ y →
      unknown y codes = [] →
      ∀ (tid : Nat) (c : Code), codes[tid]? = some c →
      waits_at y (release_one x vx tid c) = waits_at y c ∧
      may_reach y (release_one x vx tid c) = may_reach y c ∧
      supply y tid (release_one x vx tid c) = supply y tid c := by
    intro x y vx hxy hunk tid c hc
    cases hx : waits_at x c with
    | false =>
        rw [release_one_other vx tid hx]
        exact ⟨rfl, rfl, rfl⟩
    | true =>
        obtain ⟨value, fn, hat⟩ := waits_at_true.mp hx
        have hy : waits_at y c = false := by
          have hyx : ¬ y = x := fun e => hxy e.symm
          simp [waits_at, hat, instance_eqb, hyx]
        have hfar : may_reach y c = false := enabled_release_excludes hunk hc hy
        have hfar' : may_reach y (release_one x vx tid c) = false := by
          cases hr : may_reach y (release_one x vx tid c) with
          | false => rfl
          | true => rw [release_one_may_reach vx tid y hr] at hfar; cases hfar
        have hy' : waits_at y (release_one x vx tid c) = false := by
          rw [release_one_waiting vx tid hat]
          simp [waits_at, resume_not_waiting c _ hat]
        rw [hy, hfar, hfar', hy', supply_other hy, supply_other hy']
        exact ⟨rfl, rfl, rfl⟩
  have hsame : ∀ (x y : Instance), x ≠ y → unknown y codes = [] →
      arrived y (release x codes) = arrived y codes ∧
      unknown y (release x codes) = unknown y codes ∧
      supplied y (release x codes) = supplied y codes := by
    intro x y hxy hunk
    refine ⟨?_, ?_, ?_⟩
    · exact select_release (fun tid c hc => (hkeep x y _ hxy hunk tid c hc).1)
    · apply select_release
      intro tid c hc
      obtain ⟨hw, hr, _⟩ := hkeep x y (supplied x codes) hxy hunk tid c hc
      simp only [hw, hr]
    · exact supplied_release (fun tid c hc => (hkeep x y _ hxy hunk tid c hc).2.2)
  obtain ⟨ha1, hu1, hs1⟩ := hsame i j hneq hunknown'
  obtain ⟨ha2, hu2, hs2⟩ := hsame j i (fun e => hneq e.symm) hunknown
  have hcodes : release i (release j codes) = release j (release i codes) := by
    apply List.ext_getElem?
    intro tid
    simp only [release_nth, hs1, hs2]
    cases hc : codes[tid]? with
    | none => rfl
    | some c =>
        simp only [Option.map_some]
        rw [release_one_commute _ _ tid c hneq]
  refine ⟨⟨m, release j (release i codes)⟩, ?_, ?_, ?_⟩
  · rw [release_build (st := ⟨m, release i codes⟩)
      (by dsimp only; rw [ha1]; exact harrived')
      (by dsimp only; rw [hu1]; exact hunknown')]
    simp only [ha1]
  · rw [release_build (st := ⟨m, release j codes⟩)
      (by dsimp only; rw [ha2]; exact harrived)
      (by dsimp only; rw [hu2]; exact hunknown)]
    simp only [ha2, hcodes]
  · intro g g' hg hg' t hin hin'
    cases hg
    cases hg'
    obtain ⟨c, hc, hw⟩ := select_spec.mp hin
    obtain ⟨c', hc', hw'⟩ := select_spec.mp hin'
    rw [hc] at hc'
    cases hc'
    obtain ⟨v1, f1, hk⟩ := waits_at_true.mp hw
    obtain ⟨v2, f2, hk'⟩ := waits_at_true.mp hw'
    rw [hk] at hk'
    simp only [Option.some.injEq, Prod.mk.injEq] at hk'
    exact hneq hk'.1

def enabled (input : Nat → Nat) (a : Action) (s : State) : Prop :=
  ∃ e s', advance input a s = some (e, s')

theorem thread_enabled_after_thread {input : Nat → Nat} {t u : Nat} {s : State}
    {e : Option Event} {s' : State} (hneq : t ≠ u)
    (hstep : advance input (Action.Thread t) s = some (e, s'))
    (hen : enabled input (Action.Thread u) s) : enabled input (Action.Thread u) s' := by
  obtain ⟨m, codes⟩ := s
  obtain ⟨f, other, hother⟩ := hen
  obtain ⟨c, o, m1, c', hc, hthread, rfl, rfl⟩ := thread_view hstep
  obtain ⟨d, o', m2, d', hd, hthread', _⟩ := thread_view hother
  dsimp only at hc hthread hd hthread'
  obtain ⟨ev, mem, next, hnext⟩ := step_enabled_memory d m1 hthread'
  refine ⟨_, _, thread_build (st := ⟨m1, replace_thread t c' codes⟩) (c := d) ?_ hnext⟩
  show (replace_thread t c' codes)[u]? = some d
  rw [replace_thread_other codes c' (fun e => hneq e.symm)]
  exact hd

theorem enabled_after_distinct {input : Nat → Nat} {a b : Action} {s : State}
    {e : Option Event} {s' : State} (hneq : a ≠ b) (ha : enabled input a s)
    (hb : advance input b s = some (e, s')) : enabled input a s' := by
  cases a with
  | Thread t =>
      cases b with
      | Thread u =>
          exact thread_enabled_after_thread (fun h => hneq (by rw [h])) hb ha
      | Release y =>
          obtain ⟨f, st, ht⟩ := ha
          obtain ⟨last, h, _⟩ := thread_release_diamond hb ht
          exact ⟨f, last, h⟩
  | Release x =>
      cases b with
      | Thread u =>
          obtain ⟨f, sr, hr⟩ := ha
          obtain ⟨last, _, h, _⟩ := thread_release_diamond hr hb
          exact ⟨f, last, h⟩
      | Release y =>
          obtain ⟨f, sr, hr⟩ := ha
          have hyx : y ≠ x := fun h => hneq (by rw [h])
          obtain ⟨last, h, _⟩ := release_release_diamond hyx hb hr
          exact ⟨f, last, h⟩

theorem finished_not_enabled {input : Nat → Nat} {s : State} {a : Action}
    (hdone : finished s) : ¬ enabled input a s := by
  rintro ⟨e, s', hstep⟩
  obtain ⟨m, codes⟩ := s
  cases a with
  | Thread tid =>
      obtain ⟨c, o, m', c', hc, hthread, _⟩ := thread_view hstep
      have hin : c ∈ codes := List.mem_of_getElem? hc
      rcases hdone c hin with rfl | rfl <;> simp [step] at hthread
  | Release x =>
      obtain ⟨harrived, _⟩ := release_view hstep
      apply harrived
      apply select_nil.mpr
      intro tid c hc
      have hin : c ∈ codes := List.mem_of_getElem? hc
      rcases hdone c hin with rfl | rfl <;> rfl

theorem thread_event_owner {input : Nat → Nat} {tid : Nat} {s : State} {e : Option Event}
    {s' : State} (h : advance input (Action.Thread tid) s = some (e, s')) :
    e = none ∨ ∃ o, e = some (Event.Memory o) ∧ o.access.av_owner = tid := by
  obtain ⟨c, o, m', c', _, hstep, rfl, _⟩ := thread_view h
  obtain ⟨_, _, howner, _⟩ := step_replay c hstep
  cases o with
  | none => exact Or.inl rfl
  | some o => exact Or.inr ⟨o, rfl, howner o rfl⟩

theorem thread_steps_swap {input : Nat → Nat} {t u : Nat} {s : State} {e : Option Event}
    {s1 : State} {f : Option Event} {s2 : State} (hneq : t ≠ u)
    (hfirst : advance input (Action.Thread t) s = some (e, s1))
    (hsecond : advance input (Action.Thread u) s1 = some (f, s2))
    (hsafe : ∀ x y, e = some (Event.Memory x) → f = some (Event.Memory y) →
      ¬ Conflict x.access y.access) :
    ∃ s1' s2',
      advance input (Action.Thread u) s = some (f, s1') ∧
      advance input (Action.Thread t) s1' = some (e, s2') ∧ state_equiv input s2 s2' := by
  obtain ⟨m, codes⟩ := s
  obtain ⟨c, o, m1, c', hc, hstep, rfl, rfl⟩ := thread_view hfirst
  obtain ⟨d, o', m2, d', hd, hstep', rfl, rfl⟩ := thread_view hsecond
  dsimp only at hc hstep hd hstep'
  rw [replace_thread_other codes c' (fun e => hneq e.symm)] at hd
  obtain ⟨n1, n2, hu, ht, hmem⟩ := steps_swap hneq hstep hstep'
    (fun x y hx hy => hsafe x y (by rw [hx]; rfl) (by rw [hy]; rfl))
  refine ⟨⟨n1, replace_thread u d' codes⟩,
    ⟨n2, replace_thread t c' (replace_thread u d' codes)⟩, ?_, ?_, ?_⟩
  · exact thread_build (st := ⟨m, codes⟩) hd hu
  · apply thread_build (st := ⟨n1, replace_thread u d' codes⟩) (c := c) _ ht
    show (replace_thread u d' codes)[t]? = some c
    rw [replace_thread_other codes d' hneq]
    exact hc
  · exact ⟨replace_threads_commute codes c' d' hneq, fun address => (hmem address).symm⟩

theorem steps_swap_actions {input : Nat → Nat} {a b : Action} {s : State}
    {e : Option Event} {s1 : State} {f : Option Event} {s2 : State} (trace : List Event)
    (hneq : a ≠ b)
    (ha : advance input a s = some (e, s1))
    (hb : advance input b s1 = some (f, s2)) (henabled : enabled input b s)
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    ∃ s1' s2',
      advance input b s = some (f, s1') ∧
      advance input a s1' = some (e, s2') ∧ state_equiv input s2 s2' ∧
      reorders (emit_event e (emit_event f trace)) (emit_event f (emit_event e trace)) := by
  cases a with
  | Thread t =>
      cases b with
      | Thread u =>
          have htu : t ≠ u := fun h => hneq (by rw [h])
          have hnc : ∀ x y, e = some (Event.Memory x) → f = some (Event.Memory y) →
              ¬ Conflict x.access y.access := by
            intro x y hx hy hconflict
            subst hx hy
            exact adjacent_conflict_not_drf
              (trace := Event.Memory x :: Event.Memory y :: trace) (i := 0)
              rfl rfl hconflict hdrf
          obtain ⟨s1', s2', hu, ht, heq⟩ := thread_steps_swap htu ha hb hnc
          refine ⟨s1', s2', hu, ht, heq, ?_⟩
          rcases thread_event_owner ha with rfl | ⟨x, rfl, hx⟩
          · exact reorders.reorders_refl _
          · rcases thread_event_owner hb with rfl | ⟨y, rfl, hy⟩
            · exact reorders.reorders_refl _
            · refine reorders.reorders_swap [] _ _ trace ⟨?_, ?_⟩
              · intro w hw hw'
                have hw1 : x.access.av_owner = w := hw
                have hw2 : y.access.av_owner = w := hw'
                exact htu (hx.symm.trans (hw1.trans (hw2.symm.trans hy)))
              · exact hnc x y rfl rfl
      | Release y =>
          obtain ⟨sync, sr, hsync⟩ := henabled
          obtain ⟨last, ht, hr, houtside⟩ := thread_release_diamond hsync ha
          rw [hb] at hr
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          refine ⟨sr, s2, hsync, ht, state_equiv_refl input s2, ?_⟩
          obtain ⟨_, _, rfl, _⟩ := release_view hsync
          rcases thread_event_owner ha with rfl | ⟨o, rfl, ho⟩
          · exact reorders.reorders_refl _
          · refine reorders.reorders_swap [] _ _ trace ⟨?_, trivial⟩
            intro w hw hw'
            have hw1 : o.access.av_owner = w := hw
            have hw2 : w ∈ arrived y s.threads := hw'.2
            subst hw1
            exact houtside o _ rfl rfl hw2
  | Release x =>
      cases b with
      | Thread u =>
          obtain ⟨ev, st, hthread⟩ := henabled
          obtain ⟨last, ht, hr, houtside⟩ := thread_release_diamond ha hthread
          rw [hb] at ht
          simp only [Option.some.injEq, Prod.mk.injEq] at ht
          obtain ⟨rfl, rfl⟩ := ht
          refine ⟨st, s2, hthread, hr, state_equiv_refl input s2, ?_⟩
          obtain ⟨_, _, rfl, _⟩ := release_view ha
          rcases thread_event_owner hthread with rfl | ⟨o, rfl, ho⟩
          · exact reorders.reorders_refl _
          · refine reorders.reorders_swap [] _ _ trace ⟨?_, trivial⟩
            intro w hw hw'
            have hw1 : w ∈ arrived x s.threads := hw.2
            have hw2 : o.access.av_owner = w := hw'
            subst hw2
            exact houtside o _ rfl rfl hw1
      | Release y =>
          have hxy : x ≠ y := fun h => hneq (by rw [h])
          obtain ⟨g, sy, hy⟩ := henabled
          obtain ⟨last, h1, h2, hdisjoint⟩ := release_release_diamond hxy ha hy
          rw [hb] at h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          refine ⟨sy, s2, hy, h2, state_equiv_refl input s2, ?_⟩
          obtain ⟨_, _, rfl, _⟩ := release_view ha
          obtain ⟨_, _, rfl, _⟩ := release_view hy
          refine reorders.reorders_swap [] _ _ trace ⟨?_, hxy⟩
          intro w hw hw'
          exact hdisjoint _ _ rfl rfl w hw.2 hw'.2

end WarpDRF
