import WarpDRF.Agree

/-
`src/Warp/Blocks.v`. In a well-sited kernel an instance is one dynamic
block: it forms at most one group, and no thread arrives after its release.
A loop body is run again in each iteration, so the invariant is stated on
running code: the rest of each iteration names a site at most once, and the
code after a part names none of the sites that part may still run.
-/

namespace WarpDRF

open NExp BExp Mode Code

theorem nodup_app_disjoint {α : Type} {l1 l2 : List α} {a : α}
    (h : (l1 ++ l2).Nodup) (h1 : a ∈ l1) : a ∉ l2 := by
  induction l1 with
  | nil => cases h1
  | cons b l1 ih =>
      rw [List.cons_append, List.nodup_cons] at h
      rcases List.mem_cons.mp h1 with rfl | h1
      · exact fun h2 => h.1 (List.mem_append_right _ h2)
      · exact ih h.2 h1

theorem sites_subst (c : Code) (x : Var) (value : NExp) :
    sites (subst x value c) = sites c := by
  induction c with
  | Read y a body ih => by_cases h : x = y <;> simp [subst, sites, h, ih]
  | Write a b => simp [subst, sites]
  | Seq first rest ih1 ih2 => simp [subst, sites, ih1, ih2]
  | Cond t yes no ih1 ih2 => simp [subst, sites, ih1, ih2]
  | Loop body ih => simp [subst, sites, ih]
  | Iter k rest body ih1 ih2 => simp [subst, sites, ih1, ih2]
  | Break => rfl
  | Continue => rfl
  | Prim n sync full f args y body ih => by_cases h : x = y <;> simp [subst, sites, h, ih]
  | Wait n sync full f vs y body ih => by_cases h : x = y <;> simp [subst, sites, h, ih]
  | Skip => rfl
  | Local y f args body ih => by_cases h : x = y <;> simp [subst, sites, h, ih]
  | Return => rfl
  | Issue _ _ => rfl
  | Commit => rfl
  | Await _ => rfl

theorem static_subst (c : Code) (x : Var) (value : NExp) :
    static (subst x value c) = static c := by
  induction c with
  | Read y a body ih => by_cases h : x = y <;> simp [subst, static, h, ih]
  | Write a b => simp [subst, static]
  | Seq first rest ih1 ih2 => simp [subst, static, ih1, ih2]
  | Cond t yes no ih1 ih2 => simp [subst, static, ih1, ih2]
  | Loop body ih => simp [subst, static, ih]
  | Iter k rest body ih1 ih2 => simp [subst, static]
  | Break => rfl
  | Continue => rfl
  | Prim n sync full f args y body ih => by_cases h : x = y <;> simp [subst, static, h, ih]
  | Wait n sync full f vs y body ih => simp [subst, static]
  | Skip => rfl
  | Local y f args body ih => by_cases h : x = y <;> simp [subst, static, h, ih]
  | Return => rfl
  | Issue _ _ => rfl
  | Commit => rfl
  | Await _ => rfl

theorem reach_sites : ∀ (c : Code) {s : Site} {w : List Nat},
    reach c s w = true → s ∈ sites c := by
  intro c
  induction c with
  | Read y a body ih =>
      intro s w h
      simp only [reach] at h
      simp only [sites]
      exact ih h
  | Write a b => intro s w h; simp [reach] at h
  | Seq first rest ih1 ih2 =>
      intro s w h
      simp only [reach, Bool.or_eq_true] at h
      simp only [sites, List.mem_append]
      rcases h with h | h
      · exact Or.inl (ih1 h)
      · exact Or.inr (ih2 h)
  | Cond t yes no ih1 ih2 =>
      intro s w h
      simp only [reach, Bool.or_eq_true] at h
      simp only [sites, List.mem_append]
      rcases h with h | h
      · exact Or.inl (ih1 h)
      · exact Or.inr (ih2 h)
  | Loop body ih =>
      intro s w h
      cases w with
      | nil => simp [reach] at h
      | cons j w =>
          simp only [reach] at h
          simp only [sites]
          exact ih h
  | Iter k rest body ih1 ih2 =>
      intro s w h
      cases w with
      | nil => simp [reach] at h
      | cons j w =>
          simp only [reach, Bool.or_eq_true, Bool.and_eq_true] at h
          simp only [sites, List.mem_append]
          rcases h with ⟨_, h⟩ | ⟨_, h⟩
          · exact Or.inl (ih1 h)
          · exact Or.inr (ih2 h)
  | Break => intro s w h; simp [reach] at h
  | Continue => intro s w h; simp [reach] at h
  | Prim n sync full f args y body ih =>
      intro s w h
      simp only [reach, Bool.or_eq_true, Bool.and_eq_true] at h
      simp only [sites, List.mem_cons]
      rcases h with ⟨h, _⟩ | h
      · exact Or.inl (site_eqb_true.mp h)
      · exact Or.inr (ih h)
  | Wait n sync full f vs y body ih =>
      intro s w h
      simp only [reach, Bool.or_eq_true, Bool.and_eq_true] at h
      simp only [sites, List.mem_cons]
      rcases h with ⟨h, _⟩ | h
      · exact Or.inl (site_eqb_true.mp h)
      · exact Or.inr (ih h)
  | Skip => intro s w h; simp [reach] at h
  | Local y f args body ih =>
      intro s w h
      simp only [reach] at h
      simp only [sites]
      exact ih h
  | Return => intro s w h; simp [reach] at h
  | Issue _ _ => intro s w h; simp [reach] at h
  | Commit => intro s w h; simp [reach] at h
  | Await _ => intro s w h; simp [reach] at h

theorem step_sites : ∀ (c : Code) {tid : Nat} {input : Nat → Nat} {m : Mem}
    {e : Option Observation} {m' : Mem} {c' : Code},
    step tid input m c = some (e, m', c') → ∀ a, a ∈ sites c' → a ∈ sites c := by
  intro c
  induction c with
  | Read x address body _ =>
      intro tid input m e m' c' h a ha
      simp only [step] at h
      cases hn : n_step tid address with
      | none => simp [hn] at h
      | some v =>
          simp only [hn, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          rw [sites_subst] at ha
          simpa [sites] using ha
  | Write address contents =>
      intro tid input m e m' c' h a ha
      simp only [step] at h
      cases hn : n_step tid address with
      | none => simp [hn] at h
      | some v =>
          cases hv : n_step tid contents with
          | none => simp [hn, hv] at h
          | some v2 =>
              simp only [hn, hv, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, _, rfl⟩ := h
              simp [sites] at ha
  | Seq first rest ih1 _ =>
      intro tid input m e m' c' h a ha
      rcases step_seq_view h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ |
        ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ | ⟨first', hfirst, rfl⟩
      · simp [sites, ha]
      · simp [sites] at ha
      · simp [sites] at ha
      · simp [sites] at ha
      · simp only [sites, List.mem_append] at ha ⊢
        rcases ha with ha | ha
        · exact Or.inl (ih1 hfirst a ha)
        · exact Or.inr ha
  | Cond test yes no _ _ =>
      intro tid input m e m' c' h a ha
      simp only [step] at h
      cases ht : b_step tid test with
      | none => simp [ht] at h
      | some b =>
          simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          simp only [sites, List.mem_append]
          cases b with
          | false => exact Or.inr (by simpa using ha)
          | true => exact Or.inl (by simpa using ha)
  | Loop body _ =>
      intro tid input m e m' c' h a ha
      simp only [step, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      simpa [sites] using ha
  | Iter k rest body ih1 _ =>
      intro tid input m e m' c' h a ha
      rcases step_iter_view h with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
        ⟨rest', hrest, rfl⟩
      · simp only [sites, List.mem_append] at ha ⊢
        exact Or.inr (ha.elim id id)
      · simp [sites] at ha
      · simp [sites] at ha
      · simp only [sites, List.mem_append] at ha ⊢
        rcases ha with ha | ha
        · exact Or.inl (ih1 hrest a ha)
        · exact Or.inr ha
  | Break => intro tid input m e m' c' h; simp [step] at h
  | Continue => intro tid input m e m' c' h; simp [step] at h
  | Prim n sync full fn args x body _ =>
      intro tid input m e m' c' h a ha
      simp only [step] at h
      cases harg : eval_all tid args with
      | none => simp [harg] at h
      | some vs =>
          simp only [harg, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          simpa [sites] using ha
  | Wait n sync full fn w x body _ => intro tid input m e m' c' h; simp [step] at h
  | Skip => intro tid input m e m' c' h; simp [step] at h
  | Local x fn args body _ =>
      intro tid input m e m' c' h a ha
      simp only [step] at h
      cases harg : eval_all tid args with
      | none => simp [harg] at h
      | some vs =>
          simp only [harg, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          rw [sites_subst] at ha
          simpa [sites] using ha
  | Return => intro tid input m e m' c' h; simp [step] at h
  | Issue _ _ => intro tid input m e m' c' h; simp [step] at h
  | Commit => intro tid input m e m' c' h; simp [step] at h
  | Await _ => intro tid input m e m' c' h; simp [step] at h

theorem resume_sites : ∀ (c : Code) (r : Nat)
    {x : Instance × List Nat × (List (Nat × List Nat) → Nat → Nat)},
    at_collective c = some x → ∀ a, a ∈ sites (resume c r) → a ∈ sites c := by
  intro c
  induction c with
  | Seq first rest ih1 _ =>
      intro r x h a ha
      simp only [at_collective] at h
      simp only [resume, sites, List.mem_append] at ha ⊢
      rcases ha with ha | ha
      · exact Or.inl (ih1 r h a ha)
      · exact Or.inr ha
  | Iter k rest body ih1 _ =>
      intro r x h a ha
      simp only [at_collective] at h
      cases hr : at_collective rest with
      | none => simp [hr] at h
      | some y =>
          simp only [resume, sites, List.mem_append] at ha ⊢
          rcases ha with ha | ha
          · exact Or.inl (ih1 r hr a ha)
          · exact Or.inr ha
  | Wait n sync full f vs y body _ =>
      intro r x h a ha
      simp only [resume, sites, sites_subst, List.nil_append] at ha
      simp only [sites, List.mem_cons]
      exact Or.inr ha
  | _ => intro r x h; simp [at_collective] at h

/-- Running code is well sited: the rest of each iteration names a site at
most once, and the code after a part names none of that part's sites. -/
def ws : Code → Prop
  | Code.Seq first rest =>
      ws first ∧ static rest = true ∧ (sites rest).Nodup ∧
      (∀ s, s ∈ sites first → s ∉ sites rest)
  | Iter _ rest body => ws rest ∧ static body = true ∧ (sites body).Nodup
  | Wait n sync full f w x body =>
      static body = true ∧ (sites (Wait n sync full f w x body)).Nodup
  | Read x a body => static (Read x a body) = true ∧ (sites (Read x a body)).Nodup
  | Write a b => static (Write a b) = true ∧ (sites (Write a b)).Nodup
  | Cond t yes no => static (Cond t yes no) = true ∧ (sites (Cond t yes no)).Nodup
  | Loop body => static (Loop body) = true ∧ (sites (Loop body)).Nodup
  | Break => static Break = true ∧ (sites Break).Nodup
  | Continue => static Continue = true ∧ (sites Continue).Nodup
  | Prim n sync full f args x body =>
      static (Prim n sync full f args x body) = true ∧
      (sites (Prim n sync full f args x body)).Nodup
  | Skip => static Skip = true ∧ (sites Skip).Nodup
  | Local x f args body =>
      static (Local x f args body) = true ∧ (sites (Local x f args body)).Nodup
  | Return => static Return = true ∧ (sites Return).Nodup
  | Issue dst src => static (Issue dst src) = true ∧ (sites (Issue dst src)).Nodup
  | Commit => static Commit = true ∧ (sites Commit).Nodup
  | Await n => static (Await n) = true ∧ (sites (Await n)).Nodup

theorem static_ws : ∀ (c : Code), static c = true → (sites c).Nodup → ws c := by
  intro c
  induction c with
  | Seq first rest ih1 _ =>
      intro hs hn
      simp only [static, Bool.and_eq_true] at hs
      simp only [sites] at hn
      simp only [ws]
      exact ⟨ih1 hs.1 (hn.sublist (List.sublist_append_left _ _)), hs.2,
        hn.sublist (List.sublist_append_right _ _), fun s h1 => nodup_app_disjoint hn h1⟩
  | Iter k rest body _ _ => intro hs; simp [static] at hs
  | Wait n sync full f vs y body _ => intro hs; simp [static] at hs
  | _ => intro hs hn; simp only [ws]; exact ⟨hs, hn⟩

theorem step_ws : ∀ (c : Code) {tid : Nat} {input : Nat → Nat} {m : Mem}
    {e : Option Observation} {m' : Mem} {c' : Code},
    step tid input m c = some (e, m', c') → ws c → ws c' := by
  intro c
  induction c with
  | Read x address body _ =>
      intro tid input m e m' c' h hws
      simp only [step] at h
      cases hn : n_step tid address with
      | none => simp [hn] at h
      | some v =>
          simp only [hn, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          simp only [ws, static, sites] at hws
          exact static_ws _ (by rw [static_subst]; exact hws.1)
            (by rw [sites_subst]; exact hws.2)
  | Write address contents =>
      intro tid input m e m' c' h hws
      simp only [step] at h
      cases hn : n_step tid address with
      | none => simp [hn] at h
      | some v =>
          cases hv : n_step tid contents with
          | none => simp [hn, hv] at h
          | some v2 =>
              simp only [hn, hv, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, _, rfl⟩ := h
              simp [ws, static, sites]
  | Seq first rest ih1 _ =>
      intro tid input m e m' c' h hws
      simp only [ws] at hws
      obtain ⟨hws1, hstatic, hnodup, hdisj⟩ := hws
      rcases step_seq_view h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ |
        ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ | ⟨first', hfirst, rfl⟩
      · exact static_ws _ hstatic hnodup
      · simp [ws, static, sites]
      · simp [ws, static, sites]
      · simp [ws, static, sites]
      · simp only [ws]
        exact ⟨ih1 hfirst hws1, hstatic, hnodup,
          fun s hs => hdisj s (step_sites first hfirst s hs)⟩
  | Cond test yes no _ _ =>
      intro tid input m e m' c' h hws
      simp only [step] at h
      cases ht : b_step tid test with
      | none => simp [ht] at h
      | some b =>
          simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          simp only [ws, static, sites, Bool.and_eq_true] at hws
          obtain ⟨⟨hs1, hs2⟩, hn⟩ := hws
          cases b with
          | false =>
              show ws no
              exact static_ws _ hs2 (hn.sublist (List.sublist_append_right _ _))
          | true =>
              show ws yes
              exact static_ws _ hs1 (hn.sublist (List.sublist_append_left _ _))
  | Loop body _ =>
      intro tid input m e m' c' h hws
      simp only [step, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      simp only [ws, static, sites] at hws
      simp only [ws]
      exact ⟨static_ws _ hws.1 hws.2, hws.1, hws.2⟩
  | Iter k rest body ih1 _ =>
      intro tid input m e m' c' h hws
      simp only [ws] at hws
      obtain ⟨hws1, hs, hn⟩ := hws
      rcases step_iter_view h with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
        ⟨rest', hrest, rfl⟩
      · simp only [ws]
        exact ⟨static_ws _ hs hn, hs, hn⟩
      · simp [ws, static, sites]
      · simp [ws, static, sites]
      · simp only [ws]
        exact ⟨ih1 hrest hws1, hs, hn⟩
  | Break => intro tid input m e m' c' h; simp [step] at h
  | Continue => intro tid input m e m' c' h; simp [step] at h
  | Prim n sync full fn args x body _ =>
      intro tid input m e m' c' h hws
      simp only [step] at h
      cases harg : eval_all tid args with
      | none => simp [harg] at h
      | some vs =>
          simp only [harg, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          simp only [ws, static, sites] at hws
          simp only [ws, sites]
          exact hws
  | Wait n sync full fn w x body _ => intro tid input m e m' c' h; simp [step] at h
  | Skip => intro tid input m e m' c' h; simp [step] at h
  | Local x fn args body _ =>
      intro tid input m e m' c' h hws
      simp only [step] at h
      cases harg : eval_all tid args with
      | none => simp [harg] at h
      | some vs =>
          simp only [harg, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          simp only [ws, static, sites] at hws
          exact static_ws _ (by rw [static_subst]; exact hws.1)
            (by rw [sites_subst]; exact hws.2)
  | Return => intro tid input m e m' c' h; simp [step] at h
  | Issue _ _ => intro tid input m e m' c' h; simp [step] at h
  | Commit => intro tid input m e m' c' h; simp [step] at h
  | Await _ => intro tid input m e m' c' h; simp [step] at h

theorem resume_ws : ∀ (c : Code) (r : Nat)
    {x : Instance × List Nat × (List (Nat × List Nat) → Nat → Nat)},
    at_collective c = some x → ws c → ws (resume c r) := by
  intro c
  induction c with
  | Seq first rest ih1 _ =>
      intro r x h hws
      simp only [at_collective] at h
      simp only [ws] at hws
      obtain ⟨hws1, hs, hn, hdisj⟩ := hws
      simp only [resume, ws]
      exact ⟨ih1 r h hws1, hs, hn, fun s hin => hdisj s (resume_sites first r h s hin)⟩
  | Iter k rest body ih1 _ =>
      intro r x h hws
      simp only [at_collective] at h
      cases hr : at_collective rest with
      | none => simp [hr] at h
      | some y =>
          simp only [ws] at hws
          obtain ⟨hws1, hs, hn⟩ := hws
          simp only [resume, ws]
          exact ⟨ih1 r hr hws1, hs, hn⟩
  | Wait n sync full f vs y body _ =>
      intro r x h hws
      simp only [ws, sites, List.nodup_cons] at hws
      obtain ⟨hs, _, hn⟩ := hws
      simp [resume, ws, static, sites, static_subst, sites_subst, hs, hn]
  | _ => intro r x h; simp [at_collective] at h

/-- After a release, the released thread can no longer reach the instance it
left: the rest of the iteration does not name the site again, and the loop
body names it only for later iterations. -/
theorem resume_unreachable : ∀ (c : Code) (r : Nat) {s : Site} {w : List Nat}
    {value : List Nat} {fn : List (Nat × List Nat) → Nat → Nat},
    ws c → at_collective c = some ((s, w), value, fn) →
    reach (resume c r) s w = false := by
  intro c
  induction c with
  | Seq first rest ih1 _ =>
      intro r s w value fn hws h
      simp only [at_collective] at h
      simp only [ws] at hws
      obtain ⟨hws1, _, _, hdisj⟩ := hws
      simp only [resume, reach, ih1 r hws1 h, Bool.false_or]
      cases hr : reach rest s w with
      | false => rfl
      | true =>
          exact absurd (reach_sites rest hr)
            (hdisj s (reach_sites first (at_collective_reach first h)))
  | Iter k rest body ih1 _ =>
      intro r s w value fn hws h
      simp only [at_collective] at h
      cases hr : at_collective rest with
      | none => simp [hr] at h
      | some y =>
          obtain ⟨⟨s1, v1⟩, w1, f1⟩ := y
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
          simp only [ws] at hws
          simp [resume, reach, ih1 r hws.1 hr]
  | Wait n sync full f vs y body _ =>
      intro r s w value fn hws h
      simp only [at_collective, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
      simp only [ws, sites, List.nodup_cons] at hws
      obtain ⟨_, hnotin, _⟩ := hws
      simp only [resume, reach, reach_subst, Bool.false_or]
      cases hr : reach body ⟨n, sync, full⟩ [] with
      | false => rfl
      | true => exact absurd (reach_sites body hr) hnotin
  | _ => intro r s w value fn hws h; simp [at_collective] at h

theorem in_replace_thread : ∀ (codes : List Code) (tid : Nat) (c d : Code),
    d ∈ replace_thread tid c codes → d = c ∨ d ∈ codes := by
  intro codes
  induction codes with
  | nil => intro tid c d h; simp [replace_thread] at h
  | cons x codes ih =>
      intro tid c d h
      cases tid with
      | zero =>
          simp only [replace_thread, List.set_cons_zero, List.mem_cons] at h
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
      | succ tid =>
          simp only [replace_thread, List.set_cons_succ, List.mem_cons] at h
          rcases h with h | h
          · exact Or.inr (by simp [h])
          · rcases ih tid c d h with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_cons_of_mem _ h)

theorem advance_ws {input : Nat → Nat} {a : Action} {st : State} {e : Option Event}
    {st' : State} (hstep : advance input a st = some (e, st'))
    (hws : ∀ c ∈ st.threads, ws c) : ∀ c ∈ st'.threads, ws c := by
  cases a with
  | Thread tid =>
      obtain ⟨c, o, m', c', hc, hthread, _, rfl⟩ := thread_view hstep
      intro d hin
      rcases in_replace_thread _ _ _ _ hin with rfl | hin
      · exact step_ws c hthread (hws c (List.mem_of_getElem? hc))
      · exact hws d hin
  | Release i =>
      obtain ⟨_, _, _, rfl⟩ := release_view hstep
      intro d hin
      have hin' : d ∈ release i st.threads := hin
      obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp hin'
      rw [release_nth] at ht
      cases hc : st.threads[t]? with
      | none => simp [hc] at ht
      | some c =>
          simp only [hc, Option.map_some, Option.some.injEq] at ht
          subst ht
          have hcin := List.mem_of_getElem? hc
          cases hw : waits_at i c with
          | false =>
              rw [release_one_other _ _ hw]
              exact hws c hcin
          | true =>
              obtain ⟨value, fn, hat⟩ := waits_at_true.mp hw
              rw [release_one_waiting _ _ hat]
              exact resume_ws c _ hat (hws c hcin)

/-- When no thread may reach an instance, no later step releases it. -/
theorem unreachable_instance_never_released {input : Nat → Nat} {st : State}
    {trace : List Event} {last : State} (i : Instance)
    (hexec : execution input st trace last) :
    (∀ c ∈ st.threads, may_reach i c = false) → groups_at i trace = [] := by
  induction hexec with
  | execution_refl st => intro _; rfl
  | execution_step a st e st' trace last hstep _ ih =>
      intro hfar
      have hfar' : ∀ c ∈ st'.threads, may_reach i c = false := by
        cases a with
        | Thread tid =>
            obtain ⟨c, o, m', c', hc, hthread, _, rfl⟩ := thread_view hstep
            intro d hin
            rcases in_replace_thread _ _ _ _ hin with rfl | hin
            · cases hr : may_reach i d with
              | false => rfl
              | true =>
                  have hback := step_may_reach i hthread hr
                  rw [hfar c (List.mem_of_getElem? hc)] at hback
                  cases hback
            · exact hfar d hin
        | Release j =>
            obtain ⟨_, _, _, rfl⟩ := release_view hstep
            intro d hin
            have hin' : d ∈ release j st.threads := hin
            obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp hin'
            rw [release_nth] at ht
            cases hc : st.threads[t]? with
            | none => simp [hc] at ht
            | some c =>
                simp only [hc, Option.map_some, Option.some.injEq] at ht
                subst ht
                cases hr : may_reach i (release_one j (supplied j st.threads) t c) with
                | false => rfl
                | true =>
                    have hback := release_one_may_reach _ _ i hr
                    rw [hfar c (List.mem_of_getElem? hc)] at hback
                    cases hback
      have ih' := ih hfar'
      cases a with
      | Thread tid =>
          obtain ⟨_, o, _, _, _, _, rfl, _⟩ := thread_view hstep
          cases o <;> simpa [emit_event, groups_at] using ih'
      | Release j =>
          obtain ⟨harrived, _, rfl, _⟩ := release_view hstep
          simp only [emit_event, groups_at]
          cases hij : instance_eqb i j with
          | false => simpa using ih'
          | true =>
              exfalso
              obtain rfl : j = i := (instance_eqb_true.mp hij).symm
              cases ha : arrived j st.threads with
              | nil => exact harrived ha
              | cons t rest =>
                  have hin : t ∈ arrived j st.threads := by rw [ha]; simp
                  obtain ⟨c, hc, hw⟩ := select_spec.mp hin
                  have hreach := waits_at_reaches hw
                  rw [hfar c (List.mem_of_getElem? hc)] at hreach
                  cases hreach

/-- Each instance forms at most one group. After a release, the group's
threads have moved past the instance, and every other thread could not
reach it, so no thread can arrive later. -/
theorem instance_released_once {input : Nat → Nat} {st : State} {trace : List Event}
    {last : State} (hexec : execution input st trace last) :
    (∀ c ∈ st.threads, ws c) → ∀ i, (groups_at i trace).length ≤ 1 := by
  induction hexec with
  | execution_refl st => intro _ i; simp [groups_at]
  | execution_step a st e st' trace last hstep hexec ih =>
      intro hws i
      have hws' := advance_ws hstep hws
      cases a with
      | Thread tid =>
          obtain ⟨_, o, _, _, _, _, rfl, _⟩ := thread_view hstep
          cases o <;> simpa [emit_event, groups_at] using ih hws' i
      | Release j =>
          obtain ⟨harrived, hunknown, rfl, hst'⟩ := release_view hstep
          simp only [emit_event, groups_at]
          cases hij : instance_eqb i j with
          | false => simpa using ih hws' i
          | true =>
              have hji : j = i := (instance_eqb_true.mp hij).symm
              have hfar : ∀ c ∈ st'.threads, may_reach i c = false := by
                rw [hst', hji]
                intro d hin
                have hin' : d ∈ release i st.threads := hin
                obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp hin'
                rw [release_nth] at ht
                cases hc : st.threads[t]? with
                | none => simp [hc] at ht
                | some c =>
                    simp only [hc, Option.map_some, Option.some.injEq] at ht
                    subst ht
                    rw [hji] at hunknown
                    cases hw : waits_at i c with
                    | true =>
                        obtain ⟨value, fn, hat⟩ := waits_at_true.mp hw
                        rw [release_one_waiting _ _ hat]
                        exact resume_unreachable c _ (hws c (List.mem_of_getElem? hc)) hat
                    | false =>
                        rw [release_one_other _ _ hw]
                        exact enabled_release_excludes hunknown hc hw
              rw [unreachable_instance_never_released i hexec hfar]
              simp

theorem well_sited_groups_unique {input : Nat → Nat} {programs : List Code}
    {trace : List Event} {last : State} (hwell : well_sited programs)
    (hexec : execution input (initial programs) trace last) (i : Instance) :
    (groups_at i trace).length ≤ 1 :=
  instance_released_once hexec
    (fun c hc => static_ws c (hwell c hc).1 (hwell c hc).2) i

theorem reference_groups_unique {fuel : Nat} {input : Nat → Nat} {programs : List Code}
    {trace : List Event} {last : State}
    (hrun : run fuel input programs = some (trace, last)) (i : Instance) :
    (groups_at i trace).length ≤ 1 := by
  obtain ⟨hwell, hexec, _⟩ := run_sound hrun
  exact well_sited_groups_unique hwell hexec i

end WarpDRF
