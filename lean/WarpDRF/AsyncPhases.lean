import WarpDRF.Phases

/-
From footprints to the condition of the theorem, with asynchronous copies.
No Rocq counterpart.

In a trace with copies (`Async`), a copy is an agent: the thread that issues
it leaves a link with the agent, the agent reads the source and writes the
destination, and the wait that covers the copy leaves a link with the agent
again. The copy is in flight between the two links.

`async_conforms` states, on a trace, the rule a checker applies to a kernel
with copies:

 - a copy is declared: in every block phase from its issue to its wait, and
   in every warp phase, the footprint of the issuing thread has the
   destination as stored to and the source as accessed, and no cluster
   barrier falls in between;
 - while the copy is in flight its thread does not touch the destination,
   and does not store to the source;
 - no copy reads a cell that a copy writes (sources are global memory,
   destinations shared memory).

`async_phase_drf`: with complete participation and footprints that meet
Condition 1, such a trace is memory DRF. This is the hypothesis of
`async_agreement`.
-/

namespace WarpDRF

open NExp BExp Mode Code

structure async_conforms (g : Geometry) (F : Footprint) (trace : List Event) : Prop where
  /-- An access of a thread is inside the footprint of its phases. -/
  plain : ∀ (i : Nat) (o : Observation), trace[i]? = some (Event.Memory o) →
    o.access.av_owner < g.threads →
    (o.access.av_mode = m_write →
      F.wr (phase g Level.cluster o.access.av_owner (trace.take i))
        (phase g Level.block o.access.av_owner (trace.take i))
        (phase g Level.warp o.access.av_owner (trace.take i))
        o.access.av_owner o.access.av_index) ∧
    F.acc (phase g Level.cluster o.access.av_owner (trace.take i))
      (phase g Level.block o.access.av_owner (trace.take i))
      (phase g Level.warp o.access.av_owner (trace.take i))
      o.access.av_owner o.access.av_index
  /-- An access of a copy lies between the issue (at `I`) and the wait (at
  `W`) of a thread `t` that declares it and keeps away from it. -/
  copy : ∀ (m : Nat) (o : Observation), trace[m]? = some (Event.Memory o) →
    g.threads ≤ o.access.av_owner →
    ∃ (t I W : Nat) (actors : List Nat), t < g.threads ∧ I < m ∧ m < W ∧
      trace[I]? = some (Event.Link [t, o.access.av_owner]) ∧
      trace[W]? = some (Event.Link actors) ∧ t ∈ actors ∧ o.access.av_owner ∈ actors ∧
      (o.access.av_mode = m_write →
        o.access.av_owner = agent g.threads t o.access.av_index) ∧
      phase g Level.cluster t (trace.take W) = phase g Level.cluster t (trace.take I) ∧
      (∀ bp wp, phase g Level.block t (trace.take I) ≤ bp →
        bp ≤ phase g Level.block t (trace.take W) →
        (o.access.av_mode = m_write →
          F.wr (phase g Level.cluster t (trace.take I)) bp wp t o.access.av_index) ∧
        F.acc (phase g Level.cluster t (trace.take I)) bp wp t o.access.av_index) ∧
      (∀ (x : Nat) (o' : Observation), I < x → x < W → trace[x]? = some (Event.Memory o') →
        o'.access.av_owner = t → o'.access.av_index = o.access.av_index →
        o'.access.av_mode = m_read ∧ o.access.av_mode = m_read)
  /-- No copy reads a cell that a copy writes. -/
  kinds : ∀ (m m' : Nat) (o o' : Observation), trace[m]? = some (Event.Memory o) →
    trace[m']? = some (Event.Memory o') →
    g.threads ≤ o.access.av_owner → g.threads ≤ o'.access.av_owner →
    o.access.av_mode = m_write → o'.access.av_mode = m_read →
    o.access.av_index ≠ o'.access.av_index

/-- Two stretches of the trace, of threads `t` and `u`: from `I` to `W` and
from `I'` to `W'`. If the footprints separate them, by the block phase
inside a block and by the cluster phase otherwise, one ends before the other
begins. -/
theorem extent_order {g : Geometry} {c : Code} {trace : List Event}
    (hpart : ScopedParticipation g.threads g.scope c trace) {t u I W I' W' : Nat}
    {xI xW yI yW : Event}
    (hI : trace[I]? = some xI) (hW : trace[W]? = some xW)
    (hI' : trace[I']? = some yI) (hW' : trace[W']? = some yW)
    (hxI : involves xI t) (hxW : involves xW t) (hyI : involves yI u) (hyW : involves yW u)
    (ht : t < g.threads) (hu : u < g.threads) (hIW : I ≤ W) (hIW' : I' ≤ W')
    (hct : phase g Level.cluster t (trace.take W) = phase g Level.cluster t (trace.take I))
    (hcu : phase g Level.cluster u (trace.take W') = phase g Level.cluster u (trace.take I'))
    (hsep_block : g.block t = g.block u →
      phase g Level.cluster t (trace.take I) = phase g Level.cluster u (trace.take I') →
      ∀ bp bp', phase g Level.block t (trace.take I) ≤ bp →
        bp ≤ phase g Level.block t (trace.take W) →
        phase g Level.block u (trace.take I') ≤ bp' →
        bp' ≤ phase g Level.block u (trace.take W') → bp ≠ bp')
    (hsep_grid : g.block t ≠ g.block u →
      g.cluster t = g.cluster u ∧
        phase g Level.cluster t (trace.take I) ≠ phase g Level.cluster u (trace.take I')) :
    hb trace W I' ∨ hb trace W' I := by
  -- the two stretches are in different cluster phases
  have by_cluster : g.cluster t = g.cluster u →
      phase g Level.cluster t (trace.take I) ≠ phase g Level.cluster u (trace.take I') →
      hb trace W I' ∨ hb trace W' I := by
    intro hcl hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left
      rw [← hct] at hlt
      exact hb_by_phase hpart (l := Level.cluster) hW hI' hxW hyI ht hu hcl hlt
    · right
      rw [← hcu] at hgt
      exact hb_by_phase hpart (l := Level.cluster) hW' hI hyW hxI hu ht hcl.symm hgt
  by_cases hblock : g.block t = g.block u
  · by_cases hcp : phase g Level.cluster t (trace.take I) =
        phase g Level.cluster u (trace.take I')
    · have hsep := hsep_block hblock hcp
      have m1 := phase_mono g Level.block t trace hIW
      have m2 := phase_mono g Level.block u trace hIW'
      by_cases hlt : phase g Level.block t (trace.take W) <
          phase g Level.block u (trace.take I')
      · left
        exact hb_by_phase hpart (l := Level.block) hW hI' hxW hyI ht hu hblock hlt
      · by_cases hgt : phase g Level.block u (trace.take W') <
            phase g Level.block t (trace.take I)
        · right
          exact hb_by_phase hpart (l := Level.block) hW' hI hyW hxI hu ht hblock.symm hgt
        · -- the two ranges of block phases meet
          exfalso
          by_cases hc : phase g Level.block t (trace.take I) ≤
              phase g Level.block u (trace.take I')
          · exact hsep (phase g Level.block u (trace.take I'))
              (phase g Level.block u (trace.take I')) hc (by omega) (Nat.le_refl _) m2 rfl
          · exact hsep (phase g Level.block t (trace.take I))
              (phase g Level.block t (trace.take I)) (Nat.le_refl _) m1 (by omega) (by omega)
              rfl
    · exact by_cluster (g.block_cluster hblock) hcp
  · obtain ⟨hcl, hne⟩ := hsep_grid hblock
    exact by_cluster hcl hne

/-- What `async_conforms` gives for one access of a copy, with the two
happens-before facts that tie the access to its links. -/
theorem copy_extent {g : Geometry} {F : Footprint} {trace : List Event}
    (hconf : async_conforms g F trace) {m : Nat} {o : Observation}
    (hm : trace[m]? = some (Event.Memory o)) (hown : g.threads ≤ o.access.av_owner) :
    ∃ t I W actors, t < g.threads ∧ I < m ∧ m < W ∧
      trace[I]? = some (Event.Link [t, o.access.av_owner]) ∧
      trace[W]? = some (Event.Link actors) ∧ t ∈ actors ∧
      hb trace I m ∧ hb trace m W ∧
      (o.access.av_mode = m_write →
        o.access.av_owner = agent g.threads t o.access.av_index) ∧
      phase g Level.cluster t (trace.take W) = phase g Level.cluster t (trace.take I) ∧
      (∀ bp wp, phase g Level.block t (trace.take I) ≤ bp →
        bp ≤ phase g Level.block t (trace.take W) →
        (o.access.av_mode = m_write →
          F.wr (phase g Level.cluster t (trace.take I)) bp wp t o.access.av_index) ∧
        F.acc (phase g Level.cluster t (trace.take I)) bp wp t o.access.av_index) ∧
      (∀ x o', I < x → x < W → trace[x]? = some (Event.Memory o') →
        o'.access.av_owner = t → o'.access.av_index = o.access.av_index →
        o'.access.av_mode = m_read ∧ o.access.av_mode = m_read) := by
  obtain ⟨t, I, W, actors, ht, hIm, hmW, hI, hW, htin, hain, hagent, hc, hdecl, haway⟩ :=
    hconf.copy m o hm hown
  refine ⟨t, I, W, actors, ht, hIm, hmW, hI, hW, htin, ?_, ?_, hagent, hc, hdecl, haway⟩
  · exact Relation.TransGen.single
      ⟨hIm, _, _, o.access.av_owner, hI, hm, by simp [involves], rfl⟩
  · exact Relation.TransGen.single ⟨hmW, _, _, o.access.av_owner, hm, hW, rfl, hain⟩

/-- A trace with copies that follows the rule, with complete participation
and footprints that meet Condition 1, is memory DRF. -/
theorem async_phase_drf {g : Geometry} {c : Code} {F : Footprint} {trace : List Event}
    (hpart : ScopedParticipation g.threads g.scope c trace)
    (hconf : async_conforms g F trace) (hrace : race_free g F) (hgrid : grid_free g F) :
    MemDRF trace := by
  -- an access of a copy and a conflicting access of a thread
  have copy_plain : ∀ (m j : Nat) (o o' : Observation),
      trace[m]? = some (Event.Memory o) → trace[j]? = some (Event.Memory o') →
      g.threads ≤ o.access.av_owner → o'.access.av_owner < g.threads →
      o.access.av_index = o'.access.av_index →
      (o.access.av_mode = m_write ∨ o'.access.av_mode = m_write) →
      hb trace m j ∨ hb trace j m := by
    intro m j o o' hm hj hown hown' hindex hwrite
    obtain ⟨t, I, W, actors, ht, hIm, hmW, hI, hW, htin, hbIm, hbmW, _, hc, hdecl, haway⟩ :=
      copy_extent hconf hm hown
    obtain ⟨hpw, hpa⟩ := hconf.plain j o' hj hown'
    have hpa' : F.acc (phase g Level.cluster o'.access.av_owner (trace.take j))
        (phase g Level.block o'.access.av_owner (trace.take j))
        (phase g Level.warp o'.access.av_owner (trace.take j))
        o'.access.av_owner o.access.av_index := by rw [hindex]; exact hpa
    have hpw' : o'.access.av_mode = m_write →
        F.wr (phase g Level.cluster o'.access.av_owner (trace.take j))
          (phase g Level.block o'.access.av_owner (trace.take j))
          (phase g Level.warp o'.access.av_owner (trace.take j))
          o'.access.av_owner o.access.av_index := by rw [hindex]; exact hpw
    have htI : involves (Event.Link [t, o.access.av_owner]) t := by simp [involves]
    have htW : involves (Event.Link actors) t := htin
    by_cases hsame : o'.access.av_owner = t
    · -- the thread that issued the copy
      have hjI : j ≠ I := by intro h; rw [h, hI] at hj; cases hj
      have hjW : j ≠ W := by intro h; rw [h, hW] at hj; cases hj
      by_cases h1 : j < I
      · right
        exact Relation.TransGen.trans
          (Relation.TransGen.single ⟨h1, _, _, t, hj, hI, hsame, htI⟩) hbIm
      · by_cases h2 : W < j
        · left
          exact Relation.TransGen.trans hbmW
            (Relation.TransGen.single ⟨h2, _, _, t, hW, hj, htW, hsame⟩)
        · exfalso
          obtain ⟨hr', hr⟩ := haway j o' (by omega) (by omega) hj hsame hindex.symm
          rcases hwrite with hw | hw
          · rw [hr] at hw; cases hw
          · rw [hr'] at hw; cases hw
    · -- another thread
      have hne : t ≠ o'.access.av_owner := fun h => hsame h.symm
      have hIW : I ≤ W := by omega
      have hord : hb trace W j ∨ hb trace j I := by
        refine extent_order hpart hI hW hj hj htI htW rfl rfl ht hown' hIW (Nat.le_refl _) hc
          rfl ?_ ?_
        · intro hblock hcp bp bp' h1 h2 h3 h4 heq
          have hbp' : bp = phase g Level.block o'.access.av_owner (trace.take j) := by omega
          obtain ⟨hdw, hda⟩ :=
            hdecl bp (phase g Level.warp o'.access.av_owner (trace.take j)) h1 h2
          rcases hwrite with hw | hw
          · exact hrace _ _ _ _ _ _ _ _ _ ht hown' hne hblock (hdw hw) hpa'
              ⟨hcp, hbp', Or.inr rfl⟩
          · exact hrace _ _ _ _ _ _ _ _ _ hown' ht (Ne.symm hne) hblock.symm (hpw' hw) hda
              ⟨hcp.symm, hbp'.symm, Or.inr rfl⟩
        · intro hblock
          obtain ⟨hdw, hda⟩ := hdecl (phase g Level.block t (trace.take I)) 0 (Nat.le_refl _)
            (phase_mono g Level.block t trace hIW)
          rcases hwrite with hw | hw
          · exact hgrid _ _ _ _ _ _ _ _ _ ht hown' hblock (hdw hw) hpa'
          · obtain ⟨hcl, hcp⟩ := hgrid _ _ _ _ _ _ _ _ _ hown' ht (Ne.symm hblock) (hpw' hw) hda
            exact ⟨hcl.symm, Ne.symm hcp⟩
      rcases hord with h | h
      · left; exact Relation.TransGen.trans hbmW h
      · right; exact Relation.TransGen.trans h hbIm
  -- two copies that write one cell
  have copy_copy : ∀ (m m' : Nat) (o o' : Observation),
      trace[m]? = some (Event.Memory o) → trace[m']? = some (Event.Memory o') →
      g.threads ≤ o.access.av_owner → g.threads ≤ o'.access.av_owner →
      o.access.av_owner ≠ o'.access.av_owner →
      o.access.av_index = o'.access.av_index →
      o.access.av_mode = m_write → o'.access.av_mode = m_write →
      hb trace m m' ∨ hb trace m' m := by
    intro m m' o o' hm hm' hown hown' hneq hindex hw hw'
    obtain ⟨t, I, W, actors, ht, hIm, hmW, hI, hW, htin, hbIm, hbmW, hagent, hc, hdecl, _⟩ :=
      copy_extent hconf hm hown
    obtain ⟨u, I', W', actors', hu, hIm', hmW', hI', hW', huin, hbIm', hbmW', hagent', hc',
      hdecl', _⟩ := copy_extent hconf hm' hown'
    have htu : t ≠ u := by
      intro h
      subst h
      exact hneq (by rw [hagent hw, hagent' hw', hindex])
    have hIW : I ≤ W := by omega
    have hIW' : I' ≤ W' := by omega
    have hord : hb trace W I' ∨ hb trace W' I := by
      refine extent_order hpart hI hW hI' hW' (by simp [involves]) htin (by simp [involves])
        huin ht hu hIW hIW' hc hc' ?_ ?_
      · intro hblock hcp bp bp' h1 h2 h3 h4 heq
        subst heq
        have hacc' : F.acc (phase g Level.cluster u (trace.take I')) bp 0 u
            o.access.av_index := by
          rw [hindex]; exact (hdecl' bp 0 h3 h4).2
        exact hrace _ _ _ _ _ _ _ _ _ ht hu htu hblock ((hdecl bp 0 h1 h2).1 hw) hacc'
          ⟨hcp, rfl, Or.inr rfl⟩
      · intro hblock
        have hacc' : F.acc (phase g Level.cluster u (trace.take I'))
            (phase g Level.block u (trace.take I')) 0 u o.access.av_index := by
          rw [hindex]
          exact (hdecl' _ 0 (Nat.le_refl _) (phase_mono g Level.block u trace hIW')).2
        exact hgrid _ _ _ _ _ _ _ _ _ ht hu hblock
          ((hdecl _ 0 (Nat.le_refl _) (phase_mono g Level.block t trace hIW)).1 hw) hacc'
    rcases hord with h | h
    · left; exact Relation.TransGen.trans hbmW (Relation.TransGen.trans h hbIm')
    · right; exact Relation.TransGen.trans hbmW' (Relation.TransGen.trans h hbIm)
  intro i j e f hi hj hconflict
  have howner : e.access.av_owner ≠ f.access.av_owner := conflict_owners hconflict
  have hindex : e.access.av_index = f.access.av_index := by
    cases hconflict with
    | conflict_l _ h _ => exact h
    | conflict_r _ h _ => exact h
  have hwrite : e.access.av_mode = m_write ∨ f.access.av_mode = m_write := by
    cases hconflict with
    | conflict_l _ _ h => exact Or.inl h
    | conflict_r _ _ h => exact Or.inr h
  by_cases h1 : e.access.av_owner < g.threads
  · by_cases h2 : f.access.av_owner < g.threads
    · -- two threads
      obtain ⟨hwr1, hacc1⟩ := hconf.plain i e hi h1
      obtain ⟨hwr2, hacc2⟩ := hconf.plain j f hj h2
      rcases hwrite with hw | hw
      · exact plain_order hpart hrace hgrid hi hj h1 h2 howner hindex (hwr1 hw) hacc2
      · exact (plain_order hpart hrace hgrid hj hi h2 h1 (fun h => howner h.symm) hindex.symm
          (hwr2 hw) hacc1).symm
    · exact (copy_plain j i f e hj hi (by omega) h1 hindex.symm hwrite.symm).symm
  · by_cases h2 : f.access.av_owner < g.threads
    · exact copy_plain i j e f hi hj (by omega) h2 hindex hwrite
    · -- two copies: both write, since no copy reads what a copy writes
      have hge1 : g.threads ≤ e.access.av_owner := by omega
      have hge2 : g.threads ≤ f.access.av_owner := by omega
      cases hme : e.access.av_mode with
      | m_read =>
          cases hmf : f.access.av_mode with
          | m_read =>
              rcases hwrite with hw | hw
              · rw [hme] at hw; cases hw
              · rw [hmf] at hw; cases hw
          | m_write => exact absurd hindex.symm (hconf.kinds j i f e hj hi hge2 hge1 hmf hme)
      | m_write =>
          cases hmf : f.access.av_mode with
          | m_read => exact absurd hindex (hconf.kinds i j e f hi hj hge1 hge2 hme hmf)
          | m_write => exact copy_copy i j e f hi hj hge1 hge2 howner hindex hme hmf

/-- The guarantee from footprints, with copies: a launch whose reference
execution has complete participation and follows the rule, with footprints
that meet Condition 1, has in every completed execution the reference's
groups, reads and final memory. -/
theorem async_footprint_agreement {g : Geometry} {c : Code} {F : Footprint} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : AState}
    (hreference : arun fuel input (g.launch c) = some (reference_trace, reference_last))
    (hpart : ScopedParticipation g.threads g.scope c reference_trace)
    (hconf : async_conforms g F reference_trace) (hrace : race_free g F) (hgrid : grid_free g F)
    {trace : List Event} {last : State}
    (hdone : async_completed input (g.launch c) trace last) :
    same_observations input reference_trace reference_last.base trace last :=
  grid_async_agreement hreference (async_phase_drf hpart hconf hrace hgrid) hdone

/-! A check that a trace with copies follows the rule, for footprints given
as functions that do not depend on the warp phase. -/

/-- A footprint function that does not look at the warp phase. -/
def uniform_wp (f : Nat → Nat → Nat → Nat → Nat → Bool) : Prop :=
  ∀ cp bp wp t a, f cp bp wp t a = f cp bp 0 t a

/-- One access of a copy, at `m`, against an issue at `I` and a wait at `W`. -/
def copy_checkb (g : Geometry) (wr rd : Nat → Nat → Nat → Nat → Nat → Bool)
    (trace : List Event) (m : Nat) (o : Observation) (I W : Nat) : Bool :=
  match trace[I]?, trace[W]? with
  | some (Event.Link [t, a]), some (Event.Link actors) =>
      let cp := phase g Level.cluster t (trace.take I)
      decide (a = o.access.av_owner) && decide (t < g.threads) && decide (I < m) &&
      decide (m < W) && actors.contains t && actors.contains o.access.av_owner &&
      (decide (o.access.av_mode = m_read) ||
        decide (o.access.av_owner = agent g.threads t o.access.av_index)) &&
      decide (phase g Level.cluster t (trace.take W) = cp) &&
      (List.range (phase g Level.block t (trace.take W) + 1)).all (fun bp =>
        decide (bp < phase g Level.block t (trace.take I)) ||
          (wr cp bp 0 t o.access.av_index ||
            (decide (o.access.av_mode = m_read) && rd cp bp 0 t o.access.av_index))) &&
      (List.range W).all (fun x =>
        decide (x ≤ I) ||
          match trace[x]? with
          | some (Event.Memory o') =>
              decide (o'.access.av_owner ≠ t) ||
                decide (o'.access.av_index ≠ o.access.av_index) ||
                (decide (o'.access.av_mode = m_read) && decide (o.access.av_mode = m_read))
          | _ => true)
  | _, _ => false

def async_conformsb (g : Geometry) (wr rd : Nat → Nat → Nat → Nat → Nat → Bool)
    (trace : List Event) : Bool :=
  ((List.range trace.length).all fun m =>
    match trace[m]? with
    | some (Event.Memory o) =>
        if o.access.av_owner < g.threads then
          let t := o.access.av_owner
          let cp := phase g Level.cluster t (trace.take m)
          let bp := phase g Level.block t (trace.take m)
          let wp := phase g Level.warp t (trace.take m)
          wr cp bp wp t o.access.av_index ||
            (decide (o.access.av_mode = m_read) && rd cp bp wp t o.access.av_index)
        else
          (List.range m).any fun I =>
            (List.range trace.length).any fun W => copy_checkb g wr rd trace m o I W
    | _ => true) &&
  trace.all fun e =>
    match e with
    | Event.Memory o =>
        decide (o.access.av_owner < g.threads) || decide (o.access.av_mode = m_read) ||
          trace.all fun e' =>
            match e' with
            | Event.Memory o' =>
                decide (o'.access.av_owner < g.threads) ||
                  decide (o'.access.av_mode = m_write) ||
                  decide (o.access.av_index ≠ o'.access.av_index)
            | _ => true
    | _ => true

theorem async_conformsb_sound {g : Geometry} {wr rd : Nat → Nat → Nat → Nat → Nat → Bool}
    {trace : List Event} (hwr : uniform_wp wr) (hrd : uniform_wp rd)
    (h : async_conformsb g wr rd trace = true) :
    async_conforms g (Footprint.of wr rd) trace := by
  simp only [async_conformsb, Bool.and_eq_true] at h
  obtain ⟨hacc, hkinds⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i o hi hown
    have hc := List.all_eq_true.mp hacc i (List.mem_range.mpr (nth_error_Some_lt hi))
    simp only [hi, hown, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hc
    refine ⟨?_, ?_⟩
    · intro hw
      rcases hc with hc | ⟨hr, _⟩
      · exact hc
      · rw [hw] at hr
        cases hr
    · rcases hc with hc | ⟨_, hc⟩
      · exact Or.inl hc
      · exact Or.inr hc
  · intro m o hm hown
    have hc := List.all_eq_true.mp hacc m (List.mem_range.mpr (nth_error_Some_lt hm))
    have hnot : ¬ o.access.av_owner < g.threads := by omega
    simp only [hm, hnot, ↓reduceIte, List.any_eq_true, List.mem_range] at hc
    obtain ⟨I, _, W, _, hcheck⟩ := hc
    unfold copy_checkb at hcheck
    split at hcheck
    · rename_i t a actors hI hW
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hcheck
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, ht⟩, hIm⟩, hmW⟩, htin⟩, hain⟩, hagent⟩, hcp⟩, hdecl⟩, haway⟩ := hcheck
      subst ha
      refine ⟨t, I, W, actors, ht, hIm, hmW, hI, hW, htin, hain, ?_, hcp, ?_, ?_⟩
      · intro hw
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hagent
        rcases hagent with hr | hag
        · rw [hw] at hr
          cases hr
        · exact hag
      · intro bp wp hlo hhi
        have hb := List.all_eq_true.mp hdecl bp (List.mem_range.mpr (by omega))
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
        have hwr' := hwr (phase g Level.cluster t (trace.take I)) bp wp t o.access.av_index
        have hrd' := hrd (phase g Level.cluster t (trace.take I)) bp wp t o.access.av_index
        refine ⟨?_, ?_⟩
        · intro hw
          show wr _ _ _ _ _ = true
          rcases hb with hb | hb | ⟨hr, _⟩
          · omega
          · rw [hwr']; exact hb
          · rw [hw] at hr
            cases hr
        · rcases hb with hb | hb | ⟨_, hb⟩
          · omega
          · exact Or.inl (by show wr _ _ _ _ _ = true; rw [hwr']; exact hb)
          · exact Or.inr (by show rd _ _ _ _ _ = true; rw [hrd']; exact hb)
      · intro x o' hIx hxW hx hox hidx
        have hb := List.all_eq_true.mp haway x (List.mem_range.mpr hxW)
        simp only [hx, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
        rcases hb with hb | ⟨hb | hb⟩ | hb
        · omega
        · exact absurd hox (by simpa using hb)
        · exact absurd hidx (by simpa using hb)
        · exact hb
    · cases hcheck
  · intro m m' o o' hm hm' hown hown' hw hr
    have h1 := List.all_eq_true.mp hkinds _ (List.mem_of_getElem? hm)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ⟨h1 | h1⟩ | h1
    · omega
    · rw [hw] at h1
      cases h1
    · have h2 := List.all_eq_true.mp h1 _ (List.mem_of_getElem? hm')
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
      rcases h2 with ⟨h2 | h2⟩ | h2
      · omega
      · rw [hr] at h2
        cases h2
      · simpa using h2

end WarpDRF
