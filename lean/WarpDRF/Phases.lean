import WarpDRF.Grid

/-
From footprints to the condition of the theorem. No Rocq counterpart.

The guarantee asks that the reference trace has no two conflicting accesses
that happens-before leaves unordered (`MemDRF`). A checker does not look at
traces. It gives every thread a footprint for each of its phases, the cells
it may store to and the cells it may load from, and asks two things of the
footprints alone: inside a block, a store conflicts with an access of
another thread only across a phase boundary that orders the two
(`race_free`); between blocks, only across a cluster barrier (`grid_free`).

A thread's phase of a level is the number of collectives of that level that
order memory and that it has taken part in: cluster barriers, block
barriers, and for the warp the warp primitives that order memory.

`phase_drf`: if every collective of the trace is executed by its whole
class, every access is inside the footprint of its thread's phase, and the
footprints meet the two conditions, the trace is memory DRF. The trace need
not come from an execution: the theorem is about traces.
-/

namespace WarpDRF

open NExp BExp Mode Code

/-- The class of a thread at a level. -/
def Geometry.cls (g : Geometry) (l : Level) (tid : Nat) : Nat :=
  match l with
  | Level.warp => g.warp tid
  | Level.block => g.block tid
  | Level.cluster => g.cluster tid

theorem Geometry.scope_cls (g : Geometry) (n tid : Nat) :
    g.scope n tid = g.cls (level_of n) tid := by
  unfold Geometry.scope Geometry.cls
  cases level_of n <;> rfl

/-- Does the event end a phase of level `l` for thread `t`: a collective of
that level that orders memory, with `t` in its group. -/
def ends_phase (g : Geometry) (l : Level) (t : Nat) (e : Event) : Bool :=
  match e with
  | Event.Sync i group =>
      i.1.sync && decide (level_of (i.1.n / g.threads) = l) && group.contains t
  | _ => false

/-- The phase of level `l` of thread `t` after the events `before`. -/
def phase (g : Geometry) (l : Level) (t : Nat) (before : List Event) : Nat :=
  before.countP (ends_phase g l t)

theorem scoped_label_div {N n k : Nat} (hk : k < N) : scoped_label N n k / N = n := by
  unfold scoped_label
  have hN : 0 < N := by omega
  rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hk, Nat.add_zero]

/-- With complete participation, two threads of one class of a level end
their phases of that level at the same events. -/
theorem ends_phase_class {g : Geometry} {c : Code} {trace : List Event}
    (hpart : ScopedParticipation g.threads g.scope c trace) {l : Level} {t u : Nat}
    (ht : t < g.threads) (hu : u < g.threads) (hcls : g.cls l t = g.cls l u) {e : Event}
    (he : e ∈ trace) : ends_phase g l t e = ends_phase g l u e := by
  cases e with
  | Memory o => rfl
  | Link actors => rfl
  | Sync i group =>
      obtain ⟨s0, _, k, hk, hi, hmem⟩ := hpart i group he
      simp only [ends_phase]
      by_cases hl : level_of (i.1.n / g.threads) = l
      · have hn : i.1.n / g.threads = s0.n := by
          rw [hi]
          exact scoped_label_div hk
        rw [hn] at hl
        have hiff : t ∈ group ↔ u ∈ group := by
          rw [hmem t, hmem u, g.scope_cls, g.scope_cls, hl, hcls]
          constructor
          · intro h; exact ⟨hu, h.2⟩
          · intro h; exact ⟨ht, h.2⟩
        have hc : group.contains t = group.contains u := by
          rw [Bool.eq_iff_iff]
          simpa using hiff
        rw [hc]
      · simp [hl]

/-- A count that grows between two prefixes of a list grows at an element
between them. -/
theorem countP_take_lt {α : Type} (p : α → Bool) : ∀ (l : List α) (i j : Nat),
    (l.take i).countP p < (l.take j).countP p →
    ∃ m x, i ≤ m ∧ m < j ∧ l[m]? = some x ∧ p x = true := by
  intro l
  induction l with
  | nil => intro i j h; simp at h
  | cons x xs ih =>
      intro i j h
      cases j with
      | zero => simp at h
      | succ j' =>
          cases i with
          | zero =>
              cases hp : p x with
              | true => exact ⟨0, x, Nat.le_refl _, Nat.succ_pos _, rfl, hp⟩
              | false =>
                  have h' : (xs.take 0).countP p < (xs.take j').countP p := by
                    simpa [List.take, List.countP_cons, hp] using h
                  obtain ⟨m, y, _, hmj, hy, hpy⟩ := ih 0 j' h'
                  exact ⟨m + 1, y, Nat.zero_le _, Nat.succ_lt_succ hmj, by simpa using hy, hpy⟩
          | succ i' =>
              have h' : (xs.take i').countP p < (xs.take j').countP p := by
                simp only [List.take_succ_cons, List.countP_cons] at h
                omega
              obtain ⟨m, y, him, hmj, hy, hpy⟩ := ih i' j' h'
              exact ⟨m + 1, y, Nat.succ_le_succ him, Nat.succ_lt_succ hmj, by simpa using hy,
                hpy⟩

/-- Two accesses of threads of one class of a level, in different phases of
that level, are ordered: a collective of the level lies between them, and
both threads take part in it. -/
theorem ordered_by_phase {g : Geometry} {c : Code} {trace : List Event}
    (hpart : ScopedParticipation g.threads g.scope c trace) {l : Level} {i j : Nat}
    {e f : Observation}
    (hi : trace[i]? = some (Event.Memory e)) (hj : trace[j]? = some (Event.Memory f))
    (ht : e.access.av_owner < g.threads) (hu : f.access.av_owner < g.threads)
    (hcls : g.cls l e.access.av_owner = g.cls l f.access.av_owner)
    (hne : phase g l e.access.av_owner (trace.take i) ≠
      phase g l f.access.av_owner (trace.take j)) :
    hb trace i j ∨ hb trace j i := by
  have hsame : ∀ x ∈ trace,
      ends_phase g l e.access.av_owner x = ends_phase g l f.access.av_owner x :=
    fun x hx => ends_phase_class hpart ht hu hcls hx
  have hi_eq : phase g l e.access.av_owner (trace.take i) =
      phase g l f.access.av_owner (trace.take i) := by
    unfold phase
    apply List.countP_congr
    intro x hx
    rw [hsame x (List.mem_of_mem_take hx)]
  rw [hi_eq] at hne
  -- an event that ends a phase of both threads, at a position between the two accesses
  have key : ∀ (a b : Nat) (ea eb : Observation),
      trace[a]? = some (Event.Memory ea) → trace[b]? = some (Event.Memory eb) →
      (∀ x ∈ trace, ends_phase g l ea.access.av_owner x = ends_phase g l eb.access.av_owner x) →
      phase g l eb.access.av_owner (trace.take a) < phase g l eb.access.av_owner (trace.take b) →
      hb trace a b := by
    intro a b ea eb ha hb' hsame' hlt
    obtain ⟨m, x, ham, hmb, hx, hpx⟩ := countP_take_lt _ trace a b hlt
    have hxin : x ∈ trace := List.mem_of_getElem? hx
    have hpa : ends_phase g l ea.access.av_owner x = true := by rw [hsame' x hxin]; exact hpx
    cases x with
    | Memory o => simp [ends_phase] at hpx
    | Link actors => simp [ends_phase] at hpx
    | Sync inst group =>
        have hm_ne : a ≠ m := by
          intro heq
          rw [← heq, ha] at hx
          cases hx
        have ham' : a < m := by omega
        simp only [ends_phase, Bool.and_eq_true, decide_eq_true_eq] at hpx hpa
        have hb_in : eb.access.av_owner ∈ group := by simpa using hpx.2
        have ha_in : ea.access.av_owner ∈ group := by simpa using hpa.2
        have s1 : hb_step trace a m :=
          ⟨ham', Event.Memory ea, Event.Sync inst group, ea.access.av_owner, ha, hx, rfl,
            ⟨hpa.1.1, ha_in⟩⟩
        have s2 : hb_step trace m b :=
          ⟨hmb, Event.Sync inst group, Event.Memory eb, eb.access.av_owner, hx, hb', 
            ⟨hpx.1.1, hb_in⟩, rfl⟩
        exact Relation.TransGen.tail (Relation.TransGen.single s1) s2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (key i j e f hi hj hsame hlt)
  · refine Or.inr (key j i f e hj hi (fun x hx => (hsame x hx).symm) ?_)
    have hj_eq : phase g l e.access.av_owner (trace.take j) =
        phase g l f.access.av_owner (trace.take j) := by
      unfold phase
      apply List.countP_congr
      intro x hx
      rw [hsame x (List.mem_of_mem_take hx)]
    rw [hi_eq, hj_eq]
    exact hgt

theorem phase_mono (g : Geometry) (l : Level) (t : Nat) (trace : List Event) {i j : Nat}
    (h : i ≤ j) : phase g l t (trace.take i) ≤ phase g l t (trace.take j) :=
  (List.take_sublist_take_left h).countP_le

/-- With complete participation, two threads of one class of a level are in
the same phase of that level at every point of the trace. -/
theorem phase_class {g : Geometry} {c : Code} {trace : List Event}
    (hpart : ScopedParticipation g.threads g.scope c trace) {l : Level} {t u : Nat}
    (ht : t < g.threads) (hu : u < g.threads) (hcls : g.cls l t = g.cls l u) (i : Nat) :
    phase g l t (trace.take i) = phase g l u (trace.take i) := by
  unfold phase
  apply List.countP_congr
  intro x hx
  rw [ends_phase_class hpart ht hu hcls (List.mem_of_mem_take hx)]

/-- An event of a thread in an earlier phase of a level happens before an
event of a thread of the same class in a later phase. -/
theorem hb_by_phase {g : Geometry} {c : Code} {trace : List Event}
    (hpart : ScopedParticipation g.threads g.scope c trace) {l : Level} {i j : Nat}
    {x y : Event} {t u : Nat}
    (hi : trace[i]? = some x) (hj : trace[j]? = some y)
    (hxt : involves x t) (hyu : involves y u)
    (ht : t < g.threads) (hu : u < g.threads) (hcls : g.cls l t = g.cls l u)
    (hlt : phase g l t (trace.take i) < phase g l u (trace.take j)) : hb trace i j := by
  rw [phase_class hpart ht hu hcls i] at hlt
  obtain ⟨m, b, him, hmj, hb', hpb⟩ := countP_take_lt _ trace i j hlt
  have hbin : b ∈ trace := List.mem_of_getElem? hb'
  have hpt : ends_phase g l t b = true := by
    rw [ends_phase_class hpart ht hu hcls hbin]; exact hpb
  cases b with
  | Memory o => simp [ends_phase] at hpb
  | Link actors => simp [ends_phase] at hpb
  | Sync inst group =>
      simp only [ends_phase, Bool.and_eq_true, decide_eq_true_eq] at hpb hpt
      have hu_in : u ∈ group := by simpa using hpb.2
      have ht_in : t ∈ group := by simpa using hpt.2
      have s2 : hb_step trace m j :=
        ⟨hmj, Event.Sync inst group, y, u, hb', hj, ⟨hpb.1.1, hu_in⟩, hyu⟩
      by_cases heq : i = m
      · subst heq
        exact Relation.TransGen.single s2
      · have s1 : hb_step trace i m :=
          ⟨by omega, x, Event.Sync inst group, t, hi, hb', hxt, ⟨hpt.1.1, ht_in⟩⟩
        exact Relation.TransGen.tail (Relation.TransGen.single s1) s2

/-! Footprints. -/

/-- The cells a thread may store to (`wr`) and load from (`rd`) in a phase:
cluster phase, block phase, warp phase, thread, address. -/
structure Footprint where
  wr : Nat → Nat → Nat → Nat → Nat → Prop
  rd : Nat → Nat → Nat → Nat → Nat → Prop

def Footprint.acc (F : Footprint) (cp bp wp t a : Nat) : Prop :=
  F.wr cp bp wp t a ∨ F.rd cp bp wp t a

/-- Every access of the trace is by a thread of the launch and inside the
footprint of the phase its thread is in. -/
def conforms (g : Geometry) (F : Footprint) (trace : List Event) : Prop :=
  ∀ i o, trace[i]? = some (Event.Memory o) →
    o.access.av_owner < g.threads ∧
    (o.access.av_mode = m_write →
      F.wr (phase g Level.cluster o.access.av_owner (trace.take i))
        (phase g Level.block o.access.av_owner (trace.take i))
        (phase g Level.warp o.access.av_owner (trace.take i))
        o.access.av_owner o.access.av_index) ∧
    F.acc (phase g Level.cluster o.access.av_owner (trace.take i))
      (phase g Level.block o.access.av_owner (trace.take i))
      (phase g Level.warp o.access.av_owner (trace.take i))
      o.access.av_owner o.access.av_index

/-- Two threads of a block can run at the same time in the phases given:
no cluster barrier, block barrier or, in one warp, warp primitive that
orders memory separates the two phases. -/
def concurrent (g : Geometry) (t1 cp1 bp1 wp1 t2 cp2 bp2 wp2 : Nat) : Prop :=
  cp1 = cp2 ∧ bp1 = bp2 ∧ (g.warp t1 ≠ g.warp t2 ∨ wp1 = wp2)

/-- Condition 1 on footprints, inside a block. -/
def race_free (g : Geometry) (F : Footprint) : Prop :=
  ∀ t1 cp1 bp1 wp1 t2 cp2 bp2 wp2 a,
    t1 < g.threads → t2 < g.threads → t1 ≠ t2 → g.block t1 = g.block t2 →
    F.wr cp1 bp1 wp1 t1 a → F.acc cp2 bp2 wp2 t2 a →
    ¬ concurrent g t1 cp1 bp1 wp1 t2 cp2 bp2 wp2

/-- Condition 1 on footprints, between blocks: only a cluster barrier
orders two blocks, and only blocks of one cluster. -/
def grid_free (g : Geometry) (F : Footprint) : Prop :=
  ∀ t1 cp1 bp1 wp1 t2 cp2 bp2 wp2 a,
    t1 < g.threads → t2 < g.threads → g.block t1 ≠ g.block t2 →
    F.wr cp1 bp1 wp1 t1 a → F.acc cp2 bp2 wp2 t2 a →
    g.cluster t1 = g.cluster t2 ∧ cp1 ≠ cp2

/-- A store of a thread and a conflicting access of another thread, each
inside the footprint of its phases, are ordered. -/
theorem plain_order {g : Geometry} {c : Code} {F : Footprint} {trace : List Event}
    (hpart : ScopedParticipation g.threads g.scope c trace)
    (hrace : race_free g F) (hgrid : grid_free g F) {i j : Nat} {e f : Observation}
    (hi : trace[i]? = some (Event.Memory e)) (hj : trace[j]? = some (Event.Memory f))
    (ht1 : e.access.av_owner < g.threads) (ht2 : f.access.av_owner < g.threads)
    (howner : e.access.av_owner ≠ f.access.av_owner)
    (hindex : e.access.av_index = f.access.av_index)
    (hwr : F.wr (phase g Level.cluster e.access.av_owner (trace.take i))
      (phase g Level.block e.access.av_owner (trace.take i))
      (phase g Level.warp e.access.av_owner (trace.take i))
      e.access.av_owner e.access.av_index)
    (hacc : F.acc (phase g Level.cluster f.access.av_owner (trace.take j))
      (phase g Level.block f.access.av_owner (trace.take j))
      (phase g Level.warp f.access.av_owner (trace.take j))
      f.access.av_owner f.access.av_index) :
    hb trace i j ∨ hb trace j i := by
  rw [← hindex] at hacc
  by_cases hblock : g.block e.access.av_owner = g.block f.access.av_owner
  · have hnc := hrace _ _ _ _ _ _ _ _ _ ht1 ht2 howner hblock hwr hacc
    by_cases hcp : phase g Level.cluster e.access.av_owner (trace.take i) =
        phase g Level.cluster f.access.av_owner (trace.take j)
    · by_cases hbp : phase g Level.block e.access.av_owner (trace.take i) =
          phase g Level.block f.access.av_owner (trace.take j)
      · by_cases hwarp : g.warp e.access.av_owner = g.warp f.access.av_owner
        · have hwp : phase g Level.warp e.access.av_owner (trace.take i) ≠
              phase g Level.warp f.access.av_owner (trace.take j) :=
            fun h => hnc ⟨hcp, hbp, Or.inr h⟩
          exact ordered_by_phase hpart (l := Level.warp) hi hj ht1 ht2 hwarp hwp
        · exact absurd ⟨hcp, hbp, Or.inl hwarp⟩ hnc
      · exact ordered_by_phase hpart (l := Level.block) hi hj ht1 ht2 hblock hbp
    · exact ordered_by_phase hpart (l := Level.cluster) hi hj ht1 ht2
        (g.block_cluster hblock) hcp
  · obtain ⟨hcluster, hcp⟩ := hgrid _ _ _ _ _ _ _ _ _ ht1 ht2 hblock hwr hacc
    exact ordered_by_phase hpart (l := Level.cluster) hi hj ht1 ht2 hcluster hcp

/-- Footprints that meet Condition 1, a trace that stays inside them, and
complete participation: the trace is memory DRF. -/
theorem phase_drf {g : Geometry} {c : Code} {F : Footprint} {trace : List Event}
    (hpart : ScopedParticipation g.threads g.scope c trace)
    (hconf : conforms g F trace) (hrace : race_free g F) (hgrid : grid_free g F) :
    MemDRF trace := by
  intro i j e f hi hj hconflict
  obtain ⟨ht1, hwr1, hacc1⟩ := hconf i e hi
  obtain ⟨ht2, hwr2, hacc2⟩ := hconf j f hj
  cases hconflict with
  | conflict_l howner hindex hwrite =>
      exact plain_order hpart hrace hgrid hi hj ht1 ht2 howner hindex (hwr1 hwrite) hacc2
  | conflict_r howner hindex hwrite =>
      exact (plain_order hpart hrace hgrid hj hi ht2 ht1 (fun h => howner h.symm) hindex.symm
        (hwr2 hwrite) hacc1).symm

/-- The guarantee from footprints: a launch whose reference execution has
complete participation and stays inside footprints that meet Condition 1
has, in every completed execution, the reference's groups, reads and final
memory. -/
theorem footprint_agreement {g : Geometry} {c : Code} {F : Footprint} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : State}
    (hreference : run fuel input (g.launch c) = some (reference_trace, reference_last))
    (hpart : ScopedParticipation g.threads g.scope c reference_trace)
    (hconf : conforms g F reference_trace) (hrace : race_free g F) (hgrid : grid_free g F)
    {trace : List Event} {last : State}
    (hdone : sso_completed input (g.launch c) trace last ∨
      delayed_completed input (g.launch c) trace last) :
    same_observations input reference_trace reference_last trace last := by
  have hdrf := phase_drf hpart hconf hrace hgrid
  rcases hdone with hd | hd
  · exact agreement_from_drf hreference hdrf hd.1 hd.2
  · exact delayed_agreement_from_drf hreference hdrf hd

/-! A check that a trace stays inside footprints given as functions. -/

def Footprint.of (wr rd : Nat → Nat → Nat → Nat → Nat → Bool) : Footprint :=
  ⟨fun cp bp wp t a => wr cp bp wp t a = true, fun cp bp wp t a => rd cp bp wp t a = true⟩

def conformsb (g : Geometry) (wr rd : Nat → Nat → Nat → Nat → Nat → Bool)
    (trace : List Event) : Bool :=
  (List.range trace.length).all fun i =>
    match trace[i]? with
    | some (Event.Memory o) =>
        let t := o.access.av_owner
        let cp := phase g Level.cluster t (trace.take i)
        let bp := phase g Level.block t (trace.take i)
        let wp := phase g Level.warp t (trace.take i)
        decide (t < g.threads) &&
          (wr cp bp wp t o.access.av_index ||
            (decide (o.access.av_mode = m_read) && rd cp bp wp t o.access.av_index))
    | _ => true

theorem conformsb_sound {g : Geometry} {wr rd : Nat → Nat → Nat → Nat → Nat → Bool}
    {trace : List Event} (h : conformsb g wr rd trace = true) :
    conforms g (Footprint.of wr rd) trace := by
  intro i o hi
  have hlt : i < trace.length := nth_error_Some_lt hi
  have hc := List.all_eq_true.mp h i (List.mem_range.mpr hlt)
  simp only [hi, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨ht, hfp⟩ := hc
  refine ⟨ht, ?_, ?_⟩
  · intro hw
    rcases hfp with hwr | ⟨hr, _⟩
    · exact hwr
    · rw [hw] at hr
      cases hr
  · rcases hfp with hwr | ⟨_, hrd⟩
    · exact Or.inl hwr
    · exact Or.inr hrd

end WarpDRF
