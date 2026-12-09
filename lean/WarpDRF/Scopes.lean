import WarpDRF.Blocks
import WarpDRF.AsyncAgree

/-
Blocks of several warps, grids of blocks. No Rocq counterpart.

The model of `Model` has one program per thread, and the group of a
collective is whoever arrives at its instance. Nothing in it says that the
threads are one warp. A launch of a kernel on several warps, blocks or
clusters is therefore the same model with other programs: every thread runs
the kernel with the label of each collective replaced by one that it shares
exactly with the threads of its class for that collective, its warp for a
warp primitive, its block for a block barrier.

`scope n tid` is the class of thread `tid` for the collective labelled `n`.
`place` relabels the kernel for one thread, `launch` gives the programs of
all threads. The theorems of this file say that the embedding means what it
should: a group never leaves its class (`scoped_groups_class`), and threads
that no collective joins are never ordered, so a kernel without a race has
no conflict between them (`launch_drf_within`).
-/

namespace WarpDRF

open NExp BExp Mode Code

/-- The label, among `N` threads, of the collective `n` for class `k`. -/
def scoped_label (N n k : Nat) : Nat := n * N + k

theorem scoped_label_inj {N n k n' k' : Nat} (hk : k < N) (hk' : k' < N)
    (h : scoped_label N n k = scoped_label N n' k') : n = n' ∧ k = k' := by
  unfold scoped_label at h
  have hN : 0 < N := by omega
  have h1 : (n * N + k) / N = n := by
    rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hk, Nat.add_zero]
  have h2 : (n' * N + k') / N = n' := by
    rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hk', Nat.add_zero]
  have hn : n = n' := by rw [← h1, ← h2, h]
  subst hn
  exact ⟨rfl, by omega⟩

/-- Thread `tid`'s copy of a kernel: each collective gets the label of the
thread's class. -/
def place (N : Nat) (scope : Nat → Nat → Nat) (tid : Nat) : Code → Code
  | Read x a body => Read x a (place N scope tid body)
  | Write a v => Write a v
  | Code.Seq first rest => Code.Seq (place N scope tid first) (place N scope tid rest)
  | Cond test yes no => Cond test (place N scope tid yes) (place N scope tid no)
  | Loop body => Loop (place N scope tid body)
  | Iter k rest body => Iter k (place N scope tid rest) (place N scope tid body)
  | Break => Break
  | Continue => Continue
  | Prim n sync full f args x body =>
      Prim (scoped_label N n (scope n tid)) sync full f args x (place N scope tid body)
  | Wait n sync full f values x body =>
      Wait (scoped_label N n (scope n tid)) sync full f values x (place N scope tid body)
  | Skip => Skip
  | Local x f args body => Local x f args (place N scope tid body)
  | Return => Return
  | Issue dst src => Issue dst src
  | Commit => Commit
  | Await n => Await n

def place_site (N : Nat) (scope : Nat → Nat → Nat) (tid : Nat) (s : Site) : Site :=
  ⟨scoped_label N s.n (scope s.n tid), s.sync, s.full⟩

theorem sites_place (N : Nat) (scope : Nat → Nat → Nat) (tid : Nat) (c : Code) :
    sites (place N scope tid c) = (sites c).map (place_site N scope tid) := by
  induction c with
  | Read x a body ih => simpa [place, sites] using ih
  | Write a v => rfl
  | Seq first rest ih1 ih2 => simp [place, sites, ih1, ih2]
  | Cond test yes no ih1 ih2 => simp [place, sites, ih1, ih2]
  | Loop body ih => simpa [place, sites] using ih
  | Iter k rest body ih1 ih2 => simp [place, sites, ih1, ih2]
  | Break => rfl
  | Continue => rfl
  | Prim n sync full f args x body ih => simp [place, sites, ih, place_site]
  | Wait n sync full f values x body ih => simp [place, sites, ih, place_site]
  | Skip => rfl
  | Local x f args body ih => simpa [place, sites] using ih
  | Return => rfl
  | Issue _ _ => rfl
  | Commit => rfl
  | Await _ => rfl

theorem static_place (N : Nat) (scope : Nat → Nat → Nat) (tid : Nat) (c : Code) :
    static (place N scope tid c) = static c := by
  induction c with
  | Read x a body ih => simpa [place, static] using ih
  | Write a v => rfl
  | Seq first rest ih1 ih2 => simp [place, static, ih1, ih2]
  | Cond test yes no ih1 ih2 => simp [place, static, ih1, ih2]
  | Loop body ih => simpa [place, static] using ih
  | Iter k rest body ih1 ih2 => simp [place, static]
  | Break => rfl
  | Continue => rfl
  | Prim n sync full f args x body ih => simpa [place, static] using ih
  | Wait n sync full f values x body ih => simp [place, static]
  | Skip => rfl
  | Local x f args body ih => simpa [place, static] using ih
  | Return => rfl
  | Issue _ _ => rfl
  | Commit => rfl
  | Await _ => rfl

/-- The programs of a launch on `N` threads. -/
def launch (N : Nat) (scope : Nat → Nat → Nat) (c : Code) : List Code :=
  (List.range N).map (fun tid => place N scope tid c)

theorem launch_length (N : Nat) (scope : Nat → Nat → Nat) (c : Code) :
    (launch N scope c).length = N := by
  simp [launch]

theorem launch_nth {N : Nat} {scope : Nat → Nat → Nat} {c : Code} {tid : Nat} {d : Code}
    (h : (launch N scope c)[tid]? = some d) : tid < N ∧ d = place N scope tid c := by
  unfold launch at h
  rw [List.getElem?_map] at h
  cases hr : (List.range N)[tid]? with
  | none => simp [hr] at h
  | some t =>
      rw [hr] at h
      have hlt : tid < N := by
        have := (List.getElem?_eq_some_iff.mp hr).1
        simpa using this
      have ht : t = tid := by
        have := (List.getElem?_eq_some_iff.mp hr).2
        simpa using this.symm
      subst ht
      simp at h
      exact ⟨hlt, h.symm⟩

/-- Every class is named by a number below the number of threads. -/
def bounded (N : Nat) (scope : Nat → Nat → Nat) : Prop :=
  ∀ n tid, tid < N → scope n tid < N

theorem place_site_inj {N : Nat} {scope : Nat → Nat → Nat} {tid : Nat} (hb : bounded N scope)
    (htid : tid < N) {s s' : Site}
    (h : place_site N scope tid s = place_site N scope tid s') : s = s' := by
  obtain ⟨n, sync, full⟩ := s
  obtain ⟨n', sync', full'⟩ := s'
  simp only [place_site, Site.mk.injEq] at h
  obtain ⟨hl, hs, hf⟩ := h
  obtain ⟨hn, _⟩ := scoped_label_inj (hb n tid htid) (hb n' tid htid) hl
  subst hn hs hf
  rfl

/-- A kernel that names each collective once gives a launch in which every
thread names each collective once. -/
theorem well_sited_launch {N : Nat} {scope : Nat → Nat → Nat} {c : Code}
    (hb : bounded N scope) (hstatic : static c = true) (hnodup : (sites c).Nodup) :
    well_sited (launch N scope c) := by
  intro d hd
  obtain ⟨tid, htid⟩ := List.mem_iff_getElem?.mp hd
  obtain ⟨hlt, rfl⟩ := launch_nth htid
  refine ⟨by rw [static_place]; exact hstatic, ?_⟩
  rw [sites_place]
  exact List.Pairwise.map _ (fun a b hab h => hab (place_site_inj hb hlt h)) hnodup

/-! A thread's collectives stay those of its classes. -/

/-- The programs of the threads name only collectives of the kernel `c`,
each thread with the labels of its own classes. -/
def scoped_state (N : Nat) (scope : Nat → Nat → Nat) (c : Code) (codes : List Code) : Prop :=
  ∀ tid d, codes[tid]? = some d →
    ∀ s ∈ sites d, ∃ s0 ∈ sites c, s = place_site N scope tid s0

theorem scoped_launch (N : Nat) (scope : Nat → Nat → Nat) (c : Code) :
    scoped_state N scope c (launch N scope c) := by
  intro tid d hd s hs
  obtain ⟨_, rfl⟩ := launch_nth hd
  rw [sites_place] at hs
  obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
  exact ⟨s0, hs0, rfl⟩

theorem advance_scoped {N : Nat} {scope : Nat → Nat → Nat} {k : Code} {input : Nat → Nat}
    {a : Action} {st : State} {e : Option Event} {st' : State}
    (hstep : advance input a st = some (e, st'))
    (hs : scoped_state N scope k st.threads) : scoped_state N scope k st'.threads := by
  cases a with
  | Thread tid =>
      obtain ⟨c, o, m', c', hc, hthread, _, rfl⟩ := thread_view hstep
      intro t d hd s hsd
      have hd' : (st.threads.set tid c')[t]? = some d := hd
      rw [List.getElem?_set] at hd'
      by_cases htt : tid = t
      · subst htt
        rw [if_pos rfl] at hd'
        by_cases hlen : tid < st.threads.length
        · rw [if_pos hlen] at hd'
          cases hd'
          exact hs tid c hc s (step_sites c hthread s hsd)
        · rw [if_neg hlen] at hd'
          cases hd'
      · rw [if_neg htt] at hd'
        exact hs t d hd' s hsd
  | Release i =>
      obtain ⟨_, _, _, rfl⟩ := release_view hstep
      intro t d hd s hsd
      have hd' : (release i st.threads)[t]? = some d := hd
      rw [release_nth] at hd'
      cases hc : st.threads[t]? with
      | none => simp [hc] at hd'
      | some c =>
          rw [hc] at hd'
          simp only [Option.map_some, Option.some.injEq] at hd'
          subst hd'
          cases hw : waits_at i c with
          | false =>
              rw [release_one_other _ _ hw] at hsd
              exact hs t c hc s hsd
          | true =>
              obtain ⟨value, fn, hat⟩ := waits_at_true.mp hw
              rw [release_one_waiting _ _ hat] at hsd
              exact hs t c hc s (resume_sites c _ hat s hsd)

/-- Every member of a group reached the instance as a collective of the
kernel, under the label of its own class. -/
theorem scoped_groups_of {N : Nat} {scope : Nat → Nat → Nat} {k : Code} {input : Nat → Nat}
    {st : State} {trace : List Event} {last : State}
    (hexec : execution input st trace last) :
    scoped_state N scope k st.threads →
    ∀ i group, Event.Sync i group ∈ trace →
      ∀ t ∈ group, ∃ s0 ∈ sites k, i.1 = place_site N scope t s0 := by
  induction hexec with
  | execution_refl st => intro _ i group hin; cases hin
  | execution_step a st e st' trace last hstep _ ih =>
      intro hs i group hin t ht
      have ih' := ih (advance_scoped hstep hs)
      cases a with
      | Thread tid =>
          obtain ⟨c, o, m', c', _, _, rfl, _⟩ := thread_view hstep
          cases o with
          | none => exact ih' i group hin t ht
          | some o =>
              have hin' : Event.Sync i group ∈ trace := by simpa [emit_event] using hin
              exact ih' i group hin' t ht
      | Release y =>
          obtain ⟨_, _, rfl, _⟩ := release_view hstep
          simp only [emit_event, List.mem_cons] at hin
          rcases hin with heq | hin
          · cases heq
            obtain ⟨c, hc, hw⟩ := select_spec.mp ht
            exact hs t c hc i.1 (reach_sites c (waits_at_reaches hw))
          · exact ih' i group hin t ht

/-- A group never leaves its class: its instance is a collective `s0` of
the kernel under the label of one class `k`, and every member is of that
class. -/
theorem scoped_groups_class {N : Nat} {scope : Nat → Nat → Nat} {c : Code}
    {input : Nat → Nat} {trace : List Event} {last : State} (hb : bounded N scope)
    (hexec : execution input (initial (launch N scope c)) trace last) :
    ∀ i group, Event.Sync i group ∈ trace →
      ∃ s0 ∈ sites c, ∃ k, i.1 = ⟨scoped_label N s0.n k, s0.sync, s0.full⟩ ∧
        ∀ t ∈ group, t < N ∧ scope s0.n t = k := by
  intro i group hin
  obtain ⟨hne, _, hbound⟩ := execution_groups_valid hexec i group hin
  have hscoped := scoped_groups_of hexec (scoped_launch N scope c) i group hin
  have hlt : ∀ t ∈ group, t < N := by
    intro t ht
    have := hbound t ht
    simpa [initial, launch_length] using this
  cases group with
  | nil => exact absurd rfl hne
  | cons t0 rest =>
      obtain ⟨s0, hs0, hi⟩ := hscoped t0 (List.mem_cons_self ..)
      refine ⟨s0, hs0, scope s0.n t0, hi, ?_⟩
      intro t ht
      obtain ⟨s1, _, hi1⟩ := hscoped t ht
      have ht0 := hlt t0 (List.mem_cons_self ..)
      have hsame : place_site N scope t0 s0 = place_site N scope t s1 := hi.symm.trans hi1
      simp only [place_site, Site.mk.injEq] at hsame
      obtain ⟨hnn, hk⟩ := scoped_label_inj (hb s0.n t0 ht0) (hb s1.n t (hlt t ht)) hsame.1
      rw [← hnn] at hk
      exact ⟨hlt t ht, hk.symm⟩

/-! Complete participation. -/

theorem mem_groups_at {i : Instance} {group : List Nat} {trace : List Event} :
    group ∈ groups_at i trace ↔ Event.Sync i group ∈ trace := by
  induction trace with
  | nil => simp [groups_at]
  | cons e rest ih =>
      cases e with
      | Memory o => simp [groups_at, ih]
      | Link actors => simp [groups_at, ih]
      | Sync j g =>
          simp only [groups_at, List.mem_cons, Event.Sync.injEq]
          by_cases hij : i = j
          · subst hij
            have hb : instance_eqb i i = true := instance_eqb_true.mpr rfl
            rw [hb, if_pos rfl, List.mem_cons, ih]
            constructor
            · rintro (h | h)
              · exact Or.inl ⟨rfl, h⟩
              · exact Or.inr h
            · rintro (⟨_, h⟩ | h)
              · exact Or.inl h
              · exact Or.inr h
          · have hb : instance_eqb i j = false := instance_eqb_false.mpr hij
            rw [hb]
            simp only [Bool.false_eq_true, if_false]
            rw [ih]
            constructor
            · intro h; exact Or.inr h
            · rintro (⟨h, _⟩ | h)
              · exact absurd h hij
              · exact h

/-- Condition 2 for a launch, in its strict form: the group of every
collective is the whole class, every thread of the warp for a warp
primitive, of the block for a block barrier. -/
def ScopedParticipation (N : Nat) (scope : Nat → Nat → Nat) (c : Code)
    (trace : List Event) : Prop :=
  ∀ i group, Event.Sync i group ∈ trace →
    ∃ s0 ∈ sites c, ∃ k, k < N ∧ i.1 = ⟨scoped_label N s0.n k, s0.sync, s0.full⟩ ∧
      ∀ t, t ∈ group ↔ t < N ∧ scope s0.n t = k

/-- It is checked on the reference execution only: an execution with the
reference's groups has complete participation when the reference has. -/
theorem scoped_participation_transfers {N : Nat} {scope : Nat → Nat → Nat} {c : Code}
    {reference_trace trace : List Event}
    (hgroups : ∀ i, groups_at i reference_trace = groups_at i trace)
    (h : ScopedParticipation N scope c reference_trace) :
    ScopedParticipation N scope c trace := by
  intro i group hin
  apply h i group
  rw [← mem_groups_at, hgroups i]
  exact mem_groups_at.mpr hin

/-- A check for complete participation. -/
def complete_group (N : Nat) (scope : Nat → Nat → Nat) (sites0 : List Site) (i : Instance)
    (group : List Nat) : Bool :=
  sites0.any fun s0 =>
    (List.range N).any fun k =>
      decide (i.1 = ⟨scoped_label N s0.n k, s0.sync, s0.full⟩) &&
      group.all (fun t => decide (t < N)) &&
      (List.range N).all (fun t => group.contains t == decide (scope s0.n t = k))

def scoped_complete (N : Nat) (scope : Nat → Nat → Nat) (c : Code) (trace : List Event) :
    Bool :=
  trace.all fun e =>
    match e with
    | Event.Sync i group => complete_group N scope (sites c) i group
    | _ => true

theorem scoped_complete_sound {N : Nat} {scope : Nat → Nat → Nat} {c : Code}
    {trace : List Event} (h : scoped_complete N scope c trace = true) :
    ScopedParticipation N scope c trace := by
  intro i group hin
  have hg := List.all_eq_true.mp h _ hin
  simp only [complete_group, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hg
  obtain ⟨s0, hs0, k, hk, ⟨hi, hlt⟩, hall⟩ := hg
  refine ⟨s0, hs0, k, hk, hi, ?_⟩
  intro t
  constructor
  · intro ht
    have htN := hlt t ht
    have := hall t htN
    have hc : group.contains t = true := by simpa using ht
    rw [hc] at this
    exact ⟨htN, by simpa using this.symm⟩
  · rintro ⟨htN, hk⟩
    have := hall t htN
    have hd : decide (scope s0.n t = k) = true := by simpa using hk
    rw [hd] at this
    simpa using this

/-! Threads that no collective joins are never ordered. -/

/-- Each collective and each link of the trace involves threads of one
class of `P` only. -/
def classed (P : Nat → Nat) (trace : List Event) : Prop :=
  (∀ i group, Event.Sync i group ∈ trace → ∀ t ∈ group, ∀ u ∈ group, P t = P u) ∧
  (∀ actors, Event.Link actors ∈ trace → ∀ t ∈ actors, ∀ u ∈ actors, P t = P u)

theorem involves_class {P : Nat → Nat} {trace : List Event} (hc : classed P trace)
    {e : Event} (he : e ∈ trace) {t u : Nat} (ht : involves e t) (hu : involves e u) :
    P t = P u := by
  cases e with
  | Memory o =>
      have ht' : o.access.av_owner = t := ht
      have hu' : o.access.av_owner = u := hu
      rw [← ht', ← hu']
  | Sync i group => exact hc.1 i group he t ht.2 u hu.2
  | Link actors => exact hc.2 actors he t ht u hu

/-- Happens-before stays inside a class. -/
theorem hb_class {P : Nat → Nat} {trace : List Event} (hc : classed P trace) {i j : Nat}
    (h : hb trace i j) :
    ∀ e f t u, trace[i]? = some e → trace[j]? = some f → involves e t → involves f u →
      P t = P u := by
  induction h with
  | single hstep =>
      intro e f t u he hf ht hu
      obtain ⟨_, e', f', w, he', hf', hw1, hw2⟩ := hstep
      rw [he] at he'
      rw [hf] at hf'
      cases he'
      cases hf'
      exact (involves_class hc (List.mem_of_getElem? he) ht hw1).trans
        (involves_class hc (List.mem_of_getElem? hf) hw2 hu)
  | tail _ hstep ih =>
      intro e f t u he hf ht hu
      obtain ⟨_, e', f', w, he', hf', hw1, hw2⟩ := hstep
      rw [hf] at hf'
      cases hf'
      exact (ih e e' t w he he' ht hw1).trans
        (involves_class hc (List.mem_of_getElem? hf) hw2 hu)

/-- Without a race, two accesses that conflict are of one class. -/
theorem drf_within_class {P : Nat → Nat} {trace : List Event} (hc : classed P trace)
    (hdrf : MemDRF trace) {i j : Nat} {e f : Observation}
    (hi : trace[i]? = some (Event.Memory e)) (hj : trace[j]? = some (Event.Memory f))
    (hconf : Conflict e.access f.access) :
    P e.access.av_owner = P f.access.av_owner := by
  rcases hdrf i j e f hi hj hconf with h | h
  · exact hb_class hc h _ _ _ _ hi hj rfl rfl
  · exact (hb_class hc h _ _ _ _ hj hi rfl rfl).symm

/-- A trace of the model of `Model` has no link. -/
theorem execution_no_link {input : Nat → Nat} {st : State} {trace : List Event}
    {last : State} (hexec : execution input st trace last) :
    ∀ actors, Event.Link actors ∉ trace := by
  induction hexec with
  | execution_refl st => intro actors hin; cases hin
  | execution_step a st e st' trace last hstep _ ih =>
      intro actors hin
      cases a with
      | Thread tid =>
          obtain ⟨c, o, m', c', _, _, rfl, _⟩ := thread_view hstep
          cases o with
          | none => exact ih actors hin
          | some o =>
              have hin' : Event.Link actors ∈ trace := by simpa [emit_event] using hin
              exact ih actors hin'
      | Release y =>
          obtain ⟨_, _, rfl, _⟩ := release_view hstep
          have hin' : Event.Link actors ∈ trace := by simpa [emit_event] using hin
          exact ih actors hin'

/-- If every class of every collective of the kernel lies inside one class
of `P`, a launch orders no two threads of different classes of `P`. -/
theorem launch_classed {N : Nat} {scope : Nat → Nat → Nat} {c : Code} {P : Nat → Nat}
    {input : Nat → Nat} {trace : List Event} {last : State} (hb : bounded N scope)
    (hP : ∀ s ∈ sites c, ∀ t u, t < N → u < N → scope s.n t = scope s.n u → P t = P u)
    (hexec : execution input (initial (launch N scope c)) trace last) :
    classed P trace := by
  refine ⟨?_, fun actors hin => absurd hin (execution_no_link hexec actors)⟩
  intro i group hin t ht u hu
  obtain ⟨s0, hs0, k, _, hk⟩ := scoped_groups_class hb hexec i group hin
  exact hP s0 hs0 t u (hk t ht).1 (hk u hu).1 ((hk t ht).2.trans (hk u hu).2.symm)

/-- Such a launch, if it has no race, has no conflict between two classes
of `P`: nothing could order the two accesses. -/
theorem launch_drf_within {N : Nat} {scope : Nat → Nat → Nat} {c : Code} {P : Nat → Nat}
    {input : Nat → Nat} {trace : List Event} {last : State} (hb : bounded N scope)
    (hP : ∀ s ∈ sites c, ∀ t u, t < N → u < N → scope s.n t = scope s.n u → P t = P u)
    (hexec : execution input (initial (launch N scope c)) trace last)
    (hdrf : MemDRF trace) {i j : Nat} {e f : Observation}
    (hi : trace[i]? = some (Event.Memory e)) (hj : trace[j]? = some (Event.Memory f))
    (hconf : Conflict e.access f.access) :
    P e.access.av_owner = P f.access.av_owner :=
  drf_within_class (launch_classed hb hP hexec) hdrf hi hj hconf

end WarpDRF
