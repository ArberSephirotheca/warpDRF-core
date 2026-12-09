import WarpDRF.Async

/-
Agreement for the reference with asynchronous copies: every completed
execution of `aadvance`, under any schedule, is a reordering of a completed
memory-DRF one. The argument is the one of `Agree`, with the commutation of
the steps of threads at asynchronous statements and of copies in flight.
-/

namespace WarpDRF

open Mode Code

/-! Agents. -/

theorem agent_ge (n tid dst : Nat) : n ≤ agent n tid dst :=
  Nat.le_trans (Nat.le_add_right n tid) (Nat.le_add_right _ _)

theorem agent_inj {n t u d d' : Nat} (ht : t < n) (hu : u < n)
    (h : agent n t d = agent n u d') : t = u ∧ d = d' := by
  unfold agent at h
  have h1 : t + n * d = u + n * d' := by omega
  have h2 : (t + n * d) % n = (u + n * d') % n := by rw [h1]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht,
    Nat.mod_eq_of_lt hu] at h2
  subst h2
  have h3 : n * d = n * d' := by omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) h3⟩

/-! Copies of one thread. -/

theorem set_flights_same (tid : Nat) (fs : List Flight) (flights : Nat → List Flight) :
    set_flights tid fs flights tid = fs := by
  simp [set_flights]

theorem set_flights_other {tid u : Nat} (fs : List Flight) (flights : Nat → List Flight)
    (h : u ≠ tid) : set_flights tid fs flights u = flights u := by
  simp [set_flights, h]

theorem set_flights_comm {t u : Nat} (a b : List Flight) (flights : Nat → List Flight)
    (h : t ≠ u) :
    set_flights t a (set_flights u b flights) = set_flights u b (set_flights t a flights) := by
  funext w
  simp only [set_flights]
  by_cases h1 : w = t
  · subst h1; simp [h]
  · simp [h1]

theorem set_flights_set (t : Nat) (a b : List Flight) (flights : Nat → List Flight) :
    set_flights t a (set_flights t b flights) = set_flights t a flights := by
  funext w
  simp only [set_flights]
  by_cases h1 : w = t <;> simp [h1]

theorem find_flight_mem {d : Nat} {fs : List Flight} {fl : Flight}
    (h : find_flight d fs = some fl) : fl ∈ fs ∧ fl.dst = d := by
  unfold find_flight at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem find_flight_any {d : Nat} {fs : List Flight} {fl : Flight}
    (h : find_flight d fs = some fl) : fs.any (fun f => f.dst == d) = true := by
  obtain ⟨hin, hd⟩ := find_flight_mem h
  exact List.any_eq_true.mpr ⟨fl, hin, by simp [hd]⟩

theorem find_flight_set_phase_ne {d d' : Nat} (p : Phase) (fs : List Flight) (h : d' ≠ d) :
    find_flight d' (set_phase d p fs) = find_flight d' fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      have ih' : List.find? (fun f => f.dst == d') (set_phase d p fs) =
          List.find? (fun f => f.dst == d') fs := ih
      have hcons : set_phase d p (f :: fs) =
          (if f.dst = d then { f with phase := p } else f) :: set_phase d p fs := rfl
      show List.find? (fun f => f.dst == d') (set_phase d p (f :: fs)) =
        List.find? (fun f => f.dst == d') (f :: fs)
      rw [hcons, List.find?_cons, List.find?_cons, ih']
      by_cases hf : f.dst = d
      · have hdd : (d == d') = false := by simpa using Ne.symm h
        simp [hf, hdd]
      · simp [hf]

theorem set_phase_comm {d d' : Nat} (p p' : Phase) (fs : List Flight) (h : d ≠ d') :
    set_phase d p (set_phase d' p' fs) = set_phase d' p' (set_phase d p fs) := by
  unfold set_phase
  simp only [List.map_map]
  apply List.map_congr_left
  intro f _
  simp only [Function.comp]
  by_cases h1 : f.dst = d
  · have h2 : ¬ f.dst = d' := fun e => h (h1.symm.trans e)
    simp [h1, h]
  · by_cases h2 : f.dst = d'
    · simp [h2, Ne.symm h]
    · simp [h1, h2]

theorem set_phase_append (d : Nat) (p : Phase) (fs gs : List Flight) :
    set_phase d p (fs ++ gs) = set_phase d p fs ++ set_phase d p gs := by
  simp [set_phase]

theorem set_phase_single_ne {d : Nat} (p : Phase) {fl : Flight} (h : fl.dst ≠ d) :
    set_phase d p [fl] = [fl] := by
  simp [set_phase, h]

theorem any_dst_set_phase (d d' : Nat) (p : Phase) (fs : List Flight) :
    (set_phase d p fs).any (fun f => f.dst == d') = fs.any (fun f => f.dst == d') := by
  unfold set_phase
  rw [List.any_map]
  congr 1
  funext f
  simp only [Function.comp]
  by_cases h : f.dst = d <;> simp [h]

theorem find_flight_append {d : Nat} {fs : List Flight} {fl : Flight} (gs : List Flight)
    (h : find_flight d fs = some fl) : find_flight d (fs ++ gs) = some fl := by
  unfold find_flight at h ⊢
  simp [List.find?_append, h]

theorem find_flight_filter {d : Nat} {fs : List Flight} {fl : Flight} (q : Flight → Bool)
    (hf : find_flight d fs = some fl) (hq : q fl = true) :
    find_flight d (fs.filter q) = some fl := by
  induction fs with
  | nil => cases hf
  | cons f fs ih =>
      have hf' : List.find? (fun f => f.dst == d) (f :: fs) = some fl := hf
      have ih' : List.find? (fun f => f.dst == d) fs = some fl →
          List.find? (fun f => f.dst == d) (fs.filter q) = some fl := ih
      show List.find? (fun f => f.dst == d) ((f :: fs).filter q) = some fl
      rw [List.find?_cons] at hf'
      by_cases hd : f.dst = d
      · simp only [hd, beq_self_eq_true, Option.some.injEq] at hf'
        subst hf'
        rw [List.filter_cons_of_pos hq, List.find?_cons]
        simp [hd]
      · have hfd : (f.dst == d) = false := by simpa using hd
        simp only [hfd] at hf'
        by_cases hqf : q f = true
        · rw [List.filter_cons_of_pos hqf, List.find?_cons]
          simp only [hfd]
          exact ih' hf'
        · rw [List.filter_cons_of_neg hqf]
          exact ih' hf'

theorem find_flight_map_commit (d : Nat) (fs : List Flight) :
    find_flight d (fs.map commit_flight) = (find_flight d fs).map commit_flight := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      have ih' : List.find? (fun f => f.dst == d) (fs.map commit_flight) =
          (List.find? (fun f => f.dst == d) fs).map commit_flight := ih
      show List.find? (fun f => f.dst == d) (commit_flight f :: fs.map commit_flight) =
        (List.find? (fun f => f.dst == d) (f :: fs)).map commit_flight
      rw [List.find?_cons, List.find?_cons, ih']
      have hdst : (commit_flight f).dst = f.dst := rfl
      rw [hdst]
      cases f.dst == d <;> rfl

theorem set_phase_none {d : Nat} (p : Phase) {fs : List Flight}
    (h : ∀ f, f ∈ fs → f.dst ≠ d) : set_phase d p fs = fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      have hcons : set_phase d p (f :: fs) =
          (if f.dst = d then { f with phase := p } else f) :: set_phase d p fs := rfl
      rw [hcons, if_neg (h f (by simp)), ih (fun g hg => h g (List.mem_cons_of_mem _ hg))]

/-- Updating a phase and keeping the copies that satisfy a condition on
something else commute. -/
theorem set_phase_filter (d : Nat) (p : Phase) (q : Flight → Bool) (fs : List Flight)
    (hq : ∀ f : Flight, q { f with phase := p } = q f) :
    (set_phase d p fs).filter q = set_phase d p (fs.filter q) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      have hcons : set_phase d p (f :: fs) =
          (if f.dst = d then { f with phase := p } else f) :: set_phase d p fs := rfl
      have hq' : q (if f.dst = d then { f with phase := p } else f) = q f := by
        by_cases h : f.dst = d
        · rw [if_pos h]; exact hq f
        · rw [if_neg h]
      rw [hcons]
      by_cases hqf : q f = true
      · rw [List.filter_cons_of_pos (by rw [hq']; exact hqf), List.filter_cons_of_pos hqf, ih]
        rfl
      · rw [List.filter_cons_of_neg (by rw [hq']; exact hqf), List.filter_cons_of_neg hqf, ih]

theorem set_phase_map_commit (d : Nat) (p : Phase) (fs : List Flight) :
    (set_phase d p fs).map commit_flight = set_phase d p (fs.map commit_flight) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      have hcons : set_phase d p (f :: fs) =
          (if f.dst = d then { f with phase := p } else f) :: set_phase d p fs := rfl
      have hcons' : set_phase d p (commit_flight f :: fs.map commit_flight) =
          (if (commit_flight f).dst = d then { commit_flight f with phase := p }
            else commit_flight f) :: set_phase d p (fs.map commit_flight) := rfl
      rw [hcons, List.map_cons, List.map_cons, hcons', ih]
      have hdst : (commit_flight f).dst = f.dst := rfl
      rw [hdst]
      by_cases h : f.dst = d
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h]

/-- A thread has at most one copy in flight per destination. -/
def one_per_dst (fs : List Flight) : Prop :=
  ∀ f, f ∈ fs → ∀ g, g ∈ fs → f.dst = g.dst → f = g

theorem set_phase_one_per_dst (d : Nat) (p : Phase) {fs : List Flight}
    (hone : one_per_dst fs) : one_per_dst (set_phase d p fs) := by
  intro f hf g hg hfg
  obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
  have key : ∀ x : Flight, (if x.dst = d then { x with phase := p } else x).dst = x.dst := by
    intro x
    split <;> rfl
  have hfg' : (if f0.dst = d then { f0 with phase := p } else f0).dst =
      (if g0.dst = d then { g0 with phase := p } else g0).dst := hfg
  rw [key, key] at hfg'
  rw [hone f0 hf0 g0 hg0 hfg']

/-! Steps of a copy. -/

theorem copy_step_view {input : Nat → Nat} {m : Mem} {owner dst : Nat} {land : Bool}
    {fs : List Flight} {o : Observation} {fs' : List Flight}
    (h : copy_step input m owner dst land fs = some (o, fs')) :
    ∃ fl p, find_flight dst fs = some fl ∧
      copy_move input m owner dst land fl = some (o, p) ∧ fs' = set_phase dst p fs := by
  unfold copy_step at h
  cases hf : find_flight dst fs with
  | none => simp [hf] at h
  | some fl =>
      cases hm : copy_move input m owner dst land fl with
      | none => simp [hf, hm] at h
      | some r =>
          obtain ⟨o', p⟩ := r
          simp only [hf, hm, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨fl, p, rfl, hm, rfl⟩

theorem copy_step_build {input : Nat → Nat} {m : Mem} {owner dst : Nat} {land : Bool}
    {fs : List Flight} {fl : Flight} {o : Observation} {p : Phase}
    (hf : find_flight dst fs = some fl)
    (hm : copy_move input m owner dst land fl = some (o, p)) :
    copy_step input m owner dst land fs = some (o, set_phase dst p fs) := by
  simp [copy_step, hf, hm]

theorem copy_move_cases {input : Nat → Nat} {m : Mem} {owner dst : Nat} {land : Bool}
    {fl : Flight} {o : Observation} {p : Phase}
    (h : copy_move input m owner dst land fl = some (o, p)) :
    (land = false ∧ fl.phase = Phase.issued ∧
      o = ⟨av_read owner fl.src, load input m fl.src⟩ ∧
      p = Phase.fetched (load input m fl.src)) ∨
    (land = true ∧ ∃ v, fl.phase = Phase.fetched v ∧
      o = ⟨av_write owner dst, v⟩ ∧ p = Phase.landed) := by
  unfold copy_move at h
  cases land <;> cases hp : fl.phase <;> simp [hp] at h
  · exact Or.inl ⟨rfl, rfl, h.1.symm, h.2.symm⟩
  · exact Or.inr ⟨rfl, _, rfl, h.1.symm, h.2.symm⟩

theorem copy_move_owner {input : Nat → Nat} {m : Mem} {owner dst : Nat} {land : Bool}
    {fl : Flight} {o : Observation} {p : Phase}
    (h : copy_move input m owner dst land fl = some (o, p)) : o.access.av_owner = owner := by
  rcases copy_move_cases h with ⟨_, _, rfl, _⟩ | ⟨_, v, _, rfl, _⟩ <;> rfl

theorem copy_move_readable {input : Nat → Nat} {m : Mem} {owner dst : Nat} {land : Bool}
    {fl : Flight} {o : Observation} {p : Phase}
    (h : copy_move input m owner dst land fl = some (o, p)) : readable input m (some o) := by
  rcases copy_move_cases h with ⟨_, _, rfl, _⟩ | ⟨_, v, _, rfl, _⟩
  · simp [readable, av_read]
  · simp [readable, av_write]

/-- A step of a copy replays on any memory that holds the value it read. -/
theorem copy_move_replay {input : Nat → Nat} {m : Mem} {owner dst : Nat} {land : Bool}
    {fl : Flight} {o : Observation} {p : Phase} (m' : Mem)
    (h : copy_move input m owner dst land fl = some (o, p))
    (hr : readable input m' (some o)) :
    copy_move input m' owner dst land fl = some (o, p) := by
  rcases copy_move_cases h with ⟨rfl, hp, rfl, rfl⟩ | ⟨rfl, v, hp, rfl, rfl⟩
  · have hv : load input m' fl.src = load input m fl.src := by
      simpa [readable, av_read] using hr
    simp [copy_move, hp, hv]
  · simp [copy_move, hp]

theorem copy_move_enabled {input : Nat → Nat} {m : Mem} {owner dst : Nat} {land : Bool}
    {fl : Flight} {o : Observation} {p : Phase} (m' : Mem)
    (h : copy_move input m owner dst land fl = some (o, p)) :
    ∃ o' p', copy_move input m' owner dst land fl = some (o', p') := by
  rcases copy_move_cases h with ⟨rfl, hp, _, _⟩ | ⟨rfl, v, hp, _, _⟩
  · exact ⟨⟨av_read owner fl.src, load input m' fl.src⟩,
      Phase.fetched (load input m' fl.src), by simp [copy_move, hp]⟩
  · exact ⟨⟨av_write owner dst, v⟩, Phase.landed, by simp [copy_move, hp]⟩

theorem copy_move_congr {input : Nat → Nat} {m : Mem} {owner dst : Nat} {land : Bool}
    {fl fl' : Flight} (hp : fl'.phase = fl.phase) (hs : fl'.src = fl.src) :
    copy_move input m owner dst land fl' = copy_move input m owner dst land fl := by
  unfold copy_move
  rw [hp, hs]

theorem copy_move_unlanded {input : Nat → Nat} {m : Mem} {owner dst : Nat} {land : Bool}
    {fl : Flight} {o : Observation} {p : Phase}
    (h : copy_move input m owner dst land fl = some (o, p)) : fl.phase ≠ Phase.landed := by
  rcases copy_move_cases h with ⟨_, hp, _, _⟩ | ⟨_, v, hp, _, _⟩ <;> rw [hp] <;> simp

/-- The two steps of one copy are never both enabled. -/
theorem copy_move_one {input : Nat → Nat} {m m' : Mem} {owner dst : Nat} {land land' : Bool}
    {fl : Flight} {o o' : Observation} {p p' : Phase}
    (h : copy_move input m owner dst land fl = some (o, p))
    (h' : copy_move input m' owner dst land' fl = some (o', p')) : land = land' := by
  rcases copy_move_cases h with ⟨rfl, hp, _, _⟩ | ⟨rfl, v, hp, _, _⟩ <;>
    rcases copy_move_cases h' with ⟨rfl, hp', _, _⟩ | ⟨rfl, v', hp', _, _⟩ <;>
    first | rfl | (rw [hp] at hp'; cases hp')

/-! Threads at asynchronous statements. -/

theorem at_async_not_collective : ∀ (c : Code) {op : AsyncOp},
    at_async c = some op → at_collective c = none := by
  intro c
  induction c with
  | Seq first rest ih1 _ =>
      intro op h
      simp only [at_async] at h
      simp only [at_collective]
      exact ih1 h
  | Iter k rest body ih1 _ =>
      intro op h
      simp only [at_async] at h
      simp only [at_collective, ih1 h]
  | Issue _ _ => intro op _; rfl
  | Commit => intro op _; rfl
  | Await _ => intro op _; rfl
  | _ => intro op h; simp [at_async] at h

theorem at_async_not_waiting (i : Instance) {c : Code} {op : AsyncOp}
    (h : at_async c = some op) : waits_at i c = false := by
  simp [waits_at, at_async_not_collective c h]

theorem pass_async_reach : ∀ (c : Code) (s : Site) (v : List Nat),
    reach (pass_async c) s v = reach c s v := by
  intro c
  induction c with
  | Seq first rest ih1 _ => intro s v; simp only [pass_async, reach, ih1]
  | Iter k rest body ih1 _ =>
      intro s v
      cases v with
      | nil => simp only [pass_async, reach]
      | cons j v' => simp only [pass_async, reach, ih1]
  | Issue _ _ => intro s v; simp only [pass_async, reach]
  | Commit => intro s v; simp only [pass_async, reach]
  | Await _ => intro s v; simp only [pass_async, reach]
  | _ => intro s v; rfl

theorem async_step_cases {n tid : Nat} {op : AsyncOp} {fs : List Flight}
    {actors : List Nat} {fs' : List Flight}
    (h : async_step n tid op fs = some (actors, fs')) :
    (∃ dst src d s, op = AsyncOp.issue dst src ∧ n_step tid dst = some d ∧
      n_step tid src = some s ∧ fs.any (fun f => f.dst == d) = false ∧
      actors = [tid, agent n tid d] ∧ fs' = fs ++ [⟨d, s, Phase.issued, none⟩]) ∨
    (op = AsyncOp.commit ∧ actors = [tid] ∧ fs' = fs.map commit_flight) ∨
    (∃ k, op = AsyncOp.await k ∧
      (fs.filter (awaited k)).all (fun f => f.phase == Phase.landed) = true ∧
      actors = tid :: (fs.filter (awaited k)).map (fun f => agent n tid f.dst) ∧
      fs' = fs.filter (fun f => !awaited k f)) := by
  cases op with
  | issue dst src =>
      simp only [async_step] at h
      cases hd : n_step tid dst with
      | none => simp [hd] at h
      | some d =>
          cases hs : n_step tid src with
          | none => simp [hd, hs] at h
          | some s =>
              simp only [hd, hs] at h
              by_cases hany : fs.any (fun f => f.dst == d) = true
              · simp [hany] at h
              · simp only [hany, Bool.false_eq_true, if_false, Option.some.injEq,
                  Prod.mk.injEq] at h
                exact Or.inl ⟨dst, src, d, s, rfl, hd, hs, by simpa using hany,
                  h.1.symm, h.2.symm⟩
  | commit =>
      simp only [async_step, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr (Or.inl ⟨rfl, h.1.symm, h.2.symm⟩)
  | await k =>
      simp only [async_step] at h
      by_cases hall : (fs.filter (awaited k)).all (fun f => f.phase == Phase.landed) = true
      · simp only [hall, if_true, Option.some.injEq, Prod.mk.injEq] at h
        exact Or.inr (Or.inr ⟨k, rfl, hall, h.1.symm, h.2.symm⟩)
      · simp [hall] at h

/-- The actors of a link are the thread and agents of the thread. -/
theorem async_actors {n tid : Nat} {op : AsyncOp} {fs : List Flight}
    {actors : List Nat} {fs' : List Flight}
    (h : async_step n tid op fs = some (actors, fs')) :
    ∀ x ∈ actors, x = tid ∨ ∃ d, x = agent n tid d := by
  intro x hx
  rcases async_step_cases h with ⟨_, _, d, _, _, _, _, _, rfl, _⟩ | ⟨_, rfl, _⟩ |
    ⟨k, _, _, rfl, _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨d, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact Or.inl hx
  · simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨f, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨f.dst, rfl⟩

theorem async_actors_other {n t u : Nat} {op : AsyncOp} {fs : List Flight}
    {actors : List Nat} {fs' : List Flight} (ht : t < n) (hu : u < n) (htu : t ≠ u)
    (h : async_step n t op fs = some (actors, fs')) :
    u ∉ actors ∧ ∀ d, agent n u d ∉ actors := by
  constructor
  · intro hin
    rcases async_actors h u hin with rfl | ⟨d, rfl⟩
    · exact htu rfl
    · have := agent_ge n t d
      omega
  · intro d hin
    rcases async_actors h _ hin with heq | ⟨d', heq⟩
    · have := agent_ge n u d
      omega
    · exact htu (agent_inj hu ht heq).1.symm

/-- A step of a thread at an asynchronous statement leaves each of its
copies that can step able to make the same step. -/
theorem copy_move_after_async {input : Nat → Nat} {m : Mem} {owner : Nat} {l : Bool}
    {o : Observation} {p : Phase} {n t : Nat} {op : AsyncOp} {fs : List Flight}
    {actors : List Nat} {fs' : List Flight} {d : Nat} {fl : Flight}
    (h : async_step n t op fs = some (actors, fs'))
    (hf : find_flight d fs = some fl)
    (hm : copy_move input m owner d l fl = some (o, p)) :
    ∃ fl', find_flight d fs' = some fl' ∧ copy_move input m owner d l fl' = some (o, p) := by
  rcases async_step_cases h with ⟨_, _, d0, s0, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨k, _, hall, _, rfl⟩
  · exact ⟨fl, find_flight_append _ hf, hm⟩
  · refine ⟨commit_flight fl, ?_, ?_⟩
    · rw [find_flight_map_commit, hf]
      rfl
    · exact (copy_move_congr (fl' := commit_flight fl) (fl := fl) rfl rfl).trans hm
  · refine ⟨fl, find_flight_filter _ hf ?_, hm⟩
    show (!awaited k fl) = true
    cases haw : awaited k fl with
    | false => rfl
    | true =>
        have hin : fl ∈ fs.filter (awaited k) :=
          List.mem_filter.mpr ⟨(find_flight_mem hf).1, haw⟩
        have := List.all_eq_true.mp hall fl hin
        exact absurd (by simpa using this) (copy_move_unlanded hm)

/-- A step of a thread at an asynchronous statement and a step of one of its
copies commute: an issue or a commit leaves the copy as it is, and an await
is not enabled while a copy it waits for can step. -/
theorem async_step_after_copy {n t : Nat} {op : AsyncOp} {fs : List Flight}
    {actors : List Nat} {fs' : List Flight} {d : Nat} {fl : Flight} (p : Phase)
    (hone : one_per_dst fs)
    (h : async_step n t op fs = some (actors, fs'))
    (hf : find_flight d fs = some fl) (hp : fl.phase ≠ Phase.landed) :
    async_step n t op (set_phase d p fs) = some (actors, set_phase d p fs') := by
  rcases async_step_cases h with ⟨dst, src, d0, s0, rfl, hd, hs, hany, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨k, rfl, hall, rfl, rfl⟩
  · have hne : d0 ≠ d := by
      intro heq
      subst heq
      rw [find_flight_any hf] at hany
      cases hany
    rw [set_phase_append, set_phase_single_ne p (fl := ⟨d0, s0, Phase.issued, none⟩) hne]
    simp [async_step, hd, hs, any_dst_set_phase, hany]
  · simp only [async_step]
    rw [set_phase_map_commit]
  · have hA : (set_phase d p fs).filter (awaited k) = fs.filter (awaited k) := by
      rw [set_phase_filter d p (awaited k) fs (fun _ => rfl)]
      apply set_phase_none
      intro f hfin hfd
      have heq : f = fl := hone f (List.mem_filter.mp hfin).1 fl (find_flight_mem hf).1
        (hfd.trans (find_flight_mem hf).2.symm)
      rw [heq] at hfin
      have := List.all_eq_true.mp hall fl hfin
      exact hp (by simpa using this)
    have hB := set_phase_filter d p (fun f => !awaited k f) fs (fun _ => rfl)
    simp only [async_step]
    rw [hA, hB, if_pos hall]

theorem async_actors_fresh {n t : Nat} {op : AsyncOp} {fs : List Flight}
    {actors : List Nat} {fs' : List Flight} {d : Nat} {fl : Flight} (ht : t < n)
    (hone : one_per_dst fs)
    (h : async_step n t op fs = some (actors, fs'))
    (hf : find_flight d fs = some fl) (hp : fl.phase ≠ Phase.landed) :
    agent n t d ∉ actors := by
  intro hin
  rcases async_step_cases h with ⟨_, _, d0, s0, _, _, _, hany, rfl, _⟩ | ⟨_, rfl, _⟩ |
    ⟨k, _, hall, rfl, _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
    rcases hin with heq | heq
    · have := agent_ge n t d
      omega
    · have hd : d = d0 := (agent_inj ht ht heq).2
      subst hd
      rw [find_flight_any hf] at hany
      cases hany
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
    have := agent_ge n t d
    omega
  · simp only [List.mem_cons, List.mem_map] at hin
    rcases hin with heq | ⟨f, hfin, heq⟩
    · have := agent_ge n t d
      omega
    · have hd : f.dst = d := (agent_inj ht ht heq).2
      have hfl : f = fl := hone f (List.mem_filter.mp hfin).1 fl (find_flight_mem hf).1
        (hd.trans (find_flight_mem hf).2.symm)
      rw [hfl] at hfin
      have := List.all_eq_true.mp hall fl hfin
      exact hp (by simpa using this)

theorem async_step_one_per_dst {n tid : Nat} {op : AsyncOp} {fs : List Flight}
    {actors : List Nat} {fs' : List Flight}
    (h : async_step n tid op fs = some (actors, fs')) (hone : one_per_dst fs) :
    one_per_dst fs' := by
  rcases async_step_cases h with ⟨_, _, d0, s0, _, _, _, hany, _, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨k, _, _, _, rfl⟩
  · intro f hf g hg hfg
    have hnot : ∀ x, x ∈ fs → x.dst ≠ d0 := by
      intro x hx hxd
      have hx' : fs.any (fun f => f.dst == d0) = true :=
        List.any_eq_true.mpr ⟨x, hx, by simp [hxd]⟩
      rw [hx'] at hany
      cases hany
    rcases List.mem_append.mp hf with hf1 | hf1 <;>
      rcases List.mem_append.mp hg with hg1 | hg1
    · exact hone f hf1 g hg1 hfg
    · have hg2 : g = ⟨d0, s0, Phase.issued, none⟩ := by simpa using hg1
      rw [hg2] at hfg
      exact absurd hfg (hnot f hf1)
    · have hf2 : f = ⟨d0, s0, Phase.issued, none⟩ := by simpa using hf1
      rw [hf2] at hfg
      exact absurd hfg.symm (hnot g hg1)
    · have hf2 : f = ⟨d0, s0, Phase.issued, none⟩ := by simpa using hf1
      have hg2 : g = ⟨d0, s0, Phase.issued, none⟩ := by simpa using hg1
      rw [hf2, hg2]
  · intro f hf g hg hfg
    obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    have hfg' : f0.dst = g0.dst := hfg
    rw [hone f0 hf0 g0 hg0 hfg']
  · intro f hf g hg hfg
    exact hone f (List.mem_filter.mp hf).1 g (List.mem_filter.mp hg).1 hfg

/-! The kinds of step, and their views. -/

theorem athread_code {input : Nat → Nat} {tid : Nat} {st : AState} {e : Option Event}
    {st' : AState} (h : aadvance input (AAction.Thread tid) st = some (e, st')) :
    ∃ c, st.base.threads[tid]? = some c := by
  cases hc : st.base.threads[tid]? with
  | none => simp [aadvance, hc] at h
  | some c => exact ⟨c, rfl⟩

theorem aplain_base {input : Nat → Nat} {tid : Nat} {st : AState} {e : Option Event}
    {st' : AState} {c : Code} (hc : st.base.threads[tid]? = some c) (hat : at_async c = none)
    (h : aadvance input (AAction.Thread tid) st = some (e, st')) :
    ∃ base', advance input (Action.Thread tid) st.base = some (e, base') ∧
      st' = ⟨base', st.flights⟩ := by
  simp only [aadvance, hc, hat] at h
  cases hadv : advance input (Action.Thread tid) st.base with
  | none => simp [hadv] at h
  | some r =>
      obtain ⟨e', base'⟩ := r
      simp only [hadv, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨base', rfl, rfl⟩

theorem aplain_lift {input : Nat → Nat} {tid : Nat} {st : AState} {c : Code}
    {e : Option Event} {base' : State}
    (hc : st.base.threads[tid]? = some c) (hat : at_async c = none)
    (h : advance input (Action.Thread tid) st.base = some (e, base')) :
    aadvance input (AAction.Thread tid) st = some (e, ⟨base', st.flights⟩) := by
  simp [aadvance, hc, hat, h]

theorem aplain_view {input : Nat → Nat} {tid : Nat} {st : AState} {e : Option Event}
    {st' : AState} {c : Code} (hc : st.base.threads[tid]? = some c) (hat : at_async c = none)
    (h : aadvance input (AAction.Thread tid) st = some (e, st')) :
    ∃ o m' c', step tid input st.base.memory c = some (o, m', c') ∧
      e = o.map Event.Memory ∧
      st' = ⟨⟨m', replace_thread tid c' st.base.threads⟩, st.flights⟩ := by
  obtain ⟨base', hadv, rfl⟩ := aplain_base hc hat h
  obtain ⟨c2, o, m', c', hc2, hstep, rfl, rfl⟩ := thread_view hadv
  rw [hc] at hc2
  cases hc2
  exact ⟨o, m', c', hstep, rfl, rfl⟩

theorem aplain_build {input : Nat → Nat} {tid : Nat} {st : AState} {c : Code}
    {o : Option Observation} {m' : Mem} {c' : Code}
    (hc : st.base.threads[tid]? = some c) (hat : at_async c = none)
    (hstep : step tid input st.base.memory c = some (o, m', c')) :
    aadvance input (AAction.Thread tid) st =
      some (o.map Event.Memory,
        ⟨⟨m', replace_thread tid c' st.base.threads⟩, st.flights⟩) :=
  aplain_lift hc hat (thread_build hc hstep)

theorem aasync_view {input : Nat → Nat} {tid : Nat} {st : AState} {e : Option Event}
    {st' : AState} {c : Code} {op : AsyncOp}
    (hc : st.base.threads[tid]? = some c) (hat : at_async c = some op)
    (h : aadvance input (AAction.Thread tid) st = some (e, st')) :
    ∃ actors fs',
      async_step st.base.threads.length tid op (st.flights tid) = some (actors, fs') ∧
      e = some (Event.Link actors) ∧
      st' = ⟨⟨st.base.memory, replace_thread tid (pass_async c) st.base.threads⟩,
        set_flights tid fs' st.flights⟩ := by
  simp only [aadvance, hc, hat] at h
  cases has : async_step st.base.threads.length tid op (st.flights tid) with
  | none => simp [has] at h
  | some r =>
      obtain ⟨actors, fs'⟩ := r
      simp only [has, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨actors, fs', rfl, rfl, rfl⟩

theorem aasync_build {input : Nat → Nat} {tid : Nat} {st : AState} {c : Code}
    {op : AsyncOp} {actors : List Nat} {fs' : List Flight}
    (hc : st.base.threads[tid]? = some c) (hat : at_async c = some op)
    (h : async_step st.base.threads.length tid op (st.flights tid) = some (actors, fs')) :
    aadvance input (AAction.Thread tid) st =
      some (some (Event.Link actors),
        ⟨⟨st.base.memory, replace_thread tid (pass_async c) st.base.threads⟩,
          set_flights tid fs' st.flights⟩) := by
  simp [aadvance, hc, hat, h]

theorem arelease_base {input : Nat → Nat} {i : Instance} {st : AState} {e : Option Event}
    {st' : AState} (h : aadvance input (AAction.Release i) st = some (e, st')) :
    ∃ base', advance input (Action.Release i) st.base = some (e, base') ∧
      st' = ⟨base', st.flights⟩ := by
  simp only [aadvance] at h
  cases hadv : advance input (Action.Release i) st.base with
  | none => simp [hadv] at h
  | some r =>
      obtain ⟨e', base'⟩ := r
      simp only [hadv, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨base', rfl, rfl⟩

theorem arelease_lift {input : Nat → Nat} {i : Instance} {st : AState} {e : Option Event}
    {base' : State} (h : advance input (Action.Release i) st.base = some (e, base')) :
    aadvance input (AAction.Release i) st = some (e, ⟨base', st.flights⟩) := by
  simp [aadvance, h]

theorem arelease_view {input : Nat → Nat} {i : Instance} {st : AState} {e : Option Event}
    {st' : AState} (h : aadvance input (AAction.Release i) st = some (e, st')) :
    arrived i st.base.threads ≠ [] ∧ unknown i st.base.threads = [] ∧
    e = some (Event.Sync i (arrived i st.base.threads)) ∧
    st' = ⟨⟨st.base.memory, release i st.base.threads⟩, st.flights⟩ := by
  obtain ⟨base', hadv, rfl⟩ := arelease_base h
  obtain ⟨h1, h2, rfl, rfl⟩ := release_view hadv
  exact ⟨h1, h2, rfl, rfl⟩

theorem arelease_build {input : Nat → Nat} {i : Instance} {st : AState}
    (harrived : arrived i st.base.threads ≠ []) (hunknown : unknown i st.base.threads = []) :
    aadvance input (AAction.Release i) st =
      some (some (Event.Sync i (arrived i st.base.threads)),
        ⟨⟨st.base.memory, release i st.base.threads⟩, st.flights⟩) :=
  arelease_lift (release_build harrived hunknown)

theorem acopy_view {input : Nat → Nat} {tid dst : Nat} {land : Bool} {st : AState}
    {e : Option Event} {st' : AState}
    (h : aadvance input (AAction.Copy tid dst land) st = some (e, st')) :
    tid < st.base.threads.length ∧ ∃ o fs',
      copy_step input st.base.memory (agent st.base.threads.length tid dst) dst land
        (st.flights tid) = some (o, fs') ∧
      e = some (Event.Memory o) ∧
      st' = ⟨⟨effect (some o) st.base.memory, st.base.threads⟩,
        set_flights tid fs' st.flights⟩ := by
  simp only [aadvance] at h
  by_cases hlt : tid < st.base.threads.length
  · rw [if_pos hlt] at h
    cases hcs : copy_step input st.base.memory (agent st.base.threads.length tid dst) dst
        land (st.flights tid) with
    | none => simp [hcs] at h
    | some r =>
        obtain ⟨o, fs'⟩ := r
        simp only [hcs, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hlt, o, fs', rfl, rfl, rfl⟩
  · rw [if_neg hlt] at h
    cases h

theorem acopy_build {input : Nat → Nat} {tid dst : Nat} {land : Bool} {st : AState}
    {o : Observation} {fs' : List Flight} (hlt : tid < st.base.threads.length)
    (h : copy_step input st.base.memory (agent st.base.threads.length tid dst) dst land
      (st.flights tid) = some (o, fs')) :
    aadvance input (AAction.Copy tid dst land) st =
      some (some (Event.Memory o),
        ⟨⟨effect (some o) st.base.memory, st.base.threads⟩,
          set_flights tid fs' st.flights⟩) := by
  simp [aadvance, hlt, h]

/-! Releases and a thread that is not waiting. -/

theorem release_keeps {i : Instance} {codes : List Code} {tid : Nat} {c : Code}
    (hc : codes[tid]? = some c) (hwait : waits_at i c = false) :
    (release i codes)[tid]? = some c := by
  rw [release_nth, hc]
  simp [release_one_other _ _ hwait]

/-- A thread that does not wait at an instance whose release is enabled
cannot reach it; changing its code to one that reaches no more leaves the
release as it was. -/
theorem release_replace {i : Instance} {codes : List Code} {tid : Nat} {c c' : Code}
    (hunknown : unknown i codes = []) (hc : codes[tid]? = some c)
    (hwait : waits_at i c = false)
    (hreach : may_reach i c' = true → may_reach i c = true) :
    arrived i (replace_thread tid c' codes) = arrived i codes ∧
    unknown i (replace_thread tid c' codes) = unknown i codes ∧
    release i (replace_thread tid c' codes) = replace_thread tid c' (release i codes) := by
  have hfar : may_reach i c = false := enabled_release_excludes hunknown hc hwait
  have hfar' : may_reach i c' = false := by
    cases hr : may_reach i c' with
    | false => rfl
    | true => rw [hreach hr] at hfar; cases hfar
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
  refine ⟨harrived', hunknown', ?_⟩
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

theorem pass_async_may_reach (i : Instance) (c : Code) :
    may_reach i (pass_async c) = true → may_reach i c = true := by
  unfold may_reach
  rw [pass_async_reach]
  exact id

/-! States that differ only in how memory is represented. -/

def astate_equiv (input : Nat → Nat) (s t : AState) : Prop :=
  state_equiv input s.base t.base ∧ s.flights = t.flights

theorem astate_equiv_refl (input : Nat → Nat) (s : AState) : astate_equiv input s s :=
  ⟨state_equiv_refl input s.base, rfl⟩

theorem astate_equiv_trans {input : Nat → Nat} {s t u : AState}
    (h1 : astate_equiv input s t) (h2 : astate_equiv input t u) : astate_equiv input s u :=
  ⟨state_equiv_trans h1.1 h2.1, h1.2.trans h2.2⟩

theorem afinished_equiv {input : Nat → Nat} {s t : AState}
    (h : astate_equiv input s t) (hdone : afinished s) : afinished t := by
  obtain ⟨hbase, hflights⟩ := h
  refine ⟨finished_equiv hbase hdone.1, ?_⟩
  intro tid hlt
  rw [← hflights]
  apply hdone.2
  rw [hbase.1]
  exact hlt

theorem aadvance_equiv {input : Nat → Nat} {a : AAction} {s t : AState} {e : Option Event}
    {s' : AState} (heq : astate_equiv input s t)
    (hstep : aadvance input a s = some (e, s')) :
    ∃ t', aadvance input a t = some (e, t') ∧ astate_equiv input s' t' := by
  obtain ⟨⟨m, codes⟩, F⟩ := s
  obtain ⟨⟨n, codes'⟩, F'⟩ := t
  obtain ⟨⟨hcodes, hmem⟩, hF⟩ := heq
  have hcodes' : codes = codes' := hcodes
  have hF' : F = F' := hF
  subst hcodes' hF'
  have hmem' : ∀ address, load input m address = load input n address := hmem
  cases a with
  | Thread tid =>
      obtain ⟨c, hc⟩ := athread_code hstep
      cases hat : at_async c with
      | none =>
          obtain ⟨o, m', c', hs, rfl, rfl⟩ := aplain_view hc hat hstep
          obtain ⟨n', hother, hmem2⟩ := step_equiv hmem' hs
          exact ⟨_, aplain_build (st := ⟨⟨n, codes⟩, F⟩) hc hat hother, ⟨rfl, hmem2⟩, rfl⟩
      | some op =>
          obtain ⟨actors, fs', has, rfl, rfl⟩ := aasync_view hc hat hstep
          exact ⟨_, aasync_build (st := ⟨⟨n, codes⟩, F⟩) hc hat has, ⟨rfl, hmem'⟩, rfl⟩
  | Release i =>
      obtain ⟨ha, hu, rfl, rfl⟩ := arelease_view hstep
      exact ⟨_, arelease_build (st := ⟨⟨n, codes⟩, F⟩) ha hu, ⟨rfl, hmem'⟩, rfl⟩
  | Copy tid dst land =>
      obtain ⟨hlt, o, fs', hcs, rfl, rfl⟩ := acopy_view hstep
      obtain ⟨fl, p, hf, hm, rfl⟩ := copy_step_view hcs
      have hm' := copy_move_replay n hm
        (readable_equiv input m n (some o) hmem' (copy_move_readable hm))
      exact ⟨_, acopy_build (st := ⟨⟨n, codes⟩, F⟩) hlt (copy_step_build hf hm'),
        ⟨rfl, effect_equiv input m n (some o) hmem'⟩, rfl⟩

theorem aexecution_equiv {input : Nat → Nat} {s : AState} {trace : List Event}
    {last : AState} (hexec : aexecution input s trace last) :
    ∀ t, astate_equiv input s t →
      ∃ final, aexecution input t trace final ∧ astate_equiv input last final := by
  induction hexec with
  | aexecution_refl s => intro t heq; exact ⟨t, aexecution.aexecution_refl t, heq⟩
  | aexecution_step a s e s' trace last hstep _ ih =>
      intro t heq
      obtain ⟨t', hstep', heq'⟩ := aadvance_equiv heq hstep
      obtain ⟨final, hrun, hfinal⟩ := ih t' heq'
      exact ⟨final, aexecution.aexecution_step a t e t' trace final hstep' hrun, hfinal⟩

/-- Every thread has at most one copy in flight per destination. -/
def awf (s : AState) : Prop := ∀ t, one_per_dst (s.flights t)

theorem awf_initial (programs : List Code) : awf (ainitial programs) := by
  intro t f hf
  simp [ainitial] at hf

theorem aadvance_awf {input : Nat → Nat} {a : AAction} {s : AState} {e : Option Event}
    {s' : AState} (hwf : awf s) (h : aadvance input a s = some (e, s')) : awf s' := by
  cases a with
  | Thread tid =>
      obtain ⟨c, hc⟩ := athread_code h
      cases hat : at_async c with
      | none =>
          obtain ⟨base', _, rfl⟩ := aplain_base hc hat h
          exact hwf
      | some op =>
          obtain ⟨actors, fs', has, _, rfl⟩ := aasync_view hc hat h
          intro t
          show one_per_dst (set_flights tid fs' s.flights t)
          by_cases ht : t = tid
          · subst ht
            rw [set_flights_same]
            exact async_step_one_per_dst has (hwf t)
          · rw [set_flights_other _ _ ht]
            exact hwf t
  | Release i =>
      obtain ⟨base', _, rfl⟩ := arelease_base h
      exact hwf
  | Copy tid dst land =>
      obtain ⟨_, o, fs', hcs, _, rfl⟩ := acopy_view h
      obtain ⟨fl, p, _, _, rfl⟩ := copy_step_view hcs
      intro t
      show one_per_dst (set_flights tid (set_phase dst p (s.flights tid)) s.flights t)
      by_cases ht : t = tid
      · subst ht
        rw [set_flights_same]
        exact set_phase_one_per_dst dst p (hwf t)
      · rw [set_flights_other _ _ ht]
        exact hwf t

def aenabled (input : Nat → Nat) (a : AAction) (s : AState) : Prop :=
  ∃ e s', aadvance input a s = some (e, s')

theorem afinished_not_enabled {input : Nat → Nat} {s : AState} {a : AAction}
    (hdone : afinished s) : ¬ aenabled input a s := by
  rintro ⟨e, s', hstep⟩
  cases a with
  | Thread tid =>
      obtain ⟨c, hc⟩ := athread_code hstep
      have hat : at_async c = none := by
        rcases hdone.1 c (List.mem_of_getElem? hc) with rfl | rfl <;> rfl
      obtain ⟨base', hadv, _⟩ := aplain_base hc hat hstep
      exact finished_not_enabled hdone.1 ⟨e, base', hadv⟩
  | Release i =>
      obtain ⟨base', hadv, _⟩ := arelease_base hstep
      exact finished_not_enabled hdone.1 ⟨e, base', hadv⟩
  | Copy tid dst land =>
      obtain ⟨hlt, o, fs', hcs, _, _⟩ := acopy_view hstep
      obtain ⟨fl, p, hf, _, _⟩ := copy_step_view hcs
      rw [hdone.2 tid hlt] at hf
      cases hf

/-! An enabled action stays enabled after a different one. -/

theorem set_flights_self (tid : Nat) (flights : Nat → List Flight) :
    set_flights tid (flights tid) flights = flights := by
  funext w
  simp only [set_flights]
  by_cases h : w = tid <;> simp [h]

theorem find_flight_after_copy {t u d d' : Nat} (p : Phase) (F : Nat → List Flight)
    (h : t ≠ u ∨ d ≠ d') :
    find_flight d (set_flights u (set_phase d' p (F u)) F t) = find_flight d (F t) := by
  by_cases htu : t = u
  · subst htu
    rw [set_flights_same]
    refine find_flight_set_phase_ne p (F t) ?_
    rcases h with h | h
    · exact absurd rfl h
    · exact h
  · rw [set_flights_other _ _ htu]

/-- The state after a step of thread `u`: memory, its code and its copies
may have changed. -/
theorem athread_shape {input : Nat → Nat} {u : Nat} {m : Mem} {codes : List Code}
    {F : Nat → List Flight} {e : Option Event} {s' : AState}
    (h : aadvance input (AAction.Thread u) ⟨⟨m, codes⟩, F⟩ = some (e, s')) :
    ∃ m' c' F', s' = ⟨⟨m', replace_thread u c' codes⟩, F'⟩ ∧ ∀ t, t ≠ u → F' t = F t := by
  obtain ⟨c, hc⟩ := athread_code h
  cases hat : at_async c with
  | none =>
      obtain ⟨o, m', c', _, _, rfl⟩ := aplain_view hc hat h
      exact ⟨m', c', F, rfl, fun _ _ => rfl⟩
  | some op =>
      obtain ⟨actors, fs', _, _, rfl⟩ := aasync_view hc hat h
      exact ⟨m, pass_async c, set_flights u fs' F, rfl, fun t ht => set_flights_other _ _ ht⟩

theorem athread_enabled_frame {input : Nat → Nat} {t : Nat} {m m' : Mem}
    {codes codes' : List Code} {F F' : Nat → List Flight} {c : Code}
    (hc : codes[t]? = some c) (hc' : codes'[t]? = some c)
    (hlen : codes'.length = codes.length) (hF : F' t = F t)
    (hen : aenabled input (AAction.Thread t) ⟨⟨m, codes⟩, F⟩) :
    aenabled input (AAction.Thread t) ⟨⟨m', codes'⟩, F'⟩ := by
  obtain ⟨e, s', h⟩ := hen
  cases hat : at_async c with
  | none =>
      obtain ⟨o, m1, c1, hstep, _, _⟩ := aplain_view (st := ⟨⟨m, codes⟩, F⟩) hc hat h
      obtain ⟨o', m2, c2, hstep'⟩ := step_enabled_memory c m' hstep
      exact ⟨_, _, aplain_build (st := ⟨⟨m', codes'⟩, F'⟩) hc' hat hstep'⟩
  | some op =>
      obtain ⟨actors, fs', has, _, _⟩ := aasync_view (st := ⟨⟨m, codes⟩, F⟩) hc hat h
      refine ⟨_, _, aasync_build (st := ⟨⟨m', codes'⟩, F'⟩) (actors := actors) (fs' := fs')
        hc' hat ?_⟩
      show async_step codes'.length t op (F' t) = some (actors, fs')
      rw [hlen, hF]
      exact has

theorem aenabled_not_waiting {input : Nat → Nat} {t : Nat} {m : Mem} {codes : List Code}
    {F : Nat → List Flight} {c : Code} (i : Instance) (hc : codes[t]? = some c)
    (hen : aenabled input (AAction.Thread t) ⟨⟨m, codes⟩, F⟩) : waits_at i c = false := by
  obtain ⟨e, s', h⟩ := hen
  cases hat : at_async c with
  | none =>
      obtain ⟨o, m1, c1, hstep, _, _⟩ := aplain_view (st := ⟨⟨m, codes⟩, F⟩) hc hat h
      exact step_not_waiting i hstep
  | some op => exact at_async_not_waiting i hat

theorem acopy_enabled_frame {input : Nat → Nat} {t d : Nat} {l : Bool} {m m' : Mem}
    {codes codes' : List Code} {F' : Nat → List Flight} {fl : Flight} {o : Observation}
    {p : Phase} (hlt : t < codes.length) (hlen : codes'.length = codes.length)
    (hf' : find_flight d (F' t) = some fl)
    (hm : copy_move input m (agent codes.length t d) d l fl = some (o, p)) :
    aenabled input (AAction.Copy t d l) ⟨⟨m', codes'⟩, F'⟩ := by
  obtain ⟨o', p', hm'⟩ := copy_move_enabled m' hm
  refine ⟨_, _, acopy_build (st := ⟨⟨m', codes'⟩, F'⟩) (o := o') (fs' := set_phase d p' (F' t))
    (by show t < codes'.length; rw [hlen]; exact hlt) ?_⟩
  show copy_step input m' (agent codes'.length t d) d l (F' t) = some (o', set_phase d p' (F' t))
  rw [hlen]
  exact copy_step_build hf' hm'

theorem aenabled_after_distinct {input : Nat → Nat} {a b : AAction} {s : AState}
    {e : Option Event} {s' : AState} (hneq : a ≠ b) (hwf : awf s) (ha : aenabled input a s)
    (hb : aadvance input b s = some (e, s')) : aenabled input a s' := by
  obtain ⟨⟨m, codes⟩, F⟩ := s
  cases a with
  | Thread t =>
      obtain ⟨ea, sa, hta⟩ := ha
      obtain ⟨c, hc⟩ := athread_code hta
      have hc : codes[t]? = some c := hc
      have hen : aenabled input (AAction.Thread t) ⟨⟨m, codes⟩, F⟩ := ⟨ea, sa, hta⟩
      cases b with
      | Thread u =>
          have htu : t ≠ u := fun h => hneq (by rw [h])
          obtain ⟨m', c', F', rfl, hF⟩ := athread_shape hb
          exact athread_enabled_frame hc
            (by rw [replace_thread_other codes c' htu]; exact hc)
            (replace_thread_length codes u c') (hF t htu) hen
      | Release i =>
          obtain ⟨_, _, _, rfl⟩ := arelease_view hb
          exact athread_enabled_frame hc (release_keeps hc (aenabled_not_waiting i hc hen))
            (release_length i codes) rfl hen
      | Copy u d l =>
          obtain ⟨hlt, o, fs', hcs, _, rfl⟩ := acopy_view hb
          by_cases hut : u = t
          · subst hut
            cases hat : at_async c with
            | none =>
                obtain ⟨o1, m1, c1, hstep, _, _⟩ :=
                  aplain_view (st := ⟨⟨m, codes⟩, F⟩) hc hat hta
                obtain ⟨o', m2, c2, hstep'⟩ :=
                  step_enabled_memory c (effect (some o) m) hstep
                exact ⟨_, _, aplain_build
                  (st := ⟨⟨effect (some o) m, codes⟩, set_flights u fs' F⟩) hc hat hstep'⟩
            | some op =>
                obtain ⟨actors, fsA, has, _, _⟩ :=
                  aasync_view (st := ⟨⟨m, codes⟩, F⟩) hc hat hta
                obtain ⟨fl, p, hf, hm, rfl⟩ := copy_step_view hcs
                refine ⟨_, _, aasync_build
                  (st := ⟨⟨effect (some o) m, codes⟩, set_flights u (set_phase d p (F u)) F⟩)
                  (actors := actors) (fs' := set_phase d p fsA) hc hat ?_⟩
                show async_step codes.length u op
                  (set_flights u (set_phase d p (F u)) F u) = some (actors, set_phase d p fsA)
                rw [set_flights_same]
                exact async_step_after_copy p (hwf u) has hf (copy_move_unlanded hm)
          · exact athread_enabled_frame hc hc rfl (set_flights_other _ _ (Ne.symm hut)) hen
  | Release i =>
      obtain ⟨ea, sa, hra⟩ := ha
      obtain ⟨harr, hunk, _, _⟩ := arelease_view hra
      have harr : arrived i codes ≠ [] := harr
      have hunk : unknown i codes = [] := hunk
      obtain ⟨ba, hba, _⟩ := arelease_base hra
      cases b with
      | Thread u =>
          obtain ⟨cu, hcu⟩ := athread_code hb
          have hcu : codes[u]? = some cu := hcu
          cases hat : at_async cu with
          | none =>
              obtain ⟨base', hadv, rfl⟩ := aplain_base (st := ⟨⟨m, codes⟩, F⟩) hcu hat hb
              obtain ⟨f, last, h⟩ := enabled_after_distinct
                (a := Action.Release i) (b := Action.Thread u) (by intro h; cases h)
                ⟨ea, ba, hba⟩ hadv
              exact ⟨f, _, arelease_lift (st := ⟨base', F⟩) h⟩
          | some op =>
              obtain ⟨actors, fsA, has, _, rfl⟩ :=
                aasync_view (st := ⟨⟨m, codes⟩, F⟩) hcu hat hb
              obtain ⟨h1, h2, _⟩ := release_replace hunk hcu (at_async_not_waiting i hat)
                (pass_async_may_reach i cu)
              exact ⟨_, _, arelease_build
                (st := ⟨⟨m, replace_thread u (pass_async cu) codes⟩, set_flights u fsA F⟩)
                (by show arrived i (replace_thread u (pass_async cu) codes) ≠ []
                    rw [h1]; exact harr)
                (by show unknown i (replace_thread u (pass_async cu) codes) = []
                    rw [h2]; exact hunk)⟩
      | Release j =>
          obtain ⟨base', hadv, rfl⟩ := arelease_base hb
          obtain ⟨f, last, h⟩ := enabled_after_distinct
            (a := Action.Release i) (b := Action.Release j)
            (by intro h; apply hneq; cases h; rfl) ⟨ea, ba, hba⟩ hadv
          exact ⟨f, _, arelease_lift (st := ⟨base', F⟩) h⟩
      | Copy u d l =>
          obtain ⟨_, o, fs', _, _, rfl⟩ := acopy_view hb
          exact ⟨_, _, arelease_build
            (st := ⟨⟨effect (some o) m, codes⟩, set_flights u fs' F⟩) harr hunk⟩
  | Copy t d l =>
      obtain ⟨ea, sa, hca⟩ := ha
      obtain ⟨hlt, o, fs1, hcs, _, _⟩ := acopy_view hca
      obtain ⟨fl, p, hf, hm, _⟩ := copy_step_view hcs
      have hlt : t < codes.length := hlt
      have hf : find_flight d (F t) = some fl := hf
      have hm : copy_move input m (agent codes.length t d) d l fl = some (o, p) := hm
      cases b with
      | Thread u =>
          obtain ⟨cu, hcu⟩ := athread_code hb
          have hcu : codes[u]? = some cu := hcu
          cases hat : at_async cu with
          | none =>
              obtain ⟨o', m', c', _, _, rfl⟩ := aplain_view (st := ⟨⟨m, codes⟩, F⟩) hcu hat hb
              exact acopy_enabled_frame hlt (replace_thread_length codes u c') hf hm
          | some op =>
              obtain ⟨actors, fsA, has, _, rfl⟩ :=
                aasync_view (st := ⟨⟨m, codes⟩, F⟩) hcu hat hb
              by_cases hut : u = t
              · subst hut
                obtain ⟨fl', hf', hm'⟩ := copy_move_after_async has hf hm
                exact acopy_enabled_frame hlt (replace_thread_length codes u _)
                  (by rw [set_flights_same]; exact hf') hm'
              · exact acopy_enabled_frame hlt (replace_thread_length codes u _)
                  (by rw [set_flights_other _ _ (Ne.symm hut)]; exact hf) hm
      | Release i =>
          obtain ⟨_, _, _, rfl⟩ := arelease_view hb
          exact acopy_enabled_frame hlt (release_length i codes) hf hm
      | Copy u d' l' =>
          obtain ⟨hlt', o2, fs2, hcs2, _, rfl⟩ := acopy_view hb
          obtain ⟨fl2, p2, hf2, hm2, rfl⟩ := copy_step_view hcs2
          refine acopy_enabled_frame hlt rfl ?_ hm
          by_cases hsame : t = u ∧ d = d'
          · obtain ⟨rfl, rfl⟩ := hsame
            have hf2' : find_flight d (F t) = some fl2 := hf2
            rw [hf] at hf2'
            cases hf2'
            have hl := copy_move_one hm hm2
            subst hl
            exact absurd rfl hneq
          · rw [find_flight_after_copy p2 F (by omega)]
            exact hf

/-! Adjacent steps of different actions swap. -/

def aswapped (input : Nat → Nat) (a b : AAction) (s s2 : AState) (e f : Option Event)
    (trace : List Event) : Prop :=
  ∃ s1' s2', aadvance input b s = some (f, s1') ∧ aadvance input a s1' = some (e, s2') ∧
    astate_equiv input s2 s2' ∧
    reorders (emit_event e (emit_event f trace)) (emit_event f (emit_event e trace))

theorem drf_adjacent_safe {e f : Option Event} {trace : List Event}
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    ∀ x y, e = some (Event.Memory x) → f = some (Event.Memory y) →
      ¬ Conflict x.access y.access := by
  intro x y hx hy hconflict
  subst hx hy
  exact adjacent_conflict_not_drf (trace := Event.Memory x :: Event.Memory y :: trace)
    (i := 0) rfl rfl hconflict hdrf

theorem reorders_adjacent {e f : Option Event} (trace : List Event)
    (hind : ∀ x y, e = some x → f = some y → independent x y)
    (hsync : ∀ i g j h, e = some (Event.Sync i g) → f = some (Event.Sync j h) → False)
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    reorders (emit_event e (emit_event f trace)) (emit_event f (emit_event e trace)) := by
  cases e with
  | none => exact reorders.reorders_refl _
  | some x =>
      cases f with
      | none => exact reorders.reorders_refl _
      | some y =>
          refine reorders.reorders_swap [] x y trace ⟨hind x y rfl rfl, ?_⟩
          cases x with
          | Memory ox =>
              cases y with
              | Memory oy => exact drf_adjacent_safe hdrf ox oy rfl rfl
              | Sync _ _ => trivial
              | Link _ => trivial
          | Sync i g =>
              cases y with
              | Memory _ => trivial
              | Sync j h => exact fun _ => hsync i g j h rfl rfl
              | Link _ => trivial
          | Link _ => cases y <;> trivial

theorem independent_memory_link {o : Observation} {actors : List Nat}
    (h : o.access.av_owner ∉ actors) : independent (Event.Memory o) (Event.Link actors) := by
  intro t h1 h2
  have h1' : o.access.av_owner = t := h1
  subst h1'
  exact h h2

theorem independent_memory_sync {o : Observation} {i : Instance} {group : List Nat}
    (h : o.access.av_owner ∉ group) : independent (Event.Memory o) (Event.Sync i group) := by
  intro t h1 h2
  have h1' : o.access.av_owner = t := h1
  subst h1'
  exact h h2.2

theorem independent_memory_memory {x y : Observation}
    (h : x.access.av_owner ≠ y.access.av_owner) :
    independent (Event.Memory x) (Event.Memory y) := by
  intro t h1 h2
  have h1' : x.access.av_owner = t := h1
  have h2' : y.access.av_owner = t := h2
  exact h (h1'.trans h2'.symm)

theorem copy_flights_comm {t u d d' : Nat} (p1 p2 : Phase) (F : Nat → List Flight)
    (h : t ≠ u ∨ d ≠ d') :
    set_flights u (set_phase d' p2 (set_flights t (set_phase d p1 (F t)) F u))
        (set_flights t (set_phase d p1 (F t)) F) =
      set_flights t (set_phase d p1 (set_flights u (set_phase d' p2 (F u)) F t))
        (set_flights u (set_phase d' p2 (F u)) F) := by
  by_cases htu : t = u
  · subst htu
    have hd : d ≠ d' := by
      rcases h with h | h
      · exact absurd rfl h
      · exact h
    rw [set_flights_same, set_flights_same, set_flights_set, set_flights_set,
      set_phase_comm p2 p1 (F t) (Ne.symm hd)]
  · rw [set_flights_other _ _ (Ne.symm htu), set_flights_other _ _ htu]
    exact set_flights_comm _ _ F (Ne.symm htu)

section Swaps

variable {input : Nat → Nat} {m : Mem} {codes : List Code} {F : Nat → List Flight}
  {e f : Option Event} {s1 s2 : AState}

theorem swap_plain_plain {t u : Nat} {c cu : Code} {e0 : Option Event} {s0 : AState}
    (trace : List Event) (htu : t ≠ u)
    (hc : codes[t]? = some c) (hat : at_async c = none)
    (hcu : codes[u]? = some cu) (hatu : at_async cu = none)
    (ha : aadvance input (AAction.Thread t) ⟨⟨m, codes⟩, F⟩ = some (e, s1))
    (hb : aadvance input (AAction.Thread u) s1 = some (f, s2))
    (h0 : aadvance input (AAction.Thread u) ⟨⟨m, codes⟩, F⟩ = some (e0, s0))
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    aswapped input (AAction.Thread t) (AAction.Thread u) ⟨⟨m, codes⟩, F⟩ s2 e f trace := by
  obtain ⟨b1, hab, rfl⟩ := aplain_base (st := ⟨⟨m, codes⟩, F⟩) hc hat ha
  obtain ⟨c2, o, m', c', hc2, hstep, _, hb1⟩ := thread_view hab
  subst hb1
  have hcu1 : (replace_thread t c' codes)[u]? = some cu := by
    rw [replace_thread_other codes c' (Ne.symm htu)]
    exact hcu
  obtain ⟨b2, hbb, rfl⟩ :=
    aplain_base (st := ⟨⟨m', replace_thread t c' codes⟩, F⟩) hcu1 hatu hb
  obtain ⟨b0, h0b, _⟩ := aplain_base (st := ⟨⟨m, codes⟩, F⟩) hcu hatu h0
  obtain ⟨s1b, s2b, hu, ht, heq, hre⟩ := steps_swap_actions trace
    (a := Action.Thread t) (b := Action.Thread u) (by intro h; cases h; exact htu rfl)
    hab hbb ⟨e0, b0, h0b⟩ hdrf
  obtain ⟨cu2, ou, mu, cu', hcu2, _, _, hs1b⟩ := thread_view hu
  subst hs1b
  refine ⟨⟨⟨mu, replace_thread u cu' codes⟩, F⟩, ⟨s2b, F⟩, ?_, ?_, ⟨heq, rfl⟩, hre⟩
  · exact aplain_lift (st := ⟨⟨m, codes⟩, F⟩) hcu hatu hu
  · exact aplain_lift (st := ⟨⟨mu, replace_thread u cu' codes⟩, F⟩) (c := c)
      (by show (replace_thread u cu' codes)[t]? = some c
          rw [replace_thread_other codes _ htu]
          exact hc) hat ht

theorem swap_plain_async {t u : Nat} {c cu : Code} {op : AsyncOp}
    (trace : List Event) (htu : t ≠ u)
    (hc : codes[t]? = some c) (hat : at_async c = none)
    (hcu : codes[u]? = some cu) (hatu : at_async cu = some op)
    (ha : aadvance input (AAction.Thread t) ⟨⟨m, codes⟩, F⟩ = some (e, s1))
    (hb : aadvance input (AAction.Thread u) s1 = some (f, s2))
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    aswapped input (AAction.Thread t) (AAction.Thread u) ⟨⟨m, codes⟩, F⟩ s2 e f trace := by
  obtain ⟨o, m', c', hstep, rfl, rfl⟩ := aplain_view (st := ⟨⟨m, codes⟩, F⟩) hc hat ha
  have hcu1 : (replace_thread t c' codes)[u]? = some cu := by
    rw [replace_thread_other codes c' (Ne.symm htu)]
    exact hcu
  obtain ⟨actors, fs', has, rfl, rfl⟩ :=
    aasync_view (st := ⟨⟨m', replace_thread t c' codes⟩, F⟩) hcu1 hatu hb
  have has' : async_step codes.length u op (F u) = some (actors, fs') := by
    rw [← replace_thread_length codes t c']
    exact has
  refine ⟨⟨⟨m, replace_thread u (pass_async cu) codes⟩, set_flights u fs' F⟩,
    ⟨⟨m', replace_thread t c' (replace_thread u (pass_async cu) codes)⟩,
      set_flights u fs' F⟩, ?_, ?_, ?_, ?_⟩
  · exact aasync_build (st := ⟨⟨m, codes⟩, F⟩) hcu hatu has'
  · exact aplain_build
      (st := ⟨⟨m, replace_thread u (pass_async cu) codes⟩, set_flights u fs' F⟩) (c := c)
      (by show (replace_thread u (pass_async cu) codes)[t]? = some c
          rw [replace_thread_other codes _ htu]
          exact hc) hat hstep
  · exact ⟨⟨replace_threads_commute codes c' (pass_async cu) htu, fun _ => rfl⟩, rfl⟩
  · refine reorders_adjacent trace ?_ (fun i g j h he hf => by cases hf) hdrf
    intro x y hx hy
    cases hy
    cases o with
    | none => cases hx
    | some obs =>
        cases hx
        apply independent_memory_link
        obtain ⟨_, _, howner, _⟩ := step_replay c hstep
        rw [howner obs rfl]
        exact (async_actors_other (nth_error_Some_lt hcu) (nth_error_Some_lt hc)
          (Ne.symm htu) has').1

theorem swap_async_plain {t u : Nat} {c cu : Code} {op : AsyncOp}
    (trace : List Event) (htu : t ≠ u)
    (hc : codes[t]? = some c) (hat : at_async c = some op)
    (hcu : codes[u]? = some cu) (hatu : at_async cu = none)
    (ha : aadvance input (AAction.Thread t) ⟨⟨m, codes⟩, F⟩ = some (e, s1))
    (hb : aadvance input (AAction.Thread u) s1 = some (f, s2))
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    aswapped input (AAction.Thread t) (AAction.Thread u) ⟨⟨m, codes⟩, F⟩ s2 e f trace := by
  obtain ⟨actors, fs', has, rfl, rfl⟩ := aasync_view (st := ⟨⟨m, codes⟩, F⟩) hc hat ha
  have has : async_step codes.length t op (F t) = some (actors, fs') := has
  have hcu1 : (replace_thread t (pass_async c) codes)[u]? = some cu := by
    rw [replace_thread_other codes _ (Ne.symm htu)]
    exact hcu
  obtain ⟨o, m', cu', hstep, rfl, rfl⟩ := aplain_view
    (st := ⟨⟨m, replace_thread t (pass_async c) codes⟩, set_flights t fs' F⟩) hcu1 hatu hb
  refine ⟨⟨⟨m', replace_thread u cu' codes⟩, F⟩,
    ⟨⟨m', replace_thread t (pass_async c) (replace_thread u cu' codes)⟩,
      set_flights t fs' F⟩, ?_, ?_, ?_, ?_⟩
  · exact aplain_build (st := ⟨⟨m, codes⟩, F⟩) hcu hatu hstep
  · refine aasync_build (st := ⟨⟨m', replace_thread u cu' codes⟩, F⟩) (c := c)
      (actors := actors) (fs' := fs') ?_ hat ?_
    · show (replace_thread u cu' codes)[t]? = some c
      rw [replace_thread_other codes _ htu]
      exact hc
    · show async_step (replace_thread u cu' codes).length t op (F t) = some (actors, fs')
      rw [replace_thread_length]
      exact has
  · exact ⟨⟨replace_threads_commute codes (pass_async c) cu' htu, fun _ => rfl⟩, rfl⟩
  · refine reorders_adjacent trace ?_ (fun i g j h he hf => by cases he) hdrf
    intro x y hx hy
    cases hx
    cases o with
    | none => cases hy
    | some obs =>
        cases hy
        apply independent_sym
        apply independent_memory_link
        obtain ⟨_, _, howner, _⟩ := step_replay cu hstep
        rw [howner obs rfl]
        exact (async_actors_other (nth_error_Some_lt hc) (nth_error_Some_lt hcu) htu has).1

theorem swap_async_async {t u : Nat} {c cu : Code} {op opu : AsyncOp}
    (trace : List Event) (htu : t ≠ u)
    (hc : codes[t]? = some c) (hat : at_async c = some op)
    (hcu : codes[u]? = some cu) (hatu : at_async cu = some opu)
    (ha : aadvance input (AAction.Thread t) ⟨⟨m, codes⟩, F⟩ = some (e, s1))
    (hb : aadvance input (AAction.Thread u) s1 = some (f, s2))
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    aswapped input (AAction.Thread t) (AAction.Thread u) ⟨⟨m, codes⟩, F⟩ s2 e f trace := by
  obtain ⟨actors, fs', has, rfl, rfl⟩ := aasync_view (st := ⟨⟨m, codes⟩, F⟩) hc hat ha
  have has : async_step codes.length t op (F t) = some (actors, fs') := has
  have hcu1 : (replace_thread t (pass_async c) codes)[u]? = some cu := by
    rw [replace_thread_other codes _ (Ne.symm htu)]
    exact hcu
  obtain ⟨actors2, fs2, has2, rfl, rfl⟩ := aasync_view
    (st := ⟨⟨m, replace_thread t (pass_async c) codes⟩, set_flights t fs' F⟩) hcu1 hatu hb
  have has2' : async_step codes.length u opu (F u) = some (actors2, fs2) := by
    have h : async_step (replace_thread t (pass_async c) codes).length u opu
        (set_flights t fs' F u) = some (actors2, fs2) := has2
    rw [replace_thread_length, set_flights_other fs' F (Ne.symm htu)] at h
    exact h
  refine ⟨⟨⟨m, replace_thread u (pass_async cu) codes⟩, set_flights u fs2 F⟩,
    ⟨⟨m, replace_thread t (pass_async c) (replace_thread u (pass_async cu) codes)⟩,
      set_flights t fs' (set_flights u fs2 F)⟩, ?_, ?_, ?_, ?_⟩
  · exact aasync_build (st := ⟨⟨m, codes⟩, F⟩) hcu hatu has2'
  · refine aasync_build
      (st := ⟨⟨m, replace_thread u (pass_async cu) codes⟩, set_flights u fs2 F⟩) (c := c)
      (actors := actors) (fs' := fs') ?_ hat ?_
    · show (replace_thread u (pass_async cu) codes)[t]? = some c
      rw [replace_thread_other codes _ htu]
      exact hc
    · show async_step (replace_thread u (pass_async cu) codes).length t op
        (set_flights u fs2 F t) = some (actors, fs')
      rw [replace_thread_length, set_flights_other fs2 F htu]
      exact has
  · exact ⟨⟨replace_threads_commute codes (pass_async c) (pass_async cu) htu, fun _ => rfl⟩,
      set_flights_comm (t := u) (u := t) fs2 fs' F (Ne.symm htu)⟩
  · refine reorders_adjacent trace ?_ (fun i g j h he hf => by cases he) hdrf
    intro x y hx hy
    cases hx
    cases hy
    intro w h1 h2
    have h1' : w ∈ actors := h1
    have h2' : w ∈ actors2 := h2
    have hothers := async_actors_other (nth_error_Some_lt hc) (nth_error_Some_lt hcu) htu has
    rcases async_actors has2' w h2' with rfl | ⟨d, rfl⟩
    · exact hothers.1 h1'
    · exact hothers.2 d h1'

theorem swap_plain_release {t : Nat} {i : Instance} {c : Code}
    (trace : List Event) (hc : codes[t]? = some c) (hat : at_async c = none)
    (ha : aadvance input (AAction.Thread t) ⟨⟨m, codes⟩, F⟩ = some (e, s1))
    (hb : aadvance input (AAction.Release i) s1 = some (f, s2))
    (hen : aenabled input (AAction.Release i) ⟨⟨m, codes⟩, F⟩)
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    aswapped input (AAction.Thread t) (AAction.Release i) ⟨⟨m, codes⟩, F⟩ s2 e f trace := by
  obtain ⟨b1, hab, rfl⟩ := aplain_base (st := ⟨⟨m, codes⟩, F⟩) hc hat ha
  obtain ⟨b2, hbb, rfl⟩ := arelease_base hb
  obtain ⟨e0, s0, h0⟩ := hen
  obtain ⟨b0, h0b, _⟩ := arelease_base h0
  obtain ⟨s1b, s2b, hr, ht, heq, hre⟩ := steps_swap_actions trace
    (a := Action.Thread t) (b := Action.Release i) (by intro h; cases h)
    hab hbb ⟨e0, b0, h0b⟩ hdrf
  obtain ⟨_, _, _, hs1b⟩ := release_view hr
  subst hs1b
  obtain ⟨c2, o, m', c', hc2, hstep, _, _⟩ := thread_view hab
  have hc2' : codes[t]? = some c2 := hc2
  rw [hc] at hc2'
  cases hc2'
  refine ⟨⟨⟨m, release i codes⟩, F⟩, ⟨s2b, F⟩, ?_, ?_, ⟨heq, rfl⟩, hre⟩
  · exact arelease_lift (st := ⟨⟨m, codes⟩, F⟩) hr
  · exact aplain_lift (st := ⟨⟨m, release i codes⟩, F⟩) (c := c)
      (release_keeps hc (step_not_waiting i hstep)) hat ht

theorem swap_release_plain {u : Nat} {i : Instance} {cu : Code} {e0 : Option Event}
    {s0 : AState} (trace : List Event)
    (hcu : codes[u]? = some cu) (hatu : at_async cu = none)
    (ha : aadvance input (AAction.Release i) ⟨⟨m, codes⟩, F⟩ = some (e, s1))
    (hb : aadvance input (AAction.Thread u) s1 = some (f, s2))
    (h0 : aadvance input (AAction.Thread u) ⟨⟨m, codes⟩, F⟩ = some (e0, s0))
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    aswapped input (AAction.Release i) (AAction.Thread u) ⟨⟨m, codes⟩, F⟩ s2 e f trace := by
  obtain ⟨b1, hab, rfl⟩ := arelease_base ha
  obtain ⟨_, _, _, hb1⟩ := release_view hab
  subst hb1
  obtain ⟨o0, m0, c0, hstep0, _, _⟩ := aplain_view (st := ⟨⟨m, codes⟩, F⟩) hcu hatu h0
  have hcu1 : (release i codes)[u]? = some cu :=
    release_keeps hcu (step_not_waiting i hstep0)
  obtain ⟨b2, hbb, rfl⟩ := aplain_base (st := ⟨⟨m, release i codes⟩, F⟩) hcu1 hatu hb
  obtain ⟨b0, h0b, _⟩ := aplain_base (st := ⟨⟨m, codes⟩, F⟩) hcu hatu h0
  obtain ⟨s1b, s2b, hu, hr, heq, hre⟩ := steps_swap_actions trace
    (a := Action.Release i) (b := Action.Thread u) (by intro h; cases h)
    hab hbb ⟨e0, b0, h0b⟩ hdrf
  refine ⟨⟨s1b, F⟩, ⟨s2b, F⟩, ?_, ?_, ⟨heq, rfl⟩, hre⟩
  · exact aplain_lift (st := ⟨⟨m, codes⟩, F⟩) hcu hatu hu
  · exact arelease_lift (st := ⟨s1b, F⟩) hr

theorem swap_release_release {i j : Instance} (trace : List Event) (hij : i ≠ j)
    (ha : aadvance input (AAction.Release i) ⟨⟨m, codes⟩, F⟩ = some (e, s1))
    (hb : aadvance input (AAction.Release j) s1 = some (f, s2))
    (hen : aenabled input (AAction.Release j) ⟨⟨m, codes⟩, F⟩)
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    aswapped input (AAction.Release i) (AAction.Release j) ⟨⟨m, codes⟩, F⟩ s2 e f trace := by
  obtain ⟨b1, hab, rfl⟩ := arelease_base ha
  obtain ⟨b2, hbb, rfl⟩ := arelease_base hb
  obtain ⟨e0, s0, h0⟩ := hen
  obtain ⟨b0, h0b, _⟩ := arelease_base h0
  obtain ⟨s1b, s2b, hj, hi, heq, hre⟩ := steps_swap_actions trace
    (a := Action.Release i) (b := Action.Release j) (by intro h; cases h; exact hij rfl)
    hab hbb ⟨e0, b0, h0b⟩ hdrf
  exact ⟨⟨s1b, F⟩, ⟨s2b, F⟩, arelease_lift (st := ⟨⟨m, codes⟩, F⟩) hj,
    arelease_lift (st := ⟨s1b, F⟩) hi, ⟨heq, rfl⟩, hre⟩

theorem swap_async_release {t : Nat} {i : Instance} {c : Code} {op : AsyncOp}
    (trace : List Event) (hc : codes[t]? = some c) (hat : at_async c = some op)
    (ha : aadvance input (AAction.Thread t) ⟨⟨m, codes⟩, F⟩ = some (e, s1))
    (hb : aadvance input (AAction.Release i) s1 = some (f, s2))
    (hen : aenabled input (AAction.Release i) ⟨⟨m, codes⟩, F⟩)
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    aswapped input (AAction.Thread t) (AAction.Release i) ⟨⟨m, codes⟩, F⟩ s2 e f trace := by
  obtain ⟨actors, fs', has, rfl, rfl⟩ := aasync_view (st := ⟨⟨m, codes⟩, F⟩) hc hat ha
  have has : async_step codes.length t op (F t) = some (actors, fs') := has
  obtain ⟨_, _, rfl, rfl⟩ := arelease_view hb
  obtain ⟨er, sr, hr⟩ := hen
  obtain ⟨harr, hunk, _, _⟩ := arelease_view hr
  have harr : arrived i codes ≠ [] := harr
  have hunk : unknown i codes = [] := hunk
  have hwait := at_async_not_waiting i hat
  obtain ⟨h1, h2, h3⟩ := release_replace hunk hc hwait (pass_async_may_reach i c)
  refine ⟨⟨⟨m, release i codes⟩, F⟩,
    ⟨⟨m, replace_thread t (pass_async c) (release i codes)⟩, set_flights t fs' F⟩,
    ?_, ?_, ?_, ?_⟩
  · have h := arelease_build (input := input) (st := ⟨⟨m, codes⟩, F⟩) harr hunk
    show _ = some (some (Event.Sync i (arrived i (replace_thread t (pass_async c) codes))), _)
    rw [h1]
    exact h
  · refine aasync_build (st := ⟨⟨m, release i codes⟩, F⟩) (c := c) (actors := actors)
      (fs' := fs') (release_keeps hc hwait) hat ?_
    show async_step (release i codes).length t op (F t) = some (actors, fs')
    rw [release_length]
    exact has
  · exact ⟨⟨h3, fun _ => rfl⟩, rfl⟩
  · refine reorders_adjacent trace ?_ (fun i g j h he hf => by cases he) hdrf
    intro x y hx hy
    cases hx
    cases hy
    intro w hw1 hw2
    have hw1' : w ∈ actors := hw1
    have hw2' : w ∈ arrived i (replace_thread t (pass_async c) codes) := hw2.2
    rw [h1] at hw2'
    rcases async_actors has w hw1' with rfl | ⟨d, rfl⟩
    · obtain ⟨c0, hc0, hw0⟩ := select_spec.mp hw2'
      rw [hc] at hc0
      cases hc0
      rw [hwait] at hw0
      cases hw0
    · have h4 := select_bound hw2'
      have h5 := agent_ge codes.length t d
      omega

theorem swap_release_async {u : Nat} {i : Instance} {cu : Code} {op : AsyncOp}
    (trace : List Event) (hcu : codes[u]? = some cu) (hatu : at_async cu = some op)
    (ha : aadvance input (AAction.Release i) ⟨⟨m, codes⟩, F⟩ = some (e, s1))
    (hb : aadvance input (AAction.Thread u) s1 = some (f, s2))
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    aswapped input (AAction.Release i) (AAction.Thread u) ⟨⟨m, codes⟩, F⟩ s2 e f trace := by
  obtain ⟨harr, hunk, rfl, rfl⟩ := arelease_view ha
  have harr : arrived i codes ≠ [] := harr
  have hunk : unknown i codes = [] := hunk
  have hwait := at_async_not_waiting i hatu
  have hcu1 : (release i codes)[u]? = some cu := release_keeps hcu hwait
  obtain ⟨actors, fs', has, rfl, rfl⟩ :=
    aasync_view (st := ⟨⟨m, release i codes⟩, F⟩) hcu1 hatu hb
  have has' : async_step codes.length u op (F u) = some (actors, fs') := by
    rw [← release_length i codes]
    exact has
  obtain ⟨h1, h2, h3⟩ := release_replace hunk hcu hwait (pass_async_may_reach i cu)
  refine ⟨⟨⟨m, replace_thread u (pass_async cu) codes⟩, set_flights u fs' F⟩,
    ⟨⟨m, release i (replace_thread u (pass_async cu) codes)⟩, set_flights u fs' F⟩,
    ?_, ?_, ?_, ?_⟩
  · exact aasync_build (st := ⟨⟨m, codes⟩, F⟩) hcu hatu has'
  · have h := arelease_build (input := input)
      (st := ⟨⟨m, replace_thread u (pass_async cu) codes⟩, set_flights u fs' F⟩)
      (by show arrived i (replace_thread u (pass_async cu) codes) ≠ []
          rw [h1]; exact harr)
      (by show unknown i (replace_thread u (pass_async cu) codes) = []
          rw [h2]; exact hunk)
    show _ = some (some (Event.Sync i (arrived i codes)), _)
    rw [← h1]
    exact h
  · exact ⟨⟨h3.symm, fun _ => rfl⟩, rfl⟩
  · refine reorders_adjacent trace ?_ (fun i g j h he hf => by cases hf) hdrf
    intro x y hx hy
    cases hx
    cases hy
    intro w hw1 hw2
    have hw1' : w ∈ arrived i codes := hw1.2
    have hw2' : w ∈ actors := hw2
    rcases async_actors has' w hw2' with rfl | ⟨d, rfl⟩
    · obtain ⟨c0, hc0, hw0⟩ := select_spec.mp hw1'
      rw [hcu] at hc0
      cases hc0
      rw [hwait] at hw0
      cases hw0
    · have h4 := select_bound hw1'
      have h5 := agent_ge codes.length u d
      omega

theorem swap_plain_copy {t u d : Nat} {l : Bool} {c : Code}
    (trace : List Event) (hc : codes[t]? = some c) (hat : at_async c = none)
    (ha : aadvance input (AAction.Thread t) ⟨⟨m, codes⟩, F⟩ = some (e, s1))
    (hb : aadvance input (AAction.Copy u d l) s1 = some (f, s2))
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    aswapped input (AAction.Thread t) (AAction.Copy u d l) ⟨⟨m, codes⟩, F⟩ s2 e f trace := by
  have hsafe := drf_adjacent_safe hdrf
  obtain ⟨o, m1, c', hstep, rfl, rfl⟩ := aplain_view (st := ⟨⟨m, codes⟩, F⟩) hc hat ha
  obtain ⟨hlt0, o2, fs', hcs0, rfl, rfl⟩ := acopy_view hb
  have hlt : u < codes.length := by
    rw [← replace_thread_length codes t c']
    exact hlt0
  have hcs : copy_step input m1 (agent codes.length u d) d l (F u) = some (o2, fs') := by
    rw [← replace_thread_length codes t c']
    exact hcs0
  clear hlt0 hcs0
  obtain ⟨fl, p, hf, hm, rfl⟩ := copy_step_view hcs
  obtain ⟨hm1, hr, howner, hreplay⟩ := step_replay c hstep
  subst hm1
  have htlt : t < codes.length := nth_error_Some_lt hc
  have hne : t ≠ agent codes.length u d := by
    have := agent_ge codes.length u d
    omega
  have hcompat : compatible o (some o2) :=
    nonconflicting_compatible hne howner
      (fun y hy => by cases hy; exact copy_move_owner hm)
      (fun x y hx hy => by cases hy; subst hx; exact hsafe x o2 rfl rfl)
  have hm0 : copy_move input m (agent codes.length u d) d l fl = some (o2, p) :=
    copy_move_replay m hm
      ((readable_effect input m o (some o2) hcompat).mp (copy_move_readable hm))
  have hstep' : step t input (effect (some o2) m) c =
      some (o, effect o (effect (some o2) m), c') :=
    hreplay _ ((readable_effect input m (some o2) o (compatible_sym hcompat)).mpr hr)
  refine ⟨⟨⟨effect (some o2) m, codes⟩, set_flights u (set_phase d p (F u)) F⟩,
    ⟨⟨effect o (effect (some o2) m), replace_thread t c' codes⟩,
      set_flights u (set_phase d p (F u)) F⟩, ?_, ?_, ?_, ?_⟩
  · exact acopy_build (st := ⟨⟨m, codes⟩, F⟩) hlt (copy_step_build hf hm0)
  · exact aplain_build
      (st := ⟨⟨effect (some o2) m, codes⟩, set_flights u (set_phase d p (F u)) F⟩)
      hc hat hstep'
  · exact ⟨⟨rfl, fun address =>
      effects_commute input m (some o2) o (compatible_sym hcompat) address⟩, rfl⟩
  · refine reorders_adjacent trace ?_ (fun i g j h he hf => by cases hf) hdrf
    intro x y hx hy
    cases hy
    cases o with
    | none => cases hx
    | some obs =>
        cases hx
        apply independent_memory_memory
        rw [howner obs rfl, copy_move_owner hm]
        exact hne

theorem swap_copy_plain {t u d : Nat} {l : Bool} {c : Code}
    (trace : List Event) (hc : codes[t]? = some c) (hat : at_async c = none)
    (ha : aadvance input (AAction.Copy u d l) ⟨⟨m, codes⟩, F⟩ = some (e, s1))
    (hb : aadvance input (AAction.Thread t) s1 = some (f, s2))
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    aswapped input (AAction.Copy u d l) (AAction.Thread t) ⟨⟨m, codes⟩, F⟩ s2 e f trace := by
  have hsafe := drf_adjacent_safe hdrf
  obtain ⟨hlt0, o2, fs', hcs, rfl, rfl⟩ := acopy_view ha
  have hlt : u < codes.length := hlt0
  obtain ⟨fl, p, hf0, hm0, rfl⟩ := copy_step_view hcs
  have hf : find_flight d (F u) = some fl := hf0
  have hm : copy_move input m (agent codes.length u d) d l fl = some (o2, p) := hm0
  clear hlt0 hf0 hm0 hcs
  obtain ⟨o, m2, c', hstep, rfl, rfl⟩ := aplain_view
    (st := ⟨⟨effect (some o2) m, codes⟩, set_flights u (set_phase d p (F u)) F⟩) hc hat hb
  obtain ⟨hm2, hr, howner, hreplay⟩ := step_replay c hstep
  subst hm2
  have htlt : t < codes.length := nth_error_Some_lt hc
  have hne : agent codes.length u d ≠ t := by
    have := agent_ge codes.length u d
    omega
  have hcompat : compatible (some o2) o :=
    nonconflicting_compatible hne (fun x hx => by cases hx; exact copy_move_owner hm) howner
      (fun x y hx hy => by cases hx; subst hy; exact hsafe o2 y rfl rfl)
  have hstep0 : step t input m c = some (o, effect o m, c') :=
    hreplay m ((readable_effect input m (some o2) o hcompat).mp hr)
  have hm' : copy_move input (effect o m) (agent codes.length u d) d l fl = some (o2, p) :=
    copy_move_replay _ hm
      ((readable_effect input m o (some o2) (compatible_sym hcompat)).mpr
        (copy_move_readable hm))
  refine ⟨⟨⟨effect o m, replace_thread t c' codes⟩, F⟩,
    ⟨⟨effect (some o2) (effect o m), replace_thread t c' codes⟩,
      set_flights u (set_phase d p (F u)) F⟩, ?_, ?_, ?_, ?_⟩
  · exact aplain_build (st := ⟨⟨m, codes⟩, F⟩) hc hat hstep0
  · refine acopy_build (st := ⟨⟨effect o m, replace_thread t c' codes⟩, F⟩) (o := o2)
      (fs' := set_phase d p (F u)) ?_ ?_
    · show u < (replace_thread t c' codes).length
      rw [replace_thread_length]
      exact hlt
    · show copy_step input (effect o m) (agent (replace_thread t c' codes).length u d) d l
        (F u) = some (o2, set_phase d p (F u))
      rw [replace_thread_length]
      exact copy_step_build hf hm'
  · exact ⟨⟨rfl, fun address =>
      effects_commute input m o (some o2) (compatible_sym hcompat) address⟩, rfl⟩
  · refine reorders_adjacent trace ?_ (fun i g j h he hf => by cases he) hdrf
    intro x y hx hy
    cases hx
    cases o with
    | none => cases hy
    | some obs =>
        cases hy
        apply independent_memory_memory
        rw [howner obs rfl, copy_move_owner hm]
        exact hne

theorem swap_async_copy {t u d : Nat} {l : Bool} {c : Code} {op : AsyncOp}
    (trace : List Event) (hwf : ∀ w, one_per_dst (F w)) (hc : codes[t]? = some c) (hat : at_async c = some op)
    (ha : aadvance input (AAction.Thread t) ⟨⟨m, codes⟩, F⟩ = some (e, s1))
    (hb : aadvance input (AAction.Copy u d l) s1 = some (f, s2))
    (hen : aenabled input (AAction.Copy u d l) ⟨⟨m, codes⟩, F⟩)
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    aswapped input (AAction.Thread t) (AAction.Copy u d l) ⟨⟨m, codes⟩, F⟩ s2 e f trace := by
  obtain ⟨actors, fsA, has9, rfl, rfl⟩ := aasync_view (st := ⟨⟨m, codes⟩, F⟩) hc hat ha
  have has : async_step codes.length t op (F t) = some (actors, fsA) := has9
  clear has9
  obtain ⟨hlt0, o2, fs2, hcs1, rfl, rfl⟩ := acopy_view hb
  have hlt : u < codes.length := by
    rw [← replace_thread_length codes t (pass_async c)]
    exact hlt0
  have hcs : copy_step input m (agent codes.length u d) d l (set_flights t fsA F u) =
      some (o2, fs2) := by
    rw [← replace_thread_length codes t (pass_async c)]
    exact hcs1
  clear hlt0 hcs1
  obtain ⟨e0, s0, h0⟩ := hen
  obtain ⟨_, o0, fs0, hcs0, _, _⟩ := acopy_view h0
  obtain ⟨fl, p, hf0, hm0, _⟩ := copy_step_view hcs0
  have hf : find_flight d (F u) = some fl := hf0
  have hm : copy_move input m (agent codes.length u d) d l fl = some (o0, p) := hm0
  clear hf0 hm0 hcs0
  have htlt : t < codes.length := nth_error_Some_lt hc
  by_cases hut : u = t
  · subst hut
    obtain ⟨fl', hf', hm'⟩ := copy_move_after_async has hf hm
    rw [set_flights_same, copy_step_build hf' hm'] at hcs
    simp only [Option.some.injEq, Prod.mk.injEq] at hcs
    obtain ⟨rfl, rfl⟩ := hcs
    refine ⟨⟨⟨effect (some o0) m, codes⟩, set_flights u (set_phase d p (F u)) F⟩,
      ⟨⟨effect (some o0) m, replace_thread u (pass_async c) codes⟩,
        set_flights u (set_phase d p fsA) (set_flights u (set_phase d p (F u)) F)⟩,
      ?_, ?_, ?_, ?_⟩
    · exact acopy_build (st := ⟨⟨m, codes⟩, F⟩) hlt (copy_step_build hf hm)
    · refine aasync_build
        (st := ⟨⟨effect (some o0) m, codes⟩, set_flights u (set_phase d p (F u)) F⟩)
        (actors := actors) (fs' := set_phase d p fsA) hc hat ?_
      show async_step codes.length u op (set_flights u (set_phase d p (F u)) F u) =
        some (actors, set_phase d p fsA)
      rw [set_flights_same]
      exact async_step_after_copy p (hwf u) has hf (copy_move_unlanded hm)
    · refine ⟨⟨rfl, fun _ => rfl⟩, ?_⟩
      show set_flights u (set_phase d p fsA) (set_flights u fsA F) =
        set_flights u (set_phase d p fsA) (set_flights u (set_phase d p (F u)) F)
      rw [set_flights_set, set_flights_set]
    · refine reorders_adjacent trace ?_ (fun i g j h he hf => by cases he) hdrf
      intro x y hx hy
      cases hx
      cases hy
      apply independent_sym
      apply independent_memory_link
      rw [copy_move_owner hm]
      exact async_actors_fresh hlt (hwf u) has hf (copy_move_unlanded hm)
  · rw [set_flights_other _ _ hut, copy_step_build hf hm] at hcs
    simp only [Option.some.injEq, Prod.mk.injEq] at hcs
    obtain ⟨rfl, rfl⟩ := hcs
    refine ⟨⟨⟨effect (some o0) m, codes⟩, set_flights u (set_phase d p (F u)) F⟩,
      ⟨⟨effect (some o0) m, replace_thread t (pass_async c) codes⟩,
        set_flights t fsA (set_flights u (set_phase d p (F u)) F)⟩, ?_, ?_, ?_, ?_⟩
    · exact acopy_build (st := ⟨⟨m, codes⟩, F⟩) hlt (copy_step_build hf hm)
    · refine aasync_build
        (st := ⟨⟨effect (some o0) m, codes⟩, set_flights u (set_phase d p (F u)) F⟩)
        (actors := actors) (fs' := fsA) hc hat ?_
      show async_step codes.length t op (set_flights u (set_phase d p (F u)) F t) =
        some (actors, fsA)
      rw [set_flights_other _ _ (Ne.symm hut)]
      exact has
    · refine ⟨⟨rfl, fun _ => rfl⟩, ?_⟩
      show set_flights u (set_phase d p (F u)) (set_flights t fsA F) =
        set_flights t fsA (set_flights u (set_phase d p (F u)) F)
      exact set_flights_comm _ _ F hut
    · refine reorders_adjacent trace ?_ (fun i g j h he hf => by cases he) hdrf
      intro x y hx hy
      cases hx
      cases hy
      apply independent_sym
      apply independent_memory_link
      rw [copy_move_owner hm]
      exact (async_actors_other htlt hlt (Ne.symm hut) has).2 d

theorem swap_copy_async {t u d : Nat} {l : Bool} {c : Code} {op : AsyncOp}
    (trace : List Event) (hwf : ∀ w, one_per_dst (F w)) (hc : codes[t]? = some c) (hat : at_async c = some op)
    (ha : aadvance input (AAction.Copy u d l) ⟨⟨m, codes⟩, F⟩ = some (e, s1))
    (hb : aadvance input (AAction.Thread t) s1 = some (f, s2))
    (hen : aenabled input (AAction.Thread t) ⟨⟨m, codes⟩, F⟩)
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    aswapped input (AAction.Copy u d l) (AAction.Thread t) ⟨⟨m, codes⟩, F⟩ s2 e f trace := by
  obtain ⟨hlt0, o2, fs', hcs, rfl, rfl⟩ := acopy_view ha
  have hlt : u < codes.length := hlt0
  obtain ⟨fl, p, hf0, hm0, rfl⟩ := copy_step_view hcs
  have hf : find_flight d (F u) = some fl := hf0
  have hm : copy_move input m (agent codes.length u d) d l fl = some (o2, p) := hm0
  clear hlt0 hf0 hm0 hcs
  obtain ⟨actors, fsA, has2, rfl, rfl⟩ := aasync_view
    (st := ⟨⟨effect (some o2) m, codes⟩, set_flights u (set_phase d p (F u)) F⟩) hc hat hb
  have has1 : async_step codes.length t op (set_flights u (set_phase d p (F u)) F t) =
      some (actors, fsA) := has2
  clear has2
  obtain ⟨e0, s0, h0⟩ := hen
  obtain ⟨actors0, fsA0, has3, _, _⟩ := aasync_view (st := ⟨⟨m, codes⟩, F⟩) hc hat h0
  have has0 : async_step codes.length t op (F t) = some (actors0, fsA0) := has3
  clear has3
  have htlt : t < codes.length := nth_error_Some_lt hc
  by_cases hut : u = t
  · subst hut
    rw [set_flights_same, async_step_after_copy p (hwf u) has0 hf (copy_move_unlanded hm)] at has1
    simp only [Option.some.injEq, Prod.mk.injEq] at has1
    obtain ⟨rfl, rfl⟩ := has1
    refine ⟨⟨⟨m, replace_thread u (pass_async c) codes⟩, set_flights u fsA0 F⟩,
      ⟨⟨effect (some o2) m, replace_thread u (pass_async c) codes⟩,
        set_flights u (set_phase d p fsA0) (set_flights u fsA0 F)⟩, ?_, ?_, ?_, ?_⟩
    · exact aasync_build (st := ⟨⟨m, codes⟩, F⟩) hc hat has0
    · refine acopy_build
        (st := ⟨⟨m, replace_thread u (pass_async c) codes⟩, set_flights u fsA0 F⟩) (o := o2)
        (fs' := set_phase d p fsA0) ?_ ?_
      · show u < (replace_thread u (pass_async c) codes).length
        rw [replace_thread_length]
        exact hlt
      · show copy_step input m (agent (replace_thread u (pass_async c) codes).length u d) d l
          (set_flights u fsA0 F u) = some (o2, set_phase d p fsA0)
        rw [replace_thread_length, set_flights_same]
        obtain ⟨fl', hf', hm'⟩ := copy_move_after_async has0 hf hm
        exact copy_step_build hf' hm'
    · refine ⟨⟨rfl, fun _ => rfl⟩, ?_⟩
      show set_flights u (set_phase d p fsA0) (set_flights u (set_phase d p (F u)) F) =
        set_flights u (set_phase d p fsA0) (set_flights u fsA0 F)
      rw [set_flights_set, set_flights_set]
    · refine reorders_adjacent trace ?_ (fun i g j h he hf => by cases hf) hdrf
      intro x y hx hy
      cases hx
      cases hy
      apply independent_memory_link
      rw [copy_move_owner hm]
      exact async_actors_fresh hlt (hwf u) has0 hf (copy_move_unlanded hm)
  · rw [set_flights_other _ _ (Ne.symm hut), has0] at has1
    simp only [Option.some.injEq, Prod.mk.injEq] at has1
    obtain ⟨rfl, rfl⟩ := has1
    refine ⟨⟨⟨m, replace_thread t (pass_async c) codes⟩, set_flights t fsA0 F⟩,
      ⟨⟨effect (some o2) m, replace_thread t (pass_async c) codes⟩,
        set_flights u (set_phase d p (F u)) (set_flights t fsA0 F)⟩, ?_, ?_, ?_, ?_⟩
    · exact aasync_build (st := ⟨⟨m, codes⟩, F⟩) hc hat has0
    · refine acopy_build
        (st := ⟨⟨m, replace_thread t (pass_async c) codes⟩, set_flights t fsA0 F⟩) (o := o2)
        (fs' := set_phase d p (F u)) ?_ ?_
      · show u < (replace_thread t (pass_async c) codes).length
        rw [replace_thread_length]
        exact hlt
      · show copy_step input m (agent (replace_thread t (pass_async c) codes).length u d) d l
          (set_flights t fsA0 F u) = some (o2, set_phase d p (F u))
        rw [replace_thread_length, set_flights_other _ _ hut]
        exact copy_step_build hf hm
    · refine ⟨⟨rfl, fun _ => rfl⟩, ?_⟩
      show set_flights t fsA0 (set_flights u (set_phase d p (F u)) F) =
        set_flights u (set_phase d p (F u)) (set_flights t fsA0 F)
      exact set_flights_comm _ _ F (Ne.symm hut)
    · refine reorders_adjacent trace ?_ (fun i g j h he hf => by cases hf) hdrf
      intro x y hx hy
      cases hx
      cases hy
      apply independent_memory_link
      rw [copy_move_owner hm]
      exact (async_actors_other htlt hlt (Ne.symm hut) has0).2 d

theorem swap_release_copy {u d : Nat} {l : Bool} {i : Instance} (trace : List Event)
    (ha : aadvance input (AAction.Release i) ⟨⟨m, codes⟩, F⟩ = some (e, s1))
    (hb : aadvance input (AAction.Copy u d l) s1 = some (f, s2))
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    aswapped input (AAction.Release i) (AAction.Copy u d l) ⟨⟨m, codes⟩, F⟩ s2 e f trace := by
  obtain ⟨harr, hunk, rfl, rfl⟩ := arelease_view ha
  obtain ⟨hlt0, o2, fs', hcs0, rfl, rfl⟩ := acopy_view hb
  have hlt : u < codes.length := by
    rw [← release_length i codes]
    exact hlt0
  have hcs : copy_step input m (agent codes.length u d) d l (F u) = some (o2, fs') := by
    rw [← release_length i codes]
    exact hcs0
  clear hlt0 hcs0
  refine ⟨⟨⟨effect (some o2) m, codes⟩, set_flights u fs' F⟩,
    ⟨⟨effect (some o2) m, release i codes⟩, set_flights u fs' F⟩, ?_, ?_, ?_, ?_⟩
  · exact acopy_build (st := ⟨⟨m, codes⟩, F⟩) hlt hcs
  · exact arelease_build (st := ⟨⟨effect (some o2) m, codes⟩, set_flights u fs' F⟩) harr hunk
  · exact astate_equiv_refl _ _
  · obtain ⟨fl, p, hf, hm, _⟩ := copy_step_view hcs
    refine reorders_adjacent trace ?_ (fun i g j h he hf => by cases hf) hdrf
    intro x y hx hy
    cases hx
    cases hy
    apply independent_sym
    apply independent_memory_sync
    rw [copy_move_owner hm]
    intro hin
    have h4 : agent codes.length u d < codes.length := select_bound hin
    have h5 := agent_ge codes.length u d
    omega

theorem swap_copy_release {u d : Nat} {l : Bool} {i : Instance} (trace : List Event)
    (ha : aadvance input (AAction.Copy u d l) ⟨⟨m, codes⟩, F⟩ = some (e, s1))
    (hb : aadvance input (AAction.Release i) s1 = some (f, s2))
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    aswapped input (AAction.Copy u d l) (AAction.Release i) ⟨⟨m, codes⟩, F⟩ s2 e f trace := by
  obtain ⟨hlt0, o2, fs', hcs0, rfl, rfl⟩ := acopy_view ha
  obtain ⟨harr, hunk, rfl, rfl⟩ := arelease_view hb
  have hlt : u < codes.length := hlt0
  have hcs : copy_step input m (agent codes.length u d) d l (F u) = some (o2, fs') := hcs0
  clear hlt0 hcs0
  refine ⟨⟨⟨m, release i codes⟩, F⟩,
    ⟨⟨effect (some o2) m, release i codes⟩, set_flights u fs' F⟩, ?_, ?_, ?_, ?_⟩
  · exact arelease_build (st := ⟨⟨m, codes⟩, F⟩) harr hunk
  · refine acopy_build (st := ⟨⟨m, release i codes⟩, F⟩) (o := o2) (fs' := fs') ?_ ?_
    · show u < (release i codes).length
      rw [release_length]
      exact hlt
    · show copy_step input m (agent (release i codes).length u d) d l (F u) = some (o2, fs')
      rw [release_length]
      exact hcs
  · exact astate_equiv_refl _ _
  · obtain ⟨fl, p, hf, hm, _⟩ := copy_step_view hcs
    refine reorders_adjacent trace ?_ (fun i g j h he hf => by cases he) hdrf
    intro x y hx hy
    cases hx
    cases hy
    apply independent_memory_sync
    rw [copy_move_owner hm]
    intro hin
    have h4 : agent codes.length u d < codes.length := select_bound hin
    have h5 := agent_ge codes.length u d
    omega

theorem swap_copy_copy {t d u d' : Nat} {l l' : Bool} (trace : List Event)
    (hneq : AAction.Copy t d l ≠ AAction.Copy u d' l')
    (ha : aadvance input (AAction.Copy t d l) ⟨⟨m, codes⟩, F⟩ = some (e, s1))
    (hb : aadvance input (AAction.Copy u d' l') s1 = some (f, s2))
    (hen : aenabled input (AAction.Copy u d' l') ⟨⟨m, codes⟩, F⟩)
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    aswapped input (AAction.Copy t d l) (AAction.Copy u d' l') ⟨⟨m, codes⟩, F⟩ s2 e f
      trace := by
  have hsafe := drf_adjacent_safe hdrf
  obtain ⟨hlt0, o1, fs1, hcs1, rfl, rfl⟩ := acopy_view ha
  have hlt : t < codes.length := hlt0
  obtain ⟨fl1, p1, hf10, hm10, rfl⟩ := copy_step_view hcs1
  have hf1 : find_flight d (F t) = some fl1 := hf10
  have hm1 : copy_move input m (agent codes.length t d) d l fl1 = some (o1, p1) := hm10
  clear hlt0 hf10 hm10 hcs1
  obtain ⟨hlu0, o2, fs2, hcs2, rfl, rfl⟩ := acopy_view hb
  have hlu : u < codes.length := hlu0
  obtain ⟨fl2, p2, hf20, hm20, rfl⟩ := copy_step_view hcs2
  have hf2 : find_flight d' (set_flights t (set_phase d p1 (F t)) F u) = some fl2 := hf20
  have hm2 : copy_move input (effect (some o1) m) (agent codes.length u d') d' l' fl2 =
      some (o2, p2) := hm20
  clear hlu0 hf20 hm20 hcs2
  have hdiff : t ≠ u ∨ d ≠ d' := by
    by_cases hsame : t = u ∧ d = d'
    · exfalso
      obtain ⟨rfl, rfl⟩ := hsame
      obtain ⟨e0, s0, h0⟩ := hen
      obtain ⟨_, o0, fs0, hcs0, _, _⟩ := acopy_view h0
      obtain ⟨fl0, p0, hf0, hm0, _⟩ := copy_step_view hcs0
      have hf0' : find_flight d (F t) = some fl0 := hf0
      rw [hf1] at hf0'
      cases hf0'
      have hl := copy_move_one hm1 hm0
      subst hl
      exact hneq rfl
    · omega
  have hf2' : find_flight d' (F u) = some fl2 := by
    rw [← find_flight_after_copy (t := u) (u := t) (d := d') (d' := d) p1 F (by omega)]
    exact hf2
  have hown : agent codes.length t d ≠ agent codes.length u d' := by
    intro heq
    obtain ⟨h1, h2⟩ := agent_inj hlt hlu heq
    omega
  have hcompat : compatible (some o1) (some o2) :=
    nonconflicting_compatible hown (fun x hx => by cases hx; exact copy_move_owner hm1)
      (fun y hy => by cases hy; exact copy_move_owner hm2)
      (fun x y hx hy => by cases hx; cases hy; exact hsafe o1 o2 rfl rfl)
  have hm2' : copy_move input m (agent codes.length u d') d' l' fl2 = some (o2, p2) :=
    copy_move_replay m hm2
      ((readable_effect input m (some o1) (some o2) hcompat).mp (copy_move_readable hm2))
  have hm1' : copy_move input (effect (some o2) m) (agent codes.length t d) d l fl1 =
      some (o1, p1) :=
    copy_move_replay _ hm1
      ((readable_effect input m (some o2) (some o1) (compatible_sym hcompat)).mpr
        (copy_move_readable hm1))
  have hf1' : find_flight d (set_flights u (set_phase d' p2 (F u)) F t) = some fl1 := by
    rw [find_flight_after_copy p2 F hdiff]
    exact hf1
  refine ⟨⟨⟨effect (some o2) m, codes⟩, set_flights u (set_phase d' p2 (F u)) F⟩,
    ⟨⟨effect (some o1) (effect (some o2) m), codes⟩,
      set_flights t (set_phase d p1 (set_flights u (set_phase d' p2 (F u)) F t))
        (set_flights u (set_phase d' p2 (F u)) F)⟩, ?_, ?_, ?_, ?_⟩
  · exact acopy_build (st := ⟨⟨m, codes⟩, F⟩) hlu (copy_step_build hf2' hm2')
  · exact acopy_build
      (st := ⟨⟨effect (some o2) m, codes⟩, set_flights u (set_phase d' p2 (F u)) F⟩) hlt
      (copy_step_build hf1' hm1')
  · exact ⟨⟨rfl, fun address =>
      effects_commute input m (some o2) (some o1) (compatible_sym hcompat) address⟩,
      copy_flights_comm p1 p2 F hdiff⟩
  · refine reorders_adjacent trace ?_ (fun i g j h he hf => by cases he) hdrf
    intro x y hx hy
    cases hx
    cases hy
    apply independent_memory_memory
    rw [copy_move_owner hm1, copy_move_owner hm2]
    exact hown

end Swaps

theorem asteps_swap_actions {input : Nat → Nat} {a b : AAction} {s : AState}
    {e : Option Event} {s1 : AState} {f : Option Event} {s2 : AState} (trace : List Event)
    (hneq : a ≠ b) (hwf : awf s)
    (ha : aadvance input a s = some (e, s1))
    (hb : aadvance input b s1 = some (f, s2)) (henabled : aenabled input b s)
    (hdrf : MemDRF (emit_event e (emit_event f trace))) :
    aswapped input a b s s2 e f trace := by
  obtain ⟨⟨m, codes⟩, F⟩ := s
  cases a with
  | Thread t =>
      obtain ⟨c, hc⟩ := athread_code ha
      have hc : codes[t]? = some c := hc
      cases b with
      | Thread u =>
          have htu : t ≠ u := fun h => hneq (by rw [h])
          obtain ⟨e0, s0, h0⟩ := henabled
          obtain ⟨cu, hcu⟩ := athread_code h0
          have hcu : codes[u]? = some cu := hcu
          cases hat : at_async c with
          | none =>
              cases hatu : at_async cu with
              | none => exact swap_plain_plain trace htu hc hat hcu hatu ha hb h0 hdrf
              | some opu => exact swap_plain_async trace htu hc hat hcu hatu ha hb hdrf
          | some op =>
              cases hatu : at_async cu with
              | none => exact swap_async_plain trace htu hc hat hcu hatu ha hb hdrf
              | some opu => exact swap_async_async trace htu hc hat hcu hatu ha hb hdrf
      | Release i =>
          cases hat : at_async c with
          | none => exact swap_plain_release trace hc hat ha hb henabled hdrf
          | some op => exact swap_async_release trace hc hat ha hb henabled hdrf
      | Copy u d l =>
          cases hat : at_async c with
          | none => exact swap_plain_copy trace hc hat ha hb hdrf
          | some op => exact swap_async_copy trace hwf hc hat ha hb henabled hdrf
  | Release i =>
      cases b with
      | Thread u =>
          obtain ⟨e0, s0, h0⟩ := henabled
          obtain ⟨cu, hcu⟩ := athread_code h0
          have hcu : codes[u]? = some cu := hcu
          cases hatu : at_async cu with
          | none => exact swap_release_plain trace hcu hatu ha hb h0 hdrf
          | some op => exact swap_release_async trace hcu hatu ha hb hdrf
      | Release j =>
          exact swap_release_release trace (fun h => hneq (by rw [h])) ha hb henabled hdrf
      | Copy u d l => exact swap_release_copy trace ha hb hdrf
  | Copy t d l =>
      cases b with
      | Thread u =>
          obtain ⟨e0, s0, h0⟩ := henabled
          obtain ⟨cu, hcu⟩ := athread_code h0
          have hcu : codes[u]? = some cu := hcu
          cases hatu : at_async cu with
          | none => exact swap_copy_plain trace hcu hatu ha hb hdrf
          | some op => exact swap_copy_async trace hwf hcu hatu ha hb ⟨e0, s0, h0⟩ hdrf
      | Release i => exact swap_copy_release trace ha hb hdrf
      | Copy u d' l' => exact swap_copy_copy trace hneq ha hb henabled hdrf

/-! Agreement, as in `Agree`. -/

/-- Move an enabled action to the front of a completed DRF execution. -/
theorem apull_enabled {input : Nat → Nat} {s : AState} {trace : List Event} {last : AState}
    (hexec : aexecution input s trace last) :
    awf s → afinished last → MemDRF trace → ∀ a, aenabled input a s →
    ∃ e s' tail final,
      aadvance input a s = some (e, s') ∧
      aexecution input s' tail final ∧ afinished final ∧
      astate_equiv input last final ∧ reorders trace (emit_event e tail) := by
  induction hexec with
  | aexecution_refl s =>
      intro _ hdone _ a henabled
      exact absurd henabled (afinished_not_enabled hdone)
  | aexecution_step b s e s1 trace last hstep hexec ih =>
      intro hwf hdone hdrf a henabled
      by_cases hba : b = a
      · subst hba
        exact ⟨e, s1, trace, last, hstep, hexec, hdone, astate_equiv_refl input last,
          reorders.reorders_refl _⟩
      · have hnext : aenabled input a s1 :=
          aenabled_after_distinct (fun h => hba h.symm) hwf henabled hstep
        have htail : MemDRF trace := memory_drf_emit_tail hdrf
        obtain ⟨f, s1', tail, final, hfirst, hrest, hfinished, hequiv, horder⟩ :=
          ih (aadvance_awf hwf hstep) hdone htail a hnext
        have hreordered : MemDRF (emit_event e (emit_event f tail)) :=
          reorders_memory_drf (reorders_emit e horder) hdrf
        obtain ⟨s0', s2', hfront, hsecond, hsame, hswap⟩ :=
          asteps_swap_actions tail hba hwf hstep hfirst henabled hreordered
        obtain ⟨final', hrest', hfinal⟩ := aexecution_equiv hrest s2' hsame
        refine ⟨f, s0', emit_event e tail, final', hfront,
          aexecution.aexecution_step b s0' e s2' tail final' hsecond hrest',
          afinished_equiv hfinal hfinished, astate_equiv_trans hequiv hfinal, ?_⟩
        exact reorders.reorders_trans _ _ _ (reorders_emit e horder) hswap

theorem afinished_execution {input : Nat → Nat} {s : AState} {trace : List Event}
    {last : AState} (hdone : afinished s) (hexec : aexecution input s trace last) :
    trace = [] ∧ last = s := by
  cases hexec with
  | aexecution_refl => exact ⟨rfl, rfl⟩
  | aexecution_step a _ e s' trace' _ hstep _ =>
      exact absurd ⟨e, s', hstep⟩ (afinished_not_enabled hdone)

/-- Any execution, finished or not, matches the start of a completed DRF
one. -/
theorem aprefix_agreement {input : Nat → Nat} {s : AState} {trace : List Event}
    {last : AState} (htarget : aexecution input s trace last) :
    awf s → ∀ reference_trace reference_last,
      aexecution input s reference_trace reference_last →
      afinished reference_last → MemDRF reference_trace →
      ∃ rest final,
        aexecution input last rest final ∧ afinished final ∧
        astate_equiv input reference_last final ∧
        reorders reference_trace (trace ++ rest) := by
  induction htarget with
  | aexecution_refl s =>
      intro _ rt rl href hrefdone _
      exact ⟨rt, rl, href, hrefdone, astate_equiv_refl input rl, reorders.reorders_refl _⟩
  | aexecution_step a s e s' trace last hstep _ ih =>
      intro hwf rt rl href hrefdone hdrf
      have henabled : aenabled input a s := ⟨e, s', hstep⟩
      obtain ⟨f, next, tail, final, hfront, hrest, hfinished, hequiv, horder⟩ :=
        apull_enabled href hwf hrefdone hdrf a henabled
      rw [hstep] at hfront
      simp only [Option.some.injEq, Prod.mk.injEq] at hfront
      obtain ⟨rfl, rfl⟩ := hfront
      have htail : MemDRF tail := memory_drf_emit_tail (reorders_memory_drf horder hdrf)
      obtain ⟨rest, final', hcomplete, hdone, hequiv', horder'⟩ :=
        ih (aadvance_awf hwf hstep) tail final hrest hfinished htail
      refine ⟨rest, final', hcomplete, hdone, astate_equiv_trans hequiv hequiv', ?_⟩
      rw [← emit_event_app]
      exact reorders.reorders_trans _ _ _ horder (reorders_emit _ horder')

/-- Every completed execution of the reference, under any schedule, is a
reordering of a completed memory-DRF one, and ends in the same state. -/
theorem acompleted_agreement {input : Nat → Nat} {s : AState} {trace : List Event}
    {last : AState} (hwf : awf s) (htarget : aexecution input s trace last) (hdone : afinished last)
    {reference_trace : List Event} {reference_last : AState}
    (href : aexecution input s reference_trace reference_last)
    (hrefdone : afinished reference_last) (hdrf : MemDRF reference_trace) :
    astate_equiv input reference_last last ∧ reorders reference_trace trace := by
  obtain ⟨rest, final, hcomplete, _, hequiv, horder⟩ :=
    aprefix_agreement htarget hwf _ _ href hrefdone hdrf
  obtain ⟨rfl, rfl⟩ := afinished_execution hdone hcomplete
  rw [List.append_nil] at horder
  exact ⟨hequiv, horder⟩

end WarpDRF
