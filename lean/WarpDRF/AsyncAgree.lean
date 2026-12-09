import WarpDRF.AsyncCommute

/-
The guarantee for asynchronous copies: on a kernel whose reference trace is
memory DRF, every completed run of the target (delayed visibility, copies
that complete at any time) has the reference's observations.

The target is matched step by step with the reference of `Async` under the
same schedule, as `Delayed` does for plain writes. What is new is who sees a
pending write. A write of a thread is seen by the thread and by the copies
it has in flight, which read through its view. The write of a copy is seen
by the copy alone until the await hands it to the issuer. The invariant says
that every event that happens after a pending write belongs to actors that
see it, so an access by any other actor is a race.
-/

namespace WarpDRF

open Mode Code

/-! Happens-before on a trace that grows. -/

theorem hb_step_prefix {pre suf : List Event} {i j : Nat} (hj : j < pre.length)
    (h : hb_step (pre ++ suf) i j) : hb_step pre i j := by
  obtain ⟨hlt, e, f, t, he, hf, het, hft⟩ := h
  rw [List.getElem?_append_left (by omega)] at he
  rw [List.getElem?_append_left hj] at hf
  exact ⟨hlt, e, f, t, he, hf, het, hft⟩

theorem hb_prefix {pre suf : List Event} {i j : Nat} (h : hb (pre ++ suf) i j) :
    j < pre.length → hb pre i j := by
  unfold hb at h ⊢
  induction h with
  | single hstep => intro hj; exact Relation.TransGen.single (hb_step_prefix hj hstep)
  | tail _ hstep ih =>
      intro hj
      have := hstep.1
      exact Relation.TransGen.tail (ih (by omega)) (hb_step_prefix hj hstep)

/-- The last step into a new event comes from an event of the old trace
that shares an actor with it. -/
theorem hb_into_new {pre : List Event} {ev : Event} {p : Nat}
    (h : hb (pre ++ [ev]) p pre.length) :
    ∃ k e x, (k = p ∨ hb pre p k) ∧ pre[k]? = some e ∧ involves e x ∧ involves ev x := by
  unfold hb at h
  cases h with
  | single hstep =>
      obtain ⟨hlt, e, f, t, he, hf, het, hft⟩ := hstep
      rw [List.getElem?_append_left hlt] at he
      rw [getElem?_append_length pre ev []] at hf
      cases hf
      exact ⟨p, e, t, Or.inl rfl, he, het, hft⟩
  | tail hfirst hstep =>
      rename_i k
      obtain ⟨hlt, e, f, t, he, hf, het, hft⟩ := hstep
      rw [List.getElem?_append_left hlt] at he
      rw [getElem?_append_length pre ev []] at hf
      cases hf
      exact ⟨k, e, t, Or.inr (hb_prefix hfirst hlt), he, het, hft⟩

/-! Who sees a pending write. -/

/-- The actors that see a pending write held by `h`: `h` itself and, when
`h` is a thread, its copies in flight. -/
def sees (n h x : Nat) : Prop := x = h ∨ (h < n ∧ ∃ d, x = agent n h d)

theorem sees_self (n h : Nat) : sees n h h := Or.inl rfl

theorem sees_own_agent {n t : Nat} (ht : t < n) (d : Nat) : sees n t (agent n t d) :=
  Or.inr ⟨ht, d, rfl⟩

theorem sees_thread {n h t : Nat} (ht : t < n) (h1 : sees n h t) : h = t := by
  rcases h1 with rfl | ⟨_, d, rfl⟩
  · rfl
  · have := agent_ge n h d
    omega

theorem sees_agent {n h t d : Nat} (ht : t < n) (h1 : sees n h (agent n t d)) :
    h = agent n t d ∨ h = t := by
  rcases h1 with heq | ⟨hh, d', heq⟩
  · exact Or.inl heq.symm
  · exact Or.inr (agent_inj ht hh heq).1.symm

/-- The write is in the history, by an actor that sees it, and every event
that happens after it belongs to actors that see it. -/
def held (n : Nat) (history : List Event) (w : PendingWrite) : Prop :=
  ∃ p o, history[p]? = some (Event.Memory ⟨av_write o w.location, w.contents⟩) ∧
    sees n w.owner o ∧
    ∀ q e x, hb history p q → history[q]? = some e → involves e x → sees n w.owner x

/-- A pending write stays held, possibly by a new holder `h'`, after an
event whose actors the new holder sees whenever the event shares an actor
with what happened after the write. -/
theorem held_extend {n : Nat} {history : List Event} {w : PendingWrite} (ev : Event)
    (h' : Nat) (hheld : held n history w)
    (hmono : ∀ x, sees n w.owner x → sees n h' x)
    (hnew : ∀ x y, involves ev x → sees n w.owner x → involves ev y → sees n h' y) :
    held n (history ++ [ev]) { w with owner := h' } := by
  obtain ⟨p, o, hp, ho, hall⟩ := hheld
  have hplt : p < history.length := nth_error_Some_lt hp
  refine ⟨p, o, by rw [List.getElem?_append_left hplt]; exact hp, hmono o ho, ?_⟩
  intro q e x hhb hq hx
  by_cases hql : q < history.length
  · rw [List.getElem?_append_left hql] at hq
    exact hmono x (hall q e x (hb_prefix hhb hql) hq hx)
  · have hqe : q = history.length := by
      have := nth_error_Some_lt hq
      simp at this
      omega
    subst hqe
    rw [getElem?_append_length history ev []] at hq
    cases hq
    obtain ⟨k, ek, x0, hk, hek, hx0, hev0⟩ := hb_into_new hhb
    have hsee : sees n w.owner x0 := by
      rcases hk with rfl | hk
      · rw [hp] at hek
        cases hek
        have h0 : o = x0 := hx0
        rw [← h0]
        exact ho
      · exact hall k ek x0 hk hek hx0
    exact hnew x0 x hev0 hsee hx

theorem held_memory {n : Nat} {history : List Event} {w : PendingWrite} (o : Observation)
    (hheld : held n history w) : held n (history ++ [Event.Memory o]) w :=
  held_extend (Event.Memory o) w.owner hheld (fun _ h => h) (fun x y hx hs hy => by
    have h1 : o.access.av_owner = x := hx
    have h2 : o.access.av_owner = y := hy
    rw [← h2, h1]
    exact hs)

theorem held_new (n : Nat) (history : List Event) (w : PendingWrite) :
    held n (history ++ [write_event w]) w := by
  refine ⟨history.length, w.owner, getElem?_append_length history _ [], sees_self n _, ?_⟩
  intro q e x hhb hq _
  have h1 := hb_lt hhb
  have h2 := nth_error_Some_lt hq
  simp at h2
  omega

/-- In a memory-DRF trace, an access right after the history to the location
of a pending write is by an actor that sees the write. -/
theorem pending_seen {n : Nat} {history rest : List Event} {w : PendingWrite}
    {o : Observation} (hheld : held n history w)
    (hdrf : MemDRF ((history ++ [Event.Memory o]) ++ rest))
    (hindex : o.access.av_index = w.location) : sees n w.owner o.access.av_owner := by
  obtain ⟨p, wr, hp, hwr, hall⟩ := hheld
  have hplt : p < history.length := nth_error_Some_lt hp
  by_cases hown : o.access.av_owner = wr
  · rw [hown]
    exact hwr
  · have hp' : ((history ++ [Event.Memory o]) ++ rest)[p]? =
        some (Event.Memory ⟨av_write wr w.location, w.contents⟩) := by
      rw [List.append_assoc, List.getElem?_append_left hplt]
      exact hp
    have hq' : ((history ++ [Event.Memory o]) ++ rest)[history.length]? =
        some (Event.Memory o) := by
      rw [List.append_assoc]
      exact getElem?_append_length history _ _
    have hconflict : Conflict (av_write wr w.location) o.access :=
      Conflict.conflict_l (fun h => hown h.symm) hindex.symm rfl
    rcases hdrf _ _ _ _ hp' hq' hconflict with hhb | hhb
    · have hhb' : hb (history ++ [Event.Memory o]) p history.length :=
        hb_prefix hhb (by simp)
      obtain ⟨k, ek, x0, hk, hek, hx0, hev0⟩ := hb_into_new hhb'
      have hx : o.access.av_owner = x0 := hev0
      rw [hx]
      rcases hk with rfl | hk
      · rw [hp] at hek
        cases hek
        have h0 : wr = x0 := hx0
        rw [← h0]
        exact hwr
      · exact hall k ek x0 hk hek hx0
    · have := hb_lt hhb
      omega

/-- Among pending writes to one location, the holder of a newer one is seen
by the older one. The list has the newest write first. -/
def newer_seen (n : Nat) (pending : List PendingWrite) : Prop :=
  pending.Pairwise (fun wnew wold =>
    wnew.location = wold.location → sees n wold.owner wnew.owner)

/-- A pending write held by a copy belongs to a copy that has landed. -/
def landed_flights (n : Nat) (flights : Nat → List Flight) (pending : List PendingWrite) :
    Prop :=
  ∀ w, w ∈ pending → ∀ t d, t < n → w.owner = agent n t d →
    ∃ fl, find_flight d (flights t) = some fl ∧ fl.phase = Phase.landed

/-- An access keeps the pending writes held and ordered; a write joins
them. -/
theorem pending_after_access {n : Nat} {history : List Event} {pending : List PendingWrite}
    (owner : Nat) (o : Option Observation)
    (howner : ∀ x, o = some x → x.access.av_owner = owner)
    (hheld : ∀ w, w ∈ pending → held n history w)
    (hpair : newer_seen n pending)
    (hsee : ∀ x, o = some x → ∀ w, w ∈ pending → w.location = x.access.av_index →
      sees n w.owner owner) :
    (∀ w, w ∈ buffer o owner pending →
      held n (history ++ emit_event (o.map Event.Memory) []) w) ∧
    newer_seen n (buffer o owner pending) := by
  match o with
  | none =>
      refine ⟨?_, hpair⟩
      intro w hw
      simp only [Option.map_none, emit_event, List.append_nil]
      exact hheld w hw
  | some ⟨⟨ow, ix, m_read⟩, v⟩ =>
      refine ⟨?_, hpair⟩
      intro w hw
      exact held_memory _ (hheld w hw)
  | some ⟨⟨ow, ix, m_write⟩, v⟩ =>
      have hown : ow = owner := howner _ rfl
      subst hown
      constructor
      · intro w hw
        have hw' : w = ⟨ow, ix, v⟩ ∨ w ∈ pending := by simpa [buffer] using hw
        rcases hw' with rfl | hw'
        · exact held_new n history ⟨ow, ix, v⟩
        · exact held_memory _ (hheld w hw')
      · show newer_seen n (⟨ow, ix, v⟩ :: pending)
        exact List.pairwise_cons.mpr
          ⟨fun wold hwold hloc => hsee _ rfl wold hwold hloc.symm, hpair⟩

theorem mem_buffer {o : Option Observation} {owner : Nat} {pending : List PendingWrite}
    {w : PendingWrite} (h : w ∈ buffer o owner pending) :
    w ∈ pending ∨ ∃ x, o = some x ∧ x.access.av_mode = m_write ∧ w.owner = owner := by
  match o with
  | none => exact Or.inl h
  | some ⟨⟨ow, ix, m_read⟩, v⟩ => exact Or.inl h
  | some ⟨⟨ow, ix, m_write⟩, v⟩ =>
      have hw' : w = ⟨owner, ix, v⟩ ∨ w ∈ pending := by simpa [buffer] using h
      rcases hw' with rfl | hw'
      · exact Or.inr ⟨_, rfl, rfl, rfl⟩
      · exact Or.inl hw'

/-! Publishing. -/

theorem adopt_one_location (tid : Nat) (actors : List Nat) (w : PendingWrite) :
    (adopt_one tid actors w).location = w.location := by
  unfold adopt_one
  split <;> rfl

theorem adopt_one_contents (tid : Nat) (actors : List Nat) (w : PendingWrite) :
    (adopt_one tid actors w).contents = w.contents := by
  unfold adopt_one
  split <;> rfl

theorem adopt_one_in {tid : Nat} {actors : List Nat} {w : PendingWrite}
    (h : w.owner ∈ actors) : adopt_one tid actors w = { w with owner := tid } := by
  simp [adopt_one, h]

theorem adopt_one_out {tid : Nat} {actors : List Nat} {w : PendingWrite}
    (h : w.owner ∉ actors) : adopt_one tid actors w = w := by
  simp [adopt_one, h]

theorem publish_adopt (tid : Nat) (actors : List Nat) (pending : List PendingWrite)
    (m : Mem) : publish (adopt tid actors pending) m = publish pending m := by
  induction pending with
  | nil => rfl
  | cons w rest ih =>
      have ih' : publish (List.map (adopt_one tid actors) rest) m = publish rest m := ih
      simp only [adopt, List.map_cons, publish, adopt_one_location, adopt_one_contents, ih']

/-- Publishing one part of the pending writes before the other gives the
same memory when no write of the part published first is newer than a write
to the same location that stays pending. -/
theorem load_publish_ordered (input : Nat → Nat) (q : PendingWrite → Bool)
    (writes : List PendingWrite) (m : Mem) (a : Nat)
    (h : writes.Pairwise (fun wnew wold =>
      wnew.location = wold.location → q wnew = true → q wold = true)) :
    load input
      (publish (writes.filter (fun w => !q w)) (publish (writes.filter q) m)) a =
    load input (publish writes m) a := by
  induction writes with
  | nil => rfl
  | cons w rest ih =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
      have ih' := ih htail
      cases hq : q w with
      | true =>
          rw [List.filter_cons_of_pos hq, List.filter_cons_of_neg (by simp [hq])]
          by_cases hloc : w.location = a
          · rw [load_publish_untouched]
            · simp only [publish, load_add, hloc, if_true]
            · intro x hx hxloc
              obtain ⟨hx', hneg⟩ := List.mem_filter.mp hx
              have hqx := hhead x hx' (hloc.trans hxloc.symm) hq
              rw [hqx] at hneg
              simp at hneg
          · have h1 : load input
                (publish (rest.filter (fun w => !q w)) (publish (w :: rest.filter q) m)) a =
                load input
                  (publish (rest.filter (fun w => !q w)) (publish (rest.filter q) m)) a := by
              apply load_publish_equiv
              simp only [publish, load_add, if_neg hloc]
            rw [h1, ih']
            simp only [publish, load_add, if_neg hloc]
      | false =>
          rw [List.filter_cons_of_pos (p := fun w => !q w) (by simp [hq]),
            List.filter_cons_of_neg (p := q) (by simp [hq])]
          simp only [publish, load_add]
          rw [ih']

/-! Steps of the target. -/

theorem async_actors_self {n tid : Nat} {op : AsyncOp} {fs : List Flight}
    {actors : List Nat} {fs' : List Flight}
    (h : async_step n tid op fs = some (actors, fs')) : tid ∈ actors := by
  rcases async_step_cases h with ⟨_, _, _, _, _, _, _, _, rfl, _⟩ | ⟨_, rfl, _⟩ |
    ⟨_, _, _, rfl, _⟩ <;> simp

theorem find_flight_set_phase_same {d : Nat} {fs : List Flight} {fl : Flight} (p : Phase)
    (h : find_flight d fs = some fl) :
    find_flight d (set_phase d p fs) = some { fl with phase := p } := by
  induction fs with
  | nil => cases h
  | cons f fs ih =>
      have hcons : set_phase d p (f :: fs) =
          (if f.dst = d then { f with phase := p } else f) :: set_phase d p fs := rfl
      have h' : List.find? (fun f => f.dst == d) (f :: fs) = some fl := h
      have ih' : List.find? (fun f => f.dst == d) fs = some fl →
          List.find? (fun f => f.dst == d) (set_phase d p fs) = some { fl with phase := p } := ih
      show List.find? (fun f => f.dst == d) (set_phase d p (f :: fs)) =
        some { fl with phase := p }
      rw [hcons, List.find?_cons]
      rw [List.find?_cons] at h'
      by_cases hf : f.dst = d
      · simp only [hf, beq_self_eq_true, Option.some.injEq] at h'
        subst h'
        simp [hf]
      · have hfd : (f.dst == d) = false := by simpa using hf
        simp only [hfd] at h'
        simp only [hf, if_false, hfd]
        exact ih' h'

theorem copy_move_access {input : Nat → Nat} {m m' : Mem} {owner dst : Nat} {land : Bool}
    {fl : Flight} {o o' : Observation} {p p' : Phase}
    (h : copy_move input m owner dst land fl = some (o, p))
    (h' : copy_move input m' owner dst land fl = some (o', p')) : o.access = o'.access := by
  rcases copy_move_cases h with ⟨hl, _, rfl, _⟩ | ⟨hl, v, _, rfl, _⟩ <;>
    rcases copy_move_cases h' with ⟨hl', _, rfl, _⟩ | ⟨hl', v', _, rfl, _⟩
  · rfl
  · rw [hl] at hl'; cases hl'
  · rw [hl] at hl'; cases hl'
  · rfl

theorem adthread_code {input : Nat → Nat} {tid : Nat} {st : ADState} {e : Option Event}
    {st' : ADState} (h : adadvance input (AAction.Thread tid) st = some (e, st')) :
    ∃ c, st.d.dcodes[tid]? = some c := by
  cases hc : st.d.dcodes[tid]? with
  | none => simp [adadvance, hc] at h
  | some c => exact ⟨c, rfl⟩

theorem adasync_view {input : Nat → Nat} {tid : Nat} {st : ADState} {e : Option Event}
    {st' : ADState} {c : Code} {op : AsyncOp}
    (hc : st.d.dcodes[tid]? = some c) (hat : at_async c = some op)
    (h : adadvance input (AAction.Thread tid) st = some (e, st')) :
    ∃ actors fs',
      async_step st.d.dcodes.length tid op (st.flights tid) = some (actors, fs') ∧
      e = some (Event.Link actors) ∧
      st' = ⟨⟨replace_thread tid (pass_async c) st.d.dcodes, st.d.committed,
          adopt tid actors st.d.pending⟩, set_flights tid fs' st.flights⟩ := by
  simp only [adadvance, hc, hat] at h
  cases has : async_step st.d.dcodes.length tid op (st.flights tid) with
  | none => simp [has] at h
  | some r =>
      obtain ⟨actors, fs'⟩ := r
      simp only [has, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨actors, fs', rfl, rfl, rfl⟩

theorem adplain_view {input : Nat → Nat} {tid : Nat} {st : ADState} {e : Option Event}
    {st' : ADState} {c : Code}
    (hc : st.d.dcodes[tid]? = some c) (hat : at_async c = none)
    (h : adadvance input (AAction.Thread tid) st = some (e, st')) :
    ∃ o mv c', step tid input (view tid st.d) c = some (o, mv, c') ∧
      e = o.map Event.Memory ∧
      st' = ⟨⟨replace_thread tid c' st.d.dcodes, st.d.committed,
          buffer o tid st.d.pending⟩, st.flights⟩ := by
  simp only [adadvance, hc, hat] at h
  cases hadv : dadvance input (Action.Thread tid) st.d with
  | none => simp [hadv] at h
  | some r =>
      obtain ⟨e', d'⟩ := r
      simp only [hadv, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [dadvance, hc] at hadv
      cases hstep : step tid input (view tid st.d) c with
      | none => simp [hstep] at hadv
      | some r =>
          obtain ⟨o, mv, c'⟩ := r
          simp only [hstep, Option.some.injEq, Prod.mk.injEq] at hadv
          obtain ⟨rfl, rfl⟩ := hadv
          exact ⟨o, mv, c', rfl, rfl, rfl⟩

theorem adrelease_view {input : Nat → Nat} {i : Instance} {st : ADState} {e : Option Event}
    {st' : ADState} (h : adadvance input (AAction.Release i) st = some (e, st')) :
    arrived i st.d.dcodes ≠ [] ∧ unknown i st.d.dcodes = [] ∧
    e = some (Event.Sync i (arrived i st.d.dcodes)) ∧
    st' = ⟨drelease i (arrived i st.d.dcodes) st.d, st.flights⟩ := by
  simp only [adadvance] at h
  cases hadv : dadvance input (Action.Release i) st.d with
  | none => simp [hadv] at h
  | some r =>
      obtain ⟨e', d'⟩ := r
      simp only [hadv, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [dadvance] at hadv
      cases harr : arrived i st.d.dcodes with
      | nil => simp [harr] at hadv
      | cons t g =>
          cases hunk : unknown i st.d.dcodes with
          | cons u us => simp [harr, hunk] at hadv
          | nil =>
              simp only [harr, hunk, Option.some.injEq, Prod.mk.injEq] at hadv
              obtain ⟨rfl, rfl⟩ := hadv
              exact ⟨by simp, rfl, rfl, rfl⟩

theorem adcopy_view {input : Nat → Nat} {tid dst : Nat} {land : Bool} {st : ADState}
    {e : Option Event} {st' : ADState}
    (h : adadvance input (AAction.Copy tid dst land) st = some (e, st')) :
    tid < st.d.dcodes.length ∧ ∃ o fs',
      copy_step input (view tid st.d) (agent st.d.dcodes.length tid dst) dst land
        (st.flights tid) = some (o, fs') ∧
      e = some (Event.Memory o) ∧
      st' = ⟨⟨st.d.dcodes, st.d.committed,
          buffer (some o) (agent st.d.dcodes.length tid dst) st.d.pending⟩,
        set_flights tid fs' st.flights⟩ := by
  simp only [adadvance] at h
  by_cases hlt : tid < st.d.dcodes.length
  · rw [if_pos hlt] at h
    cases hcs : copy_step input (view tid st.d) (agent st.d.dcodes.length tid dst) dst land
        (st.flights tid) with
    | none => simp [hcs] at h
    | some r =>
        obtain ⟨o, fs'⟩ := r
        simp only [hcs, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hlt, o, fs', rfl, rfl, rfl⟩
  · rw [if_neg hlt] at h
    cases h

/-! The simulation. -/

theorem aexecution_append {input : Nat → Nat} {s : AState} {h1 : List Event} {m : AState}
    (H1 : aexecution input s h1 m) :
    ∀ {h2 : List Event} {last : AState},
      aexecution input m h2 last → aexecution input s (h1 ++ h2) last := by
  induction H1 with
  | aexecution_refl s => intro h2 last H2; exact H2
  | aexecution_step a s e s' h1 m hstep _ ih =>
      intro h2 last H2
      rw [← emit_event_app]
      exact aexecution.aexecution_step a s e s' _ last hstep (ih H2)

/-- Any run of the reference that starts like a completed memory-DRF run
extends to a memory-DRF trace. -/
theorem aprefix_drf {input : Nat → Nat} {programs : List Code}
    {reference_trace : List Event} {reference_last : AState} {history : List Event}
    {s : AState}
    (href : aexecution input (ainitial programs) reference_trace reference_last)
    (hdone : afinished reference_last) (hdrf : MemDRF reference_trace)
    (hexec : aexecution input (ainitial programs) history s) :
    ∃ rest, MemDRF (history ++ rest) := by
  obtain ⟨rest, final, _, _, _, horder⟩ := aprefix_agreement hexec (awf_initial programs) _ _ href hdone hdrf
  exact ⟨rest, reorders_memory_drf horder hdrf⟩

/-- A state of the target matches a state of the reference after the same
history: the same code and copies in flight, the same memory once every
pending write is published, and pending writes that are held, ordered, and
landed when a copy holds them. -/
def arelated (input : Nat → Nat) (n : Nat) (history : List Event) (st : ADState)
    (s : AState) : Prop :=
  st.d.dcodes = s.base.threads ∧ st.flights = s.flights ∧ st.d.dcodes.length = n ∧
  (∀ a, load input (logical st.d) a = load input s.base.memory a) ∧
  (∀ w, w ∈ st.d.pending → held n history w) ∧
  newer_seen n st.d.pending ∧
  landed_flights n st.flights st.d.pending

/-- Each step of the target is the step of the reference with the same
action and event. -/
theorem adstep_matches {input : Nat → Nat} {programs : List Code}
    {reference_trace : List Event} {reference_last : AState}
    (href : aexecution input (ainitial programs) reference_trace reference_last)
    (hrefdone : afinished reference_last) (hrefdrf : MemDRF reference_trace)
    {n : Nat} {history : List Event} {s : AState} {st : ADState} {a : AAction}
    {e : Option Event} {st' : ADState}
    (hsso : aexecution input (ainitial programs) history s)
    (hrel : arelated input n history st s)
    (hd : adadvance input a st = some (e, st')) :
    ∃ s', aadvance input a s = some (e, s') ∧
      arelated input n (history ++ emit_event e []) st' s' := by
  obtain ⟨⟨dcodes, committed, pending⟩, DF⟩ := st
  obtain ⟨⟨smem, scodes⟩, SF⟩ := s
  obtain ⟨hcodes0, hflights0, hlen0, hmem0, hheld0, hpair0, hland0⟩ := hrel
  have hcodes : dcodes = scodes := hcodes0
  have hflights : DF = SF := hflights0
  have hlen : dcodes.length = n := hlen0
  subst hcodes hflights hlen
  have hmem : ∀ a, load input (publish pending committed) a = load input smem a := hmem0
  have hheld : ∀ w, w ∈ pending → held dcodes.length history w := hheld0
  have hpair : newer_seen dcodes.length pending := hpair0
  have hland : landed_flights dcodes.length DF pending := hland0
  clear hcodes0 hflights0 hlen0 hmem0 hheld0 hpair0 hland0
  cases a with
  | Thread tid =>
      obtain ⟨c, hc0⟩ := adthread_code hd
      have hc : dcodes[tid]? = some c := hc0
      clear hc0
      have htlt : tid < dcodes.length := nth_error_Some_lt hc
      cases hat : at_async c with
      | some op =>
          obtain ⟨actors, fs', has0, rfl, rfl⟩ :=
            adasync_view (st := ⟨⟨dcodes, committed, pending⟩, DF⟩) hc hat hd
          have has : async_step dcodes.length tid op (DF tid) = some (actors, fs') := has0
          clear has0
          have hself : tid ∈ actors := async_actors_self has
          have hact := async_actors has
          refine ⟨_, aasync_build (st := ⟨⟨smem, dcodes⟩, DF⟩) hc hat has, rfl, rfl,
            replace_thread_length _ _ _, ?_, ?_, ?_, ?_⟩
          · intro a
            show load input (publish (adopt tid actors pending) committed) a =
              load input smem a
            rw [publish_adopt]
            exact hmem a
          · intro w' hw'
            have hw'' : w' ∈ List.map (adopt_one tid actors) pending := hw'
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw''
            show held dcodes.length (history ++ [Event.Link actors]) (adopt_one tid actors w)
            by_cases hin : w.owner ∈ actors
            · rw [adopt_one_in hin]
              refine held_extend (Event.Link actors) tid (hheld w hw) ?_ ?_
              · intro x hx
                rcases hact _ hin with heq | ⟨d, heq⟩
                · rw [heq] at hx
                  exact hx
                · rw [heq] at hx
                  rcases hx with rfl | ⟨hlt, _⟩
                  · exact sees_own_agent htlt d
                  · have := agent_ge dcodes.length tid d
                    omega
              · intro x y _ _ hy
                rcases hact y hy with rfl | ⟨d, rfl⟩
                · exact sees_self _ _
                · exact sees_own_agent htlt d
            · rw [adopt_one_out hin]
              refine held_extend (Event.Link actors) w.owner (hheld w hw) (fun _ h => h) ?_
              intro x y hx hsx _
              exfalso
              apply hin
              rcases hact x hx with rfl | ⟨d, rfl⟩
              · rw [sees_thread htlt hsx]
                exact hself
              · rcases sees_agent htlt hsx with h1 | h1
                · rw [h1]
                  exact hx
                · rw [h1]
                  exact hself
          · show newer_seen dcodes.length (adopt tid actors pending)
            unfold newer_seen adopt
            rw [List.pairwise_map]
            refine hpair.imp ?_
            intro wnew wold hR hloc
            rw [adopt_one_location, adopt_one_location] at hloc
            have hs := hR hloc
            by_cases h1 : wold.owner ∈ actors <;> by_cases h2 : wnew.owner ∈ actors
            · rw [adopt_one_in h1, adopt_one_in h2]
              exact sees_self _ _
            · rw [adopt_one_in h1, adopt_one_out h2]
              show sees dcodes.length tid wnew.owner
              rcases hs with heq | ⟨hlt, d, heq⟩
              · exact absurd (by rw [heq]; exact h1) h2
              · rcases hact _ h1 with h3 | ⟨d', h3⟩
                · rw [heq, h3]
                  exact sees_own_agent htlt d
                · have := agent_ge dcodes.length tid d'
                  omega
            · rw [adopt_one_out h1, adopt_one_in h2]
              show sees dcodes.length wold.owner tid
              rcases hs with heq | ⟨hlt, d, heq⟩
              · exact absurd (by rw [← heq]; exact h2) h1
              · rcases hact _ h2 with h3 | ⟨d', h3⟩
                · have := agent_ge dcodes.length wold.owner d
                  omega
                · have h4 := (agent_inj hlt htlt (heq.symm.trans h3)).1
                  exact absurd (by rw [h4]; exact hself) h1
            · rw [adopt_one_out h1, adopt_one_out h2]
              exact hs
          · show landed_flights dcodes.length (set_flights tid fs' DF)
              (adopt tid actors pending)
            intro w' hw' t d ht hown
            have hw'' : w' ∈ List.map (adopt_one tid actors) pending := hw'
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw''
            by_cases hin : w.owner ∈ actors
            · rw [adopt_one_in hin] at hown
              have hown' : tid = agent dcodes.length t d := hown
              have := agent_ge dcodes.length t d
              omega
            · rw [adopt_one_out hin] at hown
              obtain ⟨fl, hf, hp⟩ := hland w hw t d ht hown
              by_cases htt : t = tid
              · subst htt
                rw [set_flights_same]
                rcases async_step_cases has with ⟨_, _, d0, s0, _, _, _, _, _, rfl⟩ |
                  ⟨_, _, rfl⟩ | ⟨k, _, _, hact_eq, rfl⟩
                · exact ⟨fl, find_flight_append _ hf, hp⟩
                · refine ⟨commit_flight fl, ?_, hp⟩
                  rw [find_flight_map_commit, hf]
                  rfl
                · refine ⟨fl, find_flight_filter _ hf ?_, hp⟩
                  show (!awaited k fl) = true
                  cases haw : awaited k fl with
                  | false => rfl
                  | true =>
                      exfalso
                      apply hin
                      rw [hown, hact_eq]
                      refine List.mem_cons_of_mem _ (List.mem_map.mpr
                        ⟨fl, List.mem_filter.mpr ⟨(find_flight_mem hf).1, haw⟩, ?_⟩)
                      rw [(find_flight_mem hf).2]
              · rw [set_flights_other _ _ htt]
                exact ⟨fl, hf, hp⟩
      | none =>
          obtain ⟨o, mv, c', hstep0, rfl, rfl⟩ :=
            adplain_view (st := ⟨⟨dcodes, committed, pending⟩, DF⟩) hc hat hd
          have hstep : step tid input (view tid ⟨dcodes, committed, pending⟩) c =
              some (o, mv, c') := hstep0
          clear hstep0
          obtain ⟨o', m', c'', hsc⟩ := step_enabled_memory c smem hstep
          have hexec1 : aexecution input (ainitial programs)
              (history ++ emit_event (o'.map Event.Memory) [])
              ⟨⟨m', replace_thread tid c'' dcodes⟩, DF⟩ :=
            aexecution_append hsso
              (aexecution.aexecution_step _ _ _ _ _ _
                (aplain_build (st := ⟨⟨smem, dcodes⟩, DF⟩) hc hat hsc)
                (aexecution.aexecution_refl _))
          obtain ⟨rest, hdrf1⟩ := aprefix_drf href hrefdone hrefdrf hexec1
          have hacc := step_access c hstep hsc
          obtain ⟨_, hr, howner, hreplay⟩ := step_replay c hstep
          have hsee : ∀ x, o = some x → ∀ w, w ∈ pending →
              w.location = x.access.av_index → sees dcodes.length w.owner tid := by
            intro x hx w hw hloc
            subst hx
            cases o' with
            | none => simp at hacc
            | some y =>
                simp only [Option.map_some, Option.some.injEq] at hacc
                have hs := pending_seen (hheld w hw) hdrf1 (by rw [← hacc]; exact hloc.symm)
                rw [← hacc, howner x rfl] at hs
                exact hs
          have hread : readable input smem o := by
            cases o with
            | none => trivial
            | some obs =>
                obtain ⟨⟨ow, ix, md⟩, v⟩ := obs
                cases md with
                | m_write => trivial
                | m_read =>
                    show load input smem ix = v
                    have hr' : load input (view tid ⟨dcodes, committed, pending⟩) ix = v := hr
                    rw [← hr', ← hmem]
                    exact (view_logical input tid ⟨dcodes, committed, pending⟩ ix
                      (fun w hw hloc => sees_thread htlt (hsee _ rfl w hw hloc))).symm
          have hsc2 := hreplay smem hread
          rw [hsc2] at hsc
          simp only [Option.some.injEq, Prod.mk.injEq] at hsc
          obtain ⟨rfl, rfl, rfl⟩ := hsc
          obtain ⟨hheld', hpair'⟩ := pending_after_access tid o howner hheld hpair hsee
          refine ⟨_, aplain_build (st := ⟨⟨smem, dcodes⟩, DF⟩) hc hat hsc2, rfl, rfl,
            replace_thread_length _ _ _, ?_, hheld', hpair', ?_⟩
          · intro a
            show load input (publish (buffer o tid pending) committed) a =
              load input (effect o smem) a
            rw [publish_buffer]
            exact effect_equiv input _ _ o hmem a
          · intro w hw t d ht hown
            have hw0 : w ∈ buffer o tid pending := hw
            rcases mem_buffer hw0 with hw' | ⟨x, _, _, hx⟩
            · exact hland w hw' t d ht hown
            · have := agent_ge dcodes.length t d
              omega
  | Release i =>
      obtain ⟨harr0, hunk0, rfl, rfl⟩ := adrelease_view hd
      have harr : arrived i dcodes ≠ [] := harr0
      have hunk : unknown i dcodes = [] := hunk0
      clear harr0 hunk0
      refine ⟨_, arelease_build (st := ⟨⟨smem, dcodes⟩, DF⟩) harr hunk, ?_⟩
      have hgroup : ∀ x, x ∈ arrived i dcodes → x < dcodes.length :=
        fun x hx => select_bound hx
      cases hsync : site_sync i.1 with
      | true =>
          rw [drelease_sync _ _ hsync]
          refine ⟨rfl, rfl, release_length i dcodes, ?_, ?_, ?_, ?_⟩
          · intro a
            have hsplit := load_publish_ordered input (in_group (arrived i dcodes)) pending
              committed a (hpair.imp (by
                intro wnew wold hR hloc hin
                have hin' := (in_group_spec _ _).mp hin
                have hsame := sees_thread (hgroup _ hin') (hR hloc)
                exact (in_group_spec _ _).mpr (by rw [hsame]; exact hin')))
            exact hsplit.trans (hmem a)
          · intro w hw
            have hw' : w ∈ pending.filter (fun w => !in_group (arrived i dcodes) w) := hw
            obtain ⟨hw'', hout⟩ := List.mem_filter.mp hw'
            refine held_extend (Event.Sync i (arrived i dcodes)) w.owner (hheld w hw'')
              (fun _ h => h) ?_
            intro x y hx hsx _
            exfalso
            have hxin : x ∈ arrived i dcodes := hx.2
            have hwx := sees_thread (hgroup x hxin) hsx
            rw [(in_group_spec _ _).mpr (by rw [hwx]; exact hxin)] at hout
            simp at hout
          · exact List.Pairwise.filter _ hpair
          · intro w hw t d ht hown
            have hw' : w ∈ pending.filter (fun w => !in_group (arrived i dcodes) w) := hw
            exact hland w (List.mem_filter.mp hw').1 t d ht hown
      | false =>
          rw [drelease_nosync _ _ hsync]
          refine ⟨rfl, rfl, release_length i dcodes, hmem, ?_, hpair, hland⟩
          intro w hw
          refine held_extend (Event.Sync i (arrived i dcodes)) w.owner (hheld w hw)
            (fun _ h => h) ?_
          intro x y hx _ _
          have hs : site_sync i.1 = true := hx.1
          rw [hsync] at hs
          cases hs
  | Copy tid dst land =>
      obtain ⟨hlt0, o, fs', hcs, rfl, rfl⟩ := adcopy_view hd
      have hlt : tid < dcodes.length := hlt0
      obtain ⟨fl, p, hf0, hm0, rfl⟩ := copy_step_view hcs
      have hf : find_flight dst (DF tid) = some fl := hf0
      have hm : copy_move input (view tid ⟨dcodes, committed, pending⟩)
          (agent dcodes.length tid dst) dst land fl = some (o, p) := hm0
      clear hlt0 hf0 hm0 hcs
      obtain ⟨o', p', hm'⟩ := copy_move_enabled smem hm
      have hexec1 : aexecution input (ainitial programs) (history ++ [Event.Memory o'])
          ⟨⟨effect (some o') smem, dcodes⟩, set_flights tid (set_phase dst p' (DF tid)) DF⟩ :=
        aexecution_append hsso
          (aexecution.aexecution_step _ _ _ _ _ _
            (acopy_build (st := ⟨⟨smem, dcodes⟩, DF⟩) hlt (copy_step_build hf hm'))
            (aexecution.aexecution_refl _))
      obtain ⟨rest, hdrf1⟩ := aprefix_drf href hrefdone hrefdrf hexec1
      have hacc : o.access = o'.access := copy_move_access hm hm'
      have hown : o.access.av_owner = agent dcodes.length tid dst := copy_move_owner hm
      have hsee : ∀ w, w ∈ pending → w.location = o.access.av_index →
          sees dcodes.length w.owner (agent dcodes.length tid dst) := by
        intro w hw hloc
        have hs := pending_seen (hheld w hw) hdrf1 (by rw [← hacc]; exact hloc.symm)
        rw [← hacc, hown] at hs
        exact hs
      have hread : readable input smem (some o) := by
        rcases copy_move_cases hm with ⟨_, hp, ho, _⟩ | ⟨_, v, _, ho, _⟩
        · have hlocal : ∀ w, w ∈ pending → w.location = fl.src → w.owner = tid := by
            intro w hw hloc
            have hs := hsee w hw (by rw [ho]; exact hloc)
            rcases sees_agent hlt hs with h1 | h1
            · obtain ⟨fl0, hf0, hp0⟩ := hland w hw tid dst hlt h1
              rw [hf] at hf0
              cases hf0
              rw [hp] at hp0
              cases hp0
            · exact h1
          rw [ho]
          show load input smem fl.src =
            load input (view tid ⟨dcodes, committed, pending⟩) fl.src
          rw [← hmem]
          exact (view_logical input tid ⟨dcodes, committed, pending⟩ fl.src hlocal).symm
        · rw [ho]
          trivial
      have hm2 := copy_move_replay smem hm hread
      rw [hm2] at hm'
      simp only [Option.some.injEq, Prod.mk.injEq] at hm'
      obtain ⟨rfl, rfl⟩ := hm'
      obtain ⟨hheld', hpair'⟩ := pending_after_access (agent dcodes.length tid dst) (some o)
        (fun x hx => by cases hx; exact hown) hheld hpair
        (fun x hx w hw hloc => by cases hx; exact hsee w hw hloc)
      refine ⟨_, acopy_build (st := ⟨⟨smem, dcodes⟩, DF⟩) hlt (copy_step_build hf hm2),
        rfl, rfl, rfl, ?_, hheld', hpair', ?_⟩
      · intro a
        show load input
          (publish (buffer (some o) (agent dcodes.length tid dst) pending) committed) a =
          load input (effect (some o) smem) a
        rw [publish_buffer]
        exact effect_equiv input _ _ (some o) hmem a
      · intro w hw t d ht hwown
        have hw0 : w ∈ buffer (some o) (agent dcodes.length tid dst) pending := hw
        rcases mem_buffer hw0 with hw' | ⟨x, hx, hmode, hwo⟩
        · obtain ⟨fl0, hf0, hp0⟩ := hland w hw' t d ht hwown
          by_cases hsame : t = tid ∧ d = dst
          · obtain ⟨rfl, rfl⟩ := hsame
            rw [hf] at hf0
            cases hf0
            exact absurd hp0 (copy_move_unlanded hm)
          · show ∃ fl, find_flight d
              (set_flights tid (set_phase dst p (DF tid)) DF t) = some fl ∧
              fl.phase = Phase.landed
            rw [find_flight_after_copy p DF (by omega)]
            exact ⟨fl0, hf0, hp0⟩
        · cases hx
          have heq : agent dcodes.length tid dst = agent dcodes.length t d :=
            hwo.symm.trans hwown
          obtain ⟨rfl, rfl⟩ := agent_inj hlt ht heq
          show ∃ fl, find_flight dst
            (set_flights tid (set_phase dst p (DF tid)) DF tid) = some fl ∧
            fl.phase = Phase.landed
          rw [set_flights_same]
          refine ⟨{ fl with phase := p }, find_flight_set_phase_same p hf, ?_⟩
          rcases copy_move_cases hm with ⟨_, _, ho, _⟩ | ⟨_, v, _, _, hp⟩
          · rw [ho] at hmode
            cases hmode
          · exact hp

theorem async_simulation {input : Nat → Nat} {programs : List Code}
    {reference_trace : List Event} {reference_last : AState}
    (href : aexecution input (ainitial programs) reference_trace reference_last)
    (hrefdone : afinished reference_last) (hrefdrf : MemDRF reference_trace)
    {n : Nat} {st : ADState} {trace : List Event} {st_last : ADState}
    (hdexec : adexecution input st trace st_last) :
    ∀ history s,
      aexecution input (ainitial programs) history s → arelated input n history st s →
      ∃ s_last, aexecution input s trace s_last ∧
        arelated input n (history ++ trace) st_last s_last := by
  induction hdexec with
  | adexecution_refl st =>
      intro history s _ hrel
      exact ⟨s, aexecution.aexecution_refl s, by rw [List.append_nil]; exact hrel⟩
  | adexecution_step a st e st' trace st_last hstep _ ih =>
      intro history s hsso hrel
      obtain ⟨s', hstep', hrel'⟩ := adstep_matches href hrefdone hrefdrf hsso hrel hstep
      have hsso' : aexecution input (ainitial programs) (history ++ emit_event e []) s' :=
        aexecution_append hsso
          (aexecution.aexecution_step a s e s' [] s' hstep' (aexecution.aexecution_refl s'))
      obtain ⟨s_last, hrest, hrel_last⟩ := ih _ s' hsso' hrel'
      refine ⟨s_last, aexecution.aexecution_step a s e s' trace s_last hstep' hrest, ?_⟩
      have happ : history ++ emit_event e trace = (history ++ emit_event e []) ++ trace := by
        cases e <;> simp [emit_event]
      rw [happ]
      exact hrel_last

/-- With immediate visibility, and copies that run at any time between
their issue and their await: every completed run has the observations of
the reference, whose copies run as soon as they are issued. -/
theorem async_immediate_agreement {programs : List Code} {fuel : Nat} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : AState}
    (hrun : arun fuel input programs = some (reference_trace, reference_last))
    (hdrf : MemDRF reference_trace) {trace : List Event} {last : AState}
    (htarget : aexecution input (ainitial programs) trace last) (hdone : afinished last) :
    same_observations input reference_trace reference_last.base trace last.base := by
  obtain ⟨_, href, hrefdone⟩ := arun_sound hrun
  obtain ⟨hequiv, horder⟩ := acompleted_agreement (awf_initial programs) htarget hdone href hrefdone hdrf
  exact ⟨fun i => reorders_groups_at horder i, fun tid => reorders_read_history horder tid,
    fun a => hequiv.1.2 a⟩

/-- On the target with delayed visibility, the trace of a completed run is
a reordering of the trace of any completed execution of the reference that
has no race, and the final memories agree. -/
theorem async_reorders_from {programs : List Code} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : AState}
    (href : aexecution input (ainitial programs) reference_trace reference_last)
    (hrefdone : afinished reference_last) (hdrf : MemDRF reference_trace)
    {trace : List Event} {last : State} (hcomp : async_completed input programs trace last) :
    reorders reference_trace trace ∧
      ∀ a, load input reference_last.base.memory a = load input last.memory a := by
  obtain ⟨st, hdexec, rfl, hdone, hnof⟩ := hcomp
  have hrel0 : arelated input programs.length [] (adinitial programs) (ainitial programs) :=
    ⟨rfl, rfl, rfl, fun a => rfl, fun w hw => by simp [adinitial, dinitial] at hw,
      List.Pairwise.nil, fun w hw => by simp [adinitial, dinitial] at hw⟩
  obtain ⟨s_last, hsso, hcodes, hflights, hlen, hmem, _⟩ :=
    async_simulation href hrefdone hdrf hdexec [] (ainitial programs)
      (aexecution.aexecution_refl _) hrel0
  have hfin : afinished s_last := by
    constructor
    · have h1 : finished ⟨logical st.d, st.d.dcodes⟩ := hdone
      unfold finished at h1 ⊢
      rw [← hcodes]
      exact h1
    · intro tid hlt
      rw [← hflights]
      apply hnof
      rw [hcodes]
      exact hlt
  obtain ⟨hequiv, horder⟩ := acompleted_agreement (awf_initial programs) hsso hfin href hrefdone hdrf
  refine ⟨horder, ?_⟩
  intro a
  exact (hequiv.1.2 a).trans (hmem a).symm

/-- So every completed run of the target has the observations of that
execution. -/
theorem async_agreement_from {programs : List Code} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : AState}
    (href : aexecution input (ainitial programs) reference_trace reference_last)
    (hrefdone : afinished reference_last) (hdrf : MemDRF reference_trace)
    {trace : List Event} {last : State} (hcomp : async_completed input programs trace last) :
    same_observations input reference_trace reference_last.base trace last := by
  obtain ⟨horder, hmem⟩ := async_reorders_from href hrefdone hdrf hcomp
  exact ⟨fun i => reorders_groups_at horder i, fun tid => reorders_read_history horder tid,
    hmem⟩

/-- The guarantee for asynchronous copies, on the target with delayed
visibility. -/
theorem async_agreement : AsyncGuarantee := by
  intro programs fuel input reference_trace reference_last hrun hdrf trace last hcomp
  obtain ⟨_, href, hrefdone⟩ := arun_sound hrun
  exact async_agreement_from href hrefdone hdrf hcomp

end WarpDRF
