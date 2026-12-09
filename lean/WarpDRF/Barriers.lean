import WarpDRF.Levels

/-
The barrier of PTX. No Rocq counterpart.

`Levels` releases a barrier of a block when every thread of the block has
arrived at it. `bar.sync`, to which `__syncthreads()` compiles, has another
rule (PTX ISA, `barrier`): the executing thread waits for the non-exited
threads of the block to arrive, and a barrier is one of sixteen numbered
resources of the block, not a place in the kernel. So a device releases a
barrier that a part of the block has skipped once the rest of the block
has exited, and it releases together threads that wait at different
`__syncthreads()` of the kernel.

Here a barrier of a block or a cluster fires when every thread of the class
has exited or waits at a barrier of that level, wherever in the kernel, and
all the waiting threads resume (`pfire`). The rest is `Levels`: `padvance`
is the reference and `pdadvance` the device.

An execution of `Levels` is an execution here (`strict_ptx`,
`strict_device_ptx`). The converse is the content of this file. Take a
kernel whose reference run of the embedding has no race and has, at every
barrier of a block or a cluster, the whole class: what a checker
establishes. Then every execution here is an execution of `Levels`
(`ptx_strict`, `ptx_device_strict`): whenever a barrier of PTX fires, the
whole class waits at one instance and nobody has exited. So the guarantee
holds for the device with the barrier of PTX (`ptx_guarantee`).

The proof looks ahead. An execution that has been one of `Levels` so far is
an execution of the embedding, and the embedding can finish it as a
reordering of the reference (`aprefix_agreement`). When a barrier of PTX
fires, the threads of the class have all exited or wait; none of them moves
before the first release, in that continuation, of an instance one of them
waits at (`blocked_until_release`). That release has the whole class, as
every barrier of the reference has. So the whole class waits at that one
instance already.
-/

namespace WarpDRF

open NExp BExp Mode Code

/-! The rule. -/

/-- Has the thread exited? -/
def exited (c : Code) : Bool :=
  match c with
  | Skip => true
  | Return => true
  | _ => false

theorem exited_spec {c : Code} : exited c = true ↔ (c = Skip ∨ c = Return) := by
  cases c <;> simp [exited]

/-- Does the thread wait at a collective of level `l`? -/
def waits_level (l : Level) (c : Code) : Bool :=
  match at_collective c with
  | some (i, _, _) => decide (level_of i.1.n = l)
  | none => false

theorem waits_at_level {i : Instance} {c : Code} (h : waits_at i c = true) :
    waits_level (level_of i.1.n) c = true := by
  obtain ⟨value, fn, hat⟩ := waits_at_true.mp h
  simp [waits_level, hat]

theorem waits_at_unique {i j : Instance} {c : Code} (hi : waits_at i c = true)
    (hj : waits_at j c = true) : i = j := by
  obtain ⟨_, _, hati⟩ := waits_at_true.mp hi
  obtain ⟨_, _, hatj⟩ := waits_at_true.mp hj
  rw [hati] at hatj
  simp only [Option.some.injEq, Prod.mk.injEq] at hatj
  exact hatj.1

/-- The class of a thread depends on the level of the label only. -/
theorem scope_level (g : Geometry) {n n' : Nat} (h : level_of n = level_of n') (tid : Nat) :
    g.scope n tid = g.scope n' tid := by
  unfold Geometry.scope
  rw [h]

/-- The threads of the class of instance `i` that keep its barrier from
firing: they have not exited and do not wait at a barrier of the level. -/
def Geometry.running (g : Geometry) (i : Instance) (k : Nat) (codes : List Code) : List Nat :=
  pick g.scope i.1.n k (fun c => !exited c && !waits_level (level_of i.1.n) c) codes

/-- The threads of the class that wait at a barrier of the level. -/
def Geometry.waiting (g : Geometry) (i : Instance) (k : Nat) (codes : List Code) : List Nat :=
  pick g.scope i.1.n k (waits_level (level_of i.1.n)) codes

/-- All of them resume, each from the instance it waits at. -/
def Geometry.release_level (g : Geometry) (i : Instance) (k : Nat) (codes : List Code) :
    List Code :=
  codes.mapIdx (fun tid c =>
    if g.scope i.1.n tid = k then
      match at_collective c with
      | some (j, _, _) =>
          if level_of j.1.n = level_of i.1.n then
            release_one j (class_values g.scope j k codes) tid c
          else c
      | none => c
    else c)

/-- A warp primitive fires as in `Levels`. A barrier of a block or a
cluster, named by an instance at which a thread of the class waits, fires
when no thread of the class is running. -/
def Geometry.pfire (g : Geometry) (i : Instance) (k : Nat) (codes : List Code) :
    Option (List Nat × List Code) :=
  match level_of i.1.n with
  | Level.warp => g.fire i k codes
  | _ =>
      match g.present i k codes, g.running i k codes with
      | _ :: _, [] => some (g.waiting i k codes, g.release_level i k codes)
      | _, _ => none

theorem pfire_warp {g : Geometry} {i : Instance} (k : Nat) (codes : List Code)
    (hl : level_of i.1.n = Level.warp) : g.pfire i k codes = g.fire i k codes := by
  unfold Geometry.pfire
  rw [hl]

theorem pfire_barrier {g : Geometry} {i : Instance} (k : Nat) (codes : List Code)
    (hl : level_of i.1.n ≠ Level.warp) :
    g.pfire i k codes =
      match g.present i k codes, g.running i k codes with
      | _ :: _, [] => some (g.waiting i k codes, g.release_level i k codes)
      | _, _ => none := by
  unfold Geometry.pfire
  cases hlv : level_of i.1.n
  · exact absurd hlv hl
  · rfl
  · rfl

theorem pfire_view {g : Geometry} {i : Instance} {k : Nat} {codes : List Code}
    {r : List Nat × List Code} (hl : level_of i.1.n ≠ Level.warp)
    (h : g.pfire i k codes = some r) :
    g.present i k codes ≠ [] ∧ g.running i k codes = [] := by
  rw [pfire_barrier k codes hl] at h
  cases hp : g.present i k codes with
  | nil => simp [hp] at h
  | cons t rest =>
      cases hr : g.running i k codes with
      | cons u more => simp [hp, hr] at h
      | nil => exact ⟨by simp, rfl⟩

theorem pick_congr {scope : Nat → Nat → Nat} {n k : Nat} {p q : Code → Bool}
    {codes : List Code}
    (h : ∀ (tid : Nat) c, scope n tid = k → codes[tid]? = some c → p c = q c) :
    pick scope n k p codes = pick scope n k q codes := by
  unfold pick
  apply List.filter_congr
  intro tid _
  by_cases hk : scope n tid = k
  · cases hc : codes[tid]? with
    | none => rfl
    | some c => simp [hk, h tid c hk hc]
  · simp [hk]

/-- A barrier that fires in `Levels` fires here, with the same group and
the same codes after it. -/
theorem fire_pfire {g : Geometry} {i : Instance} {k : Nat} {codes : List Code}
    {r : List Nat × List Code} (h : g.fire i k codes = some r) : g.pfire i k codes = some r := by
  by_cases hl : level_of i.1.n = Level.warp
  · rw [pfire_warp k codes hl]; exact h
  · obtain ⟨group, codes'⟩ := r
    obtain ⟨hp, hne, hm, rfl⟩ := fire_view h
    have hall : ∀ (tid : Nat) c, g.scope i.1.n tid = k → codes[tid]? = some c →
        waits_at i c = true := by
      intro tid c hk hc
      have hnil : pick g.scope i.1.n k (fun c => !waits_at i c) codes = [] := by
        unfold Geometry.missing at hm
        cases hlv : level_of i.1.n <;> rw [hlv] at hm
        · exact absurd hlv hl
        · exact hm
        · exact hm
      have hw := pick_nil.mp hnil tid c hk hc
      simpa using hw
    have hrun : g.running i k codes = [] := by
      apply pick_nil.mpr
      intro tid c hk hc
      simp [waits_at_level (hall tid c hk hc)]
    have hwait : g.waiting i k codes = g.present i k codes := by
      apply pick_congr
      intro tid c hk hc
      rw [waits_at_level (hall tid c hk hc), hall tid c hk hc]
    have hrel : g.release_level i k codes = release_class g.scope i k codes := by
      apply List.ext_getElem?
      intro tid
      unfold Geometry.release_level release_class
      rw [List.getElem?_mapIdx, List.getElem?_mapIdx]
      cases hc : codes[tid]? with
      | none => rfl
      | some c =>
          simp only [Option.map_some, Option.some.injEq]
          by_cases hk : g.scope i.1.n tid = k
          · obtain ⟨value, fn, hat⟩ := waits_at_true.mp (hall tid c hk hc)
            simp [hk, hat]
          · simp [hk]
    rw [pfire_barrier k codes hl, hrun, hwait, hrel, hp]
    cases group with
    | nil => exact absurd rfl hne
    | cons t rest => rfl

/-! The reference and the device with the barrier of PTX. -/

def padvance (g : Geometry) (L : Layout) (input : Nat → Nat) (a : NAction) (st : AState) :
    Option (Option Event × AState) :=
  match a with
  | NAction.Thread tid => guard (g.allows L) (aadvance input (AAction.Thread tid) st)
  | NAction.Copy tid dst land =>
      guard (g.allows L) (aadvance input (AAction.Copy tid dst land) st)
  | NAction.Collective i k =>
      match g.pfire i k st.base.threads with
      | some (group, codes) =>
          some (some (Event.Sync (named g.threads i k) group),
            ⟨⟨st.base.memory, codes⟩, st.flights⟩)
      | none => none

inductive pexecution (g : Geometry) (L : Layout) (input : Nat → Nat) :
    AState → List Event → AState → Prop where
  | pexecution_refl : ∀ s, pexecution g L input s [] s
  | pexecution_step : ∀ a s e s' trace last,
      padvance g L input a s = some (e, s') →
      pexecution g L input s' trace last →
      pexecution g L input s (emit_event e trace) last

def pdadvance (g : Geometry) (L : Layout) (input : Nat → Nat) (a : NAction) (st : ADState) :
    Option (Option Event × ADState) :=
  match a with
  | NAction.Thread tid => guard (g.allows L) (adadvance input (AAction.Thread tid) st)
  | NAction.Copy tid dst land =>
      guard (g.allows L) (adadvance input (AAction.Copy tid dst land) st)
  | NAction.Collective i k =>
      match g.pfire i k st.d.dcodes with
      | some (group, codes) =>
          some (some (Event.Sync (named g.threads i k) group),
            ⟨dfired i group codes st.d, st.flights⟩)
      | none => none

inductive pdexecution (g : Geometry) (L : Layout) (input : Nat → Nat) :
    ADState → List Event → ADState → Prop where
  | pdexecution_refl : ∀ s, pdexecution g L input s [] s
  | pdexecution_step : ∀ a s e s' trace last,
      pdadvance g L input a s = some (e, s') →
      pdexecution g L input s' trace last →
      pdexecution g L input s (emit_event e trace) last

/-- A completed execution of the device with the barrier of PTX. -/
def ptx_completed (g : Geometry) (L : Layout) (input : Nat → Nat) (c : Code)
    (trace : List Event) (last : State) : Prop :=
  ∃ st, pdexecution g L input (ndinitial g c) trace st ∧
    last = ⟨logical st.d, st.d.dcodes⟩ ∧ finished last ∧
    ∀ tid, tid < st.d.dcodes.length → st.flights tid = []

/-! An execution of `Levels` is an execution here. -/

theorem nadvance_padvance {g : Geometry} {L : Layout} {input : Nat → Nat} {a : NAction}
    {st : AState} {e : Option Event} {st' : AState}
    (h : nadvance g L input a st = some (e, st')) :
    padvance g L input a st = some (e, st') := by
  cases a with
  | Thread tid => exact h
  | Copy tid dst land => exact h
  | Collective i k =>
      simp only [nadvance] at h
      simp only [padvance]
      cases hf : g.fire i k st.base.threads with
      | none => simp [hf] at h
      | some r => rw [fire_pfire hf]; rw [hf] at h; exact h

theorem strict_ptx {g : Geometry} {L : Layout} {input : Nat → Nat} {st : AState}
    {trace : List Event} {last : AState} (hexec : nexecution g L input st trace last) :
    pexecution g L input st trace last := by
  induction hexec with
  | nexecution_refl s => exact pexecution.pexecution_refl s
  | nexecution_step a s e s' trace last hstep _ ih =>
      exact pexecution.pexecution_step a s e s' trace last (nadvance_padvance hstep) ih

theorem ndadvance_pdadvance {g : Geometry} {L : Layout} {input : Nat → Nat} {a : NAction}
    {st : ADState} {e : Option Event} {st' : ADState}
    (h : ndadvance g L input a st = some (e, st')) :
    pdadvance g L input a st = some (e, st') := by
  cases a with
  | Thread tid => exact h
  | Copy tid dst land => exact h
  | Collective i k =>
      simp only [ndadvance] at h
      simp only [pdadvance]
      cases hf : g.fire i k st.d.dcodes with
      | none => simp [hf] at h
      | some r => rw [fire_pfire hf]; rw [hf] at h; exact h

theorem strict_device_ptx {g : Geometry} {L : Layout} {input : Nat → Nat} {st : ADState}
    {trace : List Event} {last : ADState} (hexec : ndexecution g L input st trace last) :
    pdexecution g L input st trace last := by
  induction hexec with
  | ndexecution_refl s => exact pdexecution.pdexecution_refl s
  | ndexecution_step a s e s' trace last hstep _ ih =>
      exact pdexecution.pdexecution_step a s e s' trace last (ndadvance_pdadvance hstep) ih

/-! Threads that have exited or wait do not move before a release. -/

theorem aadvance_thread_blocked {input : Nat → Nat} {tid : Nat} {s : AState} {c : Code}
    (hc : s.base.threads[tid]? = some c)
    (hb : (c = Skip ∨ c = Return) ∨ ∃ x, at_collective c = some x) :
    aadvance input (AAction.Thread tid) s = none := by
  have hat : at_async c = none := by
    rcases hb with (rfl | rfl) | ⟨x, hx⟩
    · rfl
    · rfl
    · cases h : at_async c with
      | none => rfl
      | some op => rw [at_async_not_collective c h] at hx; cases hx
  have hstep : step tid input s.base.memory c = none := by
    rcases hb with (rfl | rfl) | ⟨x, hx⟩
    · rfl
    · rfl
    · exact at_collective_blocks c tid input s.base.memory hx
  simp only [aadvance, hc, hat]
  simp only [advance, hc, hstep]

theorem aadvance_thread_others {input : Nat → Nat} {tid : Nat} {s : AState}
    {e : Option Event} {s' : AState} (h : aadvance input (AAction.Thread tid) s = some (e, s'))
    {t : Nat} (ht : t ≠ tid) : s'.base.threads[t]? = s.base.threads[t]? := by
  simp only [aadvance] at h
  cases hc : s.base.threads[tid]? with
  | none => simp [hc] at h
  | some c =>
      simp only [hc] at h
      cases hat : at_async c with
      | some op =>
          simp only [hat] at h
          cases hs : async_step s.base.threads.length tid op (s.flights tid) with
          | none => simp [hs] at h
          | some r =>
              simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              exact replace_thread_other _ _ ht
      | none =>
          simp only [hat] at h
          cases hadv : advance input (Action.Thread tid) s.base with
          | none => simp [hadv] at h
          | some r =>
              simp only [hadv, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              obtain ⟨c0, o, m', c', _, _, _, hst⟩ := thread_view hadv
              rw [hst]
              exact replace_thread_other _ _ ht

theorem aadvance_copy_threads {input : Nat → Nat} {tid dst : Nat} {land : Bool} {s : AState}
    {e : Option Event} {s' : AState}
    (h : aadvance input (AAction.Copy tid dst land) s = some (e, s')) :
    s'.base.threads = s.base.threads := by
  simp only [aadvance] at h
  by_cases hlt : tid < s.base.threads.length
  · simp only [hlt, if_true] at h
    cases hs : copy_step input s.base.memory (agent s.base.threads.length tid dst) dst land
        (s.flights tid) with
    | none => simp [hs] at h
    | some r =>
        simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        rfl
  · simp [hlt] at h

theorem aadvance_release_view {input : Nat → Nat} {j : Instance} {s : AState}
    {e : Option Event} {s' : AState} (h : aadvance input (AAction.Release j) s = some (e, s')) :
    e = some (Event.Sync j (arrived j s.base.threads)) ∧
      s'.base.threads = release j s.base.threads := by
  simp only [aadvance] at h
  cases hadv : advance input (Action.Release j) s.base with
  | none => simp [hadv] at h
  | some r =>
      simp only [hadv, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨_, _, he, hst⟩ := release_view hadv
      exact ⟨he, by rw [hst]⟩

/-- Threads that have exited or wait at a collective do not move until an
instance at which one of them waits is released. Either none is released,
and they end as they were, or the first such release finds them all as
they were: its group has, of these threads, only ones that waited at that
instance from the start. -/
theorem blocked_until_release {input : Nat → Nat} {s : AState} {rest : List Event}
    {final : AState} (hexec : aexecution input s rest final) (S : Nat → Prop) :
    (∀ t, S t → ∀ c, s.base.threads[t]? = some c →
      (c = Skip ∨ c = Return) ∨ ∃ x, at_collective c = some x) →
    (∀ t, S t → final.base.threads[t]? = s.base.threads[t]?) ∨
    ∃ j group, Event.Sync j group ∈ rest ∧
      (∃ t c, S t ∧ s.base.threads[t]? = some c ∧ waits_at j c = true) ∧
      ∀ u, u ∈ group → S u → ∃ c, s.base.threads[u]? = some c ∧ waits_at j c = true := by
  induction hexec with
  | aexecution_refl s => intro _; exact Or.inl (fun _ _ => rfl)
  | aexecution_step a s e s' trace last hstep _ ih =>
      intro hS
      -- if the threads of `S` have the codes they had, the rest follows
      have hkeep : (∀ t, S t → s'.base.threads[t]? = s.base.threads[t]?) →
          (∀ t, S t → last.base.threads[t]? = s.base.threads[t]?) ∨
          ∃ j group, Event.Sync j group ∈ emit_event e trace ∧
            (∃ t c, S t ∧ s.base.threads[t]? = some c ∧ waits_at j c = true) ∧
            ∀ u, u ∈ group → S u → ∃ c, s.base.threads[u]? = some c ∧ waits_at j c = true := by
        intro hsame
        have hS' : ∀ t, S t → ∀ c, s'.base.threads[t]? = some c →
            (c = Skip ∨ c = Return) ∨ ∃ x, at_collective c = some x := by
          intro t ht c hc
          rw [hsame t ht] at hc
          exact hS t ht c hc
        rcases ih hS' with hend | ⟨j, group, hin, ⟨t, c, ht, hc, hw⟩, hgroup⟩
        · exact Or.inl (fun t ht => (hend t ht).trans (hsame t ht))
        · refine Or.inr ⟨j, group, mem_emit_event.mpr (Or.inr hin),
            ⟨t, c, ht, by rw [← hsame t ht]; exact hc, hw⟩, ?_⟩
          intro u hu hSu
          obtain ⟨cu, hcu, hwu⟩ := hgroup u hu hSu
          exact ⟨cu, by rw [← hsame u hSu]; exact hcu, hwu⟩
      cases a with
      | Thread tid =>
          apply hkeep
          intro t ht
          by_cases htid : t = tid
          · subst htid
            obtain ⟨c, hc⟩ := athread_code hstep
            rw [aadvance_thread_blocked hc (hS t ht c hc)] at hstep
            cases hstep
          · exact aadvance_thread_others hstep htid
      | Copy tid dst land =>
          apply hkeep
          intro t _
          rw [aadvance_copy_threads hstep]
      | Release j =>
          obtain ⟨he, hthreads⟩ := aadvance_release_view hstep
          by_cases hfirst : ∃ t c, S t ∧ s.base.threads[t]? = some c ∧ waits_at j c = true
          · refine Or.inr ⟨j, arrived j s.base.threads, mem_emit_event.mpr (Or.inl he), hfirst, ?_⟩
            intro u hu _
            exact select_spec.mp hu
          · apply hkeep
            intro t ht
            rw [hthreads, release_nth]
            cases hc : s.base.threads[t]? with
            | none => rfl
            | some c =>
                have hw : waits_at j c = false := by
                  cases hwc : waits_at j c with
                  | false => rfl
                  | true => exact absurd ⟨t, c, ht, hc, hwc⟩ hfirst
                simp only [Option.map_some]
                rw [release_one_other _ _ hw]

/-! When a barrier of PTX fires, the whole class waits at one instance. -/

theorem bar_uniform {g : Geometry} {c : Code} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : AState}
    (href : aexecution input (ainitial (g.launch c)) reference_trace reference_last)
    (hrefdone : afinished reference_last) (hdrf : MemDRF reference_trace)
    (hwhole : barriers_whole g reference_trace)
    {history : List Event} {s : AState} {codes : List Code}
    (hhist : aexecution input (ainitial (g.launch c)) history s)
    (hcodes : s.base.threads = placed g.threads g.scope codes)
    (hlen : codes.length = g.threads)
    {i : Instance} {k : Nat} (hl : level_of i.1.n ≠ Level.warp)
    (hp : g.present i k codes ≠ []) (hr : g.running i k codes = []) :
    g.missing i k codes = [] := by
  -- the embedding can finish the execution as a reordering of the reference
  obtain ⟨rest, final, hrest, hfinal, _, horder⟩ :=
    aprefix_agreement hhist (awf_initial _) reference_trace reference_last href hrefdone hdrf
  have hwhole' : barriers_whole g (history ++ rest) :=
    barriers_whole_of_groups (fun j => (reorders_groups_at horder j).symm) hwhole
  -- a thread of the class that has arrived
  obtain ⟨tp, more, hpres⟩ := List.exists_cons_of_ne_nil hp
  have htp : tp ∈ g.present i k codes := by rw [hpres]; simp
  obtain ⟨hkp, cp, hcp, hwp⟩ := pick_spec.mp htp
  have htplt : tp < g.threads := by rw [← hlen]; exact nth_error_Some_lt hcp
  have hkN : k < g.threads := by rw [← hkp]; exact g.scope_bounded _ tp htplt
  -- the threads of the class have exited or wait
  have hS : ∀ t, (t < g.threads ∧ g.scope i.1.n t = k) → ∀ pc, s.base.threads[t]? = some pc →
      (pc = Skip ∨ pc = Return) ∨ ∃ x, at_collective pc = some x := by
    intro t ht pc hpc
    rw [hcodes, placed_nth] at hpc
    cases hc : codes[t]? with
    | none => simp [hc] at hpc
    | some c0 =>
        simp only [hc, Option.map_some, Option.some.injEq] at hpc
        subst hpc
        have hrun := pick_nil.mp hr t c0 ht.2 hc
        by_cases hex : exited c0 = true
        · exact Or.inl ((place_done _ _ _ _).mpr (exited_spec.mp hex))
        · right
          have hw : waits_level (level_of i.1.n) c0 = true := by simpa [hex] using hrun
          unfold waits_level at hw
          cases hat : at_collective c0 with
          | none => simp [hat] at hw
          | some x => exact ⟨_, by rw [at_collective_place, hat]; rfl⟩
  rcases blocked_until_release hrest (fun t => t < g.threads ∧ g.scope i.1.n t = k) hS with
    hsame | ⟨j, group, hin, ⟨t0, pc0, hS0, hpc0, hw0⟩, hgroup⟩
  · -- nothing is released: the thread that has arrived never finishes
    have hfin := hsame tp ⟨htplt, hkp⟩
    rw [hcodes, placed_nth, hcp] at hfin
    have hdone := hfinal.1 _ (List.mem_of_getElem? hfin)
    have hdone' := (place_done _ _ _ _).mp hdone
    obtain ⟨value, fn, hat⟩ := waits_at_true.mp hwp
    rcases hdone' with rfl | rfl <;> simp [at_collective] at hat
  · -- the first release: its instance is one of the kernel, in class `k`
    rw [hcodes, placed_nth] at hpc0
    cases hc0 : codes[t0]? with
    | none => simp [hc0] at hpc0
    | some c0 =>
        simp only [hc0, Option.map_some, Option.some.injEq] at hpc0
        subst hpc0
        obtain ⟨value, fn, hat⟩ := waits_at_true.mp hw0
        rw [at_collective_place] at hat
        cases hat0 : at_collective c0 with
        | none => simp [hat0] at hat
        | some r0 =>
            obtain ⟨i0, v0, f0⟩ := r0
            simp only [hat0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hat
            obtain ⟨hj, _, _⟩ := hat
            rw [place_instance_named] at hj
            -- it is a barrier of the level of `i`
            have hlev : level_of i0.1.n = level_of i.1.n := by
              have hrun := pick_nil.mp hr t0 c0 hS0.2 hc0
              have hex : exited c0 = false := by
                cases c0 <;> simp [at_collective] at hat0 <;> rfl
              have hw : waits_level (level_of i.1.n) c0 = true := by simpa [hex] using hrun
              simpa [waits_level, hat0] using hw
            have hk0 : g.scope i0.1.n t0 = k := by
              rw [scope_level g hlev]; exact hS0.2
            rw [hk0] at hj
            subst hj
            -- the release has the whole class, and finds it as it was
            have hall : ∀ t, t < g.threads → g.scope i.1.n t = k →
                ∃ c1, codes[t]? = some c1 ∧ waits_at i0 c1 = true := by
              intro t ht hk
              have hk' : g.scope i0.1.n t = k := by rw [scope_level g hlev]; exact hk
              have hmem := hwhole' i0 k group (List.mem_append_right _ hin)
                (by rw [hlev]; exact hl) t ht hk'
              obtain ⟨pc, hpc, hw⟩ := hgroup t hmem ⟨ht, hk⟩
              rw [hcodes, placed_nth] at hpc
              cases hc : codes[t]? with
              | none => simp [hc] at hpc
              | some c1 =>
                  simp only [hc, Option.map_some, Option.some.injEq] at hpc
                  subst hpc
                  rw [waits_at_place g.scope_bounded ht hkN] at hw
                  simp only [Bool.and_eq_true] at hw
                  exact ⟨c1, rfl, hw.2⟩
            -- the thread that has arrived at `i` waits at that instance
            obtain ⟨cp', hcp', hwp'⟩ := hall tp htplt hkp
            rw [hcp] at hcp'
            simp only [Option.some.injEq] at hcp'
            subst hcp'
            have hi : i = i0 := waits_at_unique hwp hwp'
            subst hi
            unfold Geometry.missing
            cases hlv : level_of i.1.n
            · exact absurd hlv hl
            all_goals
              apply pick_nil.mpr
              intro u cu hsu hcu
              have hult : u < g.threads := by rw [← hlen]; exact nth_error_Some_lt hcu
              obtain ⟨cu', hcu', hwu⟩ := hall u hult hsu
              rw [hcu] at hcu'
              simp only [Option.some.injEq] at hcu'
              subst hcu'
              simp [hwu]

/-- So a barrier of PTX that fires is a barrier of `Levels` that fires. -/
theorem pfire_strict {g : Geometry} {c : Code} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : AState}
    (href : aexecution input (ainitial (g.launch c)) reference_trace reference_last)
    (hrefdone : afinished reference_last) (hdrf : MemDRF reference_trace)
    (hwhole : barriers_whole g reference_trace)
    {history : List Event} {s : AState} {codes : List Code}
    (hhist : aexecution input (ainitial (g.launch c)) history s)
    (hcodes : s.base.threads = placed g.threads g.scope codes)
    (hlen : codes.length = g.threads)
    {i : Instance} {k : Nat} {r : List Nat × List Code} (h : g.pfire i k codes = some r) :
    g.fire i k codes = some r := by
  by_cases hl : level_of i.1.n = Level.warp
  · rw [pfire_warp k codes hl] at h; exact h
  · obtain ⟨hp, hr⟩ := pfire_view hl h
    have hm := bar_uniform href hrefdone hdrf hwhole hhist hcodes hlen hl hp hr
    have hf := fire_build hp hm
    rw [fire_pfire hf] at h
    rw [hf]
    exact h

theorem padvance_strict {g : Geometry} {L : Layout} {c : Code} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : AState}
    (href : aexecution input (ainitial (g.launch c)) reference_trace reference_last)
    (hrefdone : afinished reference_last) (hdrf : MemDRF reference_trace)
    (hwhole : barriers_whole g reference_trace)
    {history : List Event} {st : AState}
    (hhist : aexecution input (ainitial (g.launch c)) history (aplaced g st))
    (hlen : st.base.threads.length = g.threads)
    {a : NAction} {e : Option Event} {st' : AState}
    (h : padvance g L input a st = some (e, st')) :
    nadvance g L input a st = some (e, st') := by
  cases a with
  | Thread tid => exact h
  | Copy tid dst land => exact h
  | Collective i k =>
      simp only [padvance] at h
      simp only [nadvance]
      cases hf : g.pfire i k st.base.threads with
      | none => simp [hf] at h
      | some r =>
          rw [pfire_strict href hrefdone hdrf hwhole hhist rfl hlen hf]
          rw [hf] at h
          exact h

theorem ptx_strict_from {g : Geometry} {L : Layout} {c : Code} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : AState}
    (href : aexecution input (ainitial (g.launch c)) reference_trace reference_last)
    (hrefdone : afinished reference_last) (hdrf : MemDRF reference_trace)
    (hwhole : barriers_whole g reference_trace)
    {st : AState} {trace : List Event} {last : AState}
    (hexec : pexecution g L input st trace last) :
    ∀ history, aexecution input (ainitial (g.launch c)) history (aplaced g st) →
      st.base.threads.length = g.threads → nexecution g L input st trace last := by
  induction hexec with
  | pexecution_refl s => intro _ _ _; exact nexecution.nexecution_refl s
  | pexecution_step a s e s' trace last hstep _ ih =>
      intro history hhist hlen
      have hn := padvance_strict href hrefdone hdrf hwhole hhist hlen hstep
      obtain ⟨⟨a', hflat⟩, hlen'⟩ := nadvance_embeds hlen hn
      have hhist' : aexecution input (ainitial (g.launch c)) (history ++ emit_event e [])
          (aplaced g s') :=
        aexecution_append hhist
          (aexecution.aexecution_step a' _ e _ [] _ hflat (aexecution.aexecution_refl _))
      exact nexecution.nexecution_step a s e s' trace last hn (ih _ hhist' hlen')

/-- For a kernel whose reference run has no race and whole barriers, an
execution with the barrier of PTX is an execution of `Levels`: every
barrier that fires has its whole class at one instance. -/
theorem ptx_strict {g : Geometry} {L : Layout} {c : Code} {fuel : Nat} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : AState}
    (hreference : arun fuel input (g.launch c) = some (reference_trace, reference_last))
    (hdrf : MemDRF reference_trace) (hwhole : barriers_whole g reference_trace)
    {trace : List Event} {last : AState}
    (hexec : pexecution g L input (ninitial g c) trace last) :
    nexecution g L input (ninitial g c) trace last := by
  obtain ⟨_, href, hrefdone⟩ := arun_sound hreference
  refine ptx_strict_from href hrefdone hdrf hwhole hexec [] ?_ (ninitial_length g c)
  rw [aplaced_initial]
  exact aexecution.aexecution_refl _

theorem pdadvance_strict {g : Geometry} {L : Layout} {c : Code} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : AState}
    (href : aexecution input (ainitial (g.launch c)) reference_trace reference_last)
    (hrefdone : afinished reference_last) (hdrf : MemDRF reference_trace)
    (hwhole : barriers_whole g reference_trace)
    {history : List Event} {s : AState} {st : ADState}
    (hhist : aexecution input (ainitial (g.launch c)) history s)
    (hcodes : s.base.threads = placed g.threads g.scope st.d.dcodes)
    (hlen : st.d.dcodes.length = g.threads)
    {a : NAction} {e : Option Event} {st' : ADState}
    (h : pdadvance g L input a st = some (e, st')) :
    ndadvance g L input a st = some (e, st') := by
  cases a with
  | Thread tid => exact h
  | Copy tid dst land => exact h
  | Collective i k =>
      simp only [pdadvance] at h
      simp only [ndadvance]
      cases hf : g.pfire i k st.d.dcodes with
      | none => simp [hf] at h
      | some r =>
          rw [pfire_strict href hrefdone hdrf hwhole hhist hcodes hlen hf]
          rw [hf] at h
          exact h

theorem ptx_device_strict_from {g : Geometry} {L : Layout} {c : Code} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : AState}
    (href : aexecution input (ainitial (g.launch c)) reference_trace reference_last)
    (hrefdone : afinished reference_last) (hdrf : MemDRF reference_trace)
    (hwhole : barriers_whole g reference_trace)
    {n : Nat} {st : ADState} {trace : List Event} {last : ADState}
    (hexec : pdexecution g L input st trace last) :
    ∀ history s, aexecution input (ainitial (g.launch c)) history s →
      arelated input n history (adplaced g st) s → st.d.dcodes.length = g.threads →
      ndexecution g L input st trace last := by
  induction hexec with
  | pdexecution_refl s => intro _ _ _ _ _; exact ndexecution.ndexecution_refl s
  | pdexecution_step a st e st' trace last hstep _ ih =>
      intro history s hhist hrel hlen
      have hcodes : s.base.threads = placed g.threads g.scope st.d.dcodes := hrel.1.symm
      have hn := pdadvance_strict href hrefdone hdrf hwhole hhist hcodes hlen hstep
      obtain ⟨⟨a', hflat⟩, hlen'⟩ := ndadvance_embeds hlen hn
      obtain ⟨s', hstep', hrel'⟩ := adstep_matches href hrefdone hdrf hhist hrel hflat
      have hhist' : aexecution input (ainitial (g.launch c)) (history ++ emit_event e []) s' :=
        aexecution_append hhist
          (aexecution.aexecution_step a' _ e _ [] _ hstep' (aexecution.aexecution_refl _))
      exact ndexecution.ndexecution_step a st e st' trace last hn (ih _ s' hhist' hrel' hlen')

/-- The same on the device. -/
theorem ptx_device_strict {g : Geometry} {L : Layout} {c : Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : AState}
    (hreference : arun fuel input (g.launch c) = some (reference_trace, reference_last))
    (hdrf : MemDRF reference_trace) (hwhole : barriers_whole g reference_trace)
    {trace : List Event} {last : ADState}
    (hexec : pdexecution g L input (ndinitial g c) trace last) :
    ndexecution g L input (ndinitial g c) trace last := by
  obtain ⟨_, href, hrefdone⟩ := arun_sound hreference
  refine ptx_device_strict_from (n := (g.launch c).length) href hrefdone hdrf hwhole hexec []
    (ainitial (g.launch c)) (aexecution.aexecution_refl _) ?_ (ndinitial_length g c)
  rw [adplaced_initial]
  exact ⟨rfl, rfl, rfl, fun a => rfl, fun w hw => by simp [adinitial, dinitial] at hw,
    List.Pairwise.nil, fun w hw => by simp [adinitial, dinitial] at hw⟩

/-- The guarantee for the device with the barrier of PTX. A kernel whose
reference run has no race, and has the whole class at every barrier of a
block or a cluster: every completed execution has that run's groups, reads
and final memory. -/
theorem ptx_guarantee {g : Geometry} {L : Layout} {c : Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : AState}
    (hreference : arun fuel input (g.launch c) = some (reference_trace, reference_last))
    (hdrf : MemDRF reference_trace) (hwhole : barriers_whole g reference_trace)
    {trace : List Event} {last : State} (hdev : ptx_completed g L input c trace last) :
    same_observations input reference_trace reference_last.base trace last := by
  obtain ⟨st, hexec, hlast, hdone, hnof⟩ := hdev
  exact launch_native_agreement hreference hdrf
    ⟨st, ptx_device_strict hreference hdrf hwhole hexec, hlast, hdone, hnof⟩

/-! A schedule for the reference, to exhibit executions: the lowest thread
that can step, or else the first collective that fires. It runs no copy. -/

def pcandidates (g : Geometry) (codes : List Code) : List NAction :=
  (List.range codes.length).map NAction.Thread ++
    (List.range codes.length).filterMap (fun tid =>
      match codes[tid]? with
      | some c => (at_collective c).map (fun r => NAction.Collective r.1 (g.scope r.1.1.n tid))
      | none => none)

def pevaluate (g : Geometry) (L : Layout) :
    Nat → (Nat → Nat) → AState → Option (List Event × AState)
  | 0, _, _ => none
  | fuel + 1, input, st =>
      if afinishedb st then some ([], st) else
      match (pcandidates g st.base.threads).find?
          (fun a => (padvance g L input a st).isSome) with
      | some a =>
          match padvance g L input a st with
          | some (e, st') =>
              match pevaluate g L fuel input st' with
              | some (trace, last) => some (emit_event e trace, last)
              | none => none
          | none => none
      | none => none

theorem pevaluate_sound {g : Geometry} {L : Layout} : ∀ (fuel : Nat) {input : Nat → Nat}
    {st : AState} {trace : List Event} {last : AState},
    pevaluate g L fuel input st = some (trace, last) →
    pexecution g L input st trace last ∧ afinished last := by
  intro fuel
  induction fuel with
  | zero => intro input st trace last h; simp [pevaluate] at h
  | succ fuel ih =>
      intro input st trace last hrun
      simp only [pevaluate] at hrun
      by_cases hdone : afinishedb st = true
      · rw [if_pos hdone] at hrun
        simp only [Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        exact ⟨pexecution.pexecution_refl _, afinishedb_spec.mp hdone⟩
      · rw [if_neg hdone] at hrun
        cases hn : (pcandidates g st.base.threads).find?
            (fun a => (padvance g L input a st).isSome) with
        | none => simp [hn] at hrun
        | some a =>
            cases hstep : padvance g L input a st with
            | none => simp [hn, hstep] at hrun
            | some r =>
                obtain ⟨e, st'⟩ := r
                cases hrest : pevaluate g L fuel input st' with
                | none => simp [hn, hstep, hrest] at hrun
                | some r' =>
                    obtain ⟨events, final⟩ := r'
                    simp only [hn, hstep, hrest, Option.some.injEq, Prod.mk.injEq] at hrun
                    obtain ⟨rfl, rfl⟩ := hrun
                    obtain ⟨hexec, hfin⟩ := ih hrest
                    exact ⟨pexecution.pexecution_step a st e st' events _ hstep hexec, hfin⟩

end WarpDRF
