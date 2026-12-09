import WarpDRF

/-
What the development proves, restated in full.

Each statement below is proved by the theorem of the library that it names
and by nothing else, so this file stops compiling when a theorem of the
library gains a hypothesis or loses a conclusion. The first section does the
same for the definitions the statements are read with: what is observed,
what a race is, when an execution has completed, and what a checker has to
establish. The model of one warp (`step`, `advance`, `execution` and their
variants) is not restated here; the rules that `Levels` adds to it are.

`check.sh` compiles this file, and fails if a theorem that `Audit.lean`
lists is not restated here.
-/

namespace WarpDRF.Statements

open WarpDRF

/-! ## The definitions the statements are read with -/

/-- What two executions are compared on: the group of every collective, what
every thread reads, and final memory. -/
example (input : Nat → Nat) (reference_trace : List Event) (reference_last : State)
    (trace : List Event) (last : State) :
    same_observations input reference_trace reference_last trace last =
      ((∀ i : Instance, groups_at i reference_trace = groups_at i trace) ∧
        (∀ tid : Nat, read_history tid reference_trace = read_history tid trace) ∧
        ∀ address : Nat,
          load input reference_last.memory address = load input last.memory address) :=
  rfl

/-- Who an event involves: the owner of an access, the group of a collective
that orders memory, the actors of a link. -/
example (o : Observation) (t : Nat) :
    involves (Event.Memory o) t = (o.access.av_owner = t) := rfl

example (i : Instance) (group : List Nat) (t : Nat) :
    involves (Event.Sync i group) t = (site_sync i.1 = true ∧ t ∈ group) := rfl

example (actors : List Nat) (t : Nat) : involves (Event.Link actors) t = (t ∈ actors) := rfl

/-- Happens-before: the transitive closure of "an earlier and a later event
involve one actor". -/
example (trace : List Event) (i j : Nat) :
    hb_step trace i j =
      (i < j ∧ ∃ e f t, trace[i]? = some e ∧ trace[j]? = some f ∧ involves e t ∧ involves f t) :=
  rfl

example (trace : List Event) : hb trace = Relation.TransGen (hb_step trace) := rfl

/-- Two accesses conflict: different owners, one cell, one of them a write. -/
example {a1 a2 : AccessVal} :
    a1.av_owner ≠ a2.av_owner → a1.av_index = a2.av_index → a1.av_mode = Mode.m_write →
      Conflict a1 a2 :=
  Conflict.conflict_l

example {a1 a2 : AccessVal} :
    a1.av_owner ≠ a2.av_owner → a1.av_index = a2.av_index → a2.av_mode = Mode.m_write →
      Conflict a1 a2 :=
  Conflict.conflict_r

example {a1 a2 : AccessVal} (h : Conflict a1 a2) :
    a1.av_owner ≠ a2.av_owner ∧ a1.av_index = a2.av_index ∧
      (a1.av_mode = Mode.m_write ∨ a2.av_mode = Mode.m_write) := by
  cases h with
  | conflict_l h1 h2 h3 => exact ⟨h1, h2, Or.inl h3⟩
  | conflict_r h1 h2 h3 => exact ⟨h1, h2, Or.inr h3⟩

/-- Memory DRF of a trace: conflicting accesses are ordered. -/
example (trace : List Event) :
    MemDRF trace =
      ∀ (i j : Nat) (e f : Observation), trace[i]? = some (Event.Memory e) →
        trace[j]? = some (Event.Memory f) → Conflict e.access f.access →
        hb trace i j ∨ hb trace j i :=
  rfl

/-- The conditions of the paper on a reference trace, for one warp. -/
example (c : ParticipationConfig) (programs : List Code) (reference_trace : List Event) :
    conditions c programs reference_trace =
      (MemDRF reference_trace ∧ UnambiguousParticipation c programs reference_trace) :=
  rfl

example (programs : List Code) (reference_trace : List Event) :
    UnambiguousParticipation ParticipationConfig.FullWarp programs reference_trace =
      ∀ (i : Instance) (group : List Nat), Event.Sync i group ∈ reference_trace →
        group ≠ [] ∧ group.Nodup ∧ (∀ tid : Nat, tid ∈ group → tid < programs.length) ∧
          group = List.range programs.length :=
  rfl

example (programs : List Code) (reference_trace : List Event) :
    UnambiguousParticipation ParticipationConfig.StructuredPartial programs reference_trace =
      ∀ (i : Instance) (group : List Nat), Event.Sync i group ∈ reference_trace →
        group ≠ [] ∧ group.Nodup ∧ (∀ tid : Nat, tid ∈ group → tid < programs.length) ∧
          (site_full i.1 = true → group = List.range programs.length) :=
  rfl

/-- The guarantee, for a notion of completed execution. -/
example (c : ParticipationConfig)
    (completed : (Nat → Nat) → List Code → List Event → State → Prop) :
    Guarantee c completed =
      ∀ (programs : List Code) (fuel : Nat) (input : Nat → Nat) (reference_trace : List Event)
        (reference_last : State),
        run fuel input programs = some (reference_trace, reference_last) →
        conditions c programs reference_trace →
        ∀ (trace : List Event) (last : State), completed input programs trace last →
          same_observations input reference_trace reference_last trace last :=
  rfl

/-- Completed executions: with immediate visibility, with delayed visibility,
and with delayed visibility and asynchronous copies. -/
example (st : State) :
    finished st = ∀ c : Code, c ∈ st.threads → c = Code.Skip ∨ c = Code.Return := rfl

example (input : Nat → Nat) (programs : List Code) (trace : List Event) (last : State) :
    sso_completed input programs trace last =
      (execution input (initial programs) trace last ∧ finished last) :=
  rfl

example (input : Nat → Nat) (programs : List Code) (trace : List Event) (last : State) :
    delayed_completed input programs trace last =
      ∃ d, dexecution input (dinitial programs) trace d ∧
        last = ⟨logical d, d.dcodes⟩ ∧ finished last :=
  rfl

example (input : Nat → Nat) (programs : List Code) (trace : List Event) (last : State) :
    async_completed input programs trace last =
      ∃ st, adexecution input (adinitial programs) trace st ∧
        last = ⟨logical st.d, st.d.dcodes⟩ ∧ finished last ∧
        ∀ tid : Nat, tid < st.d.dcodes.length → st.flights tid = [] :=
  rfl

/-- A launch: thread `tid` runs the kernel with every collective labelled for
the thread's class. -/
example (N : Nat) (scope : Nat → Nat → Nat) (c : Code) :
    launch N scope c = (List.range N).map (fun tid => place N scope tid c) := rfl

example (g : Geometry) (c : Code) : g.launch c = launch g.threads g.scope c := rfl

/-- Complete participation: the group of every collective is a whole class. -/
example (N : Nat) (scope : Nat → Nat → Nat) (c : Code) (trace : List Event) :
    ScopedParticipation N scope c trace =
      ∀ (i : Instance) (group : List Nat), Event.Sync i group ∈ trace →
        ∃ s0, s0 ∈ sites c ∧ ∃ k, k < N ∧
          i.1 = ⟨scoped_label N s0.n k, s0.sync, s0.full⟩ ∧
          ∀ t : Nat, t ∈ group ↔ t < N ∧ scope s0.n t = k :=
  rfl

/-- Condition 1 on footprints. -/
example (g : Geometry) (t1 cp1 bp1 wp1 t2 cp2 bp2 wp2 : Nat) :
    concurrent g t1 cp1 bp1 wp1 t2 cp2 bp2 wp2 =
      (cp1 = cp2 ∧ bp1 = bp2 ∧ (g.warp t1 ≠ g.warp t2 ∨ wp1 = wp2)) :=
  rfl

example (g : Geometry) (F : Footprint) :
    race_free g F =
      ∀ (t1 cp1 bp1 wp1 t2 cp2 bp2 wp2 a : Nat), t1 < g.threads → t2 < g.threads → t1 ≠ t2 →
        g.block t1 = g.block t2 → F.wr cp1 bp1 wp1 t1 a → F.acc cp2 bp2 wp2 t2 a →
        ¬ concurrent g t1 cp1 bp1 wp1 t2 cp2 bp2 wp2 :=
  rfl

example (g : Geometry) (F : Footprint) :
    grid_free g F =
      ∀ (t1 cp1 bp1 wp1 t2 cp2 bp2 wp2 a : Nat), t1 < g.threads → t2 < g.threads →
        g.block t1 ≠ g.block t2 → F.wr cp1 bp1 wp1 t1 a → F.acc cp2 bp2 wp2 t2 a →
        g.cluster t1 = g.cluster t2 ∧ cp1 ≠ cp2 :=
  rfl

/-- A trace stays inside footprints. -/
example (g : Geometry) (F : Footprint) (trace : List Event) :
    conforms g F trace =
      ∀ (i : Nat) (o : Observation), trace[i]? = some (Event.Memory o) →
        o.access.av_owner < g.threads ∧
        (o.access.av_mode = Mode.m_write →
          F.wr (phase g Level.cluster o.access.av_owner (trace.take i))
            (phase g Level.block o.access.av_owner (trace.take i))
            (phase g Level.warp o.access.av_owner (trace.take i))
            o.access.av_owner o.access.av_index) ∧
        F.acc (phase g Level.cluster o.access.av_owner (trace.take i))
          (phase g Level.block o.access.av_owner (trace.take i))
          (phase g Level.warp o.access.av_owner (trace.take i))
          o.access.av_owner o.access.av_index :=
  rfl

/-- A trace with copies follows the rule of asynchronous copies. -/
example (g : Geometry) (F : Footprint) (trace : List Event) :
    async_conforms g F trace ↔
      -- an access of a thread is inside the footprint of its phases
      (∀ (i : Nat) (o : Observation), trace[i]? = some (Event.Memory o) →
        o.access.av_owner < g.threads →
        (o.access.av_mode = Mode.m_write →
          F.wr (phase g Level.cluster o.access.av_owner (trace.take i))
            (phase g Level.block o.access.av_owner (trace.take i))
            (phase g Level.warp o.access.av_owner (trace.take i))
            o.access.av_owner o.access.av_index) ∧
        F.acc (phase g Level.cluster o.access.av_owner (trace.take i))
          (phase g Level.block o.access.av_owner (trace.take i))
          (phase g Level.warp o.access.av_owner (trace.take i))
          o.access.av_owner o.access.av_index) ∧
      -- an access of a copy lies between the issue (at `I`) and the wait (at
      -- `W`) of a thread `t` that declares it and keeps away from it
      (∀ (m : Nat) (o : Observation), trace[m]? = some (Event.Memory o) →
        g.threads ≤ o.access.av_owner →
        ∃ (t I W : Nat) (actors : List Nat), t < g.threads ∧ I < m ∧ m < W ∧
          trace[I]? = some (Event.Link [t, o.access.av_owner]) ∧
          trace[W]? = some (Event.Link actors) ∧ t ∈ actors ∧ o.access.av_owner ∈ actors ∧
          (o.access.av_mode = Mode.m_write →
            o.access.av_owner = agent g.threads t o.access.av_index) ∧
          phase g Level.cluster t (trace.take W) = phase g Level.cluster t (trace.take I) ∧
          (∀ bp wp, phase g Level.block t (trace.take I) ≤ bp →
            bp ≤ phase g Level.block t (trace.take W) →
            (o.access.av_mode = Mode.m_write →
              F.wr (phase g Level.cluster t (trace.take I)) bp wp t o.access.av_index) ∧
            F.acc (phase g Level.cluster t (trace.take I)) bp wp t o.access.av_index) ∧
          (∀ (x : Nat) (o' : Observation), I < x → x < W →
            trace[x]? = some (Event.Memory o') → o'.access.av_owner = t →
            o'.access.av_index = o.access.av_index →
            o'.access.av_mode = Mode.m_read ∧ o.access.av_mode = Mode.m_read)) ∧
      -- no copy reads a cell that a copy writes
      (∀ (m m' : Nat) (o o' : Observation), trace[m]? = some (Event.Memory o) →
        trace[m']? = some (Event.Memory o') →
        g.threads ≤ o.access.av_owner → g.threads ≤ o'.access.av_owner →
        o.access.av_mode = Mode.m_write → o'.access.av_mode = Mode.m_read →
        o.access.av_index ≠ o'.access.av_index) :=
  ⟨fun h => ⟨h.plain, h.copy, h.kinds⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-! ## One warp (`src/Warp`) -/

/-- Theorem 1: under the conditions, every completed execution with
immediate visibility makes the observations of the reference. -/
theorem sso_agreement (c : ParticipationConfig) : Guarantee c sso_completed :=
  WarpDRF.sso_agreement c

/-- The same with delayed visibility: a store is visible to the other
threads only from the next collective that orders memory. -/
theorem delayed_agreement (c : ParticipationConfig) : Guarantee c delayed_completed :=
  WarpDRF.delayed_agreement c

/-- Under the semantics of the specification the guarantee fails. -/
theorem warpdrf_fails_under_spec (c : ParticipationConfig) : ¬ Guarantee c spec_completed :=
  WarpDRF.warpdrf_fails_under_spec c

/-- An instance of a collective is released at most once. -/
theorem instance_released_once {input : Nat → Nat} {st : State} {trace : List Event}
    {last : State} :
    execution input st trace last → (∀ c : Code, c ∈ st.threads → ws c) →
      ∀ i : Instance, (groups_at i trace).length ≤ 1 :=
  WarpDRF.instance_released_once

theorem well_sited_groups_unique {input : Nat → Nat} {programs : List Code}
    {trace : List Event} {last : State} :
    well_sited programs → execution input (initial programs) trace last →
      ∀ i : Instance, (groups_at i trace).length ≤ 1 :=
  WarpDRF.well_sited_groups_unique

theorem reference_groups_unique {fuel : Nat} {input : Nat → Nat} {programs : List Code}
    {trace : List Event} {last : State} :
    run fuel input programs = some (trace, last) →
      ∀ i : Instance, (groups_at i trace).length ≤ 1 :=
  WarpDRF.reference_groups_unique

theorem reference_structured_partial {programs : List Code} {fuel : Nat} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : State} :
    run fuel input programs = some (reference_trace, reference_last) →
      (∀ (i : Instance) (group : List Nat), Event.Sync i group ∈ reference_trace →
        site_full i.1 = true → group = List.range programs.length) →
      UnambiguousParticipation ParticipationConfig.StructuredPartial programs reference_trace :=
  WarpDRF.reference_structured_partial

/-- Memory DRF of the reference is memory DRF of every completed execution. -/
theorem target_memory_drf {programs : List Code} {fuel : Nat} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : State} {trace : List Event}
    {last : State} :
    run fuel input programs = some (reference_trace, reference_last) →
      MemDRF reference_trace → execution input (initial programs) trace last →
      finished last → MemDRF trace :=
  WarpDRF.target_memory_drf

/-! ## Asynchronous copies -/

/-- Copies at any time between issue and wait, stores visible at once. -/
theorem async_immediate_agreement {programs : List Code} {fuel : Nat} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : AState} :
    arun fuel input programs = some (reference_trace, reference_last) →
      MemDRF reference_trace →
      ∀ {trace : List Event} {last : AState},
        aexecution input (ainitial programs) trace last → afinished last →
        same_observations input reference_trace reference_last.base trace last.base :=
  WarpDRF.async_immediate_agreement

/-- Copies at any time between issue and wait, stores with delayed
visibility. -/
theorem async_agreement (programs : List Code) (fuel : Nat) (input : Nat → Nat)
    (reference_trace : List Event) (reference_last : AState) :
    arun fuel input programs = some (reference_trace, reference_last) →
      MemDRF reference_trace →
      ∀ (trace : List Event) (last : State), async_completed input programs trace last →
        same_observations input reference_trace reference_last.base trace last :=
  WarpDRF.async_agreement programs fuel input reference_trace reference_last

/-! ## Warps, blocks and clusters -/

/-- The group of a collective stays inside one class of its scope. -/
theorem scoped_groups_class {N : Nat} {scope : Nat → Nat → Nat} {c : Code}
    {input : Nat → Nat} {trace : List Event} {last : State} :
    bounded N scope → execution input (initial (launch N scope c)) trace last →
      ∀ (i : Instance) (group : List Nat), Event.Sync i group ∈ trace →
        ∃ s0, s0 ∈ sites c ∧ ∃ k,
          i.1 = ⟨scoped_label N s0.n k, s0.sync, s0.full⟩ ∧
          ∀ t : Nat, t ∈ group → t < N ∧ scope s0.n t = k :=
  WarpDRF.scoped_groups_class

/-- Threads that no collective joins are never ordered: a memory DRF trace
has no conflict between them. -/
theorem launch_drf_within {N : Nat} {scope : Nat → Nat → Nat} {c : Code} {P input : Nat → Nat}
    {trace : List Event} {last : State} :
    bounded N scope →
      (∀ s : Site, s ∈ sites c → ∀ t u : Nat, t < N → u < N → scope s.n t = scope s.n u →
        P t = P u) →
      execution input (initial (launch N scope c)) trace last → MemDRF trace →
      ∀ {i j : Nat} {e f : Observation}, trace[i]? = some (Event.Memory e) →
        trace[j]? = some (Event.Memory f) → Conflict e.access f.access →
        P e.access.av_owner = P f.access.av_owner :=
  WarpDRF.launch_drf_within

theorem grid_drf_within_block {g : Geometry} {c : Code} {input : Nat → Nat}
    {trace : List Event} {last : State} :
    block_levels c → execution input (initial (g.launch c)) trace last → MemDRF trace →
      ∀ {i j : Nat} {e f : Observation}, trace[i]? = some (Event.Memory e) →
        trace[j]? = some (Event.Memory f) → Conflict e.access f.access →
        g.block e.access.av_owner = g.block f.access.av_owner :=
  WarpDRF.grid_drf_within_block

theorem grid_agreement {g : Geometry} {c : Code} {fuel : Nat} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : State} :
    run fuel input (g.launch c) = some (reference_trace, reference_last) →
      MemDRF reference_trace →
      ∀ {trace : List Event} {last : State},
        execution input (initial (g.launch c)) trace last → finished last →
        same_observations input reference_trace reference_last trace last :=
  WarpDRF.grid_agreement

theorem grid_delayed_agreement {g : Geometry} {c : Code} {fuel : Nat} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : State} :
    run fuel input (g.launch c) = some (reference_trace, reference_last) →
      MemDRF reference_trace →
      ∀ {trace : List Event} {last : State}, delayed_completed input (g.launch c) trace last →
        same_observations input reference_trace reference_last trace last :=
  WarpDRF.grid_delayed_agreement

theorem grid_async_agreement {g : Geometry} {c : Code} {fuel : Nat} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : AState} :
    arun fuel input (g.launch c) = some (reference_trace, reference_last) →
      MemDRF reference_trace →
      ∀ {trace : List Event} {last : State}, async_completed input (g.launch c) trace last →
        same_observations input reference_trace reference_last.base trace last :=
  WarpDRF.grid_async_agreement

/-! ## From footprints to memory DRF -/

theorem phase_drf {g : Geometry} {c : Code} {F : Footprint} {trace : List Event} :
    ScopedParticipation g.threads g.scope c trace → conforms g F trace → race_free g F →
      grid_free g F → MemDRF trace :=
  WarpDRF.phase_drf

theorem footprint_agreement {g : Geometry} {c : Code} {F : Footprint} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : State} :
    run fuel input (g.launch c) = some (reference_trace, reference_last) →
      ScopedParticipation g.threads g.scope c reference_trace →
      conforms g F reference_trace → race_free g F → grid_free g F →
      ∀ {trace : List Event} {last : State},
        sso_completed input (g.launch c) trace last ∨
          delayed_completed input (g.launch c) trace last →
        same_observations input reference_trace reference_last trace last :=
  WarpDRF.footprint_agreement

theorem async_phase_drf {g : Geometry} {c : Code} {F : Footprint} {trace : List Event} :
    ScopedParticipation g.threads g.scope c trace → async_conforms g F trace →
      race_free g F → grid_free g F → MemDRF trace :=
  WarpDRF.async_phase_drf

theorem async_footprint_agreement {g : Geometry} {c : Code} {F : Footprint} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : AState} :
    arun fuel input (g.launch c) = some (reference_trace, reference_last) →
      ScopedParticipation g.threads g.scope c reference_trace →
      async_conforms g F reference_trace → race_free g F → grid_free g F →
      ∀ {trace : List Event} {last : State}, async_completed input (g.launch c) trace last →
        same_observations input reference_trace reference_last.base trace last :=
  WarpDRF.async_footprint_agreement

/-! ## The model with levels -/

/-- The threads of class `k` of the collective labelled `n` whose code
satisfies `p`. -/
example {scope : Nat → Nat → Nat} {n k : Nat} {p : Code → Bool} {codes : List Code}
    {tid : Nat} :
    tid ∈ pick scope n k p codes ↔ scope n tid = k ∧ ∃ c, codes[tid]? = some c ∧ p c = true :=
  pick_spec

/-- The rule of each level: who has arrived, and who the collective still
waits for. A warp primitive waits for the threads of the warp that may
reach it; a barrier of a block or a cluster for every thread of the class. -/
example (g : Geometry) (i : Instance) (k : Nat) (codes : List Code) :
    g.present i k codes = pick g.scope i.1.n k (waits_at i) codes := rfl

example (g : Geometry) (i : Instance) (k : Nat) (codes : List Code) :
    g.missing i k codes =
      match level_of i.1.n with
      | Level.warp => pick g.scope i.1.n k (fun c => may_reach i c && !waits_at i c) codes
      | _ => pick g.scope i.1.n k (fun c => !waits_at i c) codes :=
  rfl

example (g : Geometry) (i : Instance) (k : Nat) (codes : List Code) :
    g.fire i k codes =
      match g.present i k codes, g.missing i k codes with
      | t :: group, [] => some (t :: group, release_class g.scope i k codes)
      | _, _ => none :=
  rfl

/-- The release: each waiting thread of the class resumes with its result,
computed from the values the class supplied. -/
example (scope : Nat → Nat → Nat) (i : Instance) (k : Nat) (codes : List Code) :
    release_class scope i k codes =
      codes.mapIdx (fun tid c =>
        if scope i.1.n tid = k then release_one i (class_values scope i k codes) tid c
        else c) :=
  rfl

/-- The cells a thread of block `b` may use, and the guard on an access:
the agent of a copy stands for the thread that issued it. -/
example (L : Layout) (b a : Nat) :
    L.admits b a =
      (decide (a < L.base) ||
        (decide (L.base + b * L.size ≤ a) && decide (a < L.base + (b + 1) * L.size))) :=
  rfl

example (g : Geometry) (L : Layout) (o : Observation) :
    g.allows L (some (Event.Memory o)) =
      L.admits (g.block (o.access.av_owner % g.threads)) o.access.av_index :=
  rfl

example {S : Type} {ok : Option Event → Bool} {r : Option (Option Event × S)}
    {e : Option Event} {s : S} : guard ok r = some (e, s) ↔ r = some (e, s) ∧ ok e = true :=
  guard_some

/-- The name of a collective in a trace: its instance, with the class in
the label. -/
example (N : Nat) (i : Instance) (k : Nat) :
    named N i k = (⟨scoped_label N i.1.n k, i.1.sync, i.1.full⟩, i.2) := rfl

/-- The reference with levels: the steps of a thread and of a copy are
those of `Async`, guarded; a collective fires by the rule of its level. -/
example (g : Geometry) (L : Layout) (input : Nat → Nat) (tid : Nat) (st : AState) :
    nadvance g L input (NAction.Thread tid) st =
      guard (g.allows L) (aadvance input (AAction.Thread tid) st) := rfl

example (g : Geometry) (L : Layout) (input : Nat → Nat) (tid dst : Nat) (land : Bool)
    (st : AState) :
    nadvance g L input (NAction.Copy tid dst land) st =
      guard (g.allows L) (aadvance input (AAction.Copy tid dst land) st) := rfl

example (g : Geometry) (L : Layout) (input : Nat → Nat) (i : Instance) (k : Nat)
    (st : AState) :
    nadvance g L input (NAction.Collective i k) st =
      match g.fire i k st.base.threads with
      | some (group, codes) =>
          some (some (Event.Sync (named g.threads i k) group),
            ⟨⟨st.base.memory, codes⟩, st.flights⟩)
      | none => none :=
  rfl

/-- The device with levels: the same over the target of `Async`; a
collective that orders memory publishes the pending stores of its group. -/
example (g : Geometry) (L : Layout) (input : Nat → Nat) (tid : Nat) (st : ADState) :
    ndadvance g L input (NAction.Thread tid) st =
      guard (g.allows L) (adadvance input (AAction.Thread tid) st) := rfl

example (g : Geometry) (L : Layout) (input : Nat → Nat) (tid dst : Nat) (land : Bool)
    (st : ADState) :
    ndadvance g L input (NAction.Copy tid dst land) st =
      guard (g.allows L) (adadvance input (AAction.Copy tid dst land) st) := rfl

example (g : Geometry) (L : Layout) (input : Nat → Nat) (i : Instance) (k : Nat)
    (st : ADState) :
    ndadvance g L input (NAction.Collective i k) st =
      match g.fire i k st.d.dcodes with
      | some (group, codes) =>
          some (some (Event.Sync (named g.threads i k) group),
            ⟨dfired i group codes st.d, st.flights⟩)
      | none => none :=
  rfl

example (i : Instance) (group : List Nat) (codes : List Code) (d : DState) :
    dfired i group codes d =
      if site_sync i.1 then
        ⟨codes, publish (d.pending.filter (in_group group)) d.committed,
          d.pending.filter (fun w => !in_group group w)⟩
      else ⟨codes, d.committed, d.pending⟩ :=
  rfl

/-- Every thread starts with the kernel as written. -/
example (g : Geometry) (c : Code) : ninitial g c = ainitial (List.replicate g.threads c) := rfl

example (g : Geometry) (c : Code) : ndinitial g c = adinitial (List.replicate g.threads c) :=
  rfl

/-- Completed executions. -/
example (g : Geometry) (L : Layout) (input : Nat → Nat) (c : Code) (trace : List Event)
    (last : AState) :
    native_completed g L input c trace last =
      (nexecution g L input (ninitial g c) trace last ∧ afinished last) := rfl

example (g : Geometry) (L : Layout) (input : Nat → Nat) (c : Code) (trace : List Event)
    (last : State) :
    device_completed g L input c trace last =
      ∃ st, ndexecution g L input (ndinitial g c) trace st ∧
        last = ⟨logical st.d, st.d.dcodes⟩ ∧ finished last ∧
        ∀ tid, tid < st.d.dcodes.length → st.flights tid = [] := rfl

/-- The state of the embedding for a state with levels: thread `tid` has
its code placed. -/
example (g : Geometry) (st : AState) :
    aplaced g st = ⟨⟨st.base.memory, placed g.threads g.scope st.base.threads⟩, st.flights⟩ :=
  rfl

example (g : Geometry) (st : ADState) :
    adplaced g st =
      ⟨⟨placed g.threads g.scope st.d.dcodes, st.d.committed, st.d.pending⟩, st.flights⟩ :=
  rfl

example (N : Nat) (scope : Nat → Nat → Nat) (codes : List Code) (tid : Nat) :
    (placed N scope codes)[tid]? = (codes[tid]?).map (place N scope tid) :=
  placed_nth N scope codes tid

/-- What the levels add to a trace of the embedding. -/
example (g : Geometry) (trace : List Event) :
    barriers_whole g trace =
      ∀ i k group, Event.Sync (named g.threads i k) group ∈ trace →
        level_of i.1.n ≠ Level.warp →
        ∀ t, t < g.threads → g.scope i.1.n t = k → t ∈ group := rfl

example (g : Geometry) (L : Layout) (trace : List Event) :
    private_trace g L trace = ∀ e ∈ trace, g.allows L (some e) = true := rfl

theorem native_iff_embedding {g : Geometry} {L : Layout} {c : Code} {input : Nat → Nat}
    {trace : List Event} {last : AState} :
    (∃ nl, nexecution g L input (ninitial g c) trace nl ∧ last = aplaced g nl) ↔
      (aexecution input (ainitial (g.launch c)) trace last ∧ barriers_whole g trace ∧
        private_trace g L trace) :=
  WarpDRF.native_iff_embedding

theorem device_iff_embedding {g : Geometry} {L : Layout} {c : Code} {input : Nat → Nat}
    {trace : List Event} {last : ADState} :
    (∃ nl, ndexecution g L input (ndinitial g c) trace nl ∧ last = adplaced g nl) ↔
      (adexecution input (adinitial (g.launch c)) trace last ∧ barriers_whole g trace ∧
        private_trace g L trace) :=
  WarpDRF.device_iff_embedding

theorem native_guarantee {g : Geometry} {L : Layout} {input : Nat → Nat} {c : Code}
    {reference_trace : List Event} {reference_last : AState} :
    native_completed g L input c reference_trace reference_last → MemDRF reference_trace →
      ∀ {trace : List Event} {last : State}, device_completed g L input c trace last →
        same_observations input reference_trace reference_last.base trace last :=
  WarpDRF.native_guarantee

theorem native_immediate_agreement {g : Geometry} {L : Layout} {input : Nat → Nat} {c : Code}
    {reference_trace : List Event} {reference_last : AState} :
    native_completed g L input c reference_trace reference_last → MemDRF reference_trace →
      ∀ {trace : List Event} {last : AState}, native_completed g L input c trace last →
        same_observations input reference_trace reference_last.base trace last.base :=
  WarpDRF.native_immediate_agreement

theorem launch_native_agreement {g : Geometry} {L : Layout} {c : Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : AState} :
    arun fuel input (g.launch c) = some (reference_trace, reference_last) →
      MemDRF reference_trace →
      ∀ {trace : List Event} {last : State}, device_completed g L input c trace last →
        same_observations input reference_trace reference_last.base trace last :=
  WarpDRF.launch_native_agreement

theorem reference_native {g : Geometry} {L : Layout} {c : Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : AState} :
    arun fuel input (g.launch c) = some (reference_trace, reference_last) →
      barriers_whole g reference_trace → private_trace g L reference_trace →
      ∃ nl, native_completed g L input c reference_trace nl ∧
        reference_last = aplaced g nl :=
  WarpDRF.reference_native

theorem partial_barrier_stuck {g : Geometry} {L : Layout} {c : Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : AState} :
    arun fuel input (g.launch c) = some (reference_trace, reference_last) →
      MemDRF reference_trace → ¬ barriers_whole g reference_trace →
      (∀ trace last, ¬ native_completed g L input c trace last) ∧
        (∀ trace last, ¬ device_completed g L input c trace last) :=
  WarpDRF.partial_barrier_stuck

theorem foreign_access_stuck {g : Geometry} {L : Layout} {c : Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : AState} :
    arun fuel input (g.launch c) = some (reference_trace, reference_last) →
      MemDRF reference_trace → ¬ private_trace g L reference_trace →
      (∀ trace last, ¬ native_completed g L input c trace last) ∧
        (∀ trace last, ¬ device_completed g L input c trace last) :=
  WarpDRF.foreign_access_stuck

/-! ## The barrier of PTX -/

example {c : Code} : exited c = true ↔ (c = Code.Skip ∨ c = Code.Return) := exited_spec

example (l : Level) (c : Code) :
    waits_level l c =
      match at_collective c with
      | some (i, _, _) => decide (level_of i.1.n = l)
      | none => false :=
  rfl

/-- The threads of the class that have not exited and do not wait at a
barrier of the level; those that wait at one; and their release, each from
the instance it waits at. -/
example (g : Geometry) (i : Instance) (k : Nat) (codes : List Code) :
    g.running i k codes =
      pick g.scope i.1.n k (fun c => !exited c && !waits_level (level_of i.1.n) c) codes :=
  rfl

example (g : Geometry) (i : Instance) (k : Nat) (codes : List Code) :
    g.waiting i k codes = pick g.scope i.1.n k (waits_level (level_of i.1.n)) codes := rfl

example (g : Geometry) (i : Instance) (k : Nat) (codes : List Code) :
    g.release_level i k codes =
      codes.mapIdx (fun tid c =>
        if g.scope i.1.n tid = k then
          match at_collective c with
          | some (j, _, _) =>
              if level_of j.1.n = level_of i.1.n then
                release_one j (class_values g.scope j k codes) tid c
              else c
          | none => c
        else c) :=
  rfl

/-- The rule: a warp primitive as in `Levels`; a barrier of a block or a
cluster when no thread of the class is running. -/
example (g : Geometry) (i : Instance) (k : Nat) (codes : List Code) :
    g.pfire i k codes =
      match level_of i.1.n with
      | Level.warp => g.fire i k codes
      | _ =>
          match g.present i k codes, g.running i k codes with
          | _ :: _, [] => some (g.waiting i k codes, g.release_level i k codes)
          | _, _ => none :=
  rfl

example (g : Geometry) (L : Layout) (input : Nat → Nat) (tid : Nat) (st : AState) :
    padvance g L input (NAction.Thread tid) st = nadvance g L input (NAction.Thread tid) st :=
  rfl

example (g : Geometry) (L : Layout) (input : Nat → Nat) (tid dst : Nat) (land : Bool)
    (st : AState) :
    padvance g L input (NAction.Copy tid dst land) st =
      nadvance g L input (NAction.Copy tid dst land) st := rfl

example (g : Geometry) (L : Layout) (input : Nat → Nat) (i : Instance) (k : Nat)
    (st : AState) :
    padvance g L input (NAction.Collective i k) st =
      match g.pfire i k st.base.threads with
      | some (group, codes) =>
          some (some (Event.Sync (named g.threads i k) group),
            ⟨⟨st.base.memory, codes⟩, st.flights⟩)
      | none => none :=
  rfl

example (g : Geometry) (L : Layout) (input : Nat → Nat) (tid : Nat) (st : ADState) :
    pdadvance g L input (NAction.Thread tid) st = ndadvance g L input (NAction.Thread tid) st :=
  rfl

example (g : Geometry) (L : Layout) (input : Nat → Nat) (tid dst : Nat) (land : Bool)
    (st : ADState) :
    pdadvance g L input (NAction.Copy tid dst land) st =
      ndadvance g L input (NAction.Copy tid dst land) st := rfl

example (g : Geometry) (L : Layout) (input : Nat → Nat) (i : Instance) (k : Nat)
    (st : ADState) :
    pdadvance g L input (NAction.Collective i k) st =
      match g.pfire i k st.d.dcodes with
      | some (group, codes) =>
          some (some (Event.Sync (named g.threads i k) group),
            ⟨dfired i group codes st.d, st.flights⟩)
      | none => none :=
  rfl

example (g : Geometry) (L : Layout) (input : Nat → Nat) (c : Code) (trace : List Event)
    (last : State) :
    ptx_completed g L input c trace last =
      ∃ st, pdexecution g L input (ndinitial g c) trace st ∧
        last = ⟨logical st.d, st.d.dcodes⟩ ∧ finished last ∧
        ∀ tid, tid < st.d.dcodes.length → st.flights tid = [] := rfl

theorem strict_ptx {g : Geometry} {L : Layout} {input : Nat → Nat} {st : AState}
    {trace : List Event} {last : AState} :
    nexecution g L input st trace last → pexecution g L input st trace last :=
  WarpDRF.strict_ptx

theorem strict_device_ptx {g : Geometry} {L : Layout} {input : Nat → Nat} {st : ADState}
    {trace : List Event} {last : ADState} :
    ndexecution g L input st trace last → pdexecution g L input st trace last :=
  WarpDRF.strict_device_ptx

theorem ptx_strict {g : Geometry} {L : Layout} {c : Code} {fuel : Nat} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : AState} :
    arun fuel input (g.launch c) = some (reference_trace, reference_last) →
      MemDRF reference_trace → barriers_whole g reference_trace →
      ∀ {trace : List Event} {last : AState},
        pexecution g L input (ninitial g c) trace last →
        nexecution g L input (ninitial g c) trace last :=
  WarpDRF.ptx_strict

theorem ptx_device_strict {g : Geometry} {L : Layout} {c : Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : AState} :
    arun fuel input (g.launch c) = some (reference_trace, reference_last) →
      MemDRF reference_trace → barriers_whole g reference_trace →
      ∀ {trace : List Event} {last : ADState},
        pdexecution g L input (ndinitial g c) trace last →
        ndexecution g L input (ndinitial g c) trace last :=
  WarpDRF.ptx_device_strict

theorem ptx_guarantee {g : Geometry} {L : Layout} {c : Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : AState} :
    arun fuel input (g.launch c) = some (reference_trace, reference_last) →
      MemDRF reference_trace → barriers_whole g reference_trace →
      ∀ {trace : List Event} {last : State}, ptx_completed g L input c trace last →
        same_observations input reference_trace reference_last.base trace last :=
  WarpDRF.ptx_guarantee

/-! ## Early visibility (`Early`) -/

/-- The step: the `k`-th pending write, counted from the newest, moves to
the memory every thread reads, if no older pending write is to its cell. -/
example (k : Nat) (d : DState) :
    early k d =
      match d.pending[k]? with
      | some w =>
          if (d.pending.drop (k + 1)).all (fun w' => w'.location != w.location) then
            some ⟨d.dcodes, Mem.add w.location w.contents d.committed, d.pending.eraseIdx k⟩
          else none
      | none => none :=
  rfl

/-- One warp: the steps of `Delayed`, and the step above. -/
example (input : Nat → Nat) (a : Action) (d : DState) :
    eadvance input (EAction.Step a) d = dadvance input a d := rfl

example (input : Nat → Nat) (k : Nat) (d : DState) :
    eadvance input (EAction.Publish k) d = (early k d).map (fun d' => (none, d')) := rfl

example (input : Nat → Nat) (programs : List Code) (trace : List Event) (last : State) :
    early_completed input programs trace last =
      ∃ d, eexecution input (dinitial programs) trace d ∧
        last = ⟨logical d, d.dcodes⟩ ∧ finished last := rfl

/-- The devices with copies: the steps of the device, and the step above. -/
example {A : Type} (adv : A → ADState → Option (Option Event × ADState)) (a : A)
    (st : ADState) : with_early adv (Early.Step a) st = adv a st := rfl

example {A : Type} (adv : A → ADState → Option (Option Event × ADState)) (k : Nat)
    (st : ADState) :
    with_early adv (Early.Publish k) st =
      (early k st.d).map (fun d' => (none, ⟨d', st.flights⟩)) := rfl

example (input : Nat → Nat) (programs : List Code) (trace : List Event) (last : State) :
    async_early_completed input programs trace last =
      ∃ st, early_execution (adadvance input) (adinitial programs) trace st ∧
        last = ⟨logical st.d, st.d.dcodes⟩ ∧ finished last ∧
        ∀ tid, tid < st.d.dcodes.length → st.flights tid = [] := rfl

example (g : Geometry) (L : Layout) (input : Nat → Nat) (c : Code) (trace : List Event)
    (last : State) :
    early_device_completed g L input c trace last =
      ∃ st, early_execution (ndadvance g L input) (ndinitial g c) trace st ∧
        last = ⟨logical st.d, st.d.dcodes⟩ ∧ finished last ∧
        ∀ tid, tid < st.d.dcodes.length → st.flights tid = [] := rfl

example (g : Geometry) (L : Layout) (input : Nat → Nat) (c : Code) (trace : List Event)
    (last : State) :
    ptx_early_completed g L input c trace last =
      ∃ st, early_execution (pdadvance g L input) (ndinitial g c) trace st ∧
        last = ⟨logical st.d, st.d.dcodes⟩ ∧ finished last ∧
        ∀ tid, tid < st.d.dcodes.length → st.flights tid = [] := rfl

/-- One warp: under the conditions, every completed execution in which
pending writes become visible at any moment makes the observations of the
reference. -/
theorem early_agreement (c : ParticipationConfig) : Guarantee c early_completed :=
  WarpDRF.early_agreement c

/-- The executions with delayed visibility and those with immediate
visibility are among them. -/
theorem delayed_completed_early {input : Nat → Nat} {programs : List Code}
    {trace : List Event} {last : State} :
    delayed_completed input programs trace last → early_completed input programs trace last :=
  WarpDRF.delayed_completed_early

theorem sso_completed_early {input : Nat → Nat} {programs : List Code}
    {trace : List Event} {last : State} :
    sso_completed input programs trace last → early_completed input programs trace last :=
  WarpDRF.sso_completed_early

/-- Asynchronous copies. -/
theorem async_early_agreement {programs : List Code} {fuel : Nat} {input : Nat → Nat}
    {reference_trace : List Event} {reference_last : AState} :
    arun fuel input programs = some (reference_trace, reference_last) →
      MemDRF reference_trace →
      ∀ {trace : List Event} {last : State},
        async_early_completed input programs trace last →
        same_observations input reference_trace reference_last.base trace last :=
  WarpDRF.async_early_agreement

theorem async_completed_early {input : Nat → Nat} {programs : List Code}
    {trace : List Event} {last : State} :
    async_completed input programs trace last →
      async_early_completed input programs trace last :=
  WarpDRF.async_completed_early

/-- Levels. -/
theorem native_early_guarantee {g : Geometry} {L : Layout} {input : Nat → Nat} {c : Code}
    {reference_trace : List Event} {reference_last : AState} :
    native_completed g L input c reference_trace reference_last →
      MemDRF reference_trace →
      ∀ {trace : List Event} {last : State},
        early_device_completed g L input c trace last →
        same_observations input reference_trace reference_last.base trace last :=
  WarpDRF.native_early_guarantee

theorem device_completed_early {g : Geometry} {L : Layout} {input : Nat → Nat} {c : Code}
    {trace : List Event} {last : State} :
    device_completed g L input c trace last →
      early_device_completed g L input c trace last :=
  WarpDRF.device_completed_early

/-- The barrier of PTX. -/
theorem ptx_early_strict {g : Geometry} {L : Layout} {c : Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : AState} :
    arun fuel input (g.launch c) = some (reference_trace, reference_last) →
      MemDRF reference_trace → barriers_whole g reference_trace →
      ∀ {trace : List Event} {last : ADState},
        early_execution (pdadvance g L input) (ndinitial g c) trace last →
        early_execution (ndadvance g L input) (ndinitial g c) trace last :=
  WarpDRF.ptx_early_strict

theorem ptx_completed_early {g : Geometry} {L : Layout} {input : Nat → Nat} {c : Code}
    {trace : List Event} {last : State} :
    ptx_completed g L input c trace last → ptx_early_completed g L input c trace last :=
  WarpDRF.ptx_completed_early

theorem ptx_early_guarantee {g : Geometry} {L : Layout} {c : Code} {fuel : Nat}
    {input : Nat → Nat} {reference_trace : List Event} {reference_last : AState} :
    arun fuel input (g.launch c) = some (reference_trace, reference_last) →
      MemDRF reference_trace → barriers_whole g reference_trace →
      ∀ {trace : List Event} {last : State}, ptx_early_completed g L input c trace last →
        same_observations input reference_trace reference_last.base trace last :=
  WarpDRF.ptx_early_guarantee

end WarpDRF.Statements
