import WarpDRF.Delayed
import WarpDRF.Check

/-
Asynchronous copies (`cp.async`), which the Rocq development does not have.

`Issue dst src` starts a copy of cell `src` to cell `dst`
(`cp.async`). `Commit` closes the group of the copies its thread has issued
since its last `Commit` (`cp.async.commit_group`), and `Await n` waits for
the copies of every closed group of its thread but the most recent `n`
(`cp.async.wait_group n`). A copy in flight is an agent of its own: it reads
the source, then writes the destination, at any time between the issue and
the await that waits for it. In a trace the agent's two accesses are memory
events owned by the agent, the issue is a link between the thread and the
agent, and the await a link between the thread and the agents it completes.
(A `Commit` leaves a link of the thread with nobody, which orders nothing.) So
happens-before places a copy after what precedes its issue and before what
follows its await, and nowhere else, and memory DRF of the reference trace,
unchanged, says that an access that conflicts with a copy is ordered before
the issue or after the await. This is the ordering rule of faial-async
(`ordered` in `drf/lib/async_protocol.ml`): a footprint is outstanding from
its issue to the selecting wait.

The reference (`aadvance`) has immediate visibility, and its schedule runs
each copy as soon as it is issued. The target (`adadvance`) keeps delayed
visibility for plain writes: an agent reads through its issuer's view; its
write is pending and visible to no thread until the await hands it to the
issuer, and to the other threads only when the issuer then takes part in a
primitive that orders memory. A thread that ends with a copy outstanding
has not completed, and a second copy to a destination whose copy is still
outstanding does not start: such kernels have no reference run.
-/

namespace WarpDRF

open NExp Mode Code

/-- How far a copy has got. -/
inductive Phase where
  | issued
  | fetched (value : Nat)
  | landed
  deriving DecidableEq, Repr

/-- A copy in flight. A thread has at most one per destination. `group` is
`none` while the copy's group is open, and then the number of groups that
its thread has closed after the copy's own. -/
structure Flight where
  dst : Nat
  src : Nat
  phase : Phase
  group : Option Nat
  deriving DecidableEq, Repr

/-- The actor of the copy that thread `tid` issued to cell `dst`, in a warp
of `n` threads: a number that no thread and no other copy in flight has. -/
def agent (n tid dst : Nat) : Nat := n + tid + n * dst

def find_flight (dst : Nat) (fs : List Flight) : Option Flight :=
  fs.find? (fun f => f.dst == dst)

def set_phase (dst : Nat) (p : Phase) (fs : List Flight) : List Flight :=
  fs.map (fun f => if f.dst = dst then { f with phase := p } else f)

def set_flights (tid : Nat) (fs : List Flight) (flights : Nat → List Flight) :
    Nat → List Flight :=
  fun u => if u = tid then fs else flights u

/-- `Commit` closes the open group: its copies are now of the most recent
group, and every closed group is one group older. -/
def commit_flight (f : Flight) : Flight :=
  { f with group := match f.group with
                    | none => some 0
                    | some k => some (k + 1) }

/-- Is the copy one that `Await n` waits for: of a closed group that is not
among the most recent `n`? -/
def awaited (n : Nat) (f : Flight) : Bool :=
  match f.group with
  | some k => decide (n ≤ k)
  | none => false

inductive AsyncOp where
  | issue (dst src : NExp)
  | commit
  | await (n : Nat)

/-- The asynchronous statement a thread is at, if any. -/
def at_async : Code → Option AsyncOp
  | Issue dst src => some (AsyncOp.issue dst src)
  | Commit => some AsyncOp.commit
  | Await n => some (AsyncOp.await n)
  | Code.Seq first _ => at_async first
  | Iter _ rest _ => at_async rest
  | _ => none

/-- The code after that statement. -/
def pass_async : Code → Code
  | Issue _ _ => Skip
  | Commit => Skip
  | Await _ => Skip
  | Code.Seq first rest => Code.Seq (pass_async first) rest
  | Iter k rest body => Iter k (pass_async rest) body
  | c => c

/-- The step of a thread at an asynchronous statement: the actors of its
link and the thread's copies after it. An issue adds a copy to the open
group; it is not enabled while the thread has a copy to the same
destination. A commit closes the open group. An await is enabled once every
copy it waits for has landed, and completes them. -/
def async_step (n tid : Nat) (op : AsyncOp) (fs : List Flight) :
    Option (List Nat × List Flight) :=
  match op with
  | AsyncOp.issue dst src =>
      match n_step tid dst, n_step tid src with
      | some d, some s =>
          if fs.any (fun f => f.dst == d) then none
          else some ([tid, agent n tid d], fs ++ [⟨d, s, Phase.issued, none⟩])
      | _, _ => none
  | AsyncOp.commit => some ([tid], fs.map commit_flight)
  | AsyncOp.await k =>
      if (fs.filter (awaited k)).all (fun f => f.phase == Phase.landed) then
        some (tid :: (fs.filter (awaited k)).map (fun f => agent n tid f.dst),
          fs.filter (fun f => !awaited k f))
      else none

/-- One step of a copy, on memory `m`: its access and its next phase. The
first step reads the source, the second (`land`) writes the destination. -/
def copy_move (input : Nat → Nat) (m : Mem) (owner dst : Nat) (land : Bool) (fl : Flight) :
    Option (Observation × Phase) :=
  match land, fl.phase with
  | false, Phase.issued =>
      some (⟨av_read owner fl.src, load input m fl.src⟩, Phase.fetched (load input m fl.src))
  | true, Phase.fetched v => some (⟨av_write owner dst, v⟩, Phase.landed)
  | _, _ => none

/-- One step of the copy to `dst`: its access, and the thread's copies after
it. -/
def copy_step (input : Nat → Nat) (m : Mem) (owner dst : Nat) (land : Bool)
    (fs : List Flight) : Option (Observation × List Flight) :=
  match find_flight dst fs with
  | some fl =>
      match copy_move input m owner dst land fl with
      | some (o, p) => some (o, set_phase dst p fs)
      | none => none
  | none => none

/-- A step of a thread, the release of an instance, or a step of the copy
that thread `tid` issued to `dst`. -/
inductive AAction where
  | Thread (tid : Nat)
  | Release (i : Instance)
  | Copy (tid dst : Nat) (land : Bool)
  deriving DecidableEq, Repr

/-- The steps of every copy in flight. -/
def copy_actions (n : Nat) (flights : Nat → List Flight) : List AAction :=
  (List.range n).flatMap (fun tid =>
    (flights tid).flatMap (fun f => [AAction.Copy tid f.dst false, AAction.Copy tid f.dst true]))

def no_flights (n : Nat) (flights : Nat → List Flight) : Bool :=
  (List.range n).all (fun tid => (flights tid).isEmpty)

/-! The reference: memory with immediate visibility. -/

structure AState where
  base : State
  flights : Nat → List Flight

def ainitial (programs : List Code) : AState := ⟨initial programs, fun _ => []⟩

def aadvance (input : Nat → Nat) (a : AAction) (st : AState) :
    Option (Option Event × AState) :=
  match a with
  | AAction.Thread tid =>
      match st.base.threads[tid]? with
      | some c =>
          match at_async c with
          | some op =>
              match async_step st.base.threads.length tid op (st.flights tid) with
              | some (actors, fs') =>
                  some (some (Event.Link actors),
                    ⟨⟨st.base.memory, replace_thread tid (pass_async c) st.base.threads⟩,
                      set_flights tid fs' st.flights⟩)
              | none => none
          | none =>
              match advance input (Action.Thread tid) st.base with
              | some (e, base') => some (e, ⟨base', st.flights⟩)
              | none => none
      | none => none
  | AAction.Release i =>
      match advance input (Action.Release i) st.base with
      | some (e, base') => some (e, ⟨base', st.flights⟩)
      | none => none
  | AAction.Copy tid dst land =>
      if tid < st.base.threads.length then
        match copy_step input st.base.memory (agent st.base.threads.length tid dst) dst land
            (st.flights tid) with
        | some (o, fs') =>
            some (some (Event.Memory o),
              ⟨⟨effect (some o) st.base.memory, st.base.threads⟩,
                set_flights tid fs' st.flights⟩)
        | none => none
      else none

inductive aexecution (input : Nat → Nat) : AState → List Event → AState → Prop where
  | aexecution_refl : ∀ s, aexecution input s [] s
  | aexecution_step : ∀ a s e s' trace last,
      aadvance input a s = some (e, s') →
      aexecution input s' trace last →
      aexecution input s (emit_event e trace) last

/-- Done: every thread has finished and no copy is outstanding. -/
def afinished (st : AState) : Prop :=
  finished st.base ∧ ∀ tid, tid < st.base.threads.length → st.flights tid = []

def afinishedb (st : AState) : Bool :=
  finishedb st.base && no_flights st.base.threads.length st.flights

theorem no_flights_spec {n : Nat} {flights : Nat → List Flight} :
    no_flights n flights = true ↔ ∀ tid, tid < n → flights tid = [] := by
  simp [no_flights, List.all_eq_true]

theorem afinishedb_spec {st : AState} : afinishedb st = true ↔ afinished st := by
  simp [afinishedb, afinished, finishedb_spec, no_flights_spec]

/-- The reference schedule runs a copy as soon as it is issued. -/
def anext (input : Nat → Nat) (st : AState) : Option AAction :=
  (copy_actions st.base.threads.length st.flights ++
    (List.range st.base.threads.length).map AAction.Thread ++
    (waiting_instances st.base.threads).map AAction.Release).find?
    (fun a => (aadvance input a st).isSome)

def aevaluate : Nat → (Nat → Nat) → AState → Option (List Event × AState)
  | 0, _, _ => none
  | fuel + 1, input, st =>
      if afinishedb st then some ([], st) else
      match anext input st with
      | some a =>
          match aadvance input a st with
          | some (e, st') =>
              match aevaluate fuel input st' with
              | some (trace, last) => some (emit_event e trace, last)
              | none => none
          | none => none
      | none => none

theorem aevaluate_sound : ∀ (fuel : Nat) {input : Nat → Nat} {st : AState}
    {trace : List Event} {last : AState},
    aevaluate fuel input st = some (trace, last) →
    aexecution input st trace last ∧ afinished last := by
  intro fuel
  induction fuel with
  | zero => intro input st trace last h; simp [aevaluate] at h
  | succ fuel ih =>
      intro input st trace last hrun
      simp only [aevaluate] at hrun
      by_cases hdone : afinishedb st = true
      · rw [if_pos hdone] at hrun
        simp only [Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        exact ⟨aexecution.aexecution_refl _, afinishedb_spec.mp hdone⟩
      · rw [if_neg hdone] at hrun
        cases hn : anext input st with
        | none => simp [hn] at hrun
        | some a =>
            cases hstep : aadvance input a st with
            | none => simp [hn, hstep] at hrun
            | some r =>
                obtain ⟨e, st'⟩ := r
                cases hrest : aevaluate fuel input st' with
                | none => simp [hn, hstep, hrest] at hrun
                | some r' =>
                    obtain ⟨events, final⟩ := r'
                    simp only [hn, hstep, hrest, Option.some.injEq, Prod.mk.injEq] at hrun
                    obtain ⟨rfl, rfl⟩ := hrun
                    obtain ⟨hexec, hfin⟩ := ih hrest
                    exact ⟨aexecution.aexecution_step a st e st' events _ hstep hexec, hfin⟩

/-- The reference run of a kernel with asynchronous copies. -/
def arun (fuel : Nat) (input : Nat → Nat) (programs : List Code) :
    Option (List Event × AState) :=
  if programs.all (fun c => static c && nodup_sites (sites c)) then
    aevaluate fuel input (ainitial programs)
  else none

theorem arun_sound {fuel : Nat} {input : Nat → Nat} {programs : List Code}
    {trace : List Event} {last : AState}
    (hrun : arun fuel input programs = some (trace, last)) :
    well_sited programs ∧ aexecution input (ainitial programs) trace last ∧
      afinished last := by
  unfold arun at hrun
  by_cases hsites : programs.all (fun c => static c && nodup_sites (sites c)) = true
  · rw [if_pos hsites] at hrun
    refine ⟨?_, aevaluate_sound fuel hrun⟩
    intro c hin
    have := List.all_eq_true.mp hsites c hin
    simp only [Bool.and_eq_true] at this
    exact ⟨this.1, (nodup_sites_spec _).mp this.2⟩
  · rw [if_neg hsites] at hrun
    cases hrun

/-! The target: delayed visibility, and copies that complete at any time. -/

structure ADState where
  d : DState
  flights : Nat → List Flight

def adinitial (programs : List Code) : ADState := ⟨dinitial programs, fun _ => []⟩

/-- An await hands the pending writes of the completed copies to the
thread. -/
def adopt_one (tid : Nat) (actors : List Nat) (w : PendingWrite) : PendingWrite :=
  if actors.contains w.owner then { w with owner := tid } else w

def adopt (tid : Nat) (actors : List Nat) (pending : List PendingWrite) :
    List PendingWrite :=
  pending.map (adopt_one tid actors)

def adadvance (input : Nat → Nat) (a : AAction) (st : ADState) :
    Option (Option Event × ADState) :=
  match a with
  | AAction.Thread tid =>
      match st.d.dcodes[tid]? with
      | some c =>
          match at_async c with
          | some op =>
              match async_step st.d.dcodes.length tid op (st.flights tid) with
              | some (actors, fs') =>
                  some (some (Event.Link actors),
                    ⟨⟨replace_thread tid (pass_async c) st.d.dcodes, st.d.committed,
                        adopt tid actors st.d.pending⟩,
                      set_flights tid fs' st.flights⟩)
              | none => none
          | none =>
              match dadvance input (Action.Thread tid) st.d with
              | some (e, d') => some (e, ⟨d', st.flights⟩)
              | none => none
      | none => none
  | AAction.Release i =>
      match dadvance input (Action.Release i) st.d with
      | some (e, d') => some (e, ⟨d', st.flights⟩)
      | none => none
  | AAction.Copy tid dst land =>
      if tid < st.d.dcodes.length then
        match copy_step input (view tid st.d) (agent st.d.dcodes.length tid dst) dst land
            (st.flights tid) with
        | some (o, fs') =>
            some (some (Event.Memory o),
              ⟨⟨st.d.dcodes, st.d.committed,
                  buffer (some o) (agent st.d.dcodes.length tid dst) st.d.pending⟩,
                set_flights tid fs' st.flights⟩)
        | none => none
      else none

inductive adexecution (input : Nat → Nat) : ADState → List Event → ADState → Prop where
  | adexecution_refl : ∀ s, adexecution input s [] s
  | adexecution_step : ∀ a s e s' trace last,
      adadvance input a s = some (e, s') →
      adexecution input s' trace last →
      adexecution input s (emit_event e trace) last

/-- A completed run of the target; the observed final memory has every
write published. -/
def async_completed (input : Nat → Nat) (programs : List Code) (trace : List Event)
    (last : State) : Prop :=
  ∃ st, adexecution input (adinitial programs) trace st ∧
    last = ⟨logical st.d, st.d.dcodes⟩ ∧ finished last ∧
    ∀ tid, tid < st.d.dcodes.length → st.flights tid = []

def adfinishedb (st : ADState) : Bool :=
  finishedb ⟨Mem.empty, st.d.dcodes⟩ && no_flights st.d.dcodes.length st.flights

/-- A schedule for the target: copies as early as possible, or (`late`) only
when no thread and no release can move. -/
def adnext (late : Bool) (input : Nat → Nat) (st : ADState) : Option AAction :=
  (if late then
      (List.range st.d.dcodes.length).map AAction.Thread ++
        (waiting_instances st.d.dcodes).map AAction.Release ++
        copy_actions st.d.dcodes.length st.flights
    else
      copy_actions st.d.dcodes.length st.flights ++
        (List.range st.d.dcodes.length).map AAction.Thread ++
        (waiting_instances st.d.dcodes).map AAction.Release).find?
    (fun a => (adadvance input a st).isSome)

def adevaluate (late : Bool) : Nat → (Nat → Nat) → ADState → Option (List Event × ADState)
  | 0, _, _ => none
  | fuel + 1, input, st =>
      if adfinishedb st then some ([], st) else
      match adnext late input st with
      | some a =>
          match adadvance input a st with
          | some (e, st') =>
              match adevaluate late fuel input st' with
              | some (trace, last) => some (emit_event e trace, last)
              | none => none
          | none => none
      | none => none

theorem adevaluate_sound (late : Bool) : ∀ (fuel : Nat) {input : Nat → Nat} {st : ADState}
    {trace : List Event} {last : ADState},
    adevaluate late fuel input st = some (trace, last) →
    adexecution input st trace last ∧ adfinishedb last = true := by
  intro fuel
  induction fuel with
  | zero => intro input st trace last h; simp [adevaluate] at h
  | succ fuel ih =>
      intro input st trace last hrun
      simp only [adevaluate] at hrun
      by_cases hdone : adfinishedb st = true
      · rw [if_pos hdone] at hrun
        simp only [Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        exact ⟨adexecution.adexecution_refl _, hdone⟩
      · rw [if_neg hdone] at hrun
        cases hn : adnext late input st with
        | none => simp [hn] at hrun
        | some a =>
            cases hstep : adadvance input a st with
            | none => simp [hn, hstep] at hrun
            | some r =>
                obtain ⟨e, st'⟩ := r
                cases hrest : adevaluate late fuel input st' with
                | none => simp [hn, hstep, hrest] at hrun
                | some r' =>
                    obtain ⟨events, final⟩ := r'
                    simp only [hn, hstep, hrest, Option.some.injEq, Prod.mk.injEq] at hrun
                    obtain ⟨rfl, rfl⟩ := hrun
                    obtain ⟨hexec, hfin⟩ := ih hrest
                    exact ⟨adexecution.adexecution_step a st e st' events _ hstep hexec, hfin⟩

/-- A run of the target under one of the two schedules. -/
def adrun (late : Bool) (fuel : Nat) (input : Nat → Nat) (programs : List Code) :
    Option (List Event × ADState) :=
  adevaluate late fuel input (adinitial programs)

theorem adrun_completed {late : Bool} {fuel : Nat} {input : Nat → Nat}
    {programs : List Code} {trace : List Event} {last : ADState}
    (hrun : adrun late fuel input programs = some (trace, last)) :
    async_completed input programs trace ⟨logical last.d, last.d.dcodes⟩ := by
  obtain ⟨hexec, hdone⟩ := adevaluate_sound late fuel hrun
  simp only [adfinishedb, Bool.and_eq_true] at hdone
  exact ⟨last, hexec, rfl, finishedb_spec.mp hdone.1, no_flights_spec.mp hdone.2⟩

/-- The guarantee for asynchronous copies: on a kernel whose reference trace
is memory DRF, every completed run of the target has the reference's
observations. -/
def AsyncGuarantee : Prop :=
  ∀ (programs : List Code) (fuel : Nat) (input : Nat → Nat)
    (reference_trace : List Event) (reference_last : AState),
    arun fuel input programs = some (reference_trace, reference_last) →
    MemDRF reference_trace →
    ∀ trace last, async_completed input programs trace last →
    same_observations input reference_trace reference_last.base trace last

end WarpDRF
