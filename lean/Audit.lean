import Lean
import WarpDRF

/-
Run with `lake env lean Audit.lean` (or `./check.sh`). It fails unless every
declaration of the `WarpDRF` namespace, definitions and theorems alike,
depends only on Lean's three standard axioms. A `sorry` would show up as
`sorryAx` and `native_decide` as `Lean.ofReduceBool`, so both are excluded.
It then prints the axioms of the headline theorems one by one.
-/

open Lean Elab Command

/-- Add to the state every constant `c` depends on; the second set collects
the axioms among them. -/
partial def collectDeps (env : Environment) (c : Name) : StateM (NameSet × NameSet) Unit := do
  let (visited, _) ← get
  if visited.contains c then return
  modify fun (v, a) => (v.insert c, a)
  match env.find? c with
  | some (.axiomInfo _) => modify fun (v, a) => (v, a.insert c)
  | some info => info.getUsedConstantsAsSet.forM (collectDeps env)
  | none => pure ()

elab "#audit_axioms" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut state : NameSet × NameSet := ({}, {})
  let mut declarations := 0
  let mut theorems := 0
  for (name, info) in env.constants.toList do
    if (`WarpDRF).isPrefixOf name then
      declarations := declarations + 1
      if info matches .thmInfo _ then theorems := theorems + 1
      state := (collectDeps env name |>.run state).2
  let axioms := state.2.toList
  let extra := axioms.filter (fun a => !allowed.contains a)
  logInfo m!"WarpDRF: {declarations} declarations ({theorems} theorems) depend on the axioms {axioms}"
  unless extra.isEmpty do
    throwError "axioms outside the standard three: {extra}"

#audit_axioms

#print axioms WarpDRF.sso_agreement
#print axioms WarpDRF.delayed_agreement
#print axioms WarpDRF.warpdrf_fails_under_spec
#print axioms WarpDRF.instance_released_once
#print axioms WarpDRF.well_sited_groups_unique
#print axioms WarpDRF.reference_groups_unique
#print axioms WarpDRF.reference_structured_partial
#print axioms WarpDRF.target_memory_drf
#print axioms WarpDRF.async_immediate_agreement
#print axioms WarpDRF.async_agreement
#print axioms WarpDRF.scoped_groups_class
#print axioms WarpDRF.launch_drf_within
#print axioms WarpDRF.grid_drf_within_block
#print axioms WarpDRF.grid_agreement
#print axioms WarpDRF.grid_delayed_agreement
#print axioms WarpDRF.grid_async_agreement
#print axioms WarpDRF.phase_drf
#print axioms WarpDRF.footprint_agreement
#print axioms WarpDRF.async_phase_drf
#print axioms WarpDRF.async_footprint_agreement
#print axioms WarpDRF.native_iff_embedding
#print axioms WarpDRF.device_iff_embedding
#print axioms WarpDRF.native_guarantee
#print axioms WarpDRF.native_immediate_agreement
#print axioms WarpDRF.launch_native_agreement
#print axioms WarpDRF.reference_native
#print axioms WarpDRF.partial_barrier_stuck
#print axioms WarpDRF.foreign_access_stuck
#print axioms WarpDRF.strict_ptx
#print axioms WarpDRF.strict_device_ptx
#print axioms WarpDRF.ptx_strict
#print axioms WarpDRF.ptx_device_strict
#print axioms WarpDRF.ptx_guarantee
#print axioms WarpDRF.early_agreement
#print axioms WarpDRF.delayed_completed_early
#print axioms WarpDRF.sso_completed_early
#print axioms WarpDRF.async_early_agreement
#print axioms WarpDRF.async_completed_early
#print axioms WarpDRF.native_early_guarantee
#print axioms WarpDRF.device_completed_early
#print axioms WarpDRF.ptx_early_strict
#print axioms WarpDRF.ptx_completed_early
#print axioms WarpDRF.ptx_early_guarantee
