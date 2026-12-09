/-
The warp development of `src/Warp`, in Lean 4 with no dependency outside
core. Each file translates the Rocq file of the same name and keeps the
names of its definitions and lemmas; types are capitalised (`code` is
`Code`). `Base` restates what `src/Warp` takes from Faial's base libraries.
`Check` holds the computable checks that the examples evaluate in the
kernel, where the Rocq proofs use `vm_compute`.

The `Async` files have no Rocq counterpart. `Async` adds asynchronous copies
to the model, `AsyncCommute` proves that their reference agrees under any
schedule, `AsyncAgree` that the target with delayed visibility agrees with
it, and `AsyncTests` holds the example kernels.

`Scopes` and `Grid` have no Rocq counterpart either. The model has one
program per thread, and a group is whoever arrives at an instance, so a
launch on several warps, blocks and clusters is the same model with other
programs: `Scopes` gives each thread the kernel with every collective
labelled for the thread's class, and proves that a group stays in its class
and that classes no collective joins are never ordered. `Grid` is the
instance for a grid of blocks with warp primitives, block barriers, cluster
barriers and one copy of a shared array per block; the guarantees of
`Agree`, `Delayed` and `AsyncAgree` apply to it as they are. `Phases`
proves that footprints per phase that meet Condition 1, with complete
participation, give the memory DRF the guarantees ask for. `AsyncPhases`
proves the same for a trace with copies, where a copy is declared in the
footprints of its thread from its issue to its wait and the thread keeps
away from it in between. `GridTests` holds the example kernels.

`Statements.lean`, next to this file, restates the headline theorems in full
and proves each by the theorem it names. `./check.sh` builds the library,
audits its axioms, compiles `Statements.lean` and runs `checks.py`; CI runs
the same command.
-/
import WarpDRF.Base
import WarpDRF.Store
import WarpDRF.Code
import WarpDRF.Model
import WarpDRF.Order
import WarpDRF.Commute
import WarpDRF.Agree
import WarpDRF.Delayed
import WarpDRF.Blocks
import WarpDRF.Check
import WarpDRF.Spec
import WarpDRF.Tests
import WarpDRF.Async
import WarpDRF.AsyncCommute
import WarpDRF.AsyncAgree
import WarpDRF.AsyncTests
import WarpDRF.Scopes
import WarpDRF.Grid
import WarpDRF.Phases
import WarpDRF.AsyncPhases
import WarpDRF.GridTests
