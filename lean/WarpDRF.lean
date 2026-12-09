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

`Levels` is the model in which the levels are in the rules and not in the
labels: every thread runs the kernel as written, a warp primitive waits for
the threads of its warp that may reach it, a barrier of a block or a
cluster waits for the whole block or cluster, and a thread uses global
memory and the shared memory of its own block. It has a reference with
immediate visibility and a device with delayed visibility and asynchronous
copies. Its executions are those of the embedding of `Grid` in which every
such barrier has its whole class and every access is private, so the
guarantees carry over. That rule for barriers is the use a kernel has to
make of them. `Barriers` has the rule of PTX, which waits for the threads
that have not exited and knows a barrier by its number, not by its place
in the kernel. For a kernel whose reference run has no race and has the
whole class at every barrier, the executions under the two rules are the
same, so the guarantee holds for the device with the barrier of PTX;
`BarriersTests` has a kernel without a race in its reference run for which
it does not. `PlaceSteps` holds the lemmas that relabelling commutes with
the steps of a thread, and `LevelsTests` the example kernels of `Levels`.

`Early` adds one step to the device: a pending write becomes visible to
every thread, if no older pending write is to its cell. Without the step the
device is the one with delayed visibility, with the step after every write
it is the one with immediate visibility, and the guarantees hold for every
execution in between: for one warp, with asynchronous copies, with levels
and with the barrier of PTX. `Explore` lists every execution of a kernel
whose executions have a bounded number of steps, for statements about a
kernel with a race; `EarlyTests` uses it for a result that occurs with the
step and with neither of the two visibilities.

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
import WarpDRF.PlaceSteps
import WarpDRF.Levels
import WarpDRF.LevelsTests
import WarpDRF.Barriers
import WarpDRF.BarriersTests
import WarpDRF.Early
import WarpDRF.Explore
import WarpDRF.EarlyTests
