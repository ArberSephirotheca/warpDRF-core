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

`./check.sh` builds the library and audits its axioms.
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
