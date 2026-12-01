------------------------------------------------------------------------
-- muro-beam v1c. v0 is the tagged parent. v1a lowered GTm, v1b added
-- processes, and this book adds the adequacy side conditions.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module MuroBeam where

open import MuroBeam.Grade public
open import MuroBeam.Heap public
open import MuroBeam.Process public
open import MuroBeam.Collect public
-- Unique defines the same `true≢false` as Collect. Export Collect's.
open import MuroBeam.Unique public hiding (true≢false)
open import MuroBeam.Source public
open import MuroBeam.Lower public
open import MuroBeam.Adequacy public
-- Budget re-exports `Checked`. The umbrella already has it from Source.
-- `Focus` is Unique's reference-list witness. Budget's control
-- invariant keeps that name inside `MuroBeam.Budget`.
open import MuroBeam.Budget public hiding
  (term; ok; Focus; just-inj; true≢false)
open import MuroBeam.Ref public
-- Boundary re-exports the names above. Hide the copies so the
-- umbrella keeps a single binding for each v1a theorem.
open import MuroBeam.Boundary public hiding (
    grade0; grade1; gradeω
  ; Kept; iv-kept; isG1; isZeroGrade
  ; kind; Kind; Kmove; Kcopy
  ; spend; spend-finite; spend-ω; spend-iv; Spent; spent
  ; Val; nat; suc↑; clo; Ref; Ordered; checked; spendRef
  ; Sys; alloc; deref; send; anyG1; reuse-ordered; grade0-not-dereferenced
  ; Step; Reach; collect; collect-safe; collect-frees-zero; residual-inv-step
  ; WF; grade1-unique; send-g1-moves
  ; Checked; term
  ; lower; Step*; lower-safe; lower-g0-never-deref
  )
open import MuroBeam.Example public
-- `go` is Collect's traversal. `done`, `send`, and `recv` are the v0
-- machine. The process constructors stay on `MuroBeam.PSyntax`.
open import MuroBeam.PSyntax public hiding (go; done; send; recv; hasTag)
open import MuroBeam.PRun public hiding (hasTag; Split; ⊥; ⊥-elim)
open import MuroBeam.PTm public
open import MuroBeam.Stray public
open import MuroBeam.PWf public using
  ( lowerP-safe; spawn-preserves-grade1; pstep-wf; psteps
  ; reply-hasG1; reply-g1-count )
open import MuroBeam.PExample public hiding (take)
-- The trace comparison. Not opened: the names stay off the v1c API.
-- Cex holds the one closed counterexample. Example re-exports `cex`.
import MuroBeam.Cex
import MuroBeam.Event
import MuroBeam.Emit
import MuroBeam.Death
import MuroBeam.Sched
import MuroBeam.SchedThm
import MuroBeam.Conform
-- Shared event printer used by Conform and RunImage.
import MuroBeam.Show
-- B1d closed pins on the data images (echo, run, drive) and `badFields`.
import MuroBeam.DataPins
-- Image loading is Agda-side. Not opened: the names stay off the v1c API.
import MuroBeam.Image
import MuroBeam.Parse
import MuroBeam.Load
import MuroBeam.RunImage
-- B4a host console and B4b host input: `inputP` and `input-vals`,
-- `lowerIn` / `lowerIO`, `idle-quiet`, `in-final-wf`, and the closed
-- pins on the `out-*.mbi` and `in-*.mbi` images. B4c: `Quiet`
-- (`psteps-q`), so `Port.console-stays` and `drive-console`, and
-- `Input.inputP-checks`. B4d: `Roots` (`drive-bare`), so
-- `Port.boot-bare` and `Port.drive-console-roots`. B4e: `Halt`
-- (`drive-halt-flights`) and `Port.drive-boot-flights`. `Seal` is the
-- empty-ether fact, `Wake` the deliver case, `Flight` the other
-- wrappers, `Ev` eval, `Done` the `k-done` case. `Keep` is the two
-- readings that stay false (`done-keeps`, `halt-keeps`).
import MuroBeam.Input
import MuroBeam.Quiet
import MuroBeam.Roots
import MuroBeam.Seal
import MuroBeam.Wake
import MuroBeam.Flight
import MuroBeam.Ev
import MuroBeam.Done
import MuroBeam.Halt
import MuroBeam.Keep
import MuroBeam.Port
import MuroBeam.IoPins
import MuroBeam.InPins
import MuroBeam.BTm
