------------------------------------------------------------------------
-- Two readings B4e does not claim.
--
-- `done-keeps`: `done1` leaves the ether where it was, so one `PStep`
-- from a rested process can end `pstDone` still holding a flight.
-- `halt-keeps`: a system that is already all `pstDone`, with a flight
-- still in the ether, halts at once. `allDone` is checked before
-- `k-deliver`, so `drive` does not deliver that flight.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module MuroBeam.Keep where

open import Data.List.Base using ([] ; _∷_)
open import Data.Nat.Base using (zero; suc; z≤n; s≤s)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Muro.Grade using (pt; inf)
open import MuroBeam.Grade using (selfKept)
open import MuroBeam.Heap using (ref)
open import MuroBeam.PSyntax using (done; flight; go)
open import MuroBeam.Lib using (lookup)
open import MuroBeam.PRun using (done1; doneStep; PStep; p-done)
open import MuroBeam.Process using (sys; procs; proc; ready; pr)
  renaming (done to pstDone)
open import MuroBeam.Sched using (drive; final; oc; plain; plain-halted)
open import MuroBeam.Seal using
  ( Rested; rnil; rcons; rest-ready; Aimed; acons; anil; fcons; fnil
  ; flightsPs )

rKeep = ref zero (pt inf) (pt inf) (selfKept (pt inf))

keepCtl = pr (go {zero} done [] (flight zero rKeep ∷ []) [] [])

keepP = proc zero ready [] [] keepCtl

keepSys = sys [] (keepP ∷ [])

keptP = proc zero pstDone [] [] keepCtl

keptSys = sys [] (keptP ∷ [])

look : lookup (procs keepSys) zero ≡ just keepP
look = refl

closed : doneStep [] (procs keepSys) zero keepP keepCtl ≡ just keptSys
closed = refl

-- The index stays `zero` in the rewrite. A bare `refl` on `done1`
-- left that index as a meta (`lookup … _i_`).
done-keeps : done1 keepSys zero ≡ just keptSys
done-keeps rewrite look = closed

keep-step : PStep keepSys keptSys
keep-step = p-done {i = zero} done-keeps

keep-rested : Rested (procs keepSys)
keep-rested = rcons (rest-ready refl) rnil

keep-aimed : Aimed keepSys
keep-aimed = acons (fcons (s≤s z≤n) fnil) anil

kept-flights : flightsPs (procs keptSys) ≡ flight zero rKeep ∷ []
kept-flights = refl

halt-keeps : flightsPs (procs (final (proj₁ (drive (suc zero) zero [] nothing keptSys))))
             ≡ flight zero rKeep ∷ []
halt-keeps = refl

halt-ran : plain (oc (proj₁ (drive (suc zero) zero [] nothing keptSys))) ≡ plain-halted
halt-ran = refl
