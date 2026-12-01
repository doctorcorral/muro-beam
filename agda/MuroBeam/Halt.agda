------------------------------------------------------------------------
-- B4e. A halted `drive` from a rested, aimed start has no flights left.
--
-- `drive-rest` says `drive` keeps `Rested` and `Aimed`. The only step
-- that becomes `pstDone` is `k-done`, and `MuroBeam.Done` shows the
-- ether that step closes is empty. `drive-halt-flights` puts the two
-- together: `halted` means `allDone`, and `Rested` plus `allDone` is
-- an empty flight list. `collect` does not touch control.
--
-- Fuel, deadlock, and stuck are not claimed. `MuroBeam.Keep` is the
-- two false readings: `done1` keeps the ether, and a system that is
-- already all `pstDone` with a flight still in the ether halts at once.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module MuroBeam.Halt where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Nat.Base using (zero; suc)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using
  (_≡_; refl; sym; trans; cong; subst)

open import MuroBeam.Emit using (ran)
open import MuroBeam.Lib using (⊥; ⊥-elim)
open import MuroBeam.PRun using (deliver1)
open import MuroBeam.Process using (Sys; sys; procs; Proc; state; ready; waiting)
  renaming (done to pstDone)
open import MuroBeam.Sched using
  ( K; k-deliver; k-seq; k-bind; k-spawn; k-emit; k-await; k-arm
  ; k-flush; k-npeek; k-ndemon; k-recv; k-done; k-eval
  ; spine; firstHit; emitK; hit
  ; drive; Drove; drv; final; oc; addEvs; drive-next
  ; next-halt; next-step; next-meet; next-block
  ; drive-halt-true; popK; settle; allDone
  ; Outcome; halted; deadlock; stuck; outOfFuel
  ; plain; plain-halted; procs-done-holds
  ; deliver-ran; eval-ran; spawn-ran; emit-ran; recv-ran; done-ran
  ; await-ran; arm-ran; flush-ran; npeek-ran; ndemon-ran; seq-ran; bind-ran )
open import MuroBeam.Seal using
  ( flightsProc; flightsPs; AimedPs; Aimed; Rest; rest-ready; rest-waiting
  ; rest-idle; rest-done; Rested; rnil; rcons )
open import MuroBeam.Flight using
  ( spawn-both; emit-both; recv-both; await-both; arm-both; flush-both
  ; npeek-both; ndemon-both; seq-both; bind-both; collect-both )
open import MuroBeam.Wake using (deliverR; deliverA)
open import MuroBeam.Ev using (eval-both)
open import MuroBeam.Done using (done-both)

both : Sys → Set
both u = Rested (procs u) × Aimed u

deliver-both : ∀ h ps i t →
               deliver1 (sys h ps) i ≡ just t →
               Rested ps → AimedPs (length ps) ps →
               Rested (procs t) × Aimed t
deliver-both h ps i t eq r a =
  deliverR h ps i t eq r a , deliverA h ps i t eq r a

step-both : ∀ {h ps i t es} (k : K) →
            Rested ps → AimedPs (length ps) ps →
            (ek : emitK (sys h ps) i k ≡ just (ran t es)) →
            firstHit (sys h ps) i spine ≡ just (hit k (ran t es) ek) →
            Rested (procs t) × Aimed t
step-both {h} {ps} {i} {t} {es} k-deliver r a ek _ =
  deliver-both h ps i t (deliver-ran {h} {ps} {i} {t} {es} ek) r a
step-both {h} {ps} {i} {t} {es} k-seq r a ek _ =
  seq-both h ps i t (seq-ran {h} {ps} {i} {t} {es} ek) r a
step-both {h} {ps} {i} {t} {es} k-bind r a ek _ =
  bind-both h ps i t (bind-ran {h} {ps} {i} {t} {es} ek) r a
step-both {h} {ps} {i} {t} {es} k-spawn r a ek _ =
  spawn-both h ps i t (spawn-ran {h} {ps} {i} {t} {es} ek) r a
step-both {h} {ps} {i} {t} {es} k-emit r a ek _ =
  emit-both h ps i t (emit-ran {h} {ps} {i} {t} {es} ek) r a
step-both {h} {ps} {i} {t} {es} k-await r a ek _ =
  await-both h ps i t (await-ran {h} {ps} {i} {t} {es} ek) r a
step-both {h} {ps} {i} {t} {es} k-arm r a ek _ =
  arm-both h ps i t (arm-ran {h} {ps} {i} {t} {es} ek) r a
step-both {h} {ps} {i} {t} {es} k-flush r a ek _ =
  flush-both h ps i t (flush-ran {h} {ps} {i} {t} {es} ek) r a
step-both {h} {ps} {i} {t} {es} k-npeek r a ek _ =
  npeek-both h ps i t (npeek-ran {h} {ps} {i} {t} {es} ek) r a
step-both {h} {ps} {i} {t} {es} k-ndemon r a ek _ =
  ndemon-both h ps i t (ndemon-ran {h} {ps} {i} {t} {es} ek) r a
step-both {h} {ps} {i} {t} {es} k-recv r a ek _ =
  recv-both h ps i t (recv-ran {h} {ps} {i} {t} {es} ek) r a
step-both {h} {ps} {i} {t} {es} k-done r a ek fh =
  done-both h ps i t es ek fh (done-ran {h} {ps} {i} {t} {es} ek) r a
step-both {h} {ps} {i} {t} {es} k-eval r a ek _ =
  eval-both h ps i t (eval-ran {h} {ps} {i} {t} {es} ek) r a

add-final : ∀ es d → final (addEvs es d) ≡ final d
add-final es (drv _ _ _ _ _) = refl

drive-rest : ∀ n c ms v s → Rested (procs s) → Aimed s →
             both (final (proj₁ (drive n c ms v s)))
drive-rest zero c ms v s r a = r , a
drive-rest (suc n) c ms v s r a with drive-next c ms v s
... | next-halt ad =
  subst (λ d → both (final d))
    (sym (cong proj₁ (drive-halt-true n c ms v s ad)))
    (collect-both s r a)
... | next-step i k t es ek fh ms1 v1 tie =
  let step = step-both k r a ek fh in
  subst (λ d → both (final d)) (sym (tie n))
    (subst (λ u → both u)
       (sym (add-final (es ++ proj₂ (settle t (popK i k) ms))
              (proj₁ (drive n (suc i) ms1 v1 t))))
       (drive-rest n (suc i) ms1 v1 t (proj₁ step) (proj₂ step)))
... | next-meet ms1 extra tie =
  subst (λ d → both (final d)) (sym (tie n))
    (subst (λ u → both u)
       (sym (add-final extra (proj₁ (drive n c ms1 v s))))
       (drive-rest n c ms1 v s r a))
... | next-block same _ =
  subst (λ u → both u) (sym (same n)) (r , a)

------------------------------------------------------------------------
-- `allDone` and `Rested`: every process is `idle` or `pr (go done … [])`.
------------------------------------------------------------------------

ready≢done : ready ≡ pstDone → ⊥
ready≢done ()

waiting≢done : waiting ≡ pstDone → ⊥
waiting≢done ()

false≢true : false ≡ true → ⊥
false≢true ()

gone : ∀ p → Rest p → state p ≡ pstDone → flightsProc p ≡ []
gone p (rest-ready eq) st = ⊥-elim (ready≢done (trans (sym eq) st))
gone p (rest-waiting eq) st = ⊥-elim (waiting≢done (trans (sym eq) st))
gone p (rest-idle _ ci) _ rewrite ci = refl
gone p (rest-done _ cc) _ rewrite cc = refl

rested-clear : ∀ ps → Rested ps → allDone ps ≡ true → flightsPs ps ≡ []
rested-clear [] rnil _ = refl
rested-clear (p ∷ ps) (rcons rp rs) ad with state p in st
... | ready = ⊥-elim (false≢true ad)
... | waiting = ⊥-elim (false≢true ad)
... | pstDone rewrite gone p rp st = rested-clear ps rs ad

halt-clear : ∀ {t} (o : Outcome t) → plain o ≡ plain-halted →
             Rested (procs t) → flightsPs (procs t) ≡ []
halt-clear {t} (halted pre eq col) _ r =
  rested-clear (procs t) r (procs-done-holds (halted pre eq col))
halt-clear (deadlock _) ()
halt-clear (stuck _ _) ()
halt-clear outOfFuel ()

drive-halt-flights : ∀ n c ms v s →
                     Rested (procs s) → Aimed s →
                     plain (oc (proj₁ (drive n c ms v s))) ≡ plain-halted →
                     flightsPs (procs (final (proj₁ (drive n c ms v s)))) ≡ []
drive-halt-flights n c ms v s r a ph =
  halt-clear (oc (proj₁ (drive n c ms v s))) ph
    (proj₁ (drive-rest n c ms v s r a))
