------------------------------------------------------------------------
-- `k-done` closes an empty ether. `k-deliver` is the head of `spine`,
-- so a `firstHit` of `k-done` has `deliver1 ≡ nothing`. `MuroBeam.Seal`
-- turns that, plus `Aimed`, into `eth ≡ []`. This module does not
-- build a `setProc` proof: the `wake` inside `deliver1` stays in `Seal`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module MuroBeam.Done where

open import Data.List.Base using (List; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import MuroBeam.Emit using (ran)
open import MuroBeam.Lib using (lookup; ⊥-elim)
open import MuroBeam.PRun using (deliver1; done1)
open import MuroBeam.PSyntax using
  ( done; send; recv; spawn; seq; await; ignore; nignore
  ; awaitT; ignoreT; flushT; ncheckT; ndemonT; go )
open import MuroBeam.Process using
  ( Sys; sys; procs; Proc; ctl; Ctl; idle; ev; rv; pr )
open import MuroBeam.Sched using (spine; firstHit; hit; k-done)
open import MuroBeam.Seal using
  ( AimedPs; Aimed; Rested; closedR; closedA )
open import MuroBeam.Flight using (nope; aimed-at; deliver-lost)

close-ctl : ∀ h ps i p t c →
            lookup ps i ≡ just p →
            ctl p ≡ c →
            deliver1 (sys h ps) i ≡ nothing →
            done1 (sys h ps) i ≡ just t →
            Rested ps → AimedPs (length ps) ps →
            Rested (procs t) × Aimed t
close-ctl h ps i p t idle eqL eqC del eq r a rewrite eqL | eqC =
  ⊥-elim (nope eq)
close-ctl h ps i p t (ev _ _ _) eqL eqC del eq r a rewrite eqL | eqC =
  ⊥-elim (nope eq)
close-ctl h ps i p t (rv _ _ _) eqL eqC del eq r a rewrite eqL | eqC =
  ⊥-elim (nope eq)
close-ctl h ps i p t (pr (go (send _ _ _) _ _ _ _)) eqL eqC del eq r a
  rewrite eqL | eqC = ⊥-elim (nope eq)
close-ctl h ps i p t (pr (go (recv _ _ _) _ _ _ _)) eqL eqC del eq r a
  rewrite eqL | eqC = ⊥-elim (nope eq)
close-ctl h ps i p t (pr (go (spawn _ _ _) _ _ _ _)) eqL eqC del eq r a
  rewrite eqL | eqC = ⊥-elim (nope eq)
close-ctl h ps i p t (pr (go (seq _ _ _) _ _ _ _)) eqL eqC del eq r a
  rewrite eqL | eqC = ⊥-elim (nope eq)
close-ctl h ps i p t (pr (go (await _ _) _ _ _ _)) eqL eqC del eq r a
  rewrite eqL | eqC = ⊥-elim (nope eq)
close-ctl h ps i p t (pr (go (ignore _ _) _ _ _ _)) eqL eqC del eq r a
  rewrite eqL | eqC = ⊥-elim (nope eq)
close-ctl h ps i p t (pr (go (nignore _ _) _ _ _ _)) eqL eqC del eq r a
  rewrite eqL | eqC = ⊥-elim (nope eq)
close-ctl h ps i p t (pr (go (awaitT _ _) _ _ _ _)) eqL eqC del eq r a
  rewrite eqL | eqC = ⊥-elim (nope eq)
close-ctl h ps i p t (pr (go (ignoreT _ _) _ _ _ _)) eqL eqC del eq r a
  rewrite eqL | eqC = ⊥-elim (nope eq)
close-ctl h ps i p t (pr (go (flushT _ _) _ _ _ _)) eqL eqC del eq r a
  rewrite eqL | eqC = ⊥-elim (nope eq)
close-ctl h ps i p t (pr (go (ncheckT _ _) _ _ _ _)) eqL eqC del eq r a
  rewrite eqL | eqC = ⊥-elim (nope eq)
close-ctl h ps i p t (pr (go (ndemonT _ _) _ _ _ _)) eqL eqC del eq r a
  rewrite eqL | eqC = ⊥-elim (nope eq)
close-ctl h ps i p t (pr (go {n} done env eth d dm)) eqL eqC del eq r a =
  closedR h ps i p {n} env eth d dm t del eqL eqC (aimed-at a eqL) eq r a
  , closedA h ps i p {n} env eth d dm t del eqL eqC (aimed-at a eqL) eq r a

close-look : ∀ h ps i t (mp : Maybe Proc) →
             lookup ps i ≡ mp →
             deliver1 (sys h ps) i ≡ nothing →
             done1 (sys h ps) i ≡ just t →
             Rested ps → AimedPs (length ps) ps →
             Rested (procs t) × Aimed t
close-look h ps i t nothing eqL del eq r a rewrite eqL = ⊥-elim (nope eq)
close-look h ps i t (just p) eqL del eq r a =
  close-ctl h ps i p t (ctl p) eqL refl del eq r a

done-close : ∀ h ps i t →
             deliver1 (sys h ps) i ≡ nothing →
             done1 (sys h ps) i ≡ just t →
             Rested ps → AimedPs (length ps) ps →
             Rested (procs t) × Aimed t
done-close h ps i t del eq r a =
  close-look h ps i t (lookup ps i) refl del eq r a

done-both : ∀ h ps i t es ek →
            firstHit (sys h ps) i spine ≡ just (hit k-done (ran t es) ek) →
            done1 (sys h ps) i ≡ just t →
            Rested ps → AimedPs (length ps) ps →
            Rested (procs t) × Aimed t
done-both h ps i t es ek fh eq r a =
  done-close h ps i t (deliver-lost fh) eq r a
