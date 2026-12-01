------------------------------------------------------------------------
-- `deliver1` keeps `Rested` and `Aimed`. The `wake` in the enqueue
-- arm is cased in this module. `MuroBeam.Flight` only receives
-- `deliverR` and `deliverA`, which are not a pair: a pair is a
-- record, and eta at the use site unfolds `wake`.
-- This module does not import `MuroBeam.Flight`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module MuroBeam.Wake where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using
  (_≡_; refl; sym; cong; subst)

open import MuroBeam.Heap using (Ref; obj)
open import MuroBeam.Lib using (lookup; update; ⊥; ⊥-elim)
open import MuroBeam.PRun using
  (_>>=_; wake; pullCtl; pullCode; pullFrames; hasTag; deadInCtl; deliver1)
open import MuroBeam.PSyntax using (Flight; flight; go; codeEth)
open import MuroBeam.Process using
  ( Sys; sys; procs; Proc; PState; state; ctl; Ctl; idle; ev; rv; pr
  ; Frame; ar; fn; su; mt; ca; cs; bd; saved; seg
  ; ready; waiting; setProc; post )
  renaming (done to pstDone)
open import MuroBeam.Seal using
  ( Fit; fnil; fcons; flightsFrame; flightsFrames; flightsCtl
  ; AimedPs; anil; acons; Aimed
  ; Rest; rest-ready; rest-waiting; rest-idle; rest-done
  ; Rested; rnil; rcons
  ; aimed-len; land; updSys )

just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj refl = refl

nope : ∀ {A : Set} {t : A} → nothing ≡ just t → ⊥
nope ()

rested-at : ∀ {ps i p} → Rested ps → lookup ps i ≡ just p → Rest p
rested-at {[]} _ ()
rested-at {q ∷ _} {zero} {p} (rcons r _) lk = subst Rest (just-inj lk) r
rested-at {_ ∷ ps} {suc i} (rcons _ rs) lk = rested-at rs lk

aimed-at : ∀ {n ps i p} → AimedPs n ps → lookup ps i ≡ just p →
           Fit n (flightsCtl (ctl p))
aimed-at {ps = []} _ ()
aimed-at {ps = q ∷ _} {zero} {p} (acons f _) lk =
  subst (λ z → Fit _ (flightsCtl (ctl z))) (just-inj lk) f
aimed-at {ps = _ ∷ ps} {suc i} (acons _ as) lk = aimed-at as lk

length-set : ∀ ps i c ps' → setProc ps i c ≡ just ps' → length ps' ≡ length ps
length-set [] _ _ _ ()
length-set (_ ∷ _) zero _ _ refl = refl
length-set (_ ∷ ps) (suc i) c ps' eq with setProc ps i c in e
length-set (_ ∷ ps) (suc i) c _ () | nothing
length-set (_ ∷ ps) (suc i) c _ refl | just qs = cong suc (length-set ps i c qs e)

setProc-rest : ∀ {p} ps i c ps' →
               lookup ps i ≡ just p →
               setProc ps i c ≡ just ps' →
               Rest (record p { ctl = c }) →
               Rested ps → Rested ps'
setProc-rest (_ ∷ _) zero _ _ refl refl rN (rcons _ rs) = rcons rN rs
setProc-rest (_ ∷ ps) (suc i) c ps' lk eq rN (rcons rq rs) with setProc ps i c in e
setProc-rest (_ ∷ ps) (suc i) c _ lk () rN (rcons _ rs) | nothing
setProc-rest (_ ∷ ps) (suc i) c _ lk refl rN (rcons rq rs) | just qs =
  rcons rq (setProc-rest ps i c qs lk e rN rs)

setProc-aimed : ∀ {n} ps i c ps' → setProc ps i c ≡ just ps' →
                Fit n (flightsCtl c) → AimedPs n ps → AimedPs n ps'
setProc-aimed [] _ _ _ () _ _
setProc-aimed (_ ∷ ps) zero _ _ refl f (acons _ as) = acons f as
setProc-aimed (_ ∷ ps) (suc i) c ps' eq f (acons fp as) with setProc ps i c in e
setProc-aimed (_ ∷ ps) (suc i) c _ () f (acons _ _) | nothing
setProc-aimed (_ ∷ ps) (suc i) c _ refl f (acons fp as) | just qs =
  acons fp (setProc-aimed ps i c qs e f as)

fit-++ : ∀ {n} xs ys → Fit n (xs ++ ys) → Fit n xs × Fit n ys
fit-++ [] ys f = fnil , f
fit-++ (flight j r ∷ xs) ys (fcons lt rest) =
  let fx , fy = fit-++ xs ys rest in fcons lt fx , fy

fit-append : ∀ {n} {xs ys} → Fit n xs → Fit n ys → Fit n (xs ++ ys)
fit-append fnil g = g
fit-append (fcons lt rest) g = fcons lt (fit-append rest g)

pullCode-none : ∀ c → pullCode c ≡ nothing → codeEth c ≡ []
pullCode-none (go _ _ [] _ _) _ = refl
pullCode-none (go _ _ (flight _ _ ∷ _) _ _) ()

pullCode-fit : ∀ {n} c f c' → Fit n (codeEth c) → pullCode c ≡ just (f , c') →
               Fit n (codeEth c')
pullCode-fit (go _ _ [] _ _) _ _ _ ()
pullCode-fit (go _ _ (flight _ _ ∷ _) _ _) _ _ (fcons _ rest) refl = rest

from-tail : ∀ {n} k ks f ks' →
            flightsFrame k ≡ [] →
            Fit n (flightsFrames ks) →
            (pullFrames ks >>= λ (g , ks1) → just (g , k ∷ ks1)) ≡ just (f , ks') →
            (∀ f' ks1' → Fit n (flightsFrames ks) →
              pullFrames ks ≡ just (f' , ks1') → Fit n (flightsFrames ks1')) →
            Fit n (flightsFrames ks')
from-tail {n} k ks f ks' fr ft eq rec with pullFrames ks
... | nothing = ⊥-elim (nope eq)
... | just (g , ks1) = body eq (rec g ks1 ft refl)
  where
  body : just (g , k ∷ ks1) ≡ just (f , ks') → Fit n (flightsFrames ks1) →
         Fit n (flightsFrames ks')
  body refl got = subst (λ xs → Fit n (xs ++ flightsFrames ks1)) (sym fr) got

pullFrames-fit : ∀ {n} ks f ks' → Fit n (flightsFrames ks) →
                 pullFrames ks ≡ just (f , ks') → Fit n (flightsFrames ks')
pullFrames-fit [] _ _ _ ()
pullFrames-fit (saved c ∷ ks) f ks' ft eq with pullCode c in pc
... | just (g , c') = body eq
  where
  body : just (g , saved c' ∷ ks) ≡ just (f , ks') → Fit _ (flightsFrames ks')
  body refl =
    let fc , fk = fit-++ (codeEth c) (flightsFrames ks) ft
    in fit-append (pullCode-fit c g c' fc pc) fk
... | nothing =
  let _ , fk = fit-++ (codeEth c) (flightsFrames ks) ft
  in from-tail (saved c) ks f ks' (pullCode-none c pc) fk eq (pullFrames-fit ks)
pullFrames-fit (ar a ∷ ks) f ks' ft eq =
  from-tail (ar a) ks f ks' refl ft eq (pullFrames-fit ks)
pullFrames-fit (fn x ∷ ks) f ks' ft eq =
  from-tail (fn x) ks f ks' refl ft eq (pullFrames-fit ks)
pullFrames-fit (su ∷ ks) f ks' ft eq =
  from-tail su ks f ks' refl ft eq (pullFrames-fit ks)
pullFrames-fit (mt e z s ∷ ks) f ks' ft eq =
  from-tail (mt e z s) ks f ks' refl ft eq (pullFrames-fit ks)
pullFrames-fit (ca t acc es ∷ ks) f ks' ft eq =
  from-tail (ca t acc es) ks f ks' refl ft eq (pullFrames-fit ks)
pullFrames-fit (cs e as ∷ ks) f ks' ft eq =
  from-tail (cs e as) ks f ks' refl ft eq (pullFrames-fit ks)
pullFrames-fit (bd env ∷ ks) f ks' ft eq =
  from-tail (bd env) ks f ks' refl ft eq (pullFrames-fit ks)
pullFrames-fit (seg ds ∷ ks) f ks' ft eq =
  from-tail (seg ds) ks f ks' refl ft eq (pullFrames-fit ks)

pullCtl-fit : ∀ {n} c f c' → Fit n (flightsCtl c) → pullCtl c ≡ just (f , c') →
              Fit n (flightsCtl c')
pullCtl-fit idle _ _ _ ()
pullCtl-fit (pr c) f c' ft eq with pullCode c in pc
... | nothing = ⊥-elim (nope eq)
... | just (g , c0) = body eq
  where
  body : just (g , pr c0) ≡ just (f , c') → Fit _ (flightsCtl c')
  body refl = pullCode-fit c g c0 ft pc
pullCtl-fit (ev _ _ k) f c' ft eq with pullFrames k in pf
... | nothing = ⊥-elim (nope eq)
... | just (g , k') = body eq
  where
  body : just (g , ev _ _ k') ≡ just (f , c') → Fit _ (flightsCtl c')
  body refl = pullFrames-fit k g k' ft pf
pullCtl-fit (rv _ _ k) f c' ft eq with pullFrames k in pf
... | nothing = ⊥-elim (nope eq)
... | just (g , k') = body eq
  where
  body : just (g , rv _ _ k') ≡ just (f , c') → Fit _ (flightsCtl c')
  body refl = pullFrames-fit k g k' ft pf

pulled : ∀ {p f c1} → Rest p → pullCtl (ctl p) ≡ just (f , c1) →
         Rest (record p { ctl = c1 })
pulled (rest-ready eq) _ = rest-ready eq
pulled (rest-waiting eq) _ = rest-waiting eq
pulled (rest-idle eq ci) pc rewrite ci = ⊥-elim (nope pc)
pulled (rest-done eq cc) pc rewrite cc = ⊥-elim (nope pc)

post-rest : ∀ {q} r → Rest q → Rest (post q r)
post-rest _ (rest-ready eq) = rest-ready eq
post-rest _ (rest-waiting eq) = rest-waiting eq
post-rest _ (rest-idle eq ci) = rest-idle eq ci
post-rest _ (rest-done eq cc) = rest-done eq cc

woken : PState → Proc → Ref → Proc
woken ready q rf = post q rf
woken waiting q rf = record (post q rf) { state = ready }
woken pstDone q rf = post q rf

wake-eq : ∀ q rf st → state q ≡ st → wake (post q rf) ≡ woken st q rf
wake-eq q rf ready eq rewrite eq = refl
wake-eq q rf waiting eq rewrite eq = refl
wake-eq q rf pstDone eq rewrite eq = refl

restW : ∀ q rf st → Rest q → state q ≡ st → Rest (woken st q rf)
restW q rf ready rq _ = post-rest rf rq
restW _ _ waiting _ _ = rest-ready refl
restW q rf pstDone rq _ = post-rest rf rq

fitW : ∀ {n} q rf st → Fit n (flightsCtl (ctl q)) → state q ≡ st →
       Fit n (flightsCtl (ctl (woken st q rf)))
fitW _ _ ready fq _ = fq
fitW _ _ waiting fq _ = fq
fitW _ _ pstDone fq _ = fq

wakeStep : ∀ {h us k t} q rf st →
           state q ≡ st →
           (update k (wake (post q rf)) us >>= λ ps' → just (sys h ps')) ≡ just t →
           Rest q →
           Fit (length us) (flightsCtl (ctl q)) →
           Rested us → AimedPs (length us) us →
           Rested (procs t) × Aimed t
wakeStep {h = h} {us = us} {k = k} {t = t} q rf st sq eq rq fq r a =
  updSys (subst (λ w → (update k w us >>= λ ps' → just (sys h ps')) ≡ just t)
                (wake-eq q rf st sq) eq)
         (restW q rf st rq sq)
         (fitW q rf st fq sq)
         r a

-- The whole `deliver1` match stays here, so `Flight` never reduces
-- the enqueue arm.
deliverStep : ∀ h ps i t → deliver1 (sys h ps) i ≡ just t →
              Rested ps → AimedPs (length ps) ps →
              Rested (procs t) × Aimed t
deliverStep h ps i t eq r a with lookup ps i in lk
... | nothing = ⊥-elim (nope eq)
... | just p with pullCtl (ctl p) in pc
... | nothing = ⊥-elim (nope eq)
... | just (flight j rf , c1) with setProc ps i c1 in e1
... | nothing = ⊥-elim (nope eq)
... | just ps1 with lookup ps1 j in lq
... | nothing = ⊥-elim (nope eq)
... | just q with hasTag (obj rf) (deadInCtl (ctl q))
... | true =
  let rp = setProc-rest ps i c1 ps1 lk e1 (pulled (rested-at r lk) pc) r
      ap = aimed-len (sym (length-set ps i c1 ps1 e1))
             (setProc-aimed ps i c1 ps1 e1
               (pullCtl-fit (ctl p) (flight j rf) c1 (aimed-at a lk) pc) a)
  in land eq rp ap
... | false =
  let rp = setProc-rest ps i c1 ps1 lk e1 (pulled (rested-at r lk) pc) r
      ap = aimed-len (sym (length-set ps i c1 ps1 e1))
             (setProc-aimed ps i c1 ps1 e1
               (pullCtl-fit (ctl p) (flight j rf) c1 (aimed-at a lk) pc) a)
      qR = rested-at rp lq
      qF = aimed-at ap lq
  in wakeStep q rf (state q) refl eq qR qF rp ap

abstract
  deliverR : ∀ h ps i t → deliver1 (sys h ps) i ≡ just t →
             Rested ps → AimedPs (length ps) ps →
             Rested (procs t)
  deliverR h ps i t eq r a = proj₁ (deliverStep h ps i t eq r a)

  deliverA : ∀ h ps i t → deliver1 (sys h ps) i ≡ just t →
             Rested ps → AimedPs (length ps) ps →
             Aimed t
  deliverA h ps i t eq r a = proj₂ (deliverStep h ps i t eq r a)
