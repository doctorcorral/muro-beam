------------------------------------------------------------------------
-- A `done` control whose flights all land in range cannot refuse
-- `deliver1` while a flight remains. `MuroBeam.Flight` uses `seal`
-- and does not unfold it: the `wake` inside `deliver1` stays here.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module MuroBeam.Seal where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; s≤s)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)

open import MuroBeam.Heap using (obj)
open import MuroBeam.Lib using (lookup; update; mapCons; ⊥; ⊥-elim)
open import MuroBeam.PRun using (_>>=_; wake; pullCtl; hasTag; deadInCtl; deliver1; done1)
open import MuroBeam.PSyntax using (done; Flight; flight; go; codeEth)
open import MuroBeam.Process using
  ( Sys; sys; procs; Proc; state; ctl; Ctl; idle; ev; rv; pr
  ; Frame; saved; ready; waiting; setProc; post )
  renaming (done to pstDone)

------------------------------------------------------------------------
-- Every flight's destination is `< n`.
------------------------------------------------------------------------

data Fit (n : ℕ) : List Flight → Set where
  fnil  : Fit n []
  fcons : ∀ {j r fs} → j < n → Fit n fs → Fit n (flight j r ∷ fs)

flightsFrame : Frame → List Flight
flightsFrame (saved c) = codeEth c
flightsFrame _ = []

flightsFrames : List Frame → List Flight
flightsFrames [] = []
flightsFrames (k ∷ ks) = flightsFrame k ++ flightsFrames ks

flightsCtl : Ctl → List Flight
flightsCtl idle = []
flightsCtl (ev _ _ k) = flightsFrames k
flightsCtl (rv _ _ k) = flightsFrames k
flightsCtl (pr c) = codeEth c

flightsProc : Proc → List Flight
flightsProc p = flightsCtl (ctl p)

flightsPs : List Proc → List Flight
flightsPs [] = []
flightsPs (p ∷ ps) = flightsProc p ++ flightsPs ps

data AimedPs (n : ℕ) : List Proc → Set where
  anil  : AimedPs n []
  acons : ∀ {p ps} → Fit n (flightsCtl (ctl p)) → AimedPs n ps → AimedPs n (p ∷ ps)

Aimed : Sys → Set
Aimed s = AimedPs (length (procs s)) (procs s)

data Rest : Proc → Set where
  rest-ready   : ∀ {p} → state p ≡ ready → Rest p
  rest-waiting : ∀ {p} → state p ≡ waiting → Rest p
  rest-idle    : ∀ {p} → state p ≡ pstDone → ctl p ≡ idle → Rest p
  rest-done    : ∀ {p n env d dm} → state p ≡ pstDone →
                 ctl p ≡ pr (go {n} done env [] d dm) → Rest p

data Rested : List Proc → Set where
  rnil  : Rested []
  rcons : ∀ {p ps} → Rest p → Rested ps → Rested (p ∷ ps)

just≢nothing : ∀ {A : Set} {x : A} → just x ≡ nothing → ⊥
just≢nothing ()

<-subst : ∀ {i n m} → i < n → n ≡ m → i < m
<-subst le refl = le

lookup-suc : ∀ {A : Set} (xs : List A) j → j < length xs →
             Σ A (λ x → lookup xs j ≡ just x)
lookup-suc [] _ ()
lookup-suc (x ∷ _) zero (s≤s _) = x , refl
lookup-suc (_ ∷ xs) (suc j) (s≤s le) = lookup-suc xs j le

length-set : ∀ ps i c ps' → setProc ps i c ≡ just ps' → length ps' ≡ length ps
length-set [] _ _ _ ()
length-set (_ ∷ _) zero _ _ refl = refl
length-set (_ ∷ ps) (suc i) c ps' eq with setProc ps i c in e
length-set (_ ∷ ps) (suc i) c _ () | nothing
length-set (_ ∷ ps) (suc i) c _ refl | just qs = cong suc (length-set ps i c qs e)

setProc-of : ∀ ps i c {p} → lookup ps i ≡ just p →
             Σ (List Proc) (λ ps' → setProc ps i c ≡ just ps')
setProc-of [] _ _ ()
setProc-of (_ ∷ ps) zero c refl = _ , refl
setProc-of (x ∷ ps) (suc i) c lk =
  let qs , eq = setProc-of ps i c lk
  in (x ∷ qs) , cong (mapCons x) eq

update-of : ∀ {A : Set} (a : A) (xs : List A) j → j < length xs →
            Σ (List A) (λ ys → update j a xs ≡ just ys)
update-of _ [] _ ()
update-of a (_ ∷ xs) zero (s≤s _) = (a ∷ xs) , refl
update-of a (x ∷ xs) (suc j) (s≤s le) =
  let ys , eq = update-of a xs j le
  in (x ∷ ys) , cong (mapCons x) eq

-- Once the destination is in range, the flight is dropped or enqueued.
-- Either way `deliver1`'s continuation returns `just`.
postFlight : ∀ h (ps : List Proc) j rf →
             j < length ps →
             Σ Sys (λ t →
               (lookup ps j >>= λ q →
                 if hasTag (obj rf) (deadInCtl (ctl q))
                 then just (sys h ps)
                 else update j (wake (post q rf)) ps >>= λ ps2 →
                      just (sys h ps2))
               ≡ just t)
postFlight h ps j rf lt =
  let q , lq = lookup-suc ps j lt
  in body q lq
  where
  body : (q : Proc) → lookup ps j ≡ just q →
         Σ Sys (λ t →
           (lookup ps j >>= λ q' →
             if hasTag (obj rf) (deadInCtl (ctl q'))
             then just (sys h ps)
             else update j (wake (post q' rf)) ps >>= λ ps2 →
                  just (sys h ps2))
           ≡ just t)
  body q lq rewrite lq with hasTag (obj rf) (deadInCtl (ctl q))
  ... | true = sys h ps , refl
  ... | false with update-of (wake (post q rf)) ps j lt
  ... | ps2 , up rewrite up = sys h ps2 , refl

-- A `done` control with an in-bounds flight delivers.
deliver-hits : ∀ h ps i p {n} j rf fs env d dm →
               lookup ps i ≡ just p →
               ctl p ≡ pr (go {n} done env (flight j rf ∷ fs) d dm) →
               j < length ps →
               Σ Sys (λ t → deliver1 (sys h ps) i ≡ just t)
deliver-hits h [] _ _ _ _ _ _ _ _ ()
deliver-hits h (p ∷ ps) zero .p {n} j rf fs env d dm refl ct lt rewrite ct =
  postFlight h (record p { ctl = pr (go {n} done env fs d dm) } ∷ ps) j rf lt
deliver-hits h (p0 ∷ ps) (suc i) p {n} j rf fs env d dm lk ct lt rewrite lk | ct
  with setProc-of ps i (pr (go {n} done env fs d dm)) lk
... | qs , spe rewrite cong (mapCons p0) spe =
  postFlight h (p0 ∷ qs) j rf
    (<-subst lt (sym (cong suc (length-set ps i (pr (go {n} done env fs d dm)) qs spe))))

-- Checked here, and not unfolded in `MuroBeam.Flight`. A nonempty
-- in-bounds ether makes `deliver1` return `just`.
abstract
  seal : ∀ h ps i p {n} env eth d dm →
         deliver1 (sys h ps) i ≡ nothing →
         lookup ps i ≡ just p →
         ctl p ≡ pr (go {n} done env eth d dm) →
         Fit (length ps) eth →
         eth ≡ []
  seal _ _ _ _ _ [] _ _ _ _ _ fnil = refl
  seal h ps i p env (flight j rf ∷ fs) d dm del lk ct (fcons lt _) =
    ⊥-elim (just≢nothing
      (trans (sym (proj₂ (deliver-hits h ps i p j rf fs env d dm lk ct lt))) del))

nope : ∀ {A : Set} {t : A} → nothing ≡ just t → ⊥
nope ()

aimed-len : ∀ {n m ps} → n ≡ m → AimedPs n ps → AimedPs m ps
aimed-len refl a = a

length-update : ∀ {A : Set} (xs : List A) i (a : A) ys →
                update i a xs ≡ just ys → length ys ≡ length xs
length-update [] _ _ _ ()
length-update (_ ∷ _) zero _ _ refl = refl
length-update (_ ∷ xs) (suc i) a ys eq with update i a xs in e
length-update (_ ∷ xs) (suc i) a _ () | nothing
length-update (_ ∷ xs) (suc i) a _ refl | just zs =
  cong suc (length-update xs i a zs e)

update-rest : ∀ ps i q ps' → update i q ps ≡ just ps' → Rest q →
              Rested ps → Rested ps'
update-rest [] _ _ _ () _ _
update-rest (_ ∷ _) zero _ _ refl rq (rcons _ rs) = rcons rq rs
update-rest (_ ∷ ps) (suc i) q ps' eq rq (rcons rp rs) with update i q ps in e
update-rest (_ ∷ ps) (suc i) q _ () rq (rcons _ _) | nothing
update-rest (_ ∷ ps) (suc i) q _ refl rq (rcons rp rs) | just qs =
  rcons rp (update-rest ps i q qs e rq rs)

update-aimed : ∀ {n} ps i q ps' → update i q ps ≡ just ps' →
               Fit n (flightsCtl (ctl q)) → AimedPs n ps → AimedPs n ps'
update-aimed [] _ _ _ () _ _
update-aimed (_ ∷ _) zero _ _ refl fq (acons _ as) = acons fq as
update-aimed (_ ∷ ps) (suc i) q ps' eq fq (acons fp as) with update i q ps in e
update-aimed (_ ∷ ps) (suc i) q _ () fq (acons _ _) | nothing
update-aimed (_ ∷ ps) (suc i) q _ refl fq (acons fp as) | just qs =
  acons fp (update-aimed ps i q qs e fq as)

land : ∀ {h qs t} → just (sys h qs) ≡ just t →
       Rested qs → AimedPs (length qs) qs →
       Rested (procs t) × Aimed t
land refl r a = r , a

updSys : ∀ {h ps i q t} →
         (update i q ps >>= λ ps' → just (sys h ps')) ≡ just t →
         Rest q →
         Fit (length ps) (flightsCtl (ctl q)) →
         Rested ps → AimedPs (length ps) ps →
         Rested (procs t) × Aimed t
updSys {h} {ps} {i} {q} {t} eq rq fq r a with update i q ps in e
... | nothing = ⊥-elim (nope eq)
... | just qs = body eq
  where
  body : just (sys h qs) ≡ just t → Rested (procs t) × Aimed t
  body refl =
    update-rest ps i q qs e rq r ,
    aimed-len (sym (length-update ps i q qs e)) (update-aimed ps i q qs e fq a)

eth-fit : ∀ {n p m env eth d dm} →
          Fit n (flightsCtl (ctl p)) →
          ctl p ≡ pr (go {m} done env eth d dm) →
          Fit n eth
eth-fit {n} f eq = subst (Fit n) (cong flightsCtl eq) f

-- `rewrite` opens `done1` here. `MuroBeam.Flight` only sees the type.
cleared : ∀ h ps i p {n} env eth d dm t →
          eth ≡ [] →
          lookup ps i ≡ just p →
          ctl p ≡ pr (go {n} done env eth d dm) →
          done1 (sys h ps) i ≡ just t →
          Rested ps → AimedPs (length ps) ps →
          Rested (procs t) × Aimed t
cleared h ps i p env eth d dm t eqE eqL eqC eq r a rewrite eqE | eqL | eqC =
  updSys eq (rest-done refl refl) fnil r a

-- Two data results, not one pair. A pair is a record, and Agda
-- eta-expands an abstract pair at the use site, which unfolds `wake`.
abstract
  proof : ∀ h ps i p {n} env eth d dm t →
          deliver1 (sys h ps) i ≡ nothing →
          lookup ps i ≡ just p →
          ctl p ≡ pr (go {n} done env eth d dm) →
          Fit (length ps) (flightsCtl (ctl p)) →
          done1 (sys h ps) i ≡ just t →
          Rested ps → AimedPs (length ps) ps →
          Rested (procs t) × Aimed t
  proof h ps i p {n} env eth d dm t del lk ct f eq r a =
    cleared h ps i p env eth d dm t
      (seal h ps i p {n} env eth d dm del lk ct
         (eth-fit {n = length ps} {p = p} {m = n} {env = env} {eth = eth}
            {d = d} {dm = dm} f ct))
      lk ct eq r a

  closedR : ∀ h ps i p {n} env eth d dm t →
            deliver1 (sys h ps) i ≡ nothing →
            lookup ps i ≡ just p →
            ctl p ≡ pr (go {n} done env eth d dm) →
            Fit (length ps) (flightsCtl (ctl p)) →
            done1 (sys h ps) i ≡ just t →
            Rested ps → AimedPs (length ps) ps →
            Rested (procs t)
  closedR h ps i p {n} env eth d dm t del lk ct f eq r a =
    proj₁ (proof h ps i p {n} env eth d dm t del lk ct f eq r a)

  closedA : ∀ h ps i p {n} env eth d dm t →
            deliver1 (sys h ps) i ≡ nothing →
            lookup ps i ≡ just p →
            ctl p ≡ pr (go {n} done env eth d dm) →
            Fit (length ps) (flightsCtl (ctl p)) →
            done1 (sys h ps) i ≡ just t →
            Rested ps → AimedPs (length ps) ps →
            Aimed t
  closedA h ps i p {n} env eth d dm t del lk ct f eq r a =
    proj₂ (proof h ps i p {n} env eth d dm t del lk ct f eq r a)
