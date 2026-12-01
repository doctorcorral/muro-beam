------------------------------------------------------------------------
-- B4e. Wrappers other than deliver, eval, and done keep `Rested` and
-- `Aimed`. `Rest` says a process is `ready`, `waiting`, `pstDone` with
-- `idle` control, or `pstDone` on `pr (go done … [])`. `Rested` is that
-- for every process. `Fit n` says every flight's destination is `< n`.
-- `Aimed s` is `Fit` at `length (procs s)`. `lowerIn` starts that way
-- (`MuroBeam.Port.boot-rested`, `boot-aimed`).
--
-- Deliver is `MuroBeam.Wake`, eval is `MuroBeam.Ev`, and `k-done` is
-- `MuroBeam.Done`: `k-deliver` is the head of `spine`, so a `firstHit`
-- of `k-done` has `deliver1 ≡ nothing`, and under `Aimed` a nonempty
-- ether on `pr (go done …)` makes `deliver1` succeed. `MuroBeam.Halt`
-- puts the step lemmas together. `drive-halt-flights` says a halted
-- run from a rested, aimed start has no flight left.
--
-- This is not "every emit was enqueued". `deliver1` drops a flight
-- whose tag is `dead` and still returns `just`. `flush` / `await` /
-- `npeek` run `dropFlights`. Fuel, deadlock, and stuck are not claimed.
--
-- The `PStep*` reading is false. `done1` keeps the ether
-- (`MuroBeam.Keep.done-keeps`), so a `PStep` from a rested process can
-- leave `pstDone` holding a flight. A system that is already all
-- `pstDone` with a flight still in the ether halts at once
-- (`halt-keeps`); `drive` does not deliver it. `done` stays "drops
-- roots and the environment and keeps flights".
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module MuroBeam.Flight where

open import Data.Bool.Base using (Bool; true; false; not; if_then_else_)
open import Data.Fin.Base using (toℕ)
open import Data.List.Base using (List; []; _∷_; _++_; map; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; _≡ᵇ_; z≤n; s≤s)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)

open import Muro.Grade using (pt; inf; g0; g1; gω)
open import MuroBeam.Lib using
  ( lookup; update; mapCons; ⊥; ⊥-elim; _≢_
  ; ≤-refl; ≤-step; ≤-trans; lookup-<; ++-identityʳ; length-++
  ; +-identityʳ; +-suc; ≡ᵇ-refl )
open import MuroBeam.Collect using (collect; clean)
open import MuroBeam.Emit using (ran; emitDeliver)
open import MuroBeam.Event using (Event)
open import MuroBeam.Grade using (isG1; isZeroGrade; kind; Kmove; Kcopy; selfKept)
open import MuroBeam.Heap using
  ( Ref; ref; obj; checked; residual; nat; suc↑; clo; con; repl
  ; spendRef; count )
open import MuroBeam.BTm using
  ( BTm; Arm; arm; gvar; gtyp; glam; gpi; gapp; gze; gsu; gmatch; gref; gcon; gcase )
open import MuroBeam.PSyntax using
  ( done; send; recv; spawn; seq; await; ignore; nignore
  ; awaitT; ignoreT; flushT; ncheckT; ndemonT
  ; Flight; flight; go; codeEth; applyMoves; replyRoot )
open import MuroBeam.PRun using
  ( _>>=_; placeholder; splitGo; blocked; setCtlSt; consume; scrubProc
  ; scrubCtl; scrubFrame; scrubFrames; dropFlights; pullCtl; pullCode; pullFrames
  ; hasTag; deadInCtl; inboxHas; finishAwait; finishFlush; finishPeek; openCont
  ; dropRefs; dropMsgs
  ; spawn1; emit1; deliver1; recv1; await1; arm1; flush1; npeek1; ndemon1
  ; seq1; bind1; done1; PStep; p-done )
open import MuroBeam.Process using
  ( Sys; sys; procs; Proc; proc; state; PState; ctl; roots; inbox; Msg; msg
  ; ready; waiting; Ctl; idle; ev; rv; pr
  ; Frame; ar; fn; su; mt; ca; cs; bd; saved; seg
  ; setProc; post; eval1; evalTm; evalRet; useVar; beta; onMatch; onCase; pickArms
  ; install; pass; payloadAt; lookupDef; freshRef; snoc; regrade; refsOf
  ; predComp; bindExact; badFields; setPayload; anyG1; badG1 )
  renaming (done to pstDone)
open import MuroBeam.Sched using
  ( K; k-deliver; k-seq; k-bind; k-spawn; k-emit; k-await; k-arm
  ; k-flush; k-npeek; k-ndemon; k-recv; k-done; k-eval
  ; spine; firstHit; emitK; Res; res; yes; no; hit
  ; drive; Drove; drv; final; oc; addEvs; drive-next
  ; next-halt; next-step; next-meet; next-block
  ; drive-halt-true; popK; settle; allDone
  ; Outcome; halted; deadlock; stuck; outOfFuel
  ; plain; plain-halted; procs-done-holds
  ; deliver-ran; eval-ran; spawn-ran; emit-ran; recv-ran; done-ran
  ; await-ran; arm-ran; flush-ran; npeek-ran; ndemon-ran; seq-ran; bind-ran
  ; just≢nothing )

import MuroBeam.Sched as Sch
open import MuroBeam.Seal using
  ( Fit; fnil; fcons; flightsFrame; flightsFrames; flightsCtl; flightsProc; flightsPs
  ; AimedPs; anil; acons; Aimed; Rest; rest-ready; rest-waiting; rest-idle; rest-done
  ; Rested; rnil; rcons )

just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj refl = refl

nope : ∀ {A : Set} {t : A} → nothing ≡ just t → ⊥
nope ()

true≢false : true ≡ false → ⊥
true≢false ()

false≢true : false ≡ true → ⊥
false≢true ()

<-subst : ∀ {i n m} → i < n → n ≡ m → i < m
<-subst le refl = le

aimed-len : ∀ {n m ps} → n ≡ m → AimedPs n ps → AimedPs m ps
aimed-len refl a = a

fit-len : ∀ {n m fs} → n ≡ m → Fit n fs → Fit m fs
fit-len refl f = f

fit-widen : ∀ {n m fs} → n ≤ m → Fit n fs → Fit m fs
fit-widen _ fnil = fnil
fit-widen le (fcons lt rest) = fcons (≤-trans lt le) (fit-widen le rest)

aimed-widen : ∀ {n m ps} → n ≤ m → AimedPs n ps → AimedPs m ps
aimed-widen _ anil = anil
aimed-widen le (acons f as) = acons (fit-widen le f) (aimed-widen le as)

fit-++ : ∀ {n} xs ys → Fit n (xs ++ ys) → Fit n xs × Fit n ys
fit-++ [] ys f = fnil , f
fit-++ (flight j r ∷ xs) ys (fcons lt rest) =
  let fx , fy = fit-++ xs ys rest in fcons lt fx , fy

fit-append : ∀ {n} {xs ys} → Fit n xs → Fit n ys → Fit n (xs ++ ys)
fit-append fnil g = g
fit-append (fcons lt rest) g = fcons lt (fit-append rest g)

fit-drop : ∀ {n} τ fs → Fit n fs → Fit n (dropFlights τ fs)
fit-drop _ [] fnil = fnil
fit-drop τ (flight j r ∷ fs) (fcons lt rest) with obj r ≡ᵇ τ
... | true = fit-drop τ fs rest
... | false = fcons lt (fit-drop τ fs rest)

fit-pad : ∀ {n} xs → Fit n xs → Fit n (xs ++ [])
fit-pad {n} xs f = subst (Fit n) (sym (++-identityʳ xs)) f

fit-unpad : ∀ {n} xs → Fit n (xs ++ []) → Fit n xs
fit-unpad {n} xs f = subst (Fit n) (++-identityʳ xs) f

-- `p` is explicit. It only appears under `ctl` and `flightsCtl`, which
-- do not determine it, so an implicit `p` stays unsolved.
ctl-frames : ∀ {n} p {c} → Fit n (flightsCtl (ctl p)) → ctl p ≡ c →
             Fit n (flightsCtl c)
ctl-frames {n = n} _ f eq = subst (λ z → Fit n (flightsCtl z)) eq f

rested-at : ∀ {ps i p} → Rested ps → lookup ps i ≡ just p → Rest p
rested-at {[]} _ ()
rested-at {q ∷ _} {zero} {p} (rcons r _) lk = subst Rest (just-inj lk) r
rested-at {_ ∷ ps} {suc i} (rcons _ rs) lk = rested-at rs lk

aimed-at : ∀ {n ps i p} → AimedPs n ps → lookup ps i ≡ just p →
           Fit n (flightsCtl (ctl p))
aimed-at {ps = []} _ ()
aimed-at {n = n} {ps = q ∷ _} {zero} {p} (acons f _) lk =
  subst (λ z → Fit n (flightsCtl (ctl z))) (just-inj lk) f
aimed-at {ps = _ ∷ ps} {suc i} (acons _ as) lk = aimed-at as lk

-- A running control is neither `idle` nor an empty `done`. `setProc`
-- keeps the state, so `ready` and `waiting` stay `Rest` for any new
-- control.
shift : ∀ {p c c'} → Rest p → ctl p ≡ c → idle ≢ c →
        (∀ n env d dm → pr (go {n} done env [] d dm) ≢ c) →
        Rest (record p { ctl = c' })
shift (rest-ready eq) _ _ _ = rest-ready eq
shift (rest-waiting eq) _ _ _ = rest-waiting eq
shift (rest-idle _ ci) eq idle-no _ = ⊥-elim (idle-no (trans (sym ci) eq))
shift (rest-done {n = n} {env} {d} {dm} _ cc) eq _ done-no =
  ⊥-elim (done-no n env d dm (trans (sym cc) eq))

lookup-suc : ∀ {A : Set} (xs : List A) j → j < length xs →
             Σ A (λ x → lookup xs j ≡ just x)
lookup-suc [] _ ()
lookup-suc (x ∷ _) zero (s≤s _) = x , refl
lookup-suc (_ ∷ xs) (suc j) (s≤s le) = lookup-suc xs j le

length-map : ∀ {A B : Set} (f : A → B) xs → length (map f xs) ≡ length xs
length-map _ [] = refl
length-map f (x ∷ xs) = cong suc (length-map f xs)

------------------------------------------------------------------------
-- List updates.
------------------------------------------------------------------------

length-set : ∀ ps i c ps' → setProc ps i c ≡ just ps' → length ps' ≡ length ps
length-set [] _ _ _ ()
length-set (_ ∷ _) zero _ _ refl = refl
length-set (_ ∷ ps) (suc i) c ps' eq with setProc ps i c in e
length-set (_ ∷ ps) (suc i) c _ () | nothing
length-set (_ ∷ ps) (suc i) c _ refl | just qs = cong suc (length-set ps i c qs e)

length-ctl : ∀ ps i c st ps' → setCtlSt ps i c st ≡ just ps' → length ps' ≡ length ps
length-ctl [] _ _ _ _ ()
length-ctl (_ ∷ _) zero _ _ _ refl = refl
length-ctl (_ ∷ ps) (suc i) c st ps' eq with setCtlSt ps i c st in e
length-ctl (_ ∷ ps) (suc i) c st _ () | nothing
length-ctl (_ ∷ ps) (suc i) c st _ refl | just qs =
  cong suc (length-ctl ps i c st qs e)

length-update : ∀ {A : Set} (xs : List A) i (a : A) ys →
                update i a xs ≡ just ys → length ys ≡ length xs
length-update [] _ _ _ ()
length-update (_ ∷ _) zero _ _ refl = refl
length-update (_ ∷ xs) (suc i) a ys eq with update i a xs in e
length-update (_ ∷ xs) (suc i) a _ () | nothing
length-update (_ ∷ xs) (suc i) a _ refl | just zs =
  cong suc (length-update xs i a zs e)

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

setCtl-rest : ∀ ps i c st ps' →
              setCtlSt ps i c st ≡ just ps' →
              (∀ p → Rest (record p { ctl = c ; state = st })) →
              Rested ps → Rested ps'
setCtl-rest [] _ _ _ _ () _ _
setCtl-rest (p ∷ _) zero _ _ _ refl k (rcons _ rs) = rcons (k p) rs
setCtl-rest (_ ∷ ps) (suc i) c st ps' eq k (rcons rq rs) with setCtlSt ps i c st in e
setCtl-rest (_ ∷ ps) (suc i) c st _ () k (rcons _ _) | nothing
setCtl-rest (_ ∷ ps) (suc i) c st _ refl k (rcons rq rs) | just qs =
  rcons rq (setCtl-rest ps i c st qs e k rs)

setCtl-aimed : ∀ {n} ps i c st ps' → setCtlSt ps i c st ≡ just ps' →
               Fit n (flightsCtl c) → AimedPs n ps → AimedPs n ps'
setCtl-aimed [] _ _ _ _ () _ _
setCtl-aimed (_ ∷ _) zero _ _ _ refl f (acons _ as) = acons f as
setCtl-aimed (_ ∷ ps) (suc i) c st ps' eq f (acons fp as) with setCtlSt ps i c st in e
setCtl-aimed (_ ∷ ps) (suc i) c st _ () f (acons _ _) | nothing
setCtl-aimed (_ ∷ ps) (suc i) c st _ refl f (acons fp as) | just qs =
  acons fp (setCtl-aimed ps i c st qs e f as)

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

snoc-rest : ∀ ps q → Rested ps → Rest q → Rested (ps ++ q ∷ [])
snoc-rest [] _ rnil rq = rcons rq rnil
snoc-rest (_ ∷ ps) q (rcons r rs) rq = rcons r (snoc-rest ps q rs rq)

snoc-aimed : ∀ {n} ps q → AimedPs n ps → Fit n (flightsCtl (ctl q)) →
             AimedPs n (ps ++ q ∷ [])
snoc-aimed [] _ anil fq = acons fq anil
snoc-aimed (_ ∷ ps) q (acons f as) fq = acons f (snoc-aimed ps q as fq)

land : ∀ {h qs t} → just (sys h qs) ≡ just t →
       Rested qs → AimedPs (length qs) qs →
       Rested (procs t) × Aimed t
land refl r a = r , a

setSys : ∀ {h p ps i c t} →
         lookup ps i ≡ just p →
         (setProc ps i c >>= λ ps' → just (sys h ps')) ≡ just t →
         Rest (record p { ctl = c }) →
         Fit (length ps) (flightsCtl c) →
         Rested ps → AimedPs (length ps) ps →
         Rested (procs t) × Aimed t
setSys {h} {p} {ps} {i} {c} {t} lk eq rN fN r a with setProc ps i c in e
... | nothing = ⊥-elim (nope eq)
... | just qs = body eq
  where
  body : just (sys h qs) ≡ just t → Rested (procs t) × Aimed t
  body refl =
    setProc-rest ps i c qs lk e rN r ,
    aimed-len (sym (length-set ps i c qs e)) (setProc-aimed ps i c qs e fN a)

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

setStSys : ∀ {h ps i c st t} →
           (setCtlSt ps i c st >>= λ ps' → just (sys h ps')) ≡ just t →
           (∀ p → Rest (record p { ctl = c ; state = st })) →
           Fit (length ps) (flightsCtl c) →
           Rested ps → AimedPs (length ps) ps →
           Rested (procs t) × Aimed t
setStSys {h} {ps} {i} {c} {st} {t} eq k fN r a with setCtlSt ps i c st in e
... | nothing = ⊥-elim (nope eq)
... | just qs = body eq
  where
  body : just (sys h qs) ≡ just t → Rested (procs t) × Aimed t
  body refl =
    setCtl-rest ps i c st qs e k r ,
    aimed-len (sym (length-ctl ps i c st qs e)) (setCtl-aimed ps i c st qs e fN a)

------------------------------------------------------------------------
-- Scrub, clean, wake. `clean` and `post` do not touch control.
------------------------------------------------------------------------

frame-scrub : ∀ {n} τ ph k → Fit n (flightsFrame k) →
              Fit n (flightsFrame (scrubFrame τ ph k))
frame-scrub τ ph (saved (go _ _ eth _ _)) f = fit-drop τ eth f
frame-scrub _ _ (ar _) fnil = fnil
frame-scrub _ _ (fn _) fnil = fnil
frame-scrub _ _ su fnil = fnil
frame-scrub _ _ (mt _ _ _) fnil = fnil
frame-scrub _ _ (ca _ _ _) fnil = fnil
frame-scrub _ _ (cs _ _) fnil = fnil
frame-scrub _ _ (bd _) fnil = fnil
frame-scrub _ _ (seg _) fnil = fnil

frames-scrub : ∀ {n} τ ph ks → Fit n (flightsFrames ks) →
               Fit n (flightsFrames (scrubFrames τ ph ks))
frames-scrub _ _ [] fnil = fnil
frames-scrub τ ph (k ∷ ks) f =
  let fk , ft = fit-++ (flightsFrame k) (flightsFrames ks) f
  in fit-append (frame-scrub τ ph k fk) (frames-scrub τ ph ks ft)

scrub-fit : ∀ {n} τ ph c → Fit n (flightsCtl c) → Fit n (flightsCtl (scrubCtl τ ph c))
scrub-fit _ _ idle fnil = fnil
scrub-fit τ ph (pr (go _ _ eth _ _)) f = fit-drop τ eth f
scrub-fit τ ph (ev _ _ k) f = frames-scrub τ ph k f
scrub-fit τ ph (rv _ _ k) f = frames-scrub τ ph k f

k-deliver≢done : k-deliver ≡ k-done → ⊥
k-deliver≢done ()

-- `k-deliver` is the head of `spine`. A hit of `k-done` is the `no`
-- arm of that head. The `nothing` arm is read here, in the `with`,
-- so `deliver1` and `emitK` stay on the same system.
deliver-lost : ∀ {h ps i t es ek} →
               firstHit (sys h ps) i spine ≡ just (hit k-done (ran t es) ek) →
               deliver1 (sys h ps) i ≡ nothing
deliver-lost {h} {ps} {i} eq with res (sys h ps) i k-deliver
... | yes _ _ = ⊥-elim (k-deliver≢done (cong Sch.kind (just-inj eq)))
... | no eqN = off eqN
  where
  off : emitK (sys h ps) i k-deliver ≡ nothing →
        deliver1 (sys h ps) i ≡ nothing
  off eqK with deliver1 (sys h ps) i
  ... | nothing = refl
  ... | just _ = ⊥-elim (just≢nothing eqK)

------------------------------------------------------------------------
-- Steps that do not invent a flight. `done` is the one that needs
-- the scheduler: `MuroBeam.Seal.seal` shows the ether is empty.
------------------------------------------------------------------------

ready≢done : ready ≡ pstDone → ⊥
ready≢done ()

waiting≢done : waiting ≡ pstDone → ⊥
waiting≢done ()

scrubbed : ∀ τ ph p c → Proc
scrubbed τ ph p c =
  record p { roots = dropRefs τ (roots p)
           ; inbox = dropMsgs τ (inbox p)
           ; ctl   = scrubCtl τ ph c }

scrub-rest : ∀ τ ph {p} → Rest p → Rest (scrubProc τ ph p)
scrub-rest _ _ (rest-ready eq) = rest-ready eq
scrub-rest _ _ (rest-waiting eq) = rest-waiting eq
scrub-rest τ ph {p} (rest-idle eq ci) =
  subst (λ c → Rest (scrubbed τ ph p c)) (sym ci) (rest-idle eq refl)
scrub-rest τ ph {p} (rest-done eq cc) =
  subst (λ c → Rest (scrubbed τ ph p c)) (sym cc) (rest-done eq refl)

map-rest : ∀ τ ph ps → Rested ps → Rested (map (scrubProc τ ph) ps)
map-rest _ _ [] rnil = rnil
map-rest τ ph (p ∷ ps) (rcons rp rs) =
  rcons (scrub-rest τ ph rp) (map-rest τ ph ps rs)

map-aim : ∀ {n} τ ph ps → AimedPs n ps → AimedPs n (map (scrubProc τ ph) ps)
map-aim _ _ [] anil = anil
map-aim τ ph (p ∷ ps) (acons f as) =
  acons (scrub-fit τ ph (ctl p) f) (map-aim τ ph ps as)

clean-one : ∀ {p} → Rest p → Rest (clean p)
clean-one (rest-ready eq) = rest-ready eq
clean-one (rest-waiting eq) = rest-waiting eq
clean-one (rest-idle eq ci) = rest-idle eq ci
clean-one (rest-done eq cc) = rest-done eq cc

clean-ctl : ∀ p → ctl (clean p) ≡ ctl p
clean-ctl p = refl

clean-fit : ∀ {n p} → Fit n (flightsCtl (ctl p)) →
            Fit n (flightsCtl (ctl (clean p)))
clean-fit {n = n} {p = p} f =
  subst (λ c → Fit n (flightsCtl c)) (sym (clean-ctl p)) f

map-clean-rest : ∀ ps → Rested ps → Rested (map clean ps)
map-clean-rest [] rnil = rnil
map-clean-rest (p ∷ ps) (rcons rp rs) =
  rcons (clean-one rp) (map-clean-rest ps rs)

map-clean-aim : ∀ {n} ps → AimedPs n ps → AimedPs n (map clean ps)
map-clean-aim [] anil = anil
map-clean-aim {n} (p ∷ ps) (acons f as) =
  acons (clean-fit {n = n} {p = p} f) (map-clean-aim ps as)

collect-both : ∀ s → Rested (procs s) → Aimed s →
               Rested (procs (collect s)) × Aimed (collect s)
collect-both (sys _ ps) r a =
  map-clean-rest ps r ,
  aimed-len (sym (length-map clean ps)) (map-clean-aim ps a)

spawn-len : ∀ {A : Set} (ps : List A) (q : A) →
            length (ps ++ q ∷ []) ≡ suc (length ps)
spawn-len ps q rewrite length-++ ps (q ∷ [])
                     | +-suc (length ps) zero
                     | +-identityʳ (length ps) = refl

blocked-< : ∀ ps j τ → blocked ps j τ ≡ false → j < length ps
blocked-< ps j τ eq with lookup ps j in lk
... | nothing = ⊥-elim (true≢false eq)
... | just q = lookup-< ps j q lk

-- A `ready` or `waiting` process stays `Rest` under any new control.
-- `idle` and an empty `done` are not those controls, so the two
-- `pstDone` shapes are refused by the caller.
run-rest : ∀ {p c c'} → Rest p → ctl p ≡ c → idle ≢ c →
           (∀ n env d dm → pr (go {n} done env [] d dm) ≢ c) →
           Rest (record p { ctl = c' })
run-rest = shift

same-eth : ∀ {n n'} τ τ' (k : _) env eth d dm c' →
           Fit n eth →
           (if τ ≡ᵇ τ' then just (pr (go {n'} k env eth (τ ∷ d) dm)) else nothing)
             ≡ just c' →
           Fit n (flightsCtl c')
same-eth τ τ' k env eth d dm c' f eq with τ ≡ᵇ τ'
... | true = body eq
  where
  body : just (pr (go k env eth (τ ∷ d) dm)) ≡ just c' → Fit _ (flightsCtl c')
  body refl = f
... | false = ⊥-elim (nope eq)

flushF : ∀ {n} τ c c' → Fit n (flightsCtl c) → finishFlush τ c ≡ just c' →
         Fit n (flightsCtl c')
flushF τ (pr (go (flushT τ' k) env eth d dm)) c' f eq =
  same-eth τ τ' k env eth d dm c' f eq
flushF _ idle _ _ ()
flushF _ (ev _ _ _) _ _ ()
flushF _ (rv _ _ _) _ _ ()
flushF _ (pr (go done _ _ _ _)) _ _ ()
flushF _ (pr (go (send _ _ _) _ _ _ _)) _ _ ()
flushF _ (pr (go (recv _ _ _) _ _ _ _)) _ _ ()
flushF _ (pr (go (spawn _ _ _) _ _ _ _)) _ _ ()
flushF _ (pr (go (seq _ _ _) _ _ _ _)) _ _ ()
flushF _ (pr (go (await _ _) _ _ _ _)) _ _ ()
flushF _ (pr (go (ignore _ _) _ _ _ _)) _ _ ()
flushF _ (pr (go (nignore _ _) _ _ _ _)) _ _ ()
flushF _ (pr (go (awaitT _ _) _ _ _ _)) _ _ ()
flushF _ (pr (go (ignoreT _ _) _ _ _ _)) _ _ ()
flushF _ (pr (go (ncheckT _ _) _ _ _ _)) _ _ ()
flushF _ (pr (go (ndemonT _ _) _ _ _ _)) _ _ ()

awaitF : ∀ {n} τ c c' → Fit n (flightsCtl c) → finishAwait τ c ≡ just c' →
         Fit n (flightsCtl c')
awaitF τ (pr (go (awaitT τ' k) env eth d dm)) c' f eq =
  same-eth τ τ' k env eth d dm c' f eq
awaitF _ idle _ _ ()
awaitF _ (ev _ _ _) _ _ ()
awaitF _ (rv _ _ _) _ _ ()
awaitF _ (pr (go done _ _ _ _)) _ _ ()
awaitF _ (pr (go (send _ _ _) _ _ _ _)) _ _ ()
awaitF _ (pr (go (recv _ _ _) _ _ _ _)) _ _ ()
awaitF _ (pr (go (spawn _ _ _) _ _ _ _)) _ _ ()
awaitF _ (pr (go (seq _ _ _) _ _ _ _)) _ _ ()
awaitF _ (pr (go (await _ _) _ _ _ _)) _ _ ()
awaitF _ (pr (go (ignore _ _) _ _ _ _)) _ _ ()
awaitF _ (pr (go (nignore _ _) _ _ _ _)) _ _ ()
awaitF _ (pr (go (ignoreT _ _) _ _ _ _)) _ _ ()
awaitF _ (pr (go (flushT _ _) _ _ _ _)) _ _ ()
awaitF _ (pr (go (ncheckT _ _) _ _ _ _)) _ _ ()
awaitF _ (pr (go (ndemonT _ _) _ _ _ _)) _ _ ()

peekF : ∀ {n} τ c c' → Fit n (flightsCtl c) → finishPeek τ c ≡ just c' →
        Fit n (flightsCtl c')
peekF τ (pr (go (ncheckT τ' k) env eth d dm)) c' f eq =
  same-eth τ τ' k env eth d dm c' f eq
peekF _ idle _ _ ()
peekF _ (ev _ _ _) _ _ ()
peekF _ (rv _ _ _) _ _ ()
peekF _ (pr (go done _ _ _ _)) _ _ ()
peekF _ (pr (go (send _ _ _) _ _ _ _)) _ _ ()
peekF _ (pr (go (recv _ _ _) _ _ _ _)) _ _ ()
peekF _ (pr (go (spawn _ _ _) _ _ _ _)) _ _ ()
peekF _ (pr (go (seq _ _ _) _ _ _ _)) _ _ ()
peekF _ (pr (go (await _ _) _ _ _ _)) _ _ ()
peekF _ (pr (go (ignore _ _) _ _ _ _)) _ _ ()
peekF _ (pr (go (nignore _ _) _ _ _ _)) _ _ ()
peekF _ (pr (go (awaitT _ _) _ _ _ _)) _ _ ()
peekF _ (pr (go (ignoreT _ _) _ _ _ _)) _ _ ()
peekF _ (pr (go (flushT _ _) _ _ _ _)) _ _ ()
peekF _ (pr (go (ndemonT _ _) _ _ _ _)) _ _ ()

consume-both : ∀ h ps i τ finish t →
               consume (sys h ps) i τ finish ≡ just t →
               (∀ {n} c c' → Fit n (flightsCtl c) → finish τ c ≡ just c' →
                  Fit n (flightsCtl c')) →
               Rested ps → AimedPs (length ps) ps →
               Rested (procs t) × Aimed t
consume-both h ps i τ finish t eq keeps r a
  with lookup (map (scrubProc τ (placeholder h)) ps) i in lk
... | nothing = ⊥-elim (nope eq)
... | just p1 with finish τ (ctl p1) in fc
... | nothing = ⊥-elim (nope eq)
... | just c' with setCtlSt (map (scrubProc τ (placeholder h)) ps) i c' ready in e
... | nothing = ⊥-elim (nope eq)
... | just ps2 =
  let ps1 = map (scrubProc τ (placeholder h)) ps
      nEq = length-map (scrubProc τ (placeholder h)) ps
      aimed1 = aimed-len (sym nEq) (map-aim τ (placeholder h) ps a)
      rested1 = map-rest τ (placeholder h) ps r
      fHere = keeps (ctl p1) c' (aimed-at aimed1 lk) fc
  in land eq
       (setCtl-rest ps1 i c' ready ps2 e (λ _ → rest-ready refl) rested1)
       (aimed-len (sym (length-ctl ps1 i c' ready ps2 e))
         (setCtl-aimed ps1 i c' ready ps2 e fHere aimed1))

spawn-both : ∀ h ps i t → spawn1 (sys h ps) i ≡ just t →
             Rested ps → AimedPs (length ps) ps →
             Rested (procs t) × Aimed t
spawn-both h ps i t eq r a with lookup ps i in lk
... | nothing = ⊥-elim (nope eq)
... | just p with ctl p in cp
... | idle = ⊥-elim (nope eq)
... | ev _ _ _ = ⊥-elim (nope eq)
... | rv _ _ _ = ⊥-elim (nope eq)
... | pr (go done _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (send _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (recv _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (seq _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (await _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ignore _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (nignore _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (awaitT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ignoreT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (flushT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ncheckT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ndemonT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (spawn th ch pa) env eth d dm) with splitGo zero (placeholder h) th env
... | nothing = ⊥-elim (nope eq)
... | just (ce , pe , mv) with setProc ps i (pr (go (applyMoves mv pa) pe eth d dm)) in e
... | nothing = ⊥-elim (nope eq)
... | just ps1 =
  let parent = pr (go (applyMoves mv pa) pe eth d dm)
      child = proc (length ps) ready [] [] (pr (go ch ce [] [] []))
      fP = ctl-frames p (aimed-at a lk) cp
      rp = setProc-rest ps i parent ps1 lk e
             (shift (rested-at r lk) cp (λ ()) (λ _ _ _ _ ())) r
      ap = setProc-aimed ps i parent ps1 e fP a
      wide = snoc-aimed ps1 child ap fnil
  in land eq
       (snoc-rest ps1 child rp (rest-ready refl))
       (aimed-len (sym (trans (spawn-len ps1 child) (cong suc (length-set ps i parent ps1 e))))
         (aimed-widen (≤-step ≤-refl) wide))

emit-both : ∀ h ps i t → emit1 (sys h ps) i ≡ just t →
            Rested ps → AimedPs (length ps) ps →
            Rested (procs t) × Aimed t
emit-both h ps i t eq r a with lookup ps i in lk
... | nothing = ⊥-elim (nope eq)
... | just p with ctl p in cp
... | idle = ⊥-elim (nope eq)
... | ev _ _ _ = ⊥-elim (nope eq)
... | rv _ _ _ = ⊥-elim (nope eq)
... | pr (go done _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (recv _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (spawn _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (seq _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (await _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ignore _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (nignore _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (awaitT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ignoreT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (flushT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ncheckT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ndemonT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (send j x k) env eth d dm) with lookup env (toℕ x)
... | nothing = ⊥-elim (nope eq)
... | just rf with isZeroGrade (residual rf)
... | true = ⊥-elim (nope eq)
... | false with blocked ps j (obj rf) in bk
... | true = ⊥-elim (nope eq)
... | false with kind (checked rf)
... | nothing = ⊥-elim (nope eq)
... | just Kmove =
  setSys lk eq (shift (rested-at r lk) cp (λ ()) (λ _ _ _ _ ()))
    (fit-append (ctl-frames p (aimed-at a lk) cp)
      (fcons (blocked-< ps j (obj rf) bk) fnil)) r a
... | just Kcopy =
  setSys lk eq (shift (rested-at r lk) cp (λ ()) (λ _ _ _ _ ()))
    (fit-append (ctl-frames p (aimed-at a lk) cp)
      (fcons (blocked-< ps j (obj rf) bk) fnil)) r a

recv-both : ∀ h ps i t → recv1 (sys h ps) i ≡ just t →
            Rested ps → AimedPs (length ps) ps →
            Rested (procs t) × Aimed t
recv-both h ps i t eq r a with lookup ps i in lk
... | nothing = ⊥-elim (nope eq)
... | just p with ctl p in cp
... | idle = ⊥-elim (nope eq)
... | ev _ _ _ = ⊥-elim (nope eq)
... | rv _ _ _ = ⊥-elim (nope eq)
... | pr (go done _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (send _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (spawn _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (seq _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (await _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ignore _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (nignore _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (awaitT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ignoreT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (flushT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ncheckT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ndemonT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (recv _ _ _) _ _ _ _) with inbox p
... | msg _ ∷ _ =
  updSys eq (rest-ready refl) (ctl-frames p (aimed-at a lk) cp) r a
... | [] with state p
... | ready =
  updSys eq (rest-waiting refl) (aimed-at a lk) r a
... | waiting = ⊥-elim (nope eq)
... | pstDone = ⊥-elim (nope eq)

await-both : ∀ h ps i t → await1 (sys h ps) i ≡ just t →
             Rested ps → AimedPs (length ps) ps →
             Rested (procs t) × Aimed t
await-both h ps i t eq r a with lookup ps i in lk
... | nothing = ⊥-elim (nope eq)
... | just p with ctl p in cp
... | idle = ⊥-elim (nope eq)
... | ev _ _ _ = ⊥-elim (nope eq)
... | rv _ _ _ = ⊥-elim (nope eq)
... | pr (go done _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (send _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (recv _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (spawn _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (seq _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (await _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ignore _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (nignore _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ignoreT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (flushT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ncheckT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ndemonT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (awaitT τ _) _ _ _ _) with inboxHas (inbox p) τ
... | true = consume-both h ps i τ finishAwait t eq (awaitF τ) r a
... | false with state p
... | ready =
  setStSys eq (λ _ → rest-waiting refl) (ctl-frames p (aimed-at a lk) cp) r a
... | waiting = ⊥-elim (nope eq)
... | pstDone = ⊥-elim (nope eq)

arm-both : ∀ h ps i t → arm1 (sys h ps) i ≡ just t →
           Rested ps → AimedPs (length ps) ps →
           Rested (procs t) × Aimed t
arm-both h ps i t eq r a with lookup ps i in lk
... | nothing = ⊥-elim (nope eq)
... | just p with ctl p in cp
... | idle = ⊥-elim (nope eq)
... | ev _ _ _ = ⊥-elim (nope eq)
... | rv _ _ _ = ⊥-elim (nope eq)
... | pr (go done _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (send _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (recv _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (spawn _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (seq _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (await _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ignore _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (nignore _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (awaitT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (flushT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ncheckT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ndemonT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ignoreT _ _) _ _ _ _) =
  setSys lk eq (shift (rested-at r lk) cp (λ ()) (λ _ _ _ _ ()))
    (ctl-frames p (aimed-at a lk) cp) r a

flush-both : ∀ h ps i t → flush1 (sys h ps) i ≡ just t →
             Rested ps → AimedPs (length ps) ps →
             Rested (procs t) × Aimed t
flush-both h ps i t eq r a with lookup ps i
... | nothing = ⊥-elim (nope eq)
... | just p with ctl p
... | idle = ⊥-elim (nope eq)
... | ev _ _ _ = ⊥-elim (nope eq)
... | rv _ _ _ = ⊥-elim (nope eq)
... | pr (go done _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (send _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (recv _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (spawn _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (seq _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (await _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ignore _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (nignore _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (awaitT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ignoreT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ncheckT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ndemonT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (flushT τ _) _ _ _ _) =
  consume-both h ps i τ finishFlush t eq (flushF τ) r a

npeek-both : ∀ h ps i t → npeek1 (sys h ps) i ≡ just t →
             Rested ps → AimedPs (length ps) ps →
             Rested (procs t) × Aimed t
npeek-both h ps i t eq r a with lookup ps i in lk
... | nothing = ⊥-elim (nope eq)
... | just p with ctl p in cp
... | idle = ⊥-elim (nope eq)
... | ev _ _ _ = ⊥-elim (nope eq)
... | rv _ _ _ = ⊥-elim (nope eq)
... | pr (go done _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (send _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (recv _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (spawn _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (seq _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (await _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ignore _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (nignore _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (awaitT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ignoreT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (flushT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ndemonT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ncheckT τ _) _ _ _ _) with inboxHas (inbox p) τ
... | true = consume-both h ps i τ finishPeek t eq (peekF τ) r a
... | false =
  setSys lk eq (shift (rested-at r lk) cp (λ ()) (λ _ _ _ _ ()))
    (ctl-frames p (aimed-at a lk) cp) r a

ndemon-both : ∀ h ps i t → ndemon1 (sys h ps) i ≡ just t →
              Rested ps → AimedPs (length ps) ps →
              Rested (procs t) × Aimed t
ndemon-both h ps i t eq r a with lookup ps i in lk
... | nothing = ⊥-elim (nope eq)
... | just p with ctl p in cp
... | idle = ⊥-elim (nope eq)
... | ev _ _ _ = ⊥-elim (nope eq)
... | rv _ _ _ = ⊥-elim (nope eq)
... | pr (go done _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (send _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (recv _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (spawn _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (seq _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (await _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ignore _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (nignore _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (awaitT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ignoreT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (flushT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ncheckT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ndemonT _ _) _ _ _ _) =
  setSys lk eq (shift (rested-at r lk) cp (λ ()) (λ _ _ _ _ ()))
    (ctl-frames p (aimed-at a lk) cp) r a

seq-both : ∀ h ps i t → seq1 (sys h ps) i ≡ just t →
           Rested ps → AimedPs (length ps) ps →
           Rested (procs t) × Aimed t
seq-both h ps i t eq r a with lookup ps i in lk
... | nothing = ⊥-elim (nope eq)
... | just p with ctl p in cp
... | idle = ⊥-elim (nope eq)
... | ev _ _ _ = ⊥-elim (nope eq)
... | rv _ _ _ = ⊥-elim (nope eq)
... | pr (go done _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (send _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (recv _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (spawn _ _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (await _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ignore _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (nignore _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (awaitT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ignoreT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (flushT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ncheckT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ndemonT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (seq _ e _) env eth _ _) =
  setSys lk eq (shift (rested-at r lk) cp (λ ()) (λ _ _ _ _ ()))
    (fit-pad eth (ctl-frames p (aimed-at a lk) cp)) r a

bind-both : ∀ h ps i t → bind1 (sys h ps) i ≡ just t →
            Rested ps → AimedPs (length ps) ps →
            Rested (procs t) × Aimed t
bind-both h ps i t eq r a with lookup ps i in lk
... | nothing = ⊥-elim (nope eq)
... | just p with ctl p in cp
... | idle = ⊥-elim (nope eq)
... | ev _ _ _ = ⊥-elim (nope eq)
... | pr _ = ⊥-elim (nope eq)
... | rv _ _ [] = ⊥-elim (nope eq)
... | rv _ _ (ar _ ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (fn _ ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (su ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (mt _ _ _ ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (ca _ _ _ ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (cs _ _ ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (bd _ ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (seg _ ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (saved (go _ _ eth _ _) ∷ []) =
  setSys lk eq (shift (rested-at r lk) cp (λ ()) (λ _ _ _ _ ()))
    (fit-unpad eth (ctl-frames p (aimed-at a lk) cp)) r a
... | rv _ _ (saved (go _ _ _ _ _) ∷ ar _ ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (saved (go _ _ _ _ _) ∷ fn _ ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (saved (go _ _ _ _ _) ∷ su ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (saved (go _ _ _ _ _) ∷ mt _ _ _ ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (saved (go _ _ _ _ _) ∷ ca _ _ _ ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (saved (go _ _ _ _ _) ∷ cs _ _ ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (saved (go _ _ _ _ _) ∷ bd _ ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (saved (go _ _ _ _ _) ∷ saved _ ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (saved (go _ _ _ _ _) ∷ seg _ ∷ _ ∷ _) = ⊥-elim (nope eq)
... | rv rf _ (saved (go k _ eth _ _) ∷ seg _ ∷ []) with openCont k
... | false = ⊥-elim (nope eq)
... | true with replyRoot k
... | false =
  setSys lk eq (shift (rested-at r lk) cp (λ ()) (λ _ _ _ _ ()))
    (fit-unpad eth (ctl-frames p (aimed-at a lk) cp)) r a
... | true with isG1 (checked rf) | count (obj rf) (refsOf (sys h ps)) ≡ᵇ 1
... | true | _ =
  setSys lk eq (shift (rested-at r lk) cp (λ ()) (λ _ _ _ _ ()))
    (fit-unpad eth (ctl-frames p (aimed-at a lk) cp)) r a
... | false | false = ⊥-elim (nope eq)
... | false | true =
  setSys lk eq (shift (rested-at r lk) cp (λ ()) (λ _ _ _ _ ()))
    (fit-unpad eth (ctl-frames p (aimed-at a lk) cp)) r a
