------------------------------------------------------------------------
-- `eval1` installs a control whose flights are the continuation's.
-- Kept apart from `MuroBeam.Flight`: a `setSys` here shares no
-- constraint pool with the other wrappers.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module MuroBeam.Ev where

open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Fin.Base using (toℕ)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (zero; suc; _≡ᵇ_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

open import MuroBeam.BTm using
  ( BTm; Arm; arm; gvar; gtyp; glam; gpi; gapp; gze; gsu; gmatch; gref; gcon; gcase )
open import MuroBeam.Grade using (isG1)
open import MuroBeam.Heap using
  ( obj; checked; nat; suc↑; clo; con; spendRef )
open import MuroBeam.Lib using (lookup; ⊥-elim; _≢_)
open import MuroBeam.PSyntax using (done; go)
open import MuroBeam.PRun using (_>>=_)
open import MuroBeam.Process using
  ( Sys; sys; procs; ctl; idle; ev; rv; pr
  ; Frame; ar; fn; su; mt; ca; cs; bd; saved; seg
  ; setProc; eval1; evalTm; evalRet; useVar; beta; onMatch; onCase; pickArms
  ; install; pass; payloadAt; lookupDef; refsOf
  ; predComp; bindExact; anyG1; badG1 )
open import MuroBeam.Seal using
  ( Fit; flightsFrames; flightsCtl; AimedPs; Aimed; Rest; Rested )
open import MuroBeam.Flight using
  ( setSys; shift; nope; rested-at; aimed-at; ctl-frames )

------------------------------------------------------------------------
-- `eval1` only installs a control. New frames carry no flights, and
-- `saved` is not resumed here, so the continuation's flights are the
-- new control's flights.
------------------------------------------------------------------------

passJ : ∀ {A : Set} b (m : Maybe A) {t} → pass b m ≡ just t → m ≡ just t
passJ true m eq = eq
passJ false m ()

from-install : ∀ h ps i c t →
               install h ps i c ≡ just t →
               (setProc ps i c >>= λ ps' → just (sys h ps')) ≡ just t
from-install h ps i c t eq with setProc ps i c
... | nothing = ⊥-elim (nope eq)
... | just _ = eq

install-both : ∀ {h' c c0} ps i p t →
               lookup ps i ≡ just p →
               ctl p ≡ c0 →
               idle ≢ c0 →
               (∀ n env d dm → pr (go {n} done env [] d dm) ≢ c0) →
               install h' ps i c ≡ just t →
               Rest p →
               Fit (length ps) (flightsCtl c) →
               Rested ps → AimedPs (length ps) ps →
               Rested (procs t) × Aimed t
install-both {h' = h'} ps i p t lk cp ni nd eq rp f r a =
  setSys lk (from-install h' ps i _ t eq) (shift rp cp ni nd) f r a

useVar-fit : ∀ {c0} h ps i p env k ix mr t →
             lookup ps i ≡ just p →
             ctl p ≡ c0 →
             idle ≢ c0 →
             (∀ n env' d dm → pr (go {n} done env' [] d dm) ≢ c0) →
             useVar h ps i env k ix mr ≡ just t →
             Rest p →
             Fit (length ps) (flightsFrames k) →
             Rested ps → AimedPs (length ps) ps →
             Rested (procs t) × Aimed t
useVar-fit h ps i p env k ix nothing t lk cp ni nd () rp f r a
useVar-fit h ps i p env k ix (just rf) t lk cp ni nd eq rp f r a
  with spendRef rf
... | nothing = ⊥-elim (nope eq)
... | just r' with payloadAt h (obj rf)
... | nothing = ⊥-elim (nope eq)
... | just (nat _) =
  install-both ps i p t lk cp ni nd eq rp f r a
... | just (suc↑ _) with isG1 (checked r')
...   | true  = install-both ps i p t lk cp ni nd (passJ _ _ eq) rp f r a
...   | false = install-both ps i p t lk cp ni nd eq rp f r a
useVar-fit h ps i p env k ix (just rf) t lk cp ni nd eq rp f r a
  | just r' | just (clo _ _) with isG1 (checked r')
...   | true  = install-both ps i p t lk cp ni nd (passJ _ _ eq) rp f r a
...   | false = install-both ps i p t lk cp ni nd eq rp f r a
useVar-fit h ps i p env k ix (just rf) t lk cp ni nd eq rp f r a
  | just r' | just (con _ _) with isG1 (checked r')
...   | true  = install-both ps i p t lk cp ni nd (passJ _ _ eq) rp f r a
...   | false = install-both ps i p t lk cp ni nd eq rp f r a

evalTm-fit : ∀ {n} h ps i p (e : BTm n) env k t →
             lookup ps i ≡ just p →
             ctl p ≡ ev e env k →
             evalTm h ps i e env k ≡ just t →
             Rest p →
             Fit (length ps) (flightsFrames k) →
             Rested ps → AimedPs (length ps) ps →
             Rested (procs t) × Aimed t
evalTm-fit h ps i p (gvar x) env k t lk cp eq rp f r a =
  useVar-fit h ps i p env k (toℕ x) (lookup env (toℕ x)) t lk cp
    (λ ()) (λ _ _ _ _ ()) eq rp f r a
evalTm-fit h ps i p (gtyp _) env k t lk cp eq rp f r a =
  install-both ps i p t lk cp (λ ()) (λ _ _ _ _ ()) eq rp f r a
evalTm-fit h ps i p (gpi _ _ _) env k t lk cp eq rp f r a =
  install-both ps i p t lk cp (λ ()) (λ _ _ _ _ ()) eq rp f r a
evalTm-fit h ps i p (glam _ _ _) env k t lk cp eq rp f r a =
  install-both ps i p t lk cp (λ ()) (λ _ _ _ _ ()) (passJ _ _ eq) rp f r a
evalTm-fit h ps i p (gapp _ _) env k t lk cp eq rp f r a =
  install-both ps i p t lk cp (λ ()) (λ _ _ _ _ ()) eq rp f r a
evalTm-fit h ps i p gze env k t lk cp eq rp f r a =
  install-both ps i p t lk cp (λ ()) (λ _ _ _ _ ()) eq rp f r a
evalTm-fit h ps i p (gsu _) env k t lk cp eq rp f r a =
  install-both ps i p t lk cp (λ ()) (λ _ _ _ _ ()) eq rp f r a
evalTm-fit h ps i p (gmatch _ _ _) env k t lk cp eq rp f r a =
  install-both ps i p t lk cp (λ ()) (λ _ _ _ _ ()) eq rp f r a
evalTm-fit h ps i p (gcon _ []) env k t lk cp eq rp f r a =
  install-both ps i p t lk cp (λ ()) (λ _ _ _ _ ()) eq rp f r a
evalTm-fit h ps i p (gcon _ (_ ∷ _)) env k t lk cp eq rp f r a =
  install-both ps i p t lk cp (λ ()) (λ _ _ _ _ ()) eq rp f r a
evalTm-fit h ps i p (gcase _ _) env k t lk cp eq rp f r a =
  install-both ps i p t lk cp (λ ()) (λ _ _ _ _ ()) eq rp f r a
evalTm-fit h ps i p (gref d) env k t lk cp eq rp f r a with lookupDef k d
... | just _  = install-both ps i p t lk cp (λ ()) (λ _ _ _ _ ()) eq rp f r a
... | nothing = ⊥-elim (nope eq)

beta-fit : ∀ {c0} h ps i p ra rf env k t →
           lookup ps i ≡ just p →
           ctl p ≡ c0 →
           idle ≢ c0 →
           (∀ n env' d dm → pr (go {n} done env' [] d dm) ≢ c0) →
           beta h ps i ra rf env k ≡ just t →
           Rest p →
           Fit (length ps) (flightsFrames k) →
           Rested ps → AimedPs (length ps) ps →
           Rested (procs t) × Aimed t
beta-fit h ps i p ra rf env k t lk cp ni nd eq rp f r a
  with payloadAt h (obj rf)
... | just (clo envC (_ , glam c _ body)) =
  install-both ps i p t lk cp ni nd
    (passJ (not (anyG1 envC)) _
      (passJ (not (badG1 c (obj ra) (refsOf (sys h ps)))) _ eq))
    rp f r a
... | just (clo _ (_ , gvar _)) = ⊥-elim (nope eq)
... | just (clo _ (_ , gtyp _)) = ⊥-elim (nope eq)
... | just (clo _ (_ , gpi _ _ _)) = ⊥-elim (nope eq)
... | just (clo _ (_ , gapp _ _)) = ⊥-elim (nope eq)
... | just (clo _ (_ , gze)) = ⊥-elim (nope eq)
... | just (clo _ (_ , gsu _)) = ⊥-elim (nope eq)
... | just (clo _ (_ , gmatch _ _ _)) = ⊥-elim (nope eq)
... | just (clo _ (_ , gref _)) = ⊥-elim (nope eq)
... | just (clo _ (_ , gcon _ _)) = ⊥-elim (nope eq)
... | just (clo _ (_ , gcase _ _)) = ⊥-elim (nope eq)
... | just (nat _) = ⊥-elim (nope eq)
... | just (suc↑ _) = ⊥-elim (nope eq)
... | just (con _ _) = ⊥-elim (nope eq)
... | nothing = ⊥-elim (nope eq)

onMatch-fit : ∀ {c0 n} h ps i p r env (e z : BTm n) s k mv t →
              lookup ps i ≡ just p →
              ctl p ≡ c0 →
              idle ≢ c0 →
              (∀ n' env' d dm → pr (go {n'} done env' [] d dm) ≢ c0) →
              onMatch h ps i r env e z s k mv ≡ just t →
              Rest p →
              Fit (length ps) (flightsFrames k) →
              Rested ps → AimedPs (length ps) ps →
              Rested (procs t) × Aimed t
onMatch-fit h ps i p r env e z s k (just (nat zero)) t lk cp ni nd eq rp f ra rb =
  install-both ps i p t lk cp ni nd eq rp f ra rb
onMatch-fit h ps i p r env e z s k (just (nat (suc _))) t lk cp ni nd () rp f ra rb
onMatch-fit h ps i p r env e z s k (just (suc↑ _)) t lk cp ni nd eq rp f ra rb =
  install-both ps i p t lk cp ni nd (passJ _ _ eq) rp f ra rb
onMatch-fit h ps i p r env e z s k (just (clo _ _)) t lk cp ni nd () rp f ra rb
onMatch-fit h ps i p r env e z s k (just (con _ _)) t lk cp ni nd () rp f ra rb
onMatch-fit h ps i p r env e z s k nothing t lk cp ni nd () rp f ra rb

pickArms-fit : ∀ {c0 n} h ps i p r env (e : BTm n) (as : List (Arm n)) k tg rs t →
               lookup ps i ≡ just p →
               ctl p ≡ c0 →
               idle ≢ c0 →
               (∀ n' env' d dm → pr (go {n'} done env' [] d dm) ≢ c0) →
               pickArms h ps i r env e as k tg rs ≡ just t →
               Rest p →
               Fit (length ps) (flightsFrames k) →
               Rested ps → AimedPs (length ps) ps →
               Rested (procs t) × Aimed t
pickArms-fit h ps i p r env e [] k tg rs t lk cp ni nd () rp f ra rb
pickArms-fit h ps i p r env e (arm atag binds body ∷ rest) k tg rs t lk cp ni nd eq rp f ra rb
  with atag ≡ᵇ tg | bindExact binds (predComp env e) rs env
... | false | _ =
  pickArms-fit h ps i p r env e rest k tg rs t lk cp ni nd eq rp f ra rb
... | true | nothing = ⊥-elim (nope eq)
... | true | just _ =
  install-both ps i p t lk cp ni nd (passJ _ _ eq) rp f ra rb

onCase-fit : ∀ {c0 n} h ps i p r env (e : BTm n) as k mv t →
             lookup ps i ≡ just p →
             ctl p ≡ c0 →
             idle ≢ c0 →
             (∀ n' env' d dm → pr (go {n'} done env' [] d dm) ≢ c0) →
             onCase h ps i r env e as k mv ≡ just t →
             Rest p →
             Fit (length ps) (flightsFrames k) →
             Rested ps → AimedPs (length ps) ps →
             Rested (procs t) × Aimed t
onCase-fit h ps i p r env e as k nothing t lk cp ni nd () rp f ra rb
onCase-fit h ps i p r env e as k (just (nat _)) t lk cp ni nd () rp f ra rb
onCase-fit h ps i p r env e as k (just (suc↑ _)) t lk cp ni nd () rp f ra rb
onCase-fit h ps i p r env e as k (just (clo _ _)) t lk cp ni nd () rp f ra rb
onCase-fit h ps i p r env e as k (just (con tg rs)) t lk cp ni nd eq rp f ra rb =
  pickArms-fit h ps i p r env e as k tg rs t lk cp ni nd eq rp f ra rb

evalRet-fit : ∀ {c0} h ps i p r env k t →
              lookup ps i ≡ just p →
              ctl p ≡ c0 →
              idle ≢ c0 →
              (∀ n env' d dm → pr (go {n} done env' [] d dm) ≢ c0) →
              evalRet h ps i r env k ≡ just t →
              Rest p →
              Fit (length ps) (flightsFrames k) →
              Rested ps → AimedPs (length ps) ps →
              Rested (procs t) × Aimed t
evalRet-fit h ps i p r env [] t lk cp ni nd () rp f ra rb
evalRet-fit h ps i p r env (ar _ ∷ k) t lk cp ni nd eq rp f ra rb =
  install-both ps i p t lk cp ni nd eq rp f ra rb
evalRet-fit h ps i p r env (fn rf ∷ k) t lk cp ni nd eq rp f ra rb =
  beta-fit h ps i p r rf env k t lk cp ni nd eq rp f ra rb
evalRet-fit h ps i p r env (su ∷ k) t lk cp ni nd eq rp f ra rb =
  install-both ps i p t lk cp ni nd eq rp f ra rb
evalRet-fit h ps i p r env (mt e z s ∷ k) t lk cp ni nd eq rp f ra rb =
  onMatch-fit h ps i p r env e z s k (payloadAt h (obj r)) t lk cp ni nd eq rp f ra rb
evalRet-fit h ps i p r env (ca _ _ [] ∷ k) t lk cp ni nd eq rp f ra rb =
  install-both ps i p t lk cp ni nd eq rp f ra rb
evalRet-fit h ps i p r env (ca _ _ (_ ∷ _) ∷ k) t lk cp ni nd eq rp f ra rb =
  install-both ps i p t lk cp ni nd eq rp f ra rb
evalRet-fit h ps i p r env (cs e as ∷ k) t lk cp ni nd eq rp f ra rb =
  onCase-fit h ps i p r env e as k (payloadAt h (obj r)) t lk cp ni nd eq rp f ra rb
evalRet-fit h ps i p r env (bd _ ∷ k) t lk cp ni nd eq rp f ra rb =
  install-both ps i p t lk cp ni nd eq rp f ra rb
evalRet-fit h ps i p r env (saved _ ∷ k) t lk cp ni nd () rp f ra rb
evalRet-fit h ps i p r env (seg _ ∷ k) t lk cp ni nd () rp f ra rb

eval-both : ∀ h ps i t → eval1 (sys h ps) i ≡ just t →
            Rested ps → AimedPs (length ps) ps →
            Rested (procs t) × Aimed t
eval-both h ps i t eq r a with lookup ps i in lk
... | nothing = ⊥-elim (nope eq)
... | just p with ctl p in cp
... | idle = ⊥-elim (nope eq)
... | ev e env k =
  evalTm-fit h ps i p e env k t lk cp eq
    (rested-at r lk) (ctl-frames p (aimed-at a lk) cp) r a
... | rv rf env k =
  evalRet-fit h ps i p rf env k t lk cp (λ ()) (λ _ _ _ _ ()) eq
    (rested-at r lk) (ctl-frames p (aimed-at a lk) cp) r a
... | pr _ = ⊥-elim (nope eq)

