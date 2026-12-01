------------------------------------------------------------------------
-- B4d. `drive` keeps every process's roots empty.
--
-- `Bare ps` says each process in `ps` has `roots ≡ []`. `lowerIn`
-- boots that way (entry, console, input port): `MuroBeam.Port.boot-bare`.
-- `drive-bare` says that a run which starts `Bare` returns `Bare`.
-- The steps it takes are a wrapper or `collect`. `setProc` and
-- `recv1` do not write roots, `done1` clears the actor's roots,
-- `consume` does `dropRefs` and `collect` does `filterKeep`, and
-- both send `[]` to `[]`. `eval1` only installs a control
-- (`Quiet.evalTm-i`, `Quiet.evalRet-i`: every success is
-- `setProc`). A meeting keeps `final`: `settle` and `pending` run
-- `observe` and `stepDone`, then write the wrapper system back
-- onto `base`. `takeMail` is the `d-recv` step in `Death.stepRecv`,
-- and the affine `Kept` departure for that append is
-- `docs/RUNTIME-BOOK.md`.
--
-- The `PStep*` reading is false. `recv-fills` is a `p-lift` of v0
-- `recv` on a `pstDone`, `idle` process with one inbox message, and
-- the message moves into `roots` while state and control stay.
-- `enabled` of that process is `nothing` (`MuroBeam.Port.fill-off`),
-- so `drive` does not take the step. `alloc` has the same shape.
-- `drive-console-roots` is the console instance: pid 1 of every
-- console layout `drive` returns still has `roots ≡ []`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}

module MuroBeam.Roots where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (toℕ)
open import Data.List.Base using (List; []; _∷_; _++_; map; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)

open import MuroBeam.Lib using (lookup; update; ⊥; ⊥-elim)
open import MuroBeam.Collect using (collect; clean; filterKeep; step-recv)
open import MuroBeam.Emit using (ran)
open import MuroBeam.Event using (Event)
open import Muro.Grade using (pt; inf)
open import MuroBeam.Grade using (isG1; isZeroGrade; kind; Kmove; Kcopy; selfKept)
open import MuroBeam.Heap using (Ref; ref; obj; checked; residual; nat; Obj; cell; live; count)
open import MuroBeam.PSyntax using
  ( done; send; recv; spawn; seq; await; ignore; nignore
  ; awaitT; ignoreT; flushT; ncheckT; ndemonT
  ; go; flight; applyMoves; replyRoot )
open import MuroBeam.PRun using
  ( _>>=_; placeholder; splitGo; blocked; wake; setCtlSt; consume; scrubProc; dropRefs
  ; pullCtl; hasTag; deadInCtl; inboxHas; finishAwait; finishFlush; finishPeek
  ; openCont
  ; spawn1; emit1; deliver1; recv1; await1; arm1; flush1; npeek1; ndemon1
  ; seq1; bind1; done1
  ; PStep; p-lift )
open import MuroBeam.Process using
  ( Sys; sys; procs; Proc; proc; state; ctl; roots; inbox; Msg; msg
  ; ready; waiting; Ctl; idle; ev; rv; pr
  ; Frame; ar; fn; su; mt; ca; cs; bd; saved; seg
  ; setProc; post; eval1; refsOf )
  renaming (done to pstDone; recv to v0recv)
open import MuroBeam.Quiet using (evalTm-i; evalRet-i)
open import MuroBeam.Sched using
  ( K; k-deliver; k-seq; k-bind; k-spawn; k-emit; k-await; k-arm
  ; k-flush; k-npeek; k-ndemon; k-recv; k-done; k-eval
  ; emitK; drive; Drove; drv; final; addEvs; drive-next
  ; next-halt; next-step; next-meet; next-block
  ; drive-halt-true; popK; settle
  ; deliver-ran; eval-ran; spawn-ran; emit-ran; recv-ran; done-ran
  ; await-ran; arm-ran; flush-ran; npeek-ran; ndemon-ran; seq-ran; bind-ran )

------------------------------------------------------------------------
-- Every process has an empty root list.
------------------------------------------------------------------------

data Bare : List Proc → Set where
  bnil  : Bare []
  bcons : ∀ {p ps} → roots p ≡ [] → Bare ps → Bare (p ∷ ps)

just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj refl = refl

bare-at : ∀ {ps i p} → Bare ps → lookup ps i ≡ just p → roots p ≡ []
bare-at {[]} b ()
bare-at {q ∷ _} {zero} {p} (bcons r _) lk = subst (λ z → roots z ≡ []) (just-inj lk) r
bare-at {_ ∷ ps} {suc i} (bcons _ b) lk = bare-at b lk

nope : ∀ {A : Set} {t : A} → nothing ≡ just t → ⊥
nope ()

land : ∀ {h qs t} → just (sys h qs) ≡ just t → Bare qs → Bare (procs t)
land refl b = b

setProc-bare : ∀ ps i c ps' → setProc ps i c ≡ just ps' → Bare ps → Bare ps'
setProc-bare [] i c ps' () b
setProc-bare (p ∷ ps) zero c .(record p { ctl = c } ∷ ps) refl (bcons r b) = bcons r b
setProc-bare (p ∷ ps) (suc i) c ps' eq (bcons r b) with setProc ps i c in e
setProc-bare (p ∷ ps) (suc i) c ps' () (bcons r b) | nothing
setProc-bare (p ∷ ps) (suc i) c .(p ∷ qs) refl (bcons r b) | just qs =
  bcons r (setProc-bare ps i c qs e b)

setCtlSt-bare : ∀ ps i c st ps' → setCtlSt ps i c st ≡ just ps' → Bare ps → Bare ps'
setCtlSt-bare [] i c st ps' () b
setCtlSt-bare (p ∷ ps) zero c st .(record p { ctl = c ; state = st } ∷ ps) refl (bcons r b) =
  bcons r b
setCtlSt-bare (p ∷ ps) (suc i) c st ps' eq (bcons r b) with setCtlSt ps i c st in e
setCtlSt-bare (p ∷ ps) (suc i) c st ps' () (bcons r b) | nothing
setCtlSt-bare (p ∷ ps) (suc i) c st .(p ∷ qs) refl (bcons r b) | just qs =
  bcons r (setCtlSt-bare ps i c st qs e b)

update-bare : ∀ ps i q ps' → update i q ps ≡ just ps' → roots q ≡ [] → Bare ps → Bare ps'
update-bare [] i q ps' () rq b
update-bare (p ∷ ps) zero q .(q ∷ ps) refl rq (bcons _ b) = bcons rq b
update-bare (p ∷ ps) (suc i) q ps' eq rq (bcons r b) with update i q ps in e
update-bare (p ∷ ps) (suc i) q ps' () rq (bcons r b) | nothing
update-bare (p ∷ ps) (suc i) q .(p ∷ qs) refl rq (bcons r b) | just qs =
  bcons r (update-bare ps i q qs e rq b)

snoc-bare : ∀ ps q → Bare ps → roots q ≡ [] → Bare (ps ++ q ∷ [])
snoc-bare [] q bnil rq = bcons rq bnil
snoc-bare (p ∷ ps) q (bcons r b) rq = bcons r (snoc-bare ps q b rq)

setJ : ∀ {h ps i c t} → (setProc ps i c >>= λ ps' → just (sys h ps')) ≡ just t →
       Bare ps → Bare (procs t)
setJ {h} {ps} {i} {c} {t} eq b with setProc ps i c in e
... | nothing = ⊥-elim (nope eq)
... | just qs = land eq (setProc-bare ps i c qs e b)

setStJ : ∀ {h ps i c st t} →
         (setCtlSt ps i c st >>= λ ps' → just (sys h ps')) ≡ just t →
         Bare ps → Bare (procs t)
setStJ {h} {ps} {i} {c} {st} {t} eq b with setCtlSt ps i c st in e
... | nothing = ⊥-elim (nope eq)
... | just qs = land eq (setCtlSt-bare ps i c st qs e b)

updKeep : ∀ {h ps i q t} → (update i q ps >>= λ ps' → just (sys h ps')) ≡ just t →
          roots q ≡ [] → Bare ps → Bare (procs t)
updKeep {h} {ps} {i} {q} {t} eq rq b with update i q ps in e
... | nothing = ⊥-elim (nope eq)
... | just qs = land eq (update-bare ps i q qs e rq b)

-- `dropRefs` and `filterKeep` send `[]` to `[]`.
scrub-empty : ∀ τ ph p → roots p ≡ [] → roots (scrubProc τ ph p) ≡ []
scrub-empty τ ph p eq = subst (λ rs → dropRefs τ rs ≡ []) (sym eq) refl

map-scrub : ∀ τ ph ps → Bare ps → Bare (map (scrubProc τ ph) ps)
map-scrub τ ph [] bnil = bnil
map-scrub τ ph (p ∷ ps) (bcons r b) = bcons (scrub-empty τ ph p r) (map-scrub τ ph ps b)

clean-empty : ∀ p → roots p ≡ [] → roots (clean p) ≡ []
clean-empty p eq = subst (λ rs → filterKeep rs ≡ []) (sym eq) refl

map-clean : ∀ ps → Bare ps → Bare (map clean ps)
map-clean [] bnil = bnil
map-clean (p ∷ ps) (bcons r b) = bcons (clean-empty p r) (map-clean ps b)

collect-bare : ∀ s → Bare (procs s) → Bare (procs (collect s))
collect-bare (sys _ ps) b = map-clean ps b

post-roots : ∀ p r → roots (post p r) ≡ roots p
post-roots p r = refl

wake-roots : ∀ p → roots (wake p) ≡ roots p
wake-roots p with state p
... | waiting = refl
... | ready   = refl
... | pstDone = refl

wake-empty : ∀ q r → roots q ≡ [] → roots (wake (post q r)) ≡ []
wake-empty q r eq = trans (wake-roots (post q r)) (trans (post-roots q r) eq)

------------------------------------------------------------------------
-- One wrapper. The case splits follow `MuroBeam.PRun`.
------------------------------------------------------------------------

spawn-bare : ∀ h ps i t → spawn1 (sys h ps) i ≡ just t → Bare ps → Bare (procs t)
spawn-bare h ps i t eq b with lookup ps i
... | nothing = ⊥-elim (nope eq)
... | just p with ctl p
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
...   | nothing = ⊥-elim (nope eq)
...   | just (ce , pe , mv) with setProc ps i (pr (go (applyMoves mv pa) pe eth d dm)) in e
...     | nothing = ⊥-elim (nope eq)
...     | just ps1 =
  land eq (snoc-bare ps1 (proc (length ps) ready [] [] (pr (go ch ce [] [] [])))
             (setProc-bare ps i (pr (go (applyMoves mv pa) pe eth d dm)) ps1 e b) refl)

emit-bare : ∀ h ps i t → emit1 (sys h ps) i ≡ just t → Bare ps → Bare (procs t)
emit-bare h ps i t eq b with lookup ps i
... | nothing = ⊥-elim (nope eq)
... | just p with ctl p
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
...   | nothing = ⊥-elim (nope eq)
...   | just r with isZeroGrade (residual r)
...     | true = ⊥-elim (nope eq)
...     | false with blocked ps j (obj r)
...       | true = ⊥-elim (nope eq)
...       | false with kind (checked r)
...         | nothing = ⊥-elim (nope eq)
...         | just Kmove = setJ eq b
...         | just Kcopy = setJ eq b

deliver-bare : ∀ h ps i t → deliver1 (sys h ps) i ≡ just t → Bare ps → Bare (procs t)
deliver-bare h ps i t eq b with lookup ps i
... | nothing = ⊥-elim (nope eq)
... | just p with pullCtl (ctl p)
...   | nothing = ⊥-elim (nope eq)
...   | just (flight j r , c1) with setProc ps i c1 in e1
...     | nothing = ⊥-elim (nope eq)
...     | just ps1 with lookup ps1 j in lk2
...       | nothing = ⊥-elim (nope eq)
...       | just q with hasTag (obj r) (deadInCtl (ctl q))
...         | true = land eq (setProc-bare ps i c1 ps1 e1 b)
...         | false =
  updKeep eq (wake-empty q r (bare-at (setProc-bare ps i c1 ps1 e1 b) lk2))
    (setProc-bare ps i c1 ps1 e1 b)

recv-bare : ∀ h ps i t → recv1 (sys h ps) i ≡ just t → Bare ps → Bare (procs t)
recv-bare h ps i t eq b with lookup ps i in lk
... | nothing = ⊥-elim (nope eq)
... | just p with ctl p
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
...   | msg _ ∷ _ = updKeep eq (bare-at b lk) b
...   | [] with state p
...     | ready = updKeep eq (bare-at b lk) b
...     | waiting = ⊥-elim (nope eq)
...     | pstDone = ⊥-elim (nope eq)

consume-bare : ∀ h ps i τ finish t →
               consume (sys h ps) i τ finish ≡ just t → Bare ps → Bare (procs t)
consume-bare h ps i τ finish t eq b
  with lookup (map (scrubProc τ (placeholder h)) ps) i
... | nothing = ⊥-elim (nope eq)
... | just p1 with finish τ (ctl p1)
... | nothing = ⊥-elim (nope eq)
... | just c' with setCtlSt (map (scrubProc τ (placeholder h)) ps) i c' ready in e
... | nothing = ⊥-elim (nope eq)
... | just ps2 =
  land eq (setCtlSt-bare (map (scrubProc τ (placeholder h)) ps) i c' ready ps2 e
             (map-scrub τ (placeholder h) ps b))

await-bare : ∀ h ps i t → await1 (sys h ps) i ≡ just t → Bare ps → Bare (procs t)
await-bare h ps i t eq b with lookup ps i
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
... | pr (go (ignoreT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (flushT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ncheckT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ndemonT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (awaitT τ _) _ _ _ _) with inboxHas (inbox p) τ
...   | true = consume-bare h ps i τ finishAwait t eq b
...   | false with state p
...     | ready = setStJ eq b
...     | waiting = ⊥-elim (nope eq)
...     | pstDone = ⊥-elim (nope eq)

arm-bare : ∀ h ps i t → arm1 (sys h ps) i ≡ just t → Bare ps → Bare (procs t)
arm-bare h ps i t eq b with lookup ps i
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
... | pr (go (flushT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ncheckT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ndemonT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ignoreT _ _) _ _ _ _) = setJ eq b

flush-bare : ∀ h ps i t → flush1 (sys h ps) i ≡ just t → Bare ps → Bare (procs t)
flush-bare h ps i t eq b with lookup ps i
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
... | pr (go (flushT τ _) _ _ _ _) = consume-bare h ps i τ finishFlush t eq b

npeek-bare : ∀ h ps i t → npeek1 (sys h ps) i ≡ just t → Bare ps → Bare (procs t)
npeek-bare h ps i t eq b with lookup ps i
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
... | pr (go (flushT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ndemonT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ncheckT τ _) _ _ _ _) with inboxHas (inbox p) τ
...   | true = consume-bare h ps i τ finishPeek t eq b
...   | false = setJ eq b

ndemon-bare : ∀ h ps i t → ndemon1 (sys h ps) i ≡ just t → Bare ps → Bare (procs t)
ndemon-bare h ps i t eq b with lookup ps i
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
... | pr (go (flushT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ncheckT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go (ndemonT _ _) _ _ _ _) = setJ eq b

seq-bare : ∀ h ps i t → seq1 (sys h ps) i ≡ just t → Bare ps → Bare (procs t)
seq-bare h ps i t eq b with lookup ps i
... | nothing = ⊥-elim (nope eq)
... | just p with ctl p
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
... | pr (go (seq _ _ _) _ _ _ _) = setJ eq b

done-bare : ∀ h ps i t → done1 (sys h ps) i ≡ just t → Bare ps → Bare (procs t)
done-bare h ps i t eq b with lookup ps i
... | nothing = ⊥-elim (nope eq)
... | just p with ctl p
... | idle = ⊥-elim (nope eq)
... | ev _ _ _ = ⊥-elim (nope eq)
... | rv _ _ _ = ⊥-elim (nope eq)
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
... | pr (go (ndemonT _ _) _ _ _ _) = ⊥-elim (nope eq)
... | pr (go done _ _ _ _) = updKeep eq refl b

bind-bare : ∀ h ps i t → bind1 (sys h ps) i ≡ just t → Bare ps → Bare (procs t)
bind-bare h ps i t eq b with lookup ps i
... | nothing = ⊥-elim (nope eq)
... | just p with ctl p
... | idle = ⊥-elim (nope eq)
... | ev _ _ _ = ⊥-elim (nope eq)
... | pr _ = ⊥-elim (nope eq)
... | rv _ _ [] = ⊥-elim (nope eq)
... | rv _ _ ((ar _) ∷ _) = ⊥-elim (nope eq)
... | rv _ _ ((fn _) ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (su ∷ _) = ⊥-elim (nope eq)
... | rv _ _ ((mt _ _ _) ∷ _) = ⊥-elim (nope eq)
... | rv _ _ ((ca _ _ _) ∷ _) = ⊥-elim (nope eq)
... | rv _ _ ((cs _ _) ∷ _) = ⊥-elim (nope eq)
... | rv _ _ ((bd _) ∷ _) = ⊥-elim (nope eq)
... | rv _ _ ((seg _) ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (saved (go _ _ _ _ _) ∷ []) = setJ eq b
... | rv _ _ (saved (go _ _ _ _ _) ∷ (ar _) ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (saved (go _ _ _ _ _) ∷ (fn _) ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (saved (go _ _ _ _ _) ∷ su ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (saved (go _ _ _ _ _) ∷ (mt _ _ _) ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (saved (go _ _ _ _ _) ∷ (ca _ _ _) ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (saved (go _ _ _ _ _) ∷ (cs _ _) ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (saved (go _ _ _ _ _) ∷ (bd _) ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (saved (go _ _ _ _ _) ∷ (saved _) ∷ _) = ⊥-elim (nope eq)
... | rv _ _ (saved (go _ _ _ _ _) ∷ seg _ ∷ _ ∷ _) = ⊥-elim (nope eq)
... | rv r _ (saved (go k _ _ _ _) ∷ seg _ ∷ []) with openCont k
...   | false = ⊥-elim (nope eq)
...   | true with replyRoot k
...     | false = setJ eq b
...     | true with isG1 (checked r) | count (obj r) (refsOf (sys h ps)) ≡ᵇ 1
...       | true | _ = setJ eq b
...       | false | false = ⊥-elim (nope eq)
...       | false | true = setJ eq b

-- `eval1` installs a control. The term cases live in `Quiet`.
eval-bare : ∀ h ps i t → eval1 (sys h ps) i ≡ just t → Bare ps → Bare (procs t)
eval-bare h ps i t eq b with lookup ps i
... | nothing = ⊥-elim (nope eq)
... | just p with ctl p
... | idle = ⊥-elim (nope eq)
... | ev e env k = setProc-bare ps i (proj₁ sx) (procs t) (proj₂ sx) b
  where sx = evalTm-i h ps i e env k t eq
... | rv r env k = setProc-bare ps i (proj₁ sx) (procs t) (proj₂ sx) b
  where sx = evalRet-i h ps i r env k t eq
... | pr _ = ⊥-elim (nope eq)

-- The wrapper `emitK` names. `*-ran` turns the `Run` equality into
-- the operation equality without unfolding the emitter.
step-bare : ∀ {s i t es} (k : K) → Bare (procs s) →
            emitK s i k ≡ just (ran t es) → Bare (procs t)
step-bare {sys h ps} {i} {t} {es} k-deliver b eq =
  deliver-bare h ps i t (deliver-ran {h} {ps} {i} {t} {es} eq) b
step-bare {sys h ps} {i} {t} {es} k-seq b eq =
  seq-bare h ps i t (seq-ran {h} {ps} {i} {t} {es} eq) b
step-bare {sys h ps} {i} {t} {es} k-bind b eq =
  bind-bare h ps i t (bind-ran {h} {ps} {i} {t} {es} eq) b
step-bare {sys h ps} {i} {t} {es} k-spawn b eq =
  spawn-bare h ps i t (spawn-ran {h} {ps} {i} {t} {es} eq) b
step-bare {sys h ps} {i} {t} {es} k-emit b eq =
  emit-bare h ps i t (emit-ran {h} {ps} {i} {t} {es} eq) b
step-bare {sys h ps} {i} {t} {es} k-await b eq =
  await-bare h ps i t (await-ran {h} {ps} {i} {t} {es} eq) b
step-bare {sys h ps} {i} {t} {es} k-arm b eq =
  arm-bare h ps i t (arm-ran {h} {ps} {i} {t} {es} eq) b
step-bare {sys h ps} {i} {t} {es} k-flush b eq =
  flush-bare h ps i t (flush-ran {h} {ps} {i} {t} {es} eq) b
step-bare {sys h ps} {i} {t} {es} k-npeek b eq =
  npeek-bare h ps i t (npeek-ran {h} {ps} {i} {t} {es} eq) b
step-bare {sys h ps} {i} {t} {es} k-ndemon b eq =
  ndemon-bare h ps i t (ndemon-ran {h} {ps} {i} {t} {es} eq) b
step-bare {sys h ps} {i} {t} {es} k-recv b eq =
  recv-bare h ps i t (recv-ran {h} {ps} {i} {t} {es} eq) b
step-bare {sys h ps} {i} {t} {es} k-done b eq =
  done-bare h ps i t (done-ran {h} {ps} {i} {t} {es} eq) b
step-bare {sys h ps} {i} {t} {es} k-eval b eq =
  eval-bare h ps i t (eval-ran {h} {ps} {i} {t} {es} eq) b

add-final : ∀ es d → final (addEvs es d) ≡ final d
add-final es (drv _ _ _ _ _) = refl

-- Fuel induction on `DriveNext`. Zero fuel returns `s`. A halt
-- collects. A wrapper step preserves `Bare` and the continuation is
-- the smaller fuel. A meeting keeps `s`. A block keeps `s`.
drive-bare : ∀ n c ms v s → Bare (procs s) →
             Bare (procs (final (proj₁ (drive n c ms v s))))
drive-bare zero c ms v s b = b
drive-bare (suc n) c ms v s b with drive-next c ms v s
... | next-halt ad =
  subst (λ d → Bare (procs (final d)))
    (sym (cong proj₁ (drive-halt-true n c ms v s ad)))
    (collect-bare s b)
... | next-step i k t es ek _ ms1 v1 tie =
  subst (λ d → Bare (procs (final d))) (sym (tie n))
    (subst (λ u → Bare (procs u))
       (sym (add-final (es ++ proj₂ (settle t (popK i k) ms))
              (proj₁ (drive n (suc i) ms1 v1 t))))
       (drive-bare n (suc i) ms1 v1 t (step-bare k b ek)))
... | next-meet ms1 extra tie =
  subst (λ d → Bare (procs (final d))) (sym (tie n))
    (subst (λ u → Bare (procs u))
       (sym (add-final extra (proj₁ (drive n c ms1 v s))))
       (drive-bare n c ms1 v s b))
... | next-block same _ =
  subst (λ u → Bare (procs u)) (sym (same n)) b

------------------------------------------------------------------------
-- v0 `recv` fills roots. The process is `pstDone` and `idle`, so no
-- wrapper is enabled. `drive` of this system halts and collects;
-- `drive-bare` covers that run. This step is not one `drive` takes.
------------------------------------------------------------------------

r0 : Ref
r0 = ref zero (pt inf) (pt inf) (selfKept (pt inf))

fillH : List Obj
fillH = cell (nat zero) live ∷ []

fillP : Proc
fillP = proc zero pstDone [] (msg r0 ∷ []) idle

fillSys : Sys
fillSys = sys fillH (fillP ∷ [])

filledP : Proc
filledP = record fillP { roots = roots fillP ++ r0 ∷ [] ; inbox = [] }

filled : Sys
filled = sys fillH (filledP ∷ [])

recv-fills : v0recv fillSys zero ≡ just filled
recv-fills = refl

fill-step : PStep fillSys filled
fill-step = p-lift (step-recv {s = fillSys} {i = zero} {t = filled} recv-fills)

fill-bare : Bare (procs fillSys)
fill-bare = bcons refl bnil

fill-roots : roots filledP ≡ r0 ∷ []
fill-roots = refl
