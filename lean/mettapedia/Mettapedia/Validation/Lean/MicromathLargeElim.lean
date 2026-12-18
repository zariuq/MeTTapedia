module

public import Mettapedia.Validation.Lean.MicromathBlocks
public import Mettapedia.Languages.Micromath.LeanModel.LargeElim

/-!
# Compiling large elimination

A proposition of the block fragment with no constructor, or with one
constructor whose fields are propositions, eliminates into every sort `Sort u`:
its recursor has one level parameter, and its motive is `I → Sort u`
(Carneiro, *The Type Theory of Lean*, §5.2).

With one constructor `c`, the recursor is a function and not a proof. Its
value sends the motive, the minor premise `m` and a proof `t` of the
proposition to `m` applied to the proof `false` once for each field. Its
term is the translation of `λ motive m t, m c … c`: the constructor `c`
stands for the proof `false` there (its term is `false`), which keeps the
value an expression that the substitution machinery of the compiler can push
through. That expression is only a way to write the value's term; no Lean
typing of it is used.

The value is in the recursor's type because a proof `t` of the proposition is
`false` (`trunc-only-false`) and because the skeleton, when inhabited, says
that each field holds (`trunc-holds`, `trunc-sum-false`, `trunc-sigma-prop`,
`trunc-sigma-next`). The proof is carried out under the recursor's own level
context; it uses no fact about the level.
-/

@[expose] public section

set_option autoImplicit false

/-! ## The large recursor of a block -/

namespace Mettapedia.Validation.Lean.MicromathBlocks.PropBlock

open Lean4Lean
open Mettapedia.Validation.Lean.MicromathBlocks

variable (P : PropBlock)

/-- `(t : I) → Sort u`, with `u` the recursor's level parameter. -/
def largeMotiveType : VExpr := .forallE P.former (.sort (.param 0))

/-- The binders of the large recursor before the major premise. -/
def largeBinders : List VExpr := P.largeMotiveType :: P.minors

/-- `Π (motive : I → Sort u) minors (t : I), motive t`. -/
def largeRecType : VExpr := piTel (P.largeBinders ++ [P.former]) (.app (.bvar (P.ctors.length + 1)) (.bvar 0))

/-- `f` applied `n` times to `a`. -/
def applyN (f a : VExpr) : Nat → VExpr
  | 0 => f
  | n+1 => .app (applyN f a n) a

/-- The value of the large recursor of a block with one constructor `c` with
`n` fields: `λ motive m t, m c … c`, the constructor standing for the proof
`false` of each field. -/
def largeValue (c : Lean.Name) (n : Nat) : VExpr :=
  lamTel (P.largeBinders ++ [P.former]) (applyN (.bvar 1) (.const c []) n)

/-- The value of the large recursor of a block without constructors:
`λ motive t, t`. Its major premise has no proof, so any body is in the motive. -/
def largeValueEmpty : VExpr := lamTel (P.largeBinders ++ [P.former]) (.bvar 0)

/-- The recursor at its own level parameter. -/
def recAtU : VExpr := .const P.recursor [.param 0]

/-- Below the binders of a computation rule: the large recursor applied to the
motive, the minor premises and the constructor applied to the fields. -/
def largeRuleLhsBody (c : Lean.Name) (fields : List VExpr) : VExpr :=
  .app (applyVars P.recAtU (P.ctors.length + 1) fields.length) (applyVars (.const c []) fields.length 0)

/-- The left side of a computation rule of the large recursor. -/
def largeRuleLhs (c : Lean.Name) (fields : List VExpr) : VExpr :=
  lamTel (P.largeBinders ++ fields) (P.largeRuleLhsBody c fields)

/-- The right side of a computation rule of the large recursor: the minor
premise applied to the fields. -/
def largeRuleRhs (i : Nat) (fields : List VExpr) : VExpr :=
  lamTel (P.largeBinders ++ fields) (P.ruleRhsBody i fields)

/-- The computation rules the constructors determine for the large recursor. -/
def largeRules : List (Lean.Name × Nat × VExpr) :=
  P.ctors.mapIdx fun i cf => (cf.1, cf.2.length, P.largeRuleRhs i cf.2)

/-- Whether the recursor has the K-like reduction: one constructor without fields. -/
def kLike : Bool := match P.ctors with
  | [(_, [])] => true
  | _ => false

end Mettapedia.Validation.Lean.MicromathBlocks.PropBlock

namespace Mettapedia.Validation.Lean.MicromathLargeElim

open Lean4Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.Terms
open Mettapedia.Languages.Micromath.Templates
open Mettapedia.Languages.Micromath.LeanModel
open Mettapedia.Validation.Lean.MicromathCompile
open Mettapedia.Validation.Lean.MicromathBlocks

/-- Micromath terms, as opposed to MM0 terms. -/
abbrev MTerm := Mettapedia.Languages.Micromath.Terms.Term


/-- The parts of a block whose recursor eliminates into every sort that its
questions need: one proposition without parameters, indices or universe
parameters, constructors without recursive arguments, and one recursor with
one level parameter. The questions are built from these and from the export's
own recursor record, whatever it states. -/
def largeOfTypes (b : ArenaInductBlock) : Except String MicromathBlocks.PropBlock := do
  let (t, r) ← match b.types, b.recs with
    | [t], [r] => pure (t, r)
    | [t], _ => throw s!"{t.name}: one recursor is expected"
    | _, _ => throw s!"{b.primaryName}: mutual blocks are outside the fragment"
  unless t.levelParams = [] ∧ t.numParams = 0 ∧ t.numIndices = 0 do
    throw s!"{t.name}: universe parameters, parameters or indices are outside the fragment"
  unless t.type = .sort .zero do throw s!"{t.name}: only propositions are in the fragment"
  let ctors ← ctorsOf t.name b.ctors
  unless t.ctors = ctors.map (·.1) do throw s!"{t.name}: the constructors are not the block's"
  unless r.levelParams.length = 1 do throw s!"{r.name}: a large recursor has one level parameter"
  unless (t.name :: r.name :: ctors.map (·.1)).Nodup ∧
      ∀ cf ∈ ctors, ∀ F ∈ cf.2, ∀ n ∈ r.name :: ctors.map (·.1), mentions n F = false do
    throw s!"{t.name}: the block's names repeat, or a field mentions a constant of the block"
  let P : MicromathBlocks.PropBlock := ⟨t.name, ctors, r.name⟩
  unless P.ctors.length ≤ 1 do throw s!"{r.name}: large elimination with several constructors"
  return P

/-- Read a block whose recursor eliminates into every sort, for its
compilation: the parts its questions need (`largeOfTypes`), and a recursor
record that is the large recursor its constructors determine. The fields'
being propositions is not read here: the typing of the recursor proves it, and
declines otherwise. -/
def largeOfBlock (b : ArenaInductBlock) : Except String MicromathBlocks.PropBlock := do
  let (t, r) ← match b.types, b.recs with
    | [t], [r] => pure (t, r)
    | [t], _ => throw s!"{t.name}: one recursor is expected"
    | _, _ => throw s!"{b.primaryName}: mutual blocks are outside the fragment"
  unless t.levelParams = [] ∧ t.numParams = 0 ∧ t.numIndices = 0 do
    throw s!"{t.name}: universe parameters, parameters or indices are outside the fragment"
  unless t.type = .sort .zero do throw s!"{t.name}: only propositions are in the fragment"
  let ctors ← ctorsOf t.name b.ctors
  unless t.ctors = ctors.map (·.1) do throw s!"{t.name}: the constructors are not the block's"
  unless r.levelParams.length = 1 do throw s!"{r.name}: a large recursor has one level parameter"
  unless (t.name :: r.name :: ctors.map (·.1)).Nodup ∧
      ∀ cf ∈ ctors, ∀ F ∈ cf.2, ∀ n ∈ r.name :: ctors.map (·.1), mentions n F = false do
    throw s!"{t.name}: the block's names repeat, or a field mentions a constant of the block"
  let P : MicromathBlocks.PropBlock := ⟨t.name, ctors, r.name⟩
  unless P.ctors.length ≤ 1 do throw s!"{r.name}: large elimination with several constructors"
  unless r.numParams = 0 ∧ r.numIndices = 0 ∧ r.numMotives = 1 ∧ r.numMinors = P.ctors.length ∧
      r.k = P.kLike do
    throw s!"{r.name}: the recursor's counts or its K flag are not the block's"
  unless r.type = P.largeRecType do throw s!"{r.name}: the recursor's type is not the block's"
  unless r.rules.map (fun ru => (ru.ctor, ru.nfields, ru.rhs)) = P.largeRules do
    throw s!"{r.name}: the computation rules are not the block's"
  return P

/-! ## Typing under binders -/

section Lams

variable {base : Facts} (L : Library base) (T : Lean.Name → Option (Library.Const base L.K.V))
  (PT : Lean.Name → Option (Library.PolyConst base L.K.V)) (C : L.LevelCtx)

theorem trCtxAt_cons {Γ : List VExpr} {g : List MTerm} {A : VExpr} {aT : MTerm}
    (hA : trAt L T PT C Γ.length A = some aT) (hg : trCtxAt L T PT C Γ = some g) :
    trCtxAt L T PT C (A :: Γ) = some (aT :: g) := by
  simp only [trCtxAt, trAt] at hA hg ⊢
  simp [trCtx, hA, hg]

theorem trAt_lam {n : Nat} {A b : VExpr} {aT bT : MTerm} (hA : trAt L T PT C n A = some aT)
    (hb : trAt L T PT C (n + 1) b = some bT) : trAt L T PT C n (.lam A b) = some (lam L.K.V aT bT) := by
  simp only [trAt] at hA hb ⊢
  simp [tr, hA, LevelEnv.under_at, hb]

theorem trAt_pi {n : Nat} {A b : VExpr} {aT bT : MTerm} (hA : trAt L T PT C n A = some aT)
    (hb : trAt L T PT C (n + 1) b = some bT) : trAt L T PT C n (.forallE A b) = some (pi L.K.V aT bT) := by
  simp only [trAt] at hA hb ⊢
  simp [tr, hA, LevelEnv.under_at, hb]

/-- An abstraction of a telescope is in the product of the telescope when its
body is in the body type under the binders. -/
def lamsTyped : (Γ : List VExpr) → (g : List MTerm) → trCtxAt L T PT C Γ = some g →
    (As : List VExpr) → (body ty : VExpr) →
    ((Δ : List VExpr) → (d : List MTerm) → trCtxAt L T PT C Δ = some d →
      Except String ((bT : MTerm) × (tT : MTerm) × (trAt L T PT C Δ.length body = some bT) ×'
        (trAt L T PT C Δ.length ty = some tT) ×' L.Truth (readR L.K.V (sat L.K.V C.R.G d) bT bT tT))) →
    Except String ((vT : MTerm) × (tT : MTerm) × (trAt L T PT C Γ.length (lamTel As body) = some vT) ×'
      (trAt L T PT C Γ.length (piTel As ty) = some tT) ×' L.Truth (readR L.K.V (sat L.K.V C.R.G g) vT vT tT))
  | Γ, g, hg, [], _, _, k => k Γ g hg
  | Γ, g, hg, A :: As, body, ty, k => do
    let ⟨aT, hA⟩ ← trEq L T PT C Γ.length A "a binder type outside the fragment"
    let ⟨vT, tT, hv, ht, ev⟩ ← lamsTyped (A :: Γ) (aT :: g) (trCtxAt_cons L T PT C hA hg) As body ty k
    return ⟨lam L.K.V aT vT, pi L.K.V aT tT, by rw [lamTel_cons]; exact trAt_lam L T PT C hA hv,
      by rw [piTel_cons]; exact trAt_pi L T PT C hA ht, L.lamSame C.R g ev⟩

end Lams

/-! ## The typing of the large recursor -/

section Typing

variable {base : Facts} (L : Library base) (T : Lean.Name → Option (Library.Const base L.K.V))
  (PT : Lean.Name → Option (Library.PolyConst base L.K.V)) (C : L.LevelCtx)
  (M : MenLaws base L.K) (Lg : LargeLaws base L.K)

/-- A proof applied to proofs is the proof: `app(…app(false, x)…, y) = false`. -/
def falseApps : (t : MTerm) → Option (TDeriv base (eqn t (falsity L.K.V)))
  | .sym k => if h : Term.sym k = falsity L.K.V then some (h ▸ .refl _) else none
  | .node f x y =>
    if h : Term.node f x y = app L.K.V x y then do
      let e ← falseApps x
      return (by rw [h]; exact (L.congrBin .app e (.refl y)).trans (L.appFalseAt M y))
    else none

/-- The typing of a closed proposition at the root, as the block fragment
types an application of constants: `F : Prop`. -/
def closedProp (typings : Typings L) (types : Lean.Name → Option VExpr) (F : VExpr) :
    Except String ((FT : MTerm) × L.Truth (mem L.K.V FT (two L.K.V))) := do
  let ⟨ty, FT, _, f⟩ ← spine L T typings types [] [] rfl F
  if hty : ty = .sort .zero then
    have ht : f.t = two L.K.V := same f.ht (by rw [hty]; simp [trAt, tr, sortTerm, levelNat])
    return ⟨FT, L.atRoot (by rw [← ht]; exact f.ev)⟩
  else .error "a field of a proposition with large elimination is not a proposition"

/-- The telescope of closed field types does not depend on the context. -/
def telClosed (tel : List VExpr) (t : MTerm) (ht : telTerm L T tel = some t) (S : MTerm) :
    Option (TDeriv base (eqn (comp L.K.V t S) t)) := do
  let ⟨t1, ht1, u, hu, ev⟩ ← telPush L T M S (fun _ e => e) (fun e k => L.closedPush T L.noPoly S e k) tel 0
  have h1 : t1 = t := same ht1 ht
  have h2 : u = t := same (by rw [mapTel_id] at hu; exact hu) ht
  have e : TDeriv base (eqn (comp L.K.V t1 S) u) := ev
  return by rw [h1, h2] at e; exact e

/-- Below the major premise `t`, the minor premise `m` and the motive: the
minor premise applied to `false` once for each of the fields `Fs` still to be
supplied. `B` is the type of the application so far; `tel` the telescope of
the remaining fields, which holds when truncated. -/
def applyFields (typings : Typings L) (types : Lean.Name → Option VExpr) (c : Lean.Name)
    (d : List MTerm) (hc : trAt L T PT C 3 (.const c []) = some (falsity L.K.V)) :
    (Fs : List VExpr) → (f : MTerm) → (B : VExpr) → (bT : MTerm) → (trAt L T PT C 3 B = some bT) →
    L.Truth (readR L.K.V (sat L.K.V C.R.G d) f f bT) → (tel : MTerm) → telTerm L T Fs = some tel →
    L.Holds (sat L.K.V C.R.G d) (trunc L.K.V tel) →
    Except String ((f' : MTerm) × (B' : VExpr) × (bT' : MTerm) × (trAt L T PT C 3 B' = some bT') ×'
      L.Truth (readR L.K.V (sat L.K.V C.R.G d) f' f' bT'))
  | [], f, B, bT, hB, ev, _, _, _ => .ok ⟨f, B, bT, hB, ev⟩
  | F :: Fs, f, B, bT, hB, ev, tel, _, hTel =>
    match B, hB with
    | .forallE F1 B1, hB => do
      let sp := splitPi L T PT C (A := F1) (B := B1) hB
      let FT := sp.1.1
      let B1T := sp.1.2
      have hpi : bT = pi L.K.V FT B1T := sp.2.2.2
      let ⟨FT0, hP⟩ ← closedProp L T typings types F
      match hr : telTerm L T Fs with
      | none => .error "a field type outside the fragment"
      | some restT =>
      if hFT : FT0 = FT then
        if hs : tel = sigma L.K.V FT restT then
          let hF : L.Truth (readR L.K.V (sat L.K.V C.R.G d) FT FT (two L.K.V)) := hFT ▸ L.citedAt _ hP
          let hTel' : L.Holds (sat L.K.V C.R.G d) (trunc L.K.V (sigma L.K.V FT restT)) := hs ▸ hTel
          let hFi : L.Holds (sat L.K.V C.R.G d) FT := L.truncSigmaProp Lg hF hTel'
          let hf : L.Truth (readR L.K.V (sat L.K.V C.R.G d) f f (pi L.K.V FT B1T)) := hpi ▸ ev
          let r := L.appLet hf hFi
          -- the field's proof `false` substituted in the rest of the type
          let ρ3 := LevelEnv.at C.ρ0 3
          have hc' : tr L.K.V (cs L T PT) ρ3 (.const c []) = some (falsity L.K.V) := hc
          let p ← need (L.instPush T PT ρ3 (.const c []) (falsity L.K.V) hc' B1 0) "substitution outside the fragment"
          if he : p.eT = B1T then
            have hp : trAt L T PT C 3 (B1.inst (.const c []) 0) = some p.t := by
              have := p.ht; simp only [LevelEnv.at_zero] at this; exact this
            let w : TDeriv base (eqn (lett L.K.V (falsity L.K.V) B1T) p.t) := (L.letDef _ B1T).trans (he ▸ p.ev)
            -- the rest of the telescope holds: its family at `false` is itself
            let hNext := L.truncSigmaNext Lg hF hTel'
            let cl ← need (telClosed L T M Fs restT hr (pair L.K.V (falsity L.K.V) (ctxId L.K.V)))
              "a field that depends on another is outside the fragment"
            let hRest : L.Holds (sat L.K.V C.R.G d) (trunc L.K.V restT) :=
              L.retype hNext (L.congrUn .trunc ((L.letDef _ restT).trans cl))
            applyFields typings types c d hc Fs (app L.K.V f (falsity L.K.V)) (B1.inst (.const c []) 0) p.t hp
              (L.retype r w) restT hr hRest
          else .error "substitution in the minor premise's type"
        else .error "the skeleton's telescope is not the fields'"
      else .error "a field's type differs from the minor premise's domain"
    | _, _ => .error "the minor premise has fewer binders than fields"

/-- Below the major premise `t`, the minor premise `m` and the motive (in this
order, innermost first), the value's body `m false … false` is in the motive
at `t`: `t` is `false`, and each field holds. -/
def largeBody (typings : Typings L) (types : Lean.Name → Option VExpr) (c : Lean.Name)
    (fields : List VExpr) (A tel : MTerm) (htel : telTerm L T fields = some tel)
    (hA : A = sum L.K.V tel (falsity L.K.V))
    (Δ : List VExpr) (d : List MTerm) (hd : trCtxAt L T PT C Δ = some d) :
    Except String ((bT : MTerm) × (tT : MTerm) ×
      (trAt L T PT C Δ.length (PropBlock.applyN (.bvar 1) (.const c []) fields.length) = some bT) ×'
      (trAt L T PT C Δ.length (.app (.bvar 2) (.bvar 0)) = some tT) ×'
      L.Truth (readR L.K.V (sat L.K.V C.R.G d) bT bT tT)) := do
  if hΔ : Δ.length = 3 then
    let ⟨_, t0, _, ev0⟩ ← varFull L T PT C Δ d hd 0
    if h0 : t0 = trunc L.K.V A then
      let hmaj : L.Truth (readR L.K.V (sat L.K.V C.R.G d) (lifts L.K.V 0) (lifts L.K.V 0) (trunc L.K.V A)) := h0 ▸ ev0
      let eqt := L.truncOnlyFalse Lg hmaj
      let hT : L.Holds (sat L.K.V C.R.G d) (trunc L.K.V (sum L.K.V tel (falsity L.K.V))) := hA ▸ L.truncHolds Lg hmaj
      let hTel := L.truncSumFalse Lg hT
      let ⟨B, mT, hB, evm⟩ ← varFull L T PT C Δ d hd 1
      have hB3 : trAt L T PT C 3 B = some mT := hΔ ▸ hB
      if hc : trAt L T PT C 3 (.const c []) = some (falsity L.K.V) then
        let ⟨f', B', bT', hB', ev'⟩ ← applyFields L T PT C M Lg typings types c d hc fields (lifts L.K.V 1) B mT hB3
          evm tel htel hTel
        -- the type reached: the motive at the constructor applied to proofs, that is at `false`
        let XT ← match bT' with
          | .node _ _ x => pure x
          | _ => .error "the minor premise's type is not the motive at the constructor"
        if hX : bT' = app L.K.V (lifts L.K.V 2) XT then
          let fa ← need (falseApps L M XT) "the constructor applied to proofs is not a proof"
          let e1 : TDeriv base (eqn bT' (app L.K.V (lifts L.K.V 2) (falsity L.K.V))) :=
            hX ▸ L.congrBin .app (.refl _) fa
          let atT : L.Truth (readE L.K.V (sat L.K.V C.R.G d) (app L.K.V (lifts L.K.V 2) (falsity L.K.V))
              (app L.K.V (lifts L.K.V 2) (lifts L.K.V 0))) :=
            L.appEq (L.reflE _ (lifts L.K.V 2)) (L.symmEq eqt)
          let ev := L.conv atT (L.retype ev' e1)
          if hb : trAt L T PT C Δ.length (PropBlock.applyN (.bvar 1) (.const c []) fields.length) = some f' then
            have ht : trAt L T PT C Δ.length (.app (.bvar 2) (.bvar 0)) =
                some (app L.K.V (lifts L.K.V 2) (lifts L.K.V 0)) := by simp [trAt, tr]
            return ⟨f', _, hb, ht, ev⟩
          else .error "the value's body is another term"
        else .error "the minor premise's type is not the motive at the constructor"
      else .error "the constructor is not a proof"
    else .error "the major premise is not a proof of the proposition"
  else .error "the value's body is below three binders"

/-- The typing of the large recursor of a block with one constructor `c`
whose fields are closed propositions: its value is in its type, under the root
predicate of its level context. -/
def largeRecTyping (typings : Typings L) (types : Lean.Name → Option VExpr) (P : PropBlock) (c : Lean.Name)
    (fields : List VExpr) (A tel : MTerm) (htel : telTerm L T fields = some tel)
    (hA : A = sum L.K.V tel (falsity L.K.V)) :
    Except String ((vT : MTerm) × (tT : MTerm) × (trAt L T PT C 0 (P.largeValue c fields.length) = some vT) ×'
      (trAt L T PT C 0 P.largeRecType = some tT) ×' L.Truth (readR L.K.V C.R.G vT vT tT)) := do
  if hr : P.largeRecType = piTel (P.largeBinders ++ [P.former]) (.app (.bvar 2) (.bvar 0)) then
    let ⟨vT, tT, hv, ht, ev⟩ ← lamsTyped L T PT C [] [] rfl (P.largeBinders ++ [P.former])
      (PropBlock.applyN (.bvar 1) (.const c []) fields.length) (.app (.bvar 2) (.bvar 0))
      (largeBody L T PT C M Lg typings types c fields A tel htel hA)
    return ⟨vT, tT, hv, hr ▸ ht, ev⟩
  else .error s!"{P.recursor}: a large recursor of one constructor is expected"

/-- The typing of the large recursor of a block without constructors: under
the major premise, a member of the truncation of the empty type, anything holds. -/
def largeRecTypingEmpty (P : PropBlock) (A : MTerm) (hA : A = falsity L.K.V) :
    Except String ((vT : MTerm) × (tT : MTerm) × (trAt L T PT C 0 P.largeValueEmpty = some vT) ×'
      (trAt L T PT C 0 P.largeRecType = some tT) ×' L.Truth (readR L.K.V C.R.G vT vT tT)) := do
  if hr : P.largeRecType = piTel (P.largeBinders ++ [P.former]) (.app (.bvar 1) (.bvar 0)) then
    let ⟨vT, tT, hv, ht, ev⟩ ← lamsTyped L T PT C [] [] rfl (P.largeBinders ++ [P.former]) (.bvar 0)
      (.app (.bvar 1) (.bvar 0)) fun Δ d hd => do
        let ⟨_, t0, _, ev0⟩ ← varFull L T PT C Δ d hd 0
        if h0 : t0 = trunc L.K.V A then
          let hmaj : L.Truth (readR L.K.V (sat L.K.V C.R.G d) (lifts L.K.V 0) (lifts L.K.V 0) (trunc L.K.V A)) := h0 ▸ ev0
          let hT : L.Holds (sat L.K.V C.R.G d) (trunc L.K.V (falsity L.K.V)) := hA ▸ L.truncHolds Lg hmaj
          match hty : trAt L T PT C Δ.length (.app (.bvar 1) (.bvar 0)) with
          | some tT => return ⟨lifts L.K.V 0, tT, by simp [trAt, tr], hty, L.truncFalseAbsurd Lg _ _ hT⟩
          | none => .error "the motive at the major premise is outside the fragment"
        else .error "the major premise is not a proof of the proposition"
    return ⟨vT, tT, hv, hr ▸ ht, ev⟩
  else .error s!"{P.recursor}: a large recursor without constructors is expected"

end Typing

/-! ## The computation rule of the large recursor -/

section Iota

variable {base : Facts} (L : Library base) (T : Lean.Name → Option (Library.Const base L.K.V))
  (PT : Lean.Name → Option (Library.PolyConst base L.K.V)) (C : L.LevelCtx)
  (M : MenLaws base L.K) (Lg : LargeLaws base L.K)

/-- An abstraction of a telescope over equal bodies is equal. -/
def lamsEq : (Γ : List VExpr) → (g : List MTerm) → trCtxAt L T PT C Γ = some g →
    (As : List VExpr) → (b b' : VExpr) →
    ((Δ : List VExpr) → (d : List MTerm) → trCtxAt L T PT C Δ = some d →
      Except String ((bT : MTerm) × (bT' : MTerm) × (trAt L T PT C Δ.length b = some bT) ×'
        (trAt L T PT C Δ.length b' = some bT') ×' L.Truth (readE L.K.V (sat L.K.V C.R.G d) bT bT'))) →
    Except String ((t : MTerm) × (t' : MTerm) × (trAt L T PT C Γ.length (lamTel As b) = some t) ×'
      (trAt L T PT C Γ.length (lamTel As b') = some t') ×' L.Truth (readE L.K.V (sat L.K.V C.R.G g) t t'))
  | Γ, g, hg, [], _, _, k => k Γ g hg
  | Γ, g, hg, A :: As, b, b', k => do
    let ⟨aT, hA⟩ ← trEq L T PT C Γ.length A "a binder type outside the fragment"
    let ⟨t, t', ht, ht', ev⟩ ← lamsEq (A :: Γ) (aT :: g) (trCtxAt_cons L T PT C hA hg) As b b' k
    return ⟨lam L.K.V aT t, lam L.K.V aT t', by rw [lamTel_cons]; exact trAt_lam L T PT C hA ht,
      by rw [lamTel_cons]; exact trAt_lam L T PT C hA ht', L.lamEq C.R g (L.reflE _ aT) ev⟩

/-- Beta with the substitution carried out: `app(lam(A, e), x)` is the term of
`b.inst a`, for `e` the term of `b` one binder deeper and `x` that of `a`. -/
def betaPush (d : List MTerm) (k : Nat) {A x e : MTerm} (hx : L.Truth (readR L.K.V (sat L.K.V C.R.G d) x x A))
    (bV : VExpr) (a : VExpr) (ha : trAt L T PT C k a = some x) :
    Except String ((r : MTerm) × (trAt L T PT C k (bV.inst a 0) = some r) ×'
      L.Truth (readE L.K.V (sat L.K.V C.R.G d) (app L.K.V (lam L.K.V A e) x) r)) := do
  let p ← need (L.instPush T PT (LevelEnv.at C.ρ0 k) a x ha bV 0) "substitution outside the fragment"
  if he : p.eT = e then
    have hp : trAt L T PT C k (bV.inst a 0) = some p.t := by
      have := p.ht; simp only [LevelEnv.at_zero] at this; exact this
    let w : TDeriv base (eqn (lett L.K.V x e) p.t) := (L.letDef x e).trans (he ▸ p.ev)
    return ⟨p.t, hp, L.reE (L.betaEq hx) (.refl _) w⟩
  else .error "beta: the abstraction's body is another term"

/-- The parts of a translated abstraction. -/
def splitLam {d : Nat} {A B : VExpr} {t : MTerm} (h : trAt L T PT C d (.lam A B) = some t) :
    {p : MTerm × MTerm // trAt L T PT C d A = some p.1 ∧ trAt L T PT C (d + 1) B = some p.2 ∧
      t = lam L.K.V p.1 p.2} :=
  match hA : trAt L T PT C d A, hB : trAt L T PT C (d + 1) B with
  | some a, some b => ⟨(a, b), rfl, rfl, by
      simp only [trAt, tr, LevelEnv.under_at] at h hA hB; simp [hA, hB] at h; exact h.symm⟩
  | none, _ => absurd h (by simp only [trAt, tr] at hA ⊢; simp [hA])
  | some _, none => absurd h (by simp only [trAt, tr, LevelEnv.under_at] at hA hB ⊢; simp [hA, hB])

/-- An abstraction's parts, when the expression is one. -/
def asLam {k : Nat} : (b : VExpr) → {r : MTerm} → trAt L T PT C k b = some r →
    Except String ((A : VExpr) × (B : VExpr) × (aT : MTerm) × (bT : MTerm) × (trAt L T PT C k A = some aT) ×'
      (trAt L T PT C (k + 1) B = some bT) ×' (r = lam L.K.V aT bT))
  | .lam A B, _, h =>
    let s := splitLam L T PT C h
    .ok ⟨A, B, s.1.1, s.1.2, s.2.1, s.2.2.1, s.2.2.2⟩
  | _, _, _ => .error "an abstraction is expected"

/-- The facts of one field below the rule's binders: the field's variable is
in its proposition, which holds, and the variable is the proof `false`. -/
structure FieldFact (d : List MTerm) where
  FT : MTerm
  j : Nat
  hF : L.Truth (readR L.K.V (sat L.K.V C.R.G d) FT FT (two L.K.V))
  holds : L.Holds (sat L.K.V C.R.G d) FT
  isFalse : L.Truth (readE L.K.V (sat L.K.V C.R.G d) (lifts L.K.V j) (falsity L.K.V))

/-- The facts of the fields `Fs`, whose variables are `j, j-1, …` below the rule's binders. -/
def fieldFacts (typings : Typings L) (types : Lean.Name → Option VExpr) (Δ : List VExpr) (d : List MTerm)
    (hd : trCtxAt L T PT C Δ = some d) : (Fs : List VExpr) → (j : Nat) → Except String (List (FieldFact L C d))
  | [], _ => .ok []
  | F :: Fs, j => do
    let ⟨_, t, _, hx⟩ ← varFull L T PT C Δ d hd j
    let ⟨FT, hP⟩ ← closedProp L T typings types F
    if h : t = FT then
      let hx' : L.Truth (readR L.K.V (sat L.K.V C.R.G d) (lifts L.K.V j) (lifts L.K.V j) FT) := h ▸ hx
      let hF := L.citedAt (sat L.K.V C.R.G d) hP
      let hold := L.inhabited M hF hx'
      let rest ← fieldFacts typings types Δ d hd Fs (j - 1)
      return ⟨FT, j, hF, hold, L.irrelEq hF hx' hold⟩ :: rest
    else .error "a field variable's type is not the field's proposition"

/-- Below the rule's binders, the tuple of proofs `false` is in the telescope
of the fields. -/
def tupleFalse (d : List MTerm) : (Fs : List VExpr) → (facts : List (FieldFact L C d)) → (tel : MTerm) →
    telTerm L T Fs = some tel → Except String ((v : MTerm) × L.Truth (readR L.K.V (sat L.K.V C.R.G d) v v tel))
  | [], _, tel, h => by
      simp only [telTerm, Option.some.injEq] at h
      exact .ok ⟨_, h ▸ L.unitIntro M (sat L.K.V C.R.G d)⟩
  | F :: Fs, f :: facts, tel, h =>
    match hr : telTerm L T Fs, hF : tr L.K.V (cs L T L.noPoly) none F with
    | some restT, some FT => do
      let ⟨v, hv⟩ ← tupleFalse d Fs facts restT hr
      have htel : tel = sigma L.K.V FT restT := by
        simp only [telTerm, hr, hF, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
        exact (Option.some.inj h).symm
      if hFT : f.FT = FT then
        let cl ← need (telClosed L T M Fs restT hr (pair L.K.V (falsity L.K.V) (ctxId L.K.V)))
          "a field that depends on another is outside the fragment"
        let hy : L.Truth (readR L.K.V (sat L.K.V C.R.G d) v v (lett L.K.V (falsity L.K.V) restT)) :=
          L.retype hv ((L.letDef _ restT).trans cl).symm
        let hx : L.Holds (sat L.K.V C.R.G d) FT := hFT ▸ f.holds
        return ⟨_, htel ▸ L.sigmaPair M hx hy⟩
      else .error "a field's proposition is another term"
    | _, _ => .error "a field type outside the fragment"
  | _ :: _, [], _, _ => .error "a field without its facts"

/-- The minor premise applied to proofs `false` is the minor premise applied to
the fields' variables, each of which is `false`. -/
def spineEq (d : List MTerm) : (facts : List (FieldFact L C d)) → (f : MTerm) → (n : Nat) →
    Except String ((l r : MTerm) × L.Truth (readE L.K.V (sat L.K.V C.R.G d) l r))
  | [], f, _ => .ok ⟨f, f, L.reflE _ f⟩
  | facts, f, _ => do
    -- the arguments in application order, the last field outermost
    let rec go : List (FieldFact L C d) → (l r : MTerm) → L.Truth (readE L.K.V (sat L.K.V C.R.G d) l r) →
        (l' : MTerm) × (r' : MTerm) × L.Truth (readE L.K.V (sat L.K.V C.R.G d) l' r')
      | [], l, r, e => ⟨l, r, e⟩
      | x :: xs, l, r, e =>
        go xs (app L.K.V l (falsity L.K.V)) (app L.K.V r (lifts L.K.V x.j)) (L.appEq e (L.symmEq x.isFalse))
    let ⟨l, r, e⟩ := go facts f f (L.reflE _ f)
    return ⟨l, r, e⟩

/-- Below the binders of the computation rule (the fields, innermost first,
then the minor premise and the motive), the recursor at its level applied to
the motive, the minor premise and the constructor applied to the fields is the
minor premise applied to the fields: the recursor's term is its value, three
beta steps reach the minor premise applied to proofs `false`, and each field's
variable is `false`. -/
def largeIotaBody (typings : Typings L) (types : Lean.Name → Option VExpr) (P : PropBlock) (c : Lean.Name)
    (fields : List VExpr) (A tel : MTerm) (htel : telTerm L T fields = some tel)
    (hA : A = sum L.K.V tel (falsity L.K.V)) (val : MTerm)
    (hval : trAt L T PT C 0 (P.largeValue c fields.length) = some val)
    (Δ : List VExpr) (d : List MTerm) (hd : trCtxAt L T PT C Δ = some d) :
    Except String ((bT : MTerm) × (bT' : MTerm) × (trAt L T PT C Δ.length (P.largeRuleLhsBody c fields) = some bT) ×'
      (trAt L T PT C Δ.length (P.ruleRhsBody 0 fields) = some bT') ×' L.Truth (readE L.K.V (sat L.K.V C.R.G d) bT bT')) := do
  let n := fields.length
  unless P.ctors.length = 1 do .error s!"{P.recursor}: a large recursor of one constructor is expected"
  if hΔ : Δ.length = n + 2 then
    match hl : trAt L T PT C Δ.length (P.largeRuleLhsBody c fields),
        hr : trAt L T PT C Δ.length (P.ruleRhsBody 0 fields) with
    | some lT, some rT => do
      -- the recursor's term is its value at the formal level, weakened
      let pc ← need (PT P.recursor) s!"{P.recursor}: not a polymorphic constant of the table"
      let recT ← need (trAt L T PT C (n + 2) P.recAtU) s!"{P.recursor}: its use outside the fragment"
      let args := Args.ofList 1 (C.ps.take 1)
      let Xp := args.packed L.K.V
      let ⟨v', pv⟩ ← need (L.evalAt args pc.term.val) s!"{P.recursor}: its value outside the fragment"
      if hrec : recT = liftN L.K.V (n + 2) (.node pc.term.val Xp Xp) ∧ v' = val ∧ pc.term.val = val then
        let e0 : TDeriv base (eqn (.node val Xp Xp) val) := by
          have := (TDeriv.appToEqn pv).symm; rw [hrec.2.1, hrec.2.2] at this; exact this
        let ⟨vd, hvd, e2⟩ ← need (liftRoot L T PT C d (n + 2) (P.largeValue c n) val hval (n + 2) (Nat.le_refl _))
          s!"{P.recursor}: its value below the rule's binders"
        let recEq : TDeriv base (eqn recT vd) := by
          rw [hrec.1, hrec.2.2]; exact (L.liftNCongr e0 (n + 2)).trans e2
        -- the value is three abstractions
        let ⟨_, E1V, mT, E1, _, _, hvdl⟩ ← asLam L T PT C (P.largeValue c n) hvd
        let ⟨_, tm, _, hm⟩ ← varFull L T PT C Δ d hd (n + 1)
        if hmT : tm = mT then
          have hmv : trAt L T PT C (n + 2) (.bvar (n + 1)) = some (lifts L.K.V (n + 1)) := by simp [trAt, tr]
          let ⟨r1, hr1, b1⟩ ← betaPush L T PT C d (n + 2) (e := E1) (hmT ▸ hm) E1V (.bvar (n + 1)) hmv
          -- the minor premise
          let ⟨_, E2V, miT, E2, _, _, hr1l⟩ ← asLam L T PT C (E1V.inst (.bvar (n + 1)) 0) hr1
          let ⟨_, tmi, _, hmi⟩ ← varFull L T PT C Δ d hd n
          if hmiT : tmi = miT then
            have hmiv : trAt L T PT C (n + 2) (.bvar n) = some (lifts L.K.V n) := by simp [trAt, tr]
            let ⟨r2, hr2, b2⟩ ← betaPush L T PT C d (n + 2) (e := E2) (hmiT ▸ hmi) E2V (.bvar n) hmiv
            -- the major premise
            let ⟨_, E3V, IT, E3, _, _, hr2l⟩ ← asLam L T PT C (E2V.inst (.bvar n) 0) hr2
            -- the constructor applied to the fields is a proof of the proposition
            let facts ← fieldFacts L T PT C M typings types Δ d hd fields (n - 1)
            let ⟨tup, htup⟩ ← tupleFalse L T C M d fields facts tel htel
            let hTrunc : L.Holds (sat L.K.V C.R.G d) (trunc L.K.V A) :=
              hA ▸ L.truncIntro M (L.sumInl M (falsity L.K.V) htup)
            let cV := applyVars (.const c []) n 0
            match hcv : trAt L T PT C (n + 2) cV with
            | none => .error s!"{c}: its application to the fields"
            | some cT =>
            if hcT : cT = appsF L n 0 ∧ IT = trunc L.K.V A then
              let fa := appsFalse L M n 0
              let hx : L.Truth (readR L.K.V (sat L.K.V C.R.G d) cT cT IT) := by
                rw [hcT.1, hcT.2]; exact L.reR hTrunc fa.symm fa.symm (.refl _)
              let ⟨r3, _, b3⟩ ← betaPush L T PT C d (n + 2) (e := E3) hx E3V cV hcv
              -- the minor premise applied to proofs, then to the fields' variables
              let ⟨l, r, e⟩ ← spineEq L C d facts (lifts L.K.V n) n
              if hfin : lT = app L.K.V (app L.K.V (app L.K.V recT (lifts L.K.V (n + 1))) (lifts L.K.V n)) cT ∧
                  r3 = l ∧ r = rT then
                let g := sat L.K.V C.R.G d
                let e1 : L.Truth (readE L.K.V g lT
                    (app L.K.V (app L.K.V (app L.K.V vd (lifts L.K.V (n + 1))) (lifts L.K.V n)) cT)) := by
                  rw [hfin.1]
                  exact L.appEq (L.appEq (L.appEq (L.reE (L.reflE g recT) (.refl _) recEq) (L.reflE g _))
                    (L.reflE g _)) (L.reflE g _)
                have hvd' : vd = lam L.K.V mT E1 := hvdl
                have hr1' : r1 = lam L.K.V miT E2 := hr1l
                have hr2' : r2 = lam L.K.V IT E3 := hr2l
                let e2 : L.Truth (readE L.K.V g
                    (app L.K.V (app L.K.V (app L.K.V vd (lifts L.K.V (n + 1))) (lifts L.K.V n)) cT)
                    (app L.K.V (app L.K.V r1 (lifts L.K.V n)) cT)) := by
                  rw [hvd']; exact L.appEq (L.appEq b1 (L.reflE g _)) (L.reflE g _)
                let e3 : L.Truth (readE L.K.V g (app L.K.V (app L.K.V r1 (lifts L.K.V n)) cT) (app L.K.V r2 cT)) := by
                  rw [hr1']; exact L.appEq b2 (L.reflE g _)
                let e4 : L.Truth (readE L.K.V g (app L.K.V r2 cT) r3) := by rw [hr2']; exact b3
                let e5 : L.Truth (readE L.K.V g r3 rT) := by rw [hfin.2.1, ← hfin.2.2]; exact e
                return ⟨lT, rT, hl, hr, L.transEq (L.transEq (L.transEq (L.transEq e1 e2) e3) e4) e5⟩
              else .error s!"{c}: the computation rule's sides are other terms"
            else .error s!"{c}: the constructor's application is not a proof"
          else .error "the minor premise's type is not the value's second domain"
        else .error "the motive's type is not the value's domain"
      else .error s!"{P.recursor}: its term is not its value at the formal level"
    | _, _ => .error "the computation rule's sides outside the fragment"
  else .error "the computation rule's body is below its binders"

/-- The computation rule of the large recursor of a block with one
constructor: its two sides are equal under the root predicate of the
recursor's level context. -/
def largeIota (typings : Typings L) (types : Lean.Name → Option VExpr) (P : PropBlock) (c : Lean.Name)
    (fields : List VExpr) (A tel : MTerm) (htel : telTerm L T fields = some tel)
    (hA : A = sum L.K.V tel (falsity L.K.V)) (val : MTerm)
    (hval : trAt L T PT C 0 (P.largeValue c fields.length) = some val) :
    Except String ((l : MTerm) × (r : MTerm) × (trAt L T PT C 0 (P.largeRuleLhs c fields) = some l) ×'
      (trAt L T PT C 0 (P.largeRuleRhs 0 fields) = some r) ×' L.Truth (readE L.K.V C.R.G l r)) :=
  lamsEq L T PT C [] [] rfl (P.largeBinders ++ fields) (P.largeRuleLhsBody c fields) (P.ruleRhsBody 0 fields)
    (largeIotaBody L T PT C M typings types P c fields A tel htel hA val hval)

end Iota


/-! ## The laws, read from the library proof -/

/-- The laws of large elimination, proved by the library proof and checked
against their templates. -/
def largeLaws (B : Mettapedia.Languages.Micromath.Setup.Base) (K : Kit B.facts) :
    Except String (LargeLaws B.facts K) := do
  let cands := (B.slots.toList.filter fun c => c.out == K.V.cst .truth && c.x == 0 && c.y == 1).map (·.f)
  let r := MicromathLibrary.rule B K cands
  return { onlyFalse := ← r Laws.truncOnlyFalse, holds := ← r Laws.truncHolds, sumFalse := ← r Laws.truncSumFalse
           sigmaProp := ← r Laws.truncSigmaProp, sigmaNext := ← r Laws.truncSigmaNext
           absurd := ← r Laws.truncFalseAbsurd }

/-! ## A block with large elimination -/

section Block

variable {base : Facts} (L : Library base) (M : MenLaws base L.K)

/-- The table with the proposition and its constructors: the proposition is the
truncation of its skeleton, and each constructor is the proof `false`. The
recursor is not in it: with large elimination it is a polymorphic constant. -/
def extendLarge (T : Lean.Name → Option (Library.Const base L.K.V)) (P : PropBlock) (fc : Library.Const base L.K.V) :
    Lean.Name → Option (Library.Const base L.K.V) :=
  fun c => if c = P.name then some fc else if c ∈ P.ctors.map (·.1) then some (proofConst L M) else T c

/-- The parts of a block with large elimination that its compilation needs:
the extended table, the skeleton, the one constructor's telescope, and the
typings of the proposition and of its constructors. -/
structure LargeParts (P : PropBlock) where
  table : Lean.Name → Option (Library.Const base L.K.V)
  A : MTerm
  hI : tr L.K.V (cs L table L.noPoly) none P.former = some (trunc L.K.V A)
  tel : MTerm
  htel : telTerm L table (P.ctors.headD (P.name, [])).2 = some tel
  hA : A = sum L.K.V tel (falsity L.K.V)
  typings : List (Lean.Name × Typing L)

/-- Extend the table with a block of one constructor and prove the typings of
its proposition and constructor. -/
def largeParts (T : Lean.Name → Option (Library.Const base L.K.V)) (P : PropBlock) :
    Except String (LargeParts L P) := do
  let (_, fields) ← match P.ctors with
    | [cf] => pure cf
    | _ => .error s!"{P.recursor}: a large recursor of one constructor is expected"
  match hA : sumTerm L T (P.ctors.map (·.2)) with
  | none => .error s!"{P.name}: a field type is outside the fragment"
  | some A =>
    let T' := extendLarge L M T P (formerConst L T M (P.ctors.map (·.2)) A hA)
    match hA' : sumTerm L T' (P.ctors.map (·.2)), hI : tr L.K.V (cs L T' L.noPoly) none P.former,
        htel : telTerm L T' (P.ctors.headD (P.name, [])).2 with
    | some A', some IT, some tel =>
      if h : A' = A ∧ IT = trunc L.K.V A ∧ A = sum L.K.V tel (falsity L.K.V) then
        let hI' : tr L.K.V (cs L T' L.noPoly) none P.former = some (trunc L.K.V A) := h.2.1 ▸ hI
        let hA'' : sumTerm L T' (P.ctors.map (·.2)) = some A := h.1 ▸ hA'
        let ctors ← ctorTypings L T' M P A hI' hA'' 0 P.ctors (by simp)
        let _ := fields
        return ⟨T', A, hI', tel, htel, h.2.2, (P.name, ⟨_, _, formerTyping L M A⟩) :: ctors⟩
      else .error s!"{P.name}: the skeleton depends on the block's own constants"
    | _, _, _ => .error s!"{P.name}: the skeleton is outside the fragment"

/-- Extend the table with a proposition without constructors, and prove its
typing: it is the truncation of the empty type. -/
def emptyParts (T : Lean.Name → Option (Library.Const base L.K.V)) (P : PropBlock) :
    Except String ((Lean.Name → Option (Library.Const base L.K.V)) × ((A : MTerm) × (A = falsity L.K.V) ×'
      List (Lean.Name × Typing L))) := do
  match hA : sumTerm L T (P.ctors.map (·.2)) with
  | none => .error s!"{P.name}: the skeleton is outside the fragment"
  | some A =>
    if hA0 : A = falsity L.K.V then
      let T' := extendLarge L M T P (formerConst L T M (P.ctors.map (·.2)) A hA)
      return ⟨T', A, hA0, [(P.name, ⟨_, _, formerTyping L M A⟩)]⟩
    else .error s!"{P.name}: a proposition without constructors is expected"

end Block

end Mettapedia.Validation.Lean.MicromathLargeElim
