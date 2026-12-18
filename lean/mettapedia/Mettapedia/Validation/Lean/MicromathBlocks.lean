module

public import Mettapedia.Validation.Lean.MicromathCompile
public import Mettapedia.Languages.Micromath.LeanModel.Menagerie

/-!
# Compiling propositions with small elimination and no recursive arguments

An inductive block of this fragment is one proposition `I : Prop` with no
parameters and no indices, whose constructors take no argument of type `I`,
and whose recursor eliminates only into `Prop`. Its exported recursor type
and computation rules are determined by its constructors (`PropBlock`); the
reader accepts a block exactly when they are.

The model (Carneiro, *The Type Theory of Lean*, §5): the skeleton `A` is the
sum of the constructors' telescopes, each a chain of dependent pairs ending in
the unit type `true`, and the sum of no constructors is the empty type
`false`. The proposition is the truncation `‖A‖`; its constructors and its
recursor are proofs, so they denote `false`. The translation is an untrusted
producer: the questions are the typing of every constant of the block and
every computation rule, stated from the export, and each is proved here with
one law instance per inference.

Admission is a separate, checked precondition. The compiler compiles a block
only after Lean's admission (the shared pass `admitInductBlocks5aAux`)
accepts it, so a forged recursor record or a block that is not strictly
positive is refused there. A certificate shows that the questions hold in the
model; it does not replace admission.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.MicromathBlocks

open Lean4Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.Terms
open Mettapedia.Languages.Micromath.Templates
open Mettapedia.Languages.Micromath.LeanModel
open Mettapedia.Validation.Lean.MicromathCompile

/-- Micromath terms, as opposed to MM0 terms. -/
abbrev MTerm := Mettapedia.Languages.Micromath.Terms.Term

/-! ## The block of a list of constructors -/

/-- `Π As, b`. -/
def piTel (As : List VExpr) (b : VExpr) : VExpr := As.foldr .forallE b

/-- `λ As, b`. -/
def lamTel (As : List VExpr) (b : VExpr) : VExpr := As.foldr .lam b

/-- `f` applied to the variables `bvar (k+n-1), …, bvar k`. -/
def applyVars (f : VExpr) : (n k : Nat) → VExpr
  | 0, _ => f
  | n+1, k => .app (applyVars f n (k+1)) (.bvar k)

/-- A proposition with small elimination and no recursive arguments: its name,
its constructors with the types of their fields, and its recursor. -/
structure PropBlock where
  name : Lean.Name
  ctors : List (Lean.Name × List VExpr)
  recursor : Lean.Name

/-- The minor premise of constructor `c`, below the motive and `j` minors:
`Π fields, motive (c fields)`. -/
def minorType (j : Nat) (c : Lean.Name) (fields : List VExpr) : VExpr :=
  piTel fields (.app (.bvar (fields.length + j)) (applyVars (.const c []) fields.length 0))

theorem piTel_cons (A : VExpr) (As : List VExpr) (b : VExpr) : piTel (A :: As) b = .forallE A (piTel As b) := rfl
theorem lamTel_cons (A : VExpr) (As : List VExpr) (b : VExpr) : lamTel (A :: As) b = .lam A (lamTel As b) := rfl

namespace PropBlock

variable (P : PropBlock)

/-- The proposition. -/
def former : VExpr := .const P.name []

/-- The type of a constructor with these fields. -/
def ctorType (fields : List VExpr) : VExpr := piTel fields P.former

/-- `(t : I) → Prop`. -/
def motiveType : VExpr := .forallE P.former (.sort .zero)

/-- The minor premises, in order. -/
def minors : List VExpr := P.ctors.mapIdx fun j cf => minorType j cf.1 cf.2

/-- The binders of the recursor before the major premise. -/
def recBinders : List VExpr := P.motiveType :: P.minors

/-- `Π motive minors (t : I), motive t`. -/
def recType : VExpr := piTel (P.recBinders ++ [P.former]) (.app (.bvar (P.ctors.length + 1)) (.bvar 0))

/-- The binders of the computation rule of a constructor with these fields. -/
def ruleBinders (fields : List VExpr) : List VExpr := P.recBinders ++ fields

/-- Below the rule's binders: the recursor applied to the motive, the minor
premises and the constructor applied to the fields. -/
def ruleLhsBody (c : Lean.Name) (fields : List VExpr) : VExpr :=
  .app (applyVars (.const P.recursor []) (P.ctors.length + 1) fields.length) (applyVars (.const c []) fields.length 0)

/-- Below the rule's binders: minor premise `i` applied to the fields. -/
def ruleRhsBody (i : Nat) (fields : List VExpr) : VExpr :=
  applyVars (.bvar (fields.length + (P.ctors.length - 1 - i))) fields.length 0

/-- The left side of the computation rule: `λ motive minors fields, rec motive minors (c fields)`. -/
def ruleLhs (c : Lean.Name) (fields : List VExpr) : VExpr := lamTel (P.ruleBinders fields) (P.ruleLhsBody c fields)

/-- The right side of the computation rule of constructor `i`: the minor premise applied to the fields. -/
def ruleRhs (i : Nat) (fields : List VExpr) : VExpr := lamTel (P.ruleBinders fields) (P.ruleRhsBody i fields)

end PropBlock

/-! ## The fragment -/

/-- Whether an expression mentions a constant. -/
def mentions (c : Lean.Name) : VExpr → Bool
  | .const d _ => d == c
  | .app f a => mentions c f || mentions c a
  | .lam A b => mentions c A || mentions c b
  | .forallE A b => mentions c A || mentions c b
  | _ => false

/-- The `n` binder types of a product and its body. -/
def unPi : Nat → VExpr → Option (List VExpr × VExpr)
  | 0, e => some ([], e)
  | n+1, .forallE A b => do let (As, body) ← unPi n b; return (A :: As, body)
  | _+1, _ => none

/-- The constructors of a block of the fragment, with their fields. -/
def ctorsOf (I : Lean.Name) : List ArenaCtorClaim → Except String (List (Lean.Name × List VExpr))
  | [] => .ok []
  | c :: cs =>
    if c.levelParams = [] ∧ c.numParams = 0 ∧ c.induct = I then
      match unPi c.numFields c.type with
      | some (fields, body) =>
        if body = .const I [] then
          if ∀ F ∈ fields, mentions I F = false then
            (ctorsOf I cs).map ((c.name, fields) :: ·)
          else .error s!"{c.name}: recursive arguments are outside the fragment"
        else .error s!"{c.name}: the constructor's result is not {I}"
      | none => .error s!"{c.name}: the type has fewer binders than fields"
    else .error s!"{c.name}: universe parameters or parameters are outside the fragment"

/-- The computation rules a block's constructors determine: constructor, number
of fields, right side. -/
def PropBlock.rules (P : PropBlock) : List (Lean.Name × Nat × VExpr) :=
  P.ctors.mapIdx fun i cf => (cf.1, cf.2.length, P.ruleRhs i cf.2)

/-- The parts of a block that its translation needs: one proposition without
parameters, indices or universe parameters, constructors without recursive
arguments, and one recursor with small elimination. The questions are built
from these and from the export's own recursor record, whatever it states. -/
def PropBlock.ofTypes (b : ArenaInductBlock) : Except String PropBlock :=
  match b.types, b.recs with
  | [t], [r] =>
    if t.levelParams = [] ∧ t.numParams = 0 ∧ t.numIndices = 0 then
      if t.type = .sort .zero then
        match ctorsOf t.name b.ctors with
        | .ok ctors =>
          if t.ctors = ctors.map (·.1) then
            if r.levelParams = [] then
              if (t.name :: r.name :: ctors.map (·.1)).Nodup ∧
                  ∀ cf ∈ ctors, ∀ F ∈ cf.2, ∀ n ∈ r.name :: ctors.map (·.1), mentions n F = false then
                .ok ⟨t.name, ctors, r.name⟩
              else .error s!"{t.name}: the block's names repeat, or a field mentions a constant of the block"
            else .error s!"{r.name}: large elimination is outside the fragment"
          else .error s!"{t.name}: the constructors are not the block's"
        | .error e => .error e
      else .error s!"{t.name}: only propositions are in the fragment"
    else .error s!"{t.name}: universe parameters, parameters or indices are outside the fragment"
  | [t], _ => .error s!"{t.name}: one recursor is expected"
  | _, _ => .error s!"{b.primaryName}: mutual blocks are outside the fragment"

/-- Read an inductive block of the fragment, or say why it is outside: its
recursor record must be the one its constructors determine. -/
def PropBlock.ofBlock (b : ArenaInductBlock) : Except String PropBlock :=
  match PropBlock.ofTypes b, b.recs with
  | .ok P, [r] =>
    if r.numParams = 0 ∧ r.numIndices = 0 ∧ r.numMotives = 1 ∧ r.numMinors = P.ctors.length ∧ r.k = false then
      if r.type = P.recType then
        if r.rules.map (fun ru => (ru.ctor, ru.nfields, ru.rhs)) = P.rules then .ok P
        else .error s!"{r.name}: the computation rules are not the block's"
      else .error s!"{r.name}: the recursor's type is not the block's"
    else .error s!"{r.name}: the recursor's counts are not the block's"
  | .ok P, _ => .error s!"{P.name}: one recursor is expected"
  | .error e, _ => .error e

/-! ## The skeleton -/

variable {base : Facts} (L : Library base) (T : Lean.Name → Option (Library.Const base L.K.V))

/-- The level context of a block: no level parameters and no guard. -/
abbrev mono : L.LevelCtx := ⟨none, L.trueRoot, [], 0, fun _ => none, .zero, none⟩

/-- A translation in the empty level environment, with its equation, or an explanation. -/
def trEqM (e : VExpr) (msg : String) : Except String {t : MTerm // tr L.K.V (cs L T L.noPoly) none e = some t} :=
  if h : (tr L.K.V (cs L T L.noPoly) none e).isSome then .ok ⟨_, (Option.some_get h).symm⟩ else .error msg

/-- The term of a telescope: dependent pairs ending in `true`. -/
def telTerm : List VExpr → Option MTerm
  | [] => some L.K.V.T
  | A :: As => do return sigma L.K.V (← tr L.K.V (cs L T L.noPoly) none A) (← telTerm As)

/-- The term of the sum of telescopes, ending in `false`. -/
def sumTerm : List (List VExpr) → Option MTerm
  | [] => some (falsity L.K.V)
  | tel :: rest => do return sum L.K.V (← telTerm L T tel) (← sumTerm rest)

/-- The parts of a translated sum. -/
def splitSum {tel : List VExpr} {rest : List (List VExpr)} {A : MTerm} (h : sumTerm L T (tel :: rest) = some A) :
    {p : MTerm × MTerm // telTerm L T tel = some p.1 ∧ sumTerm L T rest = some p.2 ∧ A = sum L.K.V p.1 p.2} :=
  match ha : telTerm L T tel, hr : sumTerm L T rest with
  | some a, some r => ⟨(a, r), rfl, rfl, by simp [sumTerm, ha, hr] at h; exact h.symm⟩
  | none, _ => absurd h (by simp [sumTerm, ha])
  | some _, none => absurd h (by simp [sumTerm, ha, hr])

/-- The types of a telescope with `f` applied below the binders before each. -/
def mapTel (f : Nat → VExpr → VExpr) : Nat → List VExpr → List VExpr
  | _, [] => []
  | k, A :: As => f k A :: mapTel f (k+1) As

theorem mapTel_id : (k : Nat) → (tel : List VExpr) → mapTel (fun _ e => e) k tel = tel
  | _, [] => rfl
  | k, _ :: As => by simp [mapTel, mapTel_id (k+1) As]

variable (M : MenLaws base L.K)

/-- A substitution below `k` binders, pushed through a telescope whose types the
leaf push carries to `f`. -/
def telPush (S : MTerm) (f : Nat → VExpr → VExpr)
    (leaf : (e : VExpr) → (k : Nat) →
      Option (Library.Pushed base L.K.V (cs L T L.noPoly) none e (ups L.K.V S k) (tr L.K.V (cs L T L.noPoly) none (f k e)))) :
    (tel : List VExpr) → (k : Nat) →
      Option ((t : MTerm) × (telTerm L T tel = some t) ×' (u : MTerm) × (telTerm L T (mapTel f k tel) = some u) ×'
        TDeriv base (eqn (comp L.K.V t (ups L.K.V S k)) u))
  | [], k => some ⟨_, rfl, _, rfl, L.compTrueAt M (ups L.K.V S k)⟩
  | A :: As, k => do
    let p ← leaf A k
    let ⟨t, ht, u, hu, ev⟩ ← telPush S f leaf As (k+1)
    return ⟨sigma L.K.V p.eT t, by simp [telTerm, p.he, ht], sigma L.K.V p.t u,
      by simp [telTerm, mapTel, p.ht, hu],
      (L.compSigmaAt M p.eT t (ups L.K.V S k)).trans (L.congrBin .sigma p.ev ev)⟩

/-- A closed sum of telescopes does not depend on the context. -/
def sumClosed (S : MTerm) : (tels : List (List VExpr)) → (A : MTerm) → sumTerm L T tels = some A →
    Option (TDeriv base (eqn (comp L.K.V A S) A))
  | [], A, h => by
    simp only [sumTerm, Option.some.injEq] at h
    exact some (h ▸ L.compFalseAt M S)
  | tel :: rest, A, h => do
    let ⟨⟨a, r⟩, ha, hr, e⟩ := splitSum L T h
    let ⟨t, ht, u, hu, ev⟩ ← telPush L T M S (fun _ e => e) (fun e k => L.closedPush T L.noPoly S e k) tel 0
    have hta : t = a := same ht ha
    have hut : u = t := (same (by rw [mapTel_id] at hu; exact hu) ha).trans hta.symm
    let er ← sumClosed S rest r hr
    have ev' : TDeriv base (eqn (comp L.K.V a S) a) := by
      rw [← hta]; rw [hut] at ev; exact ev
    return e ▸ (L.compSumAt M a r S).trans (L.congrBin .sum ev' er)

/-- The table entry of the proposition: the truncation of its skeleton. -/
def formerConst (tels : List (List VExpr)) (A : MTerm) (hA : sumTerm L T tels = some A) :
    Library.Const base L.K.V :=
  ⟨trunc L.K.V A, fun S => do
    let e ← sumClosed L T M S tels A hA
    return (L.compTruncAt M A S).trans (L.congrUn .trunc e)⟩

/-- The table entry of a proof: `false`. -/
def proofConst : Library.Const base L.K.V := ⟨falsity L.K.V, fun S => some (L.compFalseAt M S)⟩

/-! ## Application spines -/

variable (typings : Typings L) (types : Lean.Name → Option VExpr)

/-- The typing of an application of variables and cited constants, with the
type that application assigns. `types` gives the type of each cited constant. -/
def spine (Γ : List VExpr) (g : List MTerm) (hg : trCtx L.K.V (cs L T L.noPoly) none Γ = some g) :
    (e : VExpr) → Except String ((ty : VExpr) × (eT : MTerm) × (tr L.K.V (cs L T L.noPoly) none e = some eT) ×' Full L T L.noPoly (mono L) g Γ.length eT eT ty)
  | .bvar i => do
    let ⟨A, t, hA, ev⟩ ← varFull L T L.noPoly (mono L) Γ g hg i
    return ⟨A, lifts L.K.V i, rfl, ⟨t, hA, ev⟩⟩
  | .const c [] => do
    let some ty := types c | .error s!"{c}: no type for a cited constant"
    let ⟨cT, hc⟩ ← trEqM L T (.const c []) s!"{c}: constant outside the fragment"
    let f ← citedFull L T L.noPoly (mono L) typings (fun _ => none) c [] g Γ.length (trCtx_length L T L.noPoly (mono L) hg) cT cT ty
    return ⟨ty, cT, hc, f⟩
  | .app f a => do
    let ⟨fty, fT, hf, ff⟩ ← spine Γ g hg f
    match fty, ff with
    | .forallE A B, ff =>
    let ⟨aty, aT, ha, fa⟩ ← spine Γ g hg a
    if hA : aty = A then
      let ⟨⟨AT, BT⟩, hAT, hBT, hpi⟩ := splitPi L T L.noPoly (mono L) ff.ht
      let hf' : L.Truth (readR L.K.V (sat L.K.V L.K.V.T g) fT fT (pi L.K.V AT BT)) := castR L (mono L) ff.ev rfl rfl rfl hpi
      let hx : L.Truth (readR L.K.V (sat L.K.V L.K.V.T g) aT aT AT) := castR L (mono L) fa.ev rfl rfl rfl (same fa.ht (hA ▸ hAT))
      let r := L.appLet hf' hx
      let p ← need (L.instPush T L.noPoly none a aT ha B 0) "substitution outside the fragment"
      have hp : p.eT = BT := same p.he hBT
      let w : TDeriv base (eqn (lett L.K.V aT BT) p.t) := (L.letDef aT BT).trans (hp ▸ p.ev)
      return ⟨B.inst a, app L.K.V fT aT, by simp [tr, hf, ha], ⟨p.t, p.ht, L.retype r w⟩⟩
    else .error "an argument's type is not the function's domain"
    | _, _ => .error "an applied term is not a function"
  | _ => .error "only applications of variables and constants are typed here"

/-! ## Products of proofs -/

/-- A product of a telescope holds when its body holds under the binders. -/
def underPis : (Γ : List VExpr) → (g : List MTerm) → trCtx L.K.V (cs L T L.noPoly) none Γ = some g →
    (As : List VExpr) → (body : VExpr) →
    ((Δ : List VExpr) → (d : List MTerm) → trCtx L.K.V (cs L T L.noPoly) none Δ = some d →
      Except String ((t : MTerm) × (tr L.K.V (cs L T L.noPoly) none body = some t) ×' L.Holds (sat L.K.V L.K.V.T d) t)) →
    Except String ((t : MTerm) × (tr L.K.V (cs L T L.noPoly) none (piTel As body) = some t) ×' L.Holds (sat L.K.V L.K.V.T g) t)
  | Γ, g, hg, [], _, k => k Γ g hg
  | Γ, g, hg, A :: As, body, k => do
    let ⟨aT, hA⟩ ← trEqM L T A "a binder type outside the fragment"
    let ⟨t, ht, ev⟩ ← underPis (A :: Γ) (aT :: g) (by simp [trCtx, hA, hg]) As body k
    return ⟨pi L.K.V aT t, by rw [piTel_cons]; simp [tr, hA, ht], L.piFalse M L.trueRoot g ev⟩

/-- An abstraction of a telescope over equal bodies is equal. -/
def underLams : (Γ : List VExpr) → (g : List MTerm) → trCtx L.K.V (cs L T L.noPoly) none Γ = some g →
    (As : List VExpr) → (b b' : VExpr) →
    ((Δ : List VExpr) → (d : List MTerm) → trCtx L.K.V (cs L T L.noPoly) none Δ = some d →
      Except String ((bT : MTerm) × (tr L.K.V (cs L T L.noPoly) none b = some bT) ×' (bT' : MTerm) × (tr L.K.V (cs L T L.noPoly) none b' = some bT') ×'
        L.Truth (readE L.K.V (sat L.K.V L.K.V.T d) bT bT'))) →
    Except String ((t : MTerm) × (tr L.K.V (cs L T L.noPoly) none (lamTel As b) = some t) ×' (t' : MTerm) ×
      (tr L.K.V (cs L T L.noPoly) none (lamTel As b') = some t') ×' L.Truth (readE L.K.V (sat L.K.V L.K.V.T g) t t'))
  | Γ, g, hg, [], _, _, k => k Γ g hg
  | Γ, g, hg, A :: As, b, b', k => do
    let ⟨aT, hA⟩ ← trEqM L T A "a binder type outside the fragment"
    let ⟨t, ht, t', ht', ev⟩ ← underLams (A :: Γ) (aT :: g) (by simp [trCtx, hA, hg]) As b b' k
    return ⟨lam L.K.V aT t, by rw [lamTel_cons]; simp [tr, hA, ht], lam L.K.V aT t', by rw [lamTel_cons]; simp [tr, hA, ht'],
      L.lamEq L.trueRoot g (L.reflE (sat L.K.V L.K.V.T g) aT) ev⟩

/-! ## The typings of the block -/

/-- `false` applied to `bvar (k+n-1), …, bvar k`. -/
def appsF : (n k : Nat) → MTerm
  | 0, _ => falsity L.K.V
  | n+1, k => app L.K.V (appsF n (k+1)) (lifts L.K.V k)

theorem tr_applyVars {c : Lean.Name} (hc : tr L.K.V (cs L T L.noPoly) none (.const c []) = some (falsity L.K.V)) :
    (n k : Nat) → tr L.K.V (cs L T L.noPoly) none (applyVars (.const c []) n k) = some (appsF L n k)
  | 0, _ => hc
  | n+1, k => by simp [applyVars, appsF, tr, tr_applyVars hc n (k+1)]

/-- A proof applied to variables is the proof. -/
def appsFalse : (n k : Nat) → TDeriv base (eqn (appsF L n k) (falsity L.K.V))
  | 0, _ => .refl _
  | n+1, k => (L.congrBin .app (appsFalse n (k+1)) (.refl _)).trans (L.appFalseAt M _)

/-- The type of a variable, which the context must state. -/
def varAt (Γ : List VExpr) (g : List MTerm) (hg : trCtx L.K.V (cs L T L.noPoly) none Γ = some g) (i : Nat) (ty : VExpr) :
    Except String ((t : MTerm) × (tr L.K.V (cs L T L.noPoly) none ty = some t) ×'
      L.Truth (readR L.K.V (sat L.K.V L.K.V.T g) (lifts L.K.V i) (lifts L.K.V i) t)) := do
  let ⟨A, t, hA, ev⟩ ← varFull L T L.noPoly (mono L) Γ g hg i
  if h : A = ty then return ⟨t, h ▸ hA, ev⟩ else .error s!"variable {i}: not of the expected type"

/-- The types of the constants of a block: the proposition, its constructors and its recursor. -/
def PropBlock.typeOf (P : PropBlock) (c : Lean.Name) : Option VExpr :=
  if c = P.name then some (.sort .zero)
  else if c = P.recursor then some P.recType
  else (P.ctors.find? (·.1 == c)).map fun cf => P.ctorType cf.2

variable (P : PropBlock) (A : MTerm) (hI : tr L.K.V (cs L T L.noPoly) none P.former = some (trunc L.K.V A))
  (hA : sumTerm L T (P.ctors.map (·.2)) = some A)

/-- The proposition is a proposition. -/
def formerTyping : L.Truth (mem L.K.V (trunc L.K.V A) (two L.K.V)) :=
  L.atRoot (L.truncFormAt M L.K.V.T A)

/-- The sum injection of a member of telescope `i`. -/
def inject {g e : MTerm} : (tels : List (List VExpr)) → (i : Nat) → (S : MTerm) → sumTerm L T tels = some S →
    (t : MTerm) → (tels[i]?.bind (telTerm L T) = some t) → L.Truth (readR L.K.V g e e t) →
    Except String ((v : MTerm) × L.Truth (readR L.K.V g v v S))
  | [], _, _, _, _, h, _ => absurd h (by simp)
  | _ :: _, 0, _, hS, t, ht, he =>
    let ⟨⟨_, r⟩, ha, _, eS⟩ := splitSum L T hS
    have hta : t = _ := same (by simpa using ht) ha
    .ok ⟨_, eS ▸ L.sumInl M r (hta ▸ he)⟩
  | _ :: rest, i+1, _, hS, t, ht, he => do
    let ⟨⟨a, r⟩, _, hr, eS⟩ := splitSum L T hS
    let ⟨_, hv⟩ ← inject rest i r hr t (by simpa using ht) he
    return ⟨_, eS ▸ L.sumInr M a hv⟩

/-- The tuple of the variables `vars` is a member of the telescope `tel`, whose
later types are instantiated as the earlier variables are paired. -/
def tuple (Γ : List VExpr) (g : List MTerm) (hg : trCtx L.K.V (cs L T L.noPoly) none Γ = some g) :
    (vars : List Nat) → (tel : List VExpr) →
    Except String ((v : MTerm) × (t : MTerm) × (telTerm L T tel = some t) ×' L.Truth (readR L.K.V (sat L.K.V L.K.V.T g) v v t))
  | [], [] => .ok ⟨_, _, rfl, L.unitIntro M (sat L.K.V L.K.V.T g)⟩
  | x :: xs, A :: As => do
    let ⟨aT, hA, hx⟩ ← varAt L T Γ g hg x A
    let ha : tr L.K.V (cs L T L.noPoly) none (.bvar x) = some (lifts L.K.V x) := rfl
    let ⟨y, u, hu, hy⟩ ← tuple Γ g hg xs (mapTel (fun k e => e.inst (.bvar x) k) 0 As)
    let ⟨t, ht, u', hu', ev⟩ ← need (telPush L T M (pair L.K.V (lifts L.K.V x) (ctxId L.K.V))
      (fun k e => e.inst (.bvar x) k) (fun e k => L.instPush T L.noPoly none (.bvar x) (lifts L.K.V x) ha e k) As 0)
      "substitution outside the fragment"
    have hu'' : u' = u := same hu' hu
    let w : TDeriv base (eqn (lett L.K.V (lifts L.K.V x) t) u) := (L.letDef _ t).trans (hu'' ▸ ev)
    return ⟨_, sigma L.K.V aT t, by simp [telTerm, hA, ht], L.sigmaPair M hx (L.retype hy w.symm)⟩
  | _, _ => .error "a constructor's fields and its variables differ in number"

/-- Under the fields of constructor `i` the truncation holds: the injection of
the tuple of the fields is a member of the skeleton. -/
def ctorWitness (i : Nat) (fields : List VExpr) (hi : (P.ctors.map (·.2))[i]? = some fields)
    (Δ : List VExpr) (d : List MTerm) (hd : trCtx L.K.V (cs L T L.noPoly) none Δ = some d) :
    Except String ((t : MTerm) × (tr L.K.V (cs L T L.noPoly) none P.former = some t) ×' L.Holds (sat L.K.V L.K.V.T d) t) := do
  let ⟨_, tt, htel, hv⟩ ← tuple L T M Δ d hd ((List.range fields.length).reverse) fields
  let ⟨_, hw⟩ ← inject L T M (P.ctors.map (·.2)) i A hA tt (by simp [hi, htel]) hv
  return ⟨_, hI, L.truncIntro M hw⟩

/-- The typing of constructor `i`: the product of its fields into the
proposition holds. -/
def ctorTyping (i : Nat) (fields : List VExpr) (hi : (P.ctors.map (·.2))[i]? = some fields) :
    Except String ((tT : MTerm) × (tr L.K.V (cs L T L.noPoly) none (P.ctorType fields) = some tT) ×'
      L.Truth (mem L.K.V (falsity L.K.V) tT)) := do
  let ⟨t, ht, ev⟩ ← underPis L T M [] [] rfl fields P.former (ctorWitness L T M P A hI hA i fields hi)
  return ⟨t, ht, L.atRoot ev⟩

variable (typings' : Typings L)

/-- The motive (variable `j`) holds at `false`, below the fields of constructor
`i`: by the minor premise applied to the fields, a proof of the motive at the
constructor, which is `false`. -/
def leaf (Δ : List VExpr) (d : List MTerm) (hd : trCtx L.K.V (cs L T L.noPoly) none Δ = some d) (i : Nat) (c : Lean.Name)
    (j k : Nat) : Except String (L.Holds (sat L.K.V L.K.V.T d) (app L.K.V (lifts L.K.V j) (falsity L.K.V))) := do
  let ⟨ty, mT, _, fm⟩ ← spine L T typings' P.typeOf Δ d hd (applyVars (.bvar (j - 1 - i)) k 0)
  let ⟨cT, hc⟩ ← trEqM L T (.const c []) s!"{c}: constructor outside the fragment"
  if hcF : cT = falsity L.K.V then
    if hty : ty = .app (.bvar j) (applyVars (.const c []) k 0) then
      have h2 : tr L.K.V (cs L T L.noPoly) none ty = some (app L.K.V (lifts L.K.V j) (appsF L k 0)) := by
        rw [hty]; simp [tr, tr_applyVars L T (hcF ▸ hc) k 0]
      have htm : fm.t = app L.K.V (lifts L.K.V j) (appsF L k 0) := same fm.ht h2
      let hh : L.Truth (readR L.K.V (sat L.K.V L.K.V.T d) mT mT (app L.K.V (lifts L.K.V j) (falsity L.K.V))) :=
        L.retype (castR L (mono L) fm.ev rfl rfl rfl htm) (L.congrBin .app (.refl _) (appsFalse L M k 0))
      let ⟨_, hmt, hmot⟩ ← varAt L T Δ d hd j P.motiveType
      have hmt' : tr L.K.V (cs L T L.noPoly) none P.motiveType = some (pi L.K.V (trunc L.K.V A) (two L.K.V)) := by
        simp [PropBlock.motiveType, tr, hI, sortTerm, levelNat]
      let ⟨_, hIT, hmaj⟩ ← varAt L T Δ d hd k P.former
      let hmaj' : L.Truth (readR L.K.V (sat L.K.V L.K.V.T d) (lifts L.K.V k) (lifts L.K.V k) (trunc L.K.V A)) :=
        castR L (mono L) hmaj rfl rfl rfl (same hIT hI)
      let hF := L.inhabited M (L.truncFormAt M (sat L.K.V L.K.V.T d) A) hmaj'
      let hm : L.Truth (readR L.K.V (sat L.K.V L.K.V.T d) (lifts L.K.V j) (lifts L.K.V j) (pi L.K.V (trunc L.K.V A) (two L.K.V))) :=
        castR L (mono L) hmot rfl rfl rfl (same hmt hmt')
      let hp := L.retype (L.appLet hm hF) ((L.letDef (falsity L.K.V) (two L.K.V)).trans (L.compTwoAt _))
      return L.inhabited M hp hh
    else .error s!"{c}: the minor premise does not prove the motive at the constructor"
  else .error s!"{c}: a constructor of a proposition is not the proof false"

/-- Over telescope `tel`, below the `k` fields of constructor `i` already
bound, the motive (variable `j`) holds at `false`. -/
def telHolds (i : Nat) (c : Lean.Name) : (Δ : List VExpr) → (d : List MTerm) → trCtx L.K.V (cs L T L.noPoly) none Δ = some d →
    (j k : Nat) → (tel : List VExpr) →
    Except String ((t : MTerm) × (telTerm L T tel = some t) ×'
      L.Holds (sat L.K.V L.K.V.T d) (pi L.K.V t (L.atFalse (lifts L.K.V j))))
  | Δ, d, hd, j, k, [] => do
    let h ← leaf L T M P A hI typings' Δ d hd i c j k
    return ⟨_, rfl, L.piConst M L.K.V.T h⟩
  | Δ, d, hd, j, k, B :: Bs => do
    let ⟨bT, hB⟩ ← trEqM L T B "a field type outside the fragment"
    let ⟨t, ht, h⟩ ← telHolds i c (B :: Δ) (bT :: d) (by simp [trCtx, hB, hd]) (j+1) (k+1) Bs
    return ⟨sigma L.K.V bT t, by simp [telTerm, hB, ht], L.piSigma M (L.piFalse M L.trueRoot d h)⟩

/-- Over the sum of the telescopes of constructors `i, i+1, …`, the motive
(variable `j`) holds at `false`. -/
def sumHolds (Δ : List VExpr) (d : List MTerm) (hd : trCtx L.K.V (cs L T L.noPoly) none Δ = some d) (j : Nat) :
    (i : Nat) → (cs' : List (Lean.Name × List VExpr)) →
    Except String ((S : MTerm) × (sumTerm L T (cs'.map (·.2)) = some S) ×'
      L.Holds (sat L.K.V L.K.V.T d) (pi L.K.V S (L.atFalse (lifts L.K.V j))))
  | _, [] => .ok ⟨_, rfl, L.piEmpty M (sat L.K.V L.K.V.T d) _⟩
  | i, (c, fields) :: rest => do
    let ⟨a, ha, h1⟩ ← telHolds L T M P A hI typings' i c Δ d hd j 0 fields
    let ⟨r, hr, h2⟩ ← sumHolds Δ d hd j (i+1) rest
    return ⟨sum L.K.V a r, by simp [sumTerm, ha, hr], L.piSum M h1 h2⟩

/-- Under the motive, the minor premises and the major premise `t : I`, the
motive holds at `t`, by eliminating the truncation. -/
def recBody (Δ : List VExpr) (d : List MTerm) (hd : trCtx L.K.V (cs L T L.noPoly) none Δ = some d) :
    Except String ((t : MTerm) × (tr L.K.V (cs L T L.noPoly) none (.app (.bvar (P.ctors.length + 1)) (.bvar 0)) = some t) ×'
      L.Holds (sat L.K.V L.K.V.T d) t) := do
  let ⟨_, hIT, hmaj⟩ ← varAt L T Δ d hd 0 P.former
  let hmaj' : L.Truth (readR L.K.V (sat L.K.V L.K.V.T d) (lifts L.K.V 0) (lifts L.K.V 0) (trunc L.K.V A)) :=
    castR L (mono L) hmaj rfl rfl rfl (same hIT hI)
  let ⟨S, hS, hq⟩ ← sumHolds L T M P A hI typings' Δ d hd (P.ctors.length + 1) 0 P.ctors
  have hSA : S = A := same hS hA
  return ⟨_, rfl, L.truncElim M hmaj' (hSA ▸ hq)⟩

/-- The typing of the recursor: the induction principle holds. -/
def recTyping : Except String ((tT : MTerm) × (tr L.K.V (cs L T L.noPoly) none P.recType = some tT) ×'
    L.Truth (mem L.K.V (falsity L.K.V) tT)) := do
  let ⟨t, ht, ev⟩ ← underPis L T M [] [] rfl (P.recBinders ++ [P.former])
    (.app (.bvar (P.ctors.length + 1)) (.bvar 0)) (recBody L T M P A hI hA typings')
  return ⟨t, ht, L.atRoot ev⟩

/-- Below the binders of the computation rule of constructor `i`, both sides
are proofs of the motive at the constructor, hence equal. -/
def iotaBody (i : Nat) (c : Lean.Name) (fields : List VExpr)
    (Δ : List VExpr) (d : List MTerm) (hd : trCtx L.K.V (cs L T L.noPoly) none Δ = some d) :
    Except String ((bT : MTerm) × (tr L.K.V (cs L T L.noPoly) none (P.ruleLhsBody c fields) = some bT) ×' (bT' : MTerm) ×
      (tr L.K.V (cs L T L.noPoly) none (P.ruleRhsBody i fields) = some bT') ×' L.Truth (readE L.K.V (sat L.K.V L.K.V.T d) bT bT')) := do
  let ⟨tyL, lT, hlT, fl⟩ ← spine L T typings' P.typeOf Δ d hd (P.ruleLhsBody c fields)
  let ⟨tyR, rT, hrT, fr⟩ ← spine L T typings' P.typeOf Δ d hd (P.ruleRhsBody i fields)
  if h : tyR = tyL then
    let ⟨tyP, pT, hpT, fp⟩ ← spine L T typings' P.typeOf Δ d hd tyL
    if hP : tyP = .sort .zero then
      have ht2 : fp.t = two L.K.V := same fp.ht (by
        rw [hP]; simp [tr, sortTerm, levelNat])
      let hp : L.Truth (readR L.K.V (sat L.K.V L.K.V.T d) pT pT (two L.K.V)) := castR L (mono L) fp.ev rfl rfl rfl ht2
      let hh : L.Truth (readR L.K.V (sat L.K.V L.K.V.T d) lT lT pT) := castR L (mono L) fl.ev rfl rfl rfl (same fl.ht hpT)
      let hk : L.Truth (readR L.K.V (sat L.K.V L.K.V.T d) rT rT pT) := castR L (mono L) fr.ev rfl rfl rfl (same fr.ht (h ▸ hpT))
      return ⟨lT, hlT, rT, hrT, L.irrelEq hp hh hk⟩
    else .error s!"{c}: the computation rule's sides are not proofs"
  else .error s!"{c}: the computation rule's sides have different types"

/-- The computation rule of constructor `i`. -/
def iota (i : Nat) (c : Lean.Name) (fields : List VExpr) :
    Except String ((l : MTerm) × (tr L.K.V (cs L T L.noPoly) none (P.ruleLhs c fields) = some l) ×'
      (r : MTerm) × (tr L.K.V (cs L T L.noPoly) none (P.ruleRhs i fields) = some r) ×' L.Truth (equ L.K.V l r)) := do
  let ⟨l, hl, r, hr, ev⟩ ← underLams L T [] [] rfl (P.ruleBinders fields) (P.ruleLhsBody c fields)
    (P.ruleRhsBody i fields) (iotaBody L T P typings' i c fields)
  return ⟨l, hl, r, hr, ev.trans (L.unit _)⟩

/-! ## A whole block -/

/-- The table with the block's constants: the proposition is the truncation of
its skeleton, and its constructors and recursor are the proof `false`. -/
def extend (T : Lean.Name → Option (Library.Const base L.K.V)) (P : PropBlock) (fc pc : Library.Const base L.K.V) :
    Lean.Name → Option (Library.Const base L.K.V) :=
  fun c => if c = P.name then some fc else if c ∈ P.recursor :: P.ctors.map (·.1) then some pc else T c

/-- A typing `true = in(term, type)` of a constant. -/
abbrev Typing := (cT : MTerm) × (tT : MTerm) × L.Truth (mem L.K.V cT tT)

/-- The compiled block: the extended table, the typing of every constant, and
the truth of every computation rule. -/
structure Compiled where
  table : Lean.Name → Option (Library.Const base L.K.V)
  typings : List (Lean.Name × Typing L)
  iotas : List (Lean.Name × ((φ : MTerm) × L.Truth φ))

theorem drop_cons_getElem {α : Type} {l : List α} {j : Nat} {a : α} {rest : List α} (h : a :: rest = l.drop j) :
    ∃ hj : j < l.length, l[j] = a ∧ rest = l.drop (j+1) := by
  have hj : j < l.length := by
    have := congrArg List.length h
    simp at this
    omega
  refine ⟨hj, ?_, ?_⟩
  · have := congrArg List.head? h
    simp [List.head?_drop] at this
    obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.mp this.symm
    exact e
  · rw [← List.drop_drop, ← h]
    rfl

section Block
variable (P : PropBlock) (A : MTerm) (hI : tr L.K.V (cs L T L.noPoly) none P.former = some (trunc L.K.V A))
  (hA : sumTerm L T (P.ctors.map (·.2)) = some A)

/-- The typings of the constructors from `j` on. -/
def ctorTypings : (j : Nat) → (rest : List (Lean.Name × List VExpr)) → rest = P.ctors.drop j →
    Except String (List (Lean.Name × Typing L))
  | _, [], _ => .ok []
  | j, (c, fields) :: rest, h => do
    let ⟨tT, _, p⟩ ← ctorTyping L T M P A hI hA j fields (by
      obtain ⟨hj, e, _⟩ := drop_cons_getElem h
      simp [hj, e])
    let more ← ctorTypings (j+1) rest (drop_cons_getElem h).2.2
    return (c, ⟨_, tT, p⟩) :: more

variable (typings' : Typings L)

/-- The truths of the computation rules of the constructors from `j` on. -/
def iotaTruths : (j : Nat) → (rest : List (Lean.Name × List VExpr)) → rest = P.ctors.drop j →
    Except String (List (Lean.Name × ((φ : MTerm) × L.Truth φ)))
  | _, [], _ => .ok []
  | j, (c, fields) :: rest, h => do
    let ⟨_, _, _, _, p⟩ ← iota L T P typings' j c fields
    let more ← iotaTruths (j+1) rest (drop_cons_getElem h).2.2
    return (c, ⟨_, p⟩) :: more

end Block

/-- The typings of earlier declarations, then those of a block. -/
def withTypings (typings : Typings L) (entries : List (Lean.Name × Typing L)) : Typings L :=
  fun c => match entries.find? (·.1 == c) with
    | some (_, e) => some e
    | none => typings c

/-- The typing of the proposition, of each constructor and of the recursor, and
the truth of each computation rule, over a table that has the block's constants
and translates the proposition to the truncation of `A`. -/
def compileBody (T : Lean.Name → Option (Library.Const base L.K.V)) (typings : Typings L) (P : PropBlock)
    (A : MTerm) (hI : tr L.K.V (cs L T L.noPoly) none P.former = some (trunc L.K.V A))
    (hA : sumTerm L T (P.ctors.map (·.2)) = some A) : Except String (Compiled L) := do
  let ctors ← ctorTypings L T M P A hI hA 0 P.ctors (by simp)
  let ⟨rT, _, rp⟩ ← recTyping L T M P A hI hA typings
  let entries := (P.name, ⟨_, _, formerTyping L M A⟩) :: ctors ++ [(P.recursor, ⟨_, rT, rp⟩)]
  let iotas ← iotaTruths L T P (withTypings L typings entries) 0 P.ctors (by simp)
  return ⟨T, entries, iotas⟩

/-- Compile a block of the fragment: extend the table with its constants, prove
the typing of each, and the truth of each computation rule. -/
def compileBlock (T : Lean.Name → Option (Library.Const base L.K.V)) (typings : Typings L) (P : PropBlock) :
    Except String (Compiled L) :=
  match hA : sumTerm L T (P.ctors.map (·.2)) with
  | none => .error s!"{P.name}: a field type is outside the fragment"
  | some A =>
    let T' := extend L T P (formerConst L T M (P.ctors.map (·.2)) A hA) (proofConst L M)
    match hA' : sumTerm L T' (P.ctors.map (·.2)), hI : tr L.K.V (cs L T' L.noPoly) none P.former with
    | some A', some IT =>
      if h : A' = A ∧ IT = trunc L.K.V A then
        compileBody L M T' typings P A (h.2 ▸ hI) (h.1 ▸ hA')
      else .error s!"{P.name}: the skeleton depends on the block's own constants"
    | _, _ => .error s!"{P.name}: the skeleton is outside the fragment"

end Mettapedia.Validation.Lean.MicromathBlocks
