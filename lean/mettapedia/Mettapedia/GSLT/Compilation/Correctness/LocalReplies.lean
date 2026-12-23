module

public import Mettapedia.GSLT.Compilation.Correctness.DependentBranches
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentFormation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes

/-!
# Local answers in a quantified movement premise

An output private to a member visit does not name one common answer.
Use one vector in the receiving telescope. Its entries follow the leaf
visits of the original premise, after opening its collections. Each
element is abstracted over the names introduced at that occurrence.
Earlier arguments and parameters of the rule remain shared.

The original premise supplies the caller, the sorts, the inputs and the
order of visits. We check its structural conditions under a fresh output,
then check each actual output in its local context. An unexposed input
or a vector of the wrong length leaves an outstanding obligation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.LocalReplies

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr Pattern)
open MovementTelescopes (Statement)
open ParametricDecode (Hypothesis)
open ConstructorNames (collTy unfoldCollLit)

structure Column where
  name : String
  source : Nat
  frames : List TypeExpr
  deriving Repr

def leaf : Hypothesis TypeExpr → Option (String × List TypeExpr)
  | .proving k [] _ l (.fvar y) => do
    guard (k = .holds .step ∨ k = .path)
    guard (!l.freeFvarNames.contains y)
    return (y,[])
  | .fresh x a [p] => do
    let (y,scope) ← leaf p
    guard (y != x)
    return (y,a :: scope)
  | .each c x p => do
    let (y,scope) ← leaf p
    guard (y != x && y != c)
    return (y,scope)
  | _ => none

def quantified : Hypothesis TypeExpr → Bool
  | .fresh _ _ [p] => quantified p
  | .each .. => true
  | _ => false

def column : Statement → Option Column
  | .inference _ => none
  | .movement row => do
    let [p] := row.premises | none
    guard (quantified p)
    let (y,scope) ← leaf p
    guard (!row.left.freeFvarNames.contains y && !row.right.freeFvarNames.contains y)
    let j ← row.context.findIdx? (fun field => field.1 == y)
    return ⟨y,j,scope⟩

variable {n m : Nat} {ds : Signature}

def abstraction (domains : List (Term 0)) (target : Term n) : Term n :=
  domains.foldr (fun a b => .pi (liftClosed a) (rename wk b)) target

def packed (domains : List (Term 0)) : {m : Nat} → Context m → Fin m → Context m
  | _+1,.snoc Γ a,i => Fin.cases (.snoc Γ (collTy .vec (abstraction domains a)))
      (fun j => .snoc (packed domains Γ j) a) i

/-- Apply the local proof entry to precisely the extra binders of this
visit. The abstract output slot has to occur at the whole right endpoint. -/
def specialize (width : Nat) (marker actual : Term n) (q : Sequent ds) : Option (Sequent ds) := do
  if h : q.depth = n + width then
    let shift : Fin n → Fin q.depth := fun i => ⟨i.val + width,by omega⟩
    let out := rename shift marker
    let args : List (Term q.depth) := (List.finRange width).reverse.map fun i =>
      .var ⟨i.val,by omega⟩
    let value := applySlots (args.foldl Tm.app (rename shift actual))
    match q.goal with
    | .step x y => do
      guard (y.value = out)
      return {q with goal := .step x {y with value}}
    | .path x y => do
      guard (y.value = out)
      return {q with goal := .path x {y with value}}
    | _ => none
  else none

def decode (width : Nat) (marker : Term n) (calls : List (Sequent ds)) :
    Option (List (Sequent ds)) := do
  let (.vec,_,answers) ← unfoldCollLit marker | none
  guard (answers.length = calls.length)
  (answers.zip calls).mapM fun (a,q) => specialize width marker a q

theorem decoded {width : Nat} {marker : Term n} {calls result : List (Sequent ds)}
    (ok : decode width marker calls = some result) :
    ∃ a answers, unfoldCollLit marker = some (.vec,a,answers) ∧
      answers.length = calls.length ∧
      (answers.zip calls).mapM (fun (v,q) => specialize width marker v q) = some result := by
  unfold decode at ok
  cases h : unfoldCollLit marker with
  | none => simp [h] at ok
  | some v =>
    obtain ⟨k,a,vs⟩ := v
    cases k <;> simp [h,guard] at ok
    split at ok
    · exact ⟨a,vs,rfl,by assumption,ok⟩
    · contradiction

def requests (width : Nat) (r : Scheme ds) (i : Fin r.size) : Branch ds r.size :=
  fun σ Γ hs =>
    let ty := subst σ (r.telescope.lookup i)
    let lift : Assignment r.size (_+1) := fun j =>
      if i = j then .var 0 else rename wk (σ j)
    let abstracted := r.premises lift (Γ.snoc ty) (hs.map Call.weaken)
    let points := r.premises σ Γ hs
    let checks := Check.scope (Γ.snoc ty) :: abstracted.checks
    let waiting := abstracted.waiting ++ points.waiting
    match decode width (σ i) points.children with
    | none => ⟨checks,[],⟨_,⟨subst σ (r.telescope.lookup i),σ i⟩⟩ :: waiting⟩
    | some seen => ⟨checks ++ seen.flatMap Sequent.requirements,seen,waiting⟩

def domains (e : Entry) (c : Column) : Option (List (Term 0)) :=
  c.frames.mapM fun a => do
    let t ← (JudgmentTelescopes.simple a).toOption
    DependentSignatures.read DependentFormation.Standard.defaults.projections (types e) t

def adapt (e : Entry) (st : Statement) (r : Scheme ds) : Option (Scheme ds) :=
  match column st with
  | none => some r
  | some c => do
    let xs ← domains e c
    if h : c.source < r.size then
      let i := Fin.rev ⟨c.source,h⟩
      return {r with telescope := packed xs r.telescope i, premises := requests xs.length r i}
    else none

def frame (e : Entry) (st : Statement) (Γ : Context m) : Option (Context m) :=
  match column st with
  | none => some Γ
  | some c => do
    let xs ← domains e c
    if h : c.source < m then return packed xs Γ (Fin.rev ⟨c.source,h⟩) else none

theorem origin (e : Entry) (st : Statement) {r v : Scheme ds}
    (ok : adapt e st r = some v) :
    v.size = r.size ∧ ∃ Δ, frame e st r.telescope = some Δ ∧ HEq v.telescope Δ := by
  cases h : column st with
  | none =>
    simp [adapt,h] at ok
    cases ok
    exact ⟨rfl,_,by simp [frame,h],HEq.rfl⟩
  | some c =>
    cases a : domains e c with
    | none => simp [adapt,h,a] at ok
    | some xs =>
      by_cases good : c.source < r.size
      · simp [adapt,h,a,good] at ok
        cases ok
        exact ⟨rfl,_,by simp [frame,h,a,good],HEq.rfl⟩
      · simp [adapt,h,a,good] at ok

theorem ordinary (e : Entry) (decl : JudgmentTelescopes.Rule) (r : Scheme ds) :
    adapt e (.inference decl) r = some r := rfl

#print axioms decoded
#print axioms ordinary
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.LocalReplies
