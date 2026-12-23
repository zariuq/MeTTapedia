module

public import Mettapedia.GSLT.Compilation.Correctness.DependentLiterals
public import Mettapedia.GSLT.Compilation.Correctness.DependentBinders
public import Mettapedia.GSLT.Compilation.Correctness.DependentConditions

/-!
# Calls whose later arguments depend on earlier arguments

The order of the declaration is the order in a call, irrespective
of which places are used as query inputs. An argument represented
by a function can be passed intact or applied to other arguments.
Both uses refer to the same entry in the local telescope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentFormation (Answers)
open DependentFormation.Standard (decoder choices Evidence)
open FormationSensitiveRuleSignature (judgment)
open ModuleSource.JudgmentTelescopes (Header Rule)
open DependentSignatures (Profile)

variable {n m : Nat}

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open ContextualOperationDeclarations (Argument Operation)
open ModuleSource
open DependentSignatures (Scope)

abbrev Term := Tower.Tm
abbrev Context := Tower.Ctx
abbrev Names := Scope Tower.Head
abbrev Assignment := Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Sub Tower.Head

structure Declaration where
  header : Header
  count : Nat
  telescope : Context count

abbrev Signature := List Declaration

structure Call (ds : Signature) (n : Nat) where
  index : Fin ds.length
  values : Assignment (ds.get index).count n

variable {ds : Signature}

def vector (k : Nat) (args : List (Term n)) : Option (Assignment k n) :=
  if size : args.length = k then
    some fun i => args.get ⟨i.rev.val,by rw [size]; exact i.rev.isLt⟩
  else none

def forward {k : Nat} (args : Assignment k n) : List (Term n) :=
  List.ofFn fun i => args i.rev

theorem vector_iff {k : Nat} (args : List (Term n)) (v : Assignment k n) :
    vector k args = some v ↔ args = forward v := by
  unfold vector
  split
  · rename_i h
    constructor
    · intro p
      cases p
      apply List.ext_getElem (by simp [forward,h])
      intro i l r
      simp [forward]
    · intro p
      subst args
      congr 1
      funext i
      simp only [forward,List.get_eq_getElem,List.getElem_ofFn]
      exact congrArg v (Fin.rev_rev i)
  · rename_i size
    constructor
    · intro bad; cases bad
    · intro p
      exact False.elim (size (by simp [p,forward]))

namespace Call

def requirements (Γ : Context n) (q : Call ds n) : List Check :=
  slots (ds.get q.index).telescope Γ q.values

def atSub (σ : Assignment n m) (q : Call ds n) : Call ds m :=
  ⟨q.index,fun i => subst σ (q.values i)⟩

theorem forward_atSub (σ : Assignment n m) (q : Call ds n) :
    forward (q.atSub σ).values = (forward q.values).map (subst σ) := by
  simp [forward,atSub,List.map_ofFn,Function.comp_def]

theorem checked (e : Entry) (Γ : Context n) (q : Call ds n) :
    (∃ h, replay e (q.requirements Γ) h) ↔
      FormationSensitive.ContextFormation (rules e) Γ ∧
        FormationSensitive.CtxMor (rules e) (ds.get q.index).telescope Γ q.values :=
  (replay_iff _ _).trans (slots_iff _ _ _ _)

end Call

def globals (e : Entry) := ConstructorNames.globals e.view .operation

def types (e : Entry) := ConstructorNames.globals e.view .family

/-- The fields are abstracted in order. Type is the sort of a judgment
family. No witness of any of its instances is added. -/
def declaration (e : Entry) (h : Header) : Option Declaration := do
  let e ← e.atPosition h.afterObjects
  let names := h.fields.map (·.name) |>.filter (· != "")
  guard names.Nodup
  let p ← DependentSignatures.telescope DependentFormation.Standard.defaults.projections
    (types e) .nil (h.fields.map Argument.binder) (.name "Type")
  return ⟨h,p.arity,p.arguments⟩

def signature (e : Entry) (hs : List Header) : Option Signature := do
  guard (hs.map (·.name)).Nodup
  hs.mapM (declaration e)

def constructor (e : Entry) (f : String) : Option ConstructorNames.Interpretation :=
  ConstructorNames.lookup e.view .operation f <|> ConstructorNames.lookup e.view .family f

/-- A written constructor application supplies exactly its originally declared
fields. A bare name can still denote the whole higher-order operation. -/
def readHead (e : Entry) (f : String) (xs : List (Term n)) : Option (Term n) := do
  match constructor e f with
  | some i => return ConstructorNames.apply i (← vector i.before.arity xs)
  | none =>
    let head ← DependentFormation.Standard.defaults.globals f
    return xs.foldl Tm.app (liftClosed head)

theorem readHead_iff {e : Entry} {f : String} {i : ConstructorNames.Interpretation}
    (found : constructor e f = some i) (xs : List (Term n)) (t : Term n) :
    readHead e f xs = some t ↔
      ∃ args : Assignment i.before.arity n,
        xs = forward args ∧ ConstructorNames.apply i args = t := by
  simp only [readHead,found,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,vector_iff]

theorem typed_head {e : Entry} {f : String} {i : ConstructorNames.Interpretation}
    (found : constructor e f = some i) {Γ : Context n}
    (declared : FormationSensitive.DeclarationSpine (rules e) Γ (.const i.name)
      (liftClosed i.after.type))
    {args : Assignment i.before.arity n}
    (admitted : FormationSensitive.CtxMor (rules e) i.before.arguments Γ args)
    {t : Term n} (read : readHead e f (forward args) = some t) :
    FormationSensitive.DeclarationSpine (rules e) Γ t (subst args i.before.result) := by
  have v := (vector_iff (forward args) args).mpr rfl
  simp only [readHead,found,v,bind,pure,Option.bind_some,Option.some.injEq] at read
  subst t
  exact ConstructorNames.typed i declared admitted

def collElement? {n : Nat} : Term n → Option (Mettapedia.OSLF.MeTTaIL.Syntax.CollType × Term n)
  | .app (.const name) elem =>
    (ConstructorNames.collOf? ConstructorNames.collTyName name).map (·, elem)
  | _ => none

def slotTypeAt : {k : Nat} → Context k → (j : Nat) → Option (Term j)
  | 0, .nil, _ => none
  | m + 1, .snoc Γ A, j =>
    if h : j = m then some (h ▸ A)
    else slotTypeAt Γ j

/-- The first item of a captured splice is its applied tail. The
marker keeps the tail separate from the members, even for an empty
collection. A quoted user head has the literal spelling instead. -/
def remainderHead : String := "$$remainder"

theorem remainder_private (label : String) : remainderHead ≠ Pattern.literalHead label := by
  intro eq
  have chars := congrArg String.toList eq
  unfold Pattern.literalHead at chars
  split at chars
  · simp [remainderHead] at chars
  · rename_i h
    simp [remainderHead] at chars
    exact h _ chars.symm

/-- Source binders are identifiers. Synthetic slots cannot be
written as identifiers in the source grammar. -/
def scopeSlot (i : Nat) : String := "$$slot" ++ toString i

mutual
/-- A name used as a value is looked up in the local telescope first.
A written constructor head retains its declaration identity. When a
collection literal or splice appears under a known collection type
`Coll k A`, it lowers directly to the reserved `collNil`/`collCons`
constructors at element type `A`. -/
def expressionAt (e : Entry) : {n : Nat} → Option (Term n) → Names n → Pattern → Option (Term n)
  | _,_,scope,.fvar x => scope x
  | n,_,_,.bvar i => if h : i < n then some (.var ⟨i,h⟩) else none
  | _,_,scope,.apply f args => do
    if f = Pattern.evalHead then
      let xs ← expressionsAt e scope args
      let g :: rest := xs | none
      return rest.foldl Tm.app g
    else
      match constructor e f with
      | some i =>
        let xs ← readTelescope e scope i.before.arguments Fin.elim0 args
        return ConstructorNames.apply i (← vector i.before.arity xs)
      | none =>
        let xs ← expressionsAt e scope args
        let head ← DependentFormation.Standard.defaults.globals f
        return xs.foldl Tm.app (liftClosed head)
  | _,_,scope,.lambda hint body =>
    return .lam (← expressionAt e none (DependentBinders.push scope hint) body)
  | _,_,scope,.subst body value =>
    return subst (subst0 (← expressionAt e none scope value))
      (← expressionAt e none (DependentBinders.push scope none) body)
  | _,_,scope,.multiLambda k names body =>
    DependentBinders.group (fun env => expressionAt e none env body) scope k names
  | _,expected,scope,.collection k elems rest => do
    let (k', elemTy) ← expected.bind collElement?
    guard (k' == k)
    if let .apply head [body] :: members := elems then
      if head == remainderHead then
        guard rest.isNone
        let tail ← expressionAt e expected scope body
        let xs ← collectionElements e elemTy scope members
        return ConstructorNames.collSplice k elemTy xs tail
    let xs ← collectionElements e elemTy scope elems
    match rest with
    | none => return ConstructorNames.collLit k elemTy xs
    | some r =>
      let tail ← scope r
      return ConstructorNames.collSplice k elemTy xs tail
termination_by structural _ _ _ p => p

def expressionsAt (e : Entry) : {n : Nat} → Names n → List Pattern → Option (List (Term n))
  | _,_,[] => some []
  | _,scope,x::xs => return (← expressionAt e none scope x) :: (← expressionsAt e scope xs)
termination_by structural _ _ ps => ps

def collectionElements (e : Entry) : {n : Nat} → Term n → Names n → List Pattern → Option (List (Term n))
  | _,_,_,[] => some []
  | _,elemTy,scope,x::xs =>
    return (← expressionAt e (some elemTy) scope x) :: (← collectionElements e elemTy scope xs)
termination_by structural _ _ _ ps => ps

def readTelescope (e : Entry) {n k : Nat} (scope : Names n) (Δ : Context k) :
    {j : Nat} → Assignment j n → List Pattern → Option (List (Term n))
  | _,_,[] => some []
  | j,σ,a::as => do
    let exp := (slotTypeAt Δ j).map (subst σ)
    let t ← expressionAt e exp scope a
    let rest ← readTelescope e scope Δ (Fin.cases t σ) as
    return t :: rest
termination_by structural _ _ ps => ps
end

abbrev expression (e : Entry) {n : Nat} (scope : Names n) (p : Pattern) : Option (Term n) :=
  expressionAt e none scope p

abbrev expressions (e : Entry) {n : Nat} (scope : Names n) (ps : List Pattern) :
    Option (List (Term n)) :=
  expressionsAt e scope ps

theorem expressionAt_of_none {e : Entry} {n : Nat} {scope : Names n} {p : Pattern} {t : Term n}
    (exp : Option (Term n)) (h : expression e scope p = some t) :
    expressionAt e exp scope p = some t := by
  cases p with
  | fvar _ | bvar _ | apply _ _ | lambda _ _ | subst _ _ | multiLambda _ _ _ => exact h
  | collection _ _ _ => simp [expression, expressionAt] at h

theorem readTelescope_of_expressions {e : Entry} {n k : Nat} {scope : Names n}
    {Δ : Context k} {j : Nat} {σ : Assignment j n} {ps : List Pattern} {xs : List (Term n)}
    (h : expressions e scope ps = some xs) :
    readTelescope e scope Δ σ ps = some xs := by
  induction ps generalizing j σ xs with
  | nil => cases h; rfl
  | cons a as ih =>
    simp only [expressions, expressionsAt, bind, pure, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨t, ht, rest, hrest, rfl⟩ := h
    simp only [readTelescope, expressionAt_of_none _ ht, bind, pure, Option.bind_some,
      ih hrest]

/-- A fixed-length group is checked against its receiving product
exactly like the corresponding nested abstractions. -/
theorem named_group (e : Entry) (scope : Names n) (names : List String) (written : names ≠ [])
    (p : Pattern) :
    expression e scope (.multiLambda names.length names p) =
      expression e scope (Mettapedia.OSLF.MeTTaIL.CoreReduction.nestBinders names p) := by
  rw [expression, expressionAt]
  exact DependentBinders.named (fun env _ t => expression e env t)
    (by intro n env k name t; rfl) scope 0 names written p

theorem anonymous_group (e : Entry) (scope : Names n) (k : Nat) (positive : 0 < k) (p : Pattern) :
    expression e scope (.multiLambda k [] p) =
      expression e scope (Mettapedia.OSLF.MeTTaIL.CoreReduction.wrapBinders k p) := by
  rw [expression, expressionAt]
  exact DependentBinders.anonymous (fun env _ t => expression e env t)
    (by intro n env k name t; rfl) scope 0 k positive p

def readCall (e : Entry) (ds : Signature) (scope : Names n) (j : Judgments.Call) :
    Option (Call ds n) := do
  let i := ds.findIdx (fun d => d.header.name == j.head)
  if inside : i < ds.length then
    let idx : Fin ds.length := ⟨i,inside⟩
    let xs ← readTelescope e scope (ds.get idx).telescope Fin.elim0 j.args
    return ⟨idx, ← vector (ds.get idx).count xs⟩
  else none

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.named_group
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.anonymous_group

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.readHead_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.typed_head
