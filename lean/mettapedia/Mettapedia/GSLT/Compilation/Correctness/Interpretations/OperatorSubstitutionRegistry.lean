module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionActions
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ReadGenerators

/-!
# Computing a signature action from a declared hop

The source and receiver can present a registered head in different
orders. The change of order from registration to lexical use and the
change back at the receiver surround the written operation image.
Nominal names change sort and keep their literal word. Hidden heads and
structural constants stay fixed. All registered images, including the
implicit ones, are subject to the same formation obligations.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.Control.OperatorTemplates (Rule build)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ContextSubstitution (lift substitute substituteList_eq_map)
open TelescopeAbstraction (BetaSteps)
open DependentJudgments

open FamilyReading.Receiving (Hop)
open ConstantExpansion (Bodies expand expandCtx)
open Pattern (literalHead displayHead)
open ConstructorNames (Kind)
open LanguageDef.DependentSignatures.ConstructorImage (abstractAll applyAll)

variable {src dst : Entry} {h : Hop} {images : Bodies Tower.Head} {op : Rule}
  {d f : ConstructorNames.Interpretation} {name : DeclName} {raw : String}

/-- Invert the disjoint nominal spelling. The last check also rules
out accepting a noncanonical encoding of a spelling. -/
def nominalParts (label : String) : Option (String × String) := do
  let word ← Motion.nominalName? label
  let width := word.toList.length
  let tail := label.toList.drop (3 + width)
  let sort := String.ofList (tail.take (tail.length - ("#" ++ Nat.repr width).toList.length))
  guard (label = Motion.nominalHead sort word)
  return (sort,word)

theorem nominalParts_sound {label sort word : String}
    (seen : nominalParts label = some (sort,word)) : label = Motion.nominalHead sort word := by
  simp only [nominalParts,guard,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq]
    at seen
  obtain ⟨_,_,_,check,rfl,rfl⟩ := seen
  split at check
  · assumption
  · contradiction

@[simp] theorem nominalParts_head (sort word : String) :
    nominalParts (Motion.nominalHead sort word) = some (sort,word) := by
  have rest : (Motion.nominalHead sort word).toList.drop (3 + word.toList.length) =
      sort.toList ++ ("#" ++ Nat.repr word.toList.length).toList := by
    simp only [Motion.nominalHead,ScopedString.encode,String.toList_append,String.toList_ofList,
      List.cons_append,List.append_assoc]
    rw [Nat.add_comm]
    simp
  simp only [nominalParts,Motion.wordAt,bind,Option.bind_some,rest,List.length_append,
    Nat.add_sub_cancel,List.take_left,String.ofList_toList]
  simp [guard]

def sortImage (h : Hop) (label : String) : String := (h.sorts.lookup label).getD label

def targetLabel (h : Hop) (kind : Kind) (label : String) : String :=
  match kind with
  | .family => sortImage h label
  | .operation =>
    match nominalParts label with
    | none => label
    | some (sort,word) => Motion.nominalHead (sortImage h sort) word

@[simp] theorem targetLabel_nominal (h : Hop) (sort word : String) :
    targetLabel h .operation (Motion.nominalHead sort word) =
      Motion.nominalHead (sortImage h sort) word := by simp [targetLabel]

@[simp] theorem targetLabel_operation (h : Hop) (raw : String) :
    targetLabel h .operation (literalHead raw) = literalHead raw := by
  simp [targetLabel,nominalParts]

@[simp] theorem targetLabel_block (h : Hop) (label : String) (s : IndCompiler.Contextual.Blocks.Shape) :
    targetLabel h .operation (IndCompiler.Contextual.Blocks.code label s) =
      IndCompiler.Contextual.Blocks.code label s := by
  simp [targetLabel,nominalParts,Motion.nominalName?,IndCompiler.Contextual.Blocks.code]

/-- Constructor syntax is quoted. It cannot designate a private
width specialization or a literal name. -/
def explicitImage (h : Hop) (kind : Kind) (label : String) : Option Rule :=
  if kind == .operation && literalHead (displayHead label) == label then
    h.ops.lookup (displayHead label)
  else none

@[simp] theorem explicitImage_operation (h : Hop) (raw : String) :
    explicitImage h .operation (literalHead raw) = h.ops.lookup raw := by simp [explicitImage]

@[simp] theorem explicitImage_nominal (h : Hop) (sort word : String) :
    explicitImage h .operation (Motion.nominalHead sort word) = none := by
  simp [explicitImage,Ne.symm (Motion.private_head sort word _)]

@[simp] theorem explicitImage_block (h : Hop) (label : String) (s : IndCompiler.Contextual.Blocks.Shape) :
    explicitImage h .operation (IndCompiler.Contextual.Blocks.code label s) = none := by
  simp [explicitImage,Ne.symm (IndCompiler.Contextual.Blocks.private_head label s _)]

/-- Closing a term uses only the length of the receiving telescope,
so computing a program does not require the resulting action as input. -/
def closeOperator (d : ConstructorNames.Interpretation) (body : Term d.before.arity) : Term 0 :=
  abstractAll d.after.arity (rename d.change.slots body)

theorem closeOperator_eq (d : ConstructorNames.Interpretation) (body : Term d.before.arity)
    (images : Bodies Tower.Head) : closeOperator d body = closeImage images d body :=
  LanguageDef.DependentSignatures.ConstructorImage.close _ _

def declaredOperator (dst : Entry) (d : ConstructorNames.Interpretation) (op : Rule) :
    Option (Term 0) := do
  guard (op.arity = d.before.arity)
  let body ← expression dst (n := d.before.arity) (fun _ => none) op.image
  return closeOperator d (rename Fin.rev body)

/-- Forward the lexical fields in their displayed order. This can
change the order of application at either registered declaration. -/
def forwardHead (d f : ConstructorNames.Interpretation) : Option (Term 0) :=
  if width : d.before.arity = f.before.arity then
    let move := d.change.slots.symm.trans ((finCongr width).trans f.change.slots)
    some (ConstructorNames.Image.mk f.name _ _ move).term
  else none

theorem forwardHead_self (d : ConstructorNames.Interpretation) :
    forwardHead d d = some (.const d.name) := by
  simp [forwardHead,ConstructorNames.Image.term]

def targetView (dst : Entry) (kind : Kind) (label : String) :
    Option ConstructorNames.Interpretation :=
  ConstructorNames.lookup dst.view kind label <|>
    ConstructorNames.lookup dst.view (if kind = .operation then .family else .operation) label

/-- A primitive with no lexical declaration still receives its
operands in source order. -/
def primitive (d : ConstructorNames.Interpretation) (v : Term 0) : Term 0 :=
  if ∀ i, (d.change.slots i).val = i.val then v
  else closeOperator d (applyAll ids (liftClosed v))

/-- Parameterized sorts may live in the operation table. An
independent family at the same spelling takes priority. -/
def sortEntry (e : Entry) (label : String) : Option ConstructorNames.Interpretation := do
  if let some d := ConstructorNames.lookup e.view .family label then return d
  guard (literalHead (displayHead label) = label)
  let d ← ConstructorNames.lookup e.view .operation label
  let .head (.sort _) := d.before.result | none
  return d

/-- A position-preserving image of a type former. A distinct term
operation with that spelling has no such constraint. -/
def positional (dst : Entry) (f : ConstructorNames.Interpretation) (op : Rule) : Bool :=
  let slots := (List.range op.arity).map Pattern.bvar
  op.arity == f.before.arity && literalHead (displayHead f.source.label) == f.source.label &&
    (constructor dst f.source.label).any (·.name == f.name) &&
    decide (op.image = Pattern.apply f.source.label slots)

/-- A declaration name is not a primitive if any lexical row already
uses that spelling. In particular a term cannot masquerade as a sort. -/
def primitiveSort (e : Entry) (label : String) : Option (Term 0) := do
  guard (ConstructorNames.lookup e.view .family label).isNone
  guard (ConstructorNames.lookup e.view .operation label).isNone
  types e label

/-- Check each written sort pair even if it is never used in a term.
Purely structural primitives, including universe heads, are fixed by
constant expansion. -/
def consistentSort (src dst : Entry) (h : Hop) (row : String × String) : Bool :=
  sortImage h row.1 == row.2 &&
  match sortEntry src row.1, sortEntry dst row.2 with
  | some d, some f =>
    d.before.arity == f.before.arity &&
    match explicitImage h d.source.kind d.source.label with
    | some op => positional dst f op
    | none => true
  | none, none =>
    (primitiveSort src row.1).any fun t => decide (primitiveSort dst row.2 = some t)
  | _, _ => false

/-- An operation spelling participates in a sort change only when it
itself supplied the sort lookup. Private generated names are handled
separately by the nominal and width rules. -/
def inheritedSort (src : Entry) (h : Hop) (kind : Kind) (label : String) : Option String := do
  guard (kind == .operation && literalHead (displayHead label) == label)
  let target ← h.sorts.lookup label
  guard (ConstructorNames.lookup src.view .family label).isNone
  return target

def defaultImage (dst : Entry) (h : Hop) (d : ConstructorNames.Interpretation) :
    Option (Term 0) :=
  let key := targetLabel h d.source.kind d.source.label
  match targetView dst d.source.kind key with
  | some f => forwardHead d f
  | none =>
    let fallback := if d.source.kind = .family then types dst key
      else DependentFormation.Standard.defaults.globals key
    fallback.map (primitive d)

/-- Passing each operand to the same position of a named constructor
gives the canonical head of that constructor. -/
def renamedHead (dst : Entry) (d : ConstructorNames.Interpretation) (op : Rule) :
    Option (Term 0) :=
  match op.image with
  | .apply label _ => do
    let f ← constructor dst label
    guard (positional dst f op)
    forwardHead d f
  | _ => none

/-- An induced sort action has a single representation. The consistency
check validates an explicit spelling against it before installation,
so an explicit identity does not introduce an extra eta expansion. -/
def operatorImage (src dst : Entry) (h : Hop) (d : ConstructorNames.Interpretation) :
    Option (Term 0) :=
  match inheritedSort src h d.source.kind d.source.label with
  | some target => (sortEntry dst target).bind (forwardHead d)
  | none =>
    match explicitImage h d.source.kind d.source.label with
    | some op => renamedHead dst d op <|> declaredOperator dst d op
    | none => defaultImage dst h d

/-- The selected spelling must still resolve to this registration.
A hidden entry does not borrow a visible namesake's expression. -/
def site (src : Entry) (name : DeclName) : Option ConstructorNames.Interpretation := do
  let d ← src.view.find? (·.name == name)
  let current ← ConstructorNames.lookup src.view d.source.kind d.source.label
  guard (current.name = name)
  return current

def headImage (src dst : Entry) (h : Hop) (name : DeclName) : Option (Term 0) :=
  match site src name with
  | some d => operatorImage src dst h d
  | none => some (.const name)

def installHeads (atHead : DeclName → Option (Term 0)) :
    List DeclName → Option (Bodies Tower.Head)
  | [] => some Tm.const
  | name :: names => do
    let term ← atHead name
    let tail ← installHeads atHead names
    return fun key => if key = name then term else tail key

/-- Read all source declarations, including operators absent from all
queries. Formation of these bodies is characterized by signature_iff. -/
def registry (src dst : Entry) (h : Hop) : Option (Bodies Tower.Head) :=
  if h.sorts.all (consistentSort src dst h) then
    installHeads (headImage src dst h) ((program src).profiles.map Prod.fst)
  else none

theorem registry_sorts (read : registry src dst h = some images) {row : String × String}
    (member : row ∈ h.sorts) : consistentSort src dst h row := by
  unfold registry at read
  split at read
  · exact List.all_eq_true.mp (by assumption) _ member
  · contradiction

private theorem installed {atHead : DeclName → Option (Term 0)} {names : List DeclName}
    (seen : installHeads atHead names = some images) (inside : name ∈ names) :
    atHead name = some (images name) := by
  induction names generalizing images with
  | nil => contradiction
  | cons x xs ih =>
    rw [installHeads] at seen
    obtain ⟨term,first,tail⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨rest,later,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    by_cases same : name = x
    · simpa only [same,ite_true] using first
    · simpa only [same,ite_false] using ih later ((List.mem_cons.mp inside).resolve_left same)

theorem registry_at (read : registry src dst h = some images)
    {profile : LanguageDef.DependentSignatures.Profile Tower.Head}
    (member : (name,profile) ∈ (program src).profiles) :
    headImage src dst h name = some (images name) := by
  unfold registry at read
  split at read
  · exact installed read (List.mem_map_of_mem member)
  · contradiction

theorem registry_at_view (read : registry src dst h = some images)
    (member : d ∈ src.view) : headImage src dst h d.name = some (images d.name) := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp member
  exact registry_at read (src.registered i)

#print axioms registry_at
#print axioms registry_at_view

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
