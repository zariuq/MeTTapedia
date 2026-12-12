module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HESubtypeDemands

/-!
# Recursive assembly of HE type families

Type synthesis is not call applicability. It reads internal child
families eagerly, then collects tuple and application types in order.
An untyped child has an empty internal family. A public undefined
type is supplied only at the outer query, after that assembly.

The reduced matcher delivers a complete ordered word or no completed
comparison. An empty word is evidence of rejection; an unfinished
word is not. The separate gradual match used for call applicability
does not supply this service.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEInferenceFamilies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Machines.ReadOnlyQuery
open Spec.Eval (SelectedTypePolicy)
open HEOrderedApplicability (Inferred isTypeSearchLimit)
open TypeReadSupply (Supply)

def ascribed : Inferred → Atom
  | .type type_ | .failure type_ _ => type_

def searchLimit : Inferred → Bool
  | .type _ => false
  | .failure _ diagnostic => isTypeSearchLimit diagnostic

def validTypes (family : List Inferred) : List Atom :=
  family.filterMap fun
    | .type type_ => some type_
    | .failure _ _ => none

def preferSearchLimits (family : List Inferred) : List Inferred :=
  if family.any searchLimit then family.filter searchLimit else family

structure Matcher (Presentation : Type) where
  empty : Presentation
  reduced : Presentation → Atom → Atom → Option (List Presentation)
  read : Presentation → Atom → Atom

def Matcher.ofTotal {Presentation : Type} (empty : Presentation)
    (reduced : Presentation → Atom → Atom → List Presentation) (read : Presentation → Atom → Atom) :
    Matcher Presentation :=
  ⟨empty,fun state actual formal => some (reduced state actual formal),read⟩

abbrev ChildFamily := Atom × List Inferred

def acceptsByShape (subject formal : Atom) (types : List Inferred) : Bool :=
  types.isEmpty || formal == Atom.undefinedType || formal == Atom.atomType || formal == getMetaType subject

def argumentTypes {Presentation : Type} (matcher : Matcher Presentation) (expression arrow range : Atom) :
    Nat → Presentation → List (ChildFamily × Atom) → Option (List Inferred)
  | _, state, [] => some [.type (matcher.read state range)]
  | position, state, ((child, family), formal) :: remaining =>
    if acceptsByShape child formal family then
      argumentTypes matcher expression arrow range (position + 1) state remaining
    else
      let types := validTypes family
      if types.isEmpty then some family else do
        let words ← types.mapM fun actual => matcher.reduced state actual formal
        let states := words.flatten
        if states.isEmpty then
          some (types.map fun actual => .failure arrow (mkError expression (.badArgType position formal actual)))
        else (states.mapM (fun reached =>
          argumentTypes matcher expression arrow range (position + 1) reached remaining)).map List.flatten

def applicationTypes {Presentation : Type} (matcher : Matcher Presentation)
    (expression : Atom) (children : List ChildFamily) (operator : Inferred) : Option (List Inferred) :=
  match FirstSuccessRecursiveStrategy.readPolicy (ascribed operator) with
  | none => some []
  | some signature =>
    if children.length = signature.argumentTypes.length then
      argumentTypes matcher expression signature.functionType signature.returnType 1 matcher.empty
        (children.zip signature.argumentTypes)
    else some [.failure signature.functionType (mkError expression .incorrectNumberOfArguments)]

def isArrow (inferred : Inferred) : Bool :=
  (FirstSuccessRecursiveStrategy.readPolicy (ascribed inferred)).isSome

def product : List (List Atom) → List (List Atom)
  | [] => [[]]
  | types :: later => types.flatMap fun type_ => (product later).map (type_ :: ·)

def tupleSeeds (values : List Inferred) (children : List ChildFamily) : List Atom :=
  (product (values.map ascribed :: children.map (fun child => child.2.map ascribed))).map Atom.expression

abbrev Answer := Option (List Inferred) × Supply
abbrev Declarations := Option (List Atom) × Supply

structure SourceReads (Key Value : Type) where
  declared : Supply → Atom → Program Key Value Declarations
  intrinsic : Supply → GroundedValue → Program Key Value (Option Atom × Supply)
  close : Supply → Atom → List Atom → Program Key Value Answer

/-- Tuples use the head's non-arrow occurrences. A reached child limit
skips the whole tuple lookup; otherwise the declared types close before
the combined tuple seed family closes. -/
def tuples {Key Value : Type} (source : SourceReads Key Value) (expression : Atom)
    (values arrows : List Inferred) (children : List ChildFamily) (supply : Supply) :
    Program Key Value Answer :=
  let limits := (values ++ arrows ++ children.flatMap Prod.snd).filter searchLimit
  if limits.isEmpty then
    bind (source.declared supply expression) fun
      | (none,reached) => .pure (none,reached)
      | (some written,reached) => bind (source.close reached expression written) fun declared =>
        match declared.1 with
        | none => .pure (none, declared.2)
        | some family =>
          if family.any searchLimit then .pure (some (family.filter searchLimit), declared.2)
          else source.close declared.2 expression (tupleSeeds values children ++ validTypes family)
  else .pure (some limits, supply)

def expressionTypes {Key Value Presentation : Type} (source : SourceReads Key Value)
    (matcher : Matcher Presentation) (expression : Atom) (heads : List Inferred)
    (children : List ChildFamily) (supply : Supply) : Program Key Value Answer :=
  let values := heads.filter (fun answer => !isArrow answer)
  let arrows := heads.filter isArrow
  map (fun (tuples, after) => (tuples.bind (fun family =>
    (arrows.mapM (applicationTypes matcher expression children)).map fun words =>
      preferSearchLimits (family ++ words.flatten)), after))
    (tuples source expression values arrows children supply)

def visitChildren {Key Value : Type} (child : Supply → Atom → Program Key Value Answer) :
    List Atom → Supply → Program Key Value (Option (List ChildFamily) × Supply)
  | [], supply => .pure (some [], supply)
  | atom :: later, supply =>
    bind (child supply atom) fun answer =>
      match answer.1 with
      | none => .pure (none, answer.2)
      | some family =>
        map (fun (rest, reached) => (rest.map ((atom, family) :: ·), reached))
          (visitChildren child later answer.2)

mutual

def syntaxHeight : Atom → Nat
  | .expression children => childrenHeight children + 1
  | .symbol _ | .var _ | .grounded _ => 1

def childrenHeight : List Atom → Nat
  | [] => 0
  | child :: later => max (syntaxHeight child) (childrenHeight later)

end

theorem child_height_le (atom : Atom) (children : List Atom) (present : atom ∈ children) :
    syntaxHeight atom ≤ childrenHeight children := by
  induction children with
  | nil => cases present
  | cons first later ih =>
    rcases List.mem_cons.mp present with rfl | later
    · exact Nat.le_max_left _ _
    · exact (ih later).trans (Nat.le_max_right _ _)

theorem visit_children_congr {Key Value : Type}
    (first second : Supply → Atom → Program Key Value Answer) (children : List Atom)
    (agree : ∀ child ∈ children, ∀ supply, first supply child = second supply child) (supply : Supply) :
    visitChildren first children supply = visitChildren second children supply := by
  induction children generalizing supply with
  | nil => rfl
  | cons child later ih =>
    simp only [visitChildren, agree child List.mem_cons_self,
      ih (fun atom seen => agree atom (List.mem_cons_of_mem _ seen))]

/-- The structural allowance is not the semantic subtype depth limit.
Running out of structural proof depth gives no completed type family. -/
def infer {Key Value Presentation : Type} (source : SourceReads Key Value) (matcher : Matcher Presentation) :
    Nat → Supply → Atom → Program Key Value Answer
  | 0, supply, _ => .pure (none, supply)
  | depth + 1, supply, subject =>
    match subject with
    | .var _ | .expression [] => .pure (some [], supply)
    | .grounded grounded =>
      map (fun answer => (some (answer.1.toList.map Inferred.type), answer.2))
        (source.intrinsic supply grounded)
    | .symbol _ =>
      bind (source.declared supply subject) fun
        | (none,reached) => .pure (none,reached)
        | (some seeds,reached) => source.close reached subject seeds
    | .expression (head :: arguments) =>
      bind (infer source matcher depth supply head) fun operator =>
        match operator.1 with
        | none => .pure (none, operator.2)
        | some heads =>
          bind (visitChildren (infer source matcher depth) arguments operator.2) fun children =>
            match children.1 with
            | none => .pure (none, children.2)
            | some families => expressionTypes source matcher subject heads families children.2

/-- Once the structural recursion covers the syntax, increasing its bound
cannot change either the result or the query program. Any remaining
incompletion belongs to a source read and not to the shape of the term. -/
theorem infer_depth_stable {Key Value Presentation : Type} (source : SourceReads Key Value)
    (matcher : Matcher Presentation) (depth extra : Nat) (supply : Supply)
    (subject : Atom) (covered : syntaxHeight subject ≤ depth) :
    infer source matcher (depth + extra) supply subject = infer source matcher depth supply subject := by
  induction depth generalizing supply subject with
  | zero => cases subject <;> simp [syntaxHeight] at covered
  | succ depth ih =>
    rw [Nat.succ_add]
    cases subject with
    | symbol _ | var _ | grounded _ => rfl
    | expression children =>
      cases children with
      | nil => rfl
      | cons head arguments =>
        have inside : ∀ child ∈ head :: arguments, syntaxHeight child ≤ depth := by
          intro child member
          have smaller := child_height_le child (head :: arguments) member
          simp only [syntaxHeight] at covered
          omega
        have headSame := ih supply head (inside head List.mem_cons_self)
        have remainingSame (seen : Supply) :
            visitChildren (infer source matcher (depth + extra)) arguments seen =
              visitChildren (infer source matcher depth) arguments seen :=
          visit_children_congr _ _ arguments
            (fun child member current => ih current child (inside child (List.mem_cons_of_mem _ member))) seen
        simp only [infer, headSame, remainingSame]

def publicQuery {Key Value Presentation : Type} (source : SourceReads Key Value) (matcher : Matcher Presentation)
    (depth : Nat) (supply : Supply) (subject : Atom) : Program Key Value (Option (List Inferred)) :=
  map ((Option.map HESubtypeDemands.publicFamily) ∘ Prod.fst) (infer source matcher depth supply subject)

theorem untyped_argument_gate {Presentation : Type} (matcher : Matcher Presentation)
    (expression arrow range child formal : Atom) (position : Nat) (state : Presentation)
    (rest : List (ChildFamily × Atom)) :
    argumentTypes matcher expression arrow range position state (((child, []), formal) :: rest) =
      argumentTypes matcher expression arrow range (position + 1) state rest := by
  simp [argumentTypes, acceptsByShape]

theorem limited_child_preempts_tuple_reads {Key Value : Type} (store : Key → Value)
    (source : SourceReads Key Value) (expression : Atom)
    (values arrows : List Inferred) (children : List ChildFamily) (supply : Supply)
    (hasLimit : ((values ++ arrows ++ children.flatMap Prod.snd).filter searchLimit).isEmpty = false) :
    run store (tuples source expression values arrows children supply) =
      ⟨(some ((values ++ arrows ++ children.flatMap Prod.snd).filter searchLimit), supply), []⟩ := by
  simp only [tuples, hasLimit, Bool.false_eq_true, ↓reduceIte, run]

theorem arrow_arity_is_a_type_diagnostic {Presentation : Type} (matcher : Matcher Presentation)
    (expression : Atom) (children : List ChildFamily) (operator : Inferred) (signature : SelectedTypePolicy)
    (arrow : FirstSuccessRecursiveStrategy.readPolicy (ascribed operator) = some signature)
    (wrong : children.length ≠ signature.argumentTypes.length) :
    applicationTypes matcher expression children operator =
      some [.failure signature.functionType (mkError expression .incorrectNumberOfArguments)] := by
  simp [applicationTypes, arrow, wrong]

#print axioms untyped_argument_gate
#print axioms infer_depth_stable
#print axioms limited_child_preempts_tuple_reads
#print axioms arrow_arity_is_a_type_diagnostic

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEInferenceFamilies
