module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Values

/-!
# Binding declarations read on codes

A rule's binding declaration says, for each metavariable, the sorts it depends on and the arguments written at its
occurrences. Here the rule, its declaration and the address of a premise are inputs. Reading a dependency
(`dependencies_computable`), the name at a child address (`occurrenceAt_computable`), the body of a quantified premise
(`quantifiedBody_computable`), the pattern at a site (`sitePattern_computable`), the arguments at an occurrence
(`arguments_computable`), the first occurrence and the binding arguments (`firstOccurrence_computable`,
`bindingArguments_computable`), and the passages of a frame (`atUse_computable`, `parameter_computable`,
`production_computable`) are computable on codes in all their data.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings captureDepth)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.PatternCode.CodeComputable'
open Mettapedia.OSLF.MeTTaIL.RuleBinding (occurrenceAt? quantifiedBody? sitePattern? occurrenceDeclared dependencies?
  arguments? implicitCapture)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (firstOccurrence? firstOccurrenceList? bindingArguments?)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (captureSpine)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Passage Frame Address BindingPlace atUse hasPremiseUse dependencySites)
open Mettapedia.OSLF.MeTTaIL.EngineCoded (stringBEq patternBEq captureDepth_computable parts_computable
  optionString_casesOn)
open CodeComputable

variable {α : Type} [Coded α]

theorem rule_typeContext : CodeComputable fun r : RewriteRule => r.typeContext := (fst.comp snd).comp rule_fields

/-- The member at a position, as the head of the members after it. -/
theorem getElem?_computable {β : Type} [Coded β] {members : α → List β} {position : α → ℕ}
    (hMembers : CodeComputable members) (hPosition : CodeComputable position) :
    CodeComputable fun a => (members a)[position a]? :=
  (list_head? (list_drop hPosition hMembers)).of_eq fun _ => List.head?_drop

/-! ## Dependencies -/

/-- **The dependencies declared for a metavariable are computable on codes** in the declaration and the name. -/
theorem dependencies_computable : CodeComputable₂ dependencies? := by
  have entries : CodeComputable fun x : RuleBindingSpec × String => x.1.dependencies.filter fun entry => entry.1 == x.2 :=
    list_filter (spec_dependencies.comp fst) (stringBEq.comp (pair (fst.comp snd) (snd.comp fst)))
  refine (CodeComputable.ite (nat_eq (list_length entries) (const 1))
    (option_some (snd.comp (list_getD ("", []) entries (const 0)))) option_none).of_eq fun x => ?_
  unfold dependencies?
  generalize x.1.dependencies.filter (fun entry => entry.1 == x.2) = found
  rcases found with _ | ⟨first, _ | ⟨second, rest⟩⟩ <;> simp

/-! ## The name at a child address -/

/-- The calls of reading the name at a child address: every part, with the rest of the address. -/
def occurrenceCalls (path : List ℕ) (pattern : Pattern) : List (List ℕ × Pattern) :=
  (parts pattern).map fun part => (path.tail, part)

/-- The name a free variable is. -/
def nameOf (pattern : Pattern) : Option String :=
  @Pattern.casesOn (fun _ => Option String) pattern (fun _ => none) some (fun _ _ => none) (fun _ _ => none)
    (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none)

/-- The name at a child address, from the names at the rest of the address in the parts. -/
def occurrenceCombine (path : List ℕ) (pattern : Pattern) (values : List (Option String)) : Option String :=
  if path.length = 0 then nameOf pattern
  else @Pattern.casesOn (fun _ => Option String) pattern (fun _ => none) (fun _ => none)
    (fun _ _ => values.getD (path.headD 0) none) (fun _ _ => values.getD (path.headD 0) none)
    (fun _ _ _ => values.getD (path.headD 0) none) (fun _ _ => values.getD (path.headD 0) none)
    (fun _ elements rest => if path.headD 0 < elements.length then values.getD (path.headD 0) none
      else if (path.headD 0 == elements.length && path.tail.isEmpty) = true then rest else none)

theorem getD_map_none {β : Type} (f : Pattern → Option β) (items : List Pattern) (index : ℕ) :
    (items.map f).getD index none = (items[index]?).bind f := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases items[index]? <;> rfl

theorem occurrence_node (path : List ℕ) (pattern : Pattern) :
    occurrenceAt? pattern path = occurrenceCombine path pattern ((occurrenceCalls path pattern).map fun call =>
      occurrenceAt? call.2 call.1) := by
  cases path with
  | nil => cases pattern <;> simp [occurrenceAt?, occurrenceCombine, nameOf]
  | cons index rest =>
      cases pattern with
      | bvar => simp [occurrenceAt?, occurrenceCombine]
      | fvar => simp [occurrenceAt?, occurrenceCombine]
      | apply label arguments =>
          simp only [occurrenceCombine, occurrenceCalls, parts, List.length_cons, Nat.add_one_ne_zero, ↓reduceIte,
            List.headD_cons, List.tail_cons, List.map_map, Function.comp_def]
          rw [getD_map_none (fun part => occurrenceAt? part rest)]
          rfl
      | lambda binder body =>
          cases index <;> simp [occurrenceAt?, occurrenceCombine, occurrenceCalls, parts]
      | multiLambda arity binders body =>
          cases index <;> simp [occurrenceAt?, occurrenceCombine, occurrenceCalls, parts]
      | subst body replacement =>
          rcases index with _ | _ | index <;> simp [occurrenceAt?, occurrenceCombine, occurrenceCalls, parts]
      | collection kind elements restName =>
          simp only [occurrenceCombine, occurrenceCalls, parts, List.length_cons, Nat.add_one_ne_zero, ↓reduceIte,
            List.headD_cons, List.tail_cons, List.map_map, Function.comp_def]
          rw [getD_map_none (fun part => occurrenceAt? part rest)]
          simp only [occurrenceAt?]
          by_cases inside : index < elements.length
          · simp only [inside, ↓reduceIte]
          · simp only [inside, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff]

theorem occurrenceCalls_computable : CodeComputable₂ occurrenceCalls :=
  list_map (image := fun (x : List ℕ × Pattern) (part : Pattern) => (x.1.tail, part))
    (parts_computable.comp snd) (pair (list_tail (fst.comp fst)) snd)

theorem nameOf_computable : CodeComputable nameOf :=
  (casesOn (pattern := fun p : Pattern => p) (onBVar := fun _ _ => (none : Option String))
    (onFVar := fun _ name => some name) (onApply := fun _ _ _ => none) (onLambda := fun _ _ _ => none)
    (onMultiLambda := fun _ _ _ _ => none) (onSubst := fun _ _ _ => none) (onCollection := fun _ _ _ _ => none)
    CodeComputable.id (const none) (someString_computable.comp snd) (const none) (const none) (const none)
    (const none) (const none)).of_eq fun p => by cases p <;> rfl

theorem occurrenceCombine_computable :
    CodeComputable fun x : List ℕ × Pattern × List (Option String) => occurrenceCombine x.1 x.2.1 x.2.2 := by
  have head : CodeComputable fun x : List ℕ × Pattern × List (Option String) => x.1.headD 0 :=
    (list_headI fst).of_eq fun x => by cases x.1 <;> rfl
  have chosen : CodeComputable fun x : List ℕ × Pattern × List (Option String) => x.2.2.getD (x.1.headD 0) none :=
    list_getD none (snd.comp snd) head
  have collectionCase : CodeComputable fun y : (List ℕ × Pattern × List (Option String)) × CollType × List Pattern ×
      Option String =>
      if y.1.1.headD 0 < y.2.2.1.length then y.1.2.2.getD (y.1.1.headD 0) none
      else if (y.1.1.headD 0 == y.2.2.1.length && y.1.1.tail.isEmpty) = true then y.2.2.2 else none :=
    (CodeComputable.ite (nat_lt (head.comp fst) (list_length (fst.comp (snd.comp snd)))) (chosen.comp fst)
      (CodeComputable.ite (CodeComputable.and (EngineCoded.natBEq.comp (pair (head.comp fst)
          (list_length (fst.comp (snd.comp snd))))) (isEmpty_computable'.comp (list_tail (fst.comp fst))))
        (snd.comp (snd.comp snd)) (const none))).of_eq fun y => by
      by_cases inside : y.1.1.headD 0 < y.2.2.1.length <;>
        simp only [inside, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
  exact (CodeComputable.ite (nat_eq (list_length fst) (const 0)) (nameOf_computable.comp (fst.comp snd))
    (casesOn (pattern := fun x : List ℕ × Pattern × List (Option String) => x.2.1)
      (onBVar := fun _ _ => (none : Option String)) (onFVar := fun _ _ => none)
      (onApply := fun x _ _ => x.2.2.getD (x.1.headD 0) none) (onLambda := fun x _ _ => x.2.2.getD (x.1.headD 0) none)
      (onMultiLambda := fun x _ _ _ => x.2.2.getD (x.1.headD 0) none)
      (onSubst := fun x _ _ => x.2.2.getD (x.1.headD 0) none)
      (onCollection := fun x _ elements rest => if x.1.headD 0 < elements.length then x.2.2.getD (x.1.headD 0) none
        else if (x.1.headD 0 == elements.length && x.1.tail.isEmpty) = true then rest else none)
      (fst.comp snd) (const none) (const none) (chosen.comp fst) (chosen.comp fst) (chosen.comp fst) (chosen.comp fst)
      collectionCase)).of_eq fun x => by
    unfold occurrenceCombine
    by_cases empty : x.1.length = 0 <;> simp only [empty, decide_true, decide_false, ↓reduceIte]
    rfl

/-- **The name at a child address is computable on codes** in the address and the pattern. -/
theorem occurrenceAt_computable : CodeComputable fun x : Pattern × List ℕ => occurrenceAt? x.1 x.2 :=
  ((structural (value := fun path pattern => occurrenceAt? pattern path) (calls := occurrenceCalls)
    (combine := occurrenceCombine) occurrence_node
    (fun path pattern call member => by
      obtain ⟨part, inside, rfl⟩ := List.mem_map.mp member
      exact patternCode_lt_of_mem_parts inside)
    occurrenceCalls_computable occurrenceCombine_computable).comp (pair snd fst)).of_eq fun _ => rfl

/-! ## The body of a quantified premise -/

/-- The body of a quantified premise, as the only part of a premise. -/
def premiseBody (premise : Premise) : List Premise :=
  casePremise (fun _ => []) (fun _ _ => []) (fun _ => []) (fun _ _ => []) (fun _ _ body => [body]) premise

/-- The body after one more quantifier, from the body of the quantified premise. -/
def bodyCombine (premise : Premise) (values : List (Option Premise)) : Option Premise :=
  casePremise (fun _ => none) (fun _ _ => none) (fun _ => none) (fun _ _ => none) (fun _ _ _ => values.headD none)
    premise

theorem premiseBody_computable : CodeComputable premiseBody :=
  premise_cases (premise := fun p : Premise => p) CodeComputable.id (const []) (const []) (const []) (const [])
    (list_cons (snd.comp (snd.comp snd)) (const []))

/-- **The body below a number of quantifiers is computable on codes** in the number and the premise. -/
theorem quantifiedBody_computable : CodeComputable₂ quantifiedBody? :=
  fuel (base := fun premise => some premise) (calls := fun _ premise => premiseBody premise)
    (combine := fun _ premise values => bodyCombine premise values) (fun _ => rfl)
    (fun count premise => by cases premise <;> rfl) (option_some CodeComputable.id)
    (premiseBody_computable.comp snd)
    (premise_cases (premise := fun x : ℕ × Premise × List (Option Premise) => x.2.1) (fst.comp snd) (const none)
      (const none) (const none) (const none)
      ((list_headI (snd.comp (snd.comp fst))).of_eq fun x => by cases x.1.2.2 <;> rfl))

/-! ## The pattern at a site -/

/-- The argument of a premise at a position: the term of a freshness condition, an endpoint of a step, an argument
of a query. -/
def premiseArgument (argument : ℕ) (premise : Premise) : Option Pattern :=
  casePremise (fun condition => if argument == 0 then some condition.term else none)
    (fun source target => if argument == 0 then some source else if argument == 1 then some target else none)
    (fun step => if argument == 0 then some step.source else if argument == 1 then some step.target else none)
    (fun _ arguments => arguments[argument]?) (fun _ _ _ => none) premise

theorem premiseArgument_computable : CodeComputable₂ premiseArgument := by
  have isZero : CodeComputable fun x : ℕ × Premise => x.1 == 0 := EngineCoded.natBEq.comp (pair fst (const 0))
  have isOne : CodeComputable fun x : ℕ × Premise => x.1 == 1 := EngineCoded.natBEq.comp (pair fst (const 1))
  exact premise_cases (premise := fun x : ℕ × Premise => x.2) snd
    (CodeComputable.ite (isZero.comp fst) (option_some (snd.comp (fresh_fields.comp snd))) option_none)
    (CodeComputable.ite (isZero.comp fst) (option_some (fst.comp snd))
      (CodeComputable.ite (isOne.comp fst) (option_some (snd.comp snd)) option_none))
    (CodeComputable.ite (isZero.comp fst) (option_some (fst.comp (snd.comp (snd.comp (scoped_fields.comp snd)))))
      (CodeComputable.ite (isOne.comp fst) (option_some (snd.comp (snd.comp (snd.comp (scoped_fields.comp snd)))))
        option_none))
    (getElem?_computable (snd.comp snd) (fst.comp fst)) option_none

/-- **The pattern at a site of a rule is computable on codes** in the rule and the site. -/
theorem sitePattern_computable : CodeComputable₂ sitePattern? := by
  have premiseCase : CodeComputable fun x : (RewriteRule × RulePatternSite) × ℕ × ℕ × ℕ =>
      (x.1.1.premises[x.2.1]?).bind fun premise => (quantifiedBody? x.2.2.1 premise).bind fun body =>
        premiseArgument x.2.2.2 body :=
    bindOf (fun (x : (RewriteRule × RulePatternSite) × ℕ × ℕ × ℕ) (premise : Premise) =>
        (quantifiedBody? x.2.2.1 premise).bind fun body => premiseArgument x.2.2.2 body)
      (getElem?_computable (rule_premises.comp (fst.comp fst)) (fst.comp snd))
      (bindOf (fun (y : ((RewriteRule × RulePatternSite) × ℕ × ℕ × ℕ) × Premise) (body : Premise) =>
          premiseArgument y.1.2.2.2 body)
        (quantifiedBody_computable.comp (pair (fst.comp (snd.comp (snd.comp fst))) snd))
        (premiseArgument_computable.comp (pair (snd.comp (snd.comp (snd.comp (fst.comp fst)))) snd)))
  refine (site_cases (site := fun x : RewriteRule × RulePatternSite => x.2)
    (onLeft := fun x => some x.1.left) (onRight := fun x => some x.1.right)
    (onPremise := fun x index quantifiers argument => (x.1.premises[index]?).bind fun premise =>
      (quantifiedBody? quantifiers premise).bind fun body => premiseArgument argument body)
    snd (option_some (rule_left.comp fst)) (option_some (rule_right.comp fst)) premiseCase).of_eq fun x => ?_
  rcases x with ⟨rule, site⟩
  cases site with
  | left => rfl
  | right => rfl
  | premise index quantifiers argument =>
      simp only [caseSite, sitePattern?, Option.bind_eq_bind]
      cases rule.premises[index]? with
      | none => rfl
      | some premise =>
          simp only [Option.bind_some]
          cases quantifiedBody? quantifiers premise with
          | none => rfl
          | some body => cases body <;> rfl

/-- **Whether an occurrence names an actual site of a rule is computable on codes.** -/
theorem occurrenceDeclared_computable : CodeComputable₂ occurrenceDeclared := by
  have found : CodeComputable fun x : RewriteRule × MetavariableOccurrence =>
      (sitePattern? x.1 x.2.site).bind (occurrenceAt? · x.2.path) :=
    (option_casesOn (onNone := fun _ => (none : Option String))
      (onSome := fun (x : RewriteRule × MetavariableOccurrence) (pattern : Pattern) => occurrenceAt? pattern x.2.path)
      (sitePattern_computable.comp (pair fst (occurrence_site.comp snd))) (const none)
      (occurrenceAt_computable.comp (pair snd (occurrence_path.comp (snd.comp fst))))).of_eq fun x => by
      cases sitePattern? x.1 x.2.site <;> rfl
  refine (optionString_casesOn (onNone := fun _ => false) (onSome := fun x name => name == x.2.name) found
    (const false) (stringBEq.comp (pair snd (occurrence_name.comp (snd.comp fst))))).of_eq fun x => ?_
  unfold occurrenceDeclared
  cases (sitePattern? x.1 x.2.site).bind (occurrenceAt? · x.2.path) with
  | none => rfl
  | some name =>
      by_cases same : name = x.2.name <;> simp [same]

/-! ## The arguments at an occurrence -/

/-- The default occurrence. -/
def noOccurrence : MetavariableOccurrence := ⟨"", .left, [], []⟩

/-- The choice among the declared occurrences at a place: none declared reads the empty spine of a metavariable with
no dependencies; one declared reads its arguments; more than one reads nothing. -/
def argumentsChoice (rule : RewriteRule) (dependencies : List TypeExpr) (matching : List MetavariableOccurrence) :
    Option (List Pattern) :=
  if matching.length = 0 then (if dependencies.isEmpty then some [] else none)
  else if matching.length = 1 then
    (if (occurrenceDeclared rule (matching.getD 0 noOccurrence) &&
        (matching.getD 0 noOccurrence).arguments.length == dependencies.length) = true then
      some (matching.getD 0 noOccurrence).arguments else none)
  else none

theorem arguments_eq (rule : RewriteRule) (spec : RuleBindingSpec) (name : String) (site : RulePatternSite)
    (path : List ℕ) :
    arguments? rule spec name site path = (dependencies? spec name).bind fun dependencies =>
      if occurrenceDeclared rule { name, site, path, arguments := [] } = true then
        argumentsChoice rule dependencies (spec.occurrences.filter fun occurrence =>
          occurrence.name == name && occurrence.site == site && occurrence.path == path)
      else none := by
  unfold arguments?
  cases dependencies? spec name with
  | none => rfl
  | some dependencies =>
      simp only [Option.bind_some]
      by_cases declared : occurrenceDeclared rule { name, site, path, arguments := [] } = true
      · simp only [declared, ↓reduceIte, guard, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
        generalize spec.occurrences.filter (fun occurrence =>
          occurrence.name == name && occurrence.site == site && occurrence.path == path) = found
        rcases found with _ | ⟨first, _ | ⟨other, rest⟩⟩ <;> simp [argumentsChoice]
      · simp [declared, guard]

theorem argumentsChoice_computable :
    CodeComputable fun x : RewriteRule × List TypeExpr × List MetavariableOccurrence =>
      argumentsChoice x.1 x.2.1 x.2.2 := by
  have occurrences : CodeComputable fun x : RewriteRule × List TypeExpr × List MetavariableOccurrence => x.2.2 :=
    snd.comp snd
  have first := list_getD noOccurrence occurrences (const 0)
  refine (CodeComputable.ite (nat_eq (list_length occurrences) (const 0))
    (CodeComputable.ite (isEmpty_computable'.comp (fst.comp snd)) (const (some [])) option_none)
    (CodeComputable.ite (nat_eq (list_length occurrences) (const 1))
      (CodeComputable.ite (CodeComputable.and (occurrenceDeclared_computable.comp (pair fst first))
          (EngineCoded.natBEq.comp (pair (list_length (occurrence_arguments.comp first)) (list_length (fst.comp snd)))))
        (option_some (occurrence_arguments.comp first)) option_none)
      option_none)).of_eq fun x => by
    unfold argumentsChoice
    by_cases none' : x.2.2.length = 0
    · simp [none']
    · by_cases one : x.2.2.length = 1 <;> simp [none', one]

/-- What the arguments at an occurrence read: the rule, the declaration, the name, the site and the child address. -/
abbrev ArgumentsInput := RewriteRule × RuleBindingSpec × String × RulePatternSite × List ℕ

/-- **The arguments declared at an occurrence are computable on codes** in the rule, the declaration, the name, the
site and the child address. -/
theorem arguments_computable :
    CodeComputable fun x : ArgumentsInput => arguments? x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have name : CodeComputable fun x : ArgumentsInput => x.2.2.1 := fst.comp (snd.comp snd)
  have site : CodeComputable fun x : ArgumentsInput => x.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have path : CodeComputable fun x : ArgumentsInput => x.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have declared : CodeComputable fun x : ArgumentsInput =>
      occurrenceDeclared x.1 { name := x.2.2.1, site := x.2.2.2.1, path := x.2.2.2.2, arguments := [] } :=
    occurrenceDeclared_computable.comp (pair fst (occurrence_mk.comp (pair name (pair site (pair path (const []))))))
  have found : CodeComputable fun x : ArgumentsInput => x.2.1.occurrences.filter fun occurrence =>
      occurrence.name == x.2.2.1 && occurrence.site == x.2.2.2.1 && occurrence.path == x.2.2.2.2 :=
    list_filter (spec_occurrences.comp (fst.comp snd))
      (CodeComputable.and (CodeComputable.and (stringBEq.comp (pair (occurrence_name.comp snd) (name.comp fst)))
        (siteBEq.comp (pair (occurrence_site.comp snd) (site.comp fst))))
        (natListBEq.comp (pair (occurrence_path.comp snd) (path.comp fst))))
  refine (bindOf (fun x dependencies =>
      if occurrenceDeclared x.1 { name := x.2.2.1, site := x.2.2.2.1, path := x.2.2.2.2, arguments := [] } = true then
        argumentsChoice x.1 dependencies (x.2.1.occurrences.filter fun occurrence =>
          occurrence.name == x.2.2.1 && occurrence.site == x.2.2.2.1 && occurrence.path == x.2.2.2.2)
      else none)
    (dependencies_computable.comp (pair (fst.comp snd) name))
    (CodeComputable.ite (declared.comp fst) (argumentsChoice_computable.comp (pair (fst.comp fst) (pair snd
      (found.comp fst)))) option_none)).of_eq fun x => (arguments_eq _ _ _ _ _).symm

/-! ## The binding occurrence -/

/-- The first index whose value is some path, with the index prepended. -/
def firstIndexed (values : List (Option (List ℕ))) : Option (List ℕ) :=
  (List.range values.length).findSome? fun index => (values.getD index none).map (index :: ·)

theorem firstOccurrenceList_eq (name : String) : ∀ (start : ℕ) (patterns : List Pattern),
    firstOccurrenceList? name start patterns =
      (List.range patterns.length).findSome? fun index =>
        ((patterns.map (firstOccurrence? name)).getD index none).map ((start + index) :: ·)
  | _, [] => by simp [firstOccurrenceList?]
  | start, pattern :: patterns => by
      rw [List.length_cons, List.range_succ_eq_map, List.findSome?_cons]
      simp only [firstOccurrenceList?, List.map_cons, List.getD_cons_zero, Nat.add_zero]
      cases firstOccurrence? name pattern with
      | some path => rfl
      | none =>
          simp only [Option.map_none, List.findSome?_map, Function.comp_def, List.getD_cons_succ]
          rw [firstOccurrenceList_eq name (start + 1) patterns]
          congr 1
          funext index
          rw [Nat.add_assoc, Nat.add_comm 1 index]

/-- The first occurrence in a pattern, from the first occurrences in its parts. -/
def firstCombine (name : String) (pattern : Pattern) (values : List (Option (List ℕ))) : Option (List ℕ) :=
  @Pattern.casesOn (fun _ => Option (List ℕ)) pattern (fun _ => none)
    (fun other => if other == name then some [] else none) (fun _ _ => firstIndexed values)
    (fun _ _ => firstIndexed values) (fun _ _ _ => firstIndexed values) (fun _ _ => firstIndexed values)
    (fun _ elements rest => match firstIndexed values with
      | some path => some path
      | none => Option.casesOn (motive := fun _ => Option (List ℕ)) rest none fun other =>
          if other == name then some [elements.length] else none)

theorem first_node (name : String) (pattern : Pattern) :
    firstOccurrence? name pattern = firstCombine name pattern
      (((parts pattern).map fun part => (name, part)).map fun call => firstOccurrence? call.1 call.2) := by
  have listed : ∀ patterns : List Pattern, firstOccurrenceList? name 0 patterns =
      firstIndexed (patterns.map (firstOccurrence? name)) := fun patterns => by
    rw [firstOccurrenceList_eq, firstIndexed, List.length_map]
    simp only [Nat.zero_add]
  cases pattern with
  | bvar => rfl
  | fvar other => rfl
  | apply label arguments =>
      simp only [firstOccurrence?, firstCombine, parts, List.map_map, Function.comp_def, listed]
  | lambda binder body =>
      simp only [firstOccurrence?, firstCombine, parts, List.map_cons, List.map_nil, firstIndexed]
      cases firstOccurrence? name body <;> rfl
  | multiLambda arity binders body =>
      simp only [firstOccurrence?, firstCombine, parts, List.map_cons, List.map_nil, firstIndexed]
      cases firstOccurrence? name body <;> rfl
  | subst body replacement =>
      simp only [firstOccurrence?, firstCombine, parts, List.map_cons, List.map_nil, firstIndexed]
      cases firstOccurrence? name body <;> cases firstOccurrence? name replacement <;> rfl
  | collection kind elements rest =>
      simp only [firstOccurrence?, firstCombine, parts, List.map_map, Function.comp_def, listed]
      cases firstIndexed (elements.map (firstOccurrence? name)) <;> cases rest <;> rfl

theorem firstIndexed_computable : CodeComputable firstIndexed :=
  list_findSome? (list_range (list_length CodeComputable.id))
    (option_map (image := fun (y : List (Option (List ℕ)) × ℕ) path => y.2 :: path)
      (list_getD none fst snd) (list_cons (snd.comp fst) snd))

theorem firstCombine_computable :
    CodeComputable fun x : String × Pattern × List (Option (List ℕ)) => firstCombine x.1 x.2.1 x.2.2 := by
  have first : CodeComputable fun x : String × Pattern × List (Option (List ℕ)) => firstIndexed x.2.2 :=
    firstIndexed_computable.comp (snd.comp snd)
  have restCase : CodeComputable fun y : (String × Pattern × List (Option (List ℕ))) × CollType × List Pattern ×
      Option String =>
      Option.casesOn (motive := fun _ => Option (List ℕ)) y.2.2.2 none fun other =>
        if other == y.1.1 then some [y.2.2.1.length] else none :=
    optionString_casesOn (snd.comp (snd.comp snd)) (const none)
      (CodeComputable.ite (stringBEq.comp (pair snd (fst.comp (fst.comp fst))))
        (option_some (list_cons (list_length (fst.comp (snd.comp (snd.comp fst)))) (const []))) option_none)
  have collectionCase : CodeComputable fun y : (String × Pattern × List (Option (List ℕ))) × CollType ×
      List Pattern × Option String =>
      match firstIndexed y.1.2.2 with
      | some path => some path
      | none => Option.casesOn (motive := fun _ => Option (List ℕ)) y.2.2.2 none fun other =>
          if other == y.1.1 then some [y.2.2.1.length] else none :=
    (option_casesOn (first.comp fst) restCase (option_some snd)).of_eq fun y => by
      cases firstIndexed y.1.2.2 <;> rfl
  exact (casesOn (pattern := fun x : String × Pattern × List (Option (List ℕ)) => x.2.1)
    (onBVar := fun _ _ => none) (onFVar := fun x other => if other == x.1 then some [] else none)
    (onApply := fun x _ _ => firstIndexed x.2.2) (onLambda := fun x _ _ => firstIndexed x.2.2)
    (onMultiLambda := fun x _ _ _ => firstIndexed x.2.2) (onSubst := fun x _ _ => firstIndexed x.2.2)
    (onCollection := fun x _ elements rest => match firstIndexed x.2.2 with
      | some path => some path
      | none => Option.casesOn (motive := fun _ => Option (List ℕ)) rest none fun other =>
          if other == x.1 then some [elements.length] else none)
    (fst.comp snd) (const none)
    (CodeComputable.ite (stringBEq.comp (pair snd (fst.comp fst))) (const (some [])) option_none)
    (first.comp fst) (first.comp fst) (first.comp fst) (first.comp fst) collectionCase).of_eq fun _ => rfl

/-- **The first occurrence of a metavariable is computable on codes** in the name and the pattern. -/
theorem firstOccurrence_computable : CodeComputable₂ firstOccurrence? :=
  structural (value := firstOccurrence?) (calls := fun name pattern => (parts pattern).map fun part => (name, part))
    (combine := firstCombine) first_node
    (fun name pattern call member => by
      obtain ⟨part, inside, rfl⟩ := List.mem_map.mp member
      exact patternCode_lt_of_mem_parts inside)
    (list_map (image := fun (x : String × Pattern) (part : Pattern) => (x.1, part)) (parts_computable.comp snd)
      (pair (fst.comp fst) snd))
    firstCombine_computable

/-- **The capture spine is computable on codes** in the capture and the depth. -/
theorem captureSpine_computable : CodeComputable₂ captureSpine :=
  list_map (image := fun (x : ℕ × ℕ) (i : ℕ) => Pattern.bvar (x.2 - x.1 + i)) (list_range fst)
    (bvar (nat_add (nat_sub (snd.comp fst) (fst.comp fst)) snd))

/-- **The arguments of a binding occurrence are computable on codes** in the rule, the declaration, the capture and
the name. -/
theorem bindingArguments_computable :
    CodeComputable fun x : RewriteRule × RuleBindingSpec × ℕ × String => bindingArguments? x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (option_casesOn (onNone := fun x => some (captureSpine x.2.2.1 x.2.2.1))
    (onSome := fun x path => arguments? x.1 x.2.1 x.2.2.2 .left path)
    (firstOccurrence_computable.comp (pair (snd.comp (snd.comp snd)) (rule_left.comp fst)))
    (option_some (captureSpine_computable.comp (pair (fst.comp (snd.comp snd)) (fst.comp (snd.comp snd)))))
    (arguments_computable.comp (pair (fst.comp fst) (pair (fst.comp (snd.comp fst)) (pair
      (snd.comp (snd.comp (snd.comp fst))) (pair (const RulePatternSite.left) snd)))))).of_eq fun x => by
    unfold bindingArguments?
    cases firstOccurrence? x.2.2.2 x.1.left <;> rfl

/-! ## Uses and captures -/

/-- Whether a site is a premise's. -/
def isPremiseSite (site : RulePatternSite) : Bool := caseSite false false (fun _ _ _ => true) site

theorem isPremiseSite_computable : CodeComputable isPremiseSite :=
  site_cases (site := fun s : RulePatternSite => s) CodeComputable.id (const false) (const false) (const true)

theorem hasPremiseUse_computable : CodeComputable₂ hasPremiseUse :=
  (list_any (test := fun x u => u.name == x.2 && isPremiseSite u.site) (spec_occurrences.comp fst)
    (CodeComputable.and (stringBEq.comp (pair (occurrence_name.comp snd) (snd.comp fst)))
      (isPremiseSite_computable.comp (occurrence_site.comp snd)))).of_eq fun x => by
    unfold hasPremiseUse
    congr 1
    funext u
    cases u.site <;> rfl

theorem implicitCapture_computable :
    CodeComputable fun x : RewriteRule × RuleBindingSpec × String => implicitCapture x.1 x.2.1 x.2.2 :=
  CodeComputable.and (CodeComputable.and
    (list_any (test := fun (x : RewriteRule × RuleBindingSpec × String) (v : String × TypeExpr) => v.1 == x.2.2)
      (rule_typeContext.comp fst) (stringBEq.comp (pair (fst.comp snd) (snd.comp (snd.comp fst)))))
    (CodeComputable.not (list_any (test := fun (x : RewriteRule × RuleBindingSpec × String)
        (v : String × List TypeExpr) => v.1 == x.2.2) (spec_dependencies.comp (fst.comp snd))
      (stringBEq.comp (pair (fst.comp snd) (snd.comp (snd.comp fst)))))))
    (CodeComputable.not (list_any (test := fun (x : RewriteRule × RuleBindingSpec × String)
        (v : MetavariableOccurrence) => v.name == x.2.2) (spec_occurrences.comp (fst.comp snd))
      (stringBEq.comp (pair (occurrence_name.comp snd) (snd.comp (snd.comp fst))))))

/-! ## The binding of an address -/

/-- **The binding of a metavariable at an address is computable on codes** in the address, the name and the depth. -/
theorem binding_computable :
    CodeComputable fun x : Address × String × ℕ => x.1.binding? x.2.1 x.2.2 := by
  have occurrenceCase : CodeComputable fun y : (Address × String × ℕ) × List TypeExpr =>
      (bindingArguments? y.1.1.rule y.1.1.spec y.1.2.2 y.1.2.1).map fun arguments => (y.2, y.1.2.2, arguments) :=
    option_map (image := fun y arguments => (y.2, y.1.2.2, arguments))
      (bindingArguments_computable.comp (pair (address_rule.comp (fst.comp fst)) (pair (address_spec.comp (fst.comp fst))
        (pair (snd.comp (snd.comp fst)) (fst.comp (snd.comp fst))))))
      (pair (snd.comp fst) (pair (snd.comp (snd.comp (fst.comp fst))) snd))
  have parametersCase : CodeComputable fun y : (Address × String × ℕ) × List TypeExpr =>
      some (y.2, y.2.length, captureSpine y.2.length y.2.length) :=
    option_some (pair snd (pair (list_length snd) (captureSpine_computable.comp (pair (list_length snd)
      (list_length snd)))))
  refine (bindOf (fun x domains => casePlace
      ((bindingArguments? x.1.rule x.1.spec x.2.2 x.2.1).map fun arguments => (domains, x.2.2, arguments))
      (some (domains, domains.length, captureSpine domains.length domains.length)) x.1.place)
    (dependencies_computable.comp (pair (address_spec.comp fst) (fst.comp snd)))
    (place_cases (address_place.comp (fst.comp fst)) occurrenceCase parametersCase)).of_eq fun x => ?_
  unfold Address.binding?
  cases dependencies? x.1.spec x.2.1 with
  | none => rfl
  | some domains =>
      simp only [Option.bind_some, Option.bind_eq_bind]
      cases x.1.place with
      | occurrence =>
          simp only [casePlace]
          cases bindingArguments? x.1.rule x.1.spec x.2.2 x.2.1 <;> rfl
      | parameters => rfl

/-- The passage by the capture convention. -/
def implicitPassage (receiving : Bool) (bound : Option ℕ) (depth : ℕ) : Passage :=
  if receiving then .move depth (bound.getD 0)
  else Option.casesOn (motive := fun _ => Passage) bound .keep fun d => .move d depth

theorem implicitPassage_computable :
    CodeComputable fun x : Bool × Option ℕ × ℕ => implicitPassage x.1 x.2.1 x.2.2 :=
  CodeComputable.ite fst (passage_move.comp (pair (snd.comp snd) (option_getD (fst.comp snd) (const 0))))
    (option_casesOn (fst.comp snd) passage_keep (passage_move.comp (pair snd (snd.comp (snd.comp fst)))))

/-- The passage at a declared use: through the binding at the occurrence and the arguments written at the use. -/
def declaredPassage (receiving : Bool) (depth : ℕ) (binding : Option (List TypeExpr × ℕ × List Pattern))
    (arguments : Option (List Pattern)) : Passage :=
  match binding, arguments with
  | some (domains, d, params), some args =>
      if receiving then .apply domains depth args d params 0 else .apply domains d params depth args 0
  | _, _ => .blocked

theorem declaredPassage_computable :
    CodeComputable fun x : Bool × ℕ × Option (List TypeExpr × ℕ × List Pattern) × Option (List Pattern) =>
      declaredPassage x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have both : CodeComputable fun y : (Bool × ℕ × Option (List TypeExpr × ℕ × List Pattern) × Option (List Pattern)) ×
      (List TypeExpr × ℕ × List Pattern) =>
      Option.casesOn (motive := fun _ => Passage) y.1.2.2.2 Passage.blocked fun args =>
        if y.1.1 then Passage.apply y.2.1 y.1.2.1 args y.2.2.1 y.2.2.2 0
        else Passage.apply y.2.1 y.2.2.1 y.2.2.2 y.1.2.1 args 0 :=
    option_casesOn (snd.comp (snd.comp (snd.comp fst))) passage_blocked
      (CodeComputable.ite (fst.comp (fst.comp fst))
        (passage_apply.comp (pair (fst.comp (snd.comp fst)) (pair (fst.comp (snd.comp (fst.comp fst))) (pair snd
          (pair (fst.comp (snd.comp (snd.comp fst))) (pair (snd.comp (snd.comp (snd.comp fst))) (const 0)))))))
        (passage_apply.comp (pair (fst.comp (snd.comp fst)) (pair (fst.comp (snd.comp (snd.comp fst))) (pair
          (snd.comp (snd.comp (snd.comp fst))) (pair (fst.comp (snd.comp (fst.comp fst))) (pair snd (const 0))))))))
  refine (option_casesOn (onNone := fun _ => Passage.blocked)
    (onSome := fun (x : Bool × ℕ × Option (List TypeExpr × ℕ × List Pattern) × Option (List Pattern))
      (found : List TypeExpr × ℕ × List Pattern) =>
      Option.casesOn (motive := fun _ => Passage) x.2.2.2 Passage.blocked fun args =>
        if x.1 then Passage.apply found.1 x.2.1 args found.2.1 found.2.2 0
        else Passage.apply found.1 found.2.1 found.2.2 x.2.1 args 0)
    (fst.comp (snd.comp snd)) passage_blocked both).of_eq fun x => ?_
  rcases x with ⟨receiving, depth, binding, arguments⟩
  rcases binding with _ | ⟨domains, d, params⟩ <;> cases arguments <;> rfl

/-- Whether a use follows the capture convention at an address: a quantified local, or a metavariable with no
premise use and no dependencies. -/
def conventional (a : Address) (name : String) : Bool :=
  a.locals.contains name || (!hasPremiseUse a.spec name && (dependencies? a.spec name).all List.isEmpty)

theorem conventional_computable : CodeComputable₂ conventional :=
  CodeComputable.or (list_contains stringCode_injective' (address_locals.comp fst) snd)
    (CodeComputable.and (CodeComputable.not (hasPremiseUse_computable.comp (pair (address_spec.comp fst) snd)))
      ((option_casesOn (onNone := fun _ => true) (onSome := fun _ domains => domains.isEmpty)
        (dependencies_computable.comp (pair (address_spec.comp fst) snd)) (const true)
        (isEmpty_computable'.comp snd)).of_eq fun x => by cases dependencies? x.1.spec x.2 <;> rfl))

/-- What a use reads: the binding sites, the address, the port, the direction, the name, the child address and the
depth. -/
abbrev UseInput := Pattern × Option Address × ℕ × Bool × String × List ℕ × ℕ

theorem atUse_eq (x : UseInput) :
    atUse x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 =
      Option.casesOn (motive := fun _ => Passage) x.2.1
        (implicitPassage x.2.2.2.1 (captureDepth x.2.2.2.2.1 0 x.1) x.2.2.2.2.2.2) fun a =>
        if conventional a x.2.2.2.2.1 then
          implicitPassage x.2.2.2.1 (captureDepth x.2.2.2.2.1 0 x.1) x.2.2.2.2.2.2
        else declaredPassage x.2.2.2.1 x.2.2.2.2.2.2
          (a.binding? x.2.2.2.2.1 ((captureDepth x.2.2.2.2.1 0 x.1).getD 0))
          (arguments? a.rule a.spec x.2.2.2.2.1 (.premise a.index a.nested x.2.2.1) x.2.2.2.2.2.1) := by
  rcases x with ⟨sites, address, port, receiving, name, path, depth⟩
  simp only [atUse]
  cases address with
  | none =>
      simp only [implicitPassage]
      cases receiving <;> cases captureDepth name 0 sites <;> rfl
  | some a =>
      have test : (name ∈ a.locals ∨ (hasPremiseUse a.spec name = false ∧
          (dependencies? a.spec name).all List.isEmpty = true)) ↔ conventional a name = true := by
        simp [conventional]
      by_cases holds : conventional a name = true
      · simp only [ite_eq_left (test.mpr holds), holds, ↓reduceIte, implicitPassage]
        cases receiving <;> cases captureDepth name 0 sites <;> rfl
      · simp only [ite_eq_right (fun h => holds (test.mp h)), holds, Bool.false_eq_true, ↓reduceIte,
          declaredPassage]
        rcases a.binding? name ((captureDepth name 0 sites).getD 0) with _ | ⟨domains, d, params⟩ <;>
          cases arguments? a.rule a.spec name (.premise a.index a.nested port) path <;> rfl

/-- **The passage at a use is computable on codes in all its data.** -/
theorem atUse_computable :
    CodeComputable fun x : UseInput => atUse x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 := by
  have sites : CodeComputable fun x : UseInput => x.1 := fst
  have port : CodeComputable fun x : UseInput => x.2.2.1 := fst.comp (snd.comp snd)
  have receiving : CodeComputable fun x : UseInput => x.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have name : CodeComputable fun x : UseInput => x.2.2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have path : CodeComputable fun x : UseInput => x.2.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have depth : CodeComputable fun x : UseInput => x.2.2.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have bound : CodeComputable fun x : UseInput => captureDepth x.2.2.2.2.1 0 x.1 :=
    captureDepth_computable.comp (pair (pair name (const 0)) sites)
  have implicit : CodeComputable fun x : UseInput => implicitPassage x.2.2.2.1 (captureDepth x.2.2.2.2.1 0 x.1)
      x.2.2.2.2.2.2 := implicitPassage_computable.comp (pair receiving (pair bound depth))
  have declared : CodeComputable fun y : UseInput × Address => declaredPassage y.1.2.2.2.1 y.1.2.2.2.2.2.2
      (y.2.binding? y.1.2.2.2.2.1 ((captureDepth y.1.2.2.2.2.1 0 y.1.1).getD 0))
      (arguments? y.2.rule y.2.spec y.1.2.2.2.2.1 (.premise y.2.index y.2.nested y.1.2.2.1) y.1.2.2.2.2.2.1) :=
    declaredPassage_computable.comp (pair (receiving.comp fst) (pair (depth.comp fst) (pair
      (binding_computable.comp (pair snd (pair (name.comp fst) (option_getD (bound.comp fst) (const 0)))))
      (arguments_computable.comp (pair (address_rule.comp snd) (pair (address_spec.comp snd) (pair (name.comp fst)
        (pair (premiseSite.comp (pair (address_index.comp snd) (pair (address_nested.comp snd) (port.comp fst))))
          (path.comp fst)))))))))
  exact (option_casesOn (fst.comp snd) implicit
    (CodeComputable.ite (conventional_computable.comp (pair snd (name.comp fst))) (implicit.comp fst)
      declared)).of_eq fun x => (atUse_eq x).symm
where
  premiseSite : CodeComputable fun x : ℕ × ℕ × ℕ => RulePatternSite.premise x.1 x.2.1 x.2.2 :=
    ⟨fun n => Nat.pair 2 n, Primrec₂.natPair.to_comp.comp (Computable.const 2) Computable.id, fun _ => rfl⟩

theorem forward_computable : CodeComputable fun x : Frame × ℕ × String × List ℕ × ℕ =>
    x.1.forward x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (atUse_computable.comp (pair (frame_sites.comp fst) (pair (frame_address.comp fst) (pair (fst.comp snd)
    (pair (const false) (snd.comp snd)))))).of_eq fun _ => rfl

theorem backward_computable : CodeComputable fun x : Frame × ℕ × String × List ℕ × ℕ =>
    x.1.backward x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (atUse_computable.comp (pair (frame_sites.comp fst) (pair (frame_address.comp fst) (pair (fst.comp snd)
    (pair (const true) (snd.comp snd)))))).of_eq fun _ => rfl

/-- The passage of an operand's own parameter, at an address. -/
def parameterAt (bound : Option ℕ) (depth : ℕ) (name : String) (a : Address) : Passage :=
  if a.locals.contains name then implicitPassage false bound depth
  else Option.casesOn (motive := fun _ => Passage) (a.binding? name (bound.getD 0)) (implicitPassage false bound depth)
    fun found => .apply found.1 found.2.1 found.2.2 depth [] 0

theorem parameter_eq (f : Frame) (name : String) (depth : ℕ) :
    f.parameter name depth = Option.casesOn (motive := fun _ => Passage) f.address
      (implicitPassage false (captureDepth name 0 f.sites) depth) (parameterAt (captureDepth name 0 f.sites) depth name) := by
  unfold Frame.parameter
  cases f.address with
  | none =>
      simp only [implicitPassage, Bool.false_eq_true, ↓reduceIte]
      cases captureDepth name 0 f.sites <;> rfl
  | some a =>
      simp only [parameterAt]
      by_cases local' : name ∈ a.locals
      · have contained : a.locals.contains name = true := by simpa using local'
        simp only [local', ↓reduceIte, contained, implicitPassage, Bool.false_eq_true]
        cases captureDepth name 0 f.sites <;> rfl
      · have absent : a.locals.contains name = false := by simpa using local'
        simp only [local', ↓reduceIte, absent, Bool.false_eq_true, implicitPassage]
        cases a.binding? name ((captureDepth name 0 f.sites).getD 0) with
        | none => cases captureDepth name 0 f.sites <;> rfl
        | some found => rfl

theorem parameterAt_computable :
    CodeComputable fun x : Option ℕ × ℕ × String × Address => parameterAt x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have implicit : CodeComputable fun x : Option ℕ × ℕ × String × Address => implicitPassage false x.1 x.2.1 :=
    implicitPassage_computable.comp (pair (const false) (pair fst (fst.comp snd)))
  exact CodeComputable.ite (list_contains stringCode_injective' (address_locals.comp (snd.comp (snd.comp snd)))
      (fst.comp (snd.comp snd))) implicit
    (option_casesOn (binding_computable.comp (pair (snd.comp (snd.comp snd)) (pair (fst.comp (snd.comp snd))
        (option_getD fst (const 0))))) implicit
      (passage_apply.comp (pair (fst.comp snd) (pair (fst.comp (snd.comp snd)) (pair (snd.comp (snd.comp snd))
        (pair (fst.comp (snd.comp fst)) (pair (const []) (const 0))))))))

/-- **The passage of an operand's parameter is computable on codes** in the frame, the name and the depth. -/
theorem parameter_computable : CodeComputable fun x : Frame × String × ℕ => x.1.parameter x.2.1 x.2.2 := by
  have bound : CodeComputable fun x : Frame × String × ℕ => captureDepth x.2.1 0 x.1.sites :=
    captureDepth_computable.comp (pair (pair (fst.comp snd) (const 0)) (frame_sites.comp fst))
  exact (option_casesOn (frame_address.comp fst)
    (implicitPassage_computable.comp (pair (const false) (pair bound (snd.comp snd))))
    (parameterAt_computable.comp (pair (bound.comp fst) (pair (snd.comp (snd.comp fst)) (pair (fst.comp (snd.comp fst))
      snd))))).of_eq fun x => (parameter_eq x.1 x.2.1 x.2.2).symm

/-- The passage of a produced occurrence at an address. -/
def productionAt (f : Frame) (name : String) (path : List ℕ) (depth : ℕ) (a : Address) : Passage :=
  if implicitCapture a.rule a.spec name then f.parameter name depth
  else match a.binding? name ((captureDepth name 0 f.sites).getD 0), arguments? a.rule a.spec name .right path with
    | some (ds, origin, spine), some args => .apply ds origin spine depth args 0
    | _, _ => .blocked

theorem production_eq (f : Frame) (name : String) (path : List ℕ) (depth : ℕ) :
    f.production name path depth = Option.casesOn (motive := fun _ => Passage) f.address .blocked
      (productionAt f name path depth) := by
  unfold Frame.production
  cases f.address <;> rfl

/-- **The passage of a produced occurrence is computable on codes** in the frame, the name, the child address and the
depth. -/
theorem production_computable :
    CodeComputable fun x : Frame × String × List ℕ × ℕ => x.1.production x.2.1 x.2.2.1 x.2.2.2 := by
  have produced : CodeComputable fun y : (Frame × String × List ℕ × ℕ) × Address =>
      productionAt y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2 := by
    have chosen : CodeComputable fun y : (Frame × String × List ℕ × ℕ) × Address =>
        declaredPassage false y.1.2.2.2 (y.2.binding? y.1.2.1 ((captureDepth y.1.2.1 0 y.1.1.sites).getD 0))
          (arguments? y.2.rule y.2.spec y.1.2.1 .right y.1.2.2.1) :=
      declaredPassage_computable.comp (pair (const false) (pair (snd.comp (snd.comp (snd.comp fst))) (pair
        (binding_computable.comp (pair snd (pair (fst.comp (snd.comp fst)) (option_getD
          (captureDepth_computable.comp (pair (pair (fst.comp (snd.comp fst)) (const 0)) (frame_sites.comp (fst.comp fst))))
          (const 0)))))
        (arguments_computable.comp (pair (address_rule.comp snd) (pair (address_spec.comp snd) (pair
          (fst.comp (snd.comp fst)) (pair (const RulePatternSite.right) (fst.comp (snd.comp (snd.comp fst)))))))))))
    refine (CodeComputable.ite (implicitCapture_computable.comp (pair (address_rule.comp snd) (pair (address_spec.comp snd)
        (fst.comp (snd.comp fst)))))
      (parameter_computable.comp (pair (fst.comp fst) (pair (fst.comp (snd.comp fst)) (snd.comp (snd.comp (snd.comp fst))))))
      chosen).of_eq fun y => ?_
    unfold productionAt declaredPassage
    by_cases implicit : implicitCapture y.2.rule y.2.spec y.1.2.1 = true
    · simp [implicit]
    · simp only [implicit, Bool.false_eq_true, ↓reduceIte]
  exact (option_casesOn (frame_address.comp fst) passage_blocked produced).of_eq fun x =>
    (production_eq x.1 x.2.1 x.2.2.1 x.2.2.2).symm

/-! ## Addresses -/

/-- Whether a declared occurrence is the source of the premise at an address, applied at its root. -/
def appliedAt (a : Address) (u : MetavariableOccurrence) : Bool :=
  caseSite false false (fun i q argument => argument == 0 && (i == a.index && q == a.nested && u.path.isEmpty)) u.site

theorem appliedSource_computable : CodeComputable Address.appliedSource :=
  (list_any (test := appliedAt) (spec_occurrences.comp address_spec)
    (site_cases (site := fun x : Address × MetavariableOccurrence => x.2.site) (occurrence_site.comp snd)
      (const false) (const false)
      (CodeComputable.and (EngineCoded.natBEq.comp (pair (snd.comp (snd.comp snd)) (const 0)))
        (CodeComputable.and (CodeComputable.and (EngineCoded.natBEq.comp (pair (fst.comp snd) (address_index.comp (fst.comp fst))))
          (EngineCoded.natBEq.comp (pair (fst.comp (snd.comp snd)) (address_nested.comp (fst.comp fst)))))
          (isEmpty_computable'.comp (occurrence_path.comp (snd.comp fst))))))).of_eq fun a => by
    unfold Address.appliedSource
    congr 1
    funext u
    unfold appliedAt
    rcases u with ⟨name, site, path, arguments⟩
    rcases site with _ | _ | ⟨i, q, _ | argument⟩
    · rfl
    · rfl
    · simp [caseSite]
    · simp [caseSite]

theorem next_computable : CodeComputable Address.next :=
  (address_mk.comp (pair address_rule (pair address_spec (pair (nat_add address_index (const 1)) (pair address_nested
    (pair address_locals address_place)))))).of_eq fun _ => rfl

theorem under_computable : CodeComputable₂ Address.under :=
  (address_mk.comp (pair (address_rule.comp snd) (pair (address_spec.comp snd) (pair (address_index.comp snd)
    (pair (nat_add (address_nested.comp snd) (const 1)) (pair (list_cons fst (address_locals.comp snd))
      (address_place.comp snd))))))).of_eq fun _ => rfl

/-- The address at which a rule's premises start, when it has a declaration that a premise uses. -/
def startAt (r : RewriteRule) (spec : RuleBindingSpec) : Option Address :=
  if r.premises.isEmpty then none
  else if (spec.dependencies.any (fun d => !d.2.isEmpty) || spec.occurrences.any fun o => isPremiseSite o.site) then
    some { rule := r, spec }
  else none

theorem start_computable : CodeComputable Address.start := by
  have built : CodeComputable fun x : RewriteRule × RuleBindingSpec =>
      (some { rule := x.1, spec := x.2 } : Option Address) :=
    (option_some (address_mk.comp (pair fst (pair snd (pair (const 0) (pair (const 0) (pair (const [])
      (const BindingPlace.occurrence)))))))).of_eq fun _ => rfl
  have used : CodeComputable fun x : RewriteRule × RuleBindingSpec =>
      (x.2.dependencies.any (fun d => !d.2.isEmpty) || x.2.occurrences.any fun o => isPremiseSite o.site) :=
    CodeComputable.or
      (list_any (test := fun (_ : RewriteRule × RuleBindingSpec) (d : String × List TypeExpr) => !d.2.isEmpty)
        (spec_dependencies.comp snd) (CodeComputable.not (isEmpty_computable'.comp (snd.comp snd))))
      (list_any (test := fun (_ : RewriteRule × RuleBindingSpec) (o : MetavariableOccurrence) => isPremiseSite o.site)
        (spec_occurrences.comp snd) (isPremiseSite_computable.comp (occurrence_site.comp snd)))
  have declared : CodeComputable fun x : RewriteRule × RuleBindingSpec => startAt x.1 x.2 :=
    (CodeComputable.ite (isEmpty_computable'.comp (rule_premises.comp fst)) option_none
      (CodeComputable.ite used built option_none)).of_eq fun _ => rfl
  refine (option_casesOn (onNone := fun _ => (none : Option Address)) (onSome := fun r spec => startAt r spec)
    rule_bindings option_none declared).of_eq fun r => ?_
  unfold Address.start
  cases r.bindings with
  | none => rfl
  | some spec =>
      simp only [startAt]
      congr!
      rename_i o
      cases o.site <;> rfl

/-- **The sites of the dependencies a premise introduces are computable on codes** in the rule. -/
theorem dependencySites_computable : CodeComputable dependencySites := by
  have entry : CodeComputable fun y : (RewriteRule × RuleBindingSpec) × String × List TypeExpr =>
      if (hasPremiseUse y.1.2 y.2.1 && (firstOccurrence? y.2.1 y.1.1.left).isNone) = true then
        some (Pattern.multiLambda y.2.2.length [] (.fvar y.2.1)) else none :=
    CodeComputable.ite (CodeComputable.and (hasPremiseUse_computable.comp (pair (snd.comp fst) (fst.comp snd)))
        ((CodeComputable.not (option_isSome (firstOccurrence_computable.comp (pair (fst.comp snd)
          (rule_left.comp (fst.comp fst)))))).of_eq fun y => by
            cases firstOccurrence? y.2.1 y.1.1.left <;> rfl))
      (option_some (multiLambda (list_length (snd.comp snd)) (const [])
        (EngineCoded.fvar_computable.comp (fst.comp snd)))) option_none
  have declared : CodeComputable fun x : RewriteRule × RuleBindingSpec =>
      x.2.dependencies.filterMap fun entry =>
        if (hasPremiseUse x.2 entry.1 && (firstOccurrence? entry.1 x.1.left).isNone) = true then
          some (Pattern.multiLambda entry.2.length [] (.fvar entry.1)) else none :=
    list_filterMap (spec_dependencies.comp snd) entry
  refine (CodeComputable.ite (isEmpty_computable'.comp rule_premises) (const [])
    (option_casesOn (onNone := fun _ => ([] : List Pattern)) (onSome := fun r spec =>
        spec.dependencies.filterMap fun entry =>
          if (hasPremiseUse spec entry.1 && (firstOccurrence? entry.1 r.left).isNone) = true then
            some (Pattern.multiLambda entry.2.length [] (.fvar entry.1)) else none)
      rule_bindings (const []) declared)).of_eq fun r => ?_
  unfold dependencySites
  by_cases empty : r.premises.isEmpty = true
  · simp [empty]
  · simp only [empty, Bool.false_eq_true, ↓reduceIte]
    cases r.bindings with
    | none => rfl
    | some spec => rfl

#print axioms atUse_computable
#print axioms production_computable
#print axioms dependencySites_computable

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform
