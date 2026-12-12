module

public import Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation
public import Mathlib.Data.List.InsertIdx

/-!
# Matching a rule as the inverse of its instantiation

A metavariable of a rule denotes one value: a contextual value, read at its binding occurrence, its first occurrence
on the left side, under the binders above it there. Every other occurrence of it is a use of that value, which the
rule's instantiation places there. So an occurrence matches a subterm when the subterm is the instance of the
metavariable's value at that occurrence, and two occurrences agree when they read one value, not when their subterms
are equal: their subterms sit under different binders, and the same value has different loose indices at the two
places.

**The reading of a rule** (`ruleReading`) inverts its instantiation at each left occurrence, giving the value at the
binding occurrence:
- a rule without a declaration is read by the capture convention (`captureReading`): its metavariable depends on the
  binders above its binding occurrence, which an occurrence supplies as its outermost binders, so the subterm met
  `d - c` binders deeper than the capture is the value lifted across them (`applyBindingsScoped`); an occurrence above
  its capture has fewer binders than the value may use and reads nothing;
- a rule with a declaration is read through it (`declaredReading`): the occurrence's declared arguments recover the
  contextual value (`RuleBinding.recoverValue?`), and the binding occurrence's arguments instantiate it there.

**The reference match** of a rule (`matchRule`) is the plain matcher's traversal through that reading
(`Match.matchPatternReading`): each metavariable is bound to the value its occurrences read, and repeated
occurrences are compared by that value.

* **Where nothing changes.** At its binding occurrence a value reads itself (`captureReading_at_capture`,
  `declaredReading_alike_binding`); a closed value reads itself at every occurrence under its capture binders
  (`captureReading_closed`, `declaredReading_closed`), so raw and contextual comparison agree on closed values and on
  occurrences read like their binding occurrence (`captureReading_agree`). On a rule whose left occurrences all sit at
  their capture depth and receive their capture spine there (`leftByCapture`), linear rules without a declaration
  included, the reference match is the plain match (`matchRule_eq_matchPattern`).
* **Where the plain matcher is wrong.** On `f(x, λ. x)` the plain matcher binds `x` to `#0` on `f(#0, λ. #0)`, where
  the second `#0` is the binder's own variable, and refuses `f(#0, λ. #1)`, the instance at `x := #0`. The reference
  match does the opposite (`plain_accepts_capture`, `reference_refuses_capture`, `plain_misses_instance`,
  `reference_reads_instance`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVarsList liftBVarsList_eq_map liftBVars_injective lowerBVars?
  lowerBVars?_liftBVars liftBVars_of_lowerBVars? lowerBVars?_eq_some_iff liftBVars_eq_self_of_isWellScopedAt)
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (SpineOccurrence spineOccurrences spineOccurrencesList)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (bindingArguments? firstOccurrence?)

/-! ## The reading of a rule -/

/-- **The capture reading** of the metavariables of `sites`: a metavariable captured under `c` binders, met under
`d ≥ c` binders, reads the value whose lift across the `d - c` added binders is the subterm met; met above its capture,
it reads nothing. -/
def captureReading (sites : Pattern) : OccurrenceReading := fun name _ depth value =>
  let capture := (captureDepth name 0 sites).getD 0
  if capture ≤ depth then lowerBVars? 0 (depth - capture) value else none

/-- **The declared reading** of a rule's left side: at an occurrence, the declared arguments recover the contextual
value of the subterm met, in the ambient context it reaches, and the arguments of the binding occurrence instantiate
that value there. -/
def declaredReading (rule : RewriteRule) (spec : RuleBindingSpec) : OccurrenceReading := fun name path depth value => do
  let dependencies ← dependencies? spec name
  let arguments ← arguments? rule spec name .left path
  let contextual ← recoverValue? dependencies (value.looseBVarRange - depth) depth arguments value
  let capture := (captureDepth name 0 rule.left).getD 0
  let binding ← bindingArguments? rule spec capture name
  instantiateValue? contextual contextual.ambient capture binding

/-- **The reading of a rule's left side**: by its declaration when it has one, by the capture convention otherwise. -/
def ruleReading (rule : RewriteRule) : OccurrenceReading :=
  match rule.bindings with
  | none => captureReading rule.left
  | some spec => declaredReading rule spec

/-- **The reference match of a rule**: its left side matched through its reading, each metavariable bound to its value
at its binding occurrence, repeated occurrences compared by the value they read. -/
def matchRule (rule : RewriteRule) (source : Pattern) : List Bindings :=
  matchPatternReading (· == ·) (ruleReading rule) [] 0 rule.left source

/-- A rest with no selected elements reads the whole carrier at the rest's
declared occurrence. The kind and the element order are those of the input. -/
theorem match_whole_rest (compare : Pattern → Pattern → Bool) (reading : OccurrenceReading)
    (path : List Nat) (depth : Nat) (kind : CollType) (elements : List Pattern) (name : String) :
    matchPatternReading compare reading path depth (.collection kind [] (some name))
        (.collection kind elements none) =
      readBinding reading name (path ++ [0]) depth (.collection kind elements none) := by
  cases kind <;> simp [matchPatternReading, matchBagReading, matchArgsReading, readBinding]
  cases reading name (path ++ [0]) depth (.collection .vec elements none) <;> simp [mergeBindingsWith]

theorem match_whole_rest_wrong_kind (compare : Pattern → Pattern → Bool) (reading : OccurrenceReading)
    (path : List Nat) (depth : Nat) {kind actual : CollType} (different : kind ≠ actual)
    (elements : List Pattern) (name : String) :
    matchPatternReading compare reading path depth (.collection kind [] (some name))
        (.collection actual elements none) = [] := by
  simp [matchPatternReading, different]

theorem ruleReading_of_undeclared {rule : RewriteRule} (undeclared : rule.bindings = none) :
    ruleReading rule = captureReading rule.left := by
  simp [ruleReading, undeclared]

theorem ruleReading_of_declared {rule : RewriteRule} {spec : RuleBindingSpec} (declared : rule.bindings = some spec) :
    ruleReading rule = declaredReading rule spec := by
  simp [ruleReading, declared]

/-- **The reference match of a rule without a declaration reads only its left side.** -/
theorem matchRule_congr_of_undeclared {first second : RewriteRule} (left : first.left = second.left)
    (firstUndeclared : first.bindings = none) (secondUndeclared : second.bindings = none) :
    matchRule first = matchRule second := by
  funext source
  simp only [matchRule, ruleReading_of_undeclared firstUndeclared, ruleReading_of_undeclared secondUndeclared, left]

/-- **The reference match of a rule reads its sides, premises and declaration**, not its name or its variables'
sorts. -/
theorem matchRule_congr {first second : RewriteRule} (left : first.left = second.left)
    (right : first.right = second.right) (premises : first.premises = second.premises)
    (declared : first.bindings = second.bindings) : matchRule first = matchRule second := by
  cases bound : second.bindings with
  | none => exact matchRule_congr_of_undeclared left (declared.trans bound) bound
  | some spec =>
      funext source
      have sameArguments := arguments?_same_body first second spec ⟨left, right, premises⟩
      have sameBinding := DeclaredInstantiation.bindingArguments?_congr left spec
      simp only [matchRule, ruleReading_of_declared (declared.trans bound), ruleReading_of_declared bound, left]
      congr 1
      funext name path depth value
      simp only [declaredReading, sameArguments, sameBinding, left]

/-! ## What an occurrence reads -/

theorem lowerBVars?_zero (cutoff : Nat) (pattern : Pattern) : lowerBVars? cutoff 0 pattern = some pattern := by
  simpa [Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars_zero] using lowerBVars?_liftBVars cutoff 0 pattern

/-- **At its capture depth a value reads itself.** -/
theorem captureReading_at_capture {sites : Pattern} {name : String} {path : List Nat} {depth : Nat}
    (captured : captureDepth name 0 sites = some depth) (value : Pattern) :
    captureReading sites name path depth value = some value := by
  simp [captureReading, captured, lowerBVars?_zero]

/-- **An occurrence reads the value whose instance it meets**: met under at least its capture binders, a subterm reads
`value` exactly when it is `value` lifted across the added binders, as the scope-correct applier places it. -/
theorem captureReading_eq_some_iff {sites : Pattern} {name : String} {path : List Nat} {depth : Nat}
    {met value : Pattern} (below : (captureDepth name 0 sites).getD 0 ≤ depth) :
    captureReading sites name path depth met = some value ↔
      liftBVars 0 (depth - (captureDepth name 0 sites).getD 0) value = met := by
  simp only [captureReading, ite_eq_left below]
  exact lowerBVars?_eq_some_iff

/-- **An occurrence above its capture reads nothing.** -/
theorem captureReading_above {sites : Pattern} {name : String} {path : List Nat} {depth : Nat}
    (above : depth < (captureDepth name 0 sites).getD 0) (value : Pattern) :
    captureReading sites name path depth value = none := by
  simp only [captureReading, ite_eq_right (Nat.not_le.mpr above)]

/-- **A closed value reads itself** at every occurrence under at least its capture binders. -/
theorem captureReading_closed {sites : Pattern} {name : String} {path : List Nat} {depth : Nat} {value : Pattern}
    (closed : value.isWellScopedAt 0 = true) (below : (captureDepth name 0 sites).getD 0 ≤ depth) :
    captureReading sites name path depth value = some value :=
  (captureReading_eq_some_iff below).mpr (liftBVars_eq_self_of_isWellScopedAt closed)

/-- Two occurrences under at least their capture binders read one value exactly when each meets its instance. -/
theorem captureReading_agree {sites : Pattern} {name : String} {firstPath secondPath : List Nat}
    {firstDepth secondDepth : Nat} {first second : Pattern}
    (firstBelow : (captureDepth name 0 sites).getD 0 ≤ firstDepth)
    (secondBelow : (captureDepth name 0 sites).getD 0 ≤ secondDepth) :
    (captureReading sites name firstPath firstDepth first).isSome ∧
        captureReading sites name firstPath firstDepth first = captureReading sites name secondPath secondDepth second ↔
      ∃ value, liftBVars 0 (firstDepth - (captureDepth name 0 sites).getD 0) value = first ∧
        liftBVars 0 (secondDepth - (captureDepth name 0 sites).getD 0) value = second := by
  constructor
  · rintro ⟨read, same⟩
    obtain ⟨value, firstRead⟩ := Option.isSome_iff_exists.mp read
    rw [firstRead] at same
    exact ⟨value, (captureReading_eq_some_iff firstBelow).mp firstRead,
      (captureReading_eq_some_iff secondBelow).mp same.symm⟩
  · rintro ⟨value, firstIs, secondIs⟩
    rw [(captureReading_eq_some_iff firstBelow).mpr firstIs, (captureReading_eq_some_iff secondBelow).mpr secondIs]
    exact ⟨rfl, rfl⟩


/-- **An occurrence read like its binding occurrence reads itself**: under the arguments and the binder depth of its
metavariable's binding occurrence, a subterm whose contextual value the arguments recover reads itself. -/
theorem declaredReading_alike_binding {rule : RewriteRule} {spec : RuleBindingSpec} {name : String}
    {path : List Nat} {depth : Nat} {dependencies : List TypeExpr} {arguments : List Pattern} {value : Pattern}
    {contextual : ContextualValue} (declared : dependencies? spec name = some dependencies)
    (supplied : arguments? rule spec name .left path = some arguments)
    (captured : captureDepth name 0 rule.left = some depth)
    (binding : bindingArguments? rule spec depth name = some arguments)
    (recovered : recoverValue? dependencies (value.looseBVarRange - depth) depth arguments value = some contextual) :
    declaredReading rule spec name path depth value = some value := by
  have ambientIs := (recoverValue?_context _ _ _ _ _ _ recovered).2
  have forward := recoverValue?_forward _ _ _ _ _ _ recovered
  simp only [declaredReading, declared, supplied, recovered, captured, Option.getD_some, binding,
    Option.bind_eq_bind, Option.bind_some, ambientIs, forward]

/-- At its capture depth, an occurrence that receives every capture binder in order recovers every subterm, as
itself. -/
theorem recoverValue?_captureSpine {dependencies : List TypeExpr} {depth ambient : Nat} {value : Pattern}
    (arity : dependencies.length = depth) (fits : value.isWellScopedAt (depth + ambient) = true) :
    recoverValue? dependencies ambient depth (CaptureBindingSpec.captureSpine depth depth) value =
      some ⟨dependencies, ambient, value⟩ := by
  have own : ContextSubstitution.substitute
      (occurrenceAssignment depth depth (CaptureBindingSpec.captureSpine depth depth)) value = value := by
    rw [CaptureBindingSpec.occurrenceAssignment_captureSpine (Nat.le_refl depth),
      CaptureBindingSpec.substitute_shiftAssignment, Nat.sub_self, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars_zero]
  have recovered := recoverValue?_substitute (ambient := ambient) (dependencies := dependencies)
    (DeclaredInstantiation.variableSpine?_captureSpine depth) (by simp [arity]) (body := value)
    (by rw [arity]; exact fits)
  rwa [arity, own] at recovered

/-- **An occurrence at its capture depth that receives every capture binder in order reads itself.** -/
theorem declaredReading_captureSpine {rule : RewriteRule} {spec : RuleBindingSpec} {name : String}
    {path : List Nat} {depth : Nat} {dependencies : List TypeExpr}
    (declared : dependencies? spec name = some dependencies)
    (supplied : arguments? rule spec name .left path = some (CaptureBindingSpec.captureSpine depth depth))
    (captured : captureDepth name 0 rule.left = some depth)
    (binding : bindingArguments? rule spec depth name = some (CaptureBindingSpec.captureSpine depth depth))
    (value : Pattern) :
    declaredReading rule spec name path depth value = some value := by
  obtain ⟨dependencies', declared', lengths⟩ := arguments?_length supplied
  rw [declared] at declared'
  cases declared'
  have arity : dependencies.length = depth := by simpa using lengths.symm
  exact declaredReading_alike_binding declared supplied captured binding
    (recoverValue?_captureSpine arity ((Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by omega)))

/-- **A closed value reads itself** through a declaration, at an occurrence whose arguments are distinct local binders,
when the binding occurrence's arguments are local. -/
theorem declaredReading_closed {rule : RewriteRule} {spec : RuleBindingSpec} {name : String} {path : List Nat}
    {depth : Nat} {dependencies : List TypeExpr} {arguments binding : List Pattern} {indices : List Nat}
    {value : Pattern} (declared : dependencies? spec name = some dependencies)
    (supplied : arguments? rule spec name .left path = some arguments)
    (spine : variableSpine? depth arguments = some indices)
    (bound : bindingArguments? rule spec ((captureDepth name 0 rule.left).getD 0) name = some binding)
    (bindingLength : binding.length = dependencies.length)
    (bindingLocal : binding.all (fun argument => argument.isWellScopedAt ((captureDepth name 0 rule.left).getD 0)) = true)
    (closed : value.isWellScopedAt 0 = true) :
    declaredReading rule spec name path depth value = some value := by
  obtain ⟨dependencies', declared', lengths⟩ := arguments?_length supplied
  rw [declared] at declared'
  cases declared'
  have reach : value.looseBVarRange = 0 :=
    Nat.le_zero.mp ((Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mp closed)
  have fixes : ∀ assignment : ContextSubstitution.Assignment, ContextSubstitution.substitute assignment value = value := by
    intro assignment
    rw [ContextSubstitution.substitute_congr_of_isWellScopedAt (second := CaptureBindingSpec.shiftAssignment 0 0)
      (fun _ below => absurd below (Nat.not_lt_zero _)) closed, CaptureBindingSpec.substitute_shiftAssignment,
      Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars_zero]
  have arity : indices.length = dependencies.length := by
    rw [← lengths, (variableSpine?_arguments spine).1, List.length_map]
  have recovered := recoverValue?_substitute (ambient := 0) spine arity (body := value)
    (ScopedPattern.isWellScopedAt_mono closed (Nat.zero_le _))
  rw [fixes] at recovered
  simp only [declaredReading, declared, supplied, reach, Nat.zero_sub, recovered, bound, Option.bind_eq_bind,
    Option.bind_some, instantiateValue?, bne_self_eq_false, bindingLength, Bool.false_eq_true, ↓reduceIte,
    ScopedPattern.isWellScopedAt_mono closed (Nat.zero_le _), Bool.not_true, fixes]
  simp only [Nat.add_zero, bindingLocal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-! ## Readings that agree at every occurrence give one match -/

/-- Two readings **agree at the occurrences** `entries` when each occurrence reads alike under both. -/
def ReadAlike (first second : OccurrenceReading) (entries : List SpineOccurrence) : Prop :=
  ∀ entry ∈ entries, ∀ value, first entry.occurrence.name entry.occurrence.path entry.depth value =
    second entry.occurrence.name entry.occurrence.path entry.depth value

theorem ReadAlike.mono {first second : OccurrenceReading} {small large : List SpineOccurrence}
    (alike : ReadAlike first second large) (within : ∀ entry ∈ small, entry ∈ large) :
    ReadAlike first second small := fun entry inside => alike entry (within entry inside)

theorem ReadAlike.append {first second : OccurrenceReading} {front back : List SpineOccurrence} :
    ReadAlike first second (front ++ back) ↔ ReadAlike first second front ∧ ReadAlike first second back := by
  constructor
  · intro alike
    exact ⟨alike.mono fun _ inside => List.mem_append_left _ inside,
      alike.mono fun _ inside => List.mem_append_right _ inside⟩
  · rintro ⟨frontAlike, backAlike⟩ entry inside value
    rcases List.mem_append.mp inside with inFront | inBack
    · exact frontAlike entry inFront value
    · exact backAlike entry inBack value

mutual
/-- **The matcher reads a reading only at the pattern's occurrences.** -/
theorem matchPatternReading_congr (equivalent : Pattern → Pattern → Bool) {first second : OccurrenceReading}
    (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth : Nat) (pattern term : Pattern),
      ReadAlike first second (spineOccurrences capture site path depth pattern) →
      matchPatternReading equivalent first path depth pattern term =
        matchPatternReading equivalent second path depth pattern term
  | path, depth, .fvar name, term, alike => by
      have here := alike _ List.mem_cons_self term
      simp only [matchPatternReading, readBinding]
      rw [here]
  | _, _, .bvar _, term, _ => by cases term <;> rfl
  | path, depth, .apply _ arguments, term, alike => by
      cases term <;> simp only [matchPatternReading]
      rw [matchArgsReading_congr equivalent capture site path depth 0 arguments _ (by simpa [spineOccurrences] using alike)]
  | path, depth, .lambda _ body, term, alike => by
      cases term <;> simp only [matchPatternReading]
      exact matchPatternReading_congr equivalent capture site _ _ body _ (by simpa [spineOccurrences] using alike)
  | path, depth, .multiLambda _ _ body, term, alike => by
      cases term <;> simp only [matchPatternReading]
      rw [matchPatternReading_congr equivalent capture site _ _ body _ (by simpa [spineOccurrences] using alike)]
  | path, depth, .subst body replacement, term, alike => by
      simp only [spineOccurrences] at alike
      obtain ⟨bodyAlike, replacementAlike⟩ := ReadAlike.append.mp alike
      cases term <;> simp only [matchPatternReading]
      rw [matchPatternReading_congr equivalent capture site _ _ body _ bodyAlike]
      congr 1
      funext bodyBindings
      rw [matchPatternReading_congr equivalent capture site _ _ replacement _ replacementAlike]
  | path, depth, .collection kind elements rest, term, alike => by
      simp only [spineOccurrences] at alike
      obtain ⟨elementsAlike, restAlike⟩ := ReadAlike.append.mp alike
      cases term with
      | collection actualKind actualElements actualRest =>
          unfold matchPatternReading
          rw [matchArgsReading_congr equivalent capture site path depth 0 elements _ elementsAlike,
            matchArgsReading_congr equivalent capture site path depth 0 elements _ elementsAlike]
          cases rest with
          | none =>
              rw [matchBagReading_congr equivalent capture site path depth 0 elements none kind actualElements
                elementsAlike (by simp)]
          | some name =>
              have restHere : ∀ value, first name (path ++ [elements.length]) depth value =
                  second name (path ++ [elements.length]) depth value :=
                fun value => restAlike _ (List.mem_map.mpr ⟨name, by simp, rfl⟩) value
              rw [matchBagReading_congr equivalent capture site path depth 0 elements (some name) kind actualElements
                elementsAlike (fun other named value => by
                  cases named
                  simpa using restHere value)]
              simp only [restHere]
      | _ => rfl

theorem matchArgsReading_congr (equivalent : Pattern → Pattern → Bool) {first second : OccurrenceReading}
    (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth index : Nat) (patterns terms : List Pattern),
      ReadAlike first second (spineOccurrencesList capture site path depth index patterns) →
      matchArgsReading equivalent first path depth index patterns terms =
        matchArgsReading equivalent second path depth index patterns terms
  | _, _, _, [], terms, _ => by cases terms <;> rfl
  | path, depth, index, pattern :: patterns, terms, alike => by
      simp only [spineOccurrencesList] at alike
      obtain ⟨headAlike, tailAlike⟩ := ReadAlike.append.mp alike
      cases terms with
      | nil => rfl
      | cons term terms =>
          simp only [matchArgsReading, matchPatternReading_congr equivalent capture site _ _ pattern term headAlike,
            matchArgsReading_congr equivalent capture site path depth (index + 1) patterns terms tailAlike]

theorem matchBagReading_congr (equivalent : Pattern → Pattern → Bool) {first second : OccurrenceReading}
    (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth index : Nat) (patterns : List Pattern) (rest : Option String) (kind : CollType)
      (terms : List Pattern),
      ReadAlike first second (spineOccurrencesList capture site path depth index patterns) →
      (∀ name, rest = some name → ∀ value,
        first name (path ++ [index + patterns.length]) depth value =
          second name (path ++ [index + patterns.length]) depth value) →
      matchBagReading equivalent first path depth index patterns rest kind terms =
        matchBagReading equivalent second path depth index patterns rest kind terms
  | _, _, _, [], none, _, _, _, _ => rfl
  | path, depth, index, [], some name, kind, terms, _, restAlike => by
      simp only [matchBagReading, readBinding]
      rw [show index = index + ([] : List Pattern).length from rfl, restAlike name rfl]
  | path, depth, index, pattern :: patterns, rest, kind, terms, alike, restAlike => by
      simp only [spineOccurrencesList] at alike
      obtain ⟨headAlike, tailAlike⟩ := ReadAlike.append.mp alike
      simp only [matchBagReading]
      congr 1
      funext choice
      rw [matchPatternReading_congr equivalent capture site _ _ pattern _ headAlike]
      congr 1
      funext headBindings
      rw [matchBagReading_congr equivalent capture site path depth (index + 1) patterns rest kind _ tailAlike
        (fun name named value => by
          simpa [Nat.add_assoc, Nat.add_comm 1] using restAlike name named value)]
end

/-! ## Where the reference match is the plain match -/

/-- **An occurrence that receives all its capture binders, in some order, recovers every subterm in scope.** -/
theorem recoverValue?_isSome_of_perm {dependencies : List TypeExpr} {ambient depth : Nat}
    {arguments : List Pattern} {indices : List Nat} (spine : variableSpine? depth arguments = some indices)
    (permutation : indices.Perm (List.range depth)) (arity : dependencies.length = depth) {value : Pattern}
    (inScope : value.isWellScopedAt (depth + ambient) = true) :
    (recoverValue? dependencies ambient depth arguments value).isSome := by
  obtain ⟨argumentsIs, below, nodup⟩ := variableSpine?_arguments spine
  have lengthIs : indices.length = depth := by simpa using permutation.length_eq
  have member : ∀ index, index < depth → index ∈ indices := fun index lt =>
    permutation.symm.subset (List.mem_range.mpr lt)
  -- Recovery renames the local binders back; instantiation renames them forward again.
  have roundTrip : ∀ index, index < depth + ambient →
      ContextSubstitution.substitute (occurrenceAssignment dependencies.length depth arguments)
          (recoveryAssignment depth dependencies.length ambient indices index) = .bvar index := by
    intro index lt
    simp only [recoveryAssignment]
    by_cases local' : index < depth
    · rw [ite_eq_left local', ite_eq_left (member index local')]
      have position : indices.idxOf index < indices.length := List.idxOf_lt_length_of_mem (member index local')
      simp only [ContextSubstitution.substitute, occurrenceAssignment, arity, lengthIs ▸ position, ite_true,
        argumentsIs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem position,
        Option.map_some, Option.getD_some, List.getElem_idxOf]
    · rw [ite_eq_right local']
      simp only [ContextSubstitution.substitute, occurrenceAssignment, arity, show ¬ depth + (index - depth) < depth by
        omega, ite_false, Pattern.bvar.injEq]
      omega
  have bodyScoped : (ContextSubstitution.substitute (recoveryAssignment depth dependencies.length ambient indices)
      value).isWellScopedAt (dependencies.length + ambient) = true := by
    refine ContextSubstitution.substitute_wellScoped (source := depth + ambient) (fun index lt => ?_) inScope
    simp only [recoveryAssignment]
    by_cases local' : index < depth
    · rw [ite_eq_left local', ite_eq_left (member index local')]
      have := List.idxOf_lt_length_of_mem (member index local')
      simp only [Pattern.isWellScopedAt, decide_eq_true_eq]
      omega
    · rw [ite_eq_right local']
      simp only [Pattern.isWellScopedAt, decide_eq_true_eq]
      omega
  have instance' : ContextSubstitution.substitute (occurrenceAssignment dependencies.length depth arguments)
      (ContextSubstitution.substitute (recoveryAssignment depth dependencies.length ambient indices) value) =
        value := by
    rw [ContextSubstitution.substitute_comp,
      ContextSubstitution.substitute_congr_of_isWellScopedAt (second := CaptureBindingSpec.shiftAssignment 0 0)
        (fun index lt => by rw [roundTrip index lt]; simp [CaptureBindingSpec.shiftAssignment]) inScope,
      CaptureBindingSpec.substitute_shiftAssignment, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars_zero]
  have recovered := recoverValue?_substitute (ambient := ambient) spine (by rw [lengthIs, arity]) bodyScoped
  rw [instance'] at recovered
  rw [recovered]
  rfl

/-- The capture depth of each metavariable of a rule's left side, at its binding occurrence. -/
def leftCapture (rule : RewriteRule) (name : String) : Nat := (captureDepth name 0 rule.left).getD 0

/-- **A left occurrence receives all its capture binders as its binding occurrence does**: the arguments the
declaration gives it are those of its metavariable's binding occurrence, and they name every binder above it once, in
some order. -/
def receivesCaptureBinders (rule : RewriteRule) (spec : RuleBindingSpec) (entry : SpineOccurrence) : Bool :=
  match arguments? rule spec entry.occurrence.name .left entry.occurrence.path with
  | none => false
  | some arguments =>
      bindingArguments? rule spec entry.depth entry.occurrence.name == some arguments &&
        match variableSpine? entry.depth arguments with
        | some indices => decide (indices.Perm (List.range entry.depth))
        | none => false

/-- **Every left occurrence of a rule reads by its capture**: it sits at the depth of its metavariable's binding
occurrence and, under a declaration, receives all its capture binders there as the binding occurrence does
(`receivesCaptureBinders`). Then each occurrence reads the subterm it meets, so raw comparison of repeated occurrences
is comparison of their values. Linear left sides of rules without a declaration read by capture; so does every left
side typed in a capture context under no declaration or under one that reads as its capture declaration. -/
def leftByCapture (rule : RewriteRule) : Bool :=
  (spineOccurrences (leftCapture rule) .left [] 0 rule.left).all fun entry =>
    captureDepth entry.occurrence.name 0 rule.left == some entry.depth &&
      match rule.bindings with
      | none => true
      | some spec => receivesCaptureBinders rule spec entry

/-- Under a left side read by capture, every left occurrence reads the subterm it meets. -/
theorem ruleReading_of_leftByCapture {rule : RewriteRule} (byCapture : leftByCapture rule = true) :
    ∀ entry ∈ spineOccurrences (leftCapture rule) .left [] 0 rule.left, ∀ value,
      ruleReading rule entry.occurrence.name entry.occurrence.path entry.depth value = some value := by
  intro entry inside value
  have here := List.all_eq_true.mp byCapture entry inside
  simp only [Bool.and_eq_true, beq_iff_eq] at here
  obtain ⟨captured, convention⟩ := here
  cases declared : rule.bindings with
  | none =>
      rw [ruleReading_of_undeclared declared]
      exact captureReading_at_capture captured value
  | some spec =>
      rw [ruleReading_of_declared declared]
      simp only [declared] at convention
      unfold receivesCaptureBinders at convention
      split at convention
      · cases convention
      · rename_i arguments supplied
        simp only [Bool.and_eq_true, beq_iff_eq] at convention
        obtain ⟨binding, spine⟩ := convention
        split at spine
        · rename_i indices spineIs
          obtain ⟨dependencies, declaredDependencies, lengths⟩ := arguments?_length supplied
          have permutation : indices.Perm (List.range entry.depth) := of_decide_eq_true spine
          have arity : dependencies.length = entry.depth := by
            rw [← lengths, (variableSpine?_arguments spineIs).1, List.length_map]
            simpa using permutation.length_eq
          obtain ⟨contextual, recovered⟩ := Option.isSome_iff_exists.mp
            (recoverValue?_isSome_of_perm (ambient := value.looseBVarRange - entry.depth) (value := value) spineIs permutation arity
              ((Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by omega)))
          exact declaredReading_alike_binding declaredDependencies supplied captured binding recovered
        · cases spine

mutual
/-- **Every occurrence of a pattern is captured there**, at some depth. -/
theorem captureDepth_isSome_of_mem_spineOccurrences (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth : Nat) (pattern : Pattern),
      ∀ entry ∈ spineOccurrences capture site path depth pattern,
        (captureDepth entry.occurrence.name depth pattern).isSome
  | _, _, .bvar _, _, inside => by simp [spineOccurrences] at inside
  | _, _, .fvar _, entry, inside => by
      simp only [spineOccurrences, List.mem_singleton] at inside
      subst inside
      simp [captureDepth]
  | path, depth, .apply _ arguments, entry, inside => by
      simp only [captureDepth]
      exact captureDepthList_isSome_of_mem_spineOccurrencesList capture site path depth 0 arguments entry
        (by simpa [spineOccurrences] using inside)
  | path, depth, .lambda _ body, entry, inside => by
      simp only [captureDepth]
      exact captureDepth_isSome_of_mem_spineOccurrences capture site _ _ body entry
        (by simpa [spineOccurrences] using inside)
  | path, depth, .multiLambda _ _ body, entry, inside => by
      simp only [captureDepth]
      exact captureDepth_isSome_of_mem_spineOccurrences capture site _ _ body entry
        (by simpa [spineOccurrences] using inside)
  | path, depth, .subst body replacement, entry, inside => by
      simp only [spineOccurrences, List.mem_append] at inside
      simp only [captureDepth]
      cases found : captureDepth entry.occurrence.name (depth + 1) body with
      | some _ => rfl
      | none =>
          rcases inside with inBody | inReplacement
          · have := captureDepth_isSome_of_mem_spineOccurrences capture site _ _ body entry inBody
            rw [found] at this
            cases this
          · exact captureDepth_isSome_of_mem_spineOccurrences capture site _ _ replacement entry inReplacement
  | path, depth, .collection kind elements rest, entry, inside => by
      simp only [spineOccurrences, List.mem_append] at inside
      simp only [captureDepth]
      cases found : captureDepthList entry.occurrence.name depth elements with
      | some _ => rfl
      | none =>
          rcases inside with inElements | inRest
          · have := captureDepthList_isSome_of_mem_spineOccurrencesList capture site path depth 0 elements entry
              inElements
            rw [found] at this
            cases this
          · cases rest with
            | none => simp at inRest
            | some name =>
                simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at inRest
                subst inRest
                simp

theorem captureDepthList_isSome_of_mem_spineOccurrencesList (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth index : Nat) (patterns : List Pattern),
      ∀ entry ∈ spineOccurrencesList capture site path depth index patterns,
        (captureDepthList entry.occurrence.name depth patterns).isSome
  | _, _, _, [], _, inside => by simp [spineOccurrencesList] at inside
  | path, depth, index, pattern :: patterns, entry, inside => by
      simp only [spineOccurrencesList, List.mem_append] at inside
      simp only [captureDepthList]
      cases found : captureDepth entry.occurrence.name depth pattern with
      | some _ => rfl
      | none =>
          rcases inside with inHead | inTail
          · have := captureDepth_isSome_of_mem_spineOccurrences capture site _ _ pattern entry inHead
            rw [found] at this
            cases this
          · exact captureDepthList_isSome_of_mem_spineOccurrencesList capture site path depth (index + 1) patterns
              entry inTail
end

mutual
/-- In a pattern without binders every occurrence sits at the depth of the pattern. -/
theorem depth_of_mem_spineOccurrences_of_binderFree (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth : Nat) (pattern : Pattern), binderFree pattern = true →
      ∀ entry ∈ spineOccurrences capture site path depth pattern, entry.depth = depth
  | _, _, .bvar _, _, _, inside => by simp [spineOccurrences] at inside
  | _, _, .fvar _, _, entry, inside => by
      simp only [spineOccurrences, List.mem_singleton] at inside
      subst inside
      rfl
  | path, depth, .apply _ arguments, free, entry, inside => by
      simp only [binderFree] at free
      exact depth_of_mem_spineOccurrencesList_of_binderFree capture site path depth 0 arguments free entry
        (by simpa [spineOccurrences] using inside)
  | _, _, .lambda _ _, free, _, _ => by simp [binderFree] at free
  | _, _, .multiLambda _ _ _, free, _, _ => by simp [binderFree] at free
  | _, _, .subst _ _, free, _, _ => by simp [binderFree] at free
  | path, depth, .collection _ elements rest, free, entry, inside => by
      simp only [binderFree] at free
      simp only [spineOccurrences, List.mem_append] at inside
      rcases inside with inElements | inRest
      · exact depth_of_mem_spineOccurrencesList_of_binderFree capture site path depth 0 elements free entry inElements
      · cases rest with
        | none => simp at inRest
        | some name =>
            simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at inRest
            subst inRest
            rfl

theorem depth_of_mem_spineOccurrencesList_of_binderFree (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth index : Nat) (patterns : List Pattern), binderFreeList patterns = true →
      ∀ entry ∈ spineOccurrencesList capture site path depth index patterns, entry.depth = depth
  | _, _, _, [], _, _, inside => by simp [spineOccurrencesList] at inside
  | path, depth, index, pattern :: patterns, free, entry, inside => by
      simp only [binderFreeList, Bool.and_eq_true] at free
      simp only [spineOccurrencesList, List.mem_append] at inside
      rcases inside with inHead | inTail
      · exact depth_of_mem_spineOccurrences_of_binderFree capture site _ _ pattern free.1 entry inHead
      · exact depth_of_mem_spineOccurrencesList_of_binderFree capture site path depth (index + 1) patterns free.2
          entry inTail
end

/-- **A rule without a declaration and without binders on its left side reads it by capture.** -/
theorem leftByCapture_of_binderFree {rule : RewriteRule} (undeclared : rule.bindings = none)
    (free : binderFree rule.left = true) : leftByCapture rule = true := by
  simp only [leftByCapture, undeclared, Bool.and_true, List.all_eq_true, beq_iff_eq]
  intro entry inside
  obtain ⟨depth, captured⟩ := Option.isSome_iff_exists.mp
    (captureDepth_isSome_of_mem_spineOccurrences _ .left [] 0 rule.left entry inside)
  rw [captured, captureDepth_of_binderFree _ 0 _ free depth captured,
    depth_of_mem_spineOccurrences_of_binderFree _ .left [] 0 rule.left free entry inside]

/-- **On a rule whose left side reads by the capture convention, the reference match is the plain match.** -/
theorem matchRule_eq_matchPattern {rule : RewriteRule} (byCapture : leftByCapture rule = true) (source : Pattern) :
    matchRule rule source = matchPattern rule.left source := by
  unfold matchRule
  rw [← matchPatternReading_identity [] 0]
  exact matchPatternReading_congr _ (leftCapture rule) .left [] 0 rule.left source fun entry inside value =>
    ruleReading_of_leftByCapture byCapture entry inside value

/-- **Rules whose left sides read by capture are matched plainly**: for a rule of a list all of whose left sides read
by the capture convention. -/
theorem matchRule_eq_matchPattern_of_mem {rules : List RewriteRule} (byCapture : rules.all leftByCapture = true)
    {rule : RewriteRule} (member : rule ∈ rules) (source : Pattern) :
    matchRule rule source = matchPattern rule.left source :=
  matchRule_eq_matchPattern (List.all_eq_true.mp byCapture rule member) source

/-! ## Weakening the matched term

Weakening a term by `shift` ambient binders lifts its loose indices past the binders above each subterm. The reference
match commutes with it: the match of the weakened term binds each metavariable to its value weakened at the ambient
boundary of its binding occurrence (`matchRule_liftBVars`, with or without a declaration). The
plain matcher does not (`plain_not_weakening`). -/

/-- **Bindings weakened by `shift` ambient binders**, each value at the ambient boundary of its capture. -/
def shiftBindings (capture : String → Nat) (shift : Nat) (bindings : Bindings) : Bindings :=
  bindings.map fun entry => (entry.1, liftBVars (capture entry.1) shift entry.2)

/-- Weakening commutes with merging bindings. -/
theorem mergeBindings_shiftBindings (capture : String → Nat) (shift : Nat) :
    ∀ (right left : Bindings),
      mergeBindings (shiftBindings capture shift left) (shiftBindings capture shift right) =
        (mergeBindings left right).map (shiftBindings capture shift)
  | [], left => by simp [mergeBindings, shiftBindings]
  | (name, value) :: right, left => by
      have step := mergeBindings_shiftBindings capture shift right
      unfold mergeBindings at step ⊢
      simp only [shiftBindings, List.map_cons, List.foldlM_cons, List.find?_map] at step ⊢
      cases found : left.find? (fun entry => entry.1 == name) with
      | none =>
          simp only [Function.comp_def, found, Option.map_none, Option.bind_eq_bind, Option.bind_some]
          simpa [shiftBindings] using step ((name, value) :: left)
      | some entry =>
          obtain ⟨key, existing⟩ := entry
          have keyIs : key = name := by simpa using List.find?_some found
          subst keyIs
          have injective := liftBVars_injective (capture key) shift
          by_cases same : existing = value
          · subst same
            simp only [Function.comp_def, found, Option.map_some, beq_self_eq_true, ite_true,
              Option.bind_eq_bind, Option.bind_some]
            simpa [shiftBindings] using step left
          · have differ : (liftBVars (capture key) shift existing == liftBVars (capture key) shift value) = false := by
              simpa using fun equal => same (injective equal)
            simp [Function.comp_def, found, differ, same]


/-- A reading **commutes with weakening** at the occurrences `entries`: reading a subterm weakened at the occurrence's
ambient boundary gives the reading weakened at the binding occurrence's. -/
def CommutesWithWeakening (reading : OccurrenceReading) (capture : String → Nat) (shift : Nat)
    (entries : List SpineOccurrence) : Prop :=
  ∀ entry ∈ entries, ∀ value,
    reading entry.occurrence.name entry.occurrence.path entry.depth (liftBVars entry.depth shift value) =
      (reading entry.occurrence.name entry.occurrence.path entry.depth value).map (liftBVars (capture entry.occurrence.name) shift)

theorem CommutesWithWeakening.append {reading : OccurrenceReading} {capture : String → Nat} {shift : Nat}
    {front back : List SpineOccurrence} :
    CommutesWithWeakening reading capture shift (front ++ back) ↔
      CommutesWithWeakening reading capture shift front ∧ CommutesWithWeakening reading capture shift back := by
  simp only [CommutesWithWeakening, List.mem_append]
  exact ⟨fun h => ⟨fun e i => h e (.inl i), fun e i => h e (.inr i)⟩, fun h e i => i.elim (h.1 e) (h.2 e)⟩

/-- Weakening commutes with merging into every alternative. -/
theorem filterMap_merge_shift (capture : String → Nat) (shift : Nat) (head : Bindings) (tails : List Bindings) :
    (tails.map (shiftBindings capture shift)).filterMap (mergeBindings (shiftBindings capture shift head)) =
      (tails.filterMap (mergeBindings head)).map (shiftBindings capture shift) := by
  rw [List.filterMap_map, List.map_filterMap]
  congr 1
  funext tail
  exact mergeBindings_shiftBindings capture shift tail head

mutual
/-- **Matching through a reading commutes with weakening** where the reading does, on a pattern in scope. -/
theorem matchPatternReading_lift (reading : OccurrenceReading) (capture : String → Nat) (shift : Nat) :
    ∀ (path : List Nat) (depth : Nat) (pattern term : Pattern),
      pattern.isWellScopedAt depth = true →
      CommutesWithWeakening reading capture shift (spineOccurrences capture .left path depth pattern) →
      matchPatternReading (· == ·) reading path depth pattern (liftBVars depth shift term) =
        (matchPatternReading (· == ·) reading path depth pattern term).map (shiftBindings capture shift)
  | path, depth, .fvar name, term, _, commutes => by
      have here := commutes _ List.mem_cons_self term
      simp only [matchPatternReading, readBinding] at here ⊢
      rw [here]
      cases reading name path depth term <;> simp [shiftBindings]
  | _, depth, .bvar index, term, inScope, _ => by
      simp only [Pattern.isWellScopedAt, decide_eq_true_eq] at inScope
      cases term with
      | bvar actual =>
          simp only [liftBVars]
          by_cases above : actual ≥ depth
          · have differ : (index == actual + shift) = false := by simp; omega
            have differ' : (index == actual) = false := by simp; omega
            simp [above, matchPatternReading, differ, differ']
          · simp only [above, ↓reduceIte, matchPatternReading]
            split <;> simp [shiftBindings]
      | _ => simp [liftBVars, matchPatternReading]
  | path, depth, .apply label arguments, term, inScope, commutes => by
      simp only [Pattern.isWellScopedAt] at inScope
      cases term with
      | apply actual terms =>
          simp only [liftBVars, liftBVarsList_eq_map, matchPatternReading, List.length_map]
          split
          · exact matchArgsReading_lift reading capture shift path depth 0 arguments terms
              ((Mettapedia.OSLF.MeTTaIL.ScopedPattern.isWellScopedListAt_eq_true_iff _ _).mp inScope) (by simpa [spineOccurrences] using commutes)
          · rfl
      | _ => (simp only [liftBVars]; try split) <;> simp [matchPatternReading]
  | path, depth, .lambda binder body, term, inScope, commutes => by
      simp only [Pattern.isWellScopedAt] at inScope
      cases term with
      | lambda actual termBody =>
          simp only [liftBVars, matchPatternReading]
          exact matchPatternReading_lift reading capture shift _ _ body termBody inScope
            (by simpa [spineOccurrences] using commutes)
      | _ => (simp only [liftBVars]; try split) <;> simp [matchPatternReading]
  | path, depth, .multiLambda arity binders body, term, inScope, commutes => by
      simp only [Pattern.isWellScopedAt] at inScope
      cases term with
      | multiLambda actualArity actualBinders termBody =>
          simp only [liftBVars, matchPatternReading]
          split
          · next same =>
              cases beq_iff_eq.mp same
              exact matchPatternReading_lift reading capture shift _ _ body termBody inScope
                (by simpa [spineOccurrences] using commutes)
          · rfl
      | _ => (simp only [liftBVars]; try split) <;> simp [matchPatternReading]
  | path, depth, .subst body replacement, term, inScope, commutes => by
      simp only [Pattern.isWellScopedAt, Bool.and_eq_true] at inScope
      simp only [spineOccurrences] at commutes
      obtain ⟨bodyCommutes, replacementCommutes⟩ := CommutesWithWeakening.append.mp commutes
      cases term with
      | subst termBody termReplacement =>
          simp only [liftBVars, matchPatternReading]
          rw [matchPatternReading_lift reading capture shift _ _ body termBody inScope.1 bodyCommutes,
            matchPatternReading_lift reading capture shift _ _ replacement termReplacement inScope.2 replacementCommutes,
            List.flatMap_map, List.map_flatMap]
          congr 1
          funext bodyBindings
          exact filterMap_merge_shift capture shift bodyBindings _
      | _ => (simp only [liftBVars]; try split) <;> simp [matchPatternReading]
  | path, depth, .collection kind elements rest, term, inScope, commutes => by
      simp only [Pattern.isWellScopedAt] at inScope
      simp only [spineOccurrences] at commutes
      obtain ⟨elementsCommute, restCommutes⟩ := CommutesWithWeakening.append.mp commutes
      cases term with
      | collection actualKind actualElements actualRest =>
          simp only [liftBVars, liftBVarsList_eq_map]
          unfold matchPatternReading
          by_cases sameKind : (kind == actualKind) = true
          · rw [ite_eq_left sameKind, ite_eq_left sameKind]
            by_cases ordered : (kind == CollType.vec) = true
            · rw [ite_eq_left ordered, ite_eq_left ordered]
              cases rest with
              | none =>
                  exact matchArgsReading_lift reading capture shift path depth 0 elements actualElements
                    ((Mettapedia.OSLF.MeTTaIL.ScopedPattern.isWellScopedListAt_eq_true_iff _ _).mp inScope) elementsCommute
              | some name =>
                  have restHere := restCommutes _ (List.mem_map.mpr ⟨name, by simp, rfl⟩)
                    (.collection .vec (actualElements.drop elements.length) none)
                  simp only [liftBVars, liftBVarsList_eq_map] at restHere
                  dsimp only
                  rw [← List.map_take, matchArgsReading_lift reading capture shift path depth 0 elements _
                    ((Mettapedia.OSLF.MeTTaIL.ScopedPattern.isWellScopedListAt_eq_true_iff _ _).mp inScope) elementsCommute, ← List.map_drop, restHere, List.filterMap_map,
                    List.map_filterMap]
                  congr 1
                  funext bindings
                  cases reading name (path ++ [elements.length]) depth
                      (.collection .vec (actualElements.drop elements.length) none) with
                  | none => rfl
                  | some read =>
                      exact mergeBindings_shiftBindings capture shift [(name, read)] bindings
            · rw [ite_eq_right ordered, ite_eq_right ordered]
              exact matchBagReading_lift reading capture shift path depth 0 elements rest kind actualElements
                ((Mettapedia.OSLF.MeTTaIL.ScopedPattern.isWellScopedListAt_eq_true_iff _ _).mp inScope) elementsCommute
                (fun name named value => by
                  cases named
                  simpa using restCommutes _ (List.mem_map.mpr ⟨name, by simp, rfl⟩) value)
          · rw [ite_eq_right sameKind, ite_eq_right sameKind]; rfl
      | _ => (simp only [liftBVars]; try split) <;> simp [matchPatternReading]

theorem matchArgsReading_lift (reading : OccurrenceReading) (capture : String → Nat) (shift : Nat) :
    ∀ (path : List Nat) (depth index : Nat) (patterns terms : List Pattern),
      (∀ pattern ∈ patterns, pattern.isWellScopedAt depth = true) →
      CommutesWithWeakening reading capture shift (spineOccurrencesList capture .left path depth index patterns) →
      matchArgsReading (· == ·) reading path depth index patterns (terms.map (liftBVars depth shift)) =
        (matchArgsReading (· == ·) reading path depth index patterns terms).map (shiftBindings capture shift)
  | _, _, _, [], [], _, _ => by simp [matchArgsReading, shiftBindings]
  | _, _, _, [], _ :: _, _, _ => by simp [matchArgsReading]
  | _, _, _, _ :: _, [], _, _ => by simp [matchArgsReading]
  | path, depth, index, pattern :: patterns, term :: terms, inScope, commutes => by
      simp only [spineOccurrencesList] at commutes
      obtain ⟨headCommutes, tailCommutes⟩ := CommutesWithWeakening.append.mp commutes
      simp only [List.map_cons, matchArgsReading]
      rw [matchPatternReading_lift reading capture shift _ _ pattern term (inScope _ List.mem_cons_self) headCommutes,
        matchArgsReading_lift reading capture shift path depth (index + 1) patterns terms
          (fun other inside => inScope other (List.mem_cons_of_mem _ inside)) tailCommutes,
        List.flatMap_map, List.map_flatMap]
      congr 1
      funext headBindings
      exact filterMap_merge_shift capture shift headBindings _

theorem matchBagReading_lift (reading : OccurrenceReading) (capture : String → Nat) (shift : Nat) :
    ∀ (path : List Nat) (depth index : Nat) (patterns : List Pattern) (rest : Option String) (kind : CollType)
      (terms : List Pattern),
      (∀ pattern ∈ patterns, pattern.isWellScopedAt depth = true) →
      CommutesWithWeakening reading capture shift (spineOccurrencesList capture .left path depth index patterns) →
      (∀ name, rest = some name → ∀ value,
        reading name (path ++ [index + patterns.length]) depth (liftBVars depth shift value) =
          (reading name (path ++ [index + patterns.length]) depth value).map (liftBVars (capture name) shift)) →
      matchBagReading (· == ·) reading path depth index patterns rest kind (terms.map (liftBVars depth shift)) =
        (matchBagReading (· == ·) reading path depth index patterns rest kind terms).map (shiftBindings capture shift)
  | _, _, _, [], none, _, terms, _, _, _ => by
      cases terms <;> simp [matchBagReading, shiftBindings]
  | path, depth, index, [], some name, kind, terms, _, _, restCommutes => by
      have here := restCommutes name rfl (.collection kind terms none)
      simp only [liftBVars, liftBVarsList_eq_map, List.length_nil, Nat.add_zero] at here
      simp only [matchBagReading, readBinding, here]
      cases reading name (path ++ [index]) depth (.collection kind terms none) <;> simp [shiftBindings]
  | path, depth, index, pattern :: patterns, rest, kind, terms, inScope, commutes, restCommutes => by
      simp only [spineOccurrencesList] at commutes
      obtain ⟨headCommutes, tailCommutes⟩ := CommutesWithWeakening.append.mp commutes
      simp only [matchBagReading, List.zipIdx_map, List.flatMap_map, List.map_flatMap]
      congr 1
      funext choice
      obtain ⟨termElement, selected⟩ := choice
      simp only [Prod.map, id]
      rw [matchPatternReading_lift reading capture shift _ _ pattern termElement (inScope _ List.mem_cons_self)
        headCommutes, List.flatMap_map]
      congr 1
      funext headBindings
      rw [List.eraseIdx_map, matchBagReading_lift reading capture shift path depth (index + 1) patterns rest kind _
        (fun other inside => inScope other (List.mem_cons_of_mem _ inside)) tailCommutes
        (fun name named value => by
          simpa [Nat.add_assoc, Nat.add_comm 1] using restCommutes name named value)]
      exact filterMap_merge_shift capture shift headBindings _
end

/-- **The capture reading commutes with weakening**: a subterm weakened at its occurrence's ambient boundary reads its
value weakened at the binding occurrence's. -/
theorem captureReading_liftBVars (sites : Pattern) (shift : Nat) (name : String) (path : List Nat) (depth : Nat)
    (value : Pattern) :
    captureReading sites name path depth (liftBVars depth shift value) =
      (captureReading sites name path depth value).map
        (liftBVars ((captureDepth name 0 sites).getD 0) shift) := by
  simp only [captureReading]
  split
  · rename_i below
    have lifted := Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?_liftBVars_above 0
      (depth - (captureDepth name 0 sites).getD 0) ((captureDepth name 0 sites).getD 0) shift value
    rw [show 0 + (depth - (captureDepth name 0 sites).getD 0) + (captureDepth name 0 sites).getD 0 = depth by omega,
      Nat.zero_add] at lifted
    exact lifted
  · rfl

/-! ## The plain matcher compares raw subterms

`f(x, λ. x)` uses its metavariable outside a binder and under it. Its instances are `f(v, λ. v↑)`, where `v↑` lifts the
value across the binder (`applyBindingsScoped`). The plain matcher compares the two subterms raw. -/

namespace AcrossBinderControls

/-- `f(x, λ. x)`. -/
def acrossBinder : RewriteRule where
  name := "acrossBinder"
  typeContext := [("x", .base "T")]
  premises := []
  left := .apply "f" [.fvar "x", .lambda none (.fvar "x")]
  right := .fvar "x"

/-- `f(#0, λ. #0)`: the second `#0` is the binder's own variable. -/
def capturedSource : Pattern := .apply "f" [.bvar 0, .lambda none (.bvar 0)]

/-- `f(#0, λ. #1)`: both subterms name the ambient variable. -/
def instanceSource : Pattern := .apply "f" [.bvar 0, .lambda none (.bvar 1)]

/-- `f(#0, λ. #1)` is the rule's own instance of its left side at `x := #0`. -/
theorem instanceSource_is_instance :
    applyBindingsScoped acrossBinder.left [("x", .bvar 0)] 0 acrossBinder.left = instanceSource := by
  decide +kernel

/-- **The plain matcher accepts a capture**: it binds `x` to `#0` on `f(#0, λ. #0)`, which is no instance of the
left side. -/
theorem plain_accepts_capture : matchPattern acrossBinder.left capturedSource = [[("x", .bvar 0)]] := by
  simp [acrossBinder, capturedSource, matchPattern, matchArgs, mergeBindings]

/-- **The plain matcher misses an instance**: it refuses `f(#0, λ. #1)`. -/
theorem plain_misses_instance : matchPattern acrossBinder.left instanceSource = [] := by
  simp [acrossBinder, instanceSource, matchPattern, matchArgs, mergeBindings]

/-- **Raw comparison is not invariant under weakening**: it accepts `f(#0, λ. #0)` and refuses the same term with
one more ambient binder, `f(#1, λ. #0)`. -/
theorem plain_not_weakening :
    liftBVars 0 1 capturedSource = .apply "f" [.bvar 1, .lambda none (.bvar 0)] ∧
      matchPattern acrossBinder.left (liftBVars 0 1 capturedSource) = [] := by
  refine ⟨by decide +kernel, ?_⟩
  simp [acrossBinder, capturedSource, liftBVars, liftBVarsList, matchPattern, matchArgs, mergeBindings]

/-- **The reference match refuses the capture.** -/
theorem reference_refuses_capture : matchRule acrossBinder capturedSource = [] := by decide +kernel

/-- **The reference match reads the instance**, at the value of its binding occurrence. -/
theorem reference_reads_instance : matchRule acrossBinder instanceSource = [[("x", .bvar 0)]] := by decide +kernel

/-- The left side is not at its capture depth, so the plain match is not the reference match there. -/
theorem acrossBinder_not_byCapture : leftByCapture acrossBinder = false := by decide +kernel

end AcrossBinderControls

end Mettapedia.OSLF.MeTTaIL.ReferenceStep

namespace Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (spineOccurrences spineOccurrencesList)

mutual
/-- **Every occurrence of a pattern is of one of its metavariables.** -/
theorem mem_freeFvarNames_of_mem_spineOccurrences (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth : Nat) (pattern : Pattern),
      ∀ entry ∈ spineOccurrences capture site path depth pattern, entry.occurrence.name ∈ pattern.freeFvarNames
  | _, _, .bvar _, _, inside => by simp [spineOccurrences] at inside
  | _, _, .fvar _, entry, inside => by
      simp only [spineOccurrences, List.mem_singleton] at inside
      subst inside
      simp [Pattern.freeFvarNames]
  | path, depth, .apply _ arguments, entry, inside => by
      simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap]
      exact mem_freeFvarNames_of_mem_spineOccurrencesList capture site path depth 0 arguments entry
        (by simpa [spineOccurrences] using inside)
  | path, depth, .lambda _ body, entry, inside => by
      simp only [Pattern.freeFvarNames]
      exact mem_freeFvarNames_of_mem_spineOccurrences capture site (path ++ [0]) (depth + 1) body entry
        (by simpa [spineOccurrences] using inside)
  | path, depth, .multiLambda arity _ body, entry, inside => by
      simp only [Pattern.freeFvarNames]
      exact mem_freeFvarNames_of_mem_spineOccurrences capture site (path ++ [0]) (depth + arity) body entry
        (by simpa [spineOccurrences] using inside)
  | path, depth, .subst body replacement, entry, inside => by
      simp only [spineOccurrences, List.mem_append] at inside
      simp only [Pattern.freeFvarNames, List.mem_append]
      rcases inside with inBody | inReplacement
      · exact .inl (mem_freeFvarNames_of_mem_spineOccurrences capture site _ _ body entry inBody)
      · exact .inr (mem_freeFvarNames_of_mem_spineOccurrences capture site _ _ replacement entry inReplacement)
  | path, depth, .collection kind elements rest, entry, inside => by
      simp only [spineOccurrences, List.mem_append, List.mem_map, Option.mem_toList] at inside
      simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap, List.mem_append, Option.mem_toList]
      rcases inside with inElements | ⟨name, named, rfl⟩
      · exact .inl (mem_freeFvarNames_of_mem_spineOccurrencesList capture site path depth 0 elements entry inElements)
      · exact .inr named

/-- The occurrences of a list of patterns are of their metavariables. -/
theorem mem_freeFvarNames_of_mem_spineOccurrencesList (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth start : Nat) (patterns : List Pattern),
      ∀ entry ∈ spineOccurrencesList capture site path depth start patterns,
        entry.occurrence.name ∈ patterns.flatMap Pattern.freeFvarNames
  | _, _, _, [], _, inside => by simp [spineOccurrencesList] at inside
  | path, depth, start, pattern :: patterns, entry, inside => by
      simp only [spineOccurrencesList, List.mem_append] at inside
      simp only [List.flatMap_cons, List.mem_append]
      rcases inside with here | later
      · exact .inl (mem_freeFvarNames_of_mem_spineOccurrences capture site _ _ pattern entry here)
      · exact .inr (mem_freeFvarNames_of_mem_spineOccurrencesList capture site path depth (start + 1) patterns entry
          later)
end

end Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation
