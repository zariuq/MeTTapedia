module

public import Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexCompleteness
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationGuardedSums
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationSubstitution
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.AuthoredStepReflection

/-!
# Steps through π's canonical form

π's steps are reactions (`piReactions`): an input and an output on its channel, side by side in a bag, leave the
reception. A replicated server takes part through the copy its unfolding puts beside it. A step of a process of the
process sort reaches a block with a redex at its front (`step_block`), so some unfolding of its canonical form, within
twice the ceiling read off that form, steps to an equivalent contractum (`simulation`, the replication theory's), and so
does a presentation of the canonical form, within two unfoldings when every replicated component copies one
component (`presented`).

The canonical-reading, inversion, and step-lifting lemmas are instantiated from the generic
`RestrictionBlocks.GuardedSums` infrastructure, following the prenex structural-congruence normal-form theory of the
π-calculus (Milner 1992; Sangiorgi & Walker 2001).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexForm

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Prenex
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks.GuardedSums
open Mettapedia.Languages.ProcessCalculi.PiCalculus.Blocks (piBlock piRepBlock piBlockSignature)
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars instantiateBVar)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (FreeIn freeIn_apply freeIn_lambda liftIndex)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (EquationEquiv DerivedInstance derivedInstance_equivalent)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance (piCalc PiRawStep piBagPresentation
  restriction_typed params_of_label category_of_member)

/-! ## A communication -/

/-- **A communication**: an input on a channel, its bound name under any display name; an output of a datum on it. -/
structure Redex where
  channel : Pattern
  binder : Option String
  body : Pattern
  datum : Pattern

namespace Redex

def listener (redex : Redex) : Pattern := .apply "PiInp" [redex.channel, .lambda redex.binder redex.body]

def output (redex : Redex) : Pattern := .apply "PiOut" [redex.channel, redex.datum]

/-- The reception. -/
def result (redex : Redex) : List Pattern := [instantiateBVar redex.datum redex.body]

end Redex

theorem listener_parts {free : FreeTypeContext} {bound : List TypeExpr} {channel body : Pattern}
    {binder : Option String}
    (typed : HasType piCalc free bound (.apply "PiInp" [channel, .lambda binder body]) (.base "Proc")) :
    HasType piCalc free bound channel (.base "Name") ∧
      HasType piCalc free (.base "Name" :: bound) body (.base "Proc") := by
  obtain ⟨rule, member, labelIs, -, -, arguments⟩ := hasType_apply_inversion typed
  rw [(params_of_label member).1 labelIs.symm] at arguments
  cases arguments with
  | cons _ channelType channelTyped rest =>
      cases rest with
      | cons _ bodyType bodyTyped _ =>
          simp only [parameterType?, Option.some.injEq] at channelType bodyType
          subst channelType bodyType
          cases bodyTyped with
          | lambda inner => exact ⟨channelTyped, inner⟩

theorem output_parts {free : FreeTypeContext} {bound : List TypeExpr} {channel datum : Pattern}
    (typed : HasType piCalc free bound (.apply "PiOut" [channel, datum]) (.base "Proc")) :
    HasType piCalc free bound channel (.base "Name") ∧ HasType piCalc free bound datum (.base "Name") := by
  obtain ⟨rule, member, labelIs, -, -, arguments⟩ := hasType_apply_inversion typed
  rw [(params_of_label member).2.2.1 labelIs.symm] at arguments
  cases arguments with
  | cons _ channelType channelTyped rest =>
      cases rest with
      | cons _ datumType datumTyped _ =>
          simp only [parameterType?, Option.some.injEq] at channelType datumType
          subst channelType datumType
          exact ⟨channelTyped, datumTyped⟩

/-- **A reception keeps the process sort.** -/
theorem Redex.result_members {free : FreeTypeContext} {bound : List TypeExpr} {redex : Redex}
    (listenerTyped : HasType piCalc free bound redex.listener (.base "Proc"))
    (outputTyped : HasType piCalc free bound redex.output (.base "Proc")) : Members piCalc piBlock free bound redex.result := by
  obtain ⟨-, bodyTyped⟩ := listener_parts listenerTyped
  obtain ⟨-, datumTyped⟩ := output_parts outputTyped
  intro element member
  rw [Redex.result, List.mem_singleton] at member
  subst member
  exact GuardedSums.hasType_instantiateBVar bodyTyped datumTyped

/-- **The variables of the reception** are among those of the input and the output. -/
theorem Redex.freeIn_result {redex : Redex} {index : Nat} {element : Pattern} (member : element ∈ redex.result)
    (free : FreeIn index element) : FreeIn index redex.listener ∨ FreeIn index redex.output := by
  rw [Redex.result, List.mem_singleton] at member
  subst member
  rcases freeIn_instantiate free with inBody | inDatum
  · exact .inl (freeIn_apply.mpr ⟨.lambda redex.binder redex.body, by simp, freeIn_lambda.mpr inBody⟩)
  · exact .inr (freeIn_apply.mpr ⟨redex.datum, by simp, inDatum⟩)

/-- The two selected members of a bag, first. -/
theorem perm_two (elements : List Pattern) (first : Nat) (firstInside : first < elements.length) (second : Nat)
    (secondInside : second < (elements.eraseIdx first).length) :
    elements.Perm (elements[first] :: (elements.eraseIdx first)[second] ::
      (elements.eraseIdx first).eraseIdx second) :=
  GuardedSums.perm_two elements first firstInside second secondInside

/-! ## Renaming a redex -/

namespace Redex

/-- Rename a redex's variables. -/
def rename (relabel : Nat → Nat) (redex : Redex) : Redex :=
  ⟨Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename relabel redex.channel, redex.binder,
    Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename (liftIndex 1 relabel) redex.body,
    Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename relabel redex.datum⟩

theorem rename_listener (relabel : Nat → Nat) (redex : Redex) :
    Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename relabel redex.listener = (redex.rename relabel).listener := by
  simp only [listener, rename_apply, List.map_cons, List.map_nil, rename_lambda]
  rfl

theorem rename_output (relabel : Nat → Nat) (redex : Redex) :
    Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename relabel redex.output = (redex.rename relabel).output := by
  simp [output, Redex.rename, rename_apply]

theorem rename_result (relabel : Nat → Nat) (redex : Redex) :
    redex.result.map (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.rename relabel) = (redex.rename relabel).result := by
  simp [result, Redex.rename, rename_instantiate]

theorem listener_ne_output (first second : Redex) : first.listener ≠ second.output := by
  simp [listener, output]

end Redex

/-- **A redex in a bag communicates**, wherever its input and output stand. -/
theorem Redex.step_at (redex : Redex) {elements : List Pattern} (first : Nat) (firstInside : first < elements.length)
    (second : Nat) (secondInside : second < (elements.eraseIdx first).length)
    (listenerAt : elements[first] = redex.listener) (outputAt : (elements.eraseIdx first)[second] = redex.output) :
    PiRawStep (.collection .hashBag elements none)
      (.collection .hashBag (redex.result ++ (elements.eraseIdx first).eraseIdx second) none) := by
  have stepped := PiRawStep.comm (tail := none) first firstInside second secondInside redex.channel redex.binder
    redex.body redex.datum (by rw [listenerAt]; rfl) (by rw [outputAt]; rfl)
  simpa [Redex.result] using stepped

theorem Redex.listener_atom (redex : Redex) : decompose piBlock redex.listener = Prenex.atom redex.listener := by
  apply decompose_atom <;> simp [Redex.listener]

theorem Redex.output_atom (redex : Redex) : decompose piBlock redex.output = Prenex.atom redex.output := by
  apply decompose_atom <;> simp [Redex.output]

/-- **A typed object name is a variable**: π has no constructor of names. -/
theorem name_cases {free : FreeTypeContext} {bound : List TypeExpr} {name : Pattern}
    (typed : HasType piCalc free bound name (.base "Name")) (object : isObjectPattern name = true) :
    (∃ index, name = .bvar index) ∨ ∃ name', name = .fvar name' :=
  GuardedSums.var_of_typed_no_ctor (block := piBlock) (by decide)
    (fun rule member h => absurd (h.symm.trans (category_of_member member)) (by decide))
    typed object

theorem Redex.objects_of {redex : Redex} (listenerObject : isObjectPattern redex.listener = true)
    (outputObject : isObjectPattern redex.output = true) : ∀ element ∈ redex.result, isObjectPattern element = true := by
  simp only [Redex.listener, Redex.output, isObjectPattern, isObjectPatternList, Bool.and_true, Bool.and_eq_true] at listenerObject outputObject
  intro element member
  rw [Redex.result, List.mem_singleton] at member
  subst member
  exact GuardedSums.isObject_instantiateBVar listenerObject.2 outputObject.2

/-! ## The canonical forms of a redex's parts -/

theorem canonP_name {name : Pattern} (isName : (∃ index, name = .bvar index) ∨ ∃ name', name = .fvar name') :
    canonP piRepBlock name = Prenex.atom name :=
  GuardedSums.canonP_var piRepBlock isName

/-- An application of two arguments reads canonically as one component with canonical arguments. -/
theorem canonP_pair (label : String) (first second : Pattern) :
    canonP piRepBlock (.apply label [first, second]) =
      Prenex.atom (.apply label (List.zipWith (argumentOf piRepBlock label) [first, second]
        (canonsP piRepBlock [first, second]))) :=
  GuardedSums.canonP_pair piRepBlock label first second

theorem canonR_listener {channel body : Pattern} {binder : Option String}
    (channelName : (∃ index, channel = .bvar index) ∨ ∃ name', channel = .fvar name') :
    canonR piRepBlock (.apply "PiInp" [channel, .lambda binder body]) =
      .apply "PiInp" [channel, .lambda binder (canonR piRepBlock body)] := by
  unfold canonR
  rw [canonP_pair]
  simp [canonsP, canonP_name channelName, canonP, argumentOf]
  rfl

theorem canonR_output {channel datum : Pattern}
    (channelName : (∃ index, channel = .bvar index) ∨ ∃ name', channel = .fvar name')
    (datumName : (∃ index, datum = .bvar index) ∨ ∃ name', datum = .fvar name') :
    canonR piRepBlock (.apply "PiOut" [channel, datum]) = .apply "PiOut" [channel, datum] := by
  unfold canonR
  rw [canonP_pair]
  simp [canonsP, canonP_name channelName, canonP_name datumName, argumentOf]
  rfl

theorem canonArgument_var {name : Pattern} (isName : (∃ index, name = .bvar index) ∨ ∃ name', name = .fvar name') :
    canonArgument (canonicalOf piRepBlock) name = name :=
  GuardedSums.canonArgument_var piRepBlock isName

/-! ## Components alike to the canonical parts -/

/-- **A component read again as an input reads is an input on that channel**, its body read canonically as that
input's body. -/
theorem shown_input {free : FreeTypeContext} {bound : List TypeExpr} {shown channel reading : Pattern}
    {binder : Option String} (shownTyped : HasType piCalc free bound shown (.base "Proc"))
    (shownObject : isObjectPattern shown = true)
    (read : recanon piRepBlock shown = .apply "PiInp" [channel, .lambda binder reading]) :
    ∃ body, shown = .apply "PiInp" [channel, .lambda binder body] ∧ canonicalOf piRepBlock body = reading := by
  obtain ⟨first, second, rfl, channelIs, bodyIs⟩ :=
    GuardedSums.recanon_apply_inversion₂ shownTyped (by decide) (by decide) read
  obtain ⟨rule, member, labelIs, -, -, argumentsTyped⟩ := hasType_apply_inversion shownTyped
  rw [(params_of_label member).1 labelIs.symm] at argumentsTyped
  cases argumentsTyped with
  | cons _ channelType channelTyped rest =>
      cases rest with
      | cons representation bodyType bodyTyped _ =>
          simp only [parameterType?, Option.some.injEq] at channelType bodyType
          subst channelType bodyType
          obtain ⟨label, inner, rfl⟩ := (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp representation
          simp only [isObjectPattern, isObjectPatternList, Bool.and_eq_true] at shownObject
          rw [canonArgument_var (name_cases channelTyped shownObject.1)] at channelIs
          subst channelIs
          simp only [canonArgument, Pattern.lambda.injEq] at bodyIs
          obtain ⟨rfl, bodyIs⟩ := bodyIs
          exact ⟨inner, rfl, bodyIs⟩

/-- **A component read again as an output reads is that output.** -/
theorem shown_output {free : FreeTypeContext} {bound : List TypeExpr} {shown channel datum : Pattern}
    (shownTyped : HasType piCalc free bound shown (.base "Proc")) (shownObject : isObjectPattern shown = true)
    (read : recanon piRepBlock shown = .apply "PiOut" [channel, datum]) :
    shown = .apply "PiOut" [channel, datum] := by
  obtain ⟨first, second, rfl, channelIs, datumIs⟩ :=
    GuardedSums.recanon_apply_inversion₂ shownTyped (by decide) (by decide) read
  obtain ⟨channelTyped, datumTyped⟩ := output_parts shownTyped
  simp only [isObjectPattern, isObjectPatternList, Bool.and_eq_true, Bool.and_true] at shownObject
  rw [canonArgument_var (name_cases channelTyped shownObject.1)] at channelIs
  rw [canonArgument_var (name_cases datumTyped shownObject.2)] at datumIs
  rw [channelIs, datumIs]

/-- Alike components read again alike. -/
theorem recanon_eq_of_alike {first second : Pattern} (alike : AlikeR piRepBlock first second) :
    recanon piRepBlock first = recanon piRepBlock second :=
  GuardedSums.recanon_eq_of_alike alike

/-- **Components read alike to the canonical forms of a redex's parts are a redex** whose reception is equivalent to
the original reception. -/
theorem Redex.alike {free : FreeTypeContext} {bound : List TypeExpr} (context : BaseContext free bound) (redex : Redex)
    (shown : List Pattern) (partsMembers : Members piCalc piBlock free bound [redex.listener, redex.output])
    (partsObjects : ∀ part ∈ [redex.listener, redex.output], isObjectPattern part = true)
    (shownMembers : Members piCalc piBlock free bound shown) (shownObjects : ∀ part ∈ shown, isObjectPattern part = true)
    (related : List.Forall₂ (fun part original => AlikeR piRepBlock part (canonR piRepBlock original)) shown
      [redex.listener, redex.output]) :
    ∃ redex' : Redex, [redex'.listener, redex'.output] = shown ∧
      List.Forall₂ (EquationEquiv (engineBasePremises RelationEnv.empty) piCalc) redex'.result redex.result := by
  obtain ⟨channel, binder, body, datum⟩ := redex
  cases related with
  | cons listenerAlike rest =>
      cases rest with
      | cons outputAlike last =>
          cases last
          rename_i listenerShown outputShown
          have listenerTyped := partsMembers (Redex.listener ⟨channel, binder, body, datum⟩) (by simp)
          have outputTyped := partsMembers (Redex.output ⟨channel, binder, body, datum⟩) (by simp)
          have listenerObject := partsObjects (Redex.listener ⟨channel, binder, body, datum⟩) (by simp)
          have outputObject := partsObjects (Redex.output ⟨channel, binder, body, datum⟩) (by simp)
          simp only [Redex.listener, Redex.output] at listenerTyped outputTyped listenerObject outputObject
          obtain ⟨channelTyped, bodyTyped⟩ := listener_parts listenerTyped
          obtain ⟨-, datumTyped⟩ := output_parts outputTyped
          simp only [isObjectPattern, isObjectPatternList, Bool.and_eq_true, Bool.and_true] at listenerObject outputObject
          have channelName := name_cases channelTyped listenerObject.1
          have datumName := name_cases datumTyped outputObject.2
          have listenerRead := recanon_eq_of_alike listenerAlike
          simp only [Redex.listener] at listenerRead
          rw [canonR_listener channelName, recanon_apply_other (by simp) (by simp)] at listenerRead
          simp only [List.map_cons, List.map_nil] at listenerRead
          rw [canonArgument_var channelName] at listenerRead
          simp only [canonArgument] at listenerRead
          have listenerShownTyped := shownMembers listenerShown (by simp)
          have listenerShownObject := shownObjects listenerShown (by simp)
          obtain ⟨body', rfl, bodyRead⟩ := shown_input listenerShownTyped listenerShownObject listenerRead
          have outputRead := recanon_eq_of_alike outputAlike
          simp only [Redex.output] at outputRead
          rw [canonR_output channelName datumName, recanon_apply_other (by simp) (by simp)] at outputRead
          simp only [List.map_cons, List.map_nil, canonArgument_var channelName, canonArgument_var datumName] at outputRead
          obtain rfl := shown_output (shownMembers outputShown (by simp)) (shownObjects outputShown (by simp)) outputRead
          refine ⟨⟨channel, binder, body', datum⟩, rfl, ?_⟩
          obtain ⟨-, body'Typed⟩ := listener_parts listenerShownTyped
          simp only [isObjectPattern, isObjectPatternList, Bool.and_eq_true, Bool.and_true] at listenerShownObject
          have chain := GuardedSums.canonicalOf_canonR_equivalent (block := piRepBlock) (context.cons "Name")
            body'Typed bodyTyped bodyRead
          exact .cons (sortedEquiv_instantiate_replication (block := piRepBlock) context datumTyped outputObject.2
            body'Typed bodyTyped listenerShownObject.2 listenerObject.2 chain) .nil

/-! ## π's reactions -/

/-- **π's reactions, with replication**: an input and an output on its channel. -/
abbrev piReactions : ReplicationReactions piCalc piRepBlock PiRawStep where
  Redex := Redex
  parts redex := [redex.listener, redex.output]
  result := Redex.result
  rename := Redex.rename
  parts_rename relabel redex := by simp [Redex.rename_listener, Redex.rename_output]
  result_rename relabel redex := (Redex.rename_result relabel redex).symm
  canonicalAtoms redex part member _ _ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp only [Redex.listener, Redex.output, canonR, canonP_pair] <;> rfl
  plain redex part member _ _ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp only [Redex.listener, Redex.output, canonR, canonP_pair] <;> rfl
  arity := 2
  arity_le redex := by simp
  result_members redex members := Redex.result_members (members _ (by simp)) (members _ (by simp))
  result_objects redex objects := Redex.objects_of (objects _ (by simp)) (objects _ (by simp))
  freeIn_result := by
    intro redex index element member free
    rcases Redex.freeIn_result member free with inListener | inOutput
    · exact ⟨_, by simp, inListener⟩
    · exact ⟨_, by simp, inOutput⟩
  alike context redex shown members objects shownMembers shownObjects related :=
    Redex.alike context redex shown members objects shownMembers shownObjects related
  react := by
    intro free bound redex components rest permutation members _
    simp only [List.cons_append, List.nil_append] at permutation
    have long : 2 ≤ components.length := by rw [permutation.length_eq]; simp
    obtain ⟨first, firstInside, second, secondInside, firstAt, secondAt, restPerm⟩ := indices_of_perm_two permutation
    refine ⟨.collection .hashBag (redex.result ++ (components.eraseIdx first).eraseIdx second) none,
      by rw [body_of_long long]; exact redex.step_at first firstInside second secondInside firstAt secondAt,
      GuardedSums.bagPerm_append_erase2_equiv members
        (Redex.result_members (members _ (permutation.mem_iff.mpr (by simp)))
          (members _ (permutation.mem_iff.mpr (by simp)))) restPerm⟩
  restrict stepped := .res none stepped

/-- **A step is a reaction between two components of a block**, up to π's static theory. -/
theorem step_block {source target : Pattern} (step : PiRawStep source target) :
    ∀ {free : FreeTypeContext} {bound : List TypeExpr}, BaseContext free bound →
      HasType piCalc free bound source (.base "Proc") → isObjectPattern source = true →
        ∃ count redex rest, ReplicationStepAt piReactions free bound source target count redex rest := by
  induction step with
  | @comm elements tail i hi j hj channel binder body datum input output =>
      intro free bound _ typed object
      cases bag_tail_none object
      have members := members_of_bag (block := piBlock) typed
      have objects := bag_objects object
      let redex : Redex := ⟨channel, binder, body, datum⟩
      have permutation := perm_two elements i hi j hj
      rw [input, output] at permutation
      exact ⟨0, redex, (elements.eraseIdx i).eraseIdx j,
        ReactsAt.ofPerm typed members objects permutation (.refl _)⟩
  | @par elements tail i hi target inner recurse =>
      intro free bound context typed object
      exact GuardedSums.step_block_par piReactions context hi typed object recurse
  | @res binder source target inner recurse =>
      intro free bound context typed object
      exact GuardedSums.step_block_res piReactions context typed object recurse

/-- **A step keeps a typed object process a typed object.** -/
theorem typed_of_raw {source target : Pattern} (step : PiRawStep source target) :
    ∀ {free : FreeTypeContext} {bound : List TypeExpr}, HasType piCalc free bound source (.base "Proc") →
      isObjectPattern source = true →
        HasType piCalc free bound target (.base "Proc") ∧ isObjectPattern target = true := by
  induction step with
  | @comm elements tail i hi j hj channel binder body datum input output =>
      intro free bound typed object
      have members := members_of_bag (block := piBlock) typed
      have objects := bag_objects object
      have inputTyped := members _ (List.getElem_mem hi)
      have inputObject := objects _ (List.getElem_mem hi)
      have outputTyped := members _ (List.mem_of_mem_eraseIdx (List.getElem_mem hj))
      have outputObject := objects _ (List.mem_of_mem_eraseIdx (List.getElem_mem hj))
      rw [input] at inputTyped inputObject
      rw [output] at outputTyped outputObject
      let redex : Redex := ⟨channel, binder, body, datum⟩
      have resultMembers := Redex.result_members (redex := redex) inputTyped outputTyped
      have resultObjects := Redex.objects_of (redex := redex) inputObject outputObject
      refine ⟨bag_typed (block := piBlock) (rest := none) fun element member => ?_,
        isObject_bag.mpr fun element member => ?_⟩
      · rcases List.mem_cons.mp member with rfl | inRest
        · exact resultMembers _ (by simp [redex, Redex.result])
        · exact members element (List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx inRest))
      · rcases List.mem_cons.mp member with rfl | inRest
        · exact resultObjects _ (by simp [redex, Redex.result])
        · exact objects element (List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx inRest))
  | @par elements tail i hi target inner recurse =>
      intro free bound typed object
      exact GuardedSums.raw_par_typed_object (block := piBlock) hi typed object recurse
  | @res binder source target inner recurse =>
      intro free bound typed object
      exact GuardedSums.raw_res_typed_object (block := piBlock) typed object recurse

/-- **A step of a process is matched by a step of an unfolding of its canonical form**, within twice the ceiling read
off that form, to an equivalent contractum. -/
theorem simulation {free : FreeTypeContext} {bound : List TypeExpr} (context : BaseContext free bound)
    {source target : Pattern} (step : PiRawStep source target)
    (typed : HasType piCalc free bound source (.base "Proc")) (object : isObjectPattern source = true) :
    ∃ unfolded, UnfoldsWithin piRepBlock (2 * ceilingOf piRepBlock (canonP piRepBlock source))
        (canonP piRepBlock source) unfolded ∧
      ∃ target', PiRawStep (unfolded.toPattern piBlock) target' ∧
        EquationEquiv (engineBasePremises RelationEnv.empty) piCalc target' target := by
  obtain ⟨count, redex, rest, reached⟩ := step_block step context typed object
  exact replication_simulation piReactions context reached typed object

/-- **A step of a process is matched by a step of a presentation of its canonical form**, to an equivalent
contractum: within two unfoldings when every replicated component of the canonical form copies one component. -/
theorem presented {free : FreeTypeContext} {bound : List TypeExpr} (context : BaseContext free bound)
    {source target : Pattern} (step : PiRawStep source target)
    (typed : HasType piCalc free bound source (.base "Proc")) (object : isObjectPattern source = true) :
    ∃ shown ∈ replicationPresentations piRepBlock 2 (canonR piRepBlock source), ∃ target',
      PiRawStep shown target' ∧ EquationEquiv (engineBasePremises RelationEnv.empty) piCalc target' target := by
  obtain ⟨count, redex, rest, reached⟩ := step_block step context typed object
  exact replication_presented piReactions context reached typed object

end Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexForm
