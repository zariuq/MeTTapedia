module

public import Mettapedia.Languages.ProcessCalculi.Ambient.LocatedSteps
public import Mettapedia.Languages.ProcessCalculi.Ambient.DecodingCanonForm
public import Mettapedia.Languages.ProcessCalculi.Ambient.Plain

/-!
# Reactions of the canonical block of a plain block

The components of a well-located block of plain components are applications of two arguments or more, so each is
its own canonical block, read canonically. Hence:

- **The canonical block of the block** is the canonical form of the block of its components read canonically, under
  its restrictions (`canonP_toPattern_long`), and holds no replicated component (`canonP_unreplicated`).
- **A reaction of the canonical block's components is a reaction of the block's own components**
  (`reflect_canonical_redex`): the block holds components read canonically as the reaction's parts, a capability's
  continuation read back from its canonical form, and what the block's reaction leaves beside the rest of the block,
  under the block's restrictions, is related by the laws of the located calculus to what the canonical reaction
  leaves beside the rest of the canonical block, under the canonical block's restrictions.

The reflection runs through the reactions of the calculus with replication (`replication_reflection`) for the
marker reactions alone (`MarkerStep`), whose steps under restrictions are told by their redex
(`MarkerStep.of_restricts`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.Ambient.Steps

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVars_zero)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (EquationEquiv)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext isObjectPattern)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex Members BaseContext BlockSignature SortedEquiv
  ReplicationReactions UnfoldsWithin canonP canonR normal isReplicated restrictionsBind canonP_apply canonFacts
  canonR_sound canonR_complete canonR_canonR restrictionsBind_of_typed isObject_canonR isObject_toPattern isObject_bag
  isObject_restricts isReplicated_recanon isReplicated_rename normal_mem_read exists_perm_map replication_reflection
  canonP_restricts_bag decompose_toPattern body_typed bag_typed restricts_typed bag_body_equivalent bag_perm_equivalent
  restricts_equation collection_equation body_of_long)
open Mettapedia.Languages.ProcessCalculi.Ambient.Located (locatedCalc locatedBlock locatedRepBlock locatedLanguage)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (NameContext nameType procType)
open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (WellLocated ComponentKind Plain not_plain_rep markers
  capabilities isVariable canonP_variable not_capability_of_marker not_marker_of_capability names_base
  decompose_canonR)

variable {free : FreeTypeContext}

/-! ## Applications of two arguments or more -/

private theorem liftBVars_zero_zero : liftBVars 0 0 = id := funext fun pattern => liftBVars_zero pattern 0

/-- **An application of two arguments or more is its own canonical block, read canonically**, with its label and as
many arguments. -/
theorem canonR_long {label : String} {arguments : List Pattern} (two : 2 ≤ arguments.length) :
    canonP locatedRepBlock (.apply label arguments) = Prenex.atom (canonR locatedRepBlock (.apply label arguments)) ∧
      ∃ read : List Pattern, canonR locatedRepBlock (.apply label arguments) = .apply label read ∧
        read.length = arguments.length := by
  have atomIs := canonP_apply (block := locatedRepBlock) (label := label) (arguments := arguments)
    (by intro same; simp [same.2] at two) (by intro _ _ same; simp [same.2] at two)
    (by intro _ _ same; simp [same.2] at two) (by intro _ _ _ same; simp at same)
  rw [canonR, atomIs]
  refine ⟨rfl, _, rfl, ?_⟩
  simp [Mettapedia.GSLT.LanguageDef.RestrictionBlocks.canonsP_eq_map]

/-- An application of two arguments or more is not replicated. -/
theorem isReplicated_long {label : String} {arguments : List Pattern} (two : 2 ≤ arguments.length) :
    isReplicated locatedRepBlock (.apply label arguments) = false := by
  match arguments, two with
  | _ :: _ :: _, _ => rfl

/-- **A plain component of a well-located block is an application of two arguments or more.** -/
theorem long_of_kind {count : Nat} {component : Pattern} (kind : ComponentKind count component)
    (plain : Plain component) : ∃ label arguments, component = .apply label arguments ∧ 2 ≤ arguments.length := by
  cases kind with
  | marker => exact ⟨_, _, rfl, by simp⟩
  | capability => exact ⟨_, _, rfl, by simp⟩
  | replication => exact absurd plain (not_plain_rep _)
  | cap => exact ⟨_, _, rfl, by simp⟩
  | input => exact ⟨_, _, rfl, by simp⟩
  | output => exact ⟨_, _, rfl, by simp⟩

/-! ## The canonical block of a block of long applications -/

/-- Equivalent typed object terms have one canonical block. -/
theorem canonP_eq_of_equation {bound : List TypeExpr} {first second : Pattern}
    (firstTyped : HasType locatedCalc free bound first procType)
    (secondTyped : HasType locatedCalc free bound second procType)
    (firstObject : isObjectPattern first = true) (secondObject : isObjectPattern second = true)
    (equivalent : EquationEquiv (engineBasePremises RelationEnv.empty) locatedCalc first second) :
    canonP locatedRepBlock first = canonP locatedRepBlock second := by
  have fresh : locatedRepBlock.replicate ∉ locatedRepBlock.emptyUnits := by decide
  have restrictFresh : locatedRepBlock.replicate ≠ locatedRepBlock.restrict := by decide
  have same := canonR_complete (block := locatedRepBlock) (base := engineBasePremises RelationEnv.empty)
    firstObject secondObject (restrictionsBind_of_typed (block := locatedRepBlock) _ firstTyped) equivalent
  have firstFacts :=
    canonFacts fresh restrictFresh firstObject (restrictionsBind_of_typed (block := locatedRepBlock) _ firstTyped)
  have secondFacts :=
    canonFacts fresh restrictFresh secondObject (restrictionsBind_of_typed (block := locatedRepBlock) _ secondTyped)
  have read := congrArg (Mettapedia.GSLT.LanguageDef.RestrictionBlocks.decompose locatedRepBlock.toBlock) same
  unfold canonR at read
  rwa [decompose_toPattern firstFacts.atomic firstFacts.used, decompose_toPattern secondFacts.atomic secondFacts.used]
    at read

/-- **The canonical block of a block of applications of two arguments or more** is the canonical form of the block of
its components read canonically, under its restrictions. -/
theorem canonP_toPattern_long {bound : List TypeExpr} {form : Prenex}
    (members : Members locatedCalc locatedBlock free (List.replicate form.count nameType ++ bound) form.components)
    (objects : ∀ component ∈ form.components, isObjectPattern component = true)
    (long : ∀ component ∈ form.components, ∃ label arguments, component = .apply label arguments ∧
      2 ≤ arguments.length) :
    canonP locatedRepBlock (Prenex.toPattern locatedBlock form) =
      normal locatedRepBlock ⟨form.count, form.components.map (canonR locatedRepBlock)⟩ := by
  have fresh : locatedRepBlock.replicate ∉ locatedRepBlock.emptyUnits := by decide
  have restrictFresh : locatedRepBlock.replicate ≠ locatedRepBlock.restrict := by decide
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  have binds : ∀ component ∈ form.components, restrictionsBind locatedRepBlock.toBlock component = true :=
    fun component member => restrictionsBind_of_typed (block := locatedRepBlock) _ (members component member)
  have atoms : ∀ component ∈ form.components,
      canonP locatedRepBlock component = Prenex.atom (canonR locatedRepBlock component) := by
    intro component member
    obtain ⟨label, arguments, rfl, two⟩ := long component member
    exact (canonR_long two).1
  have bagTyped : HasType locatedCalc free bound
      (Prenex.restricts locatedBlock form.count (.collection .hashBag (form.components ++ []) none)) procType := by
    rw [List.append_nil]
    exact restricts_typed form.count (bag_typed members)
  have bagObject : isObjectPattern
      (Prenex.restricts locatedBlock form.count (.collection .hashBag (form.components ++ []) none)) = true := by
    rw [isObject_restricts, List.append_nil, isObject_bag]
    exact objects
  have equivalent : EquationEquiv (engineBasePremises RelationEnv.empty) locatedCalc
      (Prenex.toPattern locatedBlock form)
      (Prenex.restricts locatedBlock form.count (.collection .hashBag (form.components ++ []) none)) := by
    rw [List.append_nil]
    exact restricts_equation form.count (SortedEquiv.toEquationEquiv (.symm _ _ (bag_body_equivalent members)))
  rw [canonP_eq_of_equation (first := Prenex.toPattern locatedBlock form)
      (restricts_typed form.count (body_typed members)) bagTyped (isObject_toPattern objects) bagObject equivalent,
    canonP_restricts_bag fresh restrictFresh form.count objects (by simp) binds (by simp) atoms]
  simp [liftBVars_zero_zero]

/-- **The canonical block of a plain block has no replicated component.** -/
theorem canonP_unreplicated {isLoc : Pattern → Prop} {place : Pattern} {bound : List TypeExpr} {form : Prenex}
    (well : WellLocated isLoc place form)
    (members : Members locatedCalc locatedBlock free (List.replicate form.count nameType ++ bound) form.components)
    (objects : ∀ component ∈ form.components, isObjectPattern component = true)
    (plain : ∀ component ∈ form.components, Plain component) :
    ∀ component ∈ (canonP locatedRepBlock (Prenex.toPattern locatedBlock form)).components,
      isReplicated locatedRepBlock component = false := by
  have fresh : locatedRepBlock.replicate ∉ locatedRepBlock.emptyUnits := by decide
  have restrictFresh : locatedRepBlock.replicate ≠ locatedRepBlock.restrict := by decide
  have long : ∀ component ∈ form.components, ∃ label arguments, component = .apply label arguments ∧
      2 ≤ arguments.length := fun component member =>
    long_of_kind (well.kinds component member) (plain component member)
  have atomic : (Prenex.mk form.count (form.components.map (canonR locatedRepBlock))).Atomic locatedBlock := by
    intro shown member
    obtain ⟨component, inForm, rfl⟩ := List.mem_map.mp member
    rw [decompose_canonR (members component inForm) (objects component inForm)]
    obtain ⟨label, arguments, rfl, two⟩ := long component inForm
    exact (canonR_long two).1
  rw [canonP_toPattern_long members objects long]
  intro shown member
  obtain ⟨relabel, original, inShown, rfl⟩ := normal_mem_read fresh restrictFresh atomic shown member
  rw [isReplicated_recanon, isReplicated_rename]
  obtain ⟨component, inForm, rfl⟩ := List.mem_map.mp inShown
  obtain ⟨label, arguments, rfl, two⟩ := long component inForm
  obtain ⟨read, readIs, readLength⟩ := (canonR_long two).2
  rw [readIs]
  exact isReplicated_long (by omega)

/-! ## Marker reactions under restrictions -/

/-- **A marker reaction under restrictions**: the parts of a marker redex in a bag react, under the bag's
restrictions, leaving what the redex leaves beside the rest of the bag. -/
inductive MarkerStep : Pattern → Pattern → Prop
  | react (count : Nat) {redex : LocRedex} {components rest : List Pattern} :
      components.Perm (redex.parts ++ rest) →
      MarkerStep (Prenex.restricts locatedBlock count (Prenex.body locatedBlock components))
        (Prenex.restricts locatedBlock count (.collection .hashBag (redex.result ++ rest) none))

/-- **The marker reactions, stepping by themselves alone**, as reactions of the located calculus with replication. -/
def markerReactions : ReplicationReactions locatedCalc locatedRepBlock MarkerStep :=
  { locatedReactions with
    react := fun _ _ _ permutation _ _ => ⟨_, .react 0 permutation, .refl _⟩
    restrict := fun stepped => by
      cases stepped with
      | react count permutation => exact .react (count + 1) permutation }

/-- The block of applications of two arguments or more is a bag only of its components. -/
private theorem body_eq_bag {components elements : List Pattern}
    (long : ∀ component ∈ components, ∃ label arguments, component = .apply label arguments ∧
      2 ≤ arguments.length)
    (same : Prenex.body locatedBlock components = .collection .hashBag elements none) : components = elements := by
  rcases components with _ | ⟨component, _ | ⟨second, rest⟩⟩
  · cases same
  · obtain ⟨label, arguments, rfl, -⟩ := long component (List.mem_singleton_self _)
    cases same
  · injection same

/-- The block of applications of two arguments or more is no restriction. -/
private theorem body_ne_restrict {components : List Pattern}
    (long : ∀ component ∈ components, ∃ label arguments, component = .apply label arguments ∧
      2 ≤ arguments.length)
    (inner : Pattern) : Prenex.body locatedBlock components ≠ .apply "LNu" [.lambda none inner] := by
  intro same
  rcases components with _ | ⟨component, _ | ⟨second, rest⟩⟩
  · injection same with _ arguments
    cases arguments
  · obtain ⟨label, arguments, rfl, two⟩ := long component (List.mem_singleton_self _)
    injection same with _ arguments
    subst arguments
    simp at two
  · cases same

/-- **Restrictions over a bag of two components or more are restrictions over a block of applications of two
arguments or more** only with as many restrictions and the same components. -/
theorem restricts_body_injective {components components' : List Pattern}
    (long : ∀ component ∈ components, ∃ label arguments, component = .apply label arguments ∧
      2 ≤ arguments.length)
    (long' : 2 ≤ components'.length) :
    ∀ {count count' : Nat}, Prenex.restricts locatedBlock count' (Prenex.body locatedBlock components') =
      Prenex.restricts locatedBlock count (Prenex.body locatedBlock components) →
      count' = count ∧ components' = components
  | 0, 0, same => by
      rw [body_of_long long'] at same
      exact ⟨rfl, (body_eq_bag long same.symm).symm⟩
  | 0, _ + 1, same => absurd same.symm (body_ne_restrict long _)
  | _ + 1, 0, same => by
      rw [body_of_long long'] at same
      simp [Prenex.restricts] at same
  | _ + 1, _ + 1, same => by
      rw [Prenex.restricts_succ, Prenex.restricts_succ] at same
      simp only [Pattern.apply.injEq, List.cons.injEq, Pattern.lambda.injEq, true_and, and_true] at same
      obtain ⟨rfl, rfl⟩ := restricts_body_injective long long' same
      exact ⟨rfl, rfl⟩

/-- **A marker reaction of restrictions over a block of applications of two arguments or more** is a marker
reaction of the block's components under its restrictions. -/
theorem MarkerStep.of_restricts {count : Nat} {components : List Pattern} {target : Pattern}
    (long : ∀ component ∈ components, ∃ label arguments, component = .apply label arguments ∧
      2 ≤ arguments.length)
    (stepped : MarkerStep (Prenex.restricts locatedBlock count (Prenex.body locatedBlock components)) target) :
    ∃ (redex : LocRedex) (rest : List Pattern), components.Perm (redex.parts ++ rest) ∧
      target = Prenex.restricts locatedBlock count (.collection .hashBag (redex.result ++ rest) none) := by
  generalize sourceIs : Prenex.restricts locatedBlock count (Prenex.body locatedBlock components) = source at stepped
  cases stepped with
  | @react count' redex components' rest permutation =>
      have long' : 2 ≤ components'.length := by
        rw [permutation.length_eq, List.length_append]
        cases redex <;> simp only [LocRedex.parts, List.length_cons, List.length_nil] <;> omega
      obtain ⟨rfl, rfl⟩ := restricts_body_injective long long' sourceIs.symm
      exact ⟨redex, rest, permutation, rfl⟩

/-! ## Reading the parts of a redex back -/

/-- **A component read canonically as a marker or a capability** is that marker, or that capability with a
continuation related by the laws of the located calculus to the one read. -/
theorem canonR_triple_inversion {bound : List TypeExpr} (context : BaseContext free bound) {count : Nat}
    {component : Pattern}
    (kind : ComponentKind count component) (plain : Plain component)
    (typed : HasType locatedCalc free bound component procType) (object : isObjectPattern component = true)
    {label : String} {first second third : Pattern} (notCap : label ≠ "LCap")
    (read : canonR locatedRepBlock component = .apply label [first, second, third]) :
    ∃ continuation, component = .apply label [first, second, continuation] ∧
      EquationEquiv (engineBasePremises RelationEnv.empty) locatedCalc continuation third ∧
      (label ∈ markers → continuation = third) := by
  cases kind with
  | @marker label' parent name index listed _ =>
      have notCap' : label' ≠ "LCap" := by rintro rfl; simp [markers] at listed
      have notRestrict : label' ≠ "LNu" := by rintro rfl; simp [markers] at listed
      obtain ⟨parentVar, hereVar, nameObject, facts⟩ := triple_facts notCap' typed object
      have nameVar : isVariable name = true := by
        rcases facts with ⟨-, nameVar⟩ | ⟨listed', -⟩
        · exact nameVar
        · exact absurd listed' (not_capability_of_marker listed)
      have nameRead : canonR locatedRepBlock name = name := by
        rw [canonR, canonP_variable nameVar]
        rfl
      rw [canonR_triple notRestrict parentVar hereVar nameObject, nameRead] at read
      simp only [Pattern.apply.injEq, List.cons.injEq, and_true] at read
      obtain ⟨rfl, rfl, rfl, rfl⟩ := read
      exact ⟨_, rfl, .refl _, fun _ => rfl⟩
  | @capability label' place name continuation listed =>
      have notCap' : label' ≠ "LCap" := by rintro rfl; simp [capabilities] at listed
      have notRestrict : label' ≠ "LNu" := by rintro rfl; simp [capabilities] at listed
      obtain ⟨placeVar, nameVar, continuationObject, facts⟩ := triple_facts notCap' typed object
      have continuationTyped : HasType locatedCalc free bound continuation procType := by
        rcases facts with ⟨listed', -⟩ | ⟨-, continuationTyped⟩
        · exact absurd listed' (not_marker_of_capability listed)
        · exact continuationTyped
      rw [canonR_triple notRestrict placeVar nameVar continuationObject] at read
      simp only [Pattern.apply.injEq, List.cons.injEq, and_true] at read
      obtain ⟨rfl, rfl, rfl, rfl⟩ := read
      exact ⟨continuation, rfl,
        SortedEquiv.toEquationEquiv (canonR_sound (block := locatedRepBlock) context continuationTyped).2,
        fun listed' => absurd listed' (not_marker_of_capability listed)⟩
  | replication => exact absurd plain (not_plain_rep _)
  | @cap place message continuation =>
      obtain ⟨shown, shownIs, -⟩ :=
        (canonR_long (label := "LCap") (arguments := [place, message, continuation]) (by simp)).2
      rw [shownIs] at read
      simp only [Pattern.apply.injEq] at read
      exact absurd read.1.symm notCap
  | @input label' place binder body _ =>
      obtain ⟨shown, shownIs, shownLength⟩ :=
        (canonR_long (label := label') (arguments := [place, .lambda binder body]) (by simp)).2
      rw [shownIs] at read
      simp only [Pattern.apply.injEq] at read
      rw [read.2] at shownLength
      simp at shownLength
  | @output label' place message _ =>
      obtain ⟨shown, shownIs, shownLength⟩ :=
        (canonR_long (label := label') (arguments := [place, message]) (by simp)).2
      rw [shownIs] at read
      simp only [Pattern.apply.injEq] at read
      rw [read.2] at shownLength
      simp at shownLength

/-- **Components read canonically as the parts of a marker redex are the parts of a marker redex**, leaving what it
leaves up to the laws of the located calculus. -/
theorem redex_of_canonR_parts {bound : List TypeExpr} (context : BaseContext free bound) {count : Nat}
    {chosen : List Pattern} (kinds : ∀ component ∈ chosen, ComponentKind count component)
    (plain : ∀ component ∈ chosen, Plain component)
    (members : Members locatedCalc locatedBlock free bound chosen)
    (objects : ∀ component ∈ chosen, isObjectPattern component = true)
    {redex : LocRedex} (read : chosen.map (canonR locatedRepBlock) = redex.parts) :
    ∃ redex' : LocRedex, redex'.parts = chosen ∧
      List.Forall₂ (EquationEquiv (engineBasePremises RelationEnv.empty) locatedCalc) redex'.result redex.result := by
  have readOf : ∀ component ∈ chosen, ∀ {label : String} {first second third : Pattern}, label ≠ "LCap" →
      canonR locatedRepBlock component = .apply label [first, second, third] →
      ∃ continuation, component = .apply label [first, second, continuation] ∧
        EquationEquiv (engineBasePremises RelationEnv.empty) locatedCalc continuation third ∧
        (label ∈ markers → continuation = third) := fun component member _ _ _ _ notCap shown =>
    canonR_triple_inversion context (kinds component member) (plain component member) (members component member)
      (objects component member) notCap shown
  cases redex with
  | move entering parent mover target moverName targetName continuation =>
      obtain ⟨first, second, third, rfl, firstRead, secondRead, thirdRead⟩ :
          ∃ first second third, chosen = [first, second, third] ∧
            canonR locatedRepBlock first = .apply "LAmb" [LocRedex.before entering parent target, mover, moverName] ∧
            canonR locatedRepBlock second = .apply (LocRedex.capability entering) [mover, targetName, continuation] ∧
            canonR locatedRepBlock third = .apply "LAmb" [parent, target, targetName] := by
        rcases chosen with _ | ⟨first, _ | ⟨second, _ | ⟨third, _ | ⟨fourth, tail⟩⟩⟩⟩ <;>
          simp [LocRedex.parts] at read
        exact ⟨first, second, third, rfl, read⟩
      obtain ⟨_, rfl, -, firstSame⟩ := readOf first (by simp) (by decide) firstRead
      obtain ⟨continuation', rfl, equivalent, -⟩ :=
        readOf second (by simp) (by cases entering <;> simp [LocRedex.capability]) secondRead
      obtain ⟨_, rfl, -, thirdSame⟩ := readOf third (by simp) (by decide) thirdRead
      obtain rfl := firstSame (by simp [markers])
      obtain rfl := thirdSame (by simp [markers])
      exact ⟨.move entering parent mover target _ _ continuation', rfl,
        .cons (.refl _) (.cons equivalent (.cons (.refl _) .nil))⟩
  | «open» place location name continuation =>
      obtain ⟨first, second, rfl, firstRead, secondRead⟩ :
          ∃ first second, chosen = [first, second] ∧
            canonR locatedRepBlock first = .apply "LOpen" [place, name, continuation] ∧
            canonR locatedRepBlock second = .apply "LAmb" [place, location, name] := by
        rcases chosen with _ | ⟨first, _ | ⟨second, _ | ⟨third, tail⟩⟩⟩ <;> simp [LocRedex.parts] at read
        exact ⟨first, second, rfl, read⟩
      obtain ⟨continuation', rfl, equivalent, -⟩ := readOf first (by simp) (by decide) firstRead
      obtain ⟨_, rfl, -, secondSame⟩ := readOf second (by simp) (by decide) secondRead
      obtain rfl := secondSame (by simp [markers])
      exact ⟨.open _ _ _ continuation', rfl, .cons equivalent (.cons (.refl _) .nil)⟩

/-! ## Reflecting a reaction of the canonical block -/

/-- **A reaction of the canonical block of a plain well-located block is a reaction of the block's own components**,
leaving what the canonical reaction leaves up to the laws of the located calculus. -/
theorem reflect_canonical_redex (names : NameContext free) {isLoc : Pattern → Prop} {place : Pattern} {form : Prenex}
    (well : WellLocated isLoc place form)
    (members : Members locatedCalc locatedBlock free (List.replicate form.count nameType ++ [nameType])
      form.components)
    (objects : ∀ component ∈ form.components, isObjectPattern component = true)
    (plain : ∀ component ∈ form.components, Plain component)
    {redex : LocRedex} {rest : List Pattern}
    (split : (canonP locatedRepBlock (Prenex.toPattern locatedBlock form)).components.Perm (redex.parts ++ rest)) :
    ∃ (redex' : LocRedex) (rest' : List Pattern), form.components.Perm (redex'.parts ++ rest') ∧
      EquationEquiv (engineBasePremises RelationEnv.empty) locatedCalc
        (Prenex.restricts locatedBlock form.count (.collection .hashBag (redex'.result ++ rest') none))
        (Prenex.restricts locatedBlock (canonP locatedRepBlock (Prenex.toPattern locatedBlock form)).count
          (.collection .hashBag (redex.result ++ rest) none)) := by
  classical
  have context : BaseContext free [nameType] := names_base names 1
  have frame : BaseContext free (List.replicate form.count nameType ++ [nameType]) :=
    context.replicate form.count "Name"
  have long : ∀ component ∈ form.components, ∃ label arguments, component = .apply label arguments ∧
      2 ≤ arguments.length := fun component member =>
    long_of_kind (well.kinds component member) (plain component member)
  rw [canonP_toPattern_long members objects long] at split ⊢
  -- the block's components read canonically
  have shownMembers : Members locatedCalc locatedBlock free (List.replicate form.count nameType ++ [nameType])
      (form.components.map (canonR locatedRepBlock)) := by
    intro shown member
    obtain ⟨component, inForm, rfl⟩ := List.mem_map.mp member
    exact (canonR_sound (block := locatedRepBlock) frame (members component inForm)).1
  have shownObjects : ∀ shown ∈ form.components.map (canonR locatedRepBlock), isObjectPattern shown = true := by
    intro shown member
    obtain ⟨component, inForm, rfl⟩ := List.mem_map.mp member
    exact isObject_canonR (objects component inForm)
  have shownLong : ∀ shown ∈ form.components.map (canonR locatedRepBlock), ∃ label arguments,
      shown = .apply label arguments ∧ 2 ≤ arguments.length := by
    intro shown member
    obtain ⟨component, inForm, rfl⟩ := List.mem_map.mp member
    obtain ⟨label, arguments, rfl, two⟩ := long component inForm
    obtain ⟨read, readIs, readLength⟩ := (canonR_long two).2
    exact ⟨label, read, readIs, by omega⟩
  have shownCanonical : ∀ shown ∈ form.components.map (canonR locatedRepBlock),
      canonP locatedRepBlock shown = Prenex.atom shown := by
    intro shown member
    obtain ⟨label, arguments, isApply, two⟩ := shownLong shown member
    obtain ⟨component, inForm, rfl⟩ := List.mem_map.mp member
    have again := (canonR_long (label := label) two).1
    rw [← isApply, canonR_canonR (block := locatedRepBlock) frame (members component inForm)
      (objects component inForm)] at again
    exact again
  have notServer : ∀ shown ∈ form.components.map (canonR locatedRepBlock), ∀ argument,
      shown ≠ .apply locatedRepBlock.replicate [argument] := by
    intro shown member argument same
    obtain ⟨label, arguments, rfl, two⟩ := shownLong shown member
    simp only [Pattern.apply.injEq] at same
    rw [same.2] at two
    simp at two
  have partsPlain : ∀ part ∈ markerReactions.parts redex, isReplicated locatedRepBlock part = false := by
    intro part member
    change part ∈ redex.parts at member
    cases redex <;> simp only [LocRedex.parts, List.mem_cons, List.not_mem_nil, or_false] at member <;>
      rcases member with rfl | rfl | rfl <;> rfl
  -- the reaction of the canonical block is one of the components read canonically
  obtain ⟨copies, copiesFrom, target, stepped, targetEquivalent⟩ := replication_reflection markerReactions context
    shownMembers shownObjects shownCanonical (fun shown member argument same => absurd same
      (notServer shown member argument)) (UnfoldsWithin.refl 0 _) split partsPlain
  obtain rfl : copies = [] := by
    cases copies with
    | nil => rfl
    | cons copy _ => exact absurd rfl (notServer _ (copiesFrom copy List.mem_cons_self) copy)
  rw [List.append_nil] at stepped
  obtain ⟨found, restFound, shownPerm, rfl⟩ := MarkerStep.of_restricts shownLong stepped
  -- the components read as its parts
  obtain ⟨chosen, restRaw, componentsPerm, chosenRead⟩ := exists_perm_map (canonR locatedRepBlock)
    ((List.sublist_append_left found.parts restFound).subperm.trans shownPerm.symm.subperm)
  have chosenIn : ∀ component ∈ chosen, component ∈ form.components := fun component member =>
    componentsPerm.symm.subset (List.mem_append_left _ member)
  have restIn : ∀ component ∈ restRaw, component ∈ form.components := fun component member =>
    componentsPerm.symm.subset (List.mem_append_right _ member)
  obtain ⟨lifted, liftedParts, resultsRelated⟩ := redex_of_canonR_parts frame (count := form.count)
    (fun component member => well.kinds component (chosenIn component member))
    (fun component member => plain component (chosenIn component member))
    (fun component member => members component (chosenIn component member))
    (fun component member => objects component (chosenIn component member)) chosenRead
  refine ⟨lifted, restRaw, by rw [liftedParts]; exact componentsPerm, ?_⟩
  -- what the reactions leave
  have restPerm : (restRaw.map (canonR locatedRepBlock)).Perm restFound := by
    have mapped := componentsPerm.map (canonR locatedRepBlock)
    rw [List.map_append, chosenRead] at mapped
    exact (List.perm_append_left_iff _).mp (mapped.symm.trans shownPerm)
  have restRelated : List.Forall₂ (EquationEquiv (engineBasePremises RelationEnv.empty) locatedCalc) restRaw
      (restRaw.map (canonR locatedRepBlock)) := by
    rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun component member => SortedEquiv.toEquationEquiv
      (canonR_sound (block := locatedRepBlock) frame (members component (restIn component member))).2
  have resultsSame := collection_equation (language := locatedCalc) (List.rel_append resultsRelated restRelated) []
  simp only [List.nil_append] at resultsSame
  have foundMembers : Members locatedCalc locatedBlock free (List.replicate form.count nameType ++ [nameType])
      (found.result ++ restRaw.map (canonR locatedRepBlock)) := by
    refine (LocRedex.result_members found fun part member => shownMembers part
      (shownPerm.symm.subset (List.mem_append_left _ member))).append fun shown member => ?_
    obtain ⟨component, inRest, rfl⟩ := List.mem_map.mp member
    exact (canonR_sound (block := locatedRepBlock) frame (members component (restIn component inRest))).1
  have permuted := SortedEquiv.toEquationEquiv
    (bag_perm_equivalent (block := locatedRepBlock) foundMembers (List.Perm.append_left found.result restPerm))
  exact Relation.EqvGen.trans _ _ _ (restricts_equation (block := locatedBlock) form.count resultsSame)
    (Relation.EqvGen.trans _ _ _ (restricts_equation (block := locatedBlock) form.count permuted) targetEquivalent)

end Mettapedia.Languages.ProcessCalculi.Ambient.Steps

#print axioms Mettapedia.Languages.ProcessCalculi.Ambient.Steps.canonP_unreplicated
#print axioms Mettapedia.Languages.ProcessCalculi.Ambient.Steps.reflect_canonical_redex
