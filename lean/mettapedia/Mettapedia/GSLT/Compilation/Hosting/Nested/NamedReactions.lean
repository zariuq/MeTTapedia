module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.HeatedBlocks
public import Mettapedia.GSLT.Compilation.Hosting.Nested.WorldReadback
public import Mettapedia.Languages.ProcessCalculi.Ambient.ReadReflection

/-!
# A source step read at a heated state's named block

A step of a process with the key of a heated sound state is a reaction of the state's named block
(`named_reaction`). The process and the state's read-back have one root canonical block
(`Decoding.rootForm_same`), and the located read-back is equivalent to the named block
(`located_readback_equation`), so the root canonical block is the named block's canonical block. That block has no
replicated component, so the block is its only unfolding and the step's reaction (`Steps.root_reaction`) is a
reaction of it; a reaction of the canonical block of a plain well-located block is a reaction of the block's own
components (`Steps.reflect_canonical_redex`). The reacted named block reads back as the step's contractum.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (EquationEquiv)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType isObjectPattern)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex ProcEquiv Members UnfoldsWithin ReplicationBlock BlockSignature canonP
  isReplicated decompose rename size body_typed restricts_typed isObject_toPattern isObject_decomposeList rename_id
  BaseContext)
open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (AmbNuRawStep ambientBlock ambient_objectChain)
open Mettapedia.Languages.ProcessCalculi.Ambient.Located (locatedCalc locatedBlock locatedRepBlock locatedLanguage)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (nameType procType located located_object encode_typed)
open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (WellLocated canonA canonA_eq_iff rootForm rootForm_same
  rootForm_facts root_locVariables names_base decodeForm decode_canonForm rename_succ_comp)
open Mettapedia.Languages.ProcessCalculi.Ambient.Steps (LocRedex root_reaction reflect_canonical_redex
  canonP_unreplicated canonP_eq_of_equation reacted_reads reactList unlift_equivalent)

/-- **A block with no replicated component is its only unfolding.** -/
theorem _root_.Mettapedia.GSLT.LanguageDef.RestrictionBlocks.UnfoldsWithin.eq_of_unreplicated
    {block : ReplicationBlock} {depth : Nat} {form unfolded : Prenex}
    (unfolds : UnfoldsWithin block depth form unfolded)
    (unreplicated : ∀ component ∈ form.components, isReplicated block component = false) : unfolded = form := by
  cases unfolds with
  | refl => rfl
  | step member _ =>
      have replicated := unreplicated _ member
      simp [isReplicated] at replicated

/-- **A step of a process with the key of a heated sound state is a reaction of the state's named block**: a redex
among its components, the others beside it, whose reacted block reads back, lifted past the root, as the step's
contractum. -/
theorem named_reaction {publicNames : Finset String} {a : Pattern} {σ : State} (sound : Sound publicNames σ)
    (heated : Heated σ) {names : List String} (shown : canonA (readback names σ.1) = a) {placed : Placed}
    (placement : Placement names σ.1 placed) {source target : Pattern}
    (typed : HasType ambientCoreCalc nameContext [] source procType) (object : isObjectPattern source = true)
    (key : canonA source = a) (step : AmbNuRawStep source target) :
    ∃ (redex : LocRedex) (rest : List Pattern), (namedBlock names placed).components.Perm (redex.parts ++ rest) ∧
      ∀ {owned : Nat} {group : List Pattern}, decompose locatedBlock redex.continuationOf = ⟨owned, group⟩ →
        ∃ least, ∀ fuel, least ≤ fuel → ProcEquiv ambientCoreCalc ambientBlock nameContext [nameType]
          (Prenex.toPattern ambientBlock (decodeForm fuel (.bvar 0)
            ⟨(namedBlock names placed).count + owned,
              (reactList redex.capabilityPart redex.markerPart redex.movedPart
                (namedBlock names placed).components).map (liftBVars 0 owned) ++ group⟩))
          (rename Nat.succ target) := by
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  obtain ⟨⟨-, well, members, objects⟩, plain, -⟩ := namedBlock_reads sound heated placement
  -- the source and the read-back have one root canonical block, the named block's
  have readFacts := readback_facts names sound.typed sound.named
  have equivalent : ProcEquiv ambientCoreCalc ambientBlock nameContext [] source (readback names σ.1) :=
    (canonA_eq_iff nameContext_names typed object readFacts.1 readFacts.2).mp (key.trans shown.symm)
  have sameRoot : rootForm source = rootForm (readback names σ.1) :=
    rootForm_same nameContext_names typed object readFacts.1 readFacts.2
      (ambient_objectChain (names_base nameContext_names 0) equivalent object readFacts.2)
  have hereTyped : HasType locatedCalc nameContext (List.replicate 1 nameType) (.bvar 0) nameType := .bvar rfl
  have locatedTyped : HasType locatedCalc nameContext [nameType] (located (readback names σ.1)) procType :=
    encode_typed nameContext_names (size _ + 1) (Nat.lt_succ_self _) (count := 0) (count' := 1)
      (fun _ below => absurd below (Nat.not_lt_zero _)) hereTyped rfl readFacts.1 readFacts.2
  have blockTyped : HasType locatedCalc nameContext [nameType]
      (Prenex.toPattern locatedBlock (namedBlock names placed)) procType :=
    restricts_typed (namedBlock names placed).count (body_typed members)
  have rootIs : rootForm (readback names σ.1) =
      canonP locatedRepBlock (Prenex.toPattern locatedBlock (namedBlock names placed)) :=
    canonP_eq_of_equation locatedTyped blockTyped (located_object readFacts.2) (isObject_toPattern objects)
      (located_readback_equation placement sound.typed sound.named)
  -- the step is a reaction of the canonical block, its only unfolding
  obtain ⟨unfolded, unfolds, redex, rest, split, -, -, -, reached, reachedTyped, reachedObject, reaches, facts⟩ :=
    root_reaction nameContext_names (names_base nameContext_names 1) step typed object
  rw [sameRoot, rootIs] at unfolds
  obtain rfl := unfolds.eq_of_unreplicated (canonP_unreplicated well members objects plain)
  -- and a reaction of the named block's own components
  obtain ⟨redex', rest', split', reflected⟩ := reflect_canonical_redex nameContext_names well members objects plain split
  refine ⟨redex', rest', split', fun {owned group} decomposed => ?_⟩
  exact reacted_reads nameContext_names well members objects split' decomposed reachedTyped reachedObject
    (Relation.EqvGen.trans _ _ _ reflected reaches) facts

/-! ## The contractum shown -/

/-- **The named block of a sound placement is a typed object** of the located calculus. -/
theorem namedBlock_facts {publicNames : Finset String} {σ : State} (sound : Sound publicNames σ)
    {names : List String} {placed : Placed} (placement : Placement names σ.1 placed) :
    HasType locatedCalc nameContext [nameType] (Prenex.toPattern locatedBlock (namedBlock names placed)) procType ∧
      isObjectPattern (Prenex.toPattern locatedBlock (namedBlock names placed)) = true := by
  have readFacts := readback_facts names sound.typed sound.named
  have hereTyped : HasType locatedCalc nameContext (List.replicate 1 nameType) (.bvar 0) nameType := .bvar rfl
  have locatedTyped : HasType locatedCalc nameContext [nameType] (located (readback names σ.1)) procType :=
    encode_typed nameContext_names (size _ + 1) (Nat.lt_succ_self _) (count := 0) (count' := 1)
      (fun _ below => absurd below (Nat.not_lt_zero _)) hereTyped rfl readFacts.1 readFacts.2
  refine ⟨(located_readback placement sound.typed sound.named).typed_iff.mp locatedTyped,
    isObject_toPattern fun component member => ?_⟩
  have rootFacts := rootLocated_facts placed (by rw [placement.places]; exact sound.typed)
    (by rw [placement.places]; exact sound.named)
  have closedObjects : ((rootLocated placed).map
      (closeNamesAt 0 (placed.location :: (names ++ placed.labels)))).all isObjectPattern = true := by
    rw [List.all_eq_true]
    intro closed inClosed
    obtain ⟨atom, atomMember, rfl⟩ := List.mem_map.mp inClosed
    rw [isObject_closeNamesAt]
    exact (rootFacts atom atomMember).2.1
  rw [isObject_decomposeList (block := locatedBlock), List.all_eq_true] at closedObjects
  exact closedObjects component (by simpa only [namedBlock, blockOf, Prenex.restrictOuter] using member)

/-- **A block reading as a step's contractum shows the contractum at a sound state** whose named block it is
equivalent to in the located calculus: the block, the named block and the located read-back have one canonical block,
which reads back as both the contractum and the state's read-back. -/
theorem shows_contractum {publicNames : Finset String} {σ : State} (sound : Sound publicNames σ)
    {names : List String} {placed : Placed} (placement : Placement names σ.1 placed)
    {form : Prenex} (well : WellLocated (· = Pattern.bvar 0) (.bvar 0) form)
    (members : Members locatedCalc locatedBlock nameContext (List.replicate form.count nameType ++ [nameType])
      form.components)
    (objects : ∀ component ∈ form.components, isObjectPattern component = true)
    {target : Pattern} (typed : HasType ambientCoreCalc nameContext [] target procType)
    (object : isObjectPattern target = true)
    (reads : ∃ least, ∀ fuel, least ≤ fuel → ProcEquiv ambientCoreCalc ambientBlock nameContext [nameType]
      (Prenex.toPattern ambientBlock (decodeForm fuel (.bvar 0) form)) (rename Nat.succ target))
    (equivalent : ProcEquiv locatedCalc locatedBlock nameContext [nameType] (Prenex.toPattern locatedBlock form)
      (Prenex.toPattern locatedBlock (namedBlock names placed))) :
    canonA (readback names σ.1) = canonA target := by
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  have readFacts := readback_facts names sound.typed sound.named
  have hereTyped : HasType locatedCalc nameContext (List.replicate 1 nameType) (.bvar 0) nameType := .bvar rfl
  have locatedTyped : HasType locatedCalc nameContext [nameType] (located (readback names σ.1)) procType :=
    encode_typed nameContext_names (size _ + 1) (Nat.lt_succ_self _) (count := 0) (count' := 1)
      (fun _ below => absurd below (Nat.not_lt_zero _)) hereTyped rfl readFacts.1 readFacts.2
  obtain ⟨namedTyped, namedObject⟩ := namedBlock_facts sound placement
  have formTyped : HasType locatedCalc nameContext [nameType] (Prenex.toPattern locatedBlock form) procType :=
    restricts_typed form.count (body_typed members)
  -- one canonical block
  have canonIs : canonP locatedRepBlock (Prenex.toPattern locatedBlock form) = rootForm (readback names σ.1) :=
    (canonP_eq_of_equation formTyped namedTyped (isObject_toPattern objects) namedObject
      equivalent.toEquationEquiv).trans
      (canonP_eq_of_equation locatedTyped namedTyped (located_object readFacts.2) namedObject
        (located_readback_equation placement sound.typed sound.named)).symm
  -- read back as both
  obtain ⟨-, -, canonLeast, canonReads⟩ := decode_canonForm form well root_locVariables
    (names_base nameContext_names 1 : BaseContext nameContext [nameType]) members objects
  obtain ⟨-, -, rootLeast, rootReads⟩ := rootForm_facts nameContext_names readFacts.1 readFacts.2
  obtain ⟨formLeast, formReads⟩ := reads
  have canonRead := canonReads (max canonLeast (max rootLeast formLeast)) (le_max_left _ _)
  rw [canonIs] at canonRead
  have chain : ProcEquiv ambientCoreCalc ambientBlock nameContext [nameType] (rename Nat.succ (readback names σ.1))
      (rename Nat.succ target) :=
    .trans _ _ _ (.symm _ _ (rootReads _ (le_trans (le_max_left _ _) (le_max_right _ _))))
      (.trans _ _ _ canonRead (formReads _ (le_trans (le_max_right _ _) (le_max_right _ _))))
  have liftIs : ∀ pattern : Pattern, rename Nat.succ pattern = liftBVars 0 1 pattern := fun pattern => by
    simpa [rename_id] using rename_succ_comp id pattern
  rw [liftIs, liftIs] at chain
  exact (canonA_eq_iff nameContext_names readFacts.1 readFacts.2 typed object).mpr
    (unlift_equivalent readFacts.1 typed chain)

end Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients
