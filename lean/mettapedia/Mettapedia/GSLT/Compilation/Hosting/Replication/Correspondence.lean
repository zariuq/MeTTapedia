module

public import Mettapedia.GSLT.Compilation.Hosting.Replication.Placement
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting

/-!
# Replication as read occurrences: the weak correspondence

The named π-calculus with replication, read through its presentation (`Restriction.source`), and the store of
`Ledger` under π's rules with replicated communication (`target`) correspond weakly (`correspondence`). Heating is
silent, its potential the unheated structure of the atoms; communication and replicated communication are observed; a
state shows the process it reads back modulo π's static theory.

* **Heating to guards** (`heat_all`): splitting, clearing and issuing reach a state whose atoms are all guards: inputs,
  outputs and replicated inputs. A replicated input has no unheated structure, and no firing unfolds it.
* **A reduction of guards** (`cold_reduction`). The block of a store read back is its atoms, closed, under one
  restriction per issued name (`decompose_heated`). A communication of a presentation of its canonical form is a
  communication of two of its guards beside copies of the inputs of its replicated inputs (`reflect_presented`). The
  input is an input atom, or a copy of the input of a replicated atom, which stays. The other copies are absorbed by
  the replicated atoms they copy (`absorb_copies`): copies cost nothing.
* **A source step from guards is one firing** (`communicate_of_cold`): a communication of an input atom and an output
  atom, or a replicated communication that reads a replicated atom and takes an output atom.
* **Every process whose free names are public is hosted** (`initial_related`), replicated inputs included.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Replication

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence SilentStep)
open Mettapedia.Languages.ProcessCalculi.PiCalculus (Process Name Congruent parList nuList nuList_congruent
  parList_perm mem_freeNames_parList)
open Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance (piToPattern piCalc)
open Mettapedia.Languages.ProcessCalculi.PiCalculus.Blocks (piBlock piRepBlock)
open Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexForm (piToPattern_parList isGuard rawStep_guards
  reflect_presented)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Substitution (closeFVar)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex decompose decompose_bag decompose_restricts decompose_sound
  SortedEquiv isObject_toPattern canonR replicationPresentations)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiPrenexForms (canon presentations canonical typed_of_domain
  domain_of_typed names_context)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiPartners (processes Reduces reduces_canonical rawSuccessors_sound
  process_of_raw reduces_process equivalent_of_canon_eq)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiNamed (translation_process named_reduces reduces_source
  equivalent_of_equation parList_absorb)
open Mettapedia.GSLT.Compilation.Hosting.Ledger (Occ Fir rule freshCopy absent_of_freshCopy)
open Mettapedia.GSLT.Compilation.Hosting.Restriction (State hidden readback readback_after key key_eq_of_congruent
  Shows shows_unique source heat potential Heating heating_silent closeNamesAt_piParList piToPattern_nuList
  decompose_restricts_piParList decompose_piParList used_of_free instantiate_closed_input nuList_filter
  communication communication_writes initial)

/-! ## Guards, closed -/

/-- **A guard atom, closed**: an input, a replicated input or an output on its channel, closed. -/
theorem closed_guard_cases (names : List Name) {S : Process} (guard : heat S = 0) :
    (∃ x y R, S = .input x y R ∧ closeNamesAt 0 names (piToPattern S) =
      .apply "PiInp" [closeNamesAt 0 names (.fvar x),
        .lambda none (closeNamesAt 1 names (closeFVar 0 y (piToPattern R)))]) ∨
    (∃ x y R, S = .replicate x y R ∧ closeNamesAt 0 names (piToPattern S) =
      .apply "PiRep" [.apply "PiInp" [closeNamesAt 0 names (.fvar x),
        .lambda none (closeNamesAt 1 names (closeFVar 0 y (piToPattern R)))]]) ∨
    ∃ x z, S = .output x z ∧ closeNamesAt 0 names (piToPattern S) =
      .apply "PiOut" [closeNamesAt 0 names (.fvar x), closeNamesAt 0 names (.fvar z)] := by
  cases S with
  | input x y R =>
      refine .inl ⟨x, y, R, rfl, ?_⟩
      simp only [piToPattern, closeNamesAt_apply, List.map_cons, List.map_nil, closeNamesAt_lambda, Nat.zero_add]
  | replicate x y R =>
      refine .inr (.inl ⟨x, y, R, rfl, ?_⟩)
      simp only [piToPattern, closeNamesAt_apply, List.map_cons, List.map_nil, closeNamesAt_lambda, Nat.zero_add]
  | output x z =>
      refine .inr (.inr ⟨x, z, rfl, ?_⟩)
      simp only [piToPattern, closeNamesAt_apply, List.map_cons, List.map_nil]
  | nil | par | nu => simp [heat] at guard

theorem isGuard_closed (names : List Name) {S : Process} (guard : heat S = 0) :
    isGuard (closeNamesAt 0 names (piToPattern S)) = true := by
  rcases closed_guard_cases names guard with ⟨x, y, R, -, same⟩ | ⟨x, y, R, -, same⟩ | ⟨x, z, -, same⟩ <;>
    rw [same] <;> simp [isGuard]

/-- A guard, closed, is its own block; so is a replicated input. -/
theorem closed_guard_atomic (depth : ℕ) (names : List Name) {P : Process} (guard : heat P = 0) :
    decompose piBlock (closeNamesAt depth names (piToPattern P)) =
      Prenex.atom (closeNamesAt depth names (piToPattern P)) := by
  cases P with
  | input x y R =>
      simp only [piToPattern, closeNamesAt_apply, List.map_cons, List.map_nil, closeNamesAt_lambda]
      simp [decompose]
  | output x z =>
      simp only [piToPattern, closeNamesAt_apply, List.map_cons, List.map_nil]
      simp [decompose]
  | replicate x y R =>
      simp only [piToPattern, closeNamesAt_apply, List.map_cons, List.map_nil, closeNamesAt_lambda]
      simp [decompose]
  | nil | par | nu => simp [heat] at guard

/-- **The block of a heated store**: when the atoms are guards, replicated inputs included, and every name is free in
one of them, the atoms, closed, are the components, under one restriction per name. -/
theorem decompose_heated {names : List Name} (nodup : names.Nodup) {atoms : List Process}
    (guards : ∀ P ∈ atoms, heat P = 0) (free : ∀ n ∈ names, ∃ P ∈ atoms, n ∈ P.freeNames) :
    decompose piBlock (piToPattern (nuList names (parList atoms))) =
      ⟨names.length, atoms.map fun P => closeNamesAt 0 names (piToPattern P)⟩ := by
  simp only [piToPattern_nuList, piToPattern_parList, closeNamesAt_piParList, List.map_map, Function.comp_def]
  refine decompose_restricts_piParList (fun component member => ?_) names.length (used_of_free nodup free)
  obtain ⟨P, inAtoms, rfl⟩ := List.mem_map.mp member
  exact closed_guard_atomic 0 names (guards P inAtoms)

/-- **The copies of a block's replicated inputs are inputs of replicated atoms**, closed. -/
theorem copies_of_servers (L : List Name) {atoms : List Process} (coldAtoms : ∀ S ∈ atoms, heat S = 0) :
    ∀ {copies : List Pattern},
      (∀ copy ∈ copies, Pattern.apply "PiRep" [copy] ∈ atoms.map fun S => closeNamesAt 0 L (piToPattern S)) →
      ∃ copyAtoms : List Process, copies = copyAtoms.map (fun S => closeNamesAt 0 L (piToPattern S)) ∧
        ∀ S ∈ copyAtoms, ∃ x y R, S = .input x y R ∧ Process.replicate x y R ∈ atoms
  | [], _ => ⟨[], rfl, fun _ member => absurd member List.not_mem_nil⟩
  | copy :: copies, inside => by
      obtain ⟨rest, restIs, restServers⟩ :=
        copies_of_servers L coldAtoms fun c member => inside c (List.mem_cons_of_mem _ member)
      obtain ⟨S, inAtoms, same⟩ := List.mem_map.mp (inside copy List.mem_cons_self)
      rcases closed_guard_cases L (coldAtoms S inAtoms) with ⟨x, y, R, -, shape⟩ | ⟨x, y, R, isServer, shape⟩ |
          ⟨x, z, -, shape⟩
      · rw [shape] at same
        simp at same
      · rw [shape] at same
        have copyIs : copy = closeNamesAt 0 L (piToPattern (.input x y R)) := by
          simp only [Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
          rw [← same]
          simp only [piToPattern, closeNamesAt_apply, List.map_cons, List.map_nil, closeNamesAt_lambda, Nat.zero_add]
        refine ⟨.input x y R :: rest, by rw [restIs, copyIs, List.map_cons], fun T member => ?_⟩
        rcases List.mem_cons.mp member with rfl | later
        · refine ⟨x, y, R, rfl, ?_⟩
          rw [← isServer]
          exact inAtoms
        · exact restServers T later
      · rw [shape] at same
        simp at same

/-- **Copies of inputs beside the replicated inputs they copy are absorbed**: `R | rest` with `rest` the atoms left and
copies of their replicated inputs' inputs is `R` beside the atoms left. -/
theorem absorb_copies (C : Process) {left rest copies : List Process} (perm : rest.Perm (left ++ copies))
    (servers : ∀ S ∈ copies, ∃ x y R, S = .input x y R ∧ Process.replicate x y R ∈ left) :
    Congruent (parList (C :: rest)) (parList (C :: left)) :=
  (parList_perm (perm.cons C)).trans (parList_absorb (servers := C :: left) fun S member => by
    obtain ⟨x, y, R, rfl, inLeft⟩ := servers S member
    exact ⟨x, y, R, rfl, List.mem_cons_of_mem _ inLeft⟩)

/-! ## A reduction of guards -/

/-- **A reduction of a block of guards is one communication**: of an input atom and an output atom on one name, or of
a copy of a replicated atom's input and an output atom on its name, the replicated atom staying. The reduct is the
continuation beside the atoms left, up to π's static theory. -/
theorem cold_reduction {L : List Name} (nodupL : L.Nodup) {atoms : List Process}
    (coldAtoms : ∀ S ∈ atoms, heat S = 0) (freeL : ∀ n ∈ L, ∃ S ∈ atoms, n ∈ S.freeNames) {T : Pattern}
    (reduces : Reduces (piToPattern (nuList L (parList atoms))) T) :
    ∃ (x y z : Name) (R : Process) (left : List Process),
      (atoms.Perm (.input x y R :: .output x z :: left) ∨
        (Process.replicate x y R ∈ left ∧ atoms.Perm (.output x z :: left))) ∧
      key (nuList L (parList (R.substitute y z :: left))) = canon T := by
  classical
  have HIn := translation_process (nuList L (parList atoms))
  obtain ⟨shown', presented, next, member, nextStep, equivalentNext⟩ := reduces_canonical HIn reduces
  have raw := rawSuccessors_sound _ (Nat.lt_succ_self _) member
  have presentedR : shown' ∈ replicationPresentations piRepBlock 2
      (canonR piRepBlock (piToPattern (nuList L (parList atoms)))) := by
    have inPresentations := presented
    unfold canon presentations at inPresentations
    rw [ite_eq_left HIn] at inPresentations
    exact inPresentations
  have typedH := (typed_of_domain HIn).1
  have objectH := (typed_of_domain HIn).2
  have formH := decompose_heated nodupL coldAtoms freeL
  have guardsH : ∀ c ∈ (decompose piBlock (piToPattern (nuList L (parList atoms)))).components,
      isGuard c = true := by
    rw [formH]
    intro c inComponents
    obtain ⟨S, inAtoms, rfl⟩ := List.mem_map.mp inComponents
    exact isGuard_closed L (coldAtoms S inAtoms)
  obtain ⟨copies, copiesIn, target', steppedT, equivalentT⟩ :=
    reflect_presented names_context typedH objectH guardsH presentedR raw
  rw [formH] at copiesIn steppedT
  obtain ⟨copyAtoms, rfl, copyServers⟩ := copies_of_servers L coldAtoms copiesIn
  rw [← List.map_append] at steppedT
  -- the block with the copies is the translation of the atoms beside the copies
  have coldAll : ∀ S ∈ atoms ++ copyAtoms, heat S = 0 := fun S inAll => by
    rcases List.mem_append.mp inAll with inAtoms | inCopies
    · exact coldAtoms S inAtoms
    · obtain ⟨x, y, R, rfl, -⟩ := copyServers S inCopies
      rfl
  have freeAll : ∀ n ∈ L, ∃ S ∈ atoms ++ copyAtoms, n ∈ S.freeNames := fun n inL => by
    obtain ⟨S, inAtoms, free⟩ := freeL n inL
    exact ⟨S, List.mem_append_left _ inAtoms, free⟩
  have formAll := decompose_heated nodupL coldAll freeAll
  have blockIn : processes (Prenex.toPattern piBlock
      (decompose piBlock (piToPattern (nuList L (parList (atoms ++ copyAtoms)))))) := by
    have typedAll := (typed_of_domain (translation_process (nuList L (parList (atoms ++ copyAtoms))))).1
    apply domain_of_typed ((SortedEquiv.typed_iff
      (decompose_sound (language := piCalc) (block := piBlock) typedAll).2).mp typedAll)
    rw [formAll]
    refine isObject_toPattern fun c inComponents => ?_
    obtain ⟨S, -, rfl⟩ := List.mem_map.mp inComponents
    rw [isObject_closeNamesAt]
    exact (typed_of_domain (translation_process S)).2
  rw [formAll] at blockIn
  have targetIn := process_of_raw blockIn steppedT
  have guardsAll : ∀ c ∈ (atoms ++ copyAtoms).map (fun S => closeNamesAt 0 L (piToPattern S)), isGuard c = true := by
    intro c inAll
    obtain ⟨S, inAll', rfl⟩ := List.mem_map.mp inAll
    exact isGuard_closed L (coldAll S inAll')
  -- the step of the presentation is a communication of two guards
  obtain ⟨first, firstInside, second, secondInside, channel, binder, body, datum, atFirst, atSecond, targetIs⟩ :=
    rawStep_guards L.length guardsAll steppedT
  have h₁ : first < (atoms ++ copyAtoms).length := by simpa using firstInside
  simp only [List.getElem_map] at atFirst
  obtain ⟨S₁, S₁Is⟩ : ∃ S₁, (atoms ++ copyAtoms)[first]'h₁ = S₁ := ⟨_, rfl⟩
  rw [S₁Is] at atFirst
  have S₁Member : S₁ ∈ atoms ++ copyAtoms := by
    rw [← S₁Is]
    exact List.getElem_mem h₁
  obtain ⟨x, y, R, rfl, parts₁⟩ : ∃ x y R, S₁ = .input x y R ∧ closeNamesAt 0 L (.fvar x) = channel ∧
      none = binder ∧ closeNamesAt 1 L (closeFVar 0 y (piToPattern R)) = body := by
    rcases closed_guard_cases L (coldAll S₁ S₁Member) with ⟨x, y, R, isInput, shape₁⟩ | ⟨x, y, R, -, shape₁⟩ |
        ⟨x, z, -, shape₁⟩
    · rw [shape₁] at atFirst
      exact ⟨x, y, R, isInput, by simpa using atFirst⟩
    · rw [shape₁] at atFirst
      simp at atFirst
    · rw [shape₁] at atFirst
      simp at atFirst
  obtain ⟨rfl, rfl, rfl⟩ := parts₁
  have h₂ : second < ((atoms ++ copyAtoms).eraseIdx first).length := by
    have inside := secondInside
    rwa [List.eraseIdx_map, List.length_map] at inside
  have secondEq := List.getElem_of_eq
    (List.eraseIdx_map (fun S => closeNamesAt 0 L (piToPattern S)) (atoms ++ copyAtoms) first) secondInside
  rw [secondEq] at atSecond
  simp only [List.getElem_map] at atSecond
  obtain ⟨S₂, S₂Is⟩ : ∃ S₂, ((atoms ++ copyAtoms).eraseIdx first)[second]'h₂ = S₂ := ⟨_, rfl⟩
  rw [S₂Is] at atSecond
  have S₂Rest : S₂ ∈ (atoms ++ copyAtoms).eraseIdx first := by
    rw [← S₂Is]
    exact List.getElem_mem h₂
  have S₂Member : S₂ ∈ atoms ++ copyAtoms := List.mem_of_mem_eraseIdx S₂Rest
  obtain ⟨z, rfl, rfl⟩ : ∃ z, S₂ = .output x z ∧ closeNamesAt 0 L (.fvar z) = datum := by
    rcases closed_guard_cases L (coldAll S₂ S₂Member) with ⟨x', y', R', -, shape₂⟩ | ⟨x', y', R', -, shape₂⟩ |
        ⟨x', z, isOutput, shape₂⟩
    · rw [shape₂] at atSecond
      simp at atSecond
    · rw [shape₂] at atSecond
      simp at atSecond
    · rw [shape₂] at atSecond
      have parts₂ : closeNamesAt 0 L (.fvar x') = closeNamesAt 0 L (.fvar x) ∧ closeNamesAt 0 L (.fvar z) = datum := by
        simpa using atSecond
      rw [closeNamesAt_fvar_injective 0 nodupL parts₂.1] at isOutput
      exact ⟨z, isOutput, parts₂.2⟩
  rw [List.eraseIdx_map, List.eraseIdx_map, instantiate_closed_input] at targetIs
  -- the reduct, read back
  have keyW : key (nuList L (parList (R.substitute y z :: ((atoms ++ copyAtoms).eraseIdx first).eraseIdx second))) =
      canon T := by
    have WIn := translation_process
      (nuList L (parList (R.substitute y z :: ((atoms ++ copyAtoms).eraseIdx first).eraseIdx second)))
    have sameForm : decompose piBlock target' = decompose piBlock (piToPattern
        (nuList L (parList (R.substitute y z :: ((atoms ++ copyAtoms).eraseIdx first).eraseIdx second)))) := by
      rw [targetIs, decompose_restricts, decompose_bag, piToPattern_nuList, decompose_restricts, piToPattern_parList,
        closeNamesAt_piParList, decompose_piParList]
      simp only [List.map_cons, List.map_map, Function.comp_def]
    have E₁ := (decompose_sound (language := piCalc) (block := piBlock) (typed_of_domain targetIn).1).2
    have E₂ := (decompose_sound (language := piCalc) (block := piBlock) (typed_of_domain WIn).1).2
    rw [sameForm] at E₁
    have equation := SortedEquiv.toEquationEquiv (Relation.EqvGen.trans _ _ _ E₁ (Relation.EqvGen.symm _ _ E₂))
    have nextIn := reduces_process HIn nextStep
    have TIn := reduces_process HIn reduces
    calc key (nuList L (parList (R.substitute y z :: ((atoms ++ copyAtoms).eraseIdx first).eraseIdx second)))
        = canon target' := (canonical.same targetIn (equivalent_of_equation targetIn WIn equation)).symm
      _ = canon next := canonical.same targetIn (equivalent_of_equation targetIn nextIn equivalentT)
      _ = canon T := (canonical.same TIn equivalentNext).symm
  have permAll :
      (Process.input x y R :: Process.output x z :: ((atoms ++ copyAtoms).eraseIdx first).eraseIdx second).Perm
        (atoms ++ copyAtoms) := by
    have one := List.getElem_cons_eraseIdx_perm h₁
    have two := List.getElem_cons_eraseIdx_perm h₂
    rw [S₁Is] at one
    rw [S₂Is] at two
    exact (two.cons _).trans one
  -- the output is an atom: the copies are inputs
  have outputAtom : Process.output x z ∈ atoms := by
    rcases List.mem_append.mp S₂Member with inAtoms | inCopies
    · exact inAtoms
    · obtain ⟨x', y', R', isInput, -⟩ := copyServers _ inCopies
      cases isInput
  by_cases inputAtom : Process.input x y R ∈ atoms
  · -- a communication of two atoms; the copies are absorbed by the replicated atoms left
    have outputLeft : Process.output x z ∈ atoms.erase (.input x y R) :=
      (List.mem_erase_of_ne (by simp)).mpr outputAtom
    have permAtoms : atoms.Perm (.input x y R :: .output x z :: (atoms.erase (.input x y R)).erase (.output x z)) :=
      (List.perm_cons_erase inputAtom).trans ((List.perm_cons_erase outputLeft).cons _)
    have restPerm : (((atoms ++ copyAtoms).eraseIdx first).eraseIdx second).Perm
        ((atoms.erase (.input x y R)).erase (.output x z) ++ copyAtoms) :=
      (List.perm_cons _).mp ((List.perm_cons _).mp (permAll.trans (permAtoms.append_right copyAtoms)))
    refine ⟨x, y, z, R, _, .inl permAtoms, ?_⟩
    rw [← keyW]
    refine key_eq_of_congruent (nuList_congruent L (absorb_copies _ restPerm fun S inCopies => ?_)).symm
    obtain ⟨x', y', R', rfl, server⟩ := copyServers S inCopies
    exact ⟨x', y', R', rfl, (List.mem_erase_of_ne (by simp)).mpr ((List.mem_erase_of_ne (by simp)).mpr server)⟩
  · -- a copy communicates; its replicated atom stays
    have inputCopy : Process.input x y R ∈ copyAtoms := by
      rcases List.mem_append.mp S₁Member with inAtoms | inCopies
      · exact absurd inAtoms inputAtom
      · exact inCopies
    obtain ⟨x', y', R', same, serverAtom⟩ := copyServers _ inputCopy
    cases same
    have permAtoms : atoms.Perm (.output x z :: atoms.erase (.output x z)) := List.perm_cons_erase outputAtom
    have serverLeft : Process.replicate x y R ∈ atoms.erase (.output x z) :=
      (List.mem_erase_of_ne (by simp)).mpr serverAtom
    have expand : (atoms ++ copyAtoms).Perm
        (.input x y R :: .output x z :: (atoms.erase (.output x z) ++ copyAtoms.erase (.input x y R))) :=
      ((List.perm_cons_erase inputCopy).append_left atoms).trans
        (List.perm_middle.trans ((permAtoms.append_right _).cons _))
    have restPerm : (((atoms ++ copyAtoms).eraseIdx first).eraseIdx second).Perm
        (atoms.erase (.output x z) ++ copyAtoms.erase (.input x y R)) :=
      (List.perm_cons _).mp ((List.perm_cons _).mp (permAll.trans expand))
    refine ⟨x, y, z, R, _, .inr ⟨serverLeft, permAtoms⟩, ?_⟩
    rw [← keyW]
    refine key_eq_of_congruent (nuList_congruent L (absorb_copies _ restPerm fun S inCopies => ?_)).symm
    obtain ⟨x'', y'', R'', rfl, server⟩ := copyServers S (List.mem_of_mem_erase inCopies)
    exact ⟨x'', y'', R'', rfl, (List.mem_erase_of_ne (by simp)).mpr server⟩

/-! ## Firings of occurrences -/

section Occurrences

variable {publicNames : Finset Name}

/-- **Admitting a firing of occurrences** at a sound state: it takes and reads present occurrences, takes none it
reads, makes absent ones, issues new names, and makes atoms that name nothing beyond what it takes, reads and
issues. -/
theorem admits_firing {σ : State} (sound : Sound publicNames σ) {take read produce : List Process}
    {taken readOcc made : List (Occ Process)} {fresh : List Name} (takenDistinct : taken.Nodup)
    (madeDistinct : made.Nodup) (takes : taken.map Prod.fst = take) (reads : readOcc.map Prod.fst = read)
    (outputs : made.map Prod.fst = produce) (takenIn : ∀ o ∈ taken, o ∈ σ.1.present)
    (readIn : ∀ o ∈ readOcc, o ∈ σ.1.present) (apart : ∀ o ∈ taken, o ∉ readOcc)
    (madeOut : ∀ o ∈ made, o ∉ σ.1.present) (nodup : fresh.Nodup) (unissued : ∀ n ∈ fresh, n ∉ σ.2)
    (writes : ∀ P ∈ produce, ∀ n ∈ P.freeNames,
      n ∈ fresh ∨ (∃ S ∈ take, n ∈ S.freeNames) ∨ ∃ S ∈ read, n ∈ S.freeNames)
    (repRule : RepRule publicNames (rule take read produce) fresh) :
    (store publicNames).Admits (s := σ) (⟨rule take read produce, [], ⟨taken, readOcc, made⟩⟩, fresh) :=
  Ledger.admits_occurrences sound.trivialEquations sound.issued takenDistinct madeDistinct takes reads outputs
    takenIn readIn (fun o inRead inTaken => apart o inTaken inRead) madeOut nodup unissued
    (fun P inProduce n named => (writes P inProduce n named.1).imp_right fun found => by
      rcases found with ⟨S, inTake, free⟩ | ⟨S, inRead, free⟩
      · exact ⟨S, List.mem_append_left _ inTake, free, named.2⟩
      · exact ⟨S, List.mem_append_right _ inRead, free, named.2⟩)
    repRule

/-- **A communication is admitted** at a sound state that holds its input atom and its output atom, its continuation
made at an absent copy. -/
theorem communication_admits {σ : State} (sound : Sound publicNames σ) {input output : Occ Process} {x y z : Name}
    {R : Process} {k : ℕ} (isInput : input.1 = .input x y R) (isOutput : output.1 = .output x z)
    (inputIn : input ∈ σ.1.present) (outputIn : output ∈ σ.1.present)
    (madeOut : (R.substitute y z, k) ∉ σ.1.present) :
    (store publicNames).Admits (s := σ) (communication input output x y z R k) := by
  have distinct : input ≠ output := fun same => by
    rw [same, isOutput] at isInput
    cases isInput
  exact admits_firing sound (take := [.input x y R, .output x z]) (read := []) (produce := [R.substitute y z])
    (taken := [input, output]) (readOcc := []) (made := [(R.substitute y z, k)]) (fresh := [])
    (List.nodup_cons.mpr ⟨by simpa using distinct, List.nodup_singleton _⟩) (List.nodup_singleton _)
    (by simp [isInput, isOutput]) rfl rfl (by simp [inputIn, outputIn]) (by simp) (by simp)
    (fun o inMade => by
      rw [List.mem_singleton] at inMade
      subst inMade
      exact madeOut)
    List.nodup_nil (by simp)
    (fun P inProduce n free => (communication_writes x y z R P inProduce n free).imp_right .inl)
    (Or.inl (Or.inl ⟨x, y, z, R, rfl, rfl⟩))

/-- **The replicated communication of a replicated atom and an output atom** on one name, its continuation made at
copy `k`: it reads the replicated atom and takes the output. -/
def replication (server output : Occ Process) (x y z : Name) (R : Process) (k : ℕ) : Fir Process × List Name :=
  (⟨replicated x y z R, [], ⟨[output], [server], [(R.substitute y z, k)]⟩⟩, [])

/-- The continuation names nothing beyond the output and the replicated input. -/
theorem replication_writes (x y z : Name) (R : Process) :
    ∀ S ∈ [R.substitute y z], ∀ n ∈ S.freeNames, n ∈ ([] : List Name) ∨
      (∃ S' ∈ [Process.output x z], n ∈ S'.freeNames) ∨ ∃ S' ∈ [Process.replicate x y R], n ∈ S'.freeNames := by
  intro S inProduce n free
  rw [List.mem_singleton] at inProduce
  subst inProduce
  have inside := Process.substitute_freeNames R y z free
  rw [Finset.mem_insert] at inside
  rcases inside with same | inside
  · exact Or.inr (Or.inl ⟨.output x z, by simp, by rw [same]; simp [Process.freeNames]⟩)
  · exact Or.inr (Or.inr ⟨.replicate x y R, by simp, by
      simp only [Process.freeNames, Finset.mem_insert]
      exact Or.inr inside⟩)

/-- **A replicated communication is admitted** at a sound state that holds its replicated atom and its output atom,
its continuation made at an absent copy. -/
theorem replication_admits {σ : State} (sound : Sound publicNames σ) {server output : Occ Process} {x y z : Name}
    {R : Process} {k : ℕ} (isServer : server.1 = .replicate x y R) (isOutput : output.1 = .output x z)
    (serverIn : server ∈ σ.1.present) (outputIn : output ∈ σ.1.present)
    (madeOut : (R.substitute y z, k) ∉ σ.1.present) :
    (store publicNames).Admits (s := σ) (replication server output x y z R k) := by
  have distinct : output ≠ server := fun same => by
    rw [same, isServer] at isOutput
    cases isOutput
  exact admits_firing sound (take := [.output x z]) (read := [.replicate x y R]) (produce := [R.substitute y z])
    (taken := [output]) (readOcc := [server]) (made := [(R.substitute y z, k)]) (fresh := [])
    (List.nodup_singleton _) (List.nodup_singleton _) (by simp [isOutput]) (by simp [isServer]) rfl
    (by simp [outputIn]) (by simp [serverIn]) (by simpa using distinct)
    (fun o inMade => by
      rw [List.mem_singleton] at inMade
      subst inMade
      exact madeOut)
    List.nodup_nil (by simp) (replication_writes x y z R) (Or.inr ⟨x, y, z, R, rfl, rfl⟩)

end Occurrences

/-! ## Heating to guards -/

section Heating

variable {publicNames : Finset Name}

/-- **The silent steps of the store** from a state related to `a`. -/
abbrev Silent (publicNames : Finset Name) (a : Pattern) : State → State → Prop :=
  SilentStep (target publicNames) (Related publicNames) (fun _ σ => potential σ) a

theorem silent_of_heating {a : Pattern} {σ : State} (related : Related publicNames a σ)
    {f : Fir Process × List Name}
    (admitted : (store publicNames).Admits (s := σ) f) (heating : Heating publicNames f.1.rule f.2) :
    Silent publicNames a σ ((store publicNames).result (s := σ) f admitted) := by
  obtain ⟨shows, lower⟩ := heating_silent related.sound.issued related.shows admitted heating
  exact ⟨⟨f, admitted, rfl⟩, ⟨sound_after related.sound admitted, shows⟩, lower⟩

/-- **An atom with unheated structure heats**: `0` clears, `P | Q` splits, and `(νx)P` issues a name new to the ledger
and to every public name. -/
theorem heat_atom {a : Pattern} {σ : State} (related : Related publicNames a σ) {o : Occ Process}
    (present : o ∈ σ.1.present) (hot : heat o.1 ≠ 0) : ∃ σ', Silent publicNames a σ σ' := by
  obtain ⟨names, occurrences, enumerates, -⟩ := related.shows
  obtain ⟨P, c⟩ := o
  cases P with
  | nil =>
      have admitted := admits_firing (publicNames := publicNames) related.sound (take := [.nil]) (read := [])
        (produce := []) (taken := [(.nil, c)]) (readOcc := []) (made := []) (fresh := []) (List.nodup_singleton _)
        List.nodup_nil rfl rfl rfl (by simpa using present) (by simp) (by simp) (by simp) List.nodup_nil (by simp)
        (by simp) (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      exact ⟨_, silent_of_heating related admitted (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  | par P Q =>
      have madeOut : ∀ o ∈ [(P, freshCopy σ), (Q, freshCopy σ + 1)], o ∉ σ.1.present := fun o member => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact absent_of_freshCopy le_rfl
        · exact absent_of_freshCopy (Nat.le_succ _)
      have writes : ∀ S ∈ [P, Q], ∀ n ∈ S.freeNames, n ∈ ([] : List Name) ∨
          (∃ S' ∈ [Process.par P Q], n ∈ S'.freeNames) ∨ ∃ S' ∈ ([] : List Process), n ∈ S'.freeNames :=
        fun S member n free => by
          refine Or.inr (Or.inl ⟨.par P Q, List.mem_singleton_self _, ?_⟩)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          · exact Finset.mem_union_left _ free
          · exact Finset.mem_union_right _ free
      have admitted := admits_firing (publicNames := publicNames) related.sound (take := [.par P Q]) (read := [])
        (produce := [P, Q]) (taken := [(.par P Q, c)]) (readOcc := [])
        (made := [(P, freshCopy σ), (Q, freshCopy σ + 1)])
        (fresh := []) (List.nodup_singleton _) (by simp) rfl rfl rfl (by simpa using present) (by simp) (by simp)
        madeOut List.nodup_nil (by simp) writes (Or.inl (Or.inr (Or.inl ⟨P, Q, rfl, rfl⟩)))
      exact ⟨_, silent_of_heating related admitted (Or.inl ⟨P, Q, rfl, rfl⟩)⟩
  | nu x P =>
      obtain ⟨n, outside⟩ : ∃ n, n ∉ publicNames ∪ names.toFinset :=
        ⟨_, Mettapedia.FreshString.fresh_not_mem _⟩
      have notPublic : n ∉ publicNames := fun inside => outside (Finset.mem_union_left _ inside)
      have notIssued : n ∉ σ.2 := fun inside =>
        outside (Finset.mem_union_right _ (List.mem_toFinset.mpr ((enumerates.mem_names n).mpr inside)))
      have writes : ∀ S ∈ [P.substitute x n], ∀ m ∈ S.freeNames, m ∈ [n] ∨
          (∃ S' ∈ [Process.nu x P], m ∈ S'.freeNames) ∨ ∃ S' ∈ ([] : List Process), m ∈ S'.freeNames :=
        fun S member m free => by
          rw [List.mem_singleton] at member
          subst member
          have inside := Process.substitute_freeNames P x n free
          rw [Finset.mem_insert] at inside
          rcases inside with same | inside
          · exact Or.inl (by rw [same]; exact List.mem_singleton_self _)
          · exact Or.inr (Or.inl ⟨.nu x P, List.mem_singleton_self _, inside⟩)
      have admitted := admits_firing (publicNames := publicNames) related.sound (take := [.nu x P]) (read := [])
        (produce := [P.substitute x n]) (taken := [(.nu x P, c)]) (readOcc := [])
        (made := [(P.substitute x n, freshCopy σ)])
        (fresh := [n]) (List.nodup_singleton _) (List.nodup_singleton _) rfl rfl rfl (by simpa using present)
        (by simp) (by simp)
        (fun o member => by
          rw [List.mem_singleton] at member
          subst member
          exact absent_of_freshCopy le_rfl)
        (List.nodup_singleton _) (by simpa using notIssued) writes
        (Or.inl (Or.inr (Or.inr (Or.inr ⟨x, P, n, notPublic, rfl, rfl⟩))))
      exact ⟨_, silent_of_heating related admitted (Or.inr (Or.inr ⟨x, P, n, notPublic, rfl, rfl⟩))⟩
  | input | output | replicate => exact (hot rfl).elim

/-- **Heating ends at guards**: from a related state, silent steps reach a related state whose atoms are all guards,
replicated inputs included. -/
theorem heat_all {a : Pattern} : ∀ (bound : ℕ) (σ : State), potential σ ≤ bound → Related publicNames a σ →
    ∃ τ, Relation.ReflTransGen (Silent publicNames a) σ τ ∧ Related publicNames a τ ∧
      ∀ o ∈ τ.1.present, heat o.1 = 0
  | 0, σ, bounded, related => by
      refine ⟨σ, .refl, related, fun o present => ?_⟩
      by_contra hot
      obtain ⟨σ', silent⟩ := heat_atom related present hot
      have lower : potential σ' < potential σ := silent.2.2
      omega
  | bound + 1, σ, bounded, related => by
      by_cases cold : ∀ o ∈ σ.1.present, heat o.1 = 0
      · exact ⟨σ, .refl, related, cold⟩
      · push Not at cold
        obtain ⟨o, present, hot⟩ := cold
        obtain ⟨σ', silent⟩ := heat_atom related present hot
        have lower : potential σ' < potential σ := silent.2.2
        obtain ⟨τ, path, related', cold'⟩ := heat_all bound σ' (by omega) silent.2.1
        exact ⟨τ, .head silent path, related', cold'⟩

end Heating

/-! ## A source step from guards -/

section Communication

variable {publicNames : Finset Name}

/-- **The state after a firing shows the reduct** when the atoms it leaves beside the continuation are the atoms left
beside the redex, and they name only issued names free in the atoms before. -/
theorem key_after {names L : List Name} {atoms : List Process}
    (LIs : L = names.filter fun n => decide (n ∈ (parList atoms).freeNames)) {C : Process}
    {kept left : List Process} (perm : kept.Perm left)
    (keeps : ∀ n ∈ (parList (C :: kept)).freeNames, n ∈ (parList atoms).freeNames) :
    key (nuList names (parList (C :: kept))) = key (nuList L (parList (C :: left))) := by
  have garbage := nuList_filter (fun n => decide (n ∈ (parList atoms).freeNames)) names (parList (C :: kept))
    fun n _ free => decide_eq_true (keeps n free)
  rw [← LIs] at garbage
  exact key_eq_of_congruent (garbage.trans (nuList_congruent L (parList_perm (perm.cons C))))

/-- **From guards, a source step is one firing**: an input atom and an output atom on one name communicate, or a
replicated atom is read and an output atom on its name taken; the state after it shows the end of the step. -/
theorem communicate_of_cold {a b : Pattern} {τ : State} (related : Related publicNames a τ)
    (cold : ∀ o ∈ τ.1.present, heat o.1 = 0) (stepped : source.Step a b) :
    ∃ τ', (target publicNames).Step τ τ' ∧ Related publicNames b τ' ∧ Shows b τ' := by
  obtain ⟨P, Q, rfl, rfl, reduction⟩ := stepped
  obtain ⟨names, occurrences, enumerates, shown⟩ := related.shows
  have coldAtoms : ∀ S ∈ occurrences.map Prod.fst, heat S = 0 := fun S member => by
    obtain ⟨o, inOccurrences, rfl⟩ := List.mem_map.mp member
    exact cold o ((enumerates.mem_occurrences o).mp inOccurrences)
  -- the issued names free in some atom
  obtain ⟨L, LIs⟩ : ∃ L : List Name,
      L = names.filter fun n => decide (n ∈ (parList (occurrences.map Prod.fst)).freeNames) := ⟨_, rfl⟩
  have nodupL : L.Nodup := by
    rw [LIs]
    exact enumerates.names_nodup.filter _
  have freeL : ∀ n ∈ L, ∃ S ∈ occurrences.map Prod.fst, n ∈ S.freeNames := fun n member => by
    rw [LIs, List.mem_filter, decide_eq_true_eq] at member
    exact mem_freeNames_parList.mp member.2
  have garbage : Congruent (readback names occurrences) (nuList L (parList (occurrences.map Prod.fst))) := by
    rw [LIs]
    exact nuList_filter _ names _ fun n _ free => decide_eq_true free
  have keyH : key (nuList L (parList (occurrences.map Prod.fst))) = key P :=
    (key_eq_of_congruent garbage).symm.trans shown
  -- the source step, read in π's presentation on the process read back
  have HIn := translation_process (nuList L (parList (occurrences.map Prod.fst)))
  have PIn := translation_process P
  obtain ⟨T, reducesP, Q', congruentQ, equivalentQ⟩ := named_reduces reduction
  have reducesH : Reduces (piToPattern (nuList L (parList (occurrences.map Prod.fst)))) T :=
    reduces_source PIn HIn (equivalent_of_canon_eq PIn HIn keyH.symm) reducesP
  have keyQ : canon T = key Q :=
    (canonical.same (translation_process Q') equivalentQ).symm.trans (key_eq_of_congruent congruentQ)
  obtain ⟨x, y, z, R, left, shape, keyLeft⟩ := cold_reduction nodupL coldAtoms freeL reducesH
  have inAtoms : ∀ {S : Process}, S ∈ occurrences.map Prod.fst → ∃ o ∈ τ.1.present, o ∈ occurrences ∧ o.1 = S :=
    fun member => by
      obtain ⟨o, inOccurrences, same⟩ := List.mem_map.mp member
      exact ⟨o, (enumerates.mem_occurrences o).mp inOccurrences, inOccurrences, same⟩
  have filterIn : ∀ {kept : List (Occ Process)} {S : Process},
      S ∈ (occurrences.filter fun o => o ∉ kept).map Prod.fst →
      S ∈ occurrences.map Prod.fst := fun member => by
    obtain ⟨o, inFilter, rfl⟩ := List.mem_map.mp member
    exact List.mem_map_of_mem (List.mem_filter.mp inFilter).1
  have keepsContinuation : ∀ {S : Process}, S ∈ occurrences.map Prod.fst →
      (S = .input x y R ∨ S = .replicate x y R) → .output x z ∈ occurrences.map Prod.fst →
      ∀ n ∈ (R.substitute y z).freeNames, n ∈ (parList (occurrences.map Prod.fst)).freeNames :=
    fun {S} inputIn shapeS outputIn n free => by
      rw [mem_freeNames_parList]
      have inside := Process.substitute_freeNames R y z free
      rw [Finset.mem_insert] at inside
      rcases inside with same | inside
      · exact ⟨.output x z, outputIn, by rw [same]; simp [Process.freeNames]⟩
      · refine ⟨S, inputIn, ?_⟩
        rcases shapeS with rfl | rfl <;> simp only [Process.freeNames, Finset.mem_insert] <;> exact Or.inr inside
  rcases shape with permA | ⟨serverLeft, permB⟩
  · -- a communication of an input atom and an output atom
    have inputIn : Process.input x y R ∈ occurrences.map Prod.fst := permA.mem_iff.mpr List.mem_cons_self
    have outputIn : Process.output x z ∈ occurrences.map Prod.fst :=
      permA.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨o₁, o₁In, o₁Member, o₁Is⟩ := inAtoms inputIn
    obtain ⟨o₂, o₂In, o₂Member, o₂Is⟩ := inAtoms outputIn
    have admitted := communication_admits related.sound o₁Is o₂Is o₁In o₂In (absent_of_freshCopy le_rfl)
    have memNames : ∀ m, m ∈ names ↔ m ∈ τ.2 ∨ m ∈ ([] : List Name) := fun m => by
      simp [enumerates.mem_names m]
    obtain ⟨perm, enumerates'⟩ := Ledger.occurrences_after admitted enumerates enumerates.names_nodup memNames
    have leftPerm : ((occurrences.filter fun o => o ∉ [o₁, o₂]).map Prod.fst).Perm left := by
      have mapped := perm.map Prod.fst
      simp only [communication, List.map_cons, o₁Is, o₂Is, List.cons_append, List.nil_append] at mapped
      exact (List.perm_cons _).mp ((List.perm_cons _).mp (mapped.symm.trans permA))
    have shows : Shows (key Q) ((store publicNames).result (s := τ) _ admitted) := by
      refine ⟨names, _, enumerates', ?_⟩
      rw [readback_after admitted names occurrences]
      show key (nuList names (parList (R.substitute y z :: (occurrences.filter fun o => o ∉ [o₁, o₂]).map Prod.fst))) =
        key Q
      refine (key_after LIs leftPerm fun n free => ?_).trans (keyLeft.trans keyQ)
      rw [mem_freeNames_parList] at free
      obtain ⟨S, inList, inS⟩ := free
      rcases List.mem_cons.mp inList with rfl | inRest
      · exact keepsContinuation inputIn (.inl rfl) outputIn n inS
      · exact mem_freeNames_parList.mpr ⟨S, filterIn inRest, inS⟩
    exact ⟨_, ⟨_, admitted, rfl⟩, ⟨sound_after related.sound admitted, shows⟩, shows⟩
  · -- a replicated communication: the replicated atom is read, the output atom taken
    have outputIn : Process.output x z ∈ occurrences.map Prod.fst := permB.mem_iff.mpr List.mem_cons_self
    have serverIn : Process.replicate x y R ∈ occurrences.map Prod.fst :=
      permB.mem_iff.mpr (List.mem_cons_of_mem _ serverLeft)
    obtain ⟨o₁, o₁In, o₁Member, o₁Is⟩ := inAtoms serverIn
    obtain ⟨o₂, o₂In, o₂Member, o₂Is⟩ := inAtoms outputIn
    have admitted := replication_admits related.sound o₁Is o₂Is o₁In o₂In (absent_of_freshCopy le_rfl)
    have memNames : ∀ m, m ∈ names ↔ m ∈ τ.2 ∨ m ∈ ([] : List Name) := fun m => by
      simp [enumerates.mem_names m]
    obtain ⟨perm, enumerates'⟩ := Ledger.occurrences_after admitted enumerates enumerates.names_nodup memNames
    have leftPerm : ((occurrences.filter fun o => o ∉ [o₂]).map Prod.fst).Perm left := by
      have mapped := perm.map Prod.fst
      simp only [replication, List.map_cons, o₂Is, List.cons_append, List.nil_append] at mapped
      exact (List.perm_cons _).mp (mapped.symm.trans permB)
    have shows : Shows (key Q) ((store publicNames).result (s := τ) _ admitted) := by
      refine ⟨names, _, enumerates', ?_⟩
      rw [readback_after admitted names occurrences]
      show key (nuList names (parList (R.substitute y z :: (occurrences.filter fun o => o ∉ [o₂]).map Prod.fst))) =
        key Q
      refine (key_after LIs leftPerm fun n free => ?_).trans (keyLeft.trans keyQ)
      rw [mem_freeNames_parList] at free
      obtain ⟨S, inList, inS⟩ := free
      rcases List.mem_cons.mp inList with rfl | inRest
      · exact keepsContinuation serverIn (.inr rfl) outputIn n inS
      · exact mem_freeNames_parList.mpr ⟨S, filterIn inRest, inS⟩
    exact ⟨_, ⟨_, admitted, rfl⟩, ⟨sound_after related.sound admitted, shows⟩, shows⟩

/-- **Every source step is silent heating and one firing.** -/
theorem forward {a b : Pattern} {σ : State} (related : Related publicNames a σ) (stepped : source.Step a b) :
    ∃ σ₁ σ₂, Relation.ReflTransGen (Silent publicNames a) σ σ₁ ∧ (target publicNames).Step σ₁ σ₂ ∧
      Related publicNames b σ₂ ∧ Shows b σ₂ := by
  obtain ⟨τ, path, related', cold⟩ := heat_all (potential σ) σ le_rfl related
  obtain ⟨τ', step, related'', shows⟩ := communicate_of_cold related' cold stepped
  exact ⟨τ, τ', path, step, related'', shows⟩

end Communication

/-! ## The correspondence -/

/-- **The named π-calculus with replication and the store with replicated communication correspond weakly**: heating
is silent, its potential the unheated structure of the atoms; communication and replicated communication are
observed; a state shows the process it reads back. -/
def correspondence (publicNames : Finset Name) : WeakCorrespondence source (target publicNames) where
  related := Related publicNames
  shows := Shows
  shows_unique := shows_unique
  potential := fun _ σ => potential σ
  readStep := readStep
  forward := forward

/-- **Every process whose free names are public is related to its store**: its one atom, nothing issued. Replicated
inputs are atoms like any other. -/
theorem initial_related {publicNames : Finset Name} {P : Process} (closed : P.freeNames ⊆ publicNames) :
    Related publicNames (key P) (initial P) := by
  refine ⟨⟨fun e member => absurd member List.not_mem_nil, ?_, fun n member => ?_⟩,
    [], [(P, 0)], ⟨List.nodup_nil, fun n => ?_, List.nodup_singleton _, fun o => ?_⟩, ?_⟩
  · intro n member
    rcases member with ⟨e, inEquations, -⟩ | ⟨o, present, free, notPublic⟩
    · exact absurd inEquations List.not_mem_nil
    · rw [show o = (P, 0) from Finset.mem_singleton.mp present] at free
      exact absurd (closed free) notPublic
  · simp [initial] at member
  · simp [initial]
  · simp [initial]
  · exact key_eq_of_congruent (Congruent.nilRight P)

#print axioms decompose_heated
#print axioms copies_of_servers
#print axioms absorb_copies
#print axioms cold_reduction
#print axioms admits_firing
#print axioms replication_admits
#print axioms heat_all
#print axioms communicate_of_cold
#print axioms forward
#print axioms correspondence
#print axioms initial_related

end Mettapedia.GSLT.Compilation.Hosting.Replication
