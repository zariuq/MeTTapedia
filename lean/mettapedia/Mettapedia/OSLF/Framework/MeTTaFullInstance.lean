module

public import Mettapedia.Languages.MeTTa.OSLFCore.FullLanguageDef
public import Mettapedia.OSLF.Framework.TypeSynthesis
public import Mettapedia.OSLF.Framework.ConstructorCategory
public import Mettapedia.OSLF.Framework.BeckChevalleyOSLF
public import Mettapedia.OSLF.Formula

/-!
# MeTTa Full Legacy LanguageDef.Source Client (OSLF)

End-to-end OSLF bridge for the first spec-facing legacy
`MeTTaCore.FullLanguageDef` language slice.
-/


@[expose] public section

namespace Mettapedia.OSLF.Framework.MeTTaFullInstance

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.Framework.TypeSynthesis
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.OSLF.Framework.ConstructorCategory
open Mettapedia.OSLF.Formula

abbrev mettaFullLegacy : LanguageDef.Source :=
  Mettapedia.Languages.MeTTa.OSLFCore.FullLanguageDef.mettaFullLegacy
abbrev mettaFullLegacyOSLF :=
  Mettapedia.Languages.MeTTa.OSLFCore.FullLanguageDef.mettaFullLegacyOSLF

/-- Compatibility aliases retained for downstream imports during migration. -/
abbrev mettaFull : LanguageDef.Source := mettaFullLegacy
abbrev mettaFullOSLF := mettaFullLegacyOSLF

theorem mettaFull_aligned : MeTTaIL.ReferenceStep.ReferenceProfile mettaFull :=
  List.all_eq_true.mp (by decide +kernel)

/-- Automatic modal Galois connection for the first full MeTTa slice. -/
theorem mettaFullGalois :
    GaloisConnection (langDiamond mettaFull) (langBox mettaFull) :=
  langGalois mettaFull

/-- The `State` process sort in the constructor-category view of `mettaFullLegacy`. -/
def mettaLegacyState : LangSort mettaFullLegacy := ⟨"State", by decide⟩

/-- Compatibility alias retained for downstream imports during migration. -/
abbrev mettaState : LangSort mettaFull := mettaLegacyState

/-- Concrete unary sort-crossings extracted from `mettaFull`. -/
private theorem mettaFull_unaryCrossings :
    unaryCrossings mettaFull = [("Eval", "Atom", "Instr"), ("Return", "Atom", "Instr")] := by
  decide

/-- No unary sort-crossing arrow can target `State` in `mettaFull`. -/
private theorem mettaFull_noArrowToState
    {d : LangSort mettaFull}
    (arr : SortArrow mettaFull d mettaState) : False := by
  have hmem : (arr.label, d.val, "State") ∈ unaryCrossings mettaFull := by
    simpa [mettaState, mettaLegacyState] using arr.valid
  rw [mettaFull_unaryCrossings] at hmem
  simp at hmem

/-- Concrete path-order law for the `mettaFull` `State` sort. -/
theorem mettaFull_pathOrder
    (seed : Pattern) :
    ∀ {a b : LangSort mettaFull}
      (g : SortPath mettaFull a b) (h : SortPath mettaFull b mettaState),
        pathSem mettaFull g (pathSem mettaFull h seed) =
          pathSem mettaFull (g.comp h) seed := by
  intro a b g h
  cases h with
  | nil =>
      simp [pathSem, SortPath.comp]
  | cons h' arr =>
      exfalso
      exact mettaFull_noArrowToState arr

/-! ## End-to-End Bridge (Checker → Fiber → PathSemClosed BC+Graph) -/

set_option backward.isDefEq.respectTransparency false in
/-- End-to-end MeTTaFull bridge parallel to TinyML/MeTTaMinimal. -/
theorem mettaFull_checker_sat_to_pathSemClosed_commDi_bc_graph
    {relEnv : RelationEnv}
    {I_check : AtomCheck} {I_sem : EquationAtomSemUsing relEnv mettaFull}
    (h_atoms : ∀ a p, I_check a p = true → (I_sem a).1 p)
    {fuel : Nat} {p : Pattern} {φf : OSLFFormula}
    (hSat : checkLangUsing relEnv mettaFull I_check fuel p φf = .sat)
    (seed q : Pattern)
    (hPkg :
      Mettapedia.OSLF.Framework.CategoryBridge.CommDiPathSemLiftPkg
        mettaFull mettaState seed q)
    (hNat :
      Mettapedia.OSLF.Framework.CategoryBridge.languageSortPredNaturality
        mettaFull mettaState seed
        (langFormulaSemUsing relEnv mettaFull I_sem φf).1)
    {P B D : CategoryTheory.Functor (Opposite (ConstructorObj mettaFull)) (Type _)}
    (pi1 : P ⟶
      (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj
        mettaFull mettaState))
    (pi2 : P ⟶ B)
    (f :
      (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj
        mettaFull mettaState) ⟶ D)
    (g : B ⟶ D)
    (hpb : CategoryTheory.IsPullback pi1 pi2 f g)
    (hf : CategoryTheory.Mono f) (hpi2 : CategoryTheory.Mono pi2)
    {X : Opposite (ConstructorObj mettaFull)}
    (hArrow :
      (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj
        mettaFull mettaState).obj X)
    (hp : pathSem mettaFull hArrow seed = p) :
    CheckerPathObservation.Readout relEnv mettaFull mettaState seed q p
      (langFormulaSemUsing relEnv mettaFull I_sem φf) hPkg
      (equationInvariant_langGSLTUsing_of_equation_free relEnv (lang := mettaFull) (by rfl) _)
      pi1 pi2 f g hf hpi2 hArrow :=
  CheckerPathObservation.satisfies_readout (lang := mettaFull) (p := p) mettaState seed q
    hPkg (equationInvariant_langGSLTUsing_of_equation_free relEnv (lang := mettaFull) (by rfl) _)
    pi1 pi2 f g hpb hf hpi2 hArrow
    (checkLangUsing_sat_sound_sort_fiber_mem_iff mettaFull_aligned mettaState.val h_atoms hSat mettaState seed hNat hArrow hp)

set_option backward.isDefEq.respectTransparency false in
/-- Public no-package wrapper using the concrete `mettaFull_pathOrder` law. -/
theorem mettaFull_checker_sat_to_pathSemClosed_commDi_bc_graph_auto
    {relEnv : RelationEnv}
    {I_check : AtomCheck} {I_sem : EquationAtomSemUsing relEnv mettaFull}
    (h_atoms : ∀ a p, I_check a p = true → (I_sem a).1 p)
    {fuel : Nat} {p : Pattern} {φf : OSLFFormula}
    (hSat : checkLangUsing relEnv mettaFull I_check fuel p φf = .sat)
    (seed q : Pattern)
    (hNat :
      Mettapedia.OSLF.Framework.CategoryBridge.languageSortPredNaturality
        mettaFull mettaState seed
        (langFormulaSemUsing relEnv mettaFull I_sem φf).1)
    {P B D : CategoryTheory.Functor (Opposite (ConstructorObj mettaFull)) (Type _)}
    (pi1 : P ⟶
      (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj
        mettaFull mettaState))
    (pi2 : P ⟶ B)
    (f :
      (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj
        mettaFull mettaState) ⟶ D)
    (g : B ⟶ D)
    (hpb : CategoryTheory.IsPullback pi1 pi2 f g)
    (hf : CategoryTheory.Mono f) (hpi2 : CategoryTheory.Mono pi2)
    {X : Opposite (ConstructorObj mettaFull)}
    (hArrow :
      (Mettapedia.OSLF.Framework.CategoryBridge.languageSortRepresentableObj
        mettaFull mettaState).obj X)
    (hp : pathSem mettaFull hArrow seed = p) :
    CheckerPathObservation.Readout relEnv mettaFull mettaState seed q p
      (langFormulaSemUsing relEnv mettaFull I_sem φf) (Mettapedia.OSLF.Framework.CategoryBridge.commDiPathSemLiftPkg_of_pathSem_comm_subst_and_path_order
          mettaFull mettaState seed q (mettaFull_pathOrder seed))
      (equationInvariant_langGSLTUsing_of_equation_free relEnv (lang := mettaFull) (by rfl) _)
      pi1 pi2 f g hf hpi2 hArrow := by
  let hPkg :
      Mettapedia.OSLF.Framework.CategoryBridge.CommDiPathSemLiftPkg
        mettaFull mettaState seed q :=
    Mettapedia.OSLF.Framework.CategoryBridge.commDiPathSemLiftPkg_of_pathSem_comm_subst_and_path_order
      mettaFull mettaState seed q (mettaFull_pathOrder seed)
  exact mettaFull_checker_sat_to_pathSemClosed_commDi_bc_graph
    (relEnv := relEnv) (I_check := I_check) (I_sem := I_sem)
    h_atoms hSat seed q hPkg hNat
    (pi1 := pi1) (pi2 := pi2) (f := f) (g := g)
    (hpb := hpb) (hf := hf) (hpi2 := hpi2)
    (X := X) (hArrow := hArrow) (hp := hp)

/-- Spec-facing atom checker for MeTTaFull machine states. -/
def mettaFullSpecAtomCheck : AtomCheck
  | "isEvalState", .apply "State" [.apply "Eval" [_], _, _] => true
  | "isUnifyState", .apply "State" [.apply "Unify" [_, _], _, _] => true
  | "isChainState", .apply "State" [.apply "Chain" [_, _], _, _] => true
  | "isTypeCheckState", .apply "State" [.apply "TypeCheck" [_, _], _, _] => true
  | "isCastState", .apply "State" [.apply "Cast" [_, _], _, _] => true
  | "isGrounded1State", .apply "State" [.apply "Grounded1" [_, _], _, _] => true
  | "isGrounded2State", .apply "State" [.apply "Grounded2" [_, _, _], _, _] => true
  | "isReturnState", .apply "State" [.apply "Return" [_], _, _] => true
  | "isDoneState", .apply "State" [.apply "Done" [], _, _] => true
  | _, _ => false

/-- Raw classifier meaning used to construct the equation-respecting atomic
semantics. -/
def mettaFullSpecAtomRawSem : AtomSem :=
  fun a p => mettaFullSpecAtomCheck a p = true

/-- Equation-respecting semantics for MeTTaFull spec-facing atoms.  The
presentation is certified equation-free, so this is the equation-free
specialization of the canonical OSLF predicate carrier. -/
def mettaFullSpecAtomSem (relEnv : RelationEnv) :
    EquationAtomSemUsing relEnv mettaFull :=
  equationAtomSemUsingOfEquationFree relEnv (by rfl) mettaFullSpecAtomRawSem

/-- Soundness of the MeTTaFull spec atom checker by construction. -/
theorem mettaFullSpecAtomCheck_sound (relEnv : RelationEnv) :
    ∀ a p, mettaFullSpecAtomCheck a p = true →
      (mettaFullSpecAtomSem relEnv a).1 p := by
  intro a p h
  simpa [mettaFullSpecAtomSem, mettaFullSpecAtomRawSem,
    equationAtomSemUsingOfEquationFree, equationPredicateUsingOfEquationFree,
    invariantPredicate] using h

/-- Public API theorem for MeTTaFull spec-facing checker soundness. -/
theorem mettaFull_checkLangUsing_sat_sound_specAtoms
    {relEnv : RelationEnv}
    {fuel : Nat} {p : Pattern} {φ : OSLFFormula}
    (hSat : checkLangUsing relEnv mettaFull mettaFullSpecAtomCheck fuel p φ = .sat) :
    langFormulaSemUsing relEnv mettaFull (mettaFullSpecAtomSem relEnv) φ p := by
  exact checkLangUsing_sat_sound mettaFull_aligned
    (relEnv := relEnv) (lang := mettaFull)
    (I_check := mettaFullSpecAtomCheck) (I_sem := mettaFullSpecAtomSem relEnv)
    (mettaFullSpecAtomCheck_sound relEnv) hSat

/-- Default-environment specialization for MeTTaFull spec-facing checker soundness. -/
theorem mettaFull_checkLang_sat_sound_specAtoms
    {fuel : Nat} {p : Pattern} {φ : OSLFFormula}
    (hSat : checkLang mettaFull mettaFullSpecAtomCheck fuel p φ = .sat) :
    langFormulaSem mettaFull (mettaFullSpecAtomSem RelationEnv.empty) φ p := by
  change langFormulaSemUsing RelationEnv.empty mettaFull
    (mettaFullSpecAtomSem RelationEnv.empty) φ p
  exact mettaFull_checkLangUsing_sat_sound_specAtoms
    (relEnv := RelationEnv.empty) (fuel := fuel) (p := p) (φ := φ)
    (by simpa [checkLang] using hSat)

/-- Concrete coded-string concat state with whitespace in the payload. -/
def codedConcatSpacesState : Pattern :=
  .apply "State"
    [ .apply "Grounded2"
        [ .apply "concat" []
        , .apply "GStringCodes"
            [(.collection .vec [(.apply "104" []), (.apply "105" []), (.apply "32" [])] none)]
        , .apply "GStringCodes"
            [(.collection .vec [(.apply "116" []), (.apply "104" []), (.apply "101" []), (.apply "114" []), (.apply "101" [])] none)]
        ]
    , Mettapedia.Languages.MeTTa.OSLFCore.Premises.space0Pattern
    , .apply "AFalse" []
    ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- Checker-level guarantee: coded-string concat with whitespace reaches a done state in two steps. -/
theorem mettaFull_checkLangUsing_sat_coded_concat_spaces_done :
    checkLangUsing Mettapedia.Languages.MeTTa.OSLFCore.FullLanguageDef.mettaFullRelEnv
      mettaFull mettaFullSpecAtomCheck 8 codedConcatSpacesState (.dia (.dia (.atom "isDoneState"))) = .sat := by
  decide +kernel

/-- Semantic corollary for coded-string concat checker result. -/
theorem mettaFull_sem_coded_concat_spaces_done :
    langFormulaSemUsing
      Mettapedia.Languages.MeTTa.OSLFCore.FullLanguageDef.mettaFullRelEnv
      mettaFull
      (mettaFullSpecAtomSem
        Mettapedia.Languages.MeTTa.OSLFCore.FullLanguageDef.mettaFullRelEnv)
      (.dia (.dia (.atom "isDoneState"))) codedConcatSpacesState := by
  exact mettaFull_checkLangUsing_sat_sound_specAtoms
    (relEnv := Mettapedia.Languages.MeTTa.OSLFCore.FullLanguageDef.mettaFullRelEnv)
    (fuel := 8) (p := codedConcatSpacesState) (φ := .dia (.dia (.atom "isDoneState")))
    mettaFull_checkLangUsing_sat_coded_concat_spaces_done

/-- Legacy-canonical aliases for public endpoint migration. -/
abbrev mettaFullLegacy_pathOrder := @mettaFull_pathOrder
abbrev mettaFullLegacy_checker_sat_to_pathSemClosed_commDi_bc_graph :=
  @mettaFull_checker_sat_to_pathSemClosed_commDi_bc_graph
abbrev mettaFullLegacy_checker_sat_to_pathSemClosed_commDi_bc_graph_auto :=
  @mettaFull_checker_sat_to_pathSemClosed_commDi_bc_graph_auto
abbrev mettaFullLegacySpecAtomCheck := mettaFullSpecAtomCheck
abbrev mettaFullLegacySpecAtomSem := mettaFullSpecAtomSem
abbrev mettaFullLegacy_checkLangUsing_sat_sound_specAtoms :=
  @mettaFull_checkLangUsing_sat_sound_specAtoms
abbrev mettaFullLegacy_checkLang_sat_sound_specAtoms :=
  @mettaFull_checkLang_sat_sound_specAtoms

#check mettaFullOSLF
#check mettaFullGalois
#check mettaState
#check mettaFull_pathOrder
#check mettaFull_checker_sat_to_pathSemClosed_commDi_bc_graph
#check mettaFull_checker_sat_to_pathSemClosed_commDi_bc_graph_auto
#check mettaFullSpecAtomCheck
#check mettaFullSpecAtomSem
#check mettaFull_checkLangUsing_sat_sound_specAtoms
#check mettaFull_checkLangUsing_sat_coded_concat_spaces_done
#check mettaFull_sem_coded_concat_spaces_done

end Mettapedia.OSLF.Framework.MeTTaFullInstance
