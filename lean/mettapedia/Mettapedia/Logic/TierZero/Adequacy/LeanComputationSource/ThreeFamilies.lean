module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ComputedArticles
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ApplicationControls
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CanonicalGroupReplay
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Three independent components of the standard library

The equality family uses an actual selected program on its index. The other two families have no indices. Each component supplies its own syntax and successful declaration selection.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace ThreeFamilies

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open Files (Names)
open Ordinary (params)
open ConstructorArticle (Input)
open DeclaredFeatures (simpleAt recTy)
open ComputedArticles (Piece)
open FamilyAdmission (Records)
open UnseenValues (zeroAt)
open Spec (Revision Features)
open Spec.Revision.Controls (eqNew dataRecord propOnly)
open Spec.Revision.Core (Event result)
open CanonicalGroupReplay (iffNew nonemptyNew)
open QuotientAdmission (eqHeader eqFamily)
open ChoiceAdmission (nonemptyHeader nonemptyFamily)
open PropextAdmission (iffHeader iffFamily)
open _root_.Lean (Name)

noncomputable section

abbrev Symbol := Fin 7
abbrev M := Places.fin 7
abbrev Base := Names Symbol
abbrev Host := GuardedPremises.Interpretation (movedFrame logic.withSplices Base)

def reference (x : Symbol) : Name := .num `Group x.val
def external : Name → Symbol
  | .num _ n => ⟨n % 7,Nat.mod_lt _ (by decide)⟩
  | _ => 0
def env : ArticleEncoding.Vocabulary Symbol :=
  fun U => LiteralSyntax.scope M U external (fun n => (external n,0)) 0 1

def source : ComputedArticles.Prefix Symbol .standard where
  M := M
  env := env
  external := external
  refer := reference
  faithful := ArticleEncoding.initial M external (fun n => (external n,0)) 0 1
  distinct := fun _ _ h => Fin.ext (Name.num.inj h).2
  policy := .sealed
  compatible := by nofun
  statements := []
  constants := []
  permitted := by nofun
  file := .empty

def equalityFlags : Features := ⟨false,true,true,false,false⟩

abbrev modeAt (v : Revision) (U : Nat) (a : Features) :
    T Base (params U) EquationPermission.elimination := EquationPermission.policy v a

abbrev equality (v : Revision) : Files.Says Symbol :=
  HeaderArticle.block (zeroAt noSorts) (modeAt v 1 equalityFlags) (simpleAt noSorts)
    eqHeader [eqFamily]
abbrev equivalence (v : Revision) : Files.Says Symbol :=
  HeaderArticle.block (zeroAt noSorts) (modeAt v 0 dataRecord) (simpleAt noSorts)
    iffHeader [iffFamily true]
abbrev existence (v : Revision) : Files.Says Symbol :=
  HeaderArticle.block (zeroAt noSorts) (modeAt v 1 propOnly) (simpleAt noSorts)
    nonemptyHeader [nonemptyFamily]

theorem clear {cs : List Spec.ConstInfo}
    (unreserved : ∀ n ∈ cs.map Spec.ConstInfo.name, Spec.isQuotFamily n = false) :
    ∀ c ∈ cs, Spec.isQuotFamily c.name = false :=
  fun _ m => unreserved _ (List.mem_map_of_mem m)

theorem eq_records : Records .empty eqNew equalityFlags [] := by
  refine ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl,Spec.eq_names_nodup,clear ?_⟩
  rw [CanonicalGroupReplay.eqNew_records_eq,Spec.eq_names]
  simp [Spec.isQuotFamily,Spec.quotName,Spec.quotLiftName,Spec.quotMkName,Spec.quotIndName,
    Spec.eqName,Spec.eqReflName,Lean4Lean.recName]

theorem eq_header : Spec.FeatureShape.Header eqNew.d equalityFlags eqNew.d.types [equalityFlags] := by
  refine .cons ⟨rfl,⟨by nofun,fun _ => ?_,by nofun,by nofun,fun _ => ?_⟩⟩ .nil
  · decide +kernel
  · exact ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,.inr rfl⟩⟩⟩

variable {F : Host}

theorem eq_piece
    (yes : Execution.Checks F .sealed [] [.publish 0 (equality .v438)]) :
    Piece .standard [.family eqNew] := by
  refine Piece.family source F eqNew
    (h := eqHeader) (members := [eqFamily]) (l := zeroAt noSorts)
    (recursion := simpleAt noSorts) (a := equalityFlags) (flags := []) (first := 0)
    ?_ IndexControls.direct ?_ eq_records eq_header yes ?_
  · exact IndexControls.encoded env (InstalledSignatures.faithful_universe_param0 source.faithful) rfl
  · exact fun h => (Nat.lt_irrefl 1 h).elim
  · exact .inr (ApplicationControls.checked M F env [])

theorem iff_records : Records .empty iffNew dataRecord [] := by
  refine ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl,Spec.StdAxioms.iff_nodup,clear ?_⟩
  rw [CanonicalGroupReplay.iffNew_records_eq,Spec.StdAxioms.iff_names]
  simp [Spec.isQuotFamily,Spec.quotName,Spec.quotLiftName,Spec.quotMkName,Spec.quotIndName,
    Spec.iffName,Spec.iffIntroName,Lean4Lean.recName]

theorem iff_header : Spec.FeatureShape.Header iffNew.d dataRecord iffNew.d.types [dataRecord] := by
  refine .cons ⟨rfl,⟨by nofun,by nofun,fun _ => ⟨rfl,rfl,rfl⟩,
    fun _ => ⟨rfl,?_⟩,fun _ => ?_⟩⟩ .nil
  · decide +kernel
  · exact ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,.inl rfl⟩⟩⟩

theorem iff_unindexed : Spec.ConstructorFormation.Unindexed iffNew.d := by
  refine ⟨?_,?_,?_⟩
  · intro ty m; obtain rfl := List.mem_singleton.mp m; rfl
  · intro c m; obtain rfl := List.mem_singleton.mp m; rfl
  · intro c m f h
    obtain rfl := List.mem_singleton.mp m
    rcases List.mem_cons.mp h with rfl | m
    · nofun
    · obtain rfl := List.mem_singleton.mp m; nofun

theorem iff_piece (yes : Execution.Checks F .sealed [] [.publish 1 (equivalence .v438)]) :
    Piece .standard [.family iffNew] := by
  refine Piece.family source F iffNew
    (h := iffHeader) (members := [iffFamily true]) (l := zeroAt noSorts)
    (recursion := simpleAt noSorts) (a := dataRecord) (flags := []) (first := 1)
    ?_ CanonicalGroupReplay.iff_direct ?_ iff_records iff_header yes ?_
  · exact CanonicalGroupReplay.iff_input env true rfl
  · exact fun h => (Nat.lt_irrefl 1 h).elim
  · exact .inl iff_unindexed

theorem nonempty_records : Records .empty nonemptyNew propOnly [] := by
  refine ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl,CanonicalGroupReplay.nonemptyNew_nodup,clear ?_⟩
  rw [CanonicalGroupReplay.nonemptyNew_names_eq]
  simp [Spec.isQuotFamily,Spec.quotName,Spec.quotLiftName,Spec.quotMkName,Spec.quotIndName,
    Spec.nonemptyName,Spec.nonemptyIntroName,Lean4Lean.recName]

theorem nonempty_header :
    Spec.FeatureShape.Header nonemptyNew.d propOnly nonemptyNew.d.types [propOnly] :=
  .cons ⟨rfl,⟨fun _ => rfl,by nofun,by nofun,by nofun,by nofun⟩⟩ .nil

theorem nonempty_unindexed : Spec.ConstructorFormation.Unindexed nonemptyNew.d := by
  refine ⟨?_,?_,?_⟩
  · intro ty m; obtain rfl := List.mem_singleton.mp m; rfl
  · intro c m; obtain rfl := List.mem_singleton.mp m; rfl
  · intro c m f h
    obtain rfl := List.mem_singleton.mp m
    obtain rfl := List.mem_singleton.mp h
    nofun

theorem nonempty_piece (yes : Execution.Checks F .sealed [] [.publish 2 (existence .v438)]) :
    Piece .standard [.family nonemptyNew] := by
  refine Piece.family source F nonemptyNew
    (h := nonemptyHeader) (members := [nonemptyFamily]) (l := zeroAt noSorts)
    (recursion := simpleAt noSorts) (a := propOnly) (flags := []) (first := 2)
    ?_ CanonicalGroupReplay.nonempty_direct ?_ nonempty_records nonempty_header yes ?_
  · exact CanonicalGroupReplay.nonempty_input env (InstalledSignatures.faithful_universe_param0 source.faithful) rfl
  · exact fun h => (Nat.lt_irrefl 1 h).elim
  · exact .inl nonempty_unindexed

open LeanDeclarations.Revised (Builds Library collect)

/-- Each group asks its own declaration question in the empty
starting context. No earlier group has to be present in order to
check these three. -/
structure Checked (F : Host) (v : Revision) : Prop where
  eq : Execution.Checks F .sealed [] [.publish 0 (equality v)]
  iff : Execution.Checks F .sealed [] [.publish 1 (equivalence v)]
  nonempty : Execution.Checks F .sealed [] [.publish 2 (existence v)]

def groups : List (List Event) :=
  [[.family eqNew],[.family iffNew],[.family nonemptyNew]]

theorem workers (h : Checked F .v438) : ∀ xs ∈ groups, Piece .standard xs := by
  intro xs m
  rcases List.mem_cons.mp m with rfl | rest
  · exact eq_piece h.eq
  rcases List.mem_cons.mp rest with rfl | last
  · exact iff_piece h.iff
  obtain rfl := List.mem_singleton.mp last
  exact nonempty_piece h.nonempty

theorem distinct : (IndependentFamilies.names .empty groups.flatten).Nodup := by
  change [Spec.eqName,Spec.eqReflName,Lean4Lean.recName Spec.eqName,
    Spec.iffName,Spec.iffIntroName,Lean4Lean.recName Spec.iffName,
    Spec.nonemptyName,Spec.nonemptyIntroName,Lean4Lean.recName Spec.nonemptyName].Nodup
  simp [Spec.eqName,Spec.eqReflName,Spec.iffName,Spec.iffIntroName,
    Spec.nonemptyName,Spec.nonemptyIntroName,Lean4Lean.recName]

theorem same_theory : result .empty groups.flatten = CanonicalGroupReplay.tAll := by
  change Event.next (Event.next (Event.next .empty (.family eqNew)) (.family iffNew))
    (.family nonemptyNew) = _
  rw [Event.next_eq,Event.next_eq,Event.next_eq]
  rfl

theorem parallel (h : Checked F .v438) {Y : List (List Event)} (order : groups.Perm Y) :
    Builds .standard CanonicalGroupReplay.tAll (collect .empty Library.empty Y.flatten) ∧
    result .empty Y.flatten = CanonicalGroupReplay.tAll := by
  have clearNames : ∀ xs ∈ groups, ∀ e ∈ xs, PublicationOrder.Vacant .empty e :=
    fun _ _ _ _ => ⟨fun _ _ => rfl,fun _ => rfl⟩
  obtain ⟨built,same⟩ := ComputedArticles.publish .empty (workers h) clearNames distinct order
  rw [same_theory] at built same
  exact ⟨built,same.symm⟩

theorem canonical (h : Checked F .v438) :
    Builds .standard CanonicalGroupReplay.tAll (collect .empty Library.empty groups.flatten) :=
  (parallel h (.refl _)).1

end

end ThreeFamilies
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
