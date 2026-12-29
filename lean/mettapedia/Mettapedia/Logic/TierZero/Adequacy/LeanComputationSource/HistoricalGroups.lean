module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldAnswers
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardFormation
public import Mettapedia.Languages.Lean.Spec.LibraryMerge
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Publishing the standard inductive groups in the earlier language

The two implications of Iff sort at zero. The field of Nonempty is allowed a variable sort. Keeping these answers distinguishes the original recursor records.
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

namespace HistoricalGroups

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open ThreeFamilies (Symbol M Base Host env source modeAt equalityFlags)
open StandardFormation (forward backward iffFacts implications product_zero closed)
open FieldAnswers (Asked Recorded)
open Spec (Revision InductDecl ConstInfo ProjGuardPolicy Env TypedEnvExt eqDecl)
open Spec.LibraryMerge (Separate Independent collect)
open Spec.StdAxioms (iffDecl)
open Spec.CheckDeclControls (nonemptyDecl)
open Spec.Revision.Layout (Request Verified)
open Spec.Revision.Controls (dataRecord propOnly)
open Files (Issued)
open Ordinary (From params)
open UnseenValues (convert sortAt zeroAt)
open QuotientAdmission (u0 eqHeader eqFamily)
open ChoiceAdmission (nonemptyHeader nonemptyFamily)
open PropextAdmission (iffHeader iffFamily)
open DeclaredFeatures (simpleAt)
open EarlierPublication (Records)
open _root_.Lean (Name)

noncomputable section

def earlier (d : InductDecl) : Request :=
  ⟨d,false,none,Revision.Layout.data d false,(List.range d.ntypes).map (Spec.Block.recInfo d false)⟩

def start : Spec.LibraryMerge.State := (.empty,fun _ => False)

def library (d : InductDecl) : Spec.LibraryMerge.State :=
  ((earlier d).after .empty, fun df => False ∨ df ∈ Spec.Block.blockEqns d false)

theorem eq_records : Records .empty (earlier eqDecl) :=
  ⟨⟨rfl,rfl,by nofun,rfl⟩,rfl,fun _ _ => rfl,Spec.eq_names_nodup,ThreeFamilies.eq_records.reserved⟩

theorem iff_records : Records .empty (earlier iffDecl) :=
  ⟨⟨rfl,rfl,by nofun,rfl⟩,rfl,fun _ _ => rfl,Spec.StdAxioms.iff_nodup,ThreeFamilies.iff_records.reserved⟩

theorem nonempty_records : Records .empty (earlier nonemptyDecl) := by
  have names : (earlier nonemptyDecl).records.map ConstInfo.name =
      [Spec.nonemptyName,Spec.nonemptyIntroName,Lean4Lean.recName Spec.nonemptyName] := rfl
  refine ⟨⟨rfl,rfl,by nofun,rfl⟩,rfl,fun _ _ => rfl,?_,ThreeFamilies.clear ?_⟩
  · rw [names]; simp [Spec.nonemptyName,Spec.nonemptyIntroName,Lean4Lean.recName]
  · rw [names]
    simp [Spec.isQuotFamily,Spec.quotName,Spec.quotLiftName,Spec.quotMkName,Spec.quotIndName,
      Spec.nonemptyName,Spec.nonemptyIntroName,Lean4Lean.recName]

variable (F : Host)

theorem equality : Asked M F [] env eqDecl eqHeader := by
  intro c m
  obtain rfl := List.mem_singleton.mp m
  exact ⟨(fun _ m => nomatch m), .result [.var (.succ .zero)],rfl,.result⟩

theorem equivalence : Asked M F [] env iffDecl iffHeader := by
  intro c m
  obtain rfl := List.mem_singleton.mp m
  have arrows := implications (hs := iffFacts)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨fun _ _ => .inl rfl,.add forward (.add backward (.result [])),rfl,?_⟩
  exact .next (s := zeroAt noSorts) rfl
    (ContextualAnswer.run M F (FieldSorting.change_level closed product_zero arrows.1))
    (.next (s := zeroAt noSorts) rfl
      (ContextualAnswer.run M F (FieldSorting.change_level closed product_zero arrows.2)) .result)

theorem existence : Asked M F [] env nonemptyDecl nonemptyHeader := by
  intro c m
  obtain rfl := List.mem_singleton.mp m
  refine ⟨fun _ _ => .inl rfl,.add (.var (.succ .zero)) (.result []),rfl,?_⟩
  exact .next (s := under (under u0)) rfl (ContextualAnswer.run M F (LocalBinding.lookup
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) .result

section
variable {F} (pg : ProjGuardPolicy)

abbrev Accepted (d : InductDecl) :=
  Verified .v436 pg .standard .empty (fun _ => False) (earlier d) ∧
  TypedEnvExt true pg .standard start (library d)

theorem eq_accepted (ok : ThreeFamilies.Checked F .v436) : Accepted pg eqDecl := by
  refine FieldAnswers.earlier (block := earlier eqDecl) (F := F) (M := M) (env := env)
    (start := []) (p := .sealed) (Spec.OrdinaryProducts.historical pg)
    source.faithful source.distinct (fun _ => rfl) source.compatible source.permitted source.file
    (header := eqHeader) (members := [eqFamily]) (first := 0)
    (l := zeroAt noSorts) (e := modeAt .v436 1 equalityFlags)
    (recursion := simpleAt noSorts) (rest := [])
    ?_ IndexControls.direct ?_ eq_records ok.eq
    (.inr (ApplicationControls.checked M F env [])) (equality F)
  · exact IndexControls.encoded env (InstalledSignatures.faithful_universe_param0 source.faithful) rfl
  · exact fun h => (Nat.lt_irrefl 1 h).elim

theorem iff_accepted (ok : ThreeFamilies.Checked F .v436) : Accepted pg iffDecl := by
  refine FieldAnswers.earlier (block := earlier iffDecl) (F := F) (M := M) (env := env)
    (start := []) (p := .sealed) (Spec.OrdinaryProducts.historical pg)
    source.faithful source.distinct (fun _ => rfl) source.compatible source.permitted source.file
    (header := iffHeader) (members := [iffFamily true]) (first := 1)
    (l := zeroAt noSorts) (e := modeAt .v436 0 dataRecord)
    (recursion := simpleAt noSorts) (rest := [])
    (CanonicalGroupReplay.iff_input env true rfl) CanonicalGroupReplay.iff_direct ?_
    iff_records ok.iff (.inl ThreeFamilies.iff_unindexed) (equivalence F)
  · exact fun h => (Nat.lt_irrefl 1 h).elim

theorem ne_accepted (ok : ThreeFamilies.Checked F .v436) : Accepted pg nonemptyDecl := by
  refine FieldAnswers.earlier (block := earlier nonemptyDecl) (F := F) (M := M) (env := env)
    (start := []) (p := .sealed) (Spec.OrdinaryProducts.historical pg)
    source.faithful source.distinct (fun _ => rfl) source.compatible source.permitted source.file
    (header := nonemptyHeader) (members := [nonemptyFamily]) (first := 2)
    (l := zeroAt noSorts) (e := modeAt .v436 1 propOnly)
    (recursion := simpleAt noSorts) (rest := [])
    (CanonicalGroupReplay.nonempty_input env
      (InstalledSignatures.faithful_universe_param0 source.faithful) rfl)
    CanonicalGroupReplay.nonempty_direct ?_ nonempty_records ok.nonempty (.inl ThreeFamilies.nonempty_unindexed) (existence F)
  · exact fun h => (Nat.lt_irrefl 1 h).elim

end

open Spec.LibraryMerge (combine)
open CanonicalGroupReplay (stAll436)

theorem reserved (d : InductDecl) (ok : Records .empty (earlier d))
    (name : Name) (special : Spec.isQuotFamily name = true) :
    (library d).1.lookup name = none := by
  apply Env.lookup_foldl_extend_of_not_mem (E := .empty) (added := (earlier d).records)
  intro mem
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp mem
  exact Bool.false_ne_true ((ok.reserved _ m).symm.trans special)

theorem fresh (d e : InductDecl)
    (disjoint : List.Disjoint ((earlier d).records.map ConstInfo.name)
      ((earlier e).records.map ConstInfo.name)) :
    Separate start.1 (library d).1 (library e).1 where
  names := by
    intro n c _ seen
    rcases Env.lookup_foldl_extend (E := .empty) (added := (earlier d).records) seen with
      ⟨there,rfl⟩ | impossible
    · exact Env.lookup_foldl_extend_of_not_mem (E := .empty) (added := (earlier e).records)
        (disjoint (List.mem_map_of_mem there))
    · cases impossible
  quotient := fun _ _ => Env.quotInit_foldl_extend .empty (earlier e).records

def groups := [library nonemptyDecl,library iffDecl,library eqDecl]

theorem independent (pg : ProjGuardPolicy) {F : Host} (ok : ThreeFamilies.Checked F .v436) :
    Independent true pg .standard start groups := by
  constructor
  · intro step member
    rcases List.mem_cons.mp member with rfl | later
    · exact (ne_accepted pg ok).2
    rcases List.mem_cons.mp later with rfl | last
    · exact (iff_accepted pg ok).2
    obtain rfl := List.mem_singleton.mp last
    exact (eq_accepted pg ok).2
  · simp only [groups,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq,List.Pairwise.nil,and_true,false_implies,implies_true]
    have eqNames : (earlier eqDecl).records.map ConstInfo.name =
        [Spec.eqName,Spec.eqReflName,Lean4Lean.recName Spec.eqName] := rfl
    have iffNames : (earlier iffDecl).records.map ConstInfo.name =
        [Spec.iffName,Spec.iffIntroName,Lean4Lean.recName Spec.iffName] := rfl
    have neNames : (earlier nonemptyDecl).records.map ConstInfo.name =
        [Spec.nonemptyName,Spec.nonemptyIntroName,Lean4Lean.recName Spec.nonemptyName] := rfl
    refine ⟨⟨fresh _ _ ?_,fresh _ _ ?_⟩,fresh _ _ ?_⟩
    all_goals
      simp only [eqNames,iffNames,neNames]
      simp [Spec.eqName,Spec.eqReflName,Spec.iffName,Spec.iffIntroName,
        Spec.nonemptyName,Spec.nonemptyIntroName,Lean4Lean.recName]

theorem append (d : InductDecl) (s : Spec.LibraryMerge.State) :
    combine (library d) s =
      (((earlier d).records.foldl Env.extend s.1),fun df => s.2 df ∨ df ∈ Spec.Block.blockEqns d false) := by
  refine Prod.ext ?_ ?_
  · change Spec.LibraryMerge.union ((earlier d).records.foldl Env.extend .empty) s.1 = _
    have a : Env.empty.LE s.1 := by constructor <;> intros <;> contradiction
    rw [Spec.LibraryMerge.block,Spec.LibraryMerge.same a]
  · funext df
    exact propext (by
      change ((False ∨ df ∈ Spec.Block.blockEqns d false) ∨ s.2 df) ↔ _
      simp only [false_or]
      exact or_comm)

theorem reference : collect start groups = stAll436 := by
  simp only [collect,groups,List.foldr_cons,List.foldr_nil,append]
  rfl

theorem available : ∀ ci ∈ Revision.v436.quotientConstants, stAll436.1.lookup ci.name = none := by
  rw [← reference]
  intro ci hit
  have special := Spec.isQuotFamily_of_mem_quotInfos hit
  apply (Spec.LibraryMerge.unused ..).mpr
  refine ⟨rfl,?_⟩
  intro a m
  rcases List.mem_cons.mp m with rfl | m
  · exact reserved _ nonempty_records _ special
  rcases List.mem_cons.mp m with rfl | m
  · exact reserved _ iff_records _ special
  obtain rfl := List.mem_singleton.mp m
  exact reserved _ eq_records _ special

/-- All three reference families arise from local selections, with
no call to the reference decision procedure. The selected order is
arbitrary and the resulting equation sets agree. -/
theorem scheduled (pg : ProjGuardPolicy) {F : Host} (ok : ThreeFamilies.Checked F .v436)
    {ys : List Spec.LibraryMerge.State} (order : groups.Perm ys) :
    TypedEnvExt true pg .standard start (collect start ys) ∧ collect start ys = stAll436 := by
  have accepted := independent pg ok
  exact ⟨Spec.LibraryMerge.publish (accepted.permute order),
    (Spec.LibraryMerge.schedule accepted order).symm.trans reference⟩

/-- The inferred recursor for Nonempty cannot be reused after
recording its only field as a proof in every universe. -/
theorem wrong_level :
    let changed := Spec.FieldUniverses.group Spec.FieldUniverses.lowered nonemptyDecl
    Spec.Block.typeInfos changed false = Spec.Block.typeInfos nonemptyDecl false ∧
    (∀ i c, Spec.Block.ctorInfo changed false i
      (Spec.FieldUniverses.annotate Spec.FieldUniverses.lowered c) =
      Spec.Block.ctorInfo nonemptyDecl false i c) ∧
    ¬ Request.Matches .v436 { earlier nonemptyDecl with d := changed } := by
  intro changed
  refine ⟨Spec.FieldUniverses.headers ..,fun _ _ => Spec.FieldUniverses.record ..,?_⟩
  intro bad
  have eq := congrArg (List.map ConstInfo.uvars) bad.2.2.2
  change [1] = [2] at eq
  cases eq

theorem repeated :
    ¬ Separate start.1 (library eqDecl).1 (library eqDecl).1 := by
  intro both
  have used := Env.lookup_foldl_extend_of_mem (E := .empty) eq_records.distinct
    (List.mem_cons_self ..)
  have miss := both.names rfl used
  cases used.symm.trans miss

end

end HistoricalGroups
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
