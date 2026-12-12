module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedRawTypes
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedSubtypeReadCoordinates
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEModuleTypeReadRenaming
public import Mettapedia.Languages.MeTTa.HE.RawBindingReadoutSupport

/-!
# Coordinates of the reached indexed type query

One freshly chosen output variable is shared by the ordered module
reads. The word uses only that variable and the received binding
support. An unavailable import yields no completed family.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedRawTypes

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (run)
open Spec.Eval.Entry (Value)
open Spec.Type.Presentation (TypeSubst)
open RawBindingReconciliation (termSupport frameSupport)
open RawBindingScopeExit (graph)
open OrderedSpaceReads (Offer RelatedRequest ReaderRenamingOn moduleReader moduleReader_related offerCoordinates offerSupport)
open IndexedSpaceQuery (RelatedQueryWord NameExtension)
open TypeReadSupply (Supply remember remember_old)
open TypeReadWorlds (ResultRelated)
open TypeFreshReadEquivalence (atom_rename_presentation)
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery (renameOffer)
open HEInferenceFamilies (Declarations)
open RawTypeQueries (Kind)
open Mettapedia.Languages.MeTTa.HE.EquationFreshening (atomVariables_eq_typeVars)

inductive DeclarationsRelated (p : Equiv.Perm String) (live : List String) : Declarations → Declarations → Prop where
  | unavailable (first second : Supply) : DeclarationsRelated p live (none,first) (none,second)
  | complete {first second : List Atom × Supply} : ResultRelated p live first second →
      DeclarationsRelated p live (some first.1,first.2) (some second.1,second.2)

theorem demand_related (p : Equiv.Perm String) (live : List String) (kind : Kind)
    (firstBase secondBase : String) (subject : Atom) (first second : Supply)
    (covered : atomVariables subject ⊆ live) (firstKeeps : live ⊆ first.used) (secondKeeps : live.map p ⊆ second.used) :
    let a := RawTypeQueries.demand firstBase subject first
    let b := RawTypeQueries.demand secondBase (renameAtom p subject) second
    ∃ next, NameExtension p live next (a.output :: live) ∧ RelatedRequest next (a.output :: live) (a.query kind) (b.query kind) := by
  let a := RawTypeQueries.demand firstBase subject first
  let b := RawTypeQueries.demand secondBase (renameAtom p subject) second
  obtain ⟨next,agrees,paired⟩ := ScopedSubtypeReadCoordinates.extend_fresh_name p live a.output b.output
    (fun old => RawTypeQueries.output_is_fresh kind firstBase subject first
      (remember_old first [subject] (firstKeeps old)))
    (fun old => RawTypeQueries.output_is_fresh kind secondBase (renameAtom p subject) second
      (remember_old second [renameAtom p subject] (secondKeeps old)))
  have subjectSame := TypeReadWorlds.retained_term_unchanged p next live agrees subject
    (show TypeSubst.typeVars subject ⊆ live from atomVariables_eq_typeVars subject ▸ covered)
  refine ⟨next,⟨fun _ member => List.mem_cons_of_mem _ member,agrees⟩,?_,paired.symm,?_,List.mem_cons_self,?_,?_⟩
  · change Value.expression .active [.symbol kind.symbol,.ofAtom (renameAtom p subject),.var b.output] =
      (Value.expression .active [.symbol kind.symbol,.ofAtom subject,.var a.output]).rename next
    simp only [Value.rename_expression,List.map_cons,List.map_nil,Value.rename_symbol,Value.rename_var,
      Value.rename_ofAtom,← atom_rename_presentation,subjectSame,paired]
  · intro name member
    change name ∈ termSupport (Value.expression .active [.symbol kind.symbol,.ofAtom subject,.var a.output]) at member
    simp only [termSupport,Value.erase,Value.erase_ofAtom,List.map_cons,List.map_nil,atomVariables,atomListVariables,
      List.nil_append,List.append_nil,List.mem_append,List.mem_singleton] at member
    exact member.elim (fun present => List.mem_cons_of_mem _ (covered present)) (fun same => same ▸ List.mem_cons_self)
  · intro name member
    rcases List.mem_cons.mp member with rfl | old
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (remember_old first [subject] (firstKeeps old))
  · intro name member
    obtain ⟨prior,present,rfl⟩ := List.mem_map.mp member
    rcases List.mem_cons.mp present with rfl | old
    · change next a.output ∈ b.output :: (remember second [renameAtom p subject]).used
      rw [paired]
      exact List.mem_cons_self
    · change next prior ∈ b.output :: (remember second [renameAtom p subject]).used
      rw [agrees prior old]
      exact List.mem_cons_of_mem _ (remember_old second [renameAtom p subject]
        (secondKeeps (List.mem_map.mpr ⟨prior,old,rfl⟩)))

theorem word_names (kind : Kind) (output : String) (offers : List Offer) {live : List String}
    (outputKept : output ∈ live) (frames : offerSupport offers ⊆ live) :
    atomListVariables (RawTypeQueries.word kind output offers) ⊆ live := by
  intro name member
  rw [atomListVariables_eq_flatMap, List.mem_flatMap] at member
  obtain ⟨atom,occurs,fromAtom⟩ := member
  unfold RawTypeQueries.word RawTypeQueries.publish at occurs
  obtain ⟨value,listed,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter occurs)
  obtain ⟨offer,found,rfl⟩ := List.mem_map.mp listed
  refine RawBindingReadout.materialize_support (graph offer.frame) (.var output) ?_ ?_ fromAtom
  · intro key slot lookup _ named
    exact frames (List.mem_flatMap.mpr ⟨offer,found,RawBindingReadout.frame_slots_bounded offer.frame key slot lookup named⟩)
  · intro key named
    simp only [termSupport,Value.erase,atomVariables] at named
    exact (List.mem_singleton.mp named).symm ▸ outputKept

private theorem offers_renamed (p : Equiv.Perm String) (offers : List Offer) :
    List.Forall₂ (RawTypeQueries.RenamedOffer p) offers (offers.map (renameOffer p)) := by
  induction offers with
  | nil => exact .nil
  | cons offer rest ih => exact .cons ⟨rfl,RawBindingScopeExit.graph_reads_renamed p offer.frame⟩ ih

theorem module_lookup_related (firstView secondView : Snapshot)
    (depth : firstView.comparisonDepth = secondView.comparisonDepth)
    (owns : ∀ (p : Equiv.Perm String) (live : List String), ReaderRenamingOn p live firstView.profile secondView.profile
      firstView.comparisonDepth firstView.own secondView.own)
    (dependencies : ∀ (p : Equiv.Perm String) (live : List String),
      List.Forall₂ (ReaderRenamingOn p live firstView.profile secondView.profile firstView.comparisonDepth)
        (firstView.dependencies.map firstView.imports) (secondView.dependencies.map secondView.imports))
    (p : Equiv.Perm String) (live : List String) (kind : Kind) (firstBase secondBase : String)
    (subject : Atom) (first second : Supply) (covered : atomVariables subject ⊆ live)
    (firstKeeps : live ⊆ first.used) (secondKeeps : live.map p ⊆ second.used) :
    DeclarationsRelated p live (run firstView.read (lookup firstBase kind first subject)).answer
      (run secondView.read (lookup secondBase kind second (renameAtom p subject))).answer := by
  let a := RawTypeQueries.demand firstBase subject first
  let b := RawTypeQueries.demand secondBase (renameAtom p subject) second
  let firstRun := (run firstView.read (query kind a)).answer
  let secondRun := (run secondView.read (query kind b)).answer
  change DeclarationsRelated p live firstRun secondRun
  obtain ⟨middle,prior,req⟩ := demand_related p live kind firstBase secondBase subject first second covered firstKeeps secondKeeps
  obtain ⟨next,names,growth,paired⟩ := moduleReader_related (owns middle (a.output :: live)) (dependencies middle (a.output :: live)) req
  have old := prior.trans growth
  generalize leftFound : moduleReader firstView.own (firstView.dependencies.map firstView.imports)
      firstView.profile firstView.comparisonDepth (a.query kind) = leftOffers at paired
  generalize rightFound : moduleReader secondView.own (secondView.dependencies.map secondView.imports)
      secondView.profile firstView.comparisonDepth (b.query kind) = rightOffers at paired
  have leftAnswer : completed firstRun = leftOffers.map (fun (word,reached) => (RawTypeQueries.word kind a.output word,reached)) := by
    rw [query_exact,RawTypeQueries.read,leftFound]
    rfl
  have rightAnswer : completed secondRun = rightOffers.map (fun (word,reached) => (RawTypeQueries.word kind b.output word,reached)) := by
    rw [query_exact,RawTypeQueries.read,← depth,rightFound]
    rfl
  cases paired with
  | unfinished =>
    rcases firstRun with ⟨firstWord,firstNames⟩
    rcases secondRun with ⟨secondWord,secondNames⟩
    cases firstWord <;> cases secondWord <;> simp [completed] at leftAnswer rightAnswer
    exact .unavailable _ _
  | @completed offers firstNames secondNames support firstProtected secondProtected =>
    have output : b.output = next a.output := req.output.trans (growth.agrees _ req.outputKnown).symm
    have maps : RawTypeQueries.word kind b.output (offers.map (renameOffer next)) =
        (RawTypeQueries.word kind a.output offers).map (renameAtom next) := by
      rw [output,show renameAtom next = Spec.Type.RuntimeRefinement.renameTypeVars next from funext (atom_rename_presentation next)]
      exact RawTypeQueries.word_renamed next kind a.output (offers_renamed next offers)
    have named : live ++ atomListVariables (RawTypeQueries.word kind a.output offers) ⊆ names := by
      intro name member
      exact (List.mem_append.mp member).elim (fun oldName => old.keeps oldName)
        (fun typed => word_names kind a.output offers (growth.keeps req.outputKnown) support typed)
    have via : ResultRelated p live (RawTypeQueries.word kind a.output offers,firstNames)
        ((RawTypeQueries.word kind a.output offers).map (renameAtom next),secondNames) :=
      ⟨next,old.agrees,rfl,fun _ member => firstProtected (named member),fun _ member => by
        obtain ⟨key,seen,rfl⟩ := List.mem_map.mp member
        exact secondProtected (List.mem_map.mpr ⟨key,named seen,rfl⟩)⟩
    rcases firstRun with ⟨firstWord,early⟩
    rcases secondRun with ⟨secondWord,late⟩
    cases firstWord <;> cases secondWord <;> simp only [completed,Option.map_none,Option.map_some] at leftAnswer rightAnswer
    all_goals try contradiction
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj leftAnswer)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (rightAnswer.trans (congrArg (fun values => some (values,secondNames)) maps)))
    exact .complete via

#print axioms demand_related
#print axioms word_names
#print axioms module_lookup_related

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedRawTypes
