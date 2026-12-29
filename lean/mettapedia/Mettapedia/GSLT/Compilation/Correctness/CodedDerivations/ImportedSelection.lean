module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.KernelsInWorlds
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SelectedPrograms
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SetsOfSequents

/-!
# Running a source proof through a selection from a larger text

A larger presentation can add strategies and sufficiency tests.
Its selected subprogram still realizes a proof from the source if
it contains each imported inference under the larger vocabulary.
Equality of the inference descriptions checks the premise contexts,
binder positions and instantiation arities as well as the heads.
-/

@[expose] public section

set_option autoImplicit false
set_option smartUnfolding false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ImportedSelection

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding.CommonABT (Translation)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation (Reading readings DerivesWith EqualityLaw Instances closed_iff_readings
  derivesWith_closed reconstructed)
open FamilyImports (Embedding)
open GuardedPremises (Query Facts)
open ParametricDecode (Declarations)
open ParametricSource (objects)

variable {H K : Sorts} {h : Extends H K} {d : Declarations H} {k : Declarations K}
    {V : Type}

section Tables

variable {cs : Schemes H Constructor} {decl tests own : Schemes H Relation}
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
    (L : Page cs decl tests) (e : TableMap (CollectionSplices.extend cs) decl own)

theorem asks (s : L.Site) :
    (L.proving.within (tests := nothing H) (e.withTests tests)).asks s =
      (L.within e).proving.asks s := by
  simp only [Page.within,Page.proving,List.map_append,List.map_map,Function.comp_def]
  rfl

theorem included {D : Query (table own tests) B → Prop}
    (closed : (L.proving.within (tests := nothing H) (e.withTests tests)).Closed B (Recorded D)) :
    (L.within e).Closed B D := by
  refine (L.within e).closed_recorded.mp ⟨closed.hypothesis,?_⟩
  intro s Ω σ θ hs premises _
  exact closed.rule s σ θ hs (fun a mem => premises a (asks L e s ▸ mem))
    fun _ none => (List.not_mem_nil none).elim

end Tables


variable {E : Embedding h d k} {F : FormerPlaces K}
    {B : Frame (objects k V)}
    {D : Query (table (declared k.judgments) (claims K)) B → Prop}
    {places : List Nat}

/-- Membership is tested on full inference descriptions. The
clause order and multiplicity of the larger page need not agree
with the logical presentation. -/
structure Contains (F : FormerPlaces K) (E : Embedding h d k) (places : List Nat) : Prop where
  source : fits d = true
  read : (readings k).isOk = true
  inside : ∀ i ∈ places, i < k.rules.length
  target : fits (withRules k (part k.rules places)) = true
  covers : ∀ c ∈ (found d).map (codeLogic F E), c ∈ part ((found k).map (clauseOf F)) places

variable (includedText : Contains F E places)

include includedText

theorem Contains.closed (X : Places V) (M : Places B.Names)
    (given : (pageOf (withRules k (part k.rules places))).Closed B D) :
    (E.logic.within E.declared).Closed B D := by
  let N := provedNumbers F k.constructors k.judgments
  have inherited := (closed_text_iff (d := withRules k (part k.rules places)) (F := F)
    (X := X) (M := M) (readings_part includedText.read includedText.inside)).mp given
  apply included
  refine ⟨((pageOf (withRules k (part k.rules places))).closed_recorded.mpr given).hypothesis, ?_⟩
  intro s Ω σ θ hs premises _
  let site : FamilyFormation.Site d := s
  have same : CodeOf N (E.logic.proving.within (tests := nothing K) (E.declared.withTests (claims K))) s
      (codeLogic F E site.reading) :=
    ⟨.parameters site.reading.names,(Places.fin site.reading.scope.context.length).toListed,rfl⟩
  obtain ⟨_,read⟩ := read_of_fits includedText.source
  have accepted : (readings d).isOk = true := by rw [read]; rfl
  have has := includedText.covers (codeLogic F E site.reading)
    (List.mem_map_of_mem ((reading_mem (readings_found accepted) _).mpr ⟨site,rfl⟩))
  have there := codes_part includedText.read includedText.inside F rfl
  rw [found_part includedText.read includedText.inside] at there
  exact (kept_iff same).mp (inherited.2 _ (there.symm ▸ has)) σ θ hs premises


variable [DecidableEq V] {B₀ : Frame (objects d V)}
    {A : ClosedJudgment (table (declared d.judgments) (claims H)) B₀ → Prop}
    {q : Query (table (declared d.judgments) (claims H)) B₀}
    (X : Places V) (M : Places B₀.Names)

include X M in
theorem Contains.derives (C₀ : GuardedPremises.Interpretation B₀)
    (C : GuardedPremises.Interpretation (movedFrame E.withSplices B₀))
    (derived : DerivesWith (reconstructed d) B₀ C₀ (EqualityLaw ⊔ Lines A) q) :
    DerivesWith (reconstructed (withRules k (part k.rules places))) (movedFrame E.withSplices B₀) C
      (EqualityLaw ⊔ Lines (fun j => ∃ a, A a ∧ onKernel E a = j)) (kernelSequent E q) := by
  intro D closed further
  have full := ((pageOf (withRules k (part k.rules places))).closed_logic _ C D).mp
    ((closedOf_split (inferences (withRules k (part k.rules places))) C
      (ofClaims_of_fits includedText.target) _).mpr closed)
  have old := includedText.closed (B := movedFrame E.withSplices B₀) X M full
  obtain ⟨eqs,lines⟩ := (Instances.holds_sup _ _ _).mp further
  have laws := cast (congrArg (fun I : Instances _ (movedFrame E.withSplices B₀) =>
    I.Holds D) equality_instances) eqs
  have image := image_enlarged E.withSplices (decl := declared d.judgments) (tests := claims H)
    q.hypotheses q.conclusion
  refine Along.derivesWith_along (carries_into E.withSplices B₀ (pageOf d)) (C' := C)
    (I' := equality.instances _ ⊔ Lines (kernelLines E A)) (fun D' holds => ?_) image
    ((derived_iff includedText.source C₀ q).mpr derived)
    (fun q => D ((E.declared.withTests (claims K)).sequent q))
    ((E.logic.closed_logic _ C _).mpr (E.logic.closed_within E.declared old))
    ((Instances.holds_sup _ _ _).mpr
      ⟨E.declared.laws_sequent laws, E.declared.lines_sequent ?_ lines⟩)
  · obtain ⟨first,second⟩ := (Instances.holds_sup _ _ _).mp holds
    refine (Instances.holds_sup _ _ _).mpr ⟨Along.holds_pulled (Along.equality_along (fun _ _ => rfl)
      (Translation.strict_uniform _)) D' first,Along.lines_pulled (fun j line => ?_) D' second⟩
    exact ⟨_,⟨j,line,rfl⟩,tree_enlarged E.withSplices j⟩
  · rintro _ ⟨a,given,rfl⟩
    exact ⟨_,given,rfl⟩


include X M in
/-- Each source sequent has an execution using only the selected
part. No test report is needed. This is existence of a call and
return, with no bound on a particular search. -/
theorem Contains.run (C₀ : GuardedPremises.Interpretation B₀)
    (C : GuardedPremises.Interpretation (movedFrame E.withSplices B₀))
    (derived : DerivesWith (reconstructed d) B₀ C₀ (EqualityLaw ⊔ Lines A) q) :
    Selection.Runs k C places
      (EqualityLaw ⊔ Told (closedSequents fun j => ∃ a, A a ∧ onKernel E a = j))
      (kernelSequent E q) :=
  (FamilyFormation.executionWith_iff _ _ _ _ _).mpr
    (answers_of_lines (k := withRules k (part k.rules places))
      (includedText.derives X M C₀ C derived))

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ImportedSelection
