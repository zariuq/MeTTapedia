module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DirectApplications
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilySynthesis
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndexControls
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Synthesis for the index of the actual equality declaration

The selection uses five executable clauses and no meaning declaration.
The same family placeholder cannot return a sort when its argument
is missing or supplied twice.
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

namespace ApplicationControls

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open ParametricSource (objects ParameterTerms)
open Files (Names Issued)
open Ordinary (From params)
open UnseenValues (convert prop zeroAt)
open Spec (eqDecl)
open QuotientAdmission (eqHeader eqFamily)
open FormationSpine (enter)
open HeaderScope (owners)
open ArticleEncoding (Vocabulary)
open ApplicationPath (Synthesizes)
open KernelWords (word)
open LocalSyntax (sort)
open AppliedFamily (field appAt)
open DirectApplications (HasAnswer)
open ArgumentExtraction (Binding)

noncomputable section

abbrev member {N : Type} : T (Names N) IndexControls.here expr := .var .zero
abbrev arg {N : Type} : T (Names N) IndexControls.here expr := IndexControls.value
abbrev base {N : Type} : T (Names N) IndexControls.here expr := IndexControls.domain
abbrev cod {N : Type} : T (Names N) (expr::IndexControls.here) expr := prop
abbrev subject {N : Type} : T (Names N) IndexControls.here expr := appAt noSorts member arg

variable {N : Type} (M : Places N)
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    (env : Vocabulary N) (old : DeclarationOrder.Library N)

theorem localFacts (N : Type) : ContextualAssumptions.Locals (IndexControls.facts N) :=
  (ContextualAssumptions.initial N 1).enter eqHeader

theorem unique (N : Type) : Binding (IndexControls.facts N) .zero (field base cod) := by
  have before := ((ContextualAssumptions.initial N 1).inside (UnseenValues.sortAt noSorts
    QuotientAdmission.u0)).inside (.var .zero)
  exact IndexBindings.first before (field (.var (.succ .zero)) prop)

theorem single_application :
    Synthesizes M F (Issued old) (IndexControls.facts N) subject
      (sort (word M (zeroAt noSorts : T (Names N) IndexControls.here level))) := by
  have fn := DirectApplications.local_type (B := Names N) M F (Issued old) (unique N).present
  have value : HasAnswer M F (Issued old) (IndexControls.facts N)
      (ApplicationReading.synthesizes (word M arg) (word M base)) :=
    DirectApplications.local_type (B := Names N) M F (Issued old)
      (x := .succ .zero) (D := base)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ok := DirectApplications.applied (B := Names N) M F (Issued old) (f := member) (a := arg)
    (D := base) (R := cod) fn value
  exact DirectApplications.selected (B := Names N) ok

theorem checked : FamilySynthesis.Checked M F old eqDecl (HeaderScope.push eqHeader (env 1))
    (owners (eqHeader (N := N))) (IndexControls.facts N) := by
  intro c mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨.zero,.result [arg],rfl,rfl,⟨_,single_application M F old⟩,trivial⟩

theorem missing (ordered : (old.map Prod.fst).Nodup) (out : Tree) :
    ¬ Synthesizes M F (Issued old) (IndexControls.facts N) member (sort out) := by
  intro yes
  have head := ApplicationPath.read (B := Names N) (Files.declaresOnce M ordered) (localFacts N) yes
  have wrong := (unique N).type (localFacts N) head
  rw [KernelWords.product] at wrong
  cases wrong

theorem excess (ordered : (old.map Prod.fst).Nodup) (out : Tree) :
    ¬ Synthesizes M F (Issued old) (IndexControls.facts N) (appAt noSorts subject arg) out := by
  intro yes
  obtain ⟨S,head,path⟩ := ApplicationPath.arguments (B := Names N)
    (fn := member) (xs := [arg,arg]) (Files.declaresOnce M ordered) (localFacts N) yes
  rw [(unique N).type (localFacts N) head,KernelWords.product,List.map_cons,List.map_cons] at path
  have later := path.product.2
  rw [← KernelWords.instantiate] at later
  change ApplicationPath.Calls _ _ (word M (UnseenValues.sortAt noSorts (zeroAt noSorts : T (Names N) IndexControls.here level)))
    _ _ at later
  rw [KernelWords.sort_word] at later
  exact ApplicationPath.Calls.excess later

end

end ApplicationControls
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
