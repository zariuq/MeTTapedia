module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryGroups
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleTyping

/-!
# An indexed group after any ordinary prefix

Equality is read through the general public-group presentation.
The return index of reflexivity refers to the second parameter.
A lookup under the family variable accounts for the shift. Both
the local return comparison and the independent index test are
proved for arbitrary earlier theories.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Controls (eqNew)
open _root_.Lean (Name)
open ThreeFamilies (Symbol equalityFlags eq_header eq_records)
open DeclarationOrder (Library)
open FamilyControls (Directory environment)
open OrdinaryAgreement (Distinct)
open OrdinaryPrefix (active book Prefix)
open QuotientAdmission (eqHeader eqFamily)
open FamilyReading (Format)
open CanonicalSchedule (Item line alphabet event)
open PublicArticle (Submission family)

namespace PublicEquality

noncomputable section

variable {N : Type} {M : Places N} {d : Directory N} {refer : N → Name} {old : Library N}
    {t : Theory} {f : Item → N}

theorem indexed (t : Theory) : IndexInference.whole t eqDecl 1 = true := by rfl

theorem wrong_index (t : Theory) :
    IndexInference.arguments t 1 1 eqDecl.params.reverse [.bvar 1] [.bvar 1] = false := by rfl

theorem typed (t : Theory) : ∀ q ∈ family eqNew equalityFlags, q.holds t := by
  rw [family,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_append,
    List.forall_mem_map,List.forall_mem_map]
  refine ⟨?_,fun _ _ _ => rfl,?_,?_⟩
  · exact ⟨⟨.succ (.param 0),.sortDF param0_wf param0_wf rfl⟩,
      ⟨.param 0,.bvar .zeroC⟩,
      ⟨.imax (.param 0) (.succ .zero),.forallEDF (.bvar (.succ .zeroC)) (.sortDF trivial trivial rfl)⟩,
      by trivial⟩
  · intro ty m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨trivial,rfl⟩
  · intro p m
    obtain rfl := List.mem_singleton.mp m
    refine ⟨[],.result ?_⟩
    change Revision.Derives t 1 .safe
      [.cdecl (.forallE (.bvar 1) (.sort .zero)),.cdecl (.bvar 0),.cdecl (.sort (.param 0))]
      (.app (.bvar 0) (.bvar 1)) (.app (.bvar 0) (.bvar 1)) (.sort .zero)
    exact .appDF (A := .bvar 2) (B := .sort .zero) (.bvar .zeroC) (.bvar (.succ .zeroC))

theorem spelling (M : Places N) (d : Directory N) (refer : N → Name)
    (old : Library N) (t : Theory) (f : Item → N) (large : Bool) :
    FamilyReading.line eqNew (book M d refer old t 1) equalityFlags eqHeader [eqFamily] =
      line f large .equality := by
  rfl

theorem entry (before : Prefix M d refer old t) (labels : Distinct d (active d refer))
    (f : Item → N) (large : Bool) :
    Submission M (alphabet f) .standard old t .open eqName
      (line f large .equality) (event large .equality) (family eqNew equalityFlags) := by
  have faithful : ArticleEncoding.Faithful M d.names (environment M d) :=
    ArticleEncoding.initial M _ _ _ _
  have input := IndexControls.encoded (external := d.names) (refer := refer) (environment M d)
    (InstalledSignatures.faithful_universe_param0 faithful) rfl
  have format : Format eqNew equalityFlags [] := ⟨eq_records,eq_header,input.stated,IndexControls.direct⟩
  rw [← spelling M d refer old t f large]
  exact PublicArticle.after_ordinary (r := eqNew) input trivial rfl before labels format
    (.inferred 1 (indexed t)) (fun h => False.elim (Nat.lt_irrefl 1 h)) _ _ _

end
end PublicEquality
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
