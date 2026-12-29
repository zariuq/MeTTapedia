module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LogicSelection
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalAdmission
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The logical presentation within the computing presentation

Formal call and return for a selected program can realize a
logical proof directly. A successful strategy may also choose a
different set of clauses and a smaller library.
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

namespace ProgramSelection

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open Files (Names Issued)
open Ordinary (From)
open Articles (Policy admitted publishing)
open GuardedPremises (Query Facts)
open ParametricSource (objects)
open LogicSelection (positions included inside before)

section
variable {B : Frame (objects logicText Empty)}
    (M : Places B.Names) (C : GuardedPremises.Interpretation B)
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices B))
    {A : Files.Closed B → Prop} {j : Files.Closed B}

include M in
theorem returns (d : DerivesWith (reconstructed logicText) B C
    (EqualityLaw ⊔ Lines A) ⟨[],[],j⟩) :
    Execution.Returns F positions A j := by
  have ran := included.run (B₀ := B) noParameters M C F d
  refine Selection.extend (d := text) (places := positions) text_coded.1 (fun _ x => x)
    inside (sup_le_sup le_rfl ?_) ran
  intro ps q h
  obtain ⟨it,δ,hs⟩ := h
  exact .use (Or.inl it) δ hs

end

variable {N : Type} (M : Places N) (C : GuardedPremises.Interpretation (Names N))
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    {p : Policy} {old : DeclarationOrder.Library N} {S : Files.Says N}

include M

theorem uses (yes : DeclarationOrder.Allows C p old S) : Execution.Uses F p old S :=
  ⟨positions,old,before,fun _ e => e,returns (B := Names N) M C F yes⟩

/-- This equivalence concerns the possible finite selections of the
mathematical program. A fixed strategy with a budget may find fewer. -/
theorem admission_iff (ordered : (old.map Prod.fst).Nodup) :
    Execution.Uses F p old S ↔ DeclarationOrder.Allows C p old S :=
  ⟨fun h => Files.admitted_of_admits M C ordered (h.admits F),uses M C F⟩


open DeclarationOrder (Ready tasks)
variable [DecidableEq N] {ss : List (publishing N p).Step}

theorem assemble (names : (publishing N p).Scoped (old.map (·.1)) ss)
    (allowed : Ready C p (tasks old ss)) : Execution.Checks F p old ss := by
  induction ss generalizing old with
  | nil => exact .empty
  | cons step ss ih =>
    cases step with
    | «lemma» => exact False.elim names
    | require s =>
      rw [tasks,Ready,List.forall_mem_cons] at allowed
      exact .require names.1 (uses M C F allowed.1) (ih names.2 allowed.2)
    | publish c s =>
      rw [tasks,Ready,List.forall_mem_cons] at allowed
      exact .publish names.1.1 names.1.2 (uses M C F allowed.1)
        (.same _) (ih (old := (c,s) :: old) names.2 allowed.2)

/-- The selected program checks exactly the scoped articles derived
in the logic. One direction recovers original proofs even if the
execution hid their bodies. The other chooses the imported part
directly and retains those bodies. -/
theorem article_iff (names : (publishing N p).Scoped [] ss) :
    Execution.Checks F p [] ss ↔
      DerivesWith (reconstructed logicText) (Names N) C EqualityLaw
        ⟨[],[],Articles.checked p.term ((publishing N p).articleOf ss)⟩ :=
  ⟨fun h => (Execution.article F M C h).2,
    fun h => assemble M C F (old := []) names ((DeclarationOrder.checked_iff C names).mp h)⟩

/-- At every position the smaller supporting library can be
replaced by the whole original prefix. -/
theorem original_iff :
    Execution.Checks F p [] ss ↔ (publishing N p).Scoped [] ss ∧ Ready C p (tasks [] ss) :=
  ⟨fun h => ⟨DeclarationOrder.scoped_steps h,DeclarationOrder.original C M h⟩,
   fun h => assemble M C F (old := []) h.1 h.2⟩

end ProgramSelection
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
