module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LogicRange
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Articles
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.AlikeJudgments
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr

/-!
# Inverting selected forms of a judgment in the authored Lean logic

A judgment can have many introductions, some irrelevant to the question.
For example, the clause for a data declaration cannot admit a theorem.
It suffices to check a test on the conclusion of each remaining clause
and prove that it excludes the form in question after every instantiation.
The selected clauses themselves can be treated as typed readings. No
projection of a term to its shape needs to be inverted.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Local unit empty)
open SuppliedJudgments (moved answer)
open CodedDerivations
open FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J name scheme issued issuedAt Policy policy admitted checked publishing image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

section
variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {selection : List (Scheme H ParametricDecode.Rule)}

/-- Supply the unknowns of any selected inference, preserving their local binders. -/
abbrev Given (r : Reading (withRules logicText selection)) (σ : Parameter r.names → Ty H V)
    (B : Frame (Constructor.signature Terms V)) (Ω : List (Ty H V)) :=
  OpenAssignment ((SortInstantiation.change Terms Judged σ).frame (unknowns r.scope)).arity B.arity Ω

variable [DecidableEq V]

/-- Closure under a single reading at chosen sorts, terms and local facts. -/
abbrev Goes (C : GuardedPremises.Interpretation B) (D : Query Judged B → Prop) (hs : Facts Judged B Ω) (r : Reading (withRules logicText selection))
    (σ : Parameter r.names → Ty H V) (θ : Given r σ B Ω) : Prop :=
  (∀ p ∈ r.body.1, GuardedPremises.Requires C σ θ D p (unit B) (empty B) hs) →
    D ⟨Ω, hs, GuardedPremises.supply θ (unit B) (empty B) (SortInstantiation.atContext σ r.body.2)⟩

namespace Ordinary

variable (C : GuardedPremises.Interpretation B) {A : ClosedJudgment Judged B → Prop}

/-- The judgment of the source augmented only by the chosen external lines. -/
abbrev From (A : ClosedJudgment Judged B → Prop) : Query Judged B → Prop :=
  (pageOf logicText).DerivesBy (equality.instances _ ⊔ Lines A)

theorem from_iff (q : Query Judged B) : From A q ↔
    DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A) q :=
  ((pageOf logicText).derivesBy_iff C _).trans (derived_iff fits_logic C _)

end Ordinary
end

namespace Focus

/-- An exhaustiveness check, with the positions of all other introductions
to be checked separately. -/
def accounts (j : Fin LogicRange.judgmentCount) (selected rest : List Nat) : Bool :=
  (codes.take firstOwn).zipIdx.all fun c => !(judgmentOf c.1.conclusion).any (Nat.beq j.val) ||
    selected.contains c.2 || rest.contains c.2

def testAt (test : SchemeTree → Bool) (places : List Nat) (n : Nat) : Bool :=
  match places[n]? with
  | none => false
  | some i => if h : i < logicText.rules.length then
      testedAt logicText (fun r => test (LogicRange.codeOfReading r).conclusion) ⟨i, h⟩
    else false

structure Covers (j : Fin LogicRange.judgmentCount) (selected rest : List Nat)
    (test : SchemeTree → Bool) : Prop where
  all : accounts j selected rest = true
  other : ∀ i, i < rest.length → testAt test rest i = true

variable {j : Fin LogicRange.judgmentCount} {chosen rest : List Nat} {test : SchemeTree → Bool}

theorem Covers.cases (h : Covers j chosen rest test) (s : Site logicText)
    (concl : ((pageOf logicText).conclusion s).head.index = .inl j) :
    s.reading ∈ part (found logicText) chosen ∨ test (LogicRange.codeOfReading s.reading).conclusion = true := by
  have pos := reading_at (readings_found logic_coded.1) s
  have code : (codes.take firstOwn)[s.position.val]? = some (codeLogic formers logic s.reading) := by
    rw [← logic_coded.2, List.getElem?_map, pos]
    rfl
  have here := List.all_eq_true.mp h.all (codeLogic formers logic s.reading, s.position.val) (List.mem_zipIdx_iff_getElem?.mpr code)
  rw [LogicRange.number_of_conclusion s.reading concl, Option.any_some, Nat.beq_refl, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at here
  rcases here with selected | other
  · exact .inl (List.mem_filterMap.mpr ⟨s.position.val, selected, pos⟩)
  · obtain ⟨n, index⟩ := List.getElem?_of_mem other
    have checks := h.other n (List.getElem?_eq_some_iff.mp index).1
    unfold testAt at checks
    rw [index] at checks
    simp only [s.position.isLt, dite_true] at checks
    obtain ⟨r, result, ok⟩ := testedAt_iff.mp checks
    exact .inr ((reading_site s result).symm ▸ ok)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

/-- Constants in the context need no enumeration for a shape test. -/
theorem instance_shape (s : Site logicText)
    (σ : (pageOf logicText).Parameters s → Ty H V)
    (θ : (pageOf logicText).Values B Ω s σ) :
    ∃ sorts values, shape LogicRange.numbers (plain (answer σ θ ((pageOf logicText).conclusion s))) =
      instanceOf sorts values 0 (LogicRange.codeOfReading s.reading).conclusion := by
  obtain ⟨sorts, values, fromShape⟩ := shape_read LogicRange.numbers
    (Listed.parameters s.reading.names) (Places.fin s.reading.scope.context.length).toListed σ θ
  rw [answer_read]
  exact ⟨sorts, values, fromShape [] (plain ((pageOf logicText).conclusion s))⟩

variable [DecidableEq V] {D E : Query Judged B → Prop} (C : GuardedPremises.Interpretation B)

/-- A local inversion argument for the selected clauses, strengthened
by an arbitrary set already closed under all inferences. -/
theorem Covers.closed (h : Covers j chosen rest test) (d : (pageOf logicText).Closed B D)
    (hyps : ∀ {Γ} {hs : Facts Judged B Γ} {a}, a ∈ hs → E ⟨Γ, hs, a⟩)
    (outside : ∀ q : Query Judged B, q.conclusion.head.index ≠ .inl j → E q)
    (other : ∀ t, test t = true → ∀ sorts values (q : Query Judged B),
      shape LogicRange.numbers (plain q.conclusion) = instanceOf sorts values 0 t → E q)
    (cases : ∀ r ∈ part (found logicText) chosen, r.Holds B C (fun q => D q ∧ E q)) :
    (pageOf logicText).Closed B fun q => D q ∧ E q := by
  have old := (closedOf_split _ C (ofClaims_of_fits fits_logic) _).mp
    (((pageOf logicText).closed_logic B C _).mpr d)
  refine ((pageOf logicText).closed_logic _ C _).mp
    ((closedOf_split _ C (ofClaims_of_fits fits_logic) _).mpr ⟨fun mem => ⟨old.hypothesis mem, hyps mem⟩, ?_⟩)
  intro s Γ _ σ θ hs ps
  refine ⟨old.rule s Γ trivial σ θ hs (fun a mem => ?_), ?_⟩
  · obtain ⟨q, rfl⟩ := ofClaims_of_fits fits_logic s a mem
    exact (ps _ mem).1
  by_cases target : ((pageOf logicText).conclusion s).head.index = .inl j
  · rcases h.cases s target with chosen | tested
    · exact (cases _ chosen Γ σ θ hs ps).2
    · obtain ⟨sorts, values, shape⟩ := instance_shape (B := B) (Ω := Γ) s σ θ
      exact other _ tested sorts values _ shape
  · exact outside _ target

end Focus
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
