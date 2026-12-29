module

public import Mettapedia.OSLF.Syntax.RhoScopedComputedHeads
public import Mettapedia.OSLF.Syntax.RhoScopedComputedReplies
public import Mettapedia.OSLF.Syntax.ScopedObserverLiteral
public import Mettapedia.GSLT.Logic.HigherOrderModalJoinTests

/-!
# One higher-order modal evaluator for the intrinsic rho source

Structural openings, scope substitution, communication and reflection
share one typed question language. An observer can inspect a continuation
while it is still open, supply values to its binding telescope, and then
ask what reactions remain possible.

The operational part uses actual least-partner firings. Constructor
openings have their own labels and add no reductions under a binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.RhoScopedSearch

open RhoSchema RhoQuotationClassFibres RhoEquationConstructorControls
open RhoSchema.IntrinsicEncoding RhoIntrinsicReadback RhoCanonicalNamePairs
open RhoIntrinsicCanonicalBag RhoScopedConstructorInventory
open RhoScopedReactionReadout RhoScopedParallelEvents RhoScopedParallelInventory
open MeTTaIL.Syntax

variable {Γ Δ : Ctx sig}

open ScopedEncoding ScopedObservers
open Mettapedia.GSLT.HigherOrderBisimulation
open Mettapedia.GSLT.HigherOrderModal

namespace Joint

variable {i : Scope sig} {s : Srt}

abbrev dynamics := substitutions rhoSourceE
abbrev access : Policy sig := fun i r => Literal.bounded i r = true
abbrev inspection := ScopedObservers.system dynamics access

def structural : Search dynamics access where
  variableAt v x := equationClassTest (project (.var v)) x
  permitted {i} r := Literal.bounded i r
  constructors r x := heads r.head x
  successors k x := [move k x]
  variable_iff _ _ := equationClassTest_true_iff _ _
  permitted_iff _ := Iff.rfl
  sound r x _ := heads_sound r.head x
  complete := by
    intro i r x _ a e
    subst x
    exact heads_complete _ _
  next_iff _ _ _ := List.mem_singleton.trans eq_comm

abbrev proc (Γ : Ctx sig) : Scope sig := (Γ, Srt.pr)

def variablePolicy : RhoScopedPayloadObservations.Observations where
  Atom Γ := Var Γ Srt.pr
  sees v x := project (.var v) = x

def variableTest {Γ : Ctx sig} (v : variablePolicy.Atom Γ) (x : Process Γ) : Bool :=
  equationClassTest (project (.var v)) x

abbrev language := Joined.vocabulary (vocabulary dynamics) RhoScopedPayloadObservations.vocabulary proc
abbrev FormulaAt (i : Scope sig) := Formula language (Atoms sig) i

variable (permit : SourceRule → Bool)

abbrev reactions := RhoScopedPayloadObservations.system (allows permit) variablePolicy

abbrev semantics := Joined.system (F := proc) inspection (reactions permit)

def machine : Reader language (Value rhoSourceE) (Atoms sig) :=
  Joined.reader (F := proc) structural.reader (reader permit variablePolicy variableTest)

theorem correct : Correct (semantics permit) (machine permit) :=
  Joined.correct (F := proc) inspection (reactions permit) structural.correct
    (r := reader permit variablePolicy variableTest) (replies_iff permit variablePolicy)

theorem evaluates (q : FormulaAt i) (x : Value rhoSourceE i) :
    (machine permit).eval q x = true ↔ Holds (semantics permit) q x :=
  (correct permit).eval_iff q x

def structureTest (q : Test dynamics i) : FormulaAt i :=
  Joined.fromOuter RhoScopedPayloadObservations.vocabulary proc q

def reactionTest (q : Formula RhoScopedPayloadObservations.vocabulary variablePolicy.Atom Γ) :
    FormulaAt (proc Γ) :=
  Joined.fromInner _ proc (fun _ z => z) q

theorem structure_iff (q : Test dynamics i) (x : Value rhoSourceE i) :
    (machine permit).eval (structureTest q) x = true ↔ Holds inspection q x :=
  (evaluates _ _ _).trans (Joined.outer_iff (F := proc) inspection (reactions permit) q x)

theorem reaction_iff (q : Formula RhoScopedPayloadObservations.vocabulary variablePolicy.Atom Γ)
    (x : Process Γ) :
    (machine permit).eval (reactionTest q) x = true ↔ Holds (reactions permit) q x :=
  (evaluates _ _ _).trans (Joined.inner_iff inspection (reactions permit)
    (F := proc) (fun _ z => z) (fun _ _ _ => Iff.rfl) q x)

/-- A finite characteristic question in the joined vocabulary. -/
def exactly (t : Term sig Γ s) : FormulaAt (Γ,s) :=
  structureTest ((Probe.localNames sig).describe dynamics t)

theorem exactly_iff (t : Term sig Γ s) (x : TermQ rhoSourceE Γ s) :
    (machine permit).eval (exactly t) x = true ↔ project t = x :=
  (structure_iff _ _ _).trans
    ((Probe.localNames sig).characteristic (D := dynamics) (allow := access)
      (Literal.bounded_exposes sig) (Probe.localNames_reflects rhoSourceE) t x)

theorem reconstruct (t u : Term sig Γ s) :
    (machine permit).eval (exactly t) (project u) = true ↔ EqClosure rhoSourceE t u :=
  (exactly_iff _ _ _).trans ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Adding the structural vocabulary to the operational one makes full
bisimilarity coincide with the authored equation theory. -/
theorem bisimilar_iff (x y : Value rhoSourceE i) :
    (semantics permit).Bisimilar i x y ↔ x = y := by
  constructor
  · intro h
    let t := representative x
    have left := (exactly_iff permit t x).mpr (project_representative x)
    have right := (invariant (semantics permit) (exactly t) h).mp
      ((evaluates permit _ _).mp left)
    exact (project_representative x).symm.trans
      ((exactly_iff permit t y).mp ((evaluates _ _ _).mpr right))
  · rintro rfl
    exact (semantics permit).bisimilar_refl _ _

end Joint

end Mettapedia.OSLF.Binding.RhoScopedSearch

