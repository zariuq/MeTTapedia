module

public import Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion.Agreement
public import Mettapedia.Languages.Lean.Spec.Versions.ArgumentComparisonControls

/-!
# An application comparison made of answers to the conversion page

The proposal is an intermediate argument. Its four questions may be
settled by different contributors. The common application is obtained
by the congruence branch of the parsed definition. Keep the comparison
of its result type separate from the comparison with the proposed value.

The outer composition uses conversion and transitivity of typed
equality. Only after this composition do we forget the permissions of
the revision and pass to the extended Lean page and its translation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion.Argument

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource
open Mettapedia.OSLF.MeTTaIL Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open ProofLanguage
open Revision (Theory History Derives)
open Revision.Conversion (Query Fact Replacement ask)
open Lean4Lean (VLevel)

/-- One answer to the right hand side of the actual Compare clause. -/
def Answer (t : Theory) (q : Query) : Prop :=
  let m := Permissions.operations t q.levels q.safety q.context
  q.type ∈ (eval m.model (stateValuation m.model) [Value.term q.left, Value.term q.right] program).types

variable {t : Theory} {q : Query} {r : Replacement} {laws : List Mettapedia.Languages.Lean.Spec.Equation}
    {fuel : Nat} {policy : AxiomPolicy}

theorem Answer.typed (answer : Answer t q) : Fact t q :=
  Permissions.licensed t q.levels q.safety q.context (.single starts) answer

theorem checked (enabled : ∀ df ∈ laws, t.equations df) (ok : ask t laws q fuel = .ok ()) :
    Answer t q :=
  (branches (Permissions.operations t q.levels q.safety q.context) q.left q.right q.type).mpr
    (.inl (Permissions.Parts.checked enabled ok))

/-- The three comparisons in the second case have the same indices,
local context and safety setting. The result type of the first one
can depend on the original witness. -/
inductive Route (t : Theory) (q : Query) : Prop
  | direct (one : Answer t q)
  | through {mid B : Expr} {u : VLevel}
      (front : Answer t {q with right := mid, type := B})
      (change : Answer t {q with left := B, right := q.type, type := .sort u})
      (back : Answer t {q with left := mid})

theorem assemble {f x : Expr} (head : q.left = .app f x)
    (yes : ∀ p ∈ r.requests q f x, Answer t p) : Route t q := by
  simp only [Replacement.requests, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at yes
  refine .through (mid := .app f r.argument) (B := r.body.inst x) (u := r.level) ?_ yes.2.2.1 yes.2.2.2
  apply (branches (Permissions.operations t q.levels q.safety q.context)
    q.left (.app f r.argument) (r.body.inst x)).mpr
  rw [head]
  exact .inl (.app yes.1.typed yes.2.1.typed)

/-- Every successful path of the executable search is such a composition.
No branch is postulated for a missing answer. -/
theorem realizes (enabled : ∀ df ∈ laws, t.equations df)
    (ok : Replacement.search t laws q fuel r = .ok ()) : Route t q := by
  rcases Check.Res.orElse_eq_ok ok with direct | via
  · exact .direct (checked enabled direct)
  · change Replacement.attempt t laws q fuel r = .ok () at via
    unfold Replacement.attempt at via
    split at via
    · rename_i f x head
      exact assemble (r := r) head fun _ h => checked enabled ((Replacement.all_iff _).mp via _ h)
    · contradiction

theorem Route.typed (route : Route t q) : Fact t q := by
  cases route with
  | direct one => exact one.typed
  | through front cast back => exact Derives.trans (.defeqDF cast.typed front.typed) back.typed

theorem Route.published (history : History policy t) (route : Route t q) :
    derives t.guard t.visible t.equations q.levels q.safety source
      ⟨q.context.length, hyps q.context, q.left ≡ q.right : q.type⟩ ∧
    answers t.guard t.visible t.equations q.levels q.safety source
      ⟨q.context.length, hyps q.context, q.left ≡ q.right : q.type⟩ := by
  have term := history.typed route.typed
  exact ⟨(derivable_iff history.valid.hidden q.context _ _ _).mpr term,
    (transform_iff history.valid.hidden q.context _ _ _).mpr term⟩

namespace Example

open Revision.ReplacementControls

/-- A direct miss at every fuel can coexist with an answer of the
translated logic, even in a checked theory with all rules present. -/
theorem recovered :
    (∀ n, ask theory rules Revision.ReplacementControls.query n ≠ .ok ()) ∧
    answers theory.guard theory.visible theory.equations 0 .safe source
      ⟨[LocalDecl.cdecl pair].length, hyps [.cdecl pair],
        Expr.app reader (.bvar 0) ≡ Expr.sort .zero : target⟩ := by
  have evaluated := realizes admitted.2.laws success
  exact ⟨accepted_despite_refusal.2, (evaluated.published admitted.1).2⟩

end Example
end Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion.Argument
