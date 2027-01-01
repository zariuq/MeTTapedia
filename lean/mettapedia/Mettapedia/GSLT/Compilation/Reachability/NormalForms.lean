module

public import Mettapedia.GSLT.Compilation.Reachability.NativeTypes

/-!
# One predicate for a reachable normal form

In a closed term's native type theory, ask for a path to the given
state with no successor. Naming a member of its conversion class names
the same final state. A mere path to the state would not suffice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.GSLT.Compilation.Correctness
open BottomUp.ReferenceSearch (Row Search)

open Relation

/-- μX. (is t ∧ □⊥) ∨ ◇X -/
def normalForm (t : Pattern) : Formula 0 :=
  .mu (.or (.and (.is t) (.necessarily .any .bot)) (.possibly .any (.var 0)))

namespace Catalogue

universe u
variable {K : Type u} {env : RelationEnv} {L : LanguageDef.Source} {q : EquationReading}
  (C : Catalogue env L K q) {s t : Pattern}

include C in
theorem sat_normalForm (source : IsState s) (target : IsState t) :
    (referenceStructure env L {equations := q}).sat Env.closed (normalForm t) s ↔ Result env L s t q := by
  rw [Result, ← C.path_iff source target, ← C.quiet_iff target]
  constructor
  · intro holds
    refine holds {x | IsState x → ReflTransGen (C.move .any) (C.key x) (C.key t) ∧
        ¬∃ y, C.move .any (C.key t) y} ?_ source
    intro x h hx
    rcases h with ⟨⟨_,eq⟩,quiet⟩ | ⟨y,step,more⟩
    · have key := (C.same hx target).mpr eq
      rw [← key]
      exact ⟨.refl,(C.quiet_iff hx).mpr quiet⟩
    · obtain ⟨path,quiet⟩ := more step.2.1
      exact ⟨.head ⟨x,y,rfl,rfl,step⟩ path,quiet⟩
  · rintro ⟨path,quiet⟩ closed prefixed
    generalize eq : C.key s = i at path
    induction path using ReflTransGen.head_induction_on generalizing s with
    | refl =>
      have stop := (C.quiet_iff source).mp (by rw [eq]; exact quiet)
      exact prefixed _ (.inl ⟨⟨source.2,(C.same source target).mp eq⟩,stop⟩)
    | @head a b edge rest ih =>
      rw [← eq] at edge
      obtain ⟨z,step,k⟩ := (C.at_source .any source b).mp edge
      exact prefixed _ (.inr ⟨z,step,ih step.2.1 k⟩)

variable [DecidableEq K] {budget visits : Nat}

/-- A partial search can answer positively. -/
theorem establishes (source : IsState s) (target : IsState t)
    (seen : C.key t ∈ (C.evaluate budget visits s).forms) :
    (referenceStructure env L {equations := q}).sat Env.closed (normalForm t) s :=
  (C.sat_normalForm source target).mpr (C.reported source target seen)

/-- An exhausted search answers the entire family of questions at once. -/
theorem decides {runnable : Bool} (source : IsState s)
    (done : status (C.evaluate budget visits s) runnable = .complete) (target : IsState t) :
    C.key t ∈ (C.evaluate budget visits s).forms ↔
      (referenceStructure env L {equations := q}).sat Env.closed (normalForm t) s :=
  (C.exact_results source done target).trans (C.sat_normalForm source target).symm

end Catalogue
end Mettapedia.GSLT.Compilation.Reachability
