module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualDiagram

/-!
# Ordered traces under a finite list of assumptions

The origins of assumed judgments are positions. Two equal hypotheses
can be cited separately. Each ordinary inference still uses the
original rule site and all its ordered replies.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation

open Hosting.Premises.CallReturn (OrderedRuleSystem requestBody)
open IndCompilation (inferenceTheory holds_iff_calls)

universe u v

section Relative

variable {Q V Site : Type} (system : OrderedRuleSystem.{0,u} Q V Site)
  (Γ : List (Q × V))

/-- Keep hypothesis citations disjoint from all authored rule names. -/
def under : OrderedRuleSystem.{0,u} Q V (Fin Γ.length ⊕ Site) where
  Rule x := {i : Fin Γ.length // Γ.get i = x} ⊕ system.Rule x
  premises
    | .inl _ => []
    | .inr r => system.premises r
  site
    | .inl i => .inl i.val
    | .inr r => .inr (system.site r)

theorem under_iff (x : Q × V) :
    (inferenceTheory (under system Γ)).Holds x ↔
      (inferenceTheory system).Derives (· ∈ Γ) x := by
  have forward : ∀ y : (inferenceTheory (under system Γ)).Judgment,
      (inferenceTheory (under system Γ)).Holds y →
        (inferenceTheory system).Derives (· ∈ Γ) y := by
    intro y h
    induction h with
    | hyp false => exact false.elim
    | @infer x ps chosen _ ih =>
      obtain ⟨r,rfl⟩ := chosen
      cases r with
      | inl i => exact .hyp (List.mem_iff_get.mpr ⟨i.val,i.property⟩)
      | inr r => exact .infer ⟨r,rfl⟩ ih
  have back : ∀ y : (inferenceTheory system).Judgment,
      (inferenceTheory system).Derives (· ∈ Γ) y →
        (inferenceTheory (under system Γ)).Holds y := by
    intro y h
    induction h with
    | @hyp y mem =>
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
      exact .infer (ps := []) ⟨.inl ⟨i,hi⟩,rfl⟩ (fun _ m => nomatch m)
    | @infer y ps chosen _ ih =>
      obtain ⟨r,rfl⟩ := chosen
      exact .infer ⟨.inr r,rfl⟩ ih
  exact ⟨forward x,back x⟩

variable [DecidableEq V]

theorem entry_iff (q : Q) (site : Fin Γ.length ⊕ Site)
    (body : Hosting.Premises.CallReturn.Body Q V PEmpty) :
    (under system Γ).calls.entry q site body ↔
      match site with
      | .inl i => ∃ v, Γ.get i = (q,v) ∧ body = requestBody [] v
      | .inr s => system.calls.entry q s body := by
  constructor
  · rintro ⟨v,r,rfl,rfl⟩
    cases r with
    | inl i => exact ⟨v,i.property,rfl⟩
    | inr r => exact ⟨v,r,rfl,rfl⟩
  · cases site with
    | inl i =>
      rintro ⟨v,eq,rfl⟩
      exact ⟨v,.inl ⟨i,eq⟩,rfl,rfl⟩
    | inr s =>
      rintro ⟨v,r,rfl,rfl⟩
      exact ⟨v,.inr r,rfl,rfl⟩

theorem same_calls {other : OrderedRuleSystem.{0,v} Q V Site}
    (eq : system.calls = other.calls) : (under system Γ).calls = (under other Γ).calls := by
  have entries : (under system Γ).calls.entry = (under other Γ).calls.entry := by
    funext q site body
    apply propext
    rw [entry_iff,entry_iff,eq]
  exact congrArg (fun entry => Hosting.Premises.CallReturn.Program.mk entry PEmpty.elim false) entries

end Relative

namespace Open

variable (A : ContextualPresentation) (Γ : List A.Fact)

abbrev inputs := Γ.map (fun x => (x,()))

abbrev label (x : A.Fact) (_ : Unit) := x
abbrev derivations := under (A.rules.inferences (label A)) (inputs A Γ)
abbrev firings := under (A.rules.firings (label A)) (inputs A Γ)

/-- Equality of traces includes the exact indices of used assumptions,
including repeats. -/
theorem trace_iff (x : A.Fact)
    (path : OrderedRuleSystem.Trace A.Fact Unit (Fin (inputs A Γ).length ⊕ A.rules.Site)) :
    (∃ p : (firings A Γ).Derivation x (), OrderedRuleSystem.Derivation.trace _ p = path) ↔
      ∃ q : (derivations A Γ).Derivation x (), OrderedRuleSystem.Derivation.trace _ q = path := by
  rw [← OrderedRuleSystem.walk_iff_derivation_trace,← OrderedRuleSystem.walk_iff_derivation_trace]
  exact Iff.of_eq (congrArg (fun calls => Hosting.Premises.CallReturn.Walk calls
    ⟨.call x,[]⟩ path ⟨.returned (),[]⟩)
      (same_calls (A.rules.firings (label A)) (inputs A Γ)
        (other := A.rules.inferences (label A)) (A.rules.calls_eq (label A))))

def Witness (x : A.Fact) : Prop :=
  ∃ (proof : (derivations A Γ).Derivation x ()) (run : (firings A Γ).Derivation x ()),
    OrderedRuleSystem.Derivation.trace _ proof = OrderedRuleSystem.Derivation.trace _ run

theorem witness_iff (x : A.Fact) :
    Witness A Γ x ↔ A.stage.source.Derives (· ∈ inputs A Γ) (x,()) := by
  change _ ↔ (inferenceTheory (A.rules.inferences (label A))).Derives (· ∈ inputs A Γ) (x,())
  rw [← under_iff,holds_iff_calls,← OrderedRuleSystem.nonempty_derivation_iff_leastModel]
  constructor
  · rintro ⟨p,_,_⟩
    exact ⟨p⟩
  · rintro ⟨p⟩
    obtain ⟨q,eq⟩ := (trace_iff A Γ x _).mpr ⟨p,rfl⟩
    exact ⟨p,q,eq.symm⟩

end Open

#print axioms under_iff
#print axioms Open.trace_iff
#print axioms Open.witness_iff

end Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation
