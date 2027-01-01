module

public import Mettapedia.OSLF.MeTTaIL.LinearOccurrences
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations

/-!
# Linear equations with declared dependencies

On a linear input there is only one possible determining occurrence
of each variable. Reconciliation may supply new variables on the
other side of the equation. It can never override an input capture.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.EquationClosure

open Syntax RuleBinding ScopedRuleMatching ScopedEquationExecution
open ContextualMatching (linear_solutions)

variable {r : RewriteRule} {decl : RuleBindingSpec} {d : Nat} {s t : Pattern}

theorem preserved_reduct {a b : Assignment}
    (extendsInput : ∀ x v, lookup a x = some v → lookup b x = some v)
    (value : reduct? r decl d b = some t) : reduct? r decl d (a ++ b) = some t := by
  refine (instantiateAt?_congr r decl d .right [] 0 _ _ _ ?_).trans value
  intro x _
  unfold lookup
  rw [List.find?_append]
  cases found : a.find? (fun p => p.1 == x) with
  | none => rfl
  | some entry =>
    have old : lookup a x = some entry.2 := by simp [lookup,found]
    exact (extendsInput x _ old).symm

def LinearDeclaration (e : Equation) (dir : Orientation) :=
  readsRaw e = false ∧ needsAssignment .schematic (orientedRule e dir) = false ∧
  (orientedRule e dir).left.freeFvarNames.Nodup

variable {env : Engine.RelationEnv} {l : LanguageDef.Source} {T : Theory} {e : Equation} {dir : Orientation}

theorem keeps_inputs (ok : LinearDeclaration e dir)
    (valid : Instance .schematic env l T e dir d s t) :
    let rule := orientedRule e dir
    ∃ b, rule.bindings = some b ∧
      ∃ captured ∈ matchRuleAt rule b d s, ∃ extra, reduct? rule b d (captured ++ extra) = some t := by
  unfold Instance at valid
  simp only [ok.1,ok.2.1,Bool.false_eq_true,ite_false] at valid
  obtain ⟨b,decl,_,_,_,captured,match',actual,guards,out⟩ := valid
  rw [captures, linear_solutions _ _ _ _ _ ok.2.2] at match'
  refine ⟨b,decl,captured,match',actual,preserved_reduct ?_ out⟩
  split at guards
  · subst actual
    exact fun _ _ h => h
  · obtain ⟨_,_,_,agree⟩ := guards
    exact fun _ _ h => (root_preserves_capture h agree).1

theorem declared_first (ok : LinearDeclaration e dir) (empty : e.premises = [])
    (valid : Instance .schematic env l T e dir d s t) {U : Theory} :
    Instance .literal env l U e dir d s t := by
  unfold Instance at valid ⊢
  simp only [ok.1,ok.2.1,needsAssignment_literal,Bool.false_eq_true,ite_false,
    orientedRule_premises,empty,List.isEmpty_nil,ite_true] at valid ⊢
  obtain ⟨b,decl,adm,src,dst,captured,hit,rest⟩ := valid
  rw [captures, linear_solutions _ _ _ _ _ ok.2.2] at hit
  exact ⟨b,decl,adm,src,dst,captured,hit,rest⟩

/-- With no premises the first fixed-input layer is already exact,
including both directions and contextual closure. -/
theorem linear_declared_iff (empty : UnconditionalEquations l)
    (ok : ∀ e ∈ l.equations, ∀ dir, LinearDeclaration e dir) :
    Equivalent env l s t ↔ OnePass.Equivalent env l s t := by
  refine ⟨?_,literal_inclusion env l empty⟩
  unfold Equivalent
  rw [equivalentSetoid_unconditional env l empty]
  change _ → (OnePass.equivalentSetoid env l).r s t
  rw [← first_layer]
  intro eq
  refine Relation.EqvGen.mono ?_ _ _ eq
  rintro _ _ ⟨c,h | ⟨e,m,dir,k,valid⟩⟩
  · exact .apply c (.inl h)
  · exact .apply c (.inr ⟨e,m,dir,k,declared_first (ok _ m dir) (empty _ m) valid⟩)

#print axioms keeps_inputs
#print axioms linear_declared_iff

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.EquationClosure
