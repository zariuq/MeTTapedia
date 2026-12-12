module

public import Mettapedia.GSLT.Compilation.Correctness.FilteredExecution

/-!
# Internal conversion and conditions of equations

The language generates its equivalence using literal proofs of the
conditions. A rewrite can cite that equivalence at its premise boundaries.
Even the same child request can have different answers at these two
positions. The explicit equational reading never changes which equations
the language generates.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ConditionalCalls

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ScopedContexts
open ScopedPremiseCorrespondence.ToTransform
open ScopedPremiseCorrespondence.Controls (atom)
open EquationFirings (Fires declare)
open CallConversion (application conversion)

variable (env : Engine.RelationEnv) (lang : LanguageDef)

abbrev Written (select : Nat → Bool) :=
  Focused select (Returned (translate env lang)) (literal (translate env lang))

abbrev Converted (select : Nat → Bool) :=
  let lib := PathsModulo.compile env lang
  Focused select (converted (conversion lib) lib.image) (modulo (conversion lib) lib.image)

/-- Reusing a literal proof under conversion preserves its witness
even if the two evaluators selected different congruence sites. -/
theorem reuse {a s w t} (b : Nat → Bool) (proof : Written env lang a s w t) :
    Converted env lang b s w t := by
  apply (modulo_iff env lang b _ s t w).mpr
  exact stepValid_equational_of_presentation _ w ((literal_iff env lang a s t w).mp proof)

theorem agree (a b : Nat → Bool) (free : lang.isEquationFree = true) (s w t) :
    Converted env lang b s w t ↔ Written env lang a s w t := by
  refine ⟨?_,reuse env lang b⟩
  intro h
  apply (literal_iff env lang a s t w).mpr
  have same := (modulo_iff env lang b (conversion (PathsModulo.compile env lang)) s t w).mp h
  rw [CallConversion.conversion_eq] at same
  exact stepValid_presentation_of_equational
    (fun _ _ => equivalent_iff_eq_of_isEquationFree free) w same

/-- Conversion may be enabled for an entire positive path without
altering any of its intermediate terms. An equation application keeps
its own proof of the conditions. -/
theorem lift_run {a s t} (b : Nat → Bool)
    (h : FilteredExecution.Stage.Run ⟨lang,env,.presentation⟩ a s t) :
    FilteredExecution.Stage.Run ⟨lang,env,.equational⟩ b s t := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih =>
    refine .tail ih ?_
    rcases edge with ⟨w,step⟩|equation
    · exact .inl ⟨w,reuse env lang b step⟩
    · exact .inr equation

namespace Examples

open CallConversion.Examples (aliasLaw first second exampleProof)

def granted : Equation :=
  ⟨"Granted", [], [.congruence (atom "B") (atom "C")], atom "Good", atom "B", none⟩
def denied : Equation :=
  ⟨"Denied", [], [.congruence (atom "Ask") (atom "Done")], atom "Bad", atom "B", none⟩

def language := LanguageDef.ofCore "Conditions" [] [] [aliasLaw,granted,denied] [first,second]
abbrev emptyEnv := Engine.RelationEnv.empty
abbrev lib := PathsModulo.compile emptyEnv language

theorem converted_child : application lib (atom "Ask") (atom "Done") := by
  have same : Equivalent emptyEnv language (atom "A") (atom "B") := by
    refine .rel _ _ (.inContext .hole (redex := atom "A") (contractum := atom "B") (.inl ?_))
    exact .forward (equation := aliasLaw) (initial := []) (final := []) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (.nil _)
  apply (CallConversion.application_iff emptyEnv language _ _).mpr
  refine ⟨exampleProof, .equationalRule (rule := second) (final := [])
    (by decide +kernel) (by decide +kernel) (.equationalCons ?_ (.equationalNil _)) (by decide +kernel)⟩
  exact .equationalStep (source := atom "A") (target := atom "C") (by rfl)
    (by decide +kernel) same (.equationalRule (rule := first) (final := []) (target := atom "C")
      (by decide +kernel) (by decide +kernel) (.equationalNil _) (by decide +kernel))
    (.refl _) ⟨_, .refl _, by decide +kernel⟩ (by decide +kernel)

theorem literal_stuck (t : Pattern) : ¬ Step emptyEnv language (atom "Ask") t := by
  have bound : enough emptyEnv language 1 (atom "Ask") = true := by decide +kernel
  rw [step_iff_mem_of_enough bound]
  have no : stepsAt emptyEnv language 1 (atom "Ask") = [] := by decide +kernel
  simp [no]

theorem good : Fires lib.image (declare granted).forward 0 (atom "Good") (atom "B") :=
  ⟨1,by decide +kernel⟩

/-- Even at unbounded search depth the negative guard cannot obtain a
literal proof. In particular it cannot reuse the converted proof above. -/
theorem denied_condition (sites : Pattern) (ws : List Witness) (final : Bindings) :
    ¬ PremisesValid emptyEnv language sites [] denied.premises ws final := by
  intro valid
  change PremisesValid _ _ _ _ [.congruence (atom "Ask") (atom "Done")] _ _ at valid
  cases valid with
  | cons h _ =>
    cases h with
    | base base _ => contradiction
    | step ends read step _ _ =>
      cases Option.some.inj ends
      cases Option.some.inj read
      exact literal_stuck _ ⟨_,step⟩

private theorem blocked (r : RewriteRule) (s : Pattern)
    (guarded : r.premises = denied.premises)
    (closed : matchPattern r.left s = [[]]) (d : Nat) (t : Pattern) :
    ¬ Fires lib.image (EquationFirings.ordinary r) d s t := by
  intro fired
  obtain ⟨initial,matchLeft,final,ws,checked,_⟩ :=
    (EquationFirings.ordinary_iff emptyEnv language r _ _ _).mp fired
  rw [closed,List.mem_singleton] at matchLeft
  subst initial
  rw [guarded] at checked
  exact denied_condition _ ws final checked

theorem denied_forward (d : Nat) (t : Pattern) :
    ¬ Fires lib.image (declare denied).forward d (atom "Bad") t :=
  blocked (ScopedEquationExecution.orientedRule denied .forward) (atom "Bad")
    rfl (by decide +kernel) d t

theorem denied_reverse (d : Nat) (t : Pattern) :
    ¬ Fires lib.image (declare denied).reverse d (atom "B") t :=
  blocked (ScopedEquationExecution.orientedRule denied .reverse) (atom "B")
    rfl (by decide +kernel) d t

#print axioms denied_forward
#print axioms denied_reverse

#print axioms converted_child
#print axioms literal_stuck
#print axioms good

end Examples

#print axioms reuse
#print axioms agree
#print axioms lift_run

end Mettapedia.GSLT.Compilation.Correctness.ConditionalCalls
