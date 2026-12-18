module

public import Mettapedia.Languages.Lean.KernelModule.DeclarationOutput
public import Mettapedia.Languages.Lean.Spec.Literals

/-!
# Inference at literal constructors

Under the Prelude signatures, inference can fail to compute a constructor's
type. When it computes one, the final comparison in literal inference
agrees. The statement concerns the constructor forms at their callers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

variable {E : Env} {U fuel : Nat} {ext : Bool} {s : Lean.DefinitionSafety}
  {Γ : List LocalDecl} {A T : Expr} {n : Lean.Name}

private theorem DeclaredAs.inferred (decl : DeclaredAs E s n 0 T)
    (answer : infer ext E U s fuel Γ (.const n []) = some A) : A = T := by
  obtain ⟨ci, lookup, _, count, type⟩ := decl
  cases fuel with
  | zero => contradiction
  | succ f =>
    simp only [infer, lookup] at answer
    split at answer
    · next valid =>
      have scope := valid.2.1
      rw [count, type] at scope
      rw [type, show ([] : List Lean4Lean.VLevel) = Lean4Lean.VLevel.params 0 from rfl,
        Expr.LevelWF.instL_params scope] at answer
      exact (Option.some.inj answer).symm
    · contradiction

private theorem DeclaredAs.applied {x : Expr} {result : Lean.Name}
    (decl : DeclaredAs E s n 0 (.forallE T (.const result [])))
    (answer : infer ext E U s fuel Γ (.app (.const n []) x) = some A) :
    A = .const result [] := by
  cases fuel with
  | zero => contradiction
  | succ f =>
    simp only [infer] at answer
    split at answer
    · next domain body fn =>
      obtain ⟨rfl, rfl⟩ := Expr.forallE.inj (decl.inferred fn)
      split at answer
      · exact (Option.some.inj answer).symm
      · contradiction
    · contradiction

/-- Each constructor expression paired with the target at its literal comparison. -/
def literalComparison : Lean.Literal → Expr × Expr
  | .natVal n => (natLitToConstructor n, .const natName [])
  | .strVal str => (strLitToConstructor str, .const stringName [])

/-- Reading a constructor can yield only the declared answer. -/
theorem PreludeLiterals.inferred {lit : Lean.Literal} (pre : PreludeLiterals E s)
    (answer : infer ext E U s fuel Γ (literalComparison lit).1 = some A) :
    A = (literalComparison lit).2 := by
  cases lit with
  | natVal n =>
    cases n with
    | zero => exact pre.natZero.inferred answer
    | succ n => exact pre.natSucc.applied answer
  | strVal str => exact pre.stringOfList.applied answer

end Mettapedia.Languages.Lean.Spec

namespace Mettapedia.Languages.Lean.KernelModule.DerivedAnswer

open Mettapedia.Languages.Lean.Spec

/-- A successful inference of a literal constructor and the comparison of
that answer to the expected type cannot lead to the mismatch branch. -/
theorem literal_test {h : Host} {k f g e a b out : KVal}
    {K : Setting} {fuel : Nat} {Γ : List LocalDecl} {lit : Lean.Literal}
    (pre : PreludeLiterals K.E K.safety)
    (setting : Read.kx h k = some K) (budget : Read.num f = some fuel)
    (scope : Read.ctx h g = some Γ) (term : Read.expr h e = some (literalComparison lit).1)
    (target : Read.expr h b = some (literalComparison lit).2)
    (answer : DerivedAnswer h "chk.infer" [k,f,g,e] (.app (.atom "opt.some") a))
    (test : DerivedAnswer h "e.eqB" [a,b] out) :
    Read.bool out = some true := by
  have result := answer.read rfl
  rw [Infer.Heads.chkInfer (S := specs h) (h := h) (F := formers h)] at result
  have ok := result K fuel Γ _ setting budget scope term
  simp only [Read.opt, Option.map_eq_some_iff] at ok
  obtain ⟨A, read, inferred⟩ := ok
  obtain rfl := pre.inferred inferred.symm
  have compared := test.read rfl
  rw [Term.Heads.eEqB (S := specs h) (h := h)] at compared
  exact (compared _ _ read target).trans (congrArg some (Expr.eqB_iff.mpr rfl))

/-- The prelude's string declaration excludes the missing-record branch. -/
theorem string_present {h : Host} {e n : KVal} {E : Env} {s : Lean.DefinitionSafety}
    (pre : PreludeLiterals E s) (env : Read.env h e = some E)
    (name : Read.name h n = some stringName) :
    ¬ DerivedAnswer h "env.lookup" [e,n] (.atom "opt.none") := by
  intro answer
  have lookup := answer.read rfl
  rw [Consts.Heads.envLookup (S := specs h) (h := h)] at lookup
  obtain ⟨ci, present, _⟩ := pre.string
  have missing := Option.some.inj (lookup E stringName env name)
  rw [present] at missing
  contradiction

#print axioms PreludeLiterals.inferred
#print axioms literal_test
#print axioms string_present

end Mettapedia.Languages.Lean.KernelModule.DerivedAnswer
