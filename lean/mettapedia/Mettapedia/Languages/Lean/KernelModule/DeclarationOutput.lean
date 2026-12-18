module

public import Mettapedia.Languages.Lean.KernelModule.CheckedCallRules

/-!
# Updating the environment from a checked declaration

The checker returns the records, the equations and whether this declaration
installs the quotient. Each answer comes from the same input declaration.
Together with acceptance, they determine the exact new environment. The
quotient flag records past admissions, including when a later declaration
introduces no quotient of its own.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

/-- An answer derived in the original theory or in its checked comparison extension. -/
inductive DerivedAnswer (h : Host) (name : String) (args : List KVal) (result : KVal) : Prop where
  | original {facts : Facts} (host : HostOK (hostRelations h) facts)
      (answer : Returns facts name args result)
  | extended {facts : CheckedCalls.SourceFacts} (host : HostOK (hostRelations h) facts)
      (answer : CheckedCalls.Observed facts name args result)

namespace DerivedAnswer

variable {h : Host} {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}

/-- For a head kept by the extension both derivations have the same reading. -/
theorem read {name : String} {args : List KVal} {result : KVal}
    (proof : DerivedAnswer h name args result)
    (kept : CheckedCalls.meanings h name = specs h name) : specs h name args result := by
  cases proof with
  | original host answer => exact answer.sound host
  | extended host answer => rw [← kept]; exact answer.sound host

/-- The quotient test classifies the current declaration. -/
theorem quotient_test {d out : KVal} {D : Decl}
    (proof : DerivedAnswer h "decl.isQuot" [d] out) (input : Read.decl h d = some D) :
    Read.bool out = some D.isQuot := by
  have result := proof.read rfl
  rw [DeclData.Heads.declIsQuot (S := specs h) (h := h)] at result
  exact result D input

/-- All four answers at the declaration together give a typed admission,
the equations of the next stage and the unique direction in which a
quotient installation can change its status. -/
theorem declaration {req : Request} {prior records : List ConstInfo} {q install : Bool}
    {old extra : List Equation} {ops : List NatLitArith.NatOp} {fuel : Nat} {D : Decl}
    {eqs : Equation → Prop} {is eq flag : KVal}
    (input : Request.Reads h req ext pg policy (envOf prior q) old ops fuel D)
    (accepted : DerivedAnswer h "decl.check" req.inputs (.atom "bool.t"))
    (infos : DerivedAnswer h "decl.infos" [req.decl] is)
    (equations : DerivedAnswer h "decl.eqns" [req.decl] eq)
    (quotient : DerivedAnswer h "decl.isQuot" [req.decl] flag)
    (readInfos : Read.cis h is = some records) (readEqns : Read.eqns h eq = some extra)
    (readQuot : Read.bool flag = some install)
    (rules : ∀ df ∈ old, eqs df)
    (licensed : ∀ U s, ∀ op ∈ ops, op.Family ext pg (envOf prior q) eqs U s) :
    TypedDeclStep ext pg policy (envOf prior q, eqs)
        (envOf (records.reverse ++ prior) (q || install), D.eqs eqs) ∧
      (∀ df ∈ old ++ extra, D.eqs eqs df) ∧
      (install = true → q = false ∧ D = .quotDecl) := by
  have ci := infos.read rfl
  have laws := equations.read rfl
  rw [DeclData.Heads.declInfos (S := specs h) (h := h)] at ci
  rw [DeclData.Heads.declEqns (S := specs h) (h := h)] at laws
  have infoEq := Option.some.inj (readInfos.symm.trans (ci D input.declaration))
  have lawsEq := Option.some.inj (readEqns.symm.trans (laws D input.declaration))
  have quotEq := Option.some.inj (readQuot.symm.trans (quotient.quotient_test input.declaration))
  have checked := accepted.read rfl
  rw [Declarations.Heads.declCheck (S := specs h) (h := h) (F := formers h)] at checked
  have ok : checkDecl ext pg policy (envOf prior q) old ops fuel D = true :=
    (Option.some.inj (checked ext pg policy _ old ops fuel D input.extension input.guardPolicy
      input.admission input.environment input.equations input.arithmetic input.budget
      input.declaration)).symm
  rw [infoEq, lawsEq, quotEq, ← Decl.env_envOf]
  refine ⟨checkDecl_sound rules licensed ok, Decl.eqns_sound rules D, ?_⟩
  intro flagOn
  cases D <;> try contradiction
  exact ⟨by cases q <;> simp_all only [checkDecl, envOf, Bool.not_true, Bool.false_and], rfl⟩

/-- A later assumption, theorem or block cannot undo a quotient declaration. -/
theorem no_reset {E F : Env} {old later : Equation → Prop}
    (installed : E.quotInit = true) (missing : F.quotInit = false) :
    ¬ TypedDeclStep ext pg policy (E, old) (F, later) := by
  intro step
  exact Bool.false_ne_true (missing.symm.trans (step.le.quotInit installed))

#print axioms quotient_test
#print axioms declaration
#print axioms no_reset

end DerivedAnswer

end Mettapedia.Languages.Lean.KernelModule
