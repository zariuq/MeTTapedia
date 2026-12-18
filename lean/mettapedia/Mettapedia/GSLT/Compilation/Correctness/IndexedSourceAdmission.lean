module

public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceClauses

/-!
# Reading an indexed module application

The selection may supply a path and actual arguments. Without one it
uses the application written at the end of the module. All imported
declarations are resolved in the same library as that application.

Fold notation is a separate choice of reader. In particular, declaring
an operation called Apply does not give it the meaning of application.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedSource

open Mettapedia.GSLT.LanguageDef
open ModuleSource (ApplicationPolicy ModuleData applyTheory)
open DependentFormation (imports asModule asExpressions)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

def Notation.folds : Notation := {applications := [("Apply",1),("Apply3",3)]}

def prepare (lib : Library) (m : ModuleData) (pick : Option Choice := none)
    (policy : ApplicationPolicy := .staticInclusion) (forms : Notation := .folds) :
    Except String Program :=
  match select lib m pick policy with
  | .error .requiresIndexedAdmission => .error "ill-scoped indexed block or constructor result"
  | .error other => .error (reprStr other)
  | .ok (owner,value) =>
    match resolve ⟨owner,value⟩ with
    | .error msg => .error msg
    | .ok e => compile e forms e.allowance

def prepareAt (lib : Library) (m : ModuleData) (name : String)
    (policy : ApplicationPolicy := .staticInclusion) (forms : Notation := .folds) :
    Except String Program :=
  prepare lib m (some ([name],[])) policy forms

variable {lib : Library} {m : ModuleData} {pick : Option Choice}
  {policy : ApplicationPolicy} {forms : Notation} {p : Program}

theorem prepared (ok : prepare lib m pick policy forms = .ok p) :
    select lib m pick policy = .ok (p.entry.owner,p.entry.value) ∧
      resolve p.entry.toSource = .ok p.entry ∧ p.forms = forms ∧ p.fuel = p.entry.allowance := by
  unfold prepare at ok
  split at ok
  · cases ok
  · cases ok
  · rename_i owner value selected
    split at ok
    · cases ok
    · rename_i e registered
      obtain ⟨entry,notationEq,budget⟩ := compiled _ _ _ ok
      have same := resolved registered
      rw [entry,same]
      exact ⟨selected,registered,notationEq,budget⟩

theorem application (ok : prepare lib m pick policy forms = .ok p) :
    ∃ (path : ModuleSource.Path) (xs : List ModuleSource.Expr),
      (choose m pick).entry = some (path,xs) ∧
      applyTheory (imports .grammar lib) (asModule .grammar (choose m pick)) path
        (asExpressions .grammar xs) policy =
        .ok (p.entry.owner,p.entry.value) :=
  DependentFormation.select_iff.mp (prepared ok).1

theorem assembled (ok : prepare lib m pick policy forms = .ok p) :
    CoherentInterpretations.ReplacementSource.Built p.entry.value :=
  provenance (prepared ok).1

theorem Program.field_calls (program : Program) (i : program.entry.program.Index)
    {n : Nat} (Γ : Tower.Ctx n) (σ : Sub Tower.Head (program.entry.program.profile i).arity n) :
    ∃ u, ∃ level : program.entry.rules.isUniverse u,
      (∃ children, JudgmentCalls.returns (DependentFormation.layout program.entry.program)
        (DependentFormation.root program.entry.program i Γ σ)
        (.node (DependentFormation.root program.entry.program i Γ σ)
          ⟨DependentFormation.requirements program.entry.program i Γ σ u,.apply i Γ σ u level⟩ children)) ↔
      FormationSensitive.CtxMor program.entry.rules
        (program.entry.program.profile i).arguments Γ σ :=
  program.entry.field_calls (program.entry.formed program.complete) i Γ σ

/-- This diagnostic has semantic force independently of the search
allowance. No proposal of evidence can type the endpoint at the
displayed rigid index. -/
theorem rigid_refusal {e : Entry} {n : Nat} {x a : Expr n}
    (different : DependentFormation.mismatchAt e.registration x a)
    (Γ : Tower.Ctx n) : ¬ ∃ h, e.verify Γ x a h := by
  rw [e.verify_iff]
  exact DependentFormation.mismatchAt_refutes different Γ

#print axioms application
#print axioms assembled
#print axioms Program.field_calls
#print axioms rigid_refusal

end Mettapedia.GSLT.Compilation.Correctness.IndexedSource
