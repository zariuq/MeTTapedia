module

public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceDiagnostics
public import Mettapedia.GSLT.Compilation.Correctness.DependentSymbols
public import Mettapedia.GSLT.Compilation.ModuleAdmission

/-!
# Telescope admission across dependent readers

The two projections expose different grammar sorts but the same ordered
operation declarations. A malformed inductive block cannot supply a
data entry, a registered implementation, or an ordinary program. The
judgment reader checks the identical criterion at its lexical position.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedSource

open Mettapedia.GSLT.LanguageDef
open ModuleSource
open InductiveSyntax (Family)
open IndexedOperations.Corpus (InterfacePolicy Backend)
open IndexedInductive.OperationSource (DirectModule selectModule selectModule_exact)
open DependentFormation (Exposure ScopedBlock permitted permitted_iff
  projection asExpression asExpressions asModule)

variable {fs : List Family} {bs : List Block}

theorem exposed (x y : Exposure) (blocks : List Block) :
    (blocks.flatMap (projection x)).flatMap Block.operationRows =
      (blocks.flatMap (projection y)).flatMap Block.operationRows := by
  induction blocks with
  | nil => rfl
  | cons b blocks ih =>
    simp only [List.flatMap_cons,List.flatMap_append,ih]
    congr 1
    cases b <;> try rfl
    cases x <;> cases y <;> simp [projection,Exposure.sorts] <;> split <;> rfl

mutual
theorem exposed_expression (x y : Exposure) (e : ModuleSource.Expr) :
    (asExpression x e).operationRows = (asExpression y e).operationRows := by
  cases e with
  | ref => rfl
  | apply f es => exact exposed_arguments x y es
  | letIn n a b | join a b =>
    exact congrArg₂ List.append (exposed_expression x y a) (exposed_expression x y b)
  | extend base rows =>
    cases base with
    | none => exact exposed x y rows
    | some e => exact congrArg₂ List.append (exposed_expression x y e) (exposed x y rows)
termination_by sizeOf e

theorem exposed_arguments (x y : Exposure) (es : List ModuleSource.Expr) :
    ModuleSource.Expr.argumentOperations (asExpressions x es) =
      ModuleSource.Expr.argumentOperations (asExpressions y es) := by
  cases es with
  | nil => rfl
  | cons e es => exact congrArg₂ List.append (exposed_expression x y e) (exposed_arguments x y es)
termination_by sizeOf es
end

theorem exposed_module (x y : Exposure) (m : ModuleData) :
    (asModule x m).operationRows = (asModule y m).operationRows := by
  simp only [ModuleSource.Module.operationRows,asModule,List.flatMap_map]
  apply congrArg₂ List.append
  · exact congrArg (fun f => m.theories.flatMap f) (funext fun t => exposed_expression x y t.body)
  · cases m.entry with
    | none => rfl
    | some pair => exact exposed_arguments x y pair.2

private theorem registered_input {m : ModuleData} {policy : InterfacePolicy}
    {s : IndexedOperations.Corpus.Selection} (ok : IndexedOperations.Corpus.installWith policy m = some s) :
    ∃ src b, IndexedOperations.select m = some src ∧ src.core = Backend.core b := by
  cases origin : s.origin with
  | registered =>
    obtain ⟨_,_,src,b,read,_,eq,_⟩ := IndexedOperations.Corpus.default_provenance ok origin
    exact ⟨src,b,read,eq⟩
  | authored =>
    have known := IndexedOperations.Corpus.checked_effective ok
    rw [IndexedOperations.Corpus.authored_source ok origin] at known
    simp only [IndexedOperations.Corpus.registered,Option.bind_eq_bind,Option.bind_eq_some_iff] at known
    obtain ⟨src,read,b,found,_⟩ := known
    exact ⟨src,b,read,IndexedOperations.Corpus.identified found⟩

private theorem family_at {owner label : String} {src : IndexedOperations.Source}
    (inside : Block.inductives fs ∈ bs)
    (read : IndexedOperations.select (direct owner label bs) = some src) :
    fs = src.core.families := by
  obtain ⟨core,selected,rfl⟩ := Option.map_eq_some_iff.mp read
  let kept := bs.filter fun block => match block with | .operations _ => false | _ => true
  let rows : List Block := match kept with
    | [.inductives ds] => [Block.inductives ds,Block.rewrites []]
    | other => other
  have included : Block.inductives fs ∈ kept := List.mem_filter.mpr ⟨inside,rfl⟩
  have occurs : Block.inductives fs ∈ rows := by
    unfold rows
    cases same : kept with
    | nil => rw [same] at included; cases included
    | cons b rest =>
      rw [same] at included
      cases rest with
      | nil =>
        obtain rfl := List.mem_singleton.mp included
        exact List.mem_cons_self
      | cons => cases b <;> exact included
  change selectModule (direct owner label rows) = some core at selected
  have restored := selectModule_exact _ _ selected
  simp only [DirectModule.assemble,direct,ModuleSource.Module.mk.injEq,Theory.mk.injEq,
    List.cons.injEq,ModuleSource.Expr.extend.injEq] at restored
  have eq : [Block.inductives core.families,.rewrites core.rules] = rows :=
    restored.2.2.1.1.2.2.2
  rw [← eq] at occurs
  simpa using occurs

theorem registered_scoped {owner label : String} {policy : InterfacePolicy}
    {s : IndexedOperations.Corpus.Selection} (inside : Block.inductives fs ∈ bs)
    (ok : IndexedOperations.Corpus.installWith policy (direct owner label bs) = some s) :
    ScopedBlock fs := by
  obtain ⟨src,b,read,core⟩ := registered_input ok
  rw [family_at inside read,core,← permitted_iff]
  cases b <;> decide +kernel

theorem review_refusal (lib : Library) (owner label : String) (application : ApplicationPolicy)
    (inside : Block.inductives fs ∈ bs) (bad : ¬ ScopedBlock fs) :
    DependentFormation.review lib (direct owner label bs) application = .unavailable := by
  unfold DependentFormation.review DependentFormation.resolveEntry
  cases seen : DependentFormation.select lib (direct owner label bs) application with
  | error _ => rfl
  | ok pair => exact (selection_refusal lib owner label application .declarations inside bad ⟨_,seen⟩).elim

theorem module_refusal (lib : Library) (owner label : String) (application : ApplicationPolicy)
    (policy : InterfacePolicy) (inside : Block.inductives fs ∈ bs) (bad : ¬ ScopedBlock fs) :
    ¬ ∃ p, ModuleAdmission.prepare policy lib (direct owner label bs) application = .ok p := by
  rintro ⟨p,h⟩
  cases p with
  | ordinary entry =>
    have ordinary := (ModuleAdmission.ordinary_iff (application := application) ..).mp h
    unfold ModuleProgram.read at ordinary
    exact ordinary_refusal lib owner label application inside _ ⟨_,ordinary⟩
  | indexed s =>
    have backend := ((ModuleAdmission.indexed_iff (application := application) ..).mp h).2
    exact bad (registered_scoped inside backend)
  | indexedData d =>
    have reviewed := ((ModuleAdmission.indexedData_iff (application := application) ..).mp h).2.2
    rw [review_refusal _ _ _ _ inside bad] at reviewed
    contradiction

open DependentJudgments (assemble)
open DependentJudgments.ConstructorNames (add history final_state)
open JudgmentTelescopes (Section)

theorem registry_scoped {before after} (ok : add before (.objects (.inductives fs)) = .ok after) :
    ScopedBlock fs := by
  apply (permitted_iff _).mp
  by_contra bad
  simp [add,bad,throw,throwThe,MonadExceptOf.throw,bind,Except.bind] at ok

theorem judgment_refusal {parts : List Section}
    (inside : Section.objects (.inductives fs) ∈ parts) (bad : ¬ ScopedBlock fs) :
    ¬ ∃ e, assemble parts = .ok e := by
  rintro ⟨e,good⟩
  unfold assemble at good
  obtain ⟨_,seen,_⟩ := Except.bind_eq_ok good
  unfold DependentJudgments.ConstructorNames.prepare at seen
  split at seen
  · contradiction
  · rename_i xs views ran
    have result := (final_state _ _ ran).1
    obtain ⟨left,right,rfl⟩ := List.append_of_mem inside
    rw [List.foldlM_append] at result
    obtain ⟨_,_,suffix⟩ := Except.bind_eq_ok result
    rw [List.foldlM_cons] at suffix
    obtain ⟨_,step,_⟩ := Except.bind_eq_ok suffix
    exact bad (registry_scoped step)

theorem Clash.module_refused {issue : Clash} {m : ModuleData} (h : issue.directEntry m)
    (lib : Library) (application : ApplicationPolicy) (policy : InterfacePolicy) :
    ¬ ∃ p, ModuleAdmission.prepare policy lib m application = .ok p := by
  obtain ⟨_,_,_,_,rfl,inside,bad⟩ := located h
  exact module_refusal _ _ _ _ _ inside bad

#print axioms exposed_module
#print axioms registered_scoped
#print axioms review_refusal
#print axioms module_refusal
#print axioms judgment_refusal
#print axioms Clash.module_refused

end Mettapedia.GSLT.Compilation.Correctness.IndexedSource
