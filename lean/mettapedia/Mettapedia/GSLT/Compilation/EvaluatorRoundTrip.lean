module

public import Mettapedia.GSLT.Compilation.DerivedEvaluator

/-! # The dispatcher's backend choice survives serialization

The module comparison used by the export command also determines which
backend the dispatcher actually selects, the full sequence of its clauses,
and any compiler refusal. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DerivedEvaluator
open Mettapedia.OSLF.MeTTaIL.Syntax

private def rebase (entry : ModuleProgram.Entry) {ty : TypeExpr} (out : ModuleProgram.Output ty) :
    ModuleProgram.Output ty := ⟨entry,out.clauses⟩

private theorem standard_map {a b : ModuleProgram.Entry} (same : samePresentation a b = true)
    (ty : TypeExpr) (names : List String) :
    a.compileAt ty names = (b.compileAt ty names).map (rebase a) := by
  obtain ⟨lang,sigs⟩ := of_decide_eq_true same
  unfold ModuleProgram.Entry.compileAt
  simp only [lang,sigs]
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

private theorem forward_map {a b : ModuleProgram.Entry} (same : samePresentation a b = true) (ty : TypeExpr) :
    Uniform.DeclaredRewriteRules.compileAt? a ty = (Uniform.DeclaredRewriteRules.compileAt? b ty).map (rebase a) := by
  obtain ⟨lang,_⟩ := of_decide_eq_true same
  unfold Uniform.DeclaredRewriteRules.compileAt?
  rw [lang]
  cases ty <;> first | rfl | (dsimp only; split <;> simp [Function.comp_def,rebase])

def backendClauses {entry : ModuleProgram.Entry} {ty : TypeExpr} {names : List String} (i : Installed entry ty names) :=
  (i.backend,i.target.clauses)

private theorem calculation (entry : ModuleProgram.Entry) (ty : TypeExpr) (names : List String) :
    (install entry ty names).map backendClauses =
      match entry.compileAt ty names with
      | .ok out => .ok (.uniform,out.clauses)
      | .error reason => match Uniform.DeclaredRewriteRules.compileAt? entry ty with
        | some out => .ok (.forwardDeclarations,out.clauses)
        | none => .error reason := by
  unfold install
  split
  · rename_i out h
    change Except.ok (Backend.uniform,out.clauses) = _
    rw [h]
  · rename_i reason h
    split
    · rename_i out f
      change Except.ok (Backend.forwardDeclarations,out.clauses) = _
      rw [h,f]
    · rename_i f
      change Except.error reason = _
      rw [h,f]

theorem selection_eq {a b : ModuleProgram.Entry} (same : samePresentation a b = true)
    (ty : TypeExpr) (names : List String) :
    (install a ty names).map backendClauses = (install b ty names).map backendClauses := by
  rw [calculation,calculation,standard_map same,forward_map same]
  cases b.compileAt ty names <;> cases Uniform.DeclaredRewriteRules.compileAt? b ty <;> rfl

end Mettapedia.GSLT.Compilation.DerivedEvaluator
