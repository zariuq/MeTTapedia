module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedObjects

/-! # Source constructor ports and readback after an indexed replacement -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedFocusReadback
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL.Syntax
open LanguageDef.BindingSyntax
open ScopedElaboration.SchemaElaboration ScopedElaboration.TargetReification
open ScopedEncoding (argumentsAt assembleArguments)
open EvaluationScopedSchemaTerms (Family toFamilyArgs toListSchema toListArgs object)
variable {l : LanguageDef.Source} {r : RewriteRule} {d : RuleBindingSpec}
abbrev Sig (l : LanguageDef.Source) (r : RewriteRule) (d : RuleBindingSpec) := Family (signatureOf l) (ScopedElaboration.metaArities r d)

structure Port (a : List TypeExpr × TypeExpr) where
  param : TermParam
  scope : ParameterScope param a.1 a.2

def port : ∀ {P A}, ParameterScopes P A → (i : Fin A.length) → Port (A.get i)
  | _,_,.nil,i => Fin.elim0 i
  | _,_,.cons a as,i => Fin.cases ⟨_,a⟩ (fun j => port as j) i

theorem port_param : ∀ {P A} (ss : ParameterScopes P A) (i : Fin A.length), P[i.val]? = some (port ss i).param
  | _,_,.nil,i => Fin.elim0 i
  | _,_,.cons _ as,i => Fin.cases rfl (fun j => port_param as j) i

theorem params_length : ∀ {P A}, ParameterScopes P A → P.length = A.length
  | _,_,.nil => rfl
  | _,_,.cons _ as => congrArg Nat.succ (params_length as)

theorem port_simple {slot : List TypeExpr × TypeExpr} (p : Port slot) {name : String} {ty : TypeExpr}
    (simple : p.param = .simple name ty) : slot = ([],ty) ∧ ∀ t, p.scope.wrap t = t := by
  obtain ⟨bs,k⟩ := slot
  obtain ⟨_,scope⟩ := p
  cases scope <;> cases simple
  exact ⟨rfl,fun _ => rfl⟩

abbrev readArgs {P A Γ} (ss : ParameterScopes P A) (xs : Args (Sig l r d) A Γ) :=
  readbackConstructorArguments (language := l) (rule := r) (spec := d) ss (toListArgs xs)

theorem readArgs_ofFn : ∀ {P A Γ} (ss : ParameterScopes P A) (xs : Args (Sig l r d) A Γ),
    readArgs ss xs = List.ofFn (fun i => (port ss i).scope.wrap (readback (toListSchema (argumentsAt xs i))))
  | _,_,_,.nil,.nil => rfl
  | _,_,_,.cons sc ss,.cons x xs => by
    change sc.wrap (readback (toListSchema x)) :: readArgs ss xs = _
    rw [List.ofFn_succ,readArgs_ofFn ss xs]
    rfl

theorem actual_port : ∀ {P A Γ} (ss : ParameterScopes P A) (xs : Args (signatureOf l) A Γ) (i : Fin A.length),
    (eraseConstructorArguments ss xs)[i.val]? = some ((port ss i).scope.wrap (erase (argumentsAt xs i)))
  | _,_,_,.nil,.nil,i => Fin.elim0 i
  | _,_,_,.cons _ ss,.cons _ t,i => Fin.cases rfl (fun j => actual_port ss t j) i

theorem canonical_port {A Γ} (xs : Args (signatureOf l) A Γ) (valid : canonicalObjectArguments? xs = true) :
    ∀ i : Fin A.length, CanonicalObject (argumentsAt xs i) := by
  induction A generalizing Γ with
  | nil => intro i; exact Fin.elim0 i
  | cons declaration rest ih =>
    cases xs with
    | cons h t =>
      rw [canonicalObjectArguments?] at valid
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp valid
      intro i; exact Fin.cases head (fun j => ih t tail j) i

private theorem list_update {X : Type} {n : Nat} (a : Fin n → X) (i : Fin n) (v : X) :
    List.ofFn (fun j => if j = i then v else a j) = (List.ofFn a).set i.val v := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp [List.getElem_set,Fin.ext_iff,eq_comm]

/-- Replacing one physical constructor argument preserves the readback
of every sibling, including siblings with nonempty binder prefixes. -/
theorem readArgs_replace {P A Γ} (ss : ParameterScopes P A) (xs : Args (Sig l r d) A Γ)
    (i : Fin A.length) (v : Term (Sig l r d) ((A.get i).1 ++ Γ) (A.get i).2) :
    readArgs ss (assembleArguments Γ A (fun j => if h : j = i then h.symm ▸ v else argumentsAt xs j)) =
      (readArgs ss xs).set i.val ((port ss i).scope.wrap (readback (toListSchema v))) := by
  rw [readArgs_ofFn,readArgs_ofFn,←list_update]
  congr 1
  funext j
  rw [ScopedEncoding.argumentsAt_assemble]
  by_cases same : j = i
  · subst j; simp
  · simp [same]

theorem object_args_at {A Γ} (xs : Args (signatureOf l) A Γ) (i : Fin A.length) :
    argumentsAt (toFamilyArgs (embedArgs (M := ScopedElaboration.metaArities (language := l) r d) xs)) i =
      object (argumentsAt xs i) := by
  induction A generalizing Γ with
  | nil => exact Fin.elim0 i
  | cons decl rest ih =>
    cases xs with | cons a as => exact Fin.cases rfl (fun j => ih as j) i

#print axioms readArgs_replace
end Mettapedia.GSLT.Compilation.EvaluationScopedFocusReadback
