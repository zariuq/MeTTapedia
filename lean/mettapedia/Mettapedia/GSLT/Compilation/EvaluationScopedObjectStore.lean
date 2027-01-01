module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedFocus
public import Mettapedia.OSLF.Syntax.ContextualFamilyABTInstantiation

/-! # One object representation shared by the module's scoped rules

Ordinary world objects have no metavariables. Reifying an object in the
empty variable context gives the same canonical object as reifying it in
a rule's schema. With one installed symbol table its physical bytes do
not depend on the rule's local metavariable ordinals or arities.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule.WorldObjects
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.BindingSyntax
open ScopedElaboration.TargetReification
open EvaluationScopedSchemaTerms (toFamily toFamilyArgs headsWith)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph ScopedHeapTransfer
open Mettapedia.GSLT.LanguageDef

/-- A submitted object has no free schema names. This record supplies
that empty declaration to the existing reifier. It is never executed. -/
def closedInput (p : Pattern) : RewriteRule := ⟨"",[],[],p,p,none⟩

def object? (l : LanguageDef.Source) (ty : TypeExpr) (p : Pattern) :=
  reifiedObject? l (closedInput p) ⟨[],[]⟩ [] p ty

theorem object_exact {l : LanguageDef.Source} (ty : TypeExpr) (p : Pattern) (t : Term (signatureOf l) [] ty) :
    object? l ty p = some t ↔ CanonicalObject t ∧ erase t = p :=
  reifiedObject?_eq_some_iff _ _ _ _ _ _

theorem same_object {l : LanguageDef.Source} (ty : TypeExpr) (p : Pattern) (r : RewriteRule) (d : RuleBindingSpec) :
    object? l ty p = reifiedObject? l r d [] p ty := by
  apply Option.ext
  intro t
  exact (object_exact ty p t).trans (reifiedObject?_eq_some_iff r d [] p ty t).symm

variable {l : LanguageDef.Source}
abbrev Metas (l : LanguageDef.Source) := EvaluationScopedSchemaTerms.Decl l


mutual
theorem lower_object (table : List Nat) (M N : Metas l) : ∀ {Γ : Ctx (signatureOf l)} {s : (signatureOf l).Srt}
    (t : Term (signatureOf l) Γ s),
    Presentation.Intrinsic.lower (headsWith l M table) (toFamily (embed t)) =
      Presentation.Intrinsic.lower (headsWith l N table) (toFamily (embed t))
  | _,_,.var v => congrArg SignatureIndexedABT.Term.idx
      (ContextualFamily.CommonABT.index_signature (S := signatureOf l) (source := M.get) (target := N.get) v)
  | _,_,.op op xs => congrArg (SignatureIndexedABT.Term.node ((headsWith l M table).view (sort := ()) ⟨_,.inl op⟩))
      (lower_fields table M N xs)
theorem lower_fields (table : List Nat) (M N : Metas l) : ∀ {as : List (List TypeExpr × TypeExpr)} {Γ : List TypeExpr}
    (xs : Args (signatureOf l) as Γ),
    fields (headsWith l M table) (toFamilyArgs (embedArgs xs)) = fields (headsWith l N table) (toFamilyArgs (embedArgs xs))
  | _,_,.nil => rfl
  | _,_,.cons (bs := bs) a as => by
    exact congrArg₂ (SignatureIndexedABT.Fields.cons bs.length) (lower_object table M N a) (lower_fields table M N as)
end

def tree (table : List Nat) {s : TypeExpr} (t : Term (signatureOf l) [] s) :=
  coded (headsWith l [] table) (toFamily (embed t))

def symbols {s : TypeExpr} (t : Term (signatureOf l) [] s) :=
  EvaluationScopedSchemaTerms.symbols (M := []) (toFamily (embed t))

theorem shared_tree (table : List Nat) (M : Metas l) {s : TypeExpr} (t : Term (signatureOf l) [] s) :
    coded (headsWith l M table) (toFamily (embed t)) = tree table t :=
  congrArg BinderHeap.encode (lower_object table M [] t)

#print axioms shared_tree
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule.WorldObjects
