module

public import Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
public import Mettapedia.OSLF.MeTTaIL.ScopedStepPremise

/-!
# Binder-label erasure for scoped instantiation

Erasing display labels on the template preserves success and the erased
result. The rule, its occurrence declarations and the captures stay fixed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching

open Syntax RuleBinding Substitution

/-- Removing display labels commutes with opening the body at a replacement. -/
theorem erase_instantiateBVar (replacement body : Pattern) :
    (instantiateBVar replacement body).eraseBinderMetadata =
      instantiateBVar replacement.eraseBinderMetadata body.eraseBinderMetadata := by
  rw [← ContextSubstitution.substitute_single_eq_instantiateBVar,
    ← ContextSubstitution.substitute_single_eq_instantiateBVar,
    eraseBinderMetadata_substitute]
  congr 1
  funext index
  cases index <;> rfl

private theorem map_bind_congr {α β γ δ : Type} {x y : Option α} {f : α → β}
    {g : γ → δ} {left right : α → Option γ}
    (inputs : x.map f = y.map f)
    (outputs : ∀ a b, f a = f b → (left a).map g = (right b).map g) :
    (x.bind left).map g = (y.bind right).map g := by
  cases x <;> cases y <;> simp_all
  exact outputs _ _ inputs

mutual

/-- The two instantiations have equal results after binder-label erasure. -/
theorem instantiateWith?_eraseBinderMetadata (operation : Pattern → Pattern → Pattern)
    (commutes : ∀ replacement body,
      (operation replacement body).eraseBinderMetadata =
        operation replacement.eraseBinderMetadata body.eraseBinderMetadata)
    (rule : RewriteRule) (spec : RuleBindingSpec) (ambient : Nat) (site : RulePatternSite)
    (path : List Nat) (depth : Nat) (assignment : Assignment) (pattern : Pattern) :
    (instantiateWith? operation rule spec ambient site path depth assignment pattern).map
        Pattern.eraseBinderMetadata =
      (instantiateWith? operation rule spec ambient site path depth assignment
        pattern.eraseBinderMetadata).map Pattern.eraseBinderMetadata := by
  cases pattern with
  | bvar | fvar => rfl
  | apply constructor arguments =>
      simp only [Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map, instantiateWith?]
      apply map_bind_congr
        (instantiateArgsWith?_eraseBinderMetadata operation commutes rule spec ambient site path depth
          assignment 0 arguments)
      intro a b same
      simpa only [Option.map_some, Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map,
        Pattern.apply.injEq, true_and] using congrArg (fun args => some (.apply constructor args : Pattern)) same
  | lambda binder body =>
      simp only [Pattern.eraseBinderMetadata, instantiateWith?]
      apply map_bind_congr
        (instantiateWith?_eraseBinderMetadata operation commutes rule spec ambient site (path ++ [0])
          (depth + 1) assignment body)
      intro a b same
      simp [Pattern.eraseBinderMetadata, same]
  | multiLambda arity binders body =>
      simp only [Pattern.eraseBinderMetadata, instantiateWith?]
      apply map_bind_congr
        (instantiateWith?_eraseBinderMetadata operation commutes rule spec ambient site (path ++ [0])
          (depth + arity) assignment body)
      intro a b same
      simp [Pattern.eraseBinderMetadata, same]
  | subst body replacement =>
      simp only [Pattern.eraseBinderMetadata, instantiateWith?]
      apply map_bind_congr
        (instantiateWith?_eraseBinderMetadata operation commutes rule spec ambient site (path ++ [0])
          (depth + 1) assignment body)
      intro firstBody secondBody sameBody
      apply map_bind_congr
        (instantiateWith?_eraseBinderMetadata operation commutes rule spec ambient site (path ++ [1])
          depth assignment replacement)
      intro firstArg secondArg sameArg
      simp [commutes, sameBody, sameArg]
  | collection kind elements rest =>
      simp only [Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map, instantiateWith?]
      apply map_bind_congr
        (instantiateArgsWith?_eraseBinderMetadata operation commutes rule spec ambient site path depth
          assignment 0 elements)
      intro first second same
      simp only [List.length_map]
      cases rest with
      | none => simp [Pattern.eraseBinderMetadata, same]
      | some name =>
          dsimp only
          simp only [Option.bind_eq_bind, Option.map_bind]
          apply Option.bind_congr
          intro value _
          simp only [Function.comp_apply, Option.map_bind]
          apply Option.bind_congr
          intro arguments _
          simp only [Function.comp_apply, Option.map_bind]
          apply Option.bind_congr
          intro result _
          simp only [Function.comp_apply]
          cases result with
          | collection actual residual rest =>
              cases rest with
              | some _ => rfl
              | none =>
                  by_cases sameKind : actual == kind
                  · simp [sameKind, Pattern.eraseBinderMetadata, same]
                  · simp [sameKind]
          | _ => rfl
termination_by sizeOf pattern
decreasing_by all_goals sizeOf_pattern_dec

theorem instantiateArgsWith?_eraseBinderMetadata (operation : Pattern → Pattern → Pattern)
    (commutes : ∀ replacement body,
      (operation replacement body).eraseBinderMetadata =
        operation replacement.eraseBinderMetadata body.eraseBinderMetadata)
    (rule : RewriteRule) (spec : RuleBindingSpec) (ambient : Nat) (site : RulePatternSite)
    (path : List Nat) (depth : Nat) (assignment : Assignment) (index : Nat) (patterns : List Pattern) :
    (instantiateArgsWith? operation rule spec ambient site path depth assignment index patterns).map
        (List.map Pattern.eraseBinderMetadata) =
      (instantiateArgsWith? operation rule spec ambient site path depth assignment index
        (patterns.map Pattern.eraseBinderMetadata)).map (List.map Pattern.eraseBinderMetadata) := by
  cases patterns with
  | nil => rfl
  | cons head tail =>
      simp only [List.map_cons, instantiateArgsWith?]
      apply map_bind_congr
        (instantiateWith?_eraseBinderMetadata operation commutes rule spec ambient site (path ++ [index])
          depth assignment head)
      intro firstHead secondHead sameHead
      apply map_bind_congr
        (instantiateArgsWith?_eraseBinderMetadata operation commutes rule spec ambient site path depth
          assignment (index + 1) tail)
      intro firstTail secondTail sameTail
      simp [sameHead, sameTail]
termination_by sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec

end

theorem instantiateAt?_eraseBinderMetadata (rule : RewriteRule) (spec : RuleBindingSpec)
    (ambient : Nat) (site : RulePatternSite) (path : List Nat) (depth : Nat)
    (assignment : Assignment) (pattern : Pattern) :
    (instantiateAt? rule spec ambient site path depth assignment pattern).map Pattern.eraseBinderMetadata =
      (instantiateAt? rule spec ambient site path depth assignment pattern.eraseBinderMetadata).map
        Pattern.eraseBinderMetadata :=
  instantiateWith?_eraseBinderMetadata instantiateBVar erase_instantiateBVar rule spec ambient site
    path depth assignment pattern

end Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
