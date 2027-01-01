module

public import Mettapedia.OSLF.MeTTaIL.RigidArguments
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker

/-!
# Rigid sorts in context rules

A collection of base sorts is rigid if its constructors can only be
built from the same sorts. An object of such a sort contains no binder.
This permits literal comparison of communication keys in a process with
arbitrary binders elsewhere, including under a selected restriction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.RigidArguments

open Syntax Match LinearCongruence Mettapedia.GSLT.LanguageDef.WellSorted

def inSorts (sorts : List String) : TypeExpr → Bool
  | .base n => sorts.contains n
  | _ => false

def rigidParameter (sorts : List String) (p : TermParam) :=
  (parameterType? p).any (inSorts sorts)

def rigid (l : LanguageDef.Source) (sorts : List String) : Bool :=
  l.terms.all fun r => !sorts.contains r.category ||
    (!usesBareCollection? r && r.params.all (rigidParameter sorts))

/-- Require agreement of all declarations with this label. -/
def positions (l : LanguageDef.Source) (sorts : List String) : Positions :=
  fun op => l.terms.all fun r => r.label != op || r.params.head?.any (rigidParameter sorts)

variable {l : LanguageDef.Source} {sorts : List String} {free : FreeTypeContext}
  {bound : List TypeExpr} {s : Pattern} {ty : TypeExpr}

theorem typed (decl : rigid l sorts) (h : HasType l free bound s ty)
    (obj : isObjectPattern s) :
    Safe (positions l sorts) s ∧ (inSorts sorts ty → s.hasCanonicalBinderMetadata) := by
  refine HasType.rec
      (motive_1 := fun _ p τ _ => isObjectPattern p →
        Safe (positions l sorts) p ∧ (inSorts sorts τ → p.hasCanonicalBinderMetadata))
      (motive_2 := fun _ args params _ => isObjectPatternList args →
        Each (positions l sorts) args ∧ First (params.head?.any (rigidParameter sorts)) args ∧
        (params.all (rigidParameter sorts) → Pattern.hasCanonicalBinderMetadataList args))
      (motive_3 := fun _ ts _ _ => isObjectPatternList ts → Each (positions l sorts) ts)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h obj
  · intros; exact ⟨trivial,fun _ => rfl⟩
  · intros; exact ⟨trivial,fun _ => rfl⟩
  · intro _ r args mem _ _ ih obj
    obtain ⟨sub,first,all⟩ := ih obj
    refine ⟨⟨?_,sub⟩,?_⟩
    · intro v vs eq atHead
      exact first v vs eq (by simpa using List.all_eq_true.mp atHead r mem)
    · intro head
      have rules := List.all_eq_true.mp decl r mem
      change sorts.contains r.category = true at head
      apply all
      exact (Bool.and_eq_true_iff.mp (by simpa only [head, Bool.not_true, Bool.false_or] using rules)).2
  · intros; rename_i ih obj; exact ⟨(ih obj).1,fun h => by cases h⟩
  · intros; rename_i ih obj; exact ⟨(ih obj).1,fun h => by cases h⟩
  · intros; rename_i obj; cases obj
  · intros; rename_i ih obj
    exact ⟨ih (Bool.and_eq_true_iff.mp obj).2,fun h => by cases h⟩
  · intro _ r x c ts rest t mem bare _ ih obj
    refine ⟨ih (Bool.and_eq_true_iff.mp obj).2,?_⟩
    intro h
    change sorts.contains r.category = true at h
    have invalid := List.all_eq_true.mp decl r mem
    have yes : usesBareCollection? r := (usesBareCollection?_eq_true_iff _).mpr ⟨x,c,t,bare⟩
    simp only [h,yes, Bool.not_true, Bool.false_or, Bool.false_and] at invalid
    contradiction
  · intros; exact ⟨trivial, by simp [First], fun _ => rfl⟩
  · intros; rename_i param _ _ one more objs
    obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp objs
    obtain ⟨safe,closed⟩ := one here
    obtain ⟨sub,_,all⟩ := more rest
    refine ⟨⟨safe,sub⟩,?_,?_⟩
    · intro _ _ eq first
      cases eq
      exact closed (by simpa [rigidParameter,param] using first)
    · intro valid
      simp only [List.all_cons, Bool.and_eq_true] at valid
      exact Bool.and_eq_true_iff.mpr ⟨closed (by simpa [rigidParameter,param] using valid.1),all valid.2⟩
  · intros; trivial
  · intros; rename_i one more objs
    obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp objs
    exact ⟨(one here).1,more rest⟩

def acceptsRule (ops : Positions) (r : RewriteRule) : Bool :=
  checks ops r.left && (if r.premises.isEmpty then leaf r else accepts r)

def supported (l : LanguageDef.Source) (sorts : List String) : Bool :=
  rigid l sorts && l.rewrites.all (acceptsRule (positions l sorts))

theorem casesOf {input output : Inputs} {ops : Positions} {r : RewriteRule} {env : Engine.RelationEnv}
    (plain : leftByCapture r) (test : acceptsRule ops r) :
    (∀ a, Safe ops a → LocalAgreement env l r a input output) ∨ SubtermClosed (Safe ops) r := by
  obtain ⟨good,ok⟩ := Bool.and_eq_true_iff.mp test
  split at ok
  · rename_i emp
    refine .inl fun a safe => leaf_agreement plain (List.isEmpty_iff.mp emp) ok ?_ ?_ <;>
      rw [(match_list plain safe good).1]
  · rename_i notEmpty
    obtain ⟨linear, ⟨empty,_⟩ | ⟨x,y,h,pos⟩⟩ := form ok
    · exact False.elim (notEmpty (List.isEmpty_iff.mpr empty))
    · exact .inr ⟨x,y,h,pos,linear,fun _ safe bs m _ k =>
        known_safe ((match_list plain safe good).2 bs m) k⟩

/-- Both readings select the same authored rule and the same proof at
each of its premises, at every ambient typing context. -/
theorem witness_iff (env : Engine.RelationEnv) {w : Witness} {t : Pattern}
    (profile : ReferenceProfile l) (test : supported l sorts)
    (formed : HasType l free bound s ty) (obj : isObjectPattern s) :
    Fixed.StepValid env l s w t ↔ StepValid env l s w t := by
  obtain ⟨decl,ok⟩ := Bool.and_eq_true_iff.mp test
  have inside := (typed decl formed obj).1
  have yes i j r m := casesOf (input := i) (output := j) (env := env) (l := l) (ruleAligned_leftByCapture (profile r m))
    (List.all_eq_true.mp ok r m)
  exact ⟨moveWithin .schematic profile (yes _ _) inside,moveWithin .literal profile (yes _ _) inside⟩

theorem step_iff (env : Engine.RelationEnv) {t : Pattern}
    (profile : ReferenceProfile l) (test : supported l sorts)
    (formed : HasType l free bound s ty) (obj : isObjectPattern s) :
    Fixed.Step env l s t ↔ Step env l s t :=
  exists_congr fun _ => witness_iff env profile test formed obj

#print axioms typed
#print axioms witness_iff
#print axioms step_iff

/-- Going from literal to schematic only needs inclusion. It holds
even on an ill-sorted subject, where the converse could identify two
spelling variants of an abstraction in a channel position. -/
theorem included {env : Engine.RelationEnv} {w : Witness} {t : Pattern}
    (profile : ReferenceProfile l) (test : supported l sorts)
    (old : Fixed.StepValid env l s w t) : StepValid env l s w t := by
  refine moveWithin (domain := fun u => u ∈ (Set.univ : Set Pattern)) .schematic profile ?_
    (Set.mem_univ _) old
  intro r m
  have plain := ruleAligned_leftByCapture (profile r m)
  have ok := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp test).2 r m)).2
  split at ok
  · rename_i emp
    exact .inl fun u _ => leaf_agreement plain (List.isEmpty_iff.mp emp) ok
      (List.Sublist.refl _) (Fixed.included plain u)
  · rename_i h
    obtain ⟨linear, ⟨empty,_⟩ | ⟨x,y,one,pos⟩⟩ := form ok
    · exact False.elim (h (List.isEmpty_iff.mpr empty))
    · exact .inr ⟨x,y,one,pos,linear,fun _ _ _ _ _ _ => Set.mem_univ _⟩

theorem includedStep {env : Engine.RelationEnv} {t : Pattern}
    (profile : ReferenceProfile l) (test : supported l sorts)
    (old : Fixed.Step env l s t) : Step env l s t :=
  old.imp fun _ => included profile test

#print axioms includedStep

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.RigidArguments
