module

public import Mettapedia.Logic.TierZero.Certification.ProofLanguage

/-!
# Proof languages with incomplete answers

Read `covers x y` as “each observation of y is licensed by x”. A clause
may restrict its answers. To propagate that restriction to the enclosing
program we need monotonicity at each place that can be rewritten. An
implementation need only interpret the operations left by a run.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.ProofLanguage

open Mettapedia.OSLF.MeTTaIL Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (noExplicitSubst)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (depthCoherent_left depthCoherent_right)
open Mettapedia.OSLF.MeTTaIL.GeneralScopedMatch (Extends)
open Mettapedia.OSLF.Framework.FiniteModels

variable {A B : Type} {host : FiniteModel A} {covers : A → A → Prop} {d : LanguageDef.Source}

def Includes (covers : A → A → Prop) (host : FiniteModel A) (d : LanguageDef.Source) : Prop :=
  ∀ c ∈ d.rewrites, ∀ operands, covers (question host c operands) (answer host c operands)

structure Positive (covers : A → A → Prop) (host : FiniteModel A) : Prop where
  refl : ∀ a, covers a a
  trans : ∀ {a b c}, covers a b → covers b c → covers a c
  argument : ∀ label before after x y, covers x y →
    covers (host.operation label (before ++ x :: after)) (host.operation label (before ++ y :: after))
  join : ∀ k a b x y, covers a b → covers x y →
    covers (host.collectionJoin k a x) (host.collectionJoin k b y)
  under : ∀ f g, (∀ a, covers (f a) (g a)) → covers (host.lam f) (host.lam g)
  many : ∀ n f g, (∀ a, covers (f a) (g a)) → covers (host.lamMulti n f) (host.lamMulti n g)

theorem includes_eq : Includes Eq host d ↔ Satisfies host d := Iff.rfl

theorem positive_eq (host : FiniteModel A) : Positive Eq host where
  refl := Eq.refl
  trans := Eq.trans
  argument _ _ _ _ _ h := by rw [h]
  join _ _ _ _ _ h k := by rw [h,k]
  under _ _ h := congrArg _ (funext h)
  many _ _ _ h := congrArg _ (funext h)

theorem covers_instance {c : RewriteRule} {asked answered : Pattern}
    (law : ∀ operands, covers (question host c operands) (answer host c operands))
    (shape : runs c = true) (commutes : LeftCommutes host)
    (step : Answers c asked answered) (outer : List A) :
    covers (eval host (stateValuation host) outer asked)
      (eval host (stateValuation host) outer answered) := by
  obtain ⟨ambient, member⟩ := step
  obtain ⟨assignment, matched, reduced⟩ := List.mem_filterMap.mp member
  simp only [runs, Bool.and_eq_true] at shape
  have source := eval_of_matches host commutes shape.1.1 outer
    (GeneralScopedMatch.matchRuleAt_iff.mp matched) [] rfl (depthCoherent_left c) shape.1.2
    assignment (Extends.refl _)
  have target := eval_instantiateWith host (ambient := ambient) shape.1.1
    (assignment := assignment) outer [] [] c.right (depthCoherent_right c) shape.2 reduced
  simp only [List.nil_append] at source target
  rw [source, target]
  exact law _

namespace Positive

variable (pos : Positive covers host)
include pos

theorem element (k : CollType) (before after : List A) (rest : A) {x y : A}
    (h : covers x y) :
    covers ((before ++ x :: after).foldr (host.collectionJoin k) rest)
      ((before ++ y :: after).foldr (host.collectionJoin k) rest) := by
  induction before with
  | nil => exact pos.join _ _ _ _ _ h (pos.refl _)
  | cons a xs ih => exact pos.join _ _ _ _ _ (pos.refl a) ih

theorem rewrite (law : Includes covers host d) (shape : d.rewrites.all runs = true)
    (commutes : LeftCommutes host) {source target : Pattern}
    (step : Rewrites d source target) (outer : List A) :
    covers (eval host (stateValuation host) outer source)
      (eval host (stateValuation host) outer target) := by
  induction step generalizing outer with
  | here member _ step =>
    exact covers_instance (law _ member) (List.all_eq_true.mp shape _ member) commutes step outer
  | argument name b a _ ih =>
    simp only [eval, evalList_eq_map, List.map_append, List.map_cons]
    exact pos.argument _ _ _ _ _ (ih _)
  | element k b a r _ ih =>
    simp only [eval, evalList_eq_map, List.map_append, List.map_cons]
    exact pos.element _ _ _ _ (ih _)
  | under _ _ ih => exact pos.under _ _ fun _ => ih _
  | underMany _ _ _ ih => exact pos.many _ _ _ fun _ => ih _

theorem run (law : Includes covers host d) (shape : d.rewrites.all runs = true)
    (commutes : LeftCommutes host) {source target : Pattern}
    (steps : Relation.ReflTransGen (Rewrites d) source target) (outer : List A) :
    covers (eval host (stateValuation host) outer source)
      (eval host (stateValuation host) outer target) := by
  induction steps with
  | refl => exact pos.refl _
  | tail _ step ih => exact pos.trans ih (pos.rewrite law shape commutes step outer)

/-- Only the final expression needs an interpretation in the runtime.
The correspondence can forget search order, cost or representation. -/
theorem implementation {runtime : FiniteModel B} {rep bound : A → B → Prop}
    {names passed : List String} (law : Includes covers host d)
    (shape : d.rewrites.all runs = true) (commutes : LeftCommutes host)
    {source target : Pattern} (steps : Relation.ReflTransGen (Rewrites d) source target)
    (plain : noExplicitSubst target = true) (known : ∀ n ∈ operations target, n ∈ names)
    (maps : Corresponds rep bound host runtime names passed)
    {xs : List A} {ys : List B} (around : List.Forall₂ bound xs ys) :
    ∃ a, covers (eval host (stateValuation host) xs source) a ∧
      rep a (eval runtime (stateValuation runtime) ys target) :=
  ⟨_,pos.run law shape commutes steps xs,
    maps.value (left := stateValuation host) (fun _ _ _ _ => maps.junk)
      target plain known around⟩

end Positive

/-- An empty answer is sound under approximation, but a test for
absence turns the lost answer into a fabricated success. -/
theorem negation_separates :
    let coversBool := fun a b : Bool => b = true → a = true
    coversBool true false ∧ ¬ coversBool (!true) (!false) := by decide

end Mettapedia.Logic.TierZero.Certification.ProofLanguage
