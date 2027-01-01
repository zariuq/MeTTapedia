module

public import Mettapedia.GSLT.Dedukti.EtaConversion
public import Mettapedia.GSLT.Dedukti.Evaluator

/-!
# Ordered rule choice under extensional comparison

An equation can identify two terms without making them answer the same
syntactic questions. First-match selection needs agreement up to the
first successful test, with no condition on later tests. This criterion
is necessary and sufficient for preserving the index of the fired rule.

A head applied to distinct variables meets the criterion for every pair
of pointwise convertible argument lists. The right side can have binders
and repeated occurrences. The contraction theorem uses the actual
substitution and the declared relation of lambda-Pi modulo rewriting.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.EtaDispatch

open Mettapedia.GSLT.LanguageDef LF
open LFTyping (Sig)
open EtaConversion (Compatible Equality expand)

def hit (r : RewriteRule) (x : Term) := (matchPattern r.lhs x).isSome

def select (x : Term) : List RewriteRule → Option Nat
  | [] => none
  | r :: rs => if hit r x then some 0 else (select x rs).map Nat.succ

/-- Only observations reached by both runs matter. -/
inductive Agreement (x y : Term) : List RewriteRule → Prop where
  | empty : Agreement x y []
  | here {r : RewriteRule} {rs} : hit r x = true → hit r y = true → Agreement x y (r :: rs)
  | later {r : RewriteRule} {rs} : hit r x = false → hit r y = false →
      Agreement x y rs → Agreement x y (r :: rs)

variable {θ : Theory} {x y a b out other : Term} {rs : List RewriteRule}

theorem Agreement.same (agree : Agreement x y rs) : select x rs = select y rs := by
  induction agree with
  | empty => rfl
  | here left right => simp [select, left, right]
  | later left right _ ih => simp [select, left, right, ih]

theorem selection :
    select x rs = select y rs ↔ Agreement x y rs := by
  refine ⟨?_, Agreement.same⟩
  induction rs with
  | nil => exact fun _ => .empty
  | cons r rs ih =>
    intro h
    cases l : hit r x <;> cases m : hit r y <;> simp only [select,l,m,
      Bool.false_eq_true, ↓reduceIte] at h
    · refine .later l m (ih ?_)
      cases hx : select x rs <;> cases hy : select y rs <;> simp_all
    · cases h1 : select x rs <;> simp [h1] at h
    · cases h1 : select y rs <;> simp [h1] at h
    · exact .here l m

/-- A common head and pointwise convertible arguments. -/
inductive Call (θ : Theory) : Term → Term → Prop where
  | constant (c : String) : Call θ (.con c) (.con c)
  | apply {f g x y : Term} : Call θ f g → Compatible θ x y → Call θ (.app f x) (.app g y)

theorem Call.compatible (h : Call θ x y) : Compatible θ x y := by
  induction h with
  | constant => exact .refl _
  | @apply f g t u _ pair ih =>
    exact .trans _ _ _ (EtaConversion.contextual (.appFunction .hole t) ih)
      (EtaConversion.contextual (.appArgument g .hole) pair)

/-- The head and number of arguments are inspected. The arguments
themselves are passed through to the right side. -/
inductive Pass : Term → Prop where
  | constant (c : String) : Pass (.con c)
  | apply {f : Term} (i : Nat) : Pass f → Pass (.app f (.var i))

theorem Pass.invariant (shape : Pass a) (call : Call θ x y) :
    (matchPattern a x).isSome = (matchPattern a y).isSome := by
  induction shape generalizing x y with
  | constant => cases call <;> simp [matchPattern]
  | @apply f i _ ih =>
    cases call with
    | constant => simp [matchPattern]
    | @apply g h t u before _ =>
      have same := ih before
      cases l : matchPattern f g <;> cases r : matchPattern f h <;>
        simp [matchPattern,l,r] <;> simp [l,r] at same

theorem agreed (call : Call θ x y) (shape : ∀ r ∈ rs, Pass r.lhs) :
    Agreement x y rs := by
  induction rs with
  | nil => exact .empty
  | cons r rs ih =>
    have same : hit r x = hit r y := (shape r List.mem_cons_self).invariant call
    cases h : hit r y with
    | true => exact .here (same.trans h) h
    | false => exact .later (same.trans h) h (ih fun q member => shape q (List.mem_cons_of_mem _ member))

theorem availability (rs : List RewriteRule) (x : Term) :
    (ruleReduct rs x).isSome = (select x rs).isSome := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases h : matchPattern r.lhs x <;> simp [select,hit,h,ruleReduct,List.findSome?] at ih ⊢
    exact ih

/-- For an admitted list, an application succeeds on the other input
too, and the two results are compatible. No agreement of the evaluation
order inside the two substitutions is required. -/
theorem transfer {σ : Sig}
    (linear : ∀ r ∈ rs, (patternVars r.lhs).Nodup)
    (call : Call (Theory.ofSig σ rs) x y)
    (agree : Agreement x y rs) (first : ruleReduct rs x = some out) :
    ∃ other, ruleReduct rs y = some other ∧ Compatible (Theory.ofSig σ rs) out other := by
  have found : (ruleReduct rs y).isSome = true := by
    rw [availability, ← agree.same, ← availability, first]
    rfl
  obtain ⟨z, next⟩ := Option.isSome_iff_exists.mp found
  have one := ruleReduct_sound (signature := σ) linear (fun _ h => h) first
  have two := ruleReduct_sound (signature := σ) linear (fun _ h => h) next
  exact ⟨z, next, .trans _ x _ (.symm _ _ (.rel _ _ (.inl (.root one))))
    (.trans _ y _ call.compatible (.rel _ _ (.inl (.root two))))⟩

theorem linear_rules {σ : Sig}
    (shape : ∀ r ∈ rs, Pass r.lhs ∧ (patternVars r.lhs).Nodup)
    (call : Call (Theory.ofSig σ rs) x y) (first : ruleReduct rs x = some out) :
    select x rs = select y rs ∧
      ∃ other, ruleReduct rs y = some other ∧ Compatible (Theory.ofSig σ rs) out other := by
  have same := agreed call fun r m => (shape r m).1
  exact ⟨same.same,transfer (fun r m => (shape r m).2) call same first⟩

namespace Example

def signature : Sig := [.const "A" (.srt .type), .const "a" (.con "A"),
  .const "g" (.pi (.con "A") (.con "A")),
  .const "see" (.pi (.pi (.con "A") (.con "A")) (.con "A"))]

def rigid : RewriteRule := ⟨.app (.con "see") (.con "g"),.con "a"⟩
def anyArg : RewriteRule := ⟨.app (.con "see") (.var 0),.con "a"⟩
def plain := Term.app (.con "see") (.con "g")
def expanded := Term.app (.con "see") (expand (.con "A") (.con "g"))

theorem inputs (rules : List RewriteRule) :
    Call (Theory.ofSig signature rules) plain expanded := by
  let t := Theory.ofSig signature rules
  have fn : LambdaPiModulo t [] (.con "g") (.pi (.con "A") (.con "A")) := .con rfl
  have eta : Equality (LambdaPiModulo t) t [] (expand (.con "A") (.con "g")) (.con "g") := .eta fn
  exact .apply (.constant _) eta.sym.contextual

theorem separated :
    Compatible (Theory.ofSig signature [rigid]) plain expanded ∧
    ruleReduct [rigid] plain = some (.con "a") ∧
    ruleReduct [rigid] expanded = none ∧ ¬ Agreement plain expanded [rigid] := by
  refine ⟨(inputs _).compatible, ?_, ?_, ?_⟩
  · decide
  · decide
  · rw [← selection]; decide

/-- An earlier unconditional rule can make a later rigid test harmless. -/
theorem shadowed :
    Agreement plain expanded [anyArg,rigid] ∧
    ruleReduct [anyArg,rigid] plain = some (.con "a") ∧
    ruleReduct [anyArg,rigid] expanded = some (.con "a") := by
  exact ⟨.here (by decide) (by decide),by decide,by decide⟩

end Example
end Mettapedia.GSLT.Dedukti.EtaDispatch
