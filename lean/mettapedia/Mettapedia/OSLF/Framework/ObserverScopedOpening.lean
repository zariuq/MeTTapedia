module

public import Mettapedia.OSLF.Framework.ObserverBindingReconstruction

/-!
# Inverting an opening in the presence of recursive authored premises

A competing rule must both match a cut and have a right side capable of
producing the requested bundle. The syntactic test below excludes all
other rules, even if a premise can recursively take arbitrary steps.
In particular an authored conclusion returning a collection cannot be
mistaken for a bundle by inspecting only its premises.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

def cutHead : Pattern → Bool
  | .collection .. | .fvar _ => true
  | _ => false

def canReturn (label : String) : Pattern → Bool
  | .apply op _ => op == label
  | .fvar _ | .subst .. => true
  | _ => false

def canIssue (constructor : String) (r : RewriteRule) : Bool :=
  cutHead r.left && canReturn (argsLabel constructor) r.right

def Opening (lang : LanguageDef.Source) (cut : CollType) (constructor : String) (arity : ℕ) :=
  lang.rewrites.filter (canIssue constructor) = [openingRule cut constructor arity]

def Returns (base : BasePremiseEvaluator) (lang : LanguageDef.Source) (cut : CollType)
    (constructor : String) (subject : Pattern) (args : List Pattern) : Prop :=
  Step base lang (.collection cut [.apply (askLabel constructor) [],subject] none)
    (.apply (argsLabel constructor) args)

theorem cutHead_of_match {pat : Pattern} {kind : CollType} {args : List Pattern}
    {rest : Option String} {b : Bindings}
    (h : b ∈ matchPattern pat (.collection kind args rest)) : cutHead pat = true := by
  have rel := matchPattern_iff_matchRel.mp h
  cases rel <;> rfl

theorem canReturn_of_firing {lhs rhs : Pattern} {b : Bindings} {label : String}
    {args : List Pattern} (h : applyBindingsScoped lhs b 0 rhs = .apply label args) :
    canReturn label rhs = true := by
  cases rhs with
  | apply op as =>
    have e : op = label := (Pattern.apply.inj h).1
    exact beq_iff_eq.mpr e
  | fvar | subst => rfl
  | bvar | lambda | multiLambda | collection => cases h

/-- This covers the full premise language. The check looks only at the two
outer patterns of competing rules. -/
theorem opening_iff {base : BasePremiseEvaluator} {lang : LanguageDef.Source}
    {cut : CollType} {name : String} {n : ℕ} (clear : Opening lang cut name n)
    (p : Pattern) (args : List Pattern) :
    Returns base lang cut name p args ↔ p = .apply name args ∧ args.length = n := by
  constructor
  · intro step
    obtain ⟨r, hr, b, hm, k, bs, premises, done⟩ := match_of_step step
    rw [matchPatternForRule_eq_syntactic] at hm
    rw [applyBindingsForRule,applyBindingsForRuleUsing_empty] at done
    have mem : r ∈ lang.rewrites.filter (canIssue name) :=
      List.mem_filter.mpr ⟨hr,Bool.and_eq_true_iff.mpr ⟨cutHead_of_match hm,
        canReturn_of_firing (lhs := r.left) (rhs := r.right) done⟩⟩
    rw [clear,List.mem_singleton] at mem
    subst r
    have same := premisesAt_nil_eq (show PremisesAt base lang k b [] bs from premises)
    subst bs
    obtain ⟨xs,rfl,len⟩ := (openingRule_match_iff _ _ _ _).mp ⟨b,hm⟩
    rw [applyRuleBindings_openingRule, openingRule_delivers_of_match cut name len hm] at done
    cases done
    exact ⟨rfl,len⟩
  · rintro ⟨rfl,len⟩
    have mem : openingRule cut name n ∈ lang.rewrites.filter (canIssue name) := by
      rw [clear]
      exact .head _
    obtain ⟨b,matched,read⟩ := openingRule_match_of_headed cut name n len
    have step := step_of_premiseFree_match (base := base) (List.mem_filter.mp mem).1 rfl
      (source := .collection cut [.apply (askLabel name) [], .apply name args] none)
      (bindings := b) (by rw [matchPatternForRule_eq_syntactic]; exact matched)
    rwa [applyBindingsForRule,applyBindingsForRuleUsing_empty,applyRuleBindings_openingRule,
      read] at step

/-- The extension still realizes every old constructor opening, without
the additional assumption required for exclusivity. -/
theorem opening_generated {base : BasePremiseEvaluator} {lang : LanguageDef.Source}
    {cut : CollType} {opened bags : List String} {r : GrammarRule}
    (member : r ∈ openedRules lang opened) {args : List Pattern}
    (len : args.length = r.params.length) :
    Returns base (extend lang cut opened bags) cut r.label (.apply r.label args) args := by
  have mem : openingRule cut r.label r.params.length ∈ (extend lang cut opened bags).rewrites :=
    List.mem_append_left _ (List.mem_append_left _ (openingRule_mem _ _ _ member))
  obtain ⟨b,matched,read⟩ := openingRule_match_of_headed cut r.label r.params.length len
  have step := step_of_premiseFree_match (base := base) mem rfl
    (source := .collection cut [.apply (askLabel r.label) [], .apply r.label args] none)
    (bindings := b) (by rw [matchPatternForRule_eq_syntactic]; exact matched)
  rwa [applyBindingsForRule,applyBindingsForRuleUsing_empty,applyRuleBindings_openingRule,
    read] at step

namespace Site

structure Available (lang : LanguageDef.Source) (cut : CollType) (s : Site) : Prop where
  opening : Opening lang cut s.constructor s.arity
  take : Isolated lang s.take s.projection
  use : Isolated lang s.use s.application
  bound : s.index < s.arity

def Applied (base : BasePremiseEvaluator) (lang : LanguageDef.Source) (cut : CollType)
    (s : Site) (subject value result : Pattern) : Prop :=
  ∃ args, Returns base lang cut s.constructor subject args ∧
    Observes base lang s args value result

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {s : Site} {args : List Pattern} {name : Option String} {body : Pattern}

/-- Three actual requests in the extended presentation, including
the original cut opening. -/
theorem apply_iff (ok : Available lang cut s) (length : args.length = s.arity)
    (arg : args[s.index]? = some (.lambda name body)) (value result : Pattern) :
    Applied base lang cut s (.apply s.constructor args) value result ↔
      result = Substitution.instantiateBVar value body := by
  constructor
  · rintro ⟨xs,h,k⟩
    obtain ⟨e,_⟩ := (opening_iff ok.opening _ _).mp h
    cases e
    exact (observes_iff ok.take ok.use ok.bound length arg _ _).mp k
  · intro h
    exact ⟨args,(opening_iff ok.opening _ _).mpr ⟨rfl,length⟩,
      (observes_iff ok.take ok.use ok.bound length arg _ _).mpr h⟩

theorem reconstruct (ok : Available lang cut s) {other : List Pattern}
    {nm : Option String} {q : Pattern} (length : args.length = s.arity)
    (length' : other.length = s.arity)
    (arg : args[s.index]? = some (.lambda name body))
    (arg' : other[s.index]? = some (.lambda nm q)) :
    (∃ result,
      Applied base lang cut s (.apply s.constructor args) (.fvar (probe body q)) result ∧
      Applied base lang cut s (.apply s.constructor other) (.fvar (probe body q)) result) ↔
        body = q := by
  simp only [apply_iff ok length arg,apply_iff ok length' arg',exists_eq_left,fresh_test_iff]

end Site

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

