module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenMemberEdits
public import Mettapedia.OSLF.MeTTaIL.Match

/-! # The conditions for early collection edits on actual substitutions
A local check detects exactly the extra aliases that matter. It does not
run both edits and compare the results. Bound-variable substitution
respects the existing canonical collection equations in the forward
direction; it can still identify previously distinct members. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenMemberEdits
open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.CanonicalBags
open Mettapedia.OSLF.MeTTaIL
open SetMemberEdits (has)

def earlyAllowed (f : Pattern → Pattern) (xs tail : List Pattern) (a b : Pattern) : Bool :=
  if has xs a then
    decide (canon (f a) = canon (f b)) ||
    (xs.all (fun x => decide (canon (f x) ≠ canon (f a)) || decide (canon x = canon a)) && !decide (has tail (f a)))
  else !decide (has (xs.map f ++ tail) (f a))

theorem earlyAllowed_exact (f : Pattern → Pattern) (xs tail : List Pattern) (a b : Pattern) (law : Respects f xs a) :
    earlyAllowed f xs tail a b = true ↔ early f xs tail a b = late f xs tail a b := by
  by_cases found : has xs a
  · rw [set_exact _ _ _ _ _ found law]
    simp only [earlyAllowed,ite_eq_left found,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,
      decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,Isolated]
    exact or_congr Iff.rfl (and_congr (forall₂_congr fun _ _ => or_iff_not_imp_left.trans (by simp)) Iff.rfl)
  · rw [missing_exact _ _ _ _ _ found]; simp [earlyAllowed,found]

theorem substitution_respects (σ : ContextSubstitution.Assignment) (xs : List Pattern) (a : Pattern) :
    Respects (ContextSubstitution.substitute σ) xs a := by
  intro x member same
  apply (canon_iff ..).mpr
  have eq := (canon_iff ..).mp same
  clear member same
  induction eq with
  | rel l r step => exact .rel _ _ (step.substitute σ)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ l r => exact .trans _ _ _ l r

theorem substitution_gate (σ : ContextSubstitution.Assignment) (xs tail : List Pattern) (a b : Pattern) :
    earlyAllowed (ContextSubstitution.substitute σ) xs tail a b = true ↔
      early (ContextSubstitution.substitute σ) xs tail a b = late (ContextSubstitution.substitute σ) xs tail a b :=
  earlyAllowed_exact _ _ _ _ _ (substitution_respects σ xs a)

open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.Framework.RedexPosition (subtermAt plug children childAt withChildAt)

/-- On the authored applier, known occurrences keep their slot even though
the rest may remain an unresolved name. This is physical addressing, not
a whole-set update or a complete enumeration of all eventual answers. -/
theorem source_occurrence (lhs : Pattern) (env : Bindings) (depth : Nat) (k : CollType)
    (l r : List Pattern) (a b : Pattern) (rest : Option String) :
    let f := applyBindingsScoped lhs env depth
    let before := f (.collection k (l++a::r) rest)
    let after := f (.collection k (l++b::r) rest)
    subtermAt before [l.length] = some (f a) ∧ plug before [l.length] (f b) = some after := by
  intro f before after
  have both := occurrence f l r (restSplice lhs env depth k rest).1 a b
  have within : l.length < ((l++a::r).map f ++ (restSplice lhs env depth k rest).1).length := by simp; omega
  simp only [before,after,f,applyBindingsScoped,applyBindingsScopedList_eq_map,subtermAt,plug,childAt,children]
  rw [both.1]; simp only [Option.bind_some,withChildAt]; rw [ite_eq_left within,both.2]; exact ⟨rfl,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenMemberEdits
