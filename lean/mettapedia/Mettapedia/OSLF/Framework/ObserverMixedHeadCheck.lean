module

public import Mettapedia.OSLF.Framework.ObserverMixedCoverage

/-!
# Checking coverage of ordinary heads and binding positions

The check is over the grammar and the generated rules, once per
presentation. The candidate packing sites are finite. They may include
sites for both unary and multiple binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Mixed

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {p q : Pattern} {xs ys : List Pattern}

open Mettapedia.GSLT.LanguageDef.WellSorted

def bare (r : GrammarRule) : Bool :=
  match r.bareParams with
  | [.simple _ (.collection _ _)] => true
  | _ => false

theorem bare_iff {r : GrammarRule} : bare r = true ↔ UsesBareCollection r := by
  constructor
  · intro h
    unfold bare at h
    split at h
    · exact ⟨_,_,_,by assumption⟩
    · cases h
  · rintro ⟨n,k,t,decl⟩
    simp [bare,decl]

def isolated (lang : LanguageDef.Source) (label : String) (rule : RewriteRule) : Bool :=
  decide (lang.rewrites.filter (potential label) = [rule])

def position (lang : LanguageDef.Source) (candidates : List Site) (r : GrammarRule) (i : ℕ) :=
  isolated lang (getLabel r.label i) (projectionRule r.label r.params.length i) ||
    candidates.any (fun s => decide (s.constructor = r.label) &&
      decide (s.arity = r.params.length) && decide (s.index = i) &&
      isolated lang s.take s.projection)

def headCheck (source lang : LanguageDef.Source) (cut : CollType) (candidates : List Site) :=
  source.terms.all (fun r => bare r ||
    (decide (lang.rewrites.filter (canIssue r.label) = [openingRule cut r.label r.params.length]) &&
      (List.range r.params.length).all (position lang candidates r)))

theorem heads_of_check {source : LanguageDef.Source} {candidates : List Site}
    (checked : headCheck source lang cut candidates = true) :
    ∀ r ∈ source.terms, ¬ UsesBareCollection r →
      Opening lang cut r.label r.params.length ∧
        ∀ i, i < r.params.length → Projectable lang r.label r.params.length i := by
  intro r member ordinary
  have ok := List.all_eq_true.mp checked r member
  have body := (Bool.or_eq_true _ _).mp ok |>.resolve_left (mt bare_iff.mp ordinary)
  have both := Bool.and_eq_true_iff.mp body
  refine ⟨by unfold Opening; exact of_decide_eq_true both.1,?_⟩
  intro i hi
  have good := List.all_eq_true.mp both.2 i (List.mem_range.mpr hi)
  simp only [position,isolated,Bool.or_eq_true,List.any_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at good
  rcases good with field|⟨s,_,⟨⟨a,b⟩,c⟩,d⟩
  · exact .inl field
  · exact .inr ⟨s,a,b,c,d⟩

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

