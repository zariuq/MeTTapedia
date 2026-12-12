module

public import Mettapedia.GSLT.Compilation.EvaluationRelayoutGroundRules

/-! # Field transport for first, finite-prefix, and exhaustive answer queries

Related source and target inputs have position-wise related answer lists
and identical completion statuses at every budget. This applies separately
to frame-step rounds and guest-contraction rounds.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Relayout
open Control.StructuralValues
open Control.AuthoredEvaluation (AnswerDemand AnswerResult)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep

def Results (p : Layouts) (a b : AnswerResult (List Witness × Pattern)) : Prop :=
  a.status = b.status ∧ List.Forall₂ (Layout.Labeled (Layout.Related (V := Control.TermView.ofPattern) p)) a.answers b.answers

def RelatedResults (event : Witness → Witness → Prop) (p : Layouts) (a b : AnswerResult (List Witness × Pattern)) :=
  a.status = b.status ∧ List.Forall₂ (Layout.PairBy (List.Forall₂ event) (Layout.Related (V := Control.TermView.ofPattern) p)) a.answers b.answers

private theorem published {event : Witness → Witness → Prop} {p : Layouts} {a b : Thread}
    (h : Layout.PairBy (List.Forall₂ event) (Layout.States (V := Control.TermView.ofPattern) p) a b) :
    Option.Rel (Layout.PairBy (List.Forall₂ event) (Layout.Related (V := Control.TermView.ofPattern) p)) (publish a) (publish b) := by
  obtain ⟨wa,qa⟩ := a
  obtain ⟨wb,qb⟩ := b
  obtain ⟨word,pair⟩ := h
  cases pair with
  | run => exact .none
  | ret val ks => cases ks with
    | nil => exact .some ⟨List.rel_reverse word,val⟩
    | cons => exact .none

theorem machine_order_of_scan {a b : Program} {env : Engine.RelationEnv} {p : Layouts} {event : Witness → Witness → Prop}
    (law : Layout.Ordered p (a.code.strategy a.language env) (b.code.strategy b.language env) a.scan b.scan event) {t u}
    (start : Layout.Related (V := Control.TermView.ofPattern) p t u)
    (n : Nat) (q : AnswerDemand) : RelatedResults event p
      (a.ask env t n q) (b.ask env u n q) := by
  unfold RelatedResults Program.ask
  apply Layout.ordered_query (states := Layout.PairBy (List.Forall₂ event) (Layout.States (V := Control.TermView.ofPattern) p)) _ published
  · exact .cons ⟨.nil,.run (.term start) .nil⟩ .nil
  · intro a b h
    obtain ⟨wa,qa⟩ := a
    obtain ⟨wb,qb⟩ := b
    obtain ⟨word,pair⟩ := h
    apply List.rel_map _ (Layout.ordered_next law pair)
    intro x y linked
    exact ⟨List.rel_append (List.rel_reverse linked.1) word,linked.2⟩

private abbrev CutPair (p : Layouts) (event : Witness → Witness → Prop) := Layout.Cuts (V := Control.TermView.ofPattern) (E := Witness) p event

theorem guest_order_of_scan {a b : Program} {env : Engine.RelationEnv} {p : Layouts} {event : Witness → Witness → Prop}
    (law : Layout.Ordered p (a.code.strategy a.language env) (b.code.strategy b.language env) a.scan b.scan event) {t u}
    (start : Layout.Related (V := Control.TermView.ofPattern) p t u)
    (n : Nat) (q : AnswerDemand) : RelatedResults event p
      (a.askGuest env t n q) (b.askGuest env u n q) := by
  unfold RelatedResults Program.askGuest
  apply Layout.ordered_query (states := Layout.PairBy (List.Forall₂ event) (CutPair p event)) _ _
  · exact .cons ⟨.nil,Layout.ordered_cut law (.run (.term start) .nil)⟩ .nil
  · intro a b h
    obtain ⟨wa,qa⟩ := a
    obtain ⟨wb,qb⟩ := b
    obtain ⟨word,pair⟩ := h
    cases pair with
    | value => exact .nil
    | branches pairs =>
      apply List.rel_map _ pairs
      intro x y linked
      exact ⟨List.rel_append (List.rel_reverse linked.1) word,Layout.ordered_cut law linked.2⟩
  · intro a b h
    obtain ⟨wa,qa⟩ := a
    obtain ⟨wb,qb⟩ := b
    obtain ⟨word,pair⟩ := h
    cases pair with
    | value related => exact .some ⟨List.rel_reverse word,related⟩
    | branches => exact .none

theorem Transfer.machine_order (tr : Transfer) (env : Engine.RelationEnv) {t u}
    (start : Layout.Related (V := Control.TermView.ofPattern) (slots tr.source.language tr.target.language) t u)
    (n : Nat) (q : AnswerDemand) : Results (slots tr.source.language tr.target.language)
      (tr.source.ask env t n q) (tr.target.ask env u n q) := by
  simpa only [RelatedResults,List.forall₂_eq_eq_eq,Results,Layout.Labeled] using
    machine_order_of_scan (ground_ordered (env := env) tr.control tr.guest) start n q

theorem Transfer.guest_order (tr : Transfer) (env : Engine.RelationEnv) {t u}
    (start : Layout.Related (V := Control.TermView.ofPattern) (slots tr.source.language tr.target.language) t u)
    (n : Nat) (q : AnswerDemand) : Results (slots tr.source.language tr.target.language)
      (tr.source.askGuest env t n q) (tr.target.askGuest env u n q) := by
  simpa only [RelatedResults,List.forall₂_eq_eq_eq,Results,Layout.Labeled] using
    guest_order_of_scan (ground_ordered (env := env) tr.control tr.guest) start n q

/-- Both texts pass their ordinary compiler and open-input sort check.
For either shared grain the typed public entry returns the same status and
an aligned sequence of proofs and results for every demand and budget. -/
theorem Transfer.typed_order (tr : Transfer) (grain : QueryGrain)
    {lib lib' : ModuleProgram.Library} {d d' : LanguageDef.ModuleSource.Document} {key key' theory theory'}
    {free free' bound bound' sort sort' t u} (env : Engine.RelationEnv)
    (source : compileLocal lib d key theory = .ok tr.source)
    (target : compileLocal lib' d' key' theory' = .ok tr.target)
    (typed : LanguageDef.WellSorted.OpenPatternWellSorted tr.source.language free bound sort t)
    (typed' : LanguageDef.WellSorted.OpenPatternWellSorted tr.target.language free' bound' sort' u)
    (start : Layout.Related (V := Control.TermView.ofPattern) (slots tr.source.language tr.target.language) t u)
    (rounds : Nat) (q : AnswerDemand) :
    ∃ a b, askAt grain lib d key env free bound sort t rounds q theory = .ok a ∧
      askAt grain lib' d' key' env free' bound' sort' u rounds q theory' = .ok b ∧
      Results (slots tr.source.language tr.target.language) a b := by
  refine ⟨_,_,(withInput_iff ..).mpr ⟨_,source,typed,rfl⟩,(withInput_iff ..).mpr ⟨_,target,typed',rfl⟩,?_⟩
  cases grain with
  | machineStep => exact tr.machine_order env start rounds q
  | guestContraction => exact tr.guest_order env start rounds q

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Relayout
