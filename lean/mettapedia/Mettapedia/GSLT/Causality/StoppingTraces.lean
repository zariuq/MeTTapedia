module

public import Mettapedia.GSLT.Causality.EventConcurrency

/-!
# Stopping observations on Mazurkiewicz traces

A chronological first-hit time counts firings from zero and samples the
initial state. A finite causal prefix is a left factor in the trace category.
On a commuting square the two intermediate states can yield different
chronological readings even though both paths have the same endpoint.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Causality.StoppingTraces

open Core.InteractionEvent OccurrenceHistory Mazurkiewicz
open OccurrencePath (append)

universe u v w
variable {S : GSLT.{u}} {P : InteractionPresentation.{v,w} S}
variable {I : SiteIndependence P} {s m t : S.Term}

def passage (goal : S.Term → Bool) {s t : S.Term} : OccurrencePath P s t → Bool
  | .refl s => goal s
  | @OccurrencePath.cons _ _ x _ _ _ rest => goal x || passage goal rest

def firstHit (goal : S.Term → Bool) {s t : S.Term} : OccurrencePath P s t → Option Nat
  | .refl s => if goal s then some 0 else none
  | @OccurrencePath.cons _ _ x _ _ _ rest =>
      if goal x then some 0 else (firstHit goal rest).map Nat.succ

theorem firstHit_present (goal : S.Term → Bool) (p : OccurrencePath P s t) :
    (firstHit goal p).isSome = passage goal p := by
  induction p with
  | refl x => cases h : goal x <;> simp [firstHit,passage,h]
  | @cons x _ _ _ rest ih => cases h : goal x <;> simp [firstHit,passage,h,ih]

theorem passage_append (goal : S.Term → Bool) (p : OccurrencePath P s m) (q : OccurrencePath P m t) :
    passage goal (append p q) = (passage goal p || passage goal q) := by
  induction p with
  | refl x =>
    cases q <;> simp [append,passage]
  | cons o rest ih => simp only [append,passage,ih,Bool.or_assoc]

private theorem passage_at_source (goal : S.Term → Bool) (q : OccurrencePath P s t) (h : goal s = true) :
    firstHit goal q = some 0 := by cases q <;> simp [firstHit,h]

theorem firstHit_append (goal : S.Term → Bool) (p : OccurrencePath P s m) (q : OccurrencePath P m t) :
    firstHit goal (append p q) =
      (firstHit goal p).orElse (fun _ => (firstHit goal q).map (p.sites.length + ·)) := by
  induction p with
  | refl x =>
    cases h : goal x
    · simp [append,firstHit,h,OccurrencePath.sites]
    · simp [append,firstHit,h,OccurrencePath.sites,passage_at_source goal q h]
  | @cons x middle _ o rest ih =>
    cases h : goal x
    · simp only [append,firstHit,h,ite_false,Bool.false_eq_true,ih,OccurrencePath.sites,List.length_cons]
      cases firstHit goal rest <;> cases firstHit goal q <;> simp [Nat.succ_add,Nat.add_assoc]
    · simp [append,firstHit,h]

theorem length_invariant {p q : OccurrencePath P s t} (related : DiamondEq I p q) :
    p.sites.length = q.sites.length := by
  have same := (bagValuation_descends I p q related)
  simpa only [bagValuation_onPath,OccurrencePath.siteBag,Multiset.coe_card] using congrArg Multiset.card same

private theorem passage_cast (goal : S.Term → Bool) {a b : S.Term} (eq : a = b)
    (p : OccurrencePath P s a) : passage goal (eq ▸ p : OccurrencePath P s b) = passage goal p := by
  cases eq; rfl

private theorem firstHit_cast (goal : S.Term → Bool) {a b : S.Term} (eq : a = b)
    (p : OccurrencePath P s a) : firstHit goal (eq ▸ p : OccurrencePath P s b) = firstHit goal p := by
  cases eq; rfl

/-- In a two-firing tile a goal already seen at the source or guaranteed
at the common target masks any transient difference in passage. -/
theorem passage_tile (goal : S.Term → Bool) (tile : IndependenceTile P I s) :
    passage goal tile.path = passage goal tile.pathSwap' ↔
      (goal s = false → goal tile.second.target = false →
        goal tile.first.target = goal tile.altFirst.target) := by
  rw [IndependenceTile.pathSwap',passage_cast]
  simp only [IndependenceTile.path,IndependenceTile.pathSwap,passage,tile.close]
  cases goal s <;> cases goal tile.altSecond.target <;> cases goal tile.first.target <;>
    cases goal tile.altFirst.target <;> decide

/-- Clock readings can distinguish a goal seen halfway around the square
from the same goal seen only at its endpoint. -/
theorem firstHit_tile (goal : S.Term → Bool) (tile : IndependenceTile P I s) :
    firstHit goal tile.path = firstHit goal tile.pathSwap' ↔
      (goal s = false → goal tile.first.target = goal tile.altFirst.target) := by
  rw [IndependenceTile.pathSwap',firstHit_cast]
  simp only [IndependenceTile.path,IndependenceTile.pathSwap,firstHit,tile.close]
  cases goal s <;> cases goal tile.altSecond.target <;> cases goal tile.first.target <;>
    cases goal tile.altFirst.target <;> decide

theorem passage_descends_iff (I : SiteIndependence P) (goal : S.Term → Bool) :
    (∀ {s t : S.Term} (p q : OccurrencePath P s t), DiamondEq I p q → passage goal p = passage goal q) ↔
      ∀ {s : S.Term} (tile : IndependenceTile P I s), goal s = false → goal tile.second.target = false →
        goal tile.first.target = goal tile.altFirst.target := by
  constructor
  · intro desc s tile; exact (passage_tile goal tile).mp (desc _ _ (.swap tile))
  · intro tiles s t p q rel
    induction rel with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ik => exact ih.trans ik
    | swap tile => exact (passage_tile goal tile).mpr (tiles tile)
    | cong_left pre _ ih => simp only [passage_append,ih]
    | cong_right post _ ih => simp only [passage_append,ih]

theorem firstHit_descends_iff (I : SiteIndependence P) (goal : S.Term → Bool) :
    (∀ {s t : S.Term} (p q : OccurrencePath P s t), DiamondEq I p q → firstHit goal p = firstHit goal q) ↔
      ∀ {s : S.Term} (tile : IndependenceTile P I s), goal s = false →
        goal tile.first.target = goal tile.altFirst.target := by
  constructor
  · intro desc s tile; exact (firstHit_tile goal tile).mp (desc _ _ (.swap tile))
  · intro tiles s t p q rel
    induction rel with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ik => exact ih.trans ik
    | swap tile => exact (firstHit_tile goal tile).mpr (tiles tile)
    | cong_left pre _ ih => simp only [firstHit_append,ih]
    | cong_right post related ih => simp only [firstHit_append,ih,length_invariant related]

/-- A cut marks a reachable causal prefix of a trace. Different cuts can
be incomparable in this prefix order. -/
def HasCut (goal : S.Term → Bool) (trace : TraceHom I s t) : Prop :=
  ∃ (u : S.Term) (p : TraceHom I s u) (q : TraceHom I u t), goal u = true ∧ appendTrace p q = trace

private theorem passage_split (goal : S.Term → Bool) (path : OccurrencePath P s t) :
    passage goal path = true ↔ ∃ (u : S.Term) (p : OccurrencePath P s u) (q : OccurrencePath P u t),
      goal u = true ∧ append p q = path := by
  constructor
  · induction path with
    | refl u => intro h; exact ⟨u,.refl _,.refl _,h,rfl⟩
    | @cons x mid end_ o rest ih =>
      intro h
      rcases Bool.or_eq_true_iff.mp h with now | later
      · exact ⟨x,.refl _,.cons o rest,now,rfl⟩
      · obtain ⟨u,p,q,yes,eq⟩ := ih later
        exact ⟨u,.cons o p,q,yes,by rw [append,eq]⟩
  · rintro ⟨u,p,q,yes,rfl⟩
    rw [passage_append]
    have hit := passage_at_source goal q yes
    have seen := firstHit_present goal q
    rw [hit] at seen
    simp [← seen]

/-- A persistent state predicate has the same passage verdict on every
path to a given endpoint. -/
theorem persistent_passage (goal : S.Term → Bool)
    (closed : ∀ {x y}, Occurrence P x y → goal x = true → goal y = true)
    (p : OccurrencePath P s t) : passage goal p = goal t := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro seen
    obtain ⟨_,_,post,hit,_⟩ := (passage_split goal p).mp seen
    exact EventConcurrency.OccurrencePath.preserves _ closed post hit
  · intro hit
    exact (passage_split goal p).mpr ⟨t,p,.refl _,hit,OccurrencePath.append_refl p⟩

/-- A cut exists precisely when one linearization of this trace actually
visits a goal state. It need not be a prefix of the particular linearization
used to present the trace. -/
theorem cut_iff_some_linearization (goal : S.Term → Bool) (p : OccurrencePath P s t) :
    HasCut goal (mkTrace (indep := I) p) ↔
      ∃ q : OccurrencePath P s t, DiamondEq I p q ∧ passage goal q = true := by
  constructor
  · rintro ⟨u,pre,post,yes,whole⟩
    induction pre using Quotient.inductionOn with | _ a =>
      induction post using Quotient.inductionOn with | _ b =>
        change appendTrace (mkTrace a) (mkTrace b) = mkTrace p at whole
        rw [appendTrace_mk] at whole
        exact ⟨append a b, Quotient.exact whole.symm, (passage_split goal _).mpr ⟨u,a,b,yes,rfl⟩⟩
  · rintro ⟨q,related,seen⟩
    obtain ⟨u,a,b,yes,rfl⟩ := (passage_split goal q).mp seen
    exact ⟨u,mkTrace a,mkTrace b,yes,(appendTrace_mk a b).trans (mkTrace_sound related).symm⟩

/-- Under the local passage law, quantifying over all causal cuts agrees
with sampling the particular schedule at hand. -/
theorem cut_iff_passage (goal : S.Term → Bool)
    (tiles : ∀ {s : S.Term} (tile : IndependenceTile P I s),
      goal s = false → goal tile.second.target = false → goal tile.first.target = goal tile.altFirst.target)
    (p : OccurrencePath P s t) :
    HasCut goal (mkTrace (indep := I) p) ↔ passage goal p = true := by
  rw [cut_iff_some_linearization]
  constructor
  · rintro ⟨q,related,yes⟩
    exact ((passage_descends_iff I goal).mpr tiles p q related).trans yes
  · exact fun yes => ⟨p,.refl _,yes⟩

def horizontal (s : gridTheory.Term) := s.1
def horizontalOnly (s : gridTheory.Term) := s.1 && !s.2

/-- On the toggle grid a horizontal firing eventually sets the first flag
even when a later firing clears it. This passage verdict is determined by
the initial flag and the multiset of sites. -/
theorem horizontal_passage {x y : gridTheory.Term} (p : OccurrencePath gridPresentation x y) :
    passage horizontal p = true ↔ horizontal x = true ∨ GridSite.horiz ∈ p.sites := by
  induction p with
  | refl x =>
    change horizontal x = true ↔ horizontal x = true ∨ GridSite.horiz ∈ ([] : List GridSite)
    simp
  | @cons x mid end_ o rest ih =>
    rw [passage, Bool.or_eq_true_iff, ih]
    obtain ⟨site,event⟩ := o
    cases site with
    | horiz =>
      have next : mid = (!x.1,x.2) := event.down
      subst mid
      let sites : List GridSite := rest.sites
      change (x.1 = true ∨ (!x.1) = true ∨ GridSite.horiz ∈ sites) ↔
        x.1 = true ∨ GridSite.horiz ∈ GridSite.horiz :: sites
      by_cases flag : x.1 = true <;> simp [flag]
    | vert =>
      have next : mid = (x.1,!x.2) := event.down
      subst mid
      let sites : List GridSite := rest.sites
      change (x.1 = true ∨ x.1 = true ∨ GridSite.horiz ∈ sites) ↔
        x.1 = true ∨ GridSite.horiz ∈ GridSite.vert :: sites
      simp

theorem grid_passage_invariant {x y : gridTheory.Term} (p q : OccurrencePath gridPresentation x y)
    (related : DiamondEq gridIndep p q) : passage horizontal p = passage horizontal q := by
  have bags := bagValuation_descends gridIndep p q related
  simp only [bagValuation_onPath] at bags
  have member : GridSite.horiz ∈ p.sites ↔ GridSite.horiz ∈ q.sites := by
    change GridSite.horiz ∈ p.siteBag ↔ GridSite.horiz ∈ q.siteBag
    rw [bags]
  apply Bool.eq_iff_iff.mpr
  rw [horizontal_passage p,horizontal_passage q,member]

theorem grid_clock_changes :
    firstHit horizontal gridTile.path = some 1 ∧ firstHit horizontal gridTile.pathSwap' = some 2 ∧
    passage horizontal gridTile.path = true ∧ passage horizontal gridTile.pathSwap' = true := by decide

theorem grid_cut_can_be_unvisited :
    HasCut horizontalOnly (mkTrace (indep := gridIndep) gridTile.pathSwap') ∧
      passage horizontalOnly gridTile.pathSwap' = false := by
  constructor
  · exact (cut_iff_some_linearization horizontalOnly _).mpr ⟨gridTile.path,.symm (.swap gridTile),rfl⟩
  · rfl

end Mettapedia.GSLT.Causality.StoppingTraces
