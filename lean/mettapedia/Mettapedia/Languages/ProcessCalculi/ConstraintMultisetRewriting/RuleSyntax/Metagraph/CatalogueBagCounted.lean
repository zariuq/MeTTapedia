module

public import Mettapedia.Logic.Relation.ObservationTransport
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBagAuthority
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.DynamicCountRuns

/-! # Exact input-specific checking with changing count guards
At each reached world the selected rule reads its guard on that world's
data bag. The catalogue selector is not a data atom visible to a guard.
This reuses the bounded normal-form search; no balance assumption or
state-independent permission is needed for an individual ranked input.
It does not check all possible initial inventories. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag.Counted
open GroundBagConfluence (Bag)
open StableCountGuards (Guard)
open Mettapedia.Logic.Relation (IsNormal)
open Mettapedia.Logic.Relation.ObservationTransport (ExactEmbedding isNormal_transport)
open _root_.Relation
variable {P A : Type} [DecidableEq P] [DecidableEq A]

structure Entry (P A : Type) where
  src : P
  dst : P
  rule : StableCountGuards.Rule A
  deriving DecidableEq, Repr

def Step (rs : List (Entry P A)) (s t : World P A) :=
  ∃ e ∈ rs, s.1=e.src ∧ t.1=e.dst ∧ e.rule.guard.eval s.2.count=true ∧
    PositiveBagOverlaps.Runs e.rule.body s.2 t.2

def packWorld (s : World P A) : Bag (P ⊕ A) := pack s.1 s.2
def compileLiteral (e : Entry P A) : CatalogueBag.Entry P A :=
  ⟨e.src,e.dst,PositiveBagOverlaps.lower e.rule.body⟩

def compile (e : Entry P A) : StableCountGuards.Rule (P ⊕ A) :=
  let r := toRule (compileLiteral e)
  { body := { take := r.1, read := [], atLeast := [], make := r.2 }
    guard := e.rule.guard.map Sum.inr }

private theorem compiler (e : Entry P A) :
    PositiveBagOverlaps.lower (compile e).body = toRule (compileLiteral e) := by
  simp [compile,PositiveBagOverlaps.lower,PositiveBagOverlaps.reserve]

private theorem counts (s : World P A) (a : A) :
    (packWorld s).count (Sum.inr a)=s.2.count a := by
  change (Sum.inl s.1 ::ₘ s.2.map Sum.inr).count (Sum.inr a)=_
  rw [Multiset.count_cons_of_ne (by simp)]
  induction s.2 using Multiset.induction_on with
  | empty => rfl
  | cons b tail ih => simp [Multiset.count_cons,ih]

theorem guard_exact (g : Guard A) (s : World P A) :
    (g.map Sum.inr).eval (packWorld s).count=g.eval s.2.count := by
  rw [Guard.eval_map]
  exact Guard.eval_congr g (fun a _ => counts s a)

def active (rs : List (Entry P A)) (s : World P A) :=
  (rs.filter (fun e => e.rule.guard.eval s.2.count)).map compileLiteral

omit [DecidableEq P] in
theorem step_active (rs : List (Entry P A)) (s t : World P A) :
    Step rs s t ↔ CatalogueBag.Step (active rs s) s t := by
  constructor
  · rintro ⟨e,mem,left,right,ok,go⟩
    exact ⟨compileLiteral e,List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨mem,ok⟩,rfl⟩,left,right,
      (PositiveBagOverlaps.runs_exact ..).mp go⟩
  · rintro ⟨_,mem,left,right,go⟩
    obtain ⟨e,raw,rfl⟩ := List.mem_map.mp mem
    obtain ⟨inside,allowed⟩ := List.mem_filter.mp raw
    exact ⟨e,inside,left,right,allowed,(PositiveBagOverlaps.runs_exact ..).mpr go⟩

theorem original (rs : List (Entry P A)) (s : World P A) (target : Bag (P ⊕ A)) :
    StableCountGuards.Step (rs.map compile) (packWorld s) target ↔
      ∃ t, Step rs s t ∧ packWorld t=target := by
  have residual : StableCountGuards.Step (rs.map compile) (packWorld s) target ↔
       GroundBagConfluence.Step ((active rs s).map toRule) (packWorld s) target := by
    constructor
    · rintro ⟨_,mem,ok,go⟩
      obtain ⟨e,r,rfl⟩ := List.mem_map.mp mem
      have sufficient : e.rule.guard.eval s.2.count = true :=
        (guard_exact e.rule.guard s).symm.trans ok
      refine ⟨toRule (compileLiteral e),List.mem_map.mpr ⟨_,List.mem_map.mpr
        ⟨e,List.mem_filter.mpr ⟨r,sufficient⟩,rfl⟩,rfl⟩,?_⟩
      simpa only [compiler] using (PositiveBagOverlaps.runs_exact ..).mp go
    · rintro ⟨_,mem,residue,source,result⟩
      obtain ⟨_,here,rfl⟩ := List.mem_map.mp mem
      obtain ⟨e,active,rfl⟩ := List.mem_map.mp here
      obtain ⟨mem,allowed⟩ := List.mem_filter.mp active
      refine ⟨compile e,List.mem_map_of_mem mem,(guard_exact e.rule.guard s).trans allowed,
        (PositiveBagOverlaps.runs_exact ..).mpr ?_⟩
      rw [compiler]; exact ⟨residue,source,result⟩
  rw [residual]
  unfold packWorld
  rw [CatalogueBag.one]
  simp only [step_active,eq_comm (a:=target)]

def embedding (rs : List (Entry P A)) :
    ExactEmbedding (Step rs) (StableCountGuards.Step (rs.map compile)) :=
  ⟨packWorld,fun _ _ h => Prod.ext (pack_injective h).1 (pack_injective h).2,original rs⟩

def JoinsFrom (rs : List (Entry P A)) (s : World P A) :=
  ∀ x y, ReflTransGen (Step rs) s x → ReflTransGen (Step rs) s y →
    Join (ReflTransGen (Step rs)) x y

theorem joins_from (rs : List (Entry P A)) (s : World P A) :
    DynamicCountRuns.JoinsFrom (rs.map compile) (packWorld s) ↔ JoinsFrom rs s := by
  let e := embedding rs
  constructor
  · intro native x y left right
    obtain ⟨raw,l,r⟩ := native (packWorld x) (packWorld y)
      ((e.reach_iff ..).mpr ⟨x,left,rfl⟩) ((e.reach_iff ..).mpr ⟨y,right,rfl⟩)
    obtain ⟨u,ux,hu⟩ := (e.reach_iff ..).mp l
    obtain ⟨v,vy,hv⟩ := (e.reach_iff ..).mp r
    exact ⟨u,ux,(e.injective (hv.trans hu.symm)) ▸ vy⟩
  · intro source x y inputX inputY
    obtain ⟨a,la,rfl⟩ := (e.reach_iff ..).mp inputX
    obtain ⟨b,rb,rfl⟩ := (e.reach_iff ..).mp inputY
    obtain ⟨c,l,r⟩ := source _ _ la rb
    exact ⟨packWorld c,(e.reach_iff ..).mpr ⟨c,l,rfl⟩,(e.reach_iff ..).mpr ⟨c,r,rfl⟩⟩

def rank (p : P → Nat) (w : A → Nat) (rs : List (Entry P A)) :=
  DynamicCountRuns.ranked (Sum.elim p w) (rs.map compile)

def diagnose (p : P → Nat) (w : A → Nat) (rs : List (Entry P A)) (s : World P A) :=
  DynamicCountRuns.diagnose (Sum.elim p w) (rs.map compile) (packWorld s)

theorem one_normal {p : P → Nat} {w : A → Nat} {rs : List (Entry P A)}
    (ok : rank p w rs=true) (s t : World P A) :
    diagnose p w rs s = .unique (packWorld t) ↔
      JoinsFrom rs s ∧ ReflTransGen (Step rs) s t ∧ IsNormal (Step rs) t := by
  rw [diagnose,DynamicCountRuns.unique_result ok,joins_from,DynamicCountRuns.finals_exact ok]
  have reaches : ReflTransGen (StableCountGuards.Step (rs.map compile)) (packWorld s) (packWorld t) ↔
      ReflTransGen (Step rs) s t := by
    let e := embedding rs
    change ReflTransGen _ (e.embed s) (e.embed t) ↔ _
    rw [e.reach_iff]; exact ⟨fun ⟨u,reach,same⟩ => e.injective same ▸ reach,
      fun reach => ⟨t,reach,rfl⟩⟩
  rw [reaches]; exact and_congr_right (fun _ => and_congr_right (fun _ => isNormal_transport (embedding rs) t))

theorem different_normals {p : P → Nat} {w : A → Nat} {rs : List (Entry P A)} {s : World P A}
    {a b : Bag (P ⊕ A)} (h : diagnose p w rs s = .disagree a b) :
    ∃ x y, packWorld x=a ∧ packWorld y=b ∧ x≠y ∧
      ReflTransGen (Step rs) s x ∧ IsNormal (Step rs) x ∧
      ReflTransGen (Step rs) s y ∧ IsNormal (Step rs) y := by
  let e := embedding rs
  obtain ⟨ne,left,ln,right,rn⟩ := DynamicCountRuns.disagreement h
  obtain ⟨x,xp,hx⟩ := (e.reach_iff ..).mp left
  obtain ⟨y,yp,hy⟩ := (e.reach_iff ..).mp right
  exact ⟨x,y,hx,hy,fun eq => ne (hx.symm.trans ((congrArg packWorld eq).trans hy)),
    xp,(isNormal_transport e x).mp (hx ▸ ln),
    yp,(isNormal_transport e y).mp (hy ▸ rn)⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag.Counted
