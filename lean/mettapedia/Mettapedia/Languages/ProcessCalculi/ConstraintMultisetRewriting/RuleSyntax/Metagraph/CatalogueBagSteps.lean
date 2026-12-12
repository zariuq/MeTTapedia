module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagJoinWitnesses
public import Mathlib.Data.Multiset.Filter

/-! # A bag firing can select the next catalogue
The state has one selected catalogue and an ordinary data bag. A finite
rule entry names its source and target catalogue and a literal take/make
rule. A permission may thus be acquired or consumed in the data. A
single marked token gives an equivalent *mathematical encoding* for
reusing the bag solver; no such token is added to the guest space. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag
open GroundBagConfluence (Bag)
open _root_.Relation
variable {P A : Type}

structure Entry (P A : Type) where
  src : P
  dst : P
  body : GroundBagConfluence.Rule A
  deriving DecidableEq, Repr

abbrev World (P A : Type) := P × Bag A

def Step (rs : List (Entry P A)) (s t : World P A) :=
  ∃ e ∈ rs, s.1=e.src ∧ t.1=e.dst ∧ ∃ z : Bag A,
    s.2=(e.body.1 : Bag A)+z ∧ t.2=(e.body.2 : Bag A)+z

def pack (p : P) (s : Bag A) : Bag (P ⊕ A) := Sum.inl p ::ₘ s.map Sum.inr
def toRule (e : Entry P A) : GroundBagConfluence.Rule (P ⊕ A) :=
  (Sum.inl e.src :: e.body.1.map Sum.inr, Sum.inl e.dst :: e.body.2.map Sum.inr)

private def control : P ⊕ A → Option P := Sum.elim some (fun _ => none)
private def datum : P ⊕ A → Option A := Sum.elim (fun _ => none) some
private def controls (s : Bag (P ⊕ A)) := s.filterMap control
private def data_ (s : Bag (P ⊕ A)) := s.filterMap datum

private theorem controls_pack (p : P) (s : Bag A) : controls (pack p s)={p} := by
  change Multiset.filterMap control (Sum.inl p ::ₘ s.map Sum.inr)={p}
  rw [Multiset.filterMap_cons_some control _ _ rfl,Multiset.filterMap_map]
  have zero : ∀ t : Bag A, Multiset.filterMap (fun _ => (none : Option P)) t=0 := by
    intro t; induction t using Multiset.induction_on with
    | empty => rfl
    | cons a t ih => rw [Multiset.filterMap_cons_none a t rfl]; exact ih
  change p ::ₘ Multiset.filterMap (fun _ => none) s={p}
  rw [zero]; rfl

private theorem data_pack (p : P) (s : Bag A) : data_ (pack p s)=s := by
  change Multiset.filterMap datum (Sum.inl p ::ₘ s.map Sum.inr)=s
  rw [Multiset.filterMap_cons_none _ _ rfl,Multiset.filterMap_map]
  exact Multiset.filterMap_some _

theorem pack_injective {p q : P} {x y : Bag A} (h : pack p x=pack q y) : p=q ∧ x=y := by
  exact ⟨by simpa only [controls_pack,Multiset.singleton_inj] using congrArg controls h,
    by simpa only [data_pack] using congrArg data_ h⟩

private theorem split_bag (s : Bag (P ⊕ A)) :
    s=(controls s).map Sum.inl+(data_ s).map Sum.inr := by
  induction s using Multiset.induction_on with
  | empty => simp [controls,data_]
  | cons x s ih =>
    unfold controls data_ at ih ⊢
    cases x with
    | inl p =>
      rw [Multiset.filterMap_cons_some control _ _ rfl,Multiset.filterMap_cons_none _ _ rfl,
        Multiset.map_cons,Multiset.cons_add]
      exact congrArg (Sum.inl p ::ₘ ·) ih
    | inr a =>
      rw [Multiset.filterMap_cons_none _ _ rfl,Multiset.filterMap_cons_some datum _ _ rfl,
        Multiset.map_cons,Multiset.add_cons]
      exact congrArg (Sum.inr a ::ₘ ·) ih

private theorem residue {p q : P} {s input : Bag A} {rest : Bag (P ⊕ A)}
    (h : pack p s=pack q input+rest) : p=q ∧ s=input+data_ rest ∧ rest=(data_ rest).map Sum.inr := by
  have hc := congrArg controls h
  simp only [controls,Multiset.filterMap_add] at hc
  change controls (pack p s)=controls (pack q input)+controls rest at hc
  rw [controls_pack,controls_pack] at hc
  have sizes := congrArg Multiset.card hc
  simp only [Multiset.card_singleton,Multiset.card_add] at sizes
  have empty : controls rest=0 := Multiset.card_eq_zero.mp (by omega)
  rw [empty,add_zero] at hc
  have hd := congrArg data_ h
  simp only [data_,Multiset.filterMap_add] at hd
  change data_ (pack p s)=data_ (pack q input)+data_ rest at hd
  rw [data_pack,data_pack] at hd
  exact ⟨Multiset.singleton_inj.mp hc,hd,by simpa [empty] using split_bag rest⟩

private theorem input_ (e : Entry P A) : ((toRule e).1 : Bag (P ⊕ A))=pack e.src e.body.1 := rfl
private theorem output_ (e : Entry P A) : ((toRule e).2 : Bag (P ⊕ A))=pack e.dst e.body.2 := rfl

theorem frame (p : P) (s z : Bag A) : pack p (s+z)=pack p s+z.map Sum.inr := by
  simp [pack,Multiset.cons_add]

/-- Every encoded move from an actual world has an actual target world.
The converse holds with the same rule and the untouched data residue. -/
theorem one (rs : List (Entry P A)) (s : World P A) (target : Bag (P ⊕ A)) :
    GroundBagConfluence.Step (rs.map toRule) (pack s.1 s.2) target ↔
    ∃ t, Step rs s t ∧ target=pack t.1 t.2 := by
  constructor
  · rintro ⟨_,mem,rest,hx,ht⟩
    obtain ⟨e,inside,rfl⟩ := List.mem_map.mp mem
    rw [input_] at hx; rw [output_] at ht
    obtain ⟨src,bag_,remaining⟩ := residue hx
    refine ⟨(e.dst,(e.body.2 : Bag A)+data_ rest),⟨e,inside,src,rfl,_,bag_,rfl⟩,?_⟩
    simpa only [frame] using ht.trans (congrArg (_+·) remaining)
  · rintro ⟨t,⟨e,mem,src,dst,z,source,final⟩,rfl⟩
    exact ⟨toRule e,List.mem_map_of_mem mem,z.map Sum.inr,by rw [src,source,frame,input_],
      by rw [dst,final,frame,output_]⟩

theorem forward {rs : List (Entry P A)} {s t : World P A} (h : ReflTransGen (Step rs) s t) :
    ReflTransGen (GroundBagConfluence.Step (rs.map toRule)) (pack s.1 s.2) (pack t.1 t.2) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail ((one ..).mpr ⟨_,step,rfl⟩)

theorem backward {rs : List (Entry P A)} (s : World P A) {target : Bag (P ⊕ A)}
    (h : ReflTransGen (GroundBagConfluence.Step (rs.map toRule)) (pack s.1 s.2) target) :
    ∃ t, ReflTransGen (Step rs) s t ∧ target=pack t.1 t.2 := by
  induction h with
  | refl => exact ⟨s,.refl,rfl⟩
  | tail _ step ih =>
    obtain ⟨u,path,rfl⟩ := ih
    obtain ⟨t,issued,eq⟩ := (one ..).mp step
    exact ⟨t,path.tail issued,eq⟩

theorem join_exact (rs : List (Entry P A)) (x y : World P A) :
    Join (ReflTransGen (GroundBagConfluence.Step (rs.map toRule))) (pack x.1 x.2) (pack y.1 y.2) ↔
    Join (ReflTransGen (Step rs)) x y := by
  constructor
  · rintro ⟨raw,left,right⟩
    obtain ⟨t,l,rfl⟩ := backward x left
    obtain ⟨u,r,h⟩ := backward y right
    have same := pack_injective h
    exact ⟨t,l,Prod.ext same.1 same.2 ▸ r⟩
  · rintro ⟨t,l,r⟩; exact ⟨_,forward l,forward r⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBag
