module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundBagConfluence

/-! # Reusable joining paths for literal bag rules
A path records the rule used at each step. Copies of an equal rule are
interchangeable only for this observer: bag endpoints, not physical
firings or their multiplicities. Replaying a word checks each take in
the reached bag. Eligibility of the rules is a separate catalogue check. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagJoinWitnesses
open GroundBagConfluence
open Relation
variable {A : Type} [DecidableEq A]

def fire? (r : Rule A) (s : Bag A) : Option (Bag A) :=
  if (r.1 : Bag A) ≤ s then some (issue r s) else none

def walk (s : Bag A) : List (Rule A) → Option (Bag A)
  | [] => some s
  | r::rs => (fire? r s).bind fun t => walk t rs

theorem single (r : Rule A) (s t : Bag A) :
    fire? r s=some t ↔ ∃ extra : Bag A, s=(r.1 : Bag A)+extra ∧ t=(r.2 : Bag A)+extra := by
  constructor
  · intro h; unfold fire? at h; split at h
    · cases h; exact ⟨_,(add_tsub_cancel_of_le ‹_›).symm,rfl⟩
    · contradiction
  · rintro ⟨rest,rfl,rfl⟩; simp [fire?,issue,Multiset.zero_le]

theorem walk_sound {rs word : List (Rule A)} {s t : Bag A}
    (inside : word ⊆ rs) (ran : walk s word=some t) : ReflTransGen (Step rs) s t := by
  induction word generalizing s with
  | nil => cases ran; exact .refl
  | cons r tail ih =>
    obtain ⟨u,first,later⟩ := Option.bind_eq_some_iff.mp ran
    exact .head ⟨r,inside (List.mem_cons_self ..),(single ..).mp first⟩
      (ih (fun _ h => inside (List.mem_cons_of_mem _ h)) later)

theorem walk_complete {rs : List (Rule A)} {s t : Bag A} (ran : ReflTransGen (Step rs) s t) :
    ∃ word : List (Rule A), word ⊆ rs ∧ walk s word=some t := by
  induction ran using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],by simp,rfl⟩
  | head first _ ih =>
    obtain ⟨r,hr,extra,source,target⟩ := first
    obtain ⟨tail,inside,run⟩ := ih
    exact ⟨r::tail,List.cons_subset.mpr ⟨hr,inside⟩,Option.bind_eq_some_iff.mpr ⟨_,(single ..).mpr ⟨_,source,target⟩,run⟩⟩

structure Proof (x y : Bag A) where
  left : List (Rule A)
  right : List (Rule A)
  target : Bag A
  left_ok : walk x left=some target
  right_ok : walk y right=some target

/-- Validate supplied words once, without trusting a claimed endpoint or
performing a global search. Neither a disabled take nor an unequal result
is a successful joining proof. -/
def certify (x y : Bag A) (l r : List (Rule A)) : Option (Proof x y) :=
  match hx : walk x l, hy : walk y r with
  | some a, some b => if eq : a=b then some ⟨l,r,a,hx,eq ▸ hy⟩ else none
  | _,_ => none

def Proof.uses {x y : Bag A} (p : Proof x y) := p.left++p.right
def Proof.available {x y : Bag A} (p : Proof x y) (rs : List (Rule A)) :=
  p.left.all (rs.contains ·) && p.right.all (rs.contains ·)

theorem available_iff {x y : Bag A} (p : Proof x y) (rs : List (Rule A)) :
    p.available rs=true ↔ p.left ⊆ rs ∧ p.right ⊆ rs := by
  simp [Proof.available,List.all_eq_true,List.subset_def]

theorem dependency_word {x y : Bag A} (p : Proof x y) (rs : List (Rule A)) :
    p.available rs = p.uses.all (rs.contains ·) := by simp [Proof.available,Proof.uses]

theorem retained {x y : Bag A} (p : Proof x y) {rs : List (Rule A)} (ok : p.available rs=true) :
    Join (ReflTransGen (Step rs)) x y := by
  obtain ⟨l,r⟩ := (available_iff ..).mp ok
  exact ⟨p.target,walk_sound l p.left_ok,walk_sound r p.right_ok⟩

theorem available_complete (rs : List (Rule A)) (x y : Bag A) :
    Join (ReflTransGen (Step rs)) x y ↔ ∃ p : Proof x y, p.available rs=true := by
  constructor
  · rintro ⟨v,l,r⟩
    obtain ⟨lw,li,hl⟩ := walk_complete l
    obtain ⟨rw,ri,hr⟩ := walk_complete r
    exact ⟨⟨lw,rw,v,hl,hr⟩,(available_iff ..).mpr ⟨li,ri⟩⟩
  · rintro ⟨p,h⟩; exact retained p h

theorem retained_after_append {x y : Bag A} (p : Proof x y) (rs extra : List (Rule A))
    (ok : p.available rs=true) : p.available (rs++extra)=true := by
  obtain ⟨l,r⟩ := (available_iff ..).mp ok
  exact (available_iff ..).mpr ⟨fun _ h => List.mem_append_left _ (l h), fun _ h => List.mem_append_left _ (r h)⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagJoinWitnesses
