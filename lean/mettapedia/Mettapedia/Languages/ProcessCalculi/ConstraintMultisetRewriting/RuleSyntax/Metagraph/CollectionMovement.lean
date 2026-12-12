module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContainedWorlds
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.SetMemberEdits

/-!
# Moving a member between heterogeneous collections

The three collection laws use the existing Pattern carrier. A bag or
sequence gives up one occurrence; a set gives up a canonical class.
Only a sequence requires a gap for the insertion. Selection,
scope transport and the grant for this move are separate decisions.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionMovement

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon)
open CollectionRoutes (Selector)
open CollectionMembers (split split_exact)

/-- A sequence insertion names a gap in `[0,length]`. Bag and set
insertions do not pretend to have logical gap positions. -/
inductive Placement where
  | member
  | gap (index : Nat)
  deriving DecidableEq

def vectorTake (xs : List Pattern) (i : Nat) : List (Pattern × List Pattern) :=
  (split xs).filterMap fun (front,v,back) =>
    if front.length = i then some (v,front++back) else none

theorem vector_exact (xs : List Pattern) (i : Nat) (v : Pattern) (residue : List Pattern) :
    (v,residue) ∈ vectorTake xs i ↔
      ∃ front back, xs = front++v::back ∧ front.length=i ∧ residue=front++back := by
  simp only [vectorTake,List.mem_filterMap,Prod.exists]
  constructor
  · rintro ⟨front,a,back,exists_,chosen⟩
    split at chosen
    · obtain ⟨rfl,rfl⟩ := Option.some.inj chosen
      exact ⟨_,_,(split_exact ..).mp exists_,‹_›,rfl⟩
    · contradiction
  · rintro ⟨front,back,rfl,idx,rfl⟩
    exact ⟨front,v,back,(split_exact ..).mpr rfl,by simp [idx]⟩

/-- Member positions are relative to the selected representative.
A set member identifies a class rather than a particular raw spelling. -/
inductive MemberId where
  | slot (index : Nat)
  | memberClass (key : Pattern)
  deriving DecidableEq

structure Pick where
  origin : MemberId
  value : Pattern
  remaining : Pattern
  deriving DecidableEq

def bagTagged (key : Pattern) (xs : List Pattern) : List (MemberId × Pattern × List Pattern) :=
  (split xs).filterMap fun (front,v,back) =>
    if canon v = canon key then some (.slot front.length,v,front++back) else none

private theorem bagTagged_forget (key : Pattern) (xs : List Pattern) :
    (bagTagged key xs).map Prod.snd = ContainedWorlds.takeOne key xs := by
  simp only [bagTagged,ContainedWorlds.takeOne,List.map_filterMap]
  apply congrArg (fun f => (split xs).filterMap f)
  funext item
  rcases item with ⟨front,v,back⟩
  by_cases eq : canon v = canon key <;> simp [eq]

def selected (k : CollType) (key : Selector) (xs : List Pattern) : List (MemberId × Pattern × List Pattern) :=
  match k,key with
  | .vec,.field i => (vectorTake xs i).map (.slot i,·)
  | .hashBag,.member v => bagTagged v xs
  | .hashSet,.member v => (SetMemberEdits.eraseClass xs v).toList.map (.memberClass (canon v),canon v,·)
  | _,_ => []

def take (at_ : Pattern) (key : Selector) : List Pick :=
  match at_ with
  | .collection k xs none => (selected k key xs).map fun (origin,v,ys) => ⟨origin,v,.collection k ys none⟩
  | _ => []

def place (at_ : Pattern) (where_ : Placement) (value : Pattern) : Option Pattern :=
  match at_,where_ with
  | .collection .vec xs none,.gap i =>
    if i ≤ xs.length then some (.collection .vec (xs.take i ++ value::xs.drop i) none) else none
  | .collection .hashBag xs none,.member => some (.collection .hashBag (value::xs) none)
  | .collection .hashSet xs none,.member => some (.collection .hashSet (SetMemberEdits.adjoin xs value) none)
  | _,_ => none

theorem take_vector_at (xs : List Pattern) (i : Nat) (inside : i < xs.length) :
    ⟨.slot i,xs[i],.collection .vec (xs.eraseIdx i) none⟩ ∈
      take (.collection .vec xs none) (.field i) := by
  have splitAt : xs = xs.take i ++ xs[i] :: xs.drop (i+1) := by
    rw [List.getElem_cons_drop inside, List.take_append_drop]
  apply List.mem_map.mpr
  refine ⟨⟨.slot i,xs[i],xs.eraseIdx i⟩, ?_, rfl⟩
  apply List.mem_map.mpr
  exact ⟨(xs[i],xs.eraseIdx i), (vector_exact ..).mpr ⟨xs.take i,xs.drop (i+1),
    splitAt,List.length_take_of_le inside.le,List.eraseIdx_eq_take_drop_succ _ _⟩,rfl⟩

/-- Bag membership chooses an occurrence, not an arbitrary spelling of
its class. The split records the actual slot and its untouched siblings. -/
theorem take_bag_exact (xs : List Pattern) (key : Pattern) (p : Pick) :
    p ∈ take (.collection .hashBag xs none) (.member key) ↔
      ∃ pre post, xs = pre ++ p.value :: post ∧ p.origin = .slot pre.length ∧
        p.remaining = .collection .hashBag (pre ++ post) none ∧ canon p.value = canon key := by
  simp only [take,selected,List.mem_map,bagTagged,List.mem_filterMap]
  constructor
  · rintro ⟨⟨i,value,left⟩,⟨⟨pre,v,post⟩,picked,selected_⟩,rfl⟩
    by_cases same : canon v = canon key
    · obtain ⟨rfl,rfl,rfl⟩ := by simpa [same] using selected_
      exact ⟨pre,post,(split_exact ..).mp picked,rfl,rfl,same⟩
    · simp [same] at selected_
  · rintro ⟨pre,post,shape,origin,residue,same⟩
    exact ⟨⟨.slot pre.length,p.value,pre++post⟩,
      ⟨(pre,p.value,post),(split_exact ..).mpr shape,by simp [same]⟩,
      by cases p; simp_all⟩

theorem take_bag_at (pre post : List Pattern) (value key : Pattern) (same : canon value = canon key) :
    ⟨.slot pre.length,value,.collection .hashBag (pre++post) none⟩ ∈
      take (.collection .hashBag (pre++value::post) none) (.member key) :=
  (take_bag_exact ..).mpr ⟨pre,post,rfl,rfl,rfl,same⟩

theorem take_bag_at_index (xs : List Pattern) (i : Nat) (key : Pattern) {v : Pattern}
    (read : xs[i]? = some v) (same : canon v = canon key) :
    ⟨.slot i,v,.collection .hashBag (xs.eraseIdx i) none⟩ ∈
      take (.collection .hashBag xs none) (.member key) := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp read
  have splitAt : xs = xs.take i ++ xs[i] :: xs.drop (i+1) := by
    rw [List.getElem_cons_drop lt,List.take_append_drop]
  exact (take_bag_exact ..).mpr ⟨xs.take i,xs.drop (i+1),splitAt,
    by rw [List.length_take_of_le lt.le],by rw [List.eraseIdx_eq_take_drop_succ],same⟩

theorem take_bag_slot (pre post : List Pattern) (value key : Pattern) {p : Pick}
    (hit : p ∈ take (.collection .hashBag (pre++value::post) none) (.member key))
    (slot : p.origin = .slot pre.length) :
    p = ⟨.slot pre.length,value,.collection .hashBag (pre++post) none⟩ := by
  obtain ⟨left,right,shape,index,residue,_⟩ := (take_bag_exact ..).mp hit
  have length := MemberId.slot.inj (slot.symm.trans index)
  have front : pre = left := by
    have same := congrArg (List.take pre.length) shape
    rwa [List.take_append_length,length,List.take_append_length] at same
  subst left
  have tail : value::post = p.value::right := List.append_cancel_left shape
  obtain ⟨hv,hr⟩ := List.cons.inj tail
  cases p
  simp_all

theorem bag_conserves (xs : List Pattern) (key v : Pattern) (left : List Pattern) (origin : MemberId)
    (used : ⟨origin,v,Pattern.collection .hashBag left none⟩ ∈ take (.collection .hashBag xs none) (.member key)) :
    (xs : Multiset Pattern) = v ::ₘ (left : Multiset Pattern) := by
  obtain ⟨⟨oldRef,old,residue⟩,mem,equal⟩ := List.mem_map.mp used
  simp only [Pick.mk.injEq,Pattern.collection.injEq,true_and,and_true] at equal
  obtain ⟨rfl,rfl,rfl⟩ := equal
  have observed : (old,residue) ∈ (bagTagged key xs).map Prod.snd := List.mem_map_of_mem mem
  rw [bagTagged_forget] at observed
  exact ContainedWorlds.take_conserves observed

theorem set_consumes_class (xs : List Pattern) (key v : Pattern) (left : List Pattern) (origin : MemberId)
    (used : ⟨origin,v,Pattern.collection .hashSet left none⟩ ∈ take (.collection .hashSet xs none) (.member key)) :
    origin = .memberClass (canon key) ∧ v = canon key ∧ ∀ q : Pattern, SetMemberEdits.has left q ↔
      SetMemberEdits.has xs q ∧ canon q ≠ canon key := by
  simp only [take,selected,List.map_map,List.mem_map] at used
  obtain ⟨ys,shown,same⟩ := used
  simp only [Function.comp_def,Pick.mk.injEq,Pattern.collection.injEq,true_and,and_true] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  exact ⟨rfl,rfl,SetMemberEdits.eraseClass_membership (Option.mem_toList.mp shown)⟩

private theorem selected_sublist (k : CollType) (key : Selector) (xs ys : List Pattern)
    (id : MemberId) (v : Pattern) (hit : (id,v,ys) ∈ selected k key xs) : List.Sublist ys xs := by
  cases k <;> cases key <;> simp only [selected,List.mem_nil_iff] at hit
  · obtain ⟨⟨a,bs⟩,chosen,e⟩ := List.mem_map.mp hit
    cases e
    obtain ⟨l,r,rfl,_,rfl⟩ := (vector_exact ..).mp chosen
    exact (List.sublist_cons_self _ r).append_left l
  · rename_i key
    unfold bagTagged at hit
    obtain ⟨⟨l,a,r⟩,chosen,e⟩ := List.mem_filterMap.mp hit
    by_cases ok : canon a = canon key
    · have eq : some (MemberId.slot l.length,a,l++r) = some (id,v,ys) := by simpa [ok] using e
      have residue : l++r = ys := congrArg (fun (tr : MemberId × Pattern × List Pattern) => tr.2.2)
        (Option.some.inj eq)
      rw [← residue,(split_exact ..).mp chosen]
      exact (List.sublist_cons_self a r).append_left l
    · simp [ok] at e
  · obtain ⟨z,chosen,e⟩ := List.mem_map.mp hit
    cases e
    have observed := Option.mem_toList.mp chosen
    unfold SetMemberEdits.eraseClass at observed
    split at observed
    · obtain rfl := Option.some.inj observed
      exact List.filter_sublist
    · contradiction

/-- All three takes retain a physical subsequence. In particular,
set erasure does not normalize or replace any surviving element. -/
theorem take_sublist {p : Pattern} {key : Selector} {picked : Pick} (hit : picked ∈ take p key) :
    ∃ k xs ys, p = .collection k xs none ∧ picked.remaining = .collection k ys none ∧ List.Sublist ys xs := by
  cases p <;> try contradiction
  case collection k xs rest =>
    cases rest <;> try contradiction
    obtain ⟨⟨id,v,ys⟩,found,rfl⟩ := List.mem_map.mp hit
    exact ⟨_,_,_,rfl,rfl,selected_sublist _ _ _ _ _ _ found⟩

/-- A take removes precisely its selected slot or its entire
selected class. This also fixes the positions of the surviving
members for clients that attach observations to them. -/
inductive Taken : Pattern → Pick → Prop where
  | slot (k : CollType) (seqOrBag : k ≠ .hashSet) (l r : List Pattern) (v : Pattern) :
      Taken (.collection k (l++v::r) none) ⟨.slot l.length,v,.collection k (l++r) none⟩
  | class (xs ys : List Pattern) (v : Pattern)
      (removed : SetMemberEdits.eraseClass xs v = some ys) :
      Taken (.collection .hashSet xs none) ⟨.memberClass (canon v),canon v,.collection .hashSet ys none⟩

private theorem selected_taken (k : CollType) (key : Selector) (xs ys : List Pattern)
    (id : MemberId) (v : Pattern) (hit : (id,v,ys) ∈ selected k key xs) :
    Taken (.collection k xs none) ⟨id,v,.collection k ys none⟩ := by
  cases k <;> cases key <;> simp only [selected,List.mem_nil_iff] at hit
  · obtain ⟨⟨a,bs⟩,chosen,e⟩ := List.mem_map.mp hit
    cases e
    obtain ⟨l,r,rfl,idx,rfl⟩ := (vector_exact ..).mp chosen
    subst idx
    exact .slot _ (by decide) _ _ _
  · rename_i key
    unfold bagTagged at hit
    obtain ⟨⟨l,a,r⟩,chosen,e⟩ := List.mem_filterMap.mp hit
    by_cases ok : canon a = canon key
    · have eq : some (MemberId.slot l.length,a,l++r) = some (id,v,ys) := by simpa [ok] using e
      cases (Option.some.inj eq)
      rw [(split_exact ..).mp chosen]
      exact .slot _ (by decide) _ _ _
    · simp [ok] at e
  · obtain ⟨z,chosen,e⟩ := List.mem_map.mp hit
    cases e
    exact .class _ _ _ (Option.mem_toList.mp chosen)

theorem take_taken {p : Pattern} {key : Selector} {picked : Pick} (hit : picked ∈ take p key) :
    Taken p picked := by
  cases p <;> try contradiction
  case collection k xs rest =>
    cases rest <;> try contradiction
    obtain ⟨⟨id,v,ys⟩,found,rfl⟩ := List.mem_map.mp hit
    exact selected_taken _ _ _ _ _ _ found

structure Move where
  origin : MemberId
  selected : Pattern
  delivered : Pattern
  remaining : Pattern
  destination : Pattern
  deriving DecidableEq

/-- Carry is the client's scope transport. It can refuse, for
example when the selected part cannot cross the destination binder.
Authorization is checked on the actual original and delivered values. -/
def moves (carry : Pattern → Option Pattern) (grant : Pattern → Pattern → Pattern → Pattern → Bool)
    (from_ to_ : Pattern) (choose : Selector) (where_ : Placement) : List Move :=
  (take from_ choose).filterMap fun picked => do
    let u ← carry picked.value
    if !grant from_ to_ picked.value u then none else
      (place to_ where_ u).map fun target => ⟨picked.origin,picked.value,u,picked.remaining,target⟩

theorem moves_exact (carry : Pattern → Option Pattern) (grant : Pattern → Pattern → Pattern → Pattern → Bool)
    (from_ to_ : Pattern) (choose : Selector) (where_ : Placement) (m : Move) :
    m ∈ moves carry grant from_ to_ choose where_ ↔
      ⟨m.origin,m.selected,m.remaining⟩ ∈ take from_ choose ∧
      carry m.selected = some m.delivered ∧ grant from_ to_ m.selected m.delivered = true ∧
      place to_ where_ m.delivered = some m.destination := by
  simp only [moves,List.mem_filterMap,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨origin,v,left⟩,used,u,carried,published⟩
    cases decision : grant from_ to_ v u
    · simp [decision] at published
    · obtain ⟨result,there,rfl⟩ := Option.map_eq_some_iff.mp (by simpa [decision] using published)
      exact ⟨used,carried,decision,there⟩
  · rintro ⟨used,carried,yes,there⟩
    exact ⟨⟨m.origin,m.selected,m.remaining⟩,used,m.delivered,carried,by simp [there,yes]⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionMovement
