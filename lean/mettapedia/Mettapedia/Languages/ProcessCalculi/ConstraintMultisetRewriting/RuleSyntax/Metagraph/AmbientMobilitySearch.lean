module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobilityPublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagOccurrencePairs

@[expose] public section

/-!
# Search for entry and departure by occurrence

Both searches retain three slots: the participant roles and the
capability in the mover. Entry has two outer roles. Departure has
one outer holder and one member inside it. Candidate selection reads
the entry values and the grant, without building the enclosing result.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.Search

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (Same canon canon_collection arrange_perm)
open BagOccurrencePairs (remainingSlot)

abbrev Key := Nat × Nat × Nat
abbrev Grant := Pattern → Pattern → Pattern → Pattern → Bool

def slots (p : Option Pattern) : Finset Nat :=
  ((p.bind parts).map (fun q => Finset.range q.2.length)).getD ∅

def child (p : Option Pattern) (i : Nat) : Option Pattern :=
  (p.bind parts).bind fun q => q.2[i]?

def partners (xs : List Pattern) (i : Nat) : Direction → Finset Nat
  | .inward => Finset.range xs.length
  | .outward => slots xs[i]?

def capabilitySlots (xs : List Pattern) (i j : Nat) : Direction → Finset Nat
  | .inward => slots xs[i]?
  | .outward => slots (child xs[i]? j)

structure Read where
  name : Pattern
  members : List Pattern
  mover : Pattern

def roles (xs : List Pattern) (i j : Nat) : Direction → Option Read
  | .inward =>
    if i = j then none else (xs[j]?.bind parts).bind fun (name,members) =>
      xs[i]?.map fun mover => ⟨name,members,mover⟩
  | .outward => (xs[i]?.bind parts).bind fun (name,members) =>
    members[j]?.map fun mover => ⟨name,members,mover⟩

def permissions (g : Grant) (xs : List Pattern) (d : Direction) (r : Read) (carried : Pattern) : Bool :=
  match d with
  | .inward => g (bag xs) (bag r.members) r.mover carried
  | .outward => g (bag r.members) (bag xs) r.mover carried

def offered (g : Grant) (xs : List Pattern) (d : Direction) (key : Key) :
    Option (Read × Pattern) :=
  (roles xs key.1 key.2.1 d).bind fun r =>
    (advance d r.name key.2.2 r.mover).bind fun carried =>
      if permissions g xs d r carried then some (r,carried) else none

def patch (xs : List Pattern) (key : Key) (r : Read) (carried : Pattern) : Direction → Pattern
  | .inward =>
    bag ((xs.eraseIdx key.1).set (remainingSlot key.1 key.2.1)
      (ambient r.name (bag (carried :: r.members))))
  | .outward => bag (carried :: xs.set key.1 (ambient r.name (bag (r.members.eraseIdx key.2.1))))

def result (g : Grant) (xs : List Pattern) (d : Direction) (key : Key) : Option Pattern :=
  (offered g xs d key).map fun (r,carried) => patch xs key r carried d

def candidates (xs : List Pattern) (d : Direction) : Finset Key :=
  (Finset.range xs.length).biUnion fun i =>
    (partners xs i d).biUnion fun j => (capabilitySlots xs i j d).image (fun k => (i,j,k))

def search (g : Grant) (xs : List Pattern) (d : Direction) : Finset Key :=
  (candidates xs d).filter fun key => (offered g xs d key).isSome

theorem candidates_exact (xs : List Pattern) (d : Direction) (i j k : Nat) :
    (i,j,k) ∈ candidates xs d ↔ i < xs.length ∧ j ∈ partners xs i d ∧ k ∈ capabilitySlots xs i j d := by
  simp [candidates,Finset.mem_biUnion,Finset.mem_image]

private theorem slot_of_read {xs : List Pattern} {i : Nat} {a : Pattern} (read : xs[i]? = some a) :
    i < xs.length := (List.getElem?_eq_some_iff.mp read).1

private theorem live_capability {w : Pattern} {n : Pattern} {d : Direction} {k : Nat} {carried : Pattern}
    (found : advance d n k w = some carried) : k ∈ slots (some w) := by
  unfold advance at found
  change ((parts w).bind _) = some carried at found
  obtain ⟨⟨name,xs⟩,atWorld,redex⟩ := Option.bind_eq_some_iff.mp found
  have lt : k < xs.length := by
    by_contra absent
    have none_ := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt absent)
    dsimp only at redex
    simp [none_] at redex
  simpa only [slots,Option.bind_some,atWorld,Option.map_some,Option.getD_some,Finset.mem_range] using lt

theorem roles_in {xs : List Pattern} {i j : Nat} {r : Read} :
    roles xs i j .inward = some r ↔
      i ≠ j ∧ xs[i]? = some r.mover ∧ ∃ q, xs[j]? = some q ∧ parts q = some (r.name,r.members) := by
  by_cases ne : i = j
  · simp [roles,ne]
  · have recipe : roles xs i j .inward =
        (xs[j]?.bind parts).bind (fun p => xs[i]?.map (fun mover => ⟨p.1,p.2,mover⟩)) := by
      simp [roles,ne]
    rw [recipe]
    constructor
    · intro selected
      obtain ⟨⟨n,members⟩,bound,hit⟩ := Option.bind_eq_some_iff.mp selected
      obtain ⟨q,hq,shape⟩ := Option.bind_eq_some_iff.mp bound
      obtain ⟨m,at_,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨ne,at_,q,hq,shape⟩
    · rintro ⟨_,at_,q,hq,shape⟩
      exact Option.bind_eq_some_iff.mpr ⟨(r.name,r.members),Option.bind_eq_some_iff.mpr ⟨q,hq,shape⟩,
        Option.map_eq_some_iff.mpr ⟨r.mover,at_,by cases r; rfl⟩⟩

theorem roles_out {xs : List Pattern} {i j : Nat} {r : Read} :
    roles xs i j .outward = some r ↔
      r.members[j]? = some r.mover ∧ ∃ q, xs[i]? = some q ∧ parts q = some (r.name,r.members) := by
  constructor
  · intro selected
    obtain ⟨⟨n,members⟩,bound,hit⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨q,hq,shape⟩ := Option.bind_eq_some_iff.mp bound
    obtain ⟨m,at_,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨at_,q,hq,shape⟩
  · rintro ⟨at_,q,hq,shape⟩
    exact Option.bind_eq_some_iff.mpr ⟨(r.name,r.members),Option.bind_eq_some_iff.mpr ⟨q,hq,shape⟩,
      Option.map_eq_some_iff.mpr ⟨r.mover,at_,by cases r; rfl⟩⟩

theorem offered_exact (g : Grant) (xs : List Pattern) (d : Direction) (key : Key) (r : Read) (v : Pattern) :
    offered g xs d key = some (r,v) ↔ roles xs key.1 key.2.1 d = some r ∧
      advance d r.name key.2.2 r.mover = some v ∧ permissions g xs d r v = true := by
  simp only [offered,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨s,read,u,advanced,result_⟩
    split at result_
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj result_)
      exact ⟨read,advanced,‹_›⟩
    · cases result_
  · rintro ⟨read,advanced,allowed⟩
    exact ⟨r,read,v,advanced,by simp [allowed]⟩

theorem search_exact (g : Grant) (xs : List Pattern) (d : Direction) (key : Key) :
    key ∈ search g xs d ↔ (offered g xs d key).isSome := by
  unfold search
  rw [Finset.mem_filter]
  refine ⟨And.right,fun enabled => ⟨?_,enabled⟩⟩
  rcases key with ⟨i,j,k⟩
  obtain ⟨⟨r,v⟩,found⟩ := Option.isSome_iff_exists.mp enabled
  obtain ⟨shape,advanced,_⟩ := (offered_exact ..).mp found
  rw [candidates_exact]
  cases d
  · obtain ⟨_,atMover,q,atReceiver,_⟩ := roles_in.mp shape
    exact ⟨slot_of_read atMover,Finset.mem_range.mpr (slot_of_read atReceiver),by
      simpa only [capabilitySlots,atMover] using live_capability advanced⟩
  · obtain ⟨atMover,q,atHolder,readHolder⟩ := roles_out.mp shape
    refine ⟨slot_of_read atHolder,?_,?_⟩
    · simpa only [partners,slots,atHolder,Option.bind_some,readHolder,Option.map_some,Option.getD_some,
        Finset.mem_range] using slot_of_read atMover
    · simpa only [capabilitySlots,child,atHolder,Option.bind_some,readHolder,atMover] using live_capability advanced

/-- A permission may explicitly observe order. Transport of choices
requires insensitivity to the containing bag in either flow direction. -/
def Reorderable (g : Grant) : Prop :=
  ∀ {xs ys : List Pattern}, xs.Perm ys → ∀ other m v,
    g (bag xs) other m v = g (bag ys) other m v ∧ g other (bag xs) m v = g other (bag ys) m v

def relocate (e : Equiv.Perm Nat) : Direction → Key ≃ Key
  | .inward => Equiv.prodCongr e (Equiv.prodCongr e (Equiv.refl _))
  | .outward => Equiv.prodCongr e (Equiv.refl _)

theorem roles_relocated {xs ys : List Pattern} (e : Equiv.Perm Nat) (reads : ∀ i, ys[e i]? = xs[i]?)
    (d : Direction) (k : Key) :
    roles ys (relocate e d k).1 (relocate e d k).2.1 d = roles xs k.1 k.2.1 d := by
  cases d
  · simp [roles,relocate,reads,e.injective.eq_iff]
  · simp [roles,relocate,reads]

theorem offered_relocated (g : Grant) (respects : Reorderable g) {xs ys : List Pattern}
    (perm : xs.Perm ys) (e : Equiv.Perm Nat) (reads : ∀ i, ys[e i]? = xs[i]?) (d : Direction) (k : Key) :
    offered g ys d (relocate e d k) = offered g xs d k := by
  have capSlot : (relocate e d k).2.2 = k.2.2 := by cases d <;> rfl
  simp only [offered,roles_relocated e reads,capSlot]
  have permits : ∀ r v, permissions g ys d r v = permissions g xs d r v := by
    intro r v
    cases d
    · exact (respects perm (bag r.members) r.mover v).1.symm
    · exact (respects perm (bag r.members) r.mover v).2.symm
  simp only [permits]

theorem search_relocated (g : Grant) (respects : Reorderable g) {xs ys : List Pattern}
    (perm : xs.Perm ys) (e : Equiv.Perm Nat) (reads : ∀ i, ys[e i]? = xs[i]?) (d : Direction) :
    (search g xs d).map (relocate e d).toEmbedding = search g ys d := by
  ext k
  rw [Finset.mem_map_equiv,search_exact,search_exact,← offered_relocated g respects perm e reads]
  rw [Equiv.apply_symm_apply]

private theorem bag_perm {a b : List Pattern} (perm : a.Perm b) : Same (bag a) (bag b) := by
  unfold Same bag
  rw [canon_collection,canon_collection,arrange_perm (by rfl) (perm.map canon)]

theorem result_relocated (g : Grant) (respects : Reorderable g) {xs ys : List Pattern}
    (perm : xs.Perm ys) (e : Equiv.Perm Nat) (reads : ∀ i, ys[e i]? = xs[i]?) (d : Direction) (k : Key) :
    (result g ys d (relocate e d k)).map canon = (result g xs d k).map canon := by
  simp only [result,offered_relocated g respects perm e reads]
  cases h : offered g xs d k with
  | none => rfl
  | some pair =>
    rcases pair with ⟨r,v⟩
    have at_ := ((offered_exact ..).mp h).1
    rcases k with ⟨i,j,k⟩
    apply congrArg some
    cases d
    · obtain ⟨apart,_,receiver,atReceiver,_⟩ := roles_in.mp at_
      have apart' : e i ≠ e j := fun eq => apart (e.injective eq)
      have read₁ := (BagOccurrencePairs.remaining_read xs apart).trans atReceiver
      have read₂ := (BagOccurrencePairs.remaining_read ys apart').trans ((reads j).trans atReceiver)
      exact (bag_perm (BagOccurrencePairs.set_perm (perm.eraseIdx_of_getElem?_eq (reads i).symm)
        read₁ read₂ (ambient r.name (bag (v :: r.members))))).symm
    · obtain ⟨_,holder,atHolder,_⟩ := roles_out.mp at_
      exact (bag_perm ((BagOccurrencePairs.set_perm perm atHolder ((reads i).trans atHolder)
        (ambient r.name (bag (r.members.eraseIdx j)))).cons v)).symm

theorem representative_exact (g : Grant) (respects : Reorderable g) {xs ys : List Pattern}
    (perm : xs.Perm ys) (d : Direction) :
    ∃ e : Equiv.Perm Nat, (search g xs d).map (relocate e d).toEmbedding = search g ys d ∧
      ∀ k, (result g ys d (relocate e d k)).map canon = (result g xs d k).map canon := by
  obtain ⟨e,reads,_⟩ := BagOccurrences.relocation perm
  exact ⟨e,search_relocated g respects perm e reads d,result_relocated g respects perm e reads d⟩

def observations (g : Grant) (xs : List Pattern) (d : Direction) : Multiset Pattern :=
  (search g xs d).val.filterMap fun k => (result g xs d k).map canon

theorem observations_exact (g : Grant) (respects : Reorderable g) {xs ys : List Pattern}
    (p : xs.Perm ys) (d : Direction) : observations g xs d = observations g ys d := by
  obtain ⟨e,transported,seen⟩ := representative_exact g respects p d
  unfold observations
  rw [← transported,Finset.map_val,Multiset.filterMap_map]
  congr 1
  funext k
  exact (seen k).symm

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.Search

end
