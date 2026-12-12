module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientNestedAlignment

@[expose] public section

/-!
# Search under independent permutations of nested bags

The alignment carries each choice to another occurrence of the same
role. Admission also needs the grant to respect all four of its
value observations. Relocation is a proof about presentations, not
an administrative step of the calculus.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (Same canon)
open Search (Grant Key Read roles permissions offered result search observations)
open BagOccurrencePairs (remainingSlot remaining_read)

private theorem bind_rel_at {A B C D : Type} {R : A → B → Prop} {S : C → D → Prop}
    {x : Option A} {y : Option B} (h : Option.Rel R x y) (f : A → Option C) (g : B → Option D)
    (step : ∀ a b, x = some a → y = some b → R a b → Option.Rel S (f a) (g b)) :
    Option.Rel S (x.bind f) (y.bind g) := by
  cases h with
  | none => exact .none
  | some yes => exact step _ _ rfl rfl yes

private theorem map_rel_at {A B C D : Type} {R : A → B → Prop} {S : C → D → Prop}
    {x : Option A} {y : Option B} (h : Option.Rel R x y) (f : A → C) (g : B → D)
    (step : ∀ a b, x = some a → y = some b → R a b → S (f a) (g b)) :
    Option.Rel S (x.map f) (y.map g) := by
  cases h with
  | none => exact .none
  | some yes => exact .some (step _ _ rfl rfl yes)

structure ReadSame (bagSlots capSlots : Equiv.Perm Nat) (a b : Read) : Prop where
  name : a.name = b.name
  members : Aligns bagSlots a.members b.members
  mover : Same a.mover b.mover
  capability : Views capSlots (some a.mover) (some b.mover)

def Transport.memberSlots {xs ys : List Pattern} (t : Transport xs ys) (k : Key) :
    Direction → Equiv.Perm Nat
  | .inward => t.body k.2.1
  | .outward => t.body k.1

def Transport.capSlots {xs ys : List Pattern} (t : Transport xs ys) (k : Key) :
    Direction → Equiv.Perm Nat
  | .inward => t.body k.1
  | .outward => t.deeper k.1 k.2.1

theorem roles_rel {xs ys : List Pattern} (t : Transport xs ys) (d : Direction) (k : Key) :
    Option.Rel (ReadSame (t.memberSlots k d) (t.capSlots k d)) (roles xs k.1 k.2.1 d)
      (roles ys (t.key d k).1 (t.key d k).2.1 d) := by
  rcases k with ⟨i,j,k⟩
  cases d
  · by_cases eq : i = j
    · subst j
      simp only [Transport.key_in,roles,ite_true]
      exact .none
    · have eq' : t.outer i ≠ t.outer j := fun same => eq (t.outer.injective same)
      change Option.Rel (ReadSame (t.body j) (t.body i)) (roles xs i j .inward)
        (roles ys (t.outer i) (t.outer j) .inward)
      simp only [roles,ite_eq_right eq,ite_eq_right eq']
      apply bind_rel_at (t.box j)
      intro a b _ _ h
      apply map_rel_at (reads_same t.root i)
      intro m v read₁ read₂ same
      have view := t.box i
      rw [read₁,read₂] at view
      exact ⟨h.name,h.members,same,view⟩
  · simp only [Transport.key_out,Transport.memberSlots,Transport.capSlots,roles]
    apply bind_rel_at (t.box i)
    intro a b atLeft atRight h
    apply map_rel_at (reads_same h.members j)
    intro m v read₁ read₂ same
    have view := t.member i j
    simp only [Search.child,atLeft,atRight,Option.bind_some,read₁,read₂] at view
    exact ⟨h.name,h.members,same,view⟩

/-- This is an admission law on the actual read values, including the
carried value. It is not a claim about a raw-order diagnostic grant. -/
def Respects (g : Grant) : Prop :=
  ∀ {a a' b b' c c' d d' : Pattern}, Same a a' → Same b b' → Same c c' → Same d d' →
    g a b c d = g a' b' c' d'

def PayloadSame (e f : Equiv.Perm Nat) (a b : Read × Pattern) : Prop :=
  ReadSame e f a.1 b.1 ∧ Same a.2 b.2

theorem offered_rel (g : Grant) (law : Respects g) {xs ys : List Pattern} (t : Transport xs ys)
    (d : Direction) (k : Key) :
    Option.Rel (PayloadSame (t.memberSlots k d) (t.capSlots k d))
      (offered g xs d k) (offered g ys d (t.key d k)) := by
  unfold offered
  apply bind_rel_at (roles_rel t d k)
  intro a b _ _ inputs
  have capSlot : (t.key d k).2.2 = t.capSlots k d k.2.2 := by cases d <;> rfl
  rw [← inputs.name,capSlot]
  apply bind_rel_at (advance_rel inputs.capability d k.2.2)
  intro u v _ _ carried
  have permitted : permissions g xs d a u = permissions g ys d b v := by
    cases d
    · exact law (bags_same t.root.permutation) (bags_same inputs.members.permutation) inputs.mover carried
    · exact law (bags_same inputs.members.permutation) (bags_same t.root.permutation) inputs.mover carried
  rw [← permitted]
  split
  · exact .some ⟨inputs,carried⟩
  · exact .none

private theorem same_enabled {A B : Type} {R : A → B → Prop} {x : Option A} {y : Option B}
    (related : Option.Rel R x y) : x.isSome = y.isSome := by
  cases related <;> rfl

theorem search_transport (g : Grant) (law : Respects g) {xs ys : List Pattern} (t : Transport xs ys)
    (d : Direction) : (search g xs d).map (t.key d).toEmbedding = search g ys d := by
  ext k
  rw [Finset.mem_map_equiv,Search.search_exact,Search.search_exact]
  have agrees := same_enabled (offered_rel g law t d ((t.key d).symm k))
  rw [Equiv.apply_symm_apply] at agrees
  rw [agrees]

private theorem same_read {e : Equiv.Perm Nat} {xs ys : List Pattern} (a : Aligns e xs ys)
    {i : Nat} {x y : Pattern} (l : xs[i]? = some x) (r : ys[e i]? = some y) : Same x y := by
  have h := a.read i
  rw [l,r] at h
  exact Option.some.inj h

private theorem cons_same {x y : Pattern} {xs ys : List Pattern}
    (head : Same x y) (tails : BagSame xs ys) : BagSame (x::xs) (y::ys) := by
  unfold Same at head
  simpa only [BagSame,List.map_cons,head] using tails.cons (canon y)

theorem patch_same {xs ys : List Pattern} (t : Transport xs ys) (d : Direction) (k : Key)
    {a b : Read} {u v : Pattern} (inputs : ReadSame (t.memberSlots k d) (t.capSlots k d) a b)
    (carried : Same u v) (l : roles xs k.1 k.2.1 d = some a)
    (r : roles ys (t.key d k).1 (t.key d k).2.1 d = some b) :
    Same (Search.patch xs k a u d) (Search.patch ys (t.key d k) b v d) := by
  rcases k with ⟨i,j,k⟩
  cases d
  · obtain ⟨apart,_,left,seat,_⟩ := Search.roles_in.mp l
    obtain ⟨apart',_,right,seat',_⟩ := Search.roles_in.mp r
    have leftRead := (remaining_read xs apart).trans seat
    have rightRead := (remaining_read ys apart').trans seat'
    have same := same_read t.root seat seat'
    have built : Same (ambient a.name (bag (u :: a.members))) (ambient b.name (bag (v :: b.members))) := by
      rw [inputs.name]
      exact ambient_same (cons_same carried inputs.members.permutation)
    exact bags_same (set_same (erase_same t.root.permutation (t.root.read i)) leftRead rightRead same built)
  · obtain ⟨_,left,seat,_⟩ := Search.roles_out.mp l
    obtain ⟨_,right,seat',_⟩ := Search.roles_out.mp r
    have same := same_read t.root seat seat'
    have built : Same (ambient a.name (bag (a.members.eraseIdx j)))
        (ambient b.name (bag (b.members.eraseIdx (t.body i j)))) := by
      rw [inputs.name]
      exact ambient_same (erase_same inputs.members.permutation (inputs.members.read j))
    exact bags_same (cons_same carried (set_same t.root.permutation seat seat' same built))

theorem result_transport (g : Grant) (law : Respects g) {xs ys : List Pattern} (t : Transport xs ys)
    (d : Direction) (k : Key) : (result g xs d k).map canon = (result g ys d (t.key d k)).map canon := by
  have compatible := offered_rel g law t d k
  unfold result
  cases l : offered g xs d k <;> cases r : offered g ys d (t.key d k) <;> rw [l,r] at compatible
  · rfl
  · cases compatible
  · cases compatible
  · rename_i a b
    cases compatible with
    | some seen =>
      have left := ((Search.offered_exact ..).mp l).1
      have right := ((Search.offered_exact ..).mp r).1
      exact congrArg some (patch_same t d k seen.1 seen.2 left right)

theorem observations_transport (g : Grant) (law : Respects g) {xs ys : List Pattern} (t : Transport xs ys)
    (d : Direction) : observations g xs d = observations g ys d := by
  unfold observations
  rw [← search_transport g law t d,Finset.map_val,Multiset.filterMap_map]
  congr 1
  funext k
  exact result_transport g law t d k

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment

end
