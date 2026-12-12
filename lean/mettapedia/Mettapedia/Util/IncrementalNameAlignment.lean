module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Std.Data.HashMap.Lemmas

/-! # Extending a finite correspondence without rescanning earlier events
The runtime state stores only distinct bindings in two directions. The
proof uses a list of obligations, with arbitrary repeats and order. The
total permutation outside these obligations is existential, not an
extra promise the next observation has to preserve. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Util.IncrementalNameAlignment
variable {K : Type} [DecidableEq K] [Hashable K]
abbrev Links (K : Type) := List (K × K)

structure Table (K : Type) [DecidableEq K] [Hashable K] where
  forward : Std.HashMap K K
  backward : Std.HashMap K K

def empty : Table K := ⟨∅,∅⟩

def add (h : Table K) (x y : K) : Option (Table K) :=
  match h.forward[x]?, h.backward[y]? with
  | none,none => some ⟨h.forward.insert x y,h.backward.insert y x⟩
  | some v,some u => if v=y ∧ u=x then some h else none
  | _,_ => none

def extend (h : Table K) : Links K → Option (Table K)
  | [] => some h
  | (x,y)::more => (add h x y).bind (fun h' => extend h' more)

def Obeys (p : Equiv.Perm K) (links : Links K) := ∀ x y, (x,y) ∈ links → p x = y

theorem obey_append {A : Type} (p : Equiv.Perm A) (xs ys : Links A) :
    Obeys p (xs ++ ys) ↔ Obeys p xs ∧ Obeys p ys := by
  constructor
  · intro h; exact ⟨fun a b m => h a b (List.mem_append_left _ m),fun a b m => h a b (List.mem_append_right _ m)⟩
  · rintro ⟨l,r⟩ a b m; exact (List.mem_append.mp m).elim (l a b) (r a b)

structure Represents (h : Table K) (links : Links K) : Prop where
  left : ∀ x y, h.forward[x]? = some y ↔ (x,y) ∈ links
  right : ∀ x y, h.backward[y]? = some x ↔ (x,y) ∈ links
  possible : ∃ p, Obeys p links

theorem initial : Represents (empty : Table K) [] :=
  ⟨by simp [empty],by simp [empty],⟨Equiv.refl _,by simp [Obeys]⟩⟩

private theorem extended_perm {h : Table K} {seen : Links K} (old : Represents h seen)
    {x y : K} (freeX : h.forward[x]? = none) (freeY : h.backward[y]? = none) :
    ∃ p, Obeys p ((x,y)::seen) := by
  obtain ⟨p,hp⟩ := old.possible
  refine ⟨p.trans (Equiv.swap (p x) y),?_⟩
  intro u v member
  rcases List.mem_cons.mp member with eq | hv
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact Equiv.swap_apply_left ..
  · have ux : u ≠ x := by rintro rfl; have := (old.left u v).mpr hv; simp_all
    have vy : v ≠ y := by rintro rfl; have := (old.right u v).mpr hv; simp_all
    change Equiv.swap (p x) y (p u) = v
    rw [Equiv.swap_apply_of_ne_of_ne (p.injective.ne ux) (by rwa [hp u v hv]),hp u v hv]

theorem add_sound {h h' : Table K} {seen : Links K} (old : Represents h seen) {x y : K}
    (ok : add h x y = some h') : Represents h' ((x,y)::seen) := by
  cases l : h.forward[x]? <;> cases r : h.backward[y]? <;> simp [add,l,r] at ok
  · subst h'
    constructor
    · intro a b
      by_cases eq : a=x
      · subst a; simp [← old.left,l,eq_comm]
      · simp [Std.HashMap.getElem?_insert,eq,Ne.symm eq,old.left]
    · intro a b
      by_cases eq : b=y
      · subst b; simp [← old.right,r,eq_comm]
      · simp [Std.HashMap.getElem?_insert,eq,Ne.symm eq,old.right]
    · exact extended_perm old l r
  · rename_i v u
    obtain ⟨⟨hv,hu⟩,ht⟩ := ok
    subst v; subst u; subst h'
    have mem := (old.left _ _).mp l
    have unchanged (a b : K) : (a,b) ∈ (x,y)::seen ↔ (a,b) ∈ seen := by
      constructor
      · intro p; rcases List.mem_cons.mp p with eq | h
        · exact eq.symm ▸ mem
        · exact h
      · exact List.mem_cons_of_mem _
    obtain ⟨p,hp⟩ := old.possible
    exact ⟨fun a b => (old.left a b).trans (unchanged a b).symm,
      fun a b => (old.right a b).trans (unchanged a b).symm,
      ⟨p,fun a b h => hp a b ((unchanged a b).mp h)⟩⟩

theorem add_complete {h : Table K} {seen : Links K} (old : Represents h seen) (x y : K)
    (p : Equiv.Perm K) (historic : Obeys p seen) (pair : p x = y) : (add h x y).isSome := by
  cases l : h.forward[x]? with
  | some b =>
    have eq := (historic _ _ ((old.left ..).mp l)).symm.trans pair
    subst b
    simp [add,l,(old.right ..).mpr ((old.left ..).mp l)]
  | none =>
    cases r : h.backward[y]? with
    | none => simp [add,l,r]
    | some a =>
      have mem := (old.right ..).mp r
      obtain rfl : a=x := p.injective ((historic _ _ mem).trans pair.symm)
      have := (old.left ..).mpr mem
      simp_all

theorem extend_sound {h h' : Table K} {seen : Links K} (old : Represents h seen) (xs : Links K)
    (ok : extend h xs = some h') : Represents h' (xs ++ seen) := by
  induction xs generalizing h seen with
  | nil => cases ok; exact old
  | cons pair xs ih =>
    rcases pair with ⟨x,y⟩
    cases t : add h x y with
    | none => simp [extend,t] at ok
    | some next =>
      have later := ih (add_sound old t) (by simpa [extend,t] using ok)
      have iff_ (a b : K) : (a,b) ∈ xs ++ (x,y)::seen ↔ (a,b) ∈ ((x,y)::xs) ++ seen := by simp; tauto
      obtain ⟨p,hp⟩ := later.possible
      exact ⟨fun a b => (later.left a b).trans (iff_ ..),fun a b => (later.right a b).trans (iff_ ..),
        ⟨p,fun a b h => hp a b ((iff_ ..).mpr h)⟩⟩

theorem extend_complete {h : Table K} {seen : Links K} (old : Represents h seen) (xs : Links K)
    (p : Equiv.Perm K) (hs : Obeys p seen) (hx : Obeys p xs) : (extend h xs).isSome := by
  induction xs generalizing h seen with
  | nil => rfl
  | cons pair xs ih =>
    rcases pair with ⟨x,y⟩
    obtain ⟨next,added⟩ := Option.isSome_iff_exists.mp (add_complete old x y p hs (hx _ _ List.mem_cons_self))
    simp only [extend,added,Option.bind_some]
    apply ih (add_sound old added)
    · intro a b hab; rcases List.mem_cons.mp hab with e | e
      · exact hx _ _ (List.mem_cons.mpr (.inl e))
      · exact hs _ _ e
    · exact fun a b hab => hx a b (List.mem_cons_of_mem _ hab)

theorem exact_extension {h : Table K} {seen : Links K} (old : Represents h seen) (xs : Links K) :
    (extend h xs).isSome = true ↔ ∃ p, Obeys p seen ∧ Obeys p xs := by
  constructor
  · intro yes
    obtain ⟨h',got⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨p,hp⟩ := (extend_sound old xs got).possible
    exact ⟨p,fun a b hab => hp a b (List.mem_append_right _ hab),fun a b hab => hp a b (List.mem_append_left _ hab)⟩
  · rintro ⟨p,hs,hx⟩; exact extend_complete old xs p hs hx

end Mettapedia.Util.IncrementalNameAlignment

