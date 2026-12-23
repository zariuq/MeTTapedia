module

public import Mettapedia.SetTheory.Hyperuniverse.FiniteSeparation

/-!
# Inclusion of two positive unary classes

It suffices to try the named candidates in the antecedent and its
positive demands for self-membership and for containing named points.
The latter need not include all subsets of the vocabulary. If a
demand does not entail the consequent, adding a fresh marker yields
a finite counterexample without making an accidental equality true.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.PositiveTests.Separation

open Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations

structure Demand where
  loop : Bool
  terms : List Checked

def Demand.combine (a b : Demand) : Demand :=
  ⟨a.loop || b.loop, a.terms ++ b.terms⟩

def Meets (r : Demand) (x : N) : Prop :=
  (r.loop = true → member x x) ∧ ∀ p ∈ r.terms, member (point p) x

theorem combine_iff (r s : Demand) (x : N) :
    Meets (r.combine s) x ↔ Meets r x ∧ Meets s x := by
  simp only [Meets,Demand.combine,Bool.or_eq_true,List.mem_append]
  grind

def choices : Class → List Demand
  | .all => [⟨false,[]⟩]
  | .self => [⟨true,[]⟩]
  | .equal _ | .inside _ => []
  | .contains a => [⟨false,[a]⟩]
  | .both p q => (choices p).flatMap fun a => (choices q).map a.combine
  | .either p q => choices p ++ choices q

def forces (r : Demand) : Class → Bool
  | .all => true
  | .self => r.loop
  | .equal _ | .inside _ => false
  | .contains p => r.terms.any fun a => equality a p
  | .both a b => forces r a && forces r b
  | .either a b => forces r a || forces r b

theorem sufficient (q : Class) {r : Demand} {x : N} (path : r ∈ choices q) (h : Meets r x) :
    member x (extension q) := by
  induction q generalizing r with
  | all => exact (mem_extension ..).mpr rfl
  | self =>
    obtain rfl := List.mem_singleton.mp path
    exact (mem_extension ..).mpr (h.1 rfl)
  | equal _ | inside _ => contradiction
  | contains p =>
    obtain rfl := List.mem_singleton.mp path
    exact (mem_extension ..).mpr (h.2 p List.mem_cons_self)
  | both a b left right =>
    obtain ⟨i,hi,joint⟩ := List.mem_flatMap.mp path
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp joint
    obtain ⟨h₁,h₂⟩ := (combine_iff i j x).mp h
    exact (mem_both ..).mpr ⟨left hi h₁,right hj h₂⟩
  | either a b left right =>
    exact (mem_either ..).mpr ((List.mem_append.mp path).imp (left · h) (right · h))

theorem enough (q : Class) {x : N} (h : member x (extension q)) :
    (∃ p ∈ mentions q, point p = x) ∨ ∃ r ∈ choices q, Meets r x := by
  induction q with
  | all => right; exact ⟨_,List.mem_cons_self,by simp [Meets]⟩
  | self =>
    right
    exact ⟨_,List.mem_cons_self,fun _ => (mem_extension ..).mp h,by simp⟩
  | contains p =>
    right
    refine ⟨_,List.mem_cons_self,by simp,?_⟩
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact (mem_extension ..).mp h
  | equal a => exact Or.inl ⟨_,List.mem_cons_self,((mem_extension ..).mp h).symm⟩
  | inside a => exact Or.inl ((member_point x a).mp ((mem_extension ..).mp h))
  | both a b left right =>
    obtain ⟨ha,hb⟩ := (mem_both ..).mp h
    rcases left ha with ⟨p,hp,e⟩ | ⟨i,hi,ok⟩
    · exact Or.inl ⟨p,List.mem_append_left _ hp,e⟩
    rcases right hb with ⟨p,hp,e⟩ | ⟨j,hj,ready⟩
    · exact Or.inl ⟨p,List.mem_append_right _ hp,e⟩
    exact Or.inr ⟨_,List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩,
      (combine_iff i j x).mpr ⟨ok,ready⟩⟩
  | either a b left right =>
    rcases (mem_either ..).mp h with yes | yes
    · simp only [mentions,choices,List.mem_append]
      have := left yes
      grind
    · simp only [mentions,choices,List.mem_append]
      have := right yes
      grind

theorem forces_sound (q : Class) {r : Demand} {x : N} (h : Meets r x)
    (yes : forces r q = true) : member x (extension q) := by
  induction q with
  | all => exact (mem_extension ..).mpr rfl
  | self => exact (mem_extension ..).mpr (h.1 yes)
  | equal _ | inside _ => contradiction
  | contains p =>
    obtain ⟨a,ha,e⟩ := List.any_eq_true.mp yes
    have mem := h.2 a ha
    rw [(same_point a p).mp e] at mem
    exact (mem_extension ..).mpr mem
  | both _ _ a b =>
    rw [forces, Bool.and_eq_true] at yes
    exact (mem_both ..).mpr ⟨a yes.1,b yes.2⟩
  | either _ _ a b =>
    rw [forces, Bool.or_eq_true] at yes
    exact (mem_either ..).mpr (yes.imp a b)

theorem generic_forces (q : Class) (r : Demand) {x : N}
    (loop : member x x ↔ r.loop = true)
    (fresh : ∀ a ∈ mentions q, x ≠ point a)
    (terms : ∀ a ∈ mentions q, member (point a) x ↔ ∃ z ∈ r.terms, point z = point a)
    (hit : member x (extension q)) : forces r q = true := by
  induction q with
  | all => rfl
  | self => exact loop.mp ((mem_extension ..).mp hit)
  | equal a => exact (fresh a List.mem_cons_self ((mem_extension ..).mp hit)).elim
  | inside a =>
    obtain ⟨p,hp,e⟩ := (member_point x a).mp ((mem_extension ..).mp hit)
    exact (fresh p hp e.symm).elim
  | contains a =>
    obtain ⟨p,hp,e⟩ := (terms a List.mem_cons_self).mp ((mem_extension ..).mp hit)
    exact List.any_eq_true.mpr ⟨p,hp,(same_point p a).mpr e⟩
  | both a b left right =>
    obtain ⟨ha,hb⟩ := (mem_both ..).mp hit
    rw [forces, Bool.and_eq_true]
    exact ⟨left (fun _ h => fresh _ (List.mem_append_left _ h))
      (fun _ h => terms _ (List.mem_append_left _ h)) ha,
      right (fun _ h => fresh _ (List.mem_append_right _ h))
        (fun _ h => terms _ (List.mem_append_right _ h)) hb⟩
  | either a b left right =>
    rw [forces, Bool.or_eq_true]
    exact ((mem_either ..).mp hit).imp
      (left (fun _ h => fresh _ (List.mem_append_left _ h))
         (fun _ h => terms _ (List.mem_append_left _ h)))
      (right (fun _ h => fresh _ (List.mem_append_right _ h))
         (fun _ h => terms _ (List.mem_append_right _ h)))

theorem forces_exact (q : Class) (r : Demand) :
    forces r q = true ↔ ∀ p : Checked, Meets r (point p) → member (point p) (extension q) := by
  constructor
  · exact fun h _ m => forces_sound q m h
  · intro test
    obtain ⟨p,self,unused,selects⟩ :=
      generic (mentions q ++ r.terms) r.terms (List.subset_append_right ..) r.loop
    apply generic_forces q r self
      (fun _ h => unused _ (List.mem_append_left _ h))
      (fun _ h => selects _ (List.mem_append_left _ h))
    exact test p ⟨self.mpr,fun a ha =>
       (selects a (List.mem_append_right _ ha)).mpr ⟨a,ha,rfl⟩⟩

def inclusion (a b : Class) : Bool :=
  (mentions a).all (fun p => !(decideAt p a) || decideAt p b) &&
    (choices a).all (fun r => forces r b)

theorem inclusion_iff (a b : Class) :
    inclusion a b = true ↔ ∀ x : N, member x (extension a) → member x (extension b) := by
  rw [inclusion,Bool.and_eq_true,List.all_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨named,free⟩ x hit
    rcases enough a hit with ⟨p,hp,rfl⟩ | ⟨r,hr,test⟩
    · have h := named p hp
      rw [(decideAt_iff p a).mpr hit] at h
      exact (decideAt_iff p b).mp (by simpa using h)
    · exact forces_sound b test (free r hr)
  · intro test
    constructor
    · intro p _
      cases h : decideAt p a
      · rfl
      · rw [Bool.or_eq_true]
        exact Or.inr ((decideAt_iff ..).mpr (test _ ((decideAt_iff ..).mp h)))
    · intro r hr
      exact (forces_exact b r).mpr fun _ h => test _ (sufficient a hr h)

def equivalent (a b : Class) := inclusion a b && inclusion b a

theorem equivalent_iff (a b : Class) :
    equivalent a b = true ↔ extension a = extension b := by
  rw [equivalent,Bool.and_eq_true,inclusion_iff,inclusion_iff]
  exact ⟨fun ⟨fw,bw⟩ => member_ext _ _ (fun x => ⟨fw x,bw x⟩),
    fun e => by rw [e]; exact ⟨fun _ h => h,fun _ h => h⟩⟩

theorem failed_iff (a b : Class) :
    inclusion a b = false ↔ ∃ p : Checked, decideAt p a = true ∧ decideAt p b = false := by
  rw [← Bool.not_eq_true,inclusion_iff]
  constructor
  · intro no
    push Not at no
    obtain ⟨x,hx,bad⟩ := no
    obtain ⟨p,h⟩ := realize_finitely (mentions a ++ mentions b) x
    exact ⟨p,(decideAt_iff ..).mpr ((respects a (h.restrict (List.subset_append_left ..))).mp hx),
      Bool.eq_false_iff.mpr fun hit =>
        bad ((respects b (h.restrict (List.subset_append_right ..))).mpr ((decideAt_iff ..).mp hit))⟩
  · rintro ⟨p,hp,miss⟩ all
    exact Bool.false_ne_true (miss.symm.trans ((decideAt_iff p b).mpr (all _ ((decideAt_iff ..).mp hp))))

end Mettapedia.SetTheory.Hyperuniverse.PositiveTests.Separation
