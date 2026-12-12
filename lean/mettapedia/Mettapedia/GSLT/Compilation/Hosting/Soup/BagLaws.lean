module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Semantics

/-!
# The bag laws, and the soup semantics as rewriting modulo them

The soup semantics compares closed terms by their members. This module states that comparison as a structural
congruence and the step as rewriting modulo it. No state, firing or program occurs here.

* **Parallel composition** (`BagFormer.par`): the bag of two closed soup terms.
* **The structural congruence of a bag former** (`BagFormer.Congruent`): the least equivalence under which the bag
  of a term before a list is the term beside the bag of the list, the empty bag is the unit, and parallel
  composition is commutative and associative with the unit, congruently.
* **The bag laws are exactly the equality of members** (`BagFormer.congruent_iff_members`). Every closed soup term
  is congruent to the bag of its members (`BagFormer.congruent_bagOf_members`). Control: a member is not congruent
  to two of itself (`BagFormer.IsMember.not_congruent_par`).
* **The equations of the soup semantics** (`Presentation.soup_eq_iff_rel`): two closed terms have the same soup
  exactly when their members correspond one to one up to similarity. Congruent terms have the same soup
  (`Presentation.soup_eq_of_congruent`); when similar terms are equal, the equations are exactly the bag laws
  (`Presentation.soup_eq_iff_congruent`).
* **The step is rewriting modulo** (`Presentation.reacts_iff`, `Presentation.step_iff_rewrites`): when every
  instance of a taken member is a member, a step from `u` to `w` is an instance of a reaction and a rest such that
  `u` equals the bag of the taken instances and the rest, and `w` the bag of the made instances and the rest. When
  similar terms are equal, the two equalities are the structural congruence (`Presentation.step_iff_congruent`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.GSLT
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface.Frames (Frame)

variable {S : Signature}

/-- A part of the image of a multiset is the image of a part. -/
theorem exists_map_eq_of_le {α β : Type*} (f : α → β) {n : Multiset β} :
    ∀ {m : Multiset α}, n ≤ m.map f → ∃ m' ≤ m, m'.map f = n := by
  classical
  induction n using Multiset.induction_on with
  | empty => exact fun _ => ⟨0, Multiset.zero_le _, rfl⟩
  | cons b n ih =>
      intro m le
      obtain ⟨a, inside, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le le (Multiset.mem_cons_self _ n))
      have split : f a ::ₘ n ≤ f a ::ₘ (m.erase a).map f := by
        rw [← Multiset.map_cons, Multiset.cons_erase inside]
        exact le
      obtain ⟨m', part, image⟩ := ih ((Multiset.cons_le_cons_iff _).mp split)
      exact ⟨a ::ₘ m', (Multiset.cons_le_cons a part).trans_eq (Multiset.cons_erase inside), by
        rw [Multiset.map_cons, image]⟩

namespace BagFormer

variable (B : BagFormer S)

/-! ## The structural congruence -/

/-- **Parallel composition** of two closed soup terms: the bag of the two. -/
def par (u v : ClosedTerm S B.proc) : ClosedTerm S B.proc := B.bagOf [u, v]

theorem members_par (u v : ClosedTerm S B.proc) : B.members (B.par u v) = B.members u + B.members v := by
  rw [par, members_bagOf]
  simp

/-- **The structural congruence of a bag former**: the least equivalence on closed soup terms under which the bag
of a term before a list is the term beside the bag of the list, the empty bag is the unit, and parallel composition
is commutative and associative with the unit, congruently. -/
inductive Congruent : ClosedTerm S B.proc → ClosedTerm S B.proc → Prop
  | refl (v : ClosedTerm S B.proc) : Congruent v v
  | symm {u v : ClosedTerm S B.proc} : Congruent u v → Congruent v u
  | trans {u v w : ClosedTerm S B.proc} : Congruent u v → Congruent v w → Congruent u w
  | cons (p : ClosedTerm S B.proc) (l : ClosedTerm S B.list) :
      Congruent (B.bagT (B.consT p l)) (B.par p (B.bagT l))
  | empty : Congruent (B.bagT B.nilT) B.unitT
  | comm (u v : ClosedTerm S B.proc) : Congruent (B.par u v) (B.par v u)
  | assoc (u v w : ClosedTerm S B.proc) : Congruent (B.par (B.par u v) w) (B.par u (B.par v w))
  | unit (v : ClosedTerm S B.proc) : Congruent (B.par B.unitT v) v
  | left {u u' : ClosedTerm S B.proc} (v : ClosedTerm S B.proc) : Congruent u u' →
      Congruent (B.par u v) (B.par u' v)

variable {B}

/-- **Congruent terms have the same members.** -/
theorem Congruent.members_eq {u v : ClosedTerm S B.proc} (congruent : B.Congruent u v) :
    B.members u = B.members v := by
  induction congruent with
  | refl v => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ first second => exact first.trans second
  | cons p l => rw [B.members_bagT_consT, B.members_par]
  | empty => rw [B.members_bagT_nilT, B.members_unitT]
  | comm u v => rw [B.members_par, B.members_par, add_comm]
  | assoc u v w => rw [B.members_par, B.members_par, B.members_par, B.members_par, add_assoc]
  | unit v => rw [B.members_par, B.members_unitT, zero_add]
  | left v _ ih => rw [B.members_par, B.members_par, ih]

theorem Congruent.right (u : ClosedTerm S B.proc) {v v' : ClosedTerm S B.proc} (congruent : B.Congruent v v') :
    B.Congruent (B.par u v) (B.par u v') :=
  (Congruent.comm u v).trans ((Congruent.left u congruent).trans (Congruent.comm v' u))

theorem Congruent.both {u u' v v' : ClosedTerm S B.proc} (first : B.Congruent u u')
    (second : B.Congruent v v') : B.Congruent (B.par u v) (B.par u' v') :=
  (Congruent.left v first).trans (Congruent.right u' second)

variable (B)

/-- The bag of a term before a list of terms is the term beside the bag of the list. -/
theorem congruent_bagOf_cons (v : ClosedTerm S B.proc) (vs : List (ClosedTerm S B.proc)) :
    B.Congruent (B.bagOf (v :: vs)) (B.par v (B.bagOf vs)) :=
  Congruent.cons v (B.listOf vs)

/-- The unit on the right. -/
theorem congruent_par_unit (v : ClosedTerm S B.proc) : B.Congruent (B.par v B.unitT) v :=
  (Congruent.comm v B.unitT).trans (Congruent.unit v)

/-- The bag of one term is the term. -/
theorem congruent_bagOf_singleton (v : ClosedTerm S B.proc) : B.Congruent (B.bagOf [v]) v :=
  (B.congruent_bagOf_cons v []).trans ((Congruent.right v Congruent.empty).trans (B.congruent_par_unit v))

/-- The bag of an append is the two bags side by side. -/
theorem congruent_bagOf_append (vs ws : List (ClosedTerm S B.proc)) :
    B.Congruent (B.bagOf (vs ++ ws)) (B.par (B.bagOf vs) (B.bagOf ws)) := by
  induction vs with
  | nil => exact ((Congruent.left (B.bagOf ws) Congruent.empty).trans (Congruent.unit _)).symm
  | cons v vs ih =>
      exact (B.congruent_bagOf_cons v (vs ++ ws)).trans ((Congruent.right v ih).trans
        ((Congruent.assoc v (B.bagOf vs) (B.bagOf ws)).symm.trans
          (Congruent.left (B.bagOf ws) (B.congruent_bagOf_cons v vs).symm)))

/-- The bag of a list is the bag of each of its permutations. -/
theorem congruent_bagOf_perm {vs ws : List (ClosedTerm S B.proc)} (perm : vs.Perm ws) :
    B.Congruent (B.bagOf vs) (B.bagOf ws) := by
  induction perm with
  | nil => exact .refl _
  | cons v _ ih =>
      exact (B.congruent_bagOf_cons v _).trans ((Congruent.right v ih).trans (B.congruent_bagOf_cons v _).symm)
  | swap v w l =>
      exact (B.congruent_bagOf_cons w (v :: l)).trans ((Congruent.right w (B.congruent_bagOf_cons v l)).trans
        ((Congruent.assoc w v (B.bagOf l)).symm.trans ((Congruent.left (B.bagOf l) (Congruent.comm w v)).trans
          ((Congruent.assoc v w (B.bagOf l)).trans ((Congruent.right v (B.congruent_bagOf_cons w l).symm).trans
            (B.congruent_bagOf_cons v (w :: l)).symm)))))
  | trans _ _ first second => exact first.trans second

variable {B} in
/-- A term that heats to members is congruent to their bag. -/
theorem Heats.congruent {v : ClosedTerm S B.proc} {m : Multiset (ClosedTerm S B.proc)} {n : ℕ}
    (heats : B.Heats v m n) : B.Congruent v (B.bagOf m.toList) := by
  induction heats with
  | unit =>
      rw [Multiset.toList_zero]
      exact Congruent.empty.symm
  | empty =>
      rw [Multiset.toList_zero]
      exact .refl _
  | @cons p l m n a b _ _ first rest =>
      have perm : (m.toList ++ n.toList).Perm (m + n).toList := by
        apply Multiset.coe_eq_coe.mp
        rw [← Multiset.coe_add]
        simp only [Multiset.coe_toList]
      exact (Congruent.cons p l).trans ((Congruent.both first rest).trans
        ((B.congruent_bagOf_append _ _).symm.trans (B.congruent_bagOf_perm perm)))
  | @member v isMember =>
      rw [Multiset.toList_singleton]
      exact (B.congruent_bagOf_singleton v).symm

variable {B} in
/-- **The members of a term are members.** -/
theorem Heats.isMember {v : ClosedTerm S B.proc} {m : Multiset (ClosedTerm S B.proc)} {n : ℕ}
    (heats : B.Heats v m n) : ∀ x ∈ m, B.IsMember x := by
  induction heats with
  | unit => exact fun _ inside => absurd inside (Multiset.notMem_zero _)
  | empty => exact fun _ inside => absurd inside (Multiset.notMem_zero _)
  | cons _ _ first rest =>
      exact fun x inside => (Multiset.mem_add.mp inside).elim (first x) (rest x)
  | member isMember => exact fun x inside => (Multiset.mem_singleton.mp inside) ▸ isMember

theorem isMember_of_mem_members {v x : ClosedTerm S B.proc} (inside : x ∈ B.members v) : B.IsMember x :=
  (B.heats_members v).isMember x inside

/-- The members of the bag of a term before a list of terms. -/
theorem members_bagOf_cons (v : ClosedTerm S B.proc) (vs : List (ClosedTerm S B.proc)) :
    B.members (B.bagOf (v :: vs)) = B.members v + B.members (B.bagOf vs) :=
  B.members_bagT_consT v (B.listOf vs)

/-- **The members of a bag of members are those members.** -/
theorem members_bagOf_of_members {vs : List (ClosedTerm S B.proc)} (areMembers : ∀ v ∈ vs, B.IsMember v) :
    B.members (B.bagOf vs) = (vs : Multiset (ClosedTerm S B.proc)) := by
  induction vs with
  | nil => exact B.members_bagT_nilT
  | cons v vs ih =>
      rw [B.members_bagOf_cons, (areMembers v List.mem_cons_self).members_eq,
        ih fun w inside => areMembers w (List.mem_cons_of_mem _ inside), Multiset.singleton_add,
        Multiset.cons_coe]

/-- **Every closed soup term is congruent to the bag of its members.** -/
theorem congruent_bagOf_members (v : ClosedTerm S B.proc) : B.Congruent v (B.bagOf (B.members v).toList) :=
  (B.heats_members v).congruent

/-- **The bag laws are exactly the equality of members.** -/
theorem congruent_iff_members {u v : ClosedTerm S B.proc} : B.Congruent u v ↔ B.members u = B.members v := by
  refine ⟨Congruent.members_eq, fun same => ?_⟩
  have normal := B.congruent_bagOf_members u
  rw [same] at normal
  exact normal.trans (B.congruent_bagOf_members v).symm

variable {B} in
/-- **Control**: a member is not congruent to two of itself. -/
theorem IsMember.not_congruent_par {v : ClosedTerm S B.proc} (isMember : B.IsMember v) :
    ¬ B.Congruent v (B.par v v) := by
  intro congruent
  have same := congruent.members_eq
  rw [B.members_par, isMember.members_eq] at same
  exact absurd (congrArg Multiset.card same) (by simp)

end BagFormer

/-! ## The equations and the step of the soup semantics -/

namespace Presentation

variable (P : Presentation S)

/-- **Congruent terms have the same soup.** -/
theorem soup_eq_of_congruent {u v : ClosedTerm S P.former.proc} (congruent : P.former.Congruent u v) :
    P.soup u = P.soup v :=
  congrArg (Multiset.map P.classOf) congruent.members_eq

/-- **The equations of the soup semantics**: two closed terms have the same soup exactly when their members
correspond one to one up to similarity. -/
theorem soup_eq_iff_rel {u v : ClosedTerm S P.former.proc} :
    P.soup u = P.soup v ↔ Multiset.Rel P.Similar (P.former.members u) (P.former.members v) := by
  rw [soup, soup, ← Multiset.rel_eq, Multiset.rel_map]
  exact ⟨fun rel => rel.mono fun _ _ _ _ same => P.classOf_eq_iff.mp same,
    fun rel => rel.mono fun _ _ _ _ similar => P.classOf_eq_iff.mpr similar⟩

/-- **When similar terms are equal, the equations of the soup semantics are exactly the bag laws.** -/
theorem soup_eq_iff_congruent (syntactic : ∀ u v : ClosedTerm S P.former.proc, P.Similar u v → u = v)
    {u v : ClosedTerm S P.former.proc} : P.soup u = P.soup v ↔ P.former.Congruent u v := by
  have injective : Function.Injective P.classOf := fun a b same => syntactic a b (P.classOf_eq_iff.mp same)
  rw [BagFormer.congruent_iff_members]
  exact (Multiset.map_injective injective).eq_iff

/-- **A function that respects similarity, on members up to similarity.** -/
def onClasses {β : Type*} (f : ClosedTerm S P.former.proc → β)
    (respects : ∀ u v : ClosedTerm S P.former.proc, P.Similar u v → f u = f v) : P.MemberClass → β :=
  Quotient.lift f respects

/-- The image of a soup under a function that respects similarity is the image of the members. -/
theorem map_onClasses_soup {β : Type*} (f : ClosedTerm S P.former.proc → β)
    (respects : ∀ u v : ClosedTerm S P.former.proc, P.Similar u v → f u = f v)
    (v : ClosedTerm S P.former.proc) :
    (P.soup v).map (P.onClasses f respects) = (P.former.members v).map f := by
  rw [soup, Multiset.map_map]
  rfl

/-- **Terms with the same soup have the same members, up to a function that respects similarity.** -/
theorem map_members_eq_of_soup_eq {β : Type*} (f : ClosedTerm S P.former.proc → β)
    (respects : ∀ u v : ClosedTerm S P.former.proc, P.Similar u v → f u = f v)
    {u v : ClosedTerm S P.former.proc} (same : P.soup u = P.soup v) :
    (P.former.members u).map f = (P.former.members v).map f := by
  rw [← P.map_onClasses_soup f respects, ← P.map_onClasses_soup f respects, same]

/-- The soups of a list of members are their classes. -/
theorem sum_soup_of_members {vs : List (ClosedTerm S P.former.proc)}
    (areMembers : ∀ v ∈ vs, P.former.IsMember v) :
    (vs.map P.soup).sum = Multiset.ofList (vs.map P.classOf) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add,
        P.soup_of_isMember (areMembers v List.mem_cons_self),
        ih fun w inside => areMembers w (List.mem_cons_of_mem _ inside)]

/-- The soup of the bag of two lists side by side. -/
theorem soup_bagOf_append (vs ws : List (ClosedTerm S P.former.proc)) :
    P.soup (P.former.bagOf (vs ++ ws)) = (vs.map P.soup).sum + (ws.map P.soup).sum := by
  rw [P.soup_bagOf, List.map_append, List.sum_append]

/-- A reaction of soups, by its instance and its rest. -/
theorem Reacts.exists_eq {P : Presentation S} {m m' : Multiset P.MemberClass} (reacts : P.Reacts m m') :
    ∃ r ∈ P.reactions, ∃ (h : Grounding S r.frame) (rest : Multiset P.MemberClass),
      m = P.takenClasses r h + rest ∧ m' = P.madeSoup r h + rest := by
  cases reacts with
  | mk r member h rest => exact ⟨r, member, h, rest, rfl, rfl⟩

/-- When every instance of a taken member is a member, the classes a reaction takes are the soups of its taken
instances. -/
theorem takenClasses_eq_sum (r : Reaction S P.former.proc) (h : Grounding S r.frame)
    (takes : ∀ t ∈ r.take, P.former.IsMember (instantiate h t)) :
    P.takenClasses r h = ((r.take.map (instantiate h)).map P.soup).sum := by
  rw [P.sum_soup_of_members (fun v inside => by
    obtain ⟨t, member, rfl⟩ := List.mem_map.mp inside
    exact takes t member), List.map_map]
  rfl

theorem madeSoup_eq_sum (r : Reaction S P.former.proc) (h : Grounding S r.frame) :
    P.madeSoup r h = ((r.make.map (instantiate h)).map P.soup).sum := by
  rw [List.map_map]
  rfl

/-- **A reaction of soups is rewriting modulo the equations**: when every instance of a taken member is a member,
the soups of `u` and `w` react exactly when, for an instance of a reaction and a rest, `u` has the soup of the bag
of the taken instances and the rest, and `w` the soup of the bag of the made instances and the rest. -/
theorem reacts_iff (takes : ∀ x ∈ P.reactions, ∀ (h : Grounding S x.frame), ∀ t ∈ x.take,
      P.former.IsMember (instantiate h t)) {u w : ClosedTerm S P.former.proc} :
    P.Reacts (P.soup u) (P.soup w) ↔
      ∃ r ∈ P.reactions, ∃ (h : Grounding S r.frame) (rest : List (ClosedTerm S P.former.proc)),
        P.soup u = P.soup (P.former.bagOf (r.take.map (instantiate h) ++ rest)) ∧
          P.soup w = P.soup (P.former.bagOf (r.make.map (instantiate h) ++ rest)) := by
  constructor
  · intro reacts
    obtain ⟨r, member, h, rest, before, after⟩ := reacts.exists_eq
    have part : rest ≤ (P.former.members u).map P.classOf := by
      have whole : rest ≤ P.soup u := before ▸ Multiset.le_add_left _ _
      exact whole
    obtain ⟨kept, sub, image⟩ := exists_map_eq_of_le P.classOf part
    have keptSoup : (kept.toList.map P.soup).sum = rest := by
      rw [P.sum_soup_of_members fun v inside =>
        P.former.isMember_of_mem_members (Multiset.mem_of_le sub (Multiset.mem_toList.mp inside)),
        ← Multiset.map_coe, Multiset.coe_toList, image]
    refine ⟨r, member, h, kept.toList, ?_, ?_⟩
    · rw [P.soup_bagOf_append, ← P.takenClasses_eq_sum r h (takes r member h), keptSoup]
      exact before
    · rw [P.soup_bagOf_append, ← P.madeSoup_eq_sum r h, keptSoup]
      exact after
  · rintro ⟨r, member, h, rest, before, after⟩
    rw [P.soup_bagOf_append, ← P.takenClasses_eq_sum r h (takes r member h)] at before
    rw [P.soup_bagOf_append, ← P.madeSoup_eq_sum r h] at after
    rw [before, after]
    exact .mk r member h _

/-- **The step of the soup semantics is rewriting modulo its equations.** -/
theorem step_iff_rewrites (takes : ∀ x ∈ P.reactions, ∀ (h : Grounding S x.frame), ∀ t ∈ x.take,
      P.former.IsMember (instantiate h t)) {u w : ClosedTerm S P.former.proc} :
    (soupSource P).Step (P.stateOf u) (P.stateOf w) ↔
      ∃ r ∈ P.reactions, ∃ (h : Grounding S r.frame) (rest : List (ClosedTerm S P.former.proc)),
        P.soup u = P.soup (P.former.bagOf (r.take.map (instantiate h) ++ rest)) ∧
          P.soup w = P.soup (P.former.bagOf (r.make.map (instantiate h) ++ rest)) :=
  ⟨fun step => (P.reacts_iff takes).mp (reacts_of_soupSource_step P step),
    fun rewrites => soupSource_step_of_reacts P ((P.reacts_iff takes).mpr rewrites)⟩

/-- **When similar terms are equal, the step is rewriting modulo the bag laws**: `u` is congruent to the bag of the
taken instances and a rest, and `w` to the bag of the made instances and the rest. -/
theorem step_iff_congruent (syntactic : ∀ u v : ClosedTerm S P.former.proc, P.Similar u v → u = v)
    (takes : ∀ x ∈ P.reactions, ∀ (h : Grounding S x.frame), ∀ t ∈ x.take,
      P.former.IsMember (instantiate h t)) {u w : ClosedTerm S P.former.proc} :
    (soupSource P).Step (P.stateOf u) (P.stateOf w) ↔
      ∃ r ∈ P.reactions, ∃ (h : Grounding S r.frame) (rest : List (ClosedTerm S P.former.proc)),
        P.former.Congruent u (P.former.bagOf (r.take.map (instantiate h) ++ rest)) ∧
          P.former.Congruent w (P.former.bagOf (r.make.map (instantiate h) ++ rest)) := by
  rw [P.step_iff_rewrites takes]
  simp only [P.soup_eq_iff_congruent syntactic]

end Presentation

#print axioms BagFormer.congruent_iff_members
#print axioms BagFormer.IsMember.not_congruent_par
#print axioms Presentation.soup_eq_iff_rel
#print axioms Presentation.soup_eq_iff_congruent
#print axioms Presentation.reacts_iff
#print axioms Presentation.step_iff_rewrites
#print axioms Presentation.step_iff_congruent

end Mettapedia.GSLT.Compilation.Hosting.Soup
