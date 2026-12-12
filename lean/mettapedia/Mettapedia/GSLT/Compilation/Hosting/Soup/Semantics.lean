module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Compiler
public import Mettapedia.GSLT.Core.Reducts

/-!
# The soup semantics of a presentation

The meaning of a soup presentation, stated on closed terms and their members. No state, firing or program occurs
here.

* **Closed terms** (`ClosedTerm`): terms with no unknowns and no free variables.
* **Members** (`BagFormer.Heats`, `BagFormer.members`): the unit and the empty bag have no members; the members of
  the bag of a term before a list are the members of the term and those of the bag of the list; every other closed
  term is its own one member (`BagFormer.IsMember`). `BagFormer.weight` counts the heating steps of the chemical
  abstract machine that separate the members: one for the unit, one for each bag and each member list.
* **Soups** (`Presentation.soup`): the members of a closed term up to the presentation's similarity
  (`Presentation.MemberClass`), as a multiset.
* **Reactions** (`Presentation.Reacts`): an instance of a reaction replaces the instances of its taken members by
  the soups of the instances of its made members, beside any rest.
* **The soup theory** (`soupTheory`): closed soup terms, equal when they have the same soup, a step being a
  reaction of their soups. **The soup semantics** (`soupSource`) is its quotient by the equations: rewriting modulo
  the bag laws and the similarity.

`BagFormer.bagOf` is the bag of a list of closed terms; its members are the members of the terms
(`BagFormer.members_bagOf`), so every finite sum of soups is the soup of a closed term (`Presentation.soup_bagOf`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational.Reducts (quotientTheory)
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface.Frames (Frame)

variable {S : Signature}

/-- **Closed terms** of a sort: no unknowns and no free variables. -/
abbrev ClosedTerm (S : Signature) (s : S.Srt) : Type := Term (signature S (noUnknowns S)) [] s

/-- **Groundings** of a frame: a closed term for every unknown, open in the unknown's own parameters. -/
abbrev Grounding (S : Signature) (F : Frame S) : Type := Assignment F.arity (noUnknowns S)

/-! ## The formers of a bag former -/

/-- Moving arguments along an equality of arities loses nothing. -/
theorem castArgs_injective {T : Signature} {as bs : List (List T.Srt × T.Srt)} (h : as = bs) {Γ : Ctx T} :
    Function.Injective (castArgsArity (T := T) (Γ := Γ) h) := by
  cases h
  exact fun _ _ same => same

/-- Instantiation commutes with moving arguments along an equality of arities. -/
theorem instantiateArgs_castArgs {V W : Type} {D : V → MetaArity S} {D' : W → MetaArity S} (h : Assignment D D')
    {as bs : List (List S.Srt × S.Srt)} (e : as = bs) {Γ : Ctx S} (a : Args (signature S D) as Γ) :
    instantiateArgs h (castArgsArity (T := signature S D) e a) =
      castArgsArity (T := signature S D') e (instantiateArgs h a) := by
  cases e
  rfl

namespace BagFormer

variable (B : BagFormer S) {V W : Type} {D : V → MetaArity S} {D' : W → MetaArity S} {Γ : Ctx S}

theorem unit_ne_bag : B.unit ≠ B.bag := by
  intro same
  have arity := B.unit_arity
  rw [same, B.bag_arity] at arity
  cases arity

theorem nil_ne_cons : B.nil ≠ B.cons := by
  intro same
  have arity := B.nil_arity
  rw [same, B.cons_arity] at arity
  cases arity

theorem bagT_injective {l l' : Term (signature S D) Γ B.list} (same : B.bagT l = B.bagT l') : l = l' := by
  unfold bagT at same
  have args := castArgs_injective _ (eq_of_heq (Term.op.inj same).2)
  exact (Args.cons.inj args).1

theorem consT_injective {p p' : Term (signature S D) Γ B.proc} {l l' : Term (signature S D) Γ B.list}
    (same : B.consT p l = B.consT p' l') : p = p' ∧ l = l' := by
  unfold consT at same
  have args := castArgs_injective _ (eq_of_heq (Term.op.inj same).2)
  exact ⟨(Args.cons.inj args).1, (Args.cons.inj (Args.cons.inj args).2).1⟩

theorem unitT_ne_bagT (l : Term (signature S D) Γ B.list) : (B.unitT : Term (signature S D) Γ B.proc) ≠ B.bagT l := by
  intro same
  unfold unitT bagT at same
  exact B.unit_ne_bag (Sum.inl.inj (Term.op.inj same).1)

theorem nilT_ne_consT (p : Term (signature S D) Γ B.proc) (l : Term (signature S D) Γ B.list) :
    (B.nilT : Term (signature S D) Γ B.list) ≠ B.consT p l := by
  intro same
  unfold nilT consT at same
  exact B.nil_ne_cons (Sum.inl.inj (Term.op.inj same).1)

/-! ### Instantiation and size -/

theorem instantiate_bagT (h : Assignment D D') (l : Term (signature S D) Γ B.list) :
    instantiate h (B.bagT l) = B.bagT (instantiate h l) := by
  show Term.op (S := signature S D') (Sum.inl B.bag)
    (instantiateArgs h (castArgsArity (T := signature S D) B.bag_arity.symm (.cons l .nil))) = _
  rw [instantiateArgs_castArgs]
  rfl

theorem instantiate_consT (h : Assignment D D') (p : Term (signature S D) Γ B.proc)
    (l : Term (signature S D) Γ B.list) :
    instantiate h (B.consT p l) = B.consT (instantiate h p) (instantiate h l) := by
  show Term.op (S := signature S D') (Sum.inl B.cons)
    (instantiateArgs h (castArgsArity (T := signature S D) B.cons_arity.symm (.cons p (.cons l .nil)))) = _
  rw [instantiateArgs_castArgs]
  rfl

theorem instantiate_nilT (h : Assignment D D') :
    instantiate h (B.nilT : Term (signature S D) Γ B.list) = B.nilT := by
  show Term.op (S := signature S D') (Sum.inl B.nil)
    (instantiateArgs h (castArgsArity (T := signature S D) B.nil_arity.symm .nil)) = _
  rw [instantiateArgs_castArgs]
  rfl

theorem instantiate_unitT (h : Assignment D D') :
    instantiate h (B.unitT : Term (signature S D) Γ B.proc) = B.unitT := by
  show Term.op (S := signature S D') (Sum.inl B.unit)
    (instantiateArgs h (castArgsArity (T := signature S D) B.unit_arity.symm .nil)) = _
  rw [instantiateArgs_castArgs]
  rfl

theorem termSize_bagT (l : Term (signature S D) Γ B.list) : termSize (B.bagT l) = termSize l + 1 := by
  unfold bagT
  rw [termSize, argsSize_castArgsArity]
  rfl

theorem termSize_consT (p : Term (signature S D) Γ B.proc) (l : Term (signature S D) Γ B.list) :
    termSize (B.consT p l) = termSize p + termSize l + 1 := by
  unfold consT
  rw [termSize, argsSize_castArgsArity]
  rfl

/-! ## Members -/

/-- **A member**: a closed soup term that is neither the unit, nor the empty bag, nor the bag of a term before a
list. -/
def IsMember (v : ClosedTerm S B.proc) : Prop :=
  v ≠ B.unitT ∧ v ≠ B.bagT B.nilT ∧ ∀ (p : ClosedTerm S B.proc) (l : ClosedTerm S B.list), v ≠ B.bagT (B.consT p l)

/-- **Heating**: `Heats v m n` when the closed term `v` has the members `m`, separated in `n` heating steps. The
unit and the empty bag have no members; the members of the bag of a term before a list are the members of the term
and of the bag of the list; a member is its own one member. -/
inductive Heats : ClosedTerm S B.proc → Multiset (ClosedTerm S B.proc) → ℕ → Prop
  | unit : Heats B.unitT 0 1
  | empty : Heats (B.bagT B.nilT) 0 1
  | cons {p : ClosedTerm S B.proc} {l : ClosedTerm S B.list} {m n : Multiset (ClosedTerm S B.proc)} {a b : ℕ} :
      Heats p m a → Heats (B.bagT l) n b → Heats (B.bagT (B.consT p l)) (m + n) (a + b + 1)
  | member {v : ClosedTerm S B.proc} : B.IsMember v → Heats v {v} 0

/-- Heating, by cases on the term. -/
theorem heats_iff (v : ClosedTerm S B.proc) (m : Multiset (ClosedTerm S B.proc)) (n : ℕ) :
    B.Heats v m n ↔ (v = B.unitT ∧ m = 0 ∧ n = 1) ∨ (v = B.bagT B.nilT ∧ m = 0 ∧ n = 1) ∨
      (∃ p l m₁ m₂ a b, v = B.bagT (B.consT p l) ∧ B.Heats p m₁ a ∧ B.Heats (B.bagT l) m₂ b ∧ m = m₁ + m₂ ∧
        n = a + b + 1) ∨ (B.IsMember v ∧ m = {v} ∧ n = 0) := by
  constructor
  · intro heats
    cases heats with
    | unit => exact .inl ⟨rfl, rfl, rfl⟩
    | empty => exact .inr (.inl ⟨rfl, rfl, rfl⟩)
    | cons first rest => exact .inr (.inr (.inl ⟨_, _, _, _, _, _, rfl, first, rest, rfl, rfl⟩))
    | member isMember => exact .inr (.inr (.inr ⟨isMember, rfl, rfl⟩))
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨p, l, m₁, m₂, a, b, rfl, first, rest, rfl, rfl⟩ |
      ⟨isMember, rfl, rfl⟩)
    · exact .unit
    · exact .empty
    · exact .cons first rest
    · exact .member isMember

variable {B} in
/-- **Heating is a function of the term.** -/
theorem Heats.unique {v : ClosedTerm S B.proc} {m : Multiset (ClosedTerm S B.proc)} {n : ℕ}
    (first : B.Heats v m n) :
    ∀ {m' : Multiset (ClosedTerm S B.proc)} {n' : ℕ}, B.Heats v m' n' → m = m' ∧ n = n' := by
  induction first with
  | unit =>
      intro m' n' second
      rcases (B.heats_iff _ _ _).mp second with ⟨-, rfl, rfl⟩ | ⟨same, -, -⟩ |
        ⟨p, l, m₁, m₂, a, b, same, -⟩ | ⟨isMember, -, -⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd same (B.unitT_ne_bagT _)
      · exact absurd same (B.unitT_ne_bagT _)
      · exact absurd rfl isMember.1
  | empty =>
      intro m' n' second
      rcases (B.heats_iff _ _ _).mp second with ⟨same, -, -⟩ | ⟨-, rfl, rfl⟩ |
        ⟨p, l, m₁, m₂, a, b, same, -⟩ | ⟨isMember, -, -⟩
      · exact absurd same.symm (B.unitT_ne_bagT _)
      · exact ⟨rfl, rfl⟩
      · exact absurd (B.bagT_injective same) (B.nilT_ne_consT p l)
      · exact absurd rfl isMember.2.1
  | @cons p l m n a b _ _ ihFirst ihRest =>
      intro m' n' second
      rcases (B.heats_iff _ _ _).mp second with ⟨same, -, -⟩ | ⟨same, -, -⟩ |
        ⟨p', l', m₁, m₂, a', b', same, first', rest', rfl, rfl⟩ | ⟨isMember, -, -⟩
      · exact absurd same.symm (B.unitT_ne_bagT _)
      · exact absurd (B.bagT_injective same).symm (B.nilT_ne_consT p l)
      · obtain ⟨rfl, rfl⟩ := B.consT_injective (B.bagT_injective same)
        obtain ⟨rfl, rfl⟩ := ihFirst first'
        obtain ⟨rfl, rfl⟩ := ihRest rest'
        exact ⟨rfl, rfl⟩
      · exact absurd rfl (isMember.2.2 p l)
  | @member v isMember =>
      intro m' n' second
      rcases (B.heats_iff _ _ _).mp second with ⟨same, -, -⟩ | ⟨same, -, -⟩ |
        ⟨p, l, m₁, m₂, a, b, same, -⟩ | ⟨-, rfl, rfl⟩
      · exact absurd same isMember.1
      · exact absurd same isMember.2.1
      · exact absurd same (isMember.2.2 p l)
      · exact ⟨rfl, rfl⟩

/-- **Every closed soup term heats.** -/
theorem heats_total (v : ClosedTerm S B.proc) : ∃ m n, B.Heats v m n := by
  induction hsize : termSize v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    by_cases unit : v = B.unitT
    · exact ⟨0, 1, unit ▸ .unit⟩
    by_cases empty : v = B.bagT B.nilT
    · exact ⟨0, 1, empty ▸ .empty⟩
    by_cases cons : ∃ p l, v = B.bagT (B.consT p l)
    · obtain ⟨p, l, rfl⟩ := cons
      have sizes : termSize (B.bagT (B.consT p l)) = termSize p + termSize l + 1 + 1 := by
        rw [B.termSize_bagT (B.consT p l), B.termSize_consT p l]
      have positive := termSize_pos p
      have smaller := B.termSize_bagT l
      obtain ⟨m₁, a, first⟩ := ih (termSize p) (by omega) p rfl
      obtain ⟨m₂, b, rest⟩ := ih (termSize (B.bagT l)) (by omega) (B.bagT l) rfl
      exact ⟨_, _, .cons first rest⟩
    · exact ⟨{v}, 0, .member ⟨unit, empty, fun p l same => cons ⟨p, l, same⟩⟩⟩

/-- **The members** of a closed soup term. -/
noncomputable def members (v : ClosedTerm S B.proc) : Multiset (ClosedTerm S B.proc) :=
  (B.heats_total v).choose

/-- **The weight** of a closed soup term: the heating steps that separate its members. -/
noncomputable def weight (v : ClosedTerm S B.proc) : ℕ := (B.heats_total v).choose_spec.choose

theorem heats_members (v : ClosedTerm S B.proc) : B.Heats v (B.members v) (B.weight v) :=
  (B.heats_total v).choose_spec.choose_spec

variable {B}

theorem Heats.members_eq {v : ClosedTerm S B.proc} {m : Multiset (ClosedTerm S B.proc)} {n : ℕ}
    (heats : B.Heats v m n) : B.members v = m :=
  ((B.heats_members v).unique heats).1

theorem Heats.weight_eq {v : ClosedTerm S B.proc} {m : Multiset (ClosedTerm S B.proc)} {n : ℕ}
    (heats : B.Heats v m n) : B.weight v = n :=
  ((B.heats_members v).unique heats).2

variable (B)

theorem members_unitT : B.members B.unitT = 0 := Heats.unit.members_eq

theorem members_bagT_nilT : B.members (B.bagT B.nilT) = 0 := Heats.empty.members_eq

theorem members_bagT_consT (p : ClosedTerm S B.proc) (l : ClosedTerm S B.list) :
    B.members (B.bagT (B.consT p l)) = B.members p + B.members (B.bagT l) :=
  (Heats.cons (B.heats_members p) (B.heats_members (B.bagT l))).members_eq

theorem weight_unitT : B.weight B.unitT = 1 := Heats.unit.weight_eq

theorem weight_bagT_nilT : B.weight (B.bagT B.nilT) = 1 := Heats.empty.weight_eq

theorem weight_bagT_consT (p : ClosedTerm S B.proc) (l : ClosedTerm S B.list) :
    B.weight (B.bagT (B.consT p l)) = B.weight p + B.weight (B.bagT l) + 1 :=
  (Heats.cons (B.heats_members p) (B.heats_members (B.bagT l))).weight_eq

variable {B}

theorem IsMember.members_eq {v : ClosedTerm S B.proc} (isMember : B.IsMember v) : B.members v = {v} :=
  (Heats.member isMember).members_eq

theorem IsMember.weight_eq {v : ClosedTerm S B.proc} (isMember : B.IsMember v) : B.weight v = 0 :=
  (Heats.member isMember).weight_eq

variable (B)

/-- A closed soup term is the unit, the empty bag, the bag of a term before a list, or a member. -/
theorem shape (v : ClosedTerm S B.proc) :
    v = B.unitT ∨ v = B.bagT B.nilT ∨ (∃ p l, v = B.bagT (B.consT p l)) ∨ B.IsMember v := by
  by_cases unit : v = B.unitT
  · exact .inl unit
  by_cases empty : v = B.bagT B.nilT
  · exact .inr (.inl empty)
  by_cases cons : ∃ p l, v = B.bagT (B.consT p l)
  · exact .inr (.inr (.inl cons))
  · exact .inr (.inr (.inr ⟨unit, empty, fun p l same => cons ⟨p, l, same⟩⟩))

/-- **The members are separated exactly at weight zero.** -/
theorem weight_eq_zero_iff (v : ClosedTerm S B.proc) : B.weight v = 0 ↔ B.IsMember v := by
  constructor
  · intro zero
    rcases B.shape v with rfl | rfl | ⟨p, l, rfl⟩ | isMember
    · rw [weight_unitT] at zero
      exact absurd zero Nat.one_ne_zero
    · rw [weight_bagT_nilT] at zero
      exact absurd zero Nat.one_ne_zero
    · rw [weight_bagT_consT] at zero
      exact absurd zero (Nat.succ_ne_zero _)
    · exact isMember
  · exact fun isMember => isMember.weight_eq

/-! ## Bags of lists of closed terms -/

/-- The member list of a list of closed terms. -/
def listOf (vs : List (ClosedTerm S B.proc)) : ClosedTerm S B.list := vs.foldr B.consT B.nilT

/-- **The bag of a list of closed terms.** -/
def bagOf (vs : List (ClosedTerm S B.proc)) : ClosedTerm S B.proc := B.bagT (B.listOf vs)

/-- **The members of a bag are the members of its terms.** -/
theorem members_bagOf (vs : List (ClosedTerm S B.proc)) : B.members (B.bagOf vs) = (vs.map B.members).sum := by
  induction vs with
  | nil => exact B.members_bagT_nilT
  | cons v vs ih =>
      show B.members (B.bagT (B.consT v (B.listOf vs))) = _
      rw [members_bagT_consT, List.map_cons, List.sum_cons]
      exact congrArg _ ih

end BagFormer

/-! ## Soups and reactions -/

namespace Presentation

variable (P : Presentation S)

/-- **Similar closed soup terms.** -/
def Similar (u v : ClosedTerm S P.former.proc) : Prop := P.similarity.similar (P.former.obs u) (P.former.obs v)

theorem similar_refl (u : ClosedTerm S P.former.proc) : P.Similar u u := P.similarity.equivalence.refl _

variable {P}

theorem Similar.symm {u v : ClosedTerm S P.former.proc} (similar : P.Similar u v) : P.Similar v u :=
  P.similarity.equivalence.symm similar

theorem Similar.trans {u v w : ClosedTerm S P.former.proc} (first : P.Similar u v) (second : P.Similar v w) :
    P.Similar u w :=
  P.similarity.equivalence.trans first second

variable (P)

/-- Similarity of closed soup terms, as a setoid. -/
def setoid : Setoid (ClosedTerm S P.former.proc) :=
  ⟨P.Similar, ⟨P.similar_refl, Similar.symm, Similar.trans⟩⟩

/-- **A member up to similarity.** -/
abbrev MemberClass : Type := Quotient P.setoid

/-- The class of a closed soup term up to similarity. -/
def classOf (v : ClosedTerm S P.former.proc) : P.MemberClass := Quotient.mk P.setoid v

theorem classOf_eq_iff {u v : ClosedTerm S P.former.proc} : P.classOf u = P.classOf v ↔ P.Similar u v :=
  ⟨fun same => Quotient.exact same, fun similar => Quotient.sound similar⟩

/-- **The soup** of a closed term: its members up to similarity. -/
noncomputable def soup (v : ClosedTerm S P.former.proc) : Multiset P.MemberClass :=
  (P.former.members v).map P.classOf

theorem soup_unitT : P.soup P.former.unitT = 0 := by
  rw [soup, BagFormer.members_unitT, Multiset.map_zero]

theorem soup_bagT_nilT : P.soup (P.former.bagT P.former.nilT) = 0 := by
  rw [soup, BagFormer.members_bagT_nilT, Multiset.map_zero]

theorem soup_bagT_consT (p : ClosedTerm S P.former.proc) (l : ClosedTerm S P.former.list) :
    P.soup (P.former.bagT (P.former.consT p l)) = P.soup p + P.soup (P.former.bagT l) := by
  rw [soup, BagFormer.members_bagT_consT, Multiset.map_add]
  rfl

theorem soup_of_isMember {v : ClosedTerm S P.former.proc} (isMember : P.former.IsMember v) :
    P.soup v = {P.classOf v} := by
  rw [soup, isMember.members_eq, Multiset.map_singleton]

/-- **Every finite sum of soups is the soup of a closed term**: the bag of the terms. -/
theorem soup_bagOf (vs : List (ClosedTerm S P.former.proc)) : P.soup (P.former.bagOf vs) = (vs.map P.soup).sum := by
  induction vs with
  | nil => exact P.soup_bagT_nilT
  | cons v vs ih =>
      show P.soup (P.former.bagT (P.former.consT v (P.former.listOf vs))) = _
      rw [soup_bagT_consT, List.map_cons, List.sum_cons]
      exact congrArg _ ih

/-- The instances of the members a reaction takes, up to similarity. -/
def takenClasses (r : Reaction S P.former.proc) (h : Grounding S r.frame) : Multiset P.MemberClass :=
  Multiset.ofList (r.take.map fun member => P.classOf (instantiate h member))

/-- The soups of the instances of the members a reaction makes. -/
noncomputable def madeSoup (r : Reaction S P.former.proc) (h : Grounding S r.frame) : Multiset P.MemberClass :=
  (r.make.map fun member => P.soup (instantiate h member)).sum

/-- **A reaction of soups**: an instance of a reaction replaces the instances of its taken members by the soups of
the instances of its made members, beside any rest. -/
inductive Reacts : Multiset P.MemberClass → Multiset P.MemberClass → Prop
  | mk (r : Reaction S P.former.proc) (member : r ∈ P.reactions) (h : Grounding S r.frame)
      (rest : Multiset P.MemberClass) : Reacts (P.takenClasses r h + rest) (P.madeSoup r h + rest)

end Presentation

/-! ## The soup theory -/

/-- **The soup theory of a presentation**: closed soup terms, equal when they have the same soup, a step being a
reaction of their soups. -/
def soupTheory (P : Presentation S) : GSLT where
  Term := ClosedTerm S P.former.proc
  equations := ⟨fun u v => P.soup u = P.soup v, ⟨fun _ => rfl, fun same => same.symm, fun one two => one.trans two⟩⟩
  rewrites u v := P.Reacts (P.soup u) (P.soup v)
  rewrites_resp_left := fun {t t' u} same moved =>
    ⟨u, (show P.soup t = P.soup t' from same) ▸ moved, rfl⟩
  rewrites_resp_right := fun {_ u u'} moved same => (show P.soup u = P.soup u' from same) ▸ moved

/-- **The soup semantics of a presentation**: the soup theory modulo its equations. Its states are the classes of
closed soup terms with the same soup. -/
abbrev soupSource (P : Presentation S) : GSLT := quotientTheory (soupTheory P)

/-- The state of the soup semantics a closed soup term is. -/
abbrev Presentation.stateOf (P : Presentation S) (v : ClosedTerm S P.former.proc) : (soupSource P).Term :=
  Quotient.mk (soupTheory P).equations v

theorem Presentation.stateOf_eq_iff (P : Presentation S) {u v : ClosedTerm S P.former.proc} :
    P.stateOf u = P.stateOf v ↔ P.soup u = P.soup v :=
  ⟨fun same => Quotient.exact same, fun same => Quotient.sound same⟩

/-- **A step of the soup semantics**: a reaction between the soups of two closed terms of the classes. -/
theorem soupSource_step_iff (P : Presentation S) {a b : (soupSource P).Term} :
    (soupSource P).Step a b ↔ ∃ u w, P.stateOf u = a ∧ P.stateOf w = b ∧ P.Reacts (P.soup u) (P.soup w) :=
  Iff.rfl

theorem soupSource_step_of_reacts (P : Presentation S) {u w : ClosedTerm S P.former.proc}
    (reacts : P.Reacts (P.soup u) (P.soup w)) : (soupSource P).Step (P.stateOf u) (P.stateOf w) :=
  ⟨u, w, rfl, rfl, reacts⟩

theorem reacts_of_soupSource_step (P : Presentation S) {u w : ClosedTerm S P.former.proc}
    (step : (soupSource P).Step (P.stateOf u) (P.stateOf w)) : P.Reacts (P.soup u) (P.soup w) := by
  obtain ⟨u', w', sameU, sameW, reacts⟩ := step
  have moved : P.Reacts (P.soup u') (P.soup w') := reacts
  rw [(P.stateOf_eq_iff).mp sameU, (P.stateOf_eq_iff).mp sameW] at moved
  exact moved

#print axioms BagFormer.Heats.unique
#print axioms BagFormer.heats_total
#print axioms BagFormer.members_bagOf
#print axioms Presentation.soup_bagOf
#print axioms soupSource_step_iff

end Mettapedia.GSLT.Compilation.Hosting.Soup
