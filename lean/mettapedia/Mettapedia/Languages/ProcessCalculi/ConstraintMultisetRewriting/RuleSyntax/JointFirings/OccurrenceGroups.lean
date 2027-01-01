module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.MaximalGroups
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Grouping by an occurrence and counting the combinations

For each occurrence taken by some match, choose one of its takers.
Join that taker to the other users of the occurrence. No join is needed
for an occurrence which is only read. The connected components are
exactly those of the full incompatibility graph.

The sparse joins suffice for grouping. They do not replace the conflict
relation used inside each group. Counting the outputs can be exponential
even for groups of bounded size.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled)

universe u v w z k

variable {Obj : Type u} {Tm : Obj → Type v} {Hom : Obj → Obj → Type w}
    {O : Type z} {E : Extensions.{u,w,k} Hom} {P : Program Tm}
    {X : Frames Tm Hom} {s : State Tm O} {x : E.Ext s.frame}
    {m : Member O E P x} {l : List (Member O E P x)} {b c : Obj}

open Mettapedia.Machines.Cursor.JointChoices (Plan)

section Grouping

variable {I B : Type*} (matchAt : I → Member O E P x) (ids : Finset I)

def Uses (i : I) (o : O) :=
  o ∈ Cut.takes matchAt i ∨ o ∈ Cut.reads matchAt i

/-- Only the occurrences with an exclusive use receive a centre. -/
structure Centers (center : O → Option I) : Prop where
  picked : ∀ o i, center o = some i → i ∈ ids ∧ o ∈ Cut.takes matchAt i
  hasCenter : ∀ i ∈ ids, ∀ o ∈ Cut.takes matchAt i, ∃ c, center o = some c

theorem centers_exist : ∃ center, Centers matchAt ids center := by
  classical
  let who (o : O) (i : I) := i ∈ ids ∧ o ∈ Cut.takes matchAt i
  let pick (o : O) := if h : ∃ i, who o i then some h.choose else none
  refine ⟨pick,fun o i h => ?_,fun i hi o hit => ?_⟩
  · unfold pick at h
    split at h
    · next yes => exact (Option.some.inj h) ▸ yes.choose_spec
    · contradiction
  · have yes : ∃ i, who o i := ⟨i,hi,hit⟩
    exact ⟨_,dite_eq_left yes⟩

def StaysTogether (group : I → B) (o : O) (i : I) :=
  ∀ j ∈ ids, Uses matchAt j o → group i = group j

variable {matchAt ids} {center : O → Option I} {group : I → B}

theorem uses_together (ok : (Cut.plan matchAt).Separates ids group)
    {i : I} (inside : i ∈ ids) {o : O} (taken : o ∈ Cut.takes matchAt i) :
    StaysTogether matchAt ids group o i := by
  intro j hj used
  by_contra diff
  have fit := ok _ inside _ hj diff
  exact used.elim (fun took => fit.2.1 taken took) (fun read => fit.2.2.1 taken read)

theorem Centers.iff_partition (p : Centers matchAt ids center) :
    (Cut.plan matchAt).Separates ids group ↔
      ∀ o i, center o = some i → StaysTogether matchAt ids group o i := by
  constructor
  · intro separated o i choice
    obtain ⟨inside,taken⟩ := p.picked o i choice
    exact uses_together separated inside taken
  · intro stars
    have link (i : I) (hi : i ∈ ids) (o : O) (taken : o ∈ Cut.takes matchAt i) :
        StaysTogether matchAt ids group o i := by
      obtain ⟨c,hit⟩ := p.hasCenter i hi o taken
      intro j hj used
      exact (stars _ _ hit i hi (.inl taken)).symm.trans (stars _ _ hit j hj used)
    intro i hi j hj diff
    exact ⟨fun eq => diff (congrArg group eq),fun {_} a b => diff (link i hi _ a j hj (.inl b)),
      fun {_} a b => diff (link i hi _ a j hj (.inr b)),
      fun {_} a b => diff (link j hj _ a i hi (.inr b)).symm⟩

def Star (matchAt : I → Member O E P x) (ids : Finset I) (center : O → Option I)
    (i j : I) : Prop :=
  ∃ o, center o = some i ∧ j ∈ ids ∧ Uses matchAt j o

/-- The order of equally eligible takers can affect the tree of joins.
It cannot affect the resulting partition. -/
theorem Centers.connected (p : Centers matchAt ids center) (i j : I) :
    Relation.EqvGen (Star matchAt ids center) i j ↔
      Relation.EqvGen ((Cut.plan matchAt).Edge ids) i j := by
  constructor
  · intro h
    induction h with
    | rel a b linked =>
      obtain ⟨o,hit,hb,used⟩ := linked
      obtain ⟨ha,took⟩ := p.picked o a hit
      by_cases eq : a = b
      · subst b; exact .refl _
      exact .rel _ _ ⟨ha,hb,eq,fun fit =>
        used.elim (fit.2.1 took) (fit.2.2.1 took)⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ l r => exact .trans _ _ _ l r
  · let group : I → Quotient (Relation.EqvGen.setoid (Star matchAt ids center)) :=
      fun u => Quotient.mk _ u
    have ok : (Cut.plan matchAt).Separates ids group :=
      p.iff_partition.mpr fun o a hit b hb used =>
        Quotient.sound (Relation.EqvGen.rel _ _ ⟨o,hit,hb,used⟩)
    intro h
    induction h with
    | rel a b edge =>
      obtain ⟨ha,hb,_,clash⟩ := edge
      have eq : group a = group b := by
        by_contra diff
        exact clash (ok _ ha _ hb diff)
      exact Quotient.exact eq
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ l r => exact .trans _ _ _ l r

end Grouping

variable {idn : MatchIdentity O E P} {p : Phase}
    [DecidableEq O] [DecidableEq idn.Key] {candidates : List idn.Key}
    {atKey : idn.Key → Member O E P x}

theorem Table.none (tab : Table p X s idn [] atKey) (common : Common X)
    (room : Rooms Tm Hom) (safe : Policy X s idn) (t : Finset idn.Key) :
    ¬ Fires p X s idn t := by
  intro h
  obtain ⟨live,found⟩ := (tab.fires common room safe t).mp h
  obtain ⟨i,hi⟩ := live
  have inside := ((Cut.plan atKey).search_exact _ _ _).mp found
  exact List.not_mem_nil (List.mem_toFinset.mp (inside.1 hi))

theorem Table.count {G : Type*} [DecidableEq G] [Fintype G]
    (tab : Table p X s idn candidates atKey) (common : Common X)
    (room : Rooms Tm Hom) (safe : Policy X s idn) (active : candidates ≠ [])
    {key : idn.Key → G} (apart : (Cut.plan atKey).Separates candidates.toFinset key) :
    Nat.card {t // Fires p X s idn t} =
      ∏ k, ((Cut.plan atKey).search (Plan.part key candidates.toFinset k) ∅).card := by
  rw [Nat.card_congr (tab.product common room safe active apart),Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  unfold Plan.Choice
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]

theorem Table.uniform {G : Type*} [DecidableEq G] [Fintype G]
    (tab : Table p X s idn candidates atKey) (common : Common X)
    (room : Rooms Tm Hom) (safe : Policy X s idn) (active : candidates ≠ [])
    {key : idn.Key → G} (apart : (Cut.plan atKey).Separates candidates.toFinset key)
    (n : ℕ) (size : ∀ k, ((Cut.plan atKey).search (Plan.part key candidates.toFinset k) ∅).card = n) :
    Nat.card {t // Fires p X s idn t} = n ^ Fintype.card G := by
  rw [tab.count common room safe active apart]
  simp only [size,Finset.prod_const,Finset.card_univ]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation
