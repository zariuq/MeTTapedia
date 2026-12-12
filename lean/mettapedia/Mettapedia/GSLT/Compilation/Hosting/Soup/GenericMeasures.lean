module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Criteria
public import Mettapedia.GSLT.Compilation.Hosting.Soup.BagLaws
public import Mettapedia.GSLT.Compilation.Hosting.Measures

/-!
# The measures of the hosting, for every presentation

Three measures of the hosting of a compiled soup presentation, each with a control. The hosting relation is the one
of `soupHosting`: a state hosts the class of a closed term when it holds the term's soup.

* **Parallel composition is the tensor of states** (`Presentation.parallel_is_tensor`), for every presentation:
  the tensor of a state that hosts `u` and a state that hosts `v` (`SoupState.tensor`: the coproduct of the frames,
  both knowledges, and both sets of occurrences renamed apart) hosts the bag of `u` and `v`. Control: under "the
  state is the initial state of the term" it is not (`Presentation.initial_not_tensor`).
* **No firing is spent on a bag law** (`Presentation.absorbs_bag_laws`), for every presentation: a state that hosts
  a closed term hosts every term congruent to it by the bag laws. Control: under "the state is the initial state of
  the term" the empty bag and the unit are told apart (`Presentation.initial_not_absorbs`).
* **A heated state holds no residue** (`Presentation.Admissible.heated_holds_no_residue`), for every presentation
  whose similar terms have the same members: when the value of every occurrence is a member, no state with the same
  frame, knowledge and labels and fewer occurrences hosts the same class. Every class of an admissible presentation
  is held so (`Presentation.Admissible.held_without_residue`). Control: the initial state of the unit holds residue
  (`Presentation.unit_holds_residue`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.GSLT
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
open Interface.Frames (Frame)

variable {S : Signature}

/-! ## The tensor of states -/

namespace SoupState

/-- Left identities go to even numbers. -/
def evens : ℕ ↪ ℕ := ⟨fun o => 2 * o, fun a b same => by
  have twice : 2 * a = 2 * b := same
  omega⟩

/-- Right identities go to odd numbers. -/
def odds : ℕ ↪ ℕ := ⟨fun o => 2 * o + 1, fun a b same => by
  have twice : 2 * a + 1 = 2 * b + 1 := same
  omega⟩

theorem evens_apply (k : ℕ) : evens k = 2 * k := rfl

theorem odds_apply (k : ℕ) : odds k = 2 * k + 1 := rfl

/-- **The tensor of two states**: the coproduct of their frames, both knowledges carried along, and both sets of
occurrences, with the identities renamed apart. -/
@[reducible] def tensor (s t : SoupState S) : SoupState S where
  frame := RuleSyntax.Contextual.extend S s.frame t.frame
  knowledge :=
    (s.knowledge.map fun e =>
      (instantiateObservation (RuleSyntax.Contextual.weakenNames S s.frame t.frame) e.1,
        instantiateObservation (RuleSyntax.Contextual.weakenNames S s.frame t.frame) e.2)) ++
    t.knowledge.map fun e =>
      (instantiateObservation (RuleSyntax.Contextual.canonicalOpening S s.frame t.frame) e.1,
        instantiateObservation (RuleSyntax.Contextual.canonicalOpening S s.frame t.frame) e.2)
  present := s.present.map evens ∪ t.present.map odds
  label o :=
    if o % 2 = 0 then instantiateObservation (RuleSyntax.Contextual.weakenNames S s.frame t.frame) (s.label (o / 2))
    else instantiateObservation (RuleSyntax.Contextual.canonicalOpening S s.frame t.frame) (t.label (o / 2))

/-- Values of the tensor: the left side's at even identities, the right side's at odd ones. -/
def tensorValue {α : Type*} (left right : ℕ → α) (o : ℕ) : α :=
  if o % 2 = 0 then left (o / 2) else right (o / 2)

theorem mem_tensor {s t : SoupState S} {o : ℕ} :
    o ∈ (tensor s t).present ↔ (∃ k ∈ s.present, o = 2 * k) ∨ ∃ k ∈ t.present, o = 2 * k + 1 := by
  change o ∈ s.present.map evens ∪ t.present.map odds ↔ _
  rw [Finset.mem_union, Finset.mem_map, Finset.mem_map]
  constructor
  · rintro (⟨k, member, same⟩ | ⟨k, member, same⟩)
    · exact .inl ⟨k, member, by rw [← same, evens_apply]⟩
    · exact .inr ⟨k, member, by rw [← same, odds_apply]⟩
  · rintro (⟨k, member, rfl⟩ | ⟨k, member, rfl⟩)
    · exact .inl ⟨k, member, evens_apply k⟩
    · exact .inr ⟨k, member, odds_apply k⟩

theorem tensor_label_even (s t : SoupState S) (k : ℕ) :
    (tensor s t).label (2 * k) =
      instantiateObservation (RuleSyntax.Contextual.weakenNames S s.frame t.frame) (s.label k) := by
  simp [tensor]

theorem tensor_label_odd (s t : SoupState S) (k : ℕ) :
    (tensor s t).label (2 * k + 1) =
      instantiateObservation (RuleSyntax.Contextual.canonicalOpening S s.frame t.frame) (t.label k) := by
  have odd : (2 * k + 1) % 2 ≠ 0 := by omega
  have half : (2 * k + 1) / 2 = k := by omega
  simp only [tensor, odd, ite_false, half]

theorem tensorValue_even {α : Type*} (left right : ℕ → α) (k : ℕ) : tensorValue left right (2 * k) = left k := by
  simp [tensorValue]

theorem tensorValue_odd {α : Type*} (left right : ℕ → α) (k : ℕ) :
    tensorValue left right (2 * k + 1) = right k := by
  have odd : (2 * k + 1) % 2 ≠ 0 := by omega
  have half : (2 * k + 1) / 2 = k := by omega
  simp only [tensorValue, odd, ite_false, half]

/-- A sum over the occurrences of a tensor is the sum over the left side and the sum over the right side. -/
theorem sum_tensor {M : Type*} [AddCommMonoid M] (s t : SoupState S) (F : ℕ → M) :
    ∑ o ∈ (tensor s t).present, F o = ∑ k ∈ s.present, F (2 * k) + ∑ k ∈ t.present, F (2 * k + 1) := by
  have apart : Disjoint (s.present.map evens) (t.present.map odds) := by
    rw [Finset.disjoint_left]
    intro o inLeft inRight
    obtain ⟨a, _, atA⟩ := Finset.mem_map.mp inLeft
    obtain ⟨b, _, atB⟩ := Finset.mem_map.mp inRight
    rw [evens_apply] at atA
    rw [odds_apply] at atB
    omega
  rw [show (tensor s t).present = s.present.map evens ∪ t.present.map odds from rfl,
    Finset.sum_union apart, Finset.sum_map, Finset.sum_map]
  rfl

variable (K : Similarity S)

/-- A grounding of the tensor that solves its knowledge solves the left side along the weakening. -/
theorem tensor_solves_left {s t : SoupState S} {g : Grounding S (tensor s t).frame}
    (solved : K.Solves g (tensor s t).knowledge) :
    K.Solves (Assignment.compose g (RuleSyntax.Contextual.weakenNames S s.frame t.frame)) s.knowledge := by
  intro e member
  have inside : (instantiateObservation (RuleSyntax.Contextual.weakenNames S s.frame t.frame) e.1,
      instantiateObservation (RuleSyntax.Contextual.weakenNames S s.frame t.frame) e.2) ∈
        (tensor s t).knowledge :=
    List.mem_append_left _ (List.mem_map.mpr ⟨e, member, rfl⟩)
  have similar := solved _ inside
  change K.similar
      (instantiateObservation g (instantiateObservation (RuleSyntax.Contextual.weakenNames S s.frame t.frame) e.1))
      (instantiateObservation g (instantiateObservation (RuleSyntax.Contextual.weakenNames S s.frame t.frame) e.2))
    at similar
  rwa [instantiateObservation_comp, instantiateObservation_comp] at similar

/-- A grounding of the tensor that solves its knowledge solves the right side along the opening. -/
theorem tensor_solves_right {s t : SoupState S} {g : Grounding S (tensor s t).frame}
    (solved : K.Solves g (tensor s t).knowledge) :
    K.Solves (Assignment.compose g (RuleSyntax.Contextual.canonicalOpening S s.frame t.frame)) t.knowledge := by
  intro e member
  have inside : (instantiateObservation (RuleSyntax.Contextual.canonicalOpening S s.frame t.frame) e.1,
      instantiateObservation (RuleSyntax.Contextual.canonicalOpening S s.frame t.frame) e.2) ∈
        (tensor s t).knowledge :=
    List.mem_append_right _ (List.mem_map.mpr ⟨e, member, rfl⟩)
  have similar := solved _ inside
  change K.similar
      (instantiateObservation g
        (instantiateObservation (RuleSyntax.Contextual.canonicalOpening S s.frame t.frame) e.1))
      (instantiateObservation g
        (instantiateObservation (RuleSyntax.Contextual.canonicalOpening S s.frame t.frame) e.2))
    at similar
  rwa [instantiateObservation_comp, instantiateObservation_comp] at similar

/-- Solutions of the two sides, side by side, solve the knowledge of the tensor. -/
theorem tensor_solves {s t : SoupState S} {gs : Grounding S s.frame} {gt : Grounding S t.frame}
    (solvesS : K.Solves gs s.knowledge) (solvesT : K.Solves gt t.knowledge) :
    K.Solves (F := (tensor s t).frame) (RuleSyntax.Contextual.copair S (B := groundFrame S) gs gt)
      (tensor s t).knowledge := by
  intro e member
  rcases List.mem_append.mp member with inLeft | inRight
  · obtain ⟨e₀, inS, rfl⟩ := List.mem_map.mp inLeft
    change K.similar
        (instantiateObservation (RuleSyntax.Contextual.copair S (B := groundFrame S) gs gt)
          (instantiateObservation (RuleSyntax.Contextual.weakenNames S s.frame t.frame) e₀.1))
        (instantiateObservation (RuleSyntax.Contextual.copair S (B := groundFrame S) gs gt)
          (instantiateObservation (RuleSyntax.Contextual.weakenNames S s.frame t.frame) e₀.2))
    rw [RuleSyntax.Contextual.copair_weaken, RuleSyntax.Contextual.copair_weaken]
    exact solvesS e₀ inS
  · obtain ⟨e₀, inT, rfl⟩ := List.mem_map.mp inRight
    change K.similar
        (instantiateObservation (RuleSyntax.Contextual.copair S (B := groundFrame S) gs gt)
          (instantiateObservation (RuleSyntax.Contextual.canonicalOpening S s.frame t.frame) e₀.1))
        (instantiateObservation (RuleSyntax.Contextual.copair S (B := groundFrame S) gs gt)
          (instantiateObservation (RuleSyntax.Contextual.canonicalOpening S s.frame t.frame) e₀.2))
    rw [RuleSyntax.Contextual.copair_opening, RuleSyntax.Contextual.copair_opening]
    exact solvesT e₀ inT

/-- **A state with fewer occurrences**: the state with a proper subset of its occurrences, its frame, knowledge and
labels. -/
def FewerOccurrences (s' s : SoupState S) : Prop := ∃ D ⊂ s.present, s' = { s with present := D }

end SoupState

namespace Presentation

variable (P : Presentation S)

theorem hosts_stateOf_iff {u : ClosedTerm S P.former.proc} {s : SoupState S} :
    P.Hosts (P.stateOf u) s ↔ P.Holds s (P.soup u) := by
  constructor
  · rintro ⟨u', same, holds⟩
    rw [(P.stateOf_eq_iff).mp same] at holds
    exact holds
  · exact fun holds => ⟨u, rfl, holds⟩

theorem soup_par (u v : ClosedTerm S P.former.proc) : P.soup (P.former.par u v) = P.soup u + P.soup v := by
  rw [soup, P.former.members_par, Multiset.map_add]
  rfl

/-! ## Parallel composition -/

/-- **The tensor of two read states is read**, by the values of the two sides. -/
theorem Reads.tensor {s t : SoupState S} {left right : ℕ → ClosedTerm S P.former.proc}
    (onLeft : P.Reads s left) (onRight : P.Reads t right) :
    P.Reads (SoupState.tensor s t) (SoupState.tensorValue left right) where
  solvable := by
    obtain ⟨gs, solvesS⟩ := onLeft.solvable
    obtain ⟨gt, solvesT⟩ := onRight.solvable
    exact ⟨_, SoupState.tensor_solves P.similarity solvesS solvesT⟩
  determined g solved o member := by
    rcases SoupState.mem_tensor.mp member with ⟨k, inS, rfl⟩ | ⟨k, inT, rfl⟩
    · have similar := onLeft.determined _ (SoupState.tensor_solves_left P.similarity solved) k inS
      have at' : instantiateObservation g ((SoupState.tensor s t).label (2 * k)) =
          instantiateObservation
            (Assignment.compose g (RuleSyntax.Contextual.weakenNames S s.frame t.frame)) (s.label k) := by
        rw [SoupState.tensor_label_even]
        exact instantiateObservation_comp _ _ _
      exact (congrArg₂ (fun a b => P.similarity.similar a (P.former.obs b)) at'
        (SoupState.tensorValue_even left right k)).mpr similar
    · have similar := onRight.determined _ (SoupState.tensor_solves_right P.similarity solved) k inT
      have at' : instantiateObservation g ((SoupState.tensor s t).label (2 * k + 1)) =
          instantiateObservation
            (Assignment.compose g (RuleSyntax.Contextual.canonicalOpening S s.frame t.frame)) (t.label k) := by
        rw [SoupState.tensor_label_odd]
        exact instantiateObservation_comp _ _ _
      exact (congrArg₂ (fun a b => P.similarity.similar a (P.former.obs b)) at'
        (SoupState.tensorValue_odd left right k)).mpr similar

/-- **The tensor of two states holds the sum of their soups.** -/
theorem Holds.tensor {P : Presentation S} {s t : SoupState S} {m n : Multiset P.MemberClass}
    (onLeft : P.Holds s m) (onRight : P.Holds t n) : P.Holds (SoupState.tensor s t) (m + n) := by
  obtain ⟨left, readsLeft, rfl⟩ := onLeft
  obtain ⟨right, readsRight, rfl⟩ := onRight
  refine ⟨SoupState.tensorValue left right, Presentation.Reads.tensor P readsLeft readsRight, ?_⟩
  rw [SoupState.sum_tensor s t fun o => P.soup (SoupState.tensorValue left right o)]
  simp only [SoupState.tensorValue_even, SoupState.tensorValue_odd]

/-- **Parallel composition is the tensor of states**: the tensor of a state that hosts `u` and a state that hosts
`v` hosts the bag of `u` and `v`. -/
theorem parallel_is_tensor :
    ParallelIsUnion (fun (u : ClosedTerm S P.former.proc) (s : SoupState S) => P.Hosts (P.stateOf u) s)
      P.former.par SoupState.tensor (fun _ _ => True) := by
  intro u v s t onU onV _
  have left : P.Holds s (P.soup u) := (P.hosts_stateOf_iff).mp onU
  have right : P.Holds t (P.soup v) := (P.hosts_stateOf_iff).mp onV
  show P.Hosts (P.stateOf (P.former.par u v)) (SoupState.tensor s t)
  rw [P.hosts_stateOf_iff, P.soup_par]
  exact left.tensor right

/-- **Control**: under "the state is the initial state of the term", parallel composition is not the tensor: the
tensor of two initial states has two occurrences. -/
theorem initial_not_tensor :
    ¬ ParallelIsUnion (fun (u : ClosedTerm S P.former.proc) (s : SoupState S) => s = initialState P.former u)
      P.former.par SoupState.tensor (fun _ _ => True) := by
  intro union
  have same : SoupState.tensor (initialState P.former P.former.unitT) (initialState P.former P.former.unitT) =
      initialState P.former (P.former.par P.former.unitT P.former.unitT) :=
    union (s := P.former.unitT) (s' := P.former.unitT) rfl rfl trivial
  have inside : 1 ∈ (SoupState.tensor (initialState P.former P.former.unitT)
      (initialState P.former P.former.unitT)).present :=
    SoupState.mem_tensor.mpr (.inr ⟨0, Finset.mem_singleton_self 0, rfl⟩)
  rw [same] at inside
  exact absurd (Finset.mem_singleton.mp inside) Nat.one_ne_zero

/-! ## The bag laws -/

/-- **No firing is spent on a bag law**: a state that hosts a closed term hosts every term congruent to it. -/
theorem absorbs_bag_laws :
    AbsorbsEquations (fun (u : ClosedTerm S P.former.proc) (s : SoupState S) => P.Hosts (P.stateOf u) s)
      P.former.Congruent := by
  intro u v s congruent hosted
  have same : P.stateOf u = P.stateOf v := (P.stateOf_eq_iff).mpr (P.soup_eq_of_congruent congruent)
  show P.Hosts (P.stateOf v) s
  rw [← same]
  exact hosted

/-- **Control**: under "the state is the initial state of the term", the bag laws are not absorbed: the empty bag
and the unit are congruent, and their initial states differ. -/
theorem initial_not_absorbs :
    ¬ AbsorbsEquations (fun (u : ClosedTerm S P.former.proc) (s : SoupState S) => s = initialState P.former u)
      P.former.Congruent := by
  intro absorbs
  have same : initialState P.former (P.former.bagT P.former.nilT) = initialState P.former P.former.unitT :=
    absorbs (s := P.former.bagT P.former.nilT) (t := P.former.unitT) BagFormer.Congruent.empty rfl
  have labels : P.former.obs (P.former.bagT P.former.nilT) = P.former.obs P.former.unitT :=
    congrFun (eq_of_heq (RuleSyntax.State.mk.inj same).2.2.2) 0
  exact P.former.unitT_ne_bagT _ (P.former.obs_injective labels).symm

/-! ## Residue -/

/-- **Control: an occurrence of the unit is residue**: the initial state of the unit hosts the class of the unit,
and so does the state without its occurrence. -/
theorem unit_holds_residue :
    HoldsResidue P.Hosts SoupState.FewerOccurrences (P.stateOf P.former.unitT)
      (initialState P.former P.former.unitT) := by
  refine ⟨{ initialState P.former P.former.unitT with present := ∅ },
    ⟨∅, Finset.empty_ssubset.mpr (Finset.singleton_nonempty 0), rfl⟩, P.former.unitT, rfl,
    fun _ => P.former.unitT, ⟨⟨generator (noUnknowns S), (fun _ inside => nomatch inside)⟩,
      (fun _ _ o inside => absurd inside (Finset.notMem_empty o))⟩, ?_⟩
  exact Finset.sum_empty.trans P.soup_unitT.symm

namespace Admissible

variable {P}
variable (admissible : P.Admissible)

include admissible

/-- **A heated state holds no residue**: when the value of every occurrence is a member, no state with the same
frame, knowledge and labels and fewer occurrences hosts the same class. -/
theorem heated_holds_no_residue {s : SoupState S} {value : ℕ → ClosedTerm S P.former.proc}
    (reads : P.Reads s value) (heated : ∀ o ∈ s.present, P.former.IsMember (value o))
    {a : (soupSource P).Term} (hosted : P.Hosts a s) :
    ¬ HoldsResidue P.Hosts SoupState.FewerOccurrences a s := by
  rintro ⟨_, ⟨D, fewer, rfl⟩, u', sameClass, value', reads', sum'⟩
  obtain ⟨u, rfl, holds⟩ := hosted
  have whole : ∑ o ∈ s.present, P.soup (value o) = P.soup u :=
    admissible.holds_unique ⟨value, reads, rfl⟩ holds
  have sameSoup : P.soup u' = P.soup u := (P.stateOf_eq_iff).mp sameClass
  obtain ⟨g, solved⟩ := reads.solvable
  have alike : ∀ o ∈ D, P.soup (value' o) = P.soup (value o) := fun o inside =>
    admissible.members_alike (P.similarity.equivalence.trans
      (P.similarity.equivalence.symm (reads'.determined g solved o inside))
      (reads.determined g solved o (fewer.subset inside)))
  have part : ∑ o ∈ D, P.soup (value o) = P.soup u := by
    rw [← sameSoup, ← sum']
    exact (Finset.sum_congr rfl alike).symm
  have cards : ∀ E ⊆ s.present, Multiset.card (∑ o ∈ E, P.soup (value o)) = E.card := by
    intro E sub
    have singletons : ∑ o ∈ E, P.soup (value o) =
        ∑ o ∈ E, ({P.classOf (value o)} : Multiset P.MemberClass) :=
      Finset.sum_congr rfl fun o inside => P.soup_of_isMember (heated o (sub inside))
    rw [singletons, sum_singleton, Multiset.card_map]
    rfl
  have equal : D.card = s.present.card := by
    rw [← cards D fewer.subset, ← cards s.present (Finset.Subset.refl _), part, whole]
  exact absurd equal (Finset.card_lt_card fewer).ne

/-- **Every class is held without residue**: heating the initial state of a term of the class reaches a state whose
values are members. -/
theorem held_without_residue (a : (soupSource P).Term) :
    ∃ s, P.Hosts a s ∧ ¬ HoldsResidue P.Hosts SoupState.FewerOccurrences a s :=
  Quotient.inductionOn a fun u => by
    obtain ⟨s₁, value, -, reads, sum, heated⟩ :=
      admissible.heats_below (P.potential (initialState P.former u) + 1) (P.initial_holds u) (Nat.lt_succ_self _)
    have hosted : P.Hosts (P.stateOf u) s₁ := ⟨u, rfl, value, reads, sum⟩
    exact ⟨s₁, hosted, admissible.heated_holds_no_residue reads heated hosted⟩

end Admissible

end Presentation

#print axioms Presentation.parallel_is_tensor
#print axioms Presentation.initial_not_tensor
#print axioms Presentation.absorbs_bag_laws
#print axioms Presentation.initial_not_absorbs
#print axioms Presentation.unit_holds_residue
#print axioms Presentation.Admissible.heated_holds_no_residue
#print axioms Presentation.Admissible.held_without_residue

end Mettapedia.GSLT.Compilation.Hosting.Soup
