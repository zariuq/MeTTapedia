module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Criteria
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Derivation
public import Mettapedia.GSLT.Compilation.Hosting.Soup.BagLaws

/-!
# The conditions of the class cannot be dropped

A weak correspondence carries termination: a state related to a source state from which every run ends has only
runs that end (`WeakCorrespondence.acc_of_acc`). So a presentation with a term whose source runs all end, and whose
initial state has a run that does not, is hosted at that term by no weak correspondence at all
(`Presentation.not_hosted_of_diverges`), whatever relation one tries.

Five conditions of `Presentation.Admissible` are shown needed this way, each by a presentation that violates it:

* `inhabited`: over a signature with a sort that has no closed term, every store is solvable, so heating fires at
  every occurrence, for every presentation (`Presentation.diverges_of_empty_sort`,
  `Presentation.not_related_of_empty_sort`).
* `takes_members`: a reaction that takes the unit (`Witness.takesUnit`), and one that takes the empty bag
  (`Witness.takesEmptyBag`); each meets the other five conditions.
* `determined`: a reaction that makes an unknown it does not take (`Witness.makesUnknown`); the unknown stays
  undecided in the state, and a second reaction fires on it for ever, while every source run ends. It meets the
  other five conditions.
* `members_alike`: a similarity that identifies the unit with a bag of two members (`Witness.membersUnlike`); it
  keeps `weight_alike`.
* `weight_alike`: a similarity that identifies a member with the bag of that member (`Witness.weightUnlike`); it
  keeps `members_alike`.

The runs that do not end come from one lemma (`Presentation.diverges_of_recurrent`): a set of terms, each similar to
the one instance some rule of the program takes, with a term of the set among what the rule makes.

`heat_determined` has no such witness here: with the other five conditions, the reactions are finitely branching
and every finite run of the program is a run under one solution of its last knowledge, so a run that does not end
is not available as the obstruction.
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

universe u

variable {S : Signature}

/-! ## Runs that do not end -/

/-- A property of states, each state with it having a step to a state with it, holds at no state from which every
run ends. -/
theorem not_acc_of_closed {α : Type u} {R : α → α → Prop} (D : α → Prop)
    (closed : ∀ s, D s → ∃ s', D s' ∧ R s s') : ∀ s, Acc (fun next state => R state next) s → ¬ D s := by
  intro s accessible
  induction accessible with
  | intro s _ ih =>
      intro inside
      obtain ⟨s', inside', step⟩ := closed s inside
      exact ih s' step inside'

/-- **No weak correspondence hosts a term whose source runs all end at an initial state with a run that does
not.** -/
theorem Presentation.not_hosted_of_diverges (P : Presentation S) {v : ClosedTerm S P.former.proc}
    (terminates : Acc (fun after before => (soupSource P).Step before after) (P.stateOf v))
    (diverges : ¬ Acc (fun next state => (soupTarget P).Step state next) (initialState P.former v))
    (C : WeakCorrespondence (soupSource P) (soupTarget P)) :
    ¬ C.related (P.stateOf v) (initialState P.former v) :=
  fun related => diverges (C.acc_of_acc terminates related)

/-! ## Steps of the soup semantics from a term -/

/-- **A step from the state of a term**: the term's soup is an instance of a reaction's taken members beside a
rest, and the next state is the state of a term whose soup is the made soup beside the rest. -/
theorem Presentation.step_from (P : Presentation S) {v : ClosedTerm S P.former.proc} {b : (soupSource P).Term}
    (step : (soupSource P).Step (P.stateOf v) b) :
    ∃ r ∈ P.reactions, ∃ (h : Grounding S r.frame) (rest : Multiset P.MemberClass)
      (w : ClosedTerm S P.former.proc),
      P.soup v = P.takenClasses r h + rest ∧ P.soup w = P.madeSoup r h + rest ∧ b = P.stateOf w := by
  obtain ⟨u, w, sameU, sameW, reacts⟩ := (soupSource_step_iff P).mp step
  obtain ⟨r, member, h, rest, taken, made⟩ := Presentation.Reacts.exists_eq reacts
  exact ⟨r, member, h, rest, w, ((P.stateOf_eq_iff).mp sameU).symm.trans taken, made, sameW.symm⟩

/-- A term whose soup holds no instance of the taken members of a reaction has no step. -/
theorem Presentation.terminal_of_untaken (P : Presentation S) (v : ClosedTerm S P.former.proc)
    (untaken : ∀ r ∈ P.reactions, ∀ h : Grounding S r.frame, ¬ P.takenClasses r h ≤ P.soup v) :
    Acc (fun after before => (soupSource P).Step before after) (P.stateOf v) :=
  Acc.intro _ fun b step => by
    obtain ⟨r, member, h, rest, w, taken, -, -⟩ := P.step_from step
    refine absurd ?_ (untaken r member h)
    rw [taken]
    exact le_self_add

theorem Presentation.takenClasses_ne_zero (P : Presentation S) (r : Reaction S P.former.proc)
    (h : Grounding S r.frame) (takes : r.take ≠ []) : P.takenClasses r h ≠ 0 := by
  intro zero
  have length := congrArg Multiset.card zero
  rw [Presentation.takenClasses, Multiset.coe_card, List.length_map, Multiset.card_zero] at length
  exact takes (List.eq_nil_of_length_eq_zero length)

/-- A term with no members has no step, when every reaction takes a member. -/
theorem Presentation.terminal_of_soup_zero (P : Presentation S) (v : ClosedTerm S P.former.proc)
    (zero : P.soup v = 0) (takes : ∀ r ∈ P.reactions, r.take ≠ []) :
    Acc (fun after before => (soupSource P).Step before after) (P.stateOf v) :=
  P.terminal_of_untaken v fun r member h le =>
    P.takenClasses_ne_zero r h (takes r member) (Multiset.le_zero.mp (zero ▸ le))

/-- A soup of one member that is an instance of one taken member beside a rest: the member is the instance and the
rest is empty. -/
theorem singleton_eq_coe_add {α : Type u} {a x : α} {rest : Multiset α}
    (same : ({a} : Multiset α) = Multiset.ofList [x] + rest) : x = a ∧ rest = 0 := by
  rw [Multiset.coe_singleton, Multiset.singleton_add] at same
  obtain ⟨first, second⟩ := (Multiset.singleton_eq_cons_iff rest).mp same
  exact ⟨first.symm, second⟩

/-! ## Recurrent sets of terms -/

/-- A state with a solved knowledge and an occurrence labelled, up to similarity, by a term of a set. -/
def Presentation.HoldsOneOf (P : Presentation S) (R : Set (ClosedTerm S P.former.proc)) (s : SoupState S) : Prop :=
  ∃ g₀ : Grounding S s.frame, P.similarity.Solves g₀ s.knowledge ∧
    ∃ o ∈ s.present, ∃ v ∈ R, P.similarity.similar (instantiateObservation g₀ (s.label o)) (P.former.obs v)

/-- **A recurrent set of terms**: each term of the set is similar to the one instance some rule of the program
takes, and that instance of the rule makes a term of the set. A state with an occurrence of the set has a step to
a state with an occurrence of the set. -/
theorem Presentation.recurrent_step (P : Presentation S) (R : Set (ClosedTerm S P.former.proc))
    (recurs : ∀ v ∈ R, ∃ (x : Reaction S P.former.proc) (h : Grounding S x.frame)
      (w : ClosedTerm S P.former.proc), P.former.reactionRule x ∈ compile P ∧
        x.take.map (instantiate h) = [w] ∧ P.Similar w v ∧ ∃ v' ∈ R, v' ∈ x.make.map (instantiate h))
    (s : SoupState S) (holds : P.HoldsOneOf R s) : ∃ s', P.HoldsOneOf R s' ∧ (soupTarget P).Step s s' := by
  obtain ⟨g₀, known, o, present, v, inR, labelled⟩ := holds
  obtain ⟨x, h, w, ⟨i, atSite⟩, take, similar, v', inR', made'⟩ := recurs v inR
  let site : (compile P).Occurrences (P.former.reactionRule x) := ⟨i, atSite⟩
  obtain ⟨t, takeEq, atTake⟩ := List.map_eq_singleton_iff.mp take
  obtain ⟨made, madeLen, madeNodup, madeFresh⟩ := exists_fresh s.present x.make.length
  have matched : List.Forall₂ (fun t o => P.similarity.similar (P.former.obs (instantiate h t))
      (instantiateObservation g₀ (s.label o))) x.take [o] := by
    rw [takeEq]
    refine List.Forall₂.cons ?_ List.Forall₂.nil
    rw [atTake]
    exact P.similarity.equivalence.trans similar (P.similarity.equivalence.symm labelled)
  have admitted := reactionFiring_admits P.similarity P.former x site known h (List.nodup_singleton o)
    (fun o' inside => by rw [List.mem_singleton.mp inside]; exact present) matched madeNodup madeFresh madeLen
  have labels := (reactionFiring_labels P.similarity P.former x site g₀ h admitted.1).2
  obtain ⟨u, inMake, atMake⟩ := List.mem_map.mp made'
  have inMap := (congrArg (fun l => P.former.obs (instantiate h u) ∈ l) labels).mpr
    (List.mem_map.mpr ⟨u, inMake, rfl⟩)
  obtain ⟨o', inMade, labelAt⟩ := List.mem_map.mp inMap
  refine ⟨_, ⟨firingGrounding P.former x g₀ h,
    reactionFiring_solves P.similarity P.former x site known h made matched, o',
    Finset.mem_union_right _ (List.mem_toFinset.mpr inMade), v', inR', ?_⟩,
    (soupTarget_step P).mpr ⟨_, admitted, rfl⟩⟩
  exact (congrArg (fun z => P.similarity.similar z (P.former.obs v'))
    (labelAt.trans (congrArg P.former.obs atMake))).mpr (P.similarity.equivalence.refl _)

/-- **From the initial state of a term of a recurrent set, the program has a run that does not end.** -/
theorem Presentation.diverges_of_recurrent (P : Presentation S) (R : Set (ClosedTerm S P.former.proc))
    (recurs : ∀ v ∈ R, ∃ (x : Reaction S P.former.proc) (h : Grounding S x.frame)
      (w : ClosedTerm S P.former.proc), P.former.reactionRule x ∈ compile P ∧
        x.take.map (instantiate h) = [w] ∧ P.Similar w v ∧ ∃ v' ∈ R, v' ∈ x.make.map (instantiate h))
    {v : ClosedTerm S P.former.proc} (inside : v ∈ R) :
    ¬ Acc (fun next state => (soupTarget P).Step state next) (initialState P.former v) := by
  intro accessible
  refine not_acc_of_closed (P.HoldsOneOf R) (P.recurrent_step R recurs) _ accessible
    ⟨generator (noUnknowns S), (fun _ absent => nomatch absent), 0, Finset.mem_singleton_self 0, v, inside, ?_⟩
  have same : instantiateObservation (generator (noUnknowns S)) (P.former.obs v) = P.former.obs v :=
    instantiateObservation_closed _ _
  show P.similarity.similar (instantiateObservation (generator (noUnknowns S)) (P.former.obs v)) (P.former.obs v)
  rw [same]
  exact P.similarity.equivalence.refl _

/-! ## A sort with no closed term -/

/-- **Without a closed term of some sort, the program has no run that ends from a state with an occurrence**:
every store is solvable, so heating fires at any occurrence, whatever its label. -/
theorem Presentation.diverges_of_empty_sort (P : Presentation S) {e : S.Srt} (empty : IsEmpty (ClosedTerm S e))
    {s : SoupState S} (occupied : s.present.Nonempty) :
    ¬ Acc (fun next state => (soupTarget P).Step state next) s := by
  intro accessible
  refine not_acc_of_closed (fun s : SoupState S => s.present.Nonempty) ?_ s accessible occupied
  rintro s ⟨o, present⟩
  obtain ⟨made, madeLen, madeNodup, madeFresh⟩ := exists_fresh s.present P.former.heat.make.length
  have admitted : (reactionFiring P.former s P.former.heat P.heatSite [o] made).Admits
      (knowledgeOf P.similarity) s :=
    canonical_admits P.similarity (s := s) (P.former.reactionRule P.former.heat) P.heatSite ⟨[o], [], made⟩
      rfl rfl rfl (List.nodup_singleton o) madeNodup rfl rfl (by simpa using madeLen.symm)
      (fun o' inside => by rw [List.mem_singleton.mp inside]; exact present) madeFresh
      (P.similarity.solvable_of_empty_sort empty _)
  have some : 0 < made.length := by
    rw [madeLen]
    exact Nat.zero_lt_two
  obtain ⟨o', inMade⟩ := List.exists_mem_of_length_pos some
  exact ⟨_, ⟨o', Finset.mem_union_right _ (List.mem_toFinset.mpr inMade)⟩,
    (soupTarget_step P).mpr ⟨_, admitted, rfl⟩⟩

/-- **`inhabited` cannot be dropped**: over a signature with a sort that has no closed term, no weak correspondence
relates a source state from which every run ends to a state with an occurrence. -/
theorem Presentation.not_related_of_empty_sort (P : Presentation S) {e : S.Srt}
    (empty : IsEmpty (ClosedTerm S e)) (C : WeakCorrespondence (soupSource P) (soupTarget P))
    {a : (soupSource P).Term} {t : SoupState S}
    (terminates : Acc (fun after before => (soupSource P).Step before after) a)
    (occupied : t.present.Nonempty) : ¬ C.related a t :=
  fun related => P.diverges_of_empty_sort empty occupied (C.acc_of_acc terminates related)

/-! ## Members by their head -/

/-- A closed term headed by a former other than the bag and the unit is a member. -/
theorem BagFormer.isMember_of_head (B : BagFormer S) {o : S.Op B.proc}
    {args : Args (signature S (noUnknowns S)) (S.arity o) []} (notBag : o ≠ B.bag) (notUnit : o ≠ B.unit) :
    B.IsMember (Term.op (S := signature S (noUnknowns S)) (Sum.inl o) args) := by
  refine ⟨fun same => ?_, fun same => ?_, fun p l same => ?_⟩
  · unfold BagFormer.unitT at same
    exact notUnit (Sum.inl.inj (Term.op.inj same).1)
  · unfold BagFormer.bagT at same
    exact notBag (Sum.inl.inj (Term.op.inj same).1)
  · unfold BagFormer.bagT at same
    exact notBag (Sum.inl.inj (Term.op.inj same).1)

/-! ## The similarity that identifies two observations -/

/-- The similarity that identifies two observations and no others. -/
def identifying (a b : Observation S (noUnknowns S)) : Similarity S where
  similar o o' := o = o' ∨ (o = a ∧ o' = b) ∨ (o = b ∧ o' = a)
  equivalence :=
    { refl := fun _ => .inl rfl
      symm := by
        rintro x y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact .inl rfl
        · exact .inr (.inr ⟨rfl, rfl⟩)
        · exact .inr (.inl ⟨rfl, rfl⟩)
      trans := by
        rintro x y z (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) second
        · exact second
        · rcases second with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact .inr (.inl ⟨rfl, rfl⟩)
          · exact .inr (.inl ⟨rfl, rfl⟩)
          · exact .inl rfl
        · rcases second with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact .inr (.inr ⟨rfl, rfl⟩)
          · exact .inl rfl
          · exact .inr (.inr ⟨rfl, rfl⟩) }

/-- Under the similarity that identifies two terms, two terms are similar when they are equal or are the two. -/
theorem similar_identifying_iff (B : BagFormer S) (a b : ClosedTerm S B.proc)
    (reactions : List (Reaction S B.proc)) {u v : ClosedTerm S B.proc} :
    (Presentation.mk B reactions (identifying (B.obs a) (B.obs b))).Similar u v ↔
      u = v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  constructor
  · rintro (same | ⟨left, right⟩ | ⟨left, right⟩)
    · exact .inl (B.obs_injective same)
    · exact .inr (.inl ⟨B.obs_injective left, B.obs_injective right⟩)
    · exact .inr (.inr ⟨B.obs_injective left, B.obs_injective right⟩)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .inl rfl
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr ⟨rfl, rfl⟩)

/-! ## The witnesses -/

namespace Witness

/-- The sorts of the witnesses: the soup and its member lists. -/
inductive Srt where
  | proc
  | list
  deriving DecidableEq

/-- The formers of the witnesses: the bag and the unit, two constants `c` and `e`, a unary former `f`; the empty
list, a member before a list, and a list constant `k`. -/
inductive Op : Srt → Type where
  | bag : Op .proc
  | unit : Op .proc
  | c : Op .proc
  | e : Op .proc
  | f : Op .proc
  | nil : Op .list
  | cons : Op .list
  | k : Op .list

/-- The signature of the witnesses. -/
abbrev sig : Signature where
  Srt := Srt
  Op := Op
  arity := fun {s} o => match s, o with
    | _, .bag => [([], .list)]
    | _, .unit => []
    | _, .c => []
    | _, .e => []
    | _, .f => [([], .proc)]
    | _, .nil => []
    | _, .cons => [([], .proc), ([], .list)]
    | _, .k => []

/-- The bag former of the witnesses. -/
abbrev former : BagFormer sig where
  proc := Srt.proc
  list := Srt.list
  bag := Op.bag
  nil := Op.nil
  cons := Op.cons
  unit := Op.unit
  bag_arity := rfl
  nil_arity := rfl
  cons_arity := rfl
  unit_arity := rfl

/-- Every sort of the witnesses has a closed term. -/
theorem inhabited : ∀ s : sig.Srt, Nonempty (ClosedTerm sig s)
  | .proc => ⟨former.unitT⟩
  | .list => ⟨former.nilT⟩

section Terms

variable {V W : Type} {D : V → MetaArity sig} {D' : W → MetaArity sig} {Γ : Ctx sig}

/-- The constant `c`. -/
def cT : Term (signature sig D) Γ former.proc := .op (.inl Op.c) .nil

/-- The constant `e`. -/
def eT : Term (signature sig D) Γ former.proc := .op (.inl Op.e) .nil

/-- `f t`. -/
def fT (t : Term (signature sig D) Γ former.proc) : Term (signature sig D) Γ former.proc :=
  .op (.inl Op.f) (.cons t .nil)

/-- The list constant `k`. -/
def kT : Term (signature sig D) Γ former.list := .op (.inl Op.k) .nil

theorem instantiate_cT (h : Assignment D D') :
    instantiate h (cT : Term (signature sig D) Γ former.proc) = cT := rfl

theorem instantiate_fT (h : Assignment D D') (t : Term (signature sig D) Γ former.proc) :
    instantiate h (fT t) = fT (instantiate h t) := rfl

theorem fT_injective {t t' : Term (signature sig D) Γ former.proc} (same : fT t = fT t') : t = t' := by
  unfold fT at same
  exact (Args.cons.inj (eq_of_heq (Term.op.inj same).2)).1

theorem cT_ne_fT (t : Term (signature sig D) Γ former.proc) : cT ≠ fT t := by
  intro same
  unfold cT fT at same
  cases Sum.inl.inj (Term.op.inj same).1

theorem cT_ne_eT : (cT : Term (signature sig D) Γ former.proc) ≠ eT := by
  intro same
  unfold cT eT at same
  cases Sum.inl.inj (Term.op.inj same).1

theorem termSize_fT (t : Term (signature sig D) Γ former.proc) : termSize (fT t) = termSize t + 1 := by
  unfold fT
  rw [termSize]
  rfl

end Terms

theorem cT_isMember : former.IsMember (cT : ClosedTerm sig former.proc) :=
  former.isMember_of_head (o := Op.c) (by intro h; cases h) (by intro h; cases h)

theorem fT_isMember (v : ClosedTerm sig former.proc) : former.IsMember (fT v) :=
  former.isMember_of_head (o := Op.f) (by intro h; cases h) (by intro h; cases h)

theorem bagK_isMember : former.IsMember (former.bagT (kT : ClosedTerm sig former.list)) := by
  refine ⟨fun same => former.unitT_ne_bagT _ same.symm, fun same => ?_, fun p l same => ?_⟩
  · have inner := former.bagT_injective same
    unfold kT BagFormer.nilT at inner
    cases Sum.inl.inj (Term.op.inj inner).1
  · have inner := former.bagT_injective same
    unfold kT BagFormer.consT at inner
    cases Sum.inl.inj (Term.op.inj inner).1

/-- The syntactic similarity is syntactic. -/
theorem syntactic_syntactic : (syntactic sig).Syntactic := fun _ _ same => same

/-! ### `takes_members`: a reaction that takes the unit -/

/-- The reaction that takes the unit and makes the unit. -/
abbrev unitLoop : Reaction sig former.proc := ⟨groundFrame sig, [former.unitT], [former.unitT], fun e => nomatch e⟩

/-- **A presentation with a reaction that takes the unit**, with the syntactic similarity. -/
abbrev takesUnit : Presentation sig := ⟨former, [unitLoop], syntactic sig⟩

/-- It violates `takes_members`. -/
theorem takesUnit_violates : ¬ ∀ x ∈ takesUnit.reactions, ∀ (h : Grounding sig x.frame), ∀ t ∈ x.take,
    takesUnit.former.IsMember (instantiate h t) := fun members =>
  (members unitLoop (List.mem_singleton_self _) (generator (noUnknowns sig)) former.unitT
    (List.mem_singleton_self _)).1 (former.instantiate_unitT _)

/-- It meets the other conditions of the class. -/
theorem takesUnit_others : (∀ s : sig.Srt, Nonempty (ClosedTerm sig s)) ∧ takesUnit.RespectsBag ∧
    ∀ x ∈ takesUnit.reactions, takesUnit.Determines x := by
  refine ⟨inhabited, takesUnit.respectsBag_of_syntactic syntactic_syntactic, fun x member => ?_⟩
  obtain rfl := List.mem_singleton.mp member
  exact takesUnit.determines_of_rigid syntactic_syntactic unitLoop fun _ _ i => Empty.elim i

/-- Every source run from the unit ends: it has no step. -/
theorem takesUnit_terminates :
    Acc (fun after before => (soupSource takesUnit).Step before after) (takesUnit.stateOf former.unitT) :=
  takesUnit.terminal_of_soup_zero _ takesUnit.soup_unitT fun r member => by
    obtain rfl := List.mem_singleton.mp member
    exact List.cons_ne_nil _ _

/-- The program has a run from the unit that does not end. -/
theorem takesUnit_diverges :
    ¬ Acc (fun next state => (soupTarget takesUnit).Step state next) (initialState former former.unitT) :=
  takesUnit.diverges_of_recurrent {v | v = former.unitT} (by
    rintro v rfl
    exact ⟨unitLoop, generator (noUnknowns sig), former.unitT, takesUnit.reaction_mem (List.mem_singleton_self _),
      congrArg (fun t => [t]) (former.instantiate_unitT _), takesUnit.similar_refl _, former.unitT, rfl,
      (congrArg (fun t => former.unitT ∈ [t]) (former.instantiate_unitT (generator (noUnknowns sig)))).mpr
        (List.mem_singleton_self _)⟩) rfl

/-- **`takes_members` cannot be dropped**: no weak correspondence hosts the unit at its initial state. -/
theorem takesUnit_not_hosted (C : WeakCorrespondence (soupSource takesUnit) (soupTarget takesUnit)) :
    ¬ C.related (takesUnit.stateOf former.unitT) (initialState former former.unitT) :=
  takesUnit.not_hosted_of_diverges takesUnit_terminates takesUnit_diverges C

/-! ### `takes_members`: a reaction that takes the empty bag -/

/-- The empty bag is the empty bag in every instance. -/
theorem instantiate_emptyBag {V W : Type} {D : V → MetaArity sig} {D' : W → MetaArity sig} (h : Assignment D D') :
    instantiate h (former.bagT former.nilT : Term (signature sig D) [] former.proc) = former.bagT former.nilT := by
  rw [BagFormer.instantiate_bagT, BagFormer.instantiate_nilT]

/-- The reaction that takes the empty bag and makes the empty bag. -/
abbrev emptyBagLoop : Reaction sig former.proc :=
  ⟨groundFrame sig, [former.bagT former.nilT], [former.bagT former.nilT], fun e => nomatch e⟩

/-- **A presentation with a reaction that takes the empty bag**, with the syntactic similarity. -/
abbrev takesEmptyBag : Presentation sig := ⟨former, [emptyBagLoop], syntactic sig⟩

/-- It violates `takes_members`. -/
theorem takesEmptyBag_violates : ¬ ∀ x ∈ takesEmptyBag.reactions, ∀ (h : Grounding sig x.frame), ∀ t ∈ x.take,
    takesEmptyBag.former.IsMember (instantiate h t) := fun members =>
  (members emptyBagLoop (List.mem_singleton_self _) (generator (noUnknowns sig)) (former.bagT former.nilT)
    (List.mem_singleton_self _)).2.1 (instantiate_emptyBag _)

/-- It meets the other conditions of the class. -/
theorem takesEmptyBag_others : (∀ s : sig.Srt, Nonempty (ClosedTerm sig s)) ∧ takesEmptyBag.RespectsBag ∧
    ∀ x ∈ takesEmptyBag.reactions, takesEmptyBag.Determines x := by
  refine ⟨inhabited, takesEmptyBag.respectsBag_of_syntactic syntactic_syntactic, fun x member => ?_⟩
  obtain rfl := List.mem_singleton.mp member
  exact takesEmptyBag.determines_of_rigid syntactic_syntactic emptyBagLoop fun _ _ i => Empty.elim i

/-- Every source run from the empty bag ends: it has no step. -/
theorem takesEmptyBag_terminates :
    Acc (fun after before => (soupSource takesEmptyBag).Step before after)
      (takesEmptyBag.stateOf (former.bagT former.nilT)) :=
  takesEmptyBag.terminal_of_soup_zero _ takesEmptyBag.soup_bagT_nilT fun r member => by
    obtain rfl := List.mem_singleton.mp member
    exact List.cons_ne_nil _ _

/-- The program has a run from the empty bag that does not end: the rule of the reaction fires at the unheated
bag. -/
theorem takesEmptyBag_diverges :
    ¬ Acc (fun next state => (soupTarget takesEmptyBag).Step state next)
      (initialState former (former.bagT former.nilT)) :=
  takesEmptyBag.diverges_of_recurrent {v | v = former.bagT former.nilT} (by
    rintro v rfl
    exact ⟨emptyBagLoop, generator (noUnknowns sig), former.bagT former.nilT,
      takesEmptyBag.reaction_mem (List.mem_singleton_self _),
      congrArg (fun t => [t]) (instantiate_emptyBag _), takesEmptyBag.similar_refl _, former.bagT former.nilT, rfl,
      (congrArg (fun t => former.bagT former.nilT ∈ [t]) (instantiate_emptyBag (generator (noUnknowns sig)))).mpr
        (List.mem_singleton_self _)⟩) rfl

/-- **A taken bag is not hosted either**: no weak correspondence hosts the empty bag at its initial state. -/
theorem takesEmptyBag_not_hosted (C : WeakCorrespondence (soupSource takesEmptyBag) (soupTarget takesEmptyBag)) :
    ¬ C.related (takesEmptyBag.stateOf (former.bagT former.nilT)) (initialState former (former.bagT former.nilT)) :=
  takesEmptyBag.not_hosted_of_diverges takesEmptyBag_terminates takesEmptyBag_diverges C

/-! ### `members_alike`: the unit identified with a bag of two members -/

/-- The reaction that takes `c` and makes `c`. -/
abbrev loopC : Reaction sig former.proc := ⟨groundFrame sig, [cT], [cT], fun e => nomatch e⟩

/-- **A presentation whose similarity identifies the unit with the bag of `c` and the bag of `k`.** -/
abbrev membersUnlike : Presentation sig :=
  ⟨former, [loopC], identifying (former.obs former.unitT) (former.obs (former.bagT (former.consT cT kT)))⟩

/-- It violates `members_alike`: the two similar terms have different soups. -/
theorem membersUnlike_violates :
    membersUnlike.Similar former.unitT (former.bagT (former.consT cT kT)) ∧
      membersUnlike.soup former.unitT ≠ membersUnlike.soup (former.bagT (former.consT cT kT)) := by
  refine ⟨.inr (.inl ⟨rfl, rfl⟩), fun same => ?_⟩
  have card := congrArg Multiset.card same
  rw [membersUnlike.soup_unitT, membersUnlike.soup_bagT_consT, membersUnlike.soup_of_isMember cT_isMember,
    Multiset.card_zero, Multiset.card_add, Multiset.card_singleton] at card
  omega

/-- It keeps `weight_alike`. -/
theorem membersUnlike_weight_alike {u v : ClosedTerm sig former.proc} (similar : membersUnlike.Similar u v) :
    former.weight u = former.weight v := by
  have both : former.weight (former.bagT (former.consT (cT : ClosedTerm sig former.proc) kT)) =
      former.weight (former.unitT : ClosedTerm sig former.proc) := by
    have whole := former.weight_bagT_consT (cT : ClosedTerm sig former.proc) kT
    have first := cT_isMember.weight_eq
    have second := bagK_isMember.weight_eq
    have unit := former.weight_unitT
    omega
  rcases (similar_identifying_iff former _ _ _).mp similar with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact both.symm
  · exact both

/-- Every source run from the unit ends: it has no step. -/
theorem membersUnlike_terminates :
    Acc (fun after before => (soupSource membersUnlike).Step before after)
      (membersUnlike.stateOf former.unitT) :=
  membersUnlike.terminal_of_soup_zero _ membersUnlike.soup_unitT fun r member => by
    obtain rfl := List.mem_singleton.mp member
    exact List.cons_ne_nil _ _

/-- The program has a run from the unit that does not end: heating reads the unit as the bag, and `c` reacts for
ever. -/
theorem membersUnlike_diverges :
    ¬ Acc (fun next state => (soupTarget membersUnlike).Step state next) (initialState former former.unitT) :=
  membersUnlike.diverges_of_recurrent {v | v = former.unitT ∨ v = cT} (by
    rintro v (rfl | rfl)
    · exact ⟨former.heat, former.heatGrounding cT kT, former.bagT (former.consT cT kT), membersUnlike.heat_mem,
        congrArg (fun t => [t]) (former.instantiate_heatTake (former.heatGrounding cT kT)),
        .inr (.inr ⟨rfl, rfl⟩), cT, .inr rfl,
        (congrArg (fun l => (cT : ClosedTerm sig former.proc) ∈ l)
          (former.instantiate_heat_make (former.heatGrounding cT kT))).mpr List.mem_cons_self⟩
    · exact ⟨loopC, generator (noUnknowns sig), cT, membersUnlike.reaction_mem (List.mem_singleton_self _), rfl,
        membersUnlike.similar_refl _, cT, .inr rfl, List.mem_singleton_self _⟩) (.inl rfl)

/-- **`members_alike` cannot be dropped**: no weak correspondence hosts the unit at its initial state. -/
theorem membersUnlike_not_hosted
    (C : WeakCorrespondence (soupSource membersUnlike) (soupTarget membersUnlike)) :
    ¬ C.related (membersUnlike.stateOf former.unitT) (initialState former former.unitT) :=
  membersUnlike.not_hosted_of_diverges membersUnlike_terminates membersUnlike_diverges C

/-! ### `weight_alike`: a member identified with its bag -/

/-- **A presentation with no reaction whose similarity identifies `c` with the bag of `c`.** -/
abbrev weightUnlike : Presentation sig :=
  ⟨former, [], identifying (former.obs cT) (former.obs (former.bagT (former.consT cT former.nilT)))⟩

/-- It violates `weight_alike`: the two similar terms have different weights. -/
theorem weightUnlike_violates :
    weightUnlike.Similar cT (former.bagT (former.consT cT former.nilT)) ∧
      former.weight (cT : ClosedTerm sig former.proc) ≠
        former.weight (former.bagT (former.consT (cT : ClosedTerm sig former.proc) former.nilT)) := by
  refine ⟨.inr (.inl ⟨rfl, rfl⟩), ?_⟩
  have whole := former.weight_bagT_consT (cT : ClosedTerm sig former.proc) former.nilT
  have first := cT_isMember.weight_eq
  omega

/-- It keeps `members_alike`. -/
theorem weightUnlike_members_alike {u v : ClosedTerm sig former.proc} (similar : weightUnlike.Similar u v) :
    weightUnlike.soup u = weightUnlike.soup v := by
  have both : weightUnlike.soup (former.bagT (former.consT cT former.nilT)) = weightUnlike.soup cT := by
    rw [weightUnlike.soup_bagT_consT, weightUnlike.soup_bagT_nilT, add_zero]
  rcases (similar_identifying_iff former _ _ _).mp similar with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact both.symm
  · exact both

/-- Every source run from `c` ends: there is no reaction. -/
theorem weightUnlike_terminates :
    Acc (fun after before => (soupSource weightUnlike).Step before after) (weightUnlike.stateOf cT) :=
  weightUnlike.terminal_of_untaken _ fun _ member => absurd member List.not_mem_nil

/-- The program has a run from `c` that does not end: heating reads `c` as its bag, and makes `c` again. -/
theorem weightUnlike_diverges :
    ¬ Acc (fun next state => (soupTarget weightUnlike).Step state next) (initialState former cT) :=
  weightUnlike.diverges_of_recurrent {v | v = cT} (by
    rintro v rfl
    exact ⟨former.heat, former.heatGrounding cT former.nilT, former.bagT (former.consT cT former.nilT),
      weightUnlike.heat_mem,
      congrArg (fun t => [t]) (former.instantiate_heatTake (former.heatGrounding cT former.nilT)),
      .inr (.inr ⟨rfl, rfl⟩), cT, rfl,
      (congrArg (fun l => (cT : ClosedTerm sig former.proc) ∈ l)
        (former.instantiate_heat_make (former.heatGrounding cT former.nilT))).mpr List.mem_cons_self⟩) rfl

/-- **`weight_alike` cannot be dropped**: no weak correspondence hosts `c` at its initial state. -/
theorem weightUnlike_not_hosted (C : WeakCorrespondence (soupSource weightUnlike) (soupTarget weightUnlike)) :
    ¬ C.related (weightUnlike.stateOf cT) (initialState former cT) :=
  weightUnlike.not_hosted_of_diverges weightUnlike_terminates weightUnlike_diverges C

/-! ### `determined`: a reaction that makes an unknown it does not take -/

/-- The frame with one unknown, a closed term of the soup sort. -/
abbrev oneProc : Frame sig := ⟨Unit, fun _ => ([], former.proc)⟩

/-- The grounding of the one unknown by a closed term. -/
abbrev oneGrounding (v : ClosedTerm sig former.proc) : Grounding sig oneProc := fun _ => v

/-- The unknown, as a term. -/
abbrev unknownT : Term (signature sig oneProc.arity) [] former.proc := generator oneProc.arity ()

theorem instantiate_unknownT (h : Grounding sig oneProc) :
    (instantiate h unknownT : ClosedTerm sig former.proc) = h () :=
  instantiate_generator h ()

/-- Take `c`, make `f x`: the unknown `x` stands in no taken member. -/
abbrev spawn : Reaction sig former.proc := ⟨oneProc, [cT], [fT unknownT], fun _ => "x"⟩

/-- Take `f (f y)`, make `f y`. -/
abbrev shrink : Reaction sig former.proc := ⟨oneProc, [fT (fT unknownT)], [fT unknownT], fun _ => "y"⟩

/-- **A presentation with a reaction that makes an unknown it does not take**, with the syntactic similarity. -/
abbrev makesUnknown : Presentation sig := ⟨former, [spawn, shrink], syntactic sig⟩

/-- It violates `determined`: two instances of `spawn` take the same and make differently. -/
theorem makesUnknown_violates : ¬ makesUnknown.Determines spawn := by
  intro determined
  have similar := determined (oneGrounding cT) (oneGrounding eT)
    (fun t inside => by
      rw [List.mem_singleton.mp inside]
      exact makesUnknown.similar_refl _)
    (fT unknownT) (List.mem_singleton_self _)
  have same := makesUnknown.similar_eq syntactic_syntactic similar
  have left : instantiate (oneGrounding cT) (fT unknownT) = fT cT :=
    congrArg fT (instantiate_unknownT (oneGrounding cT))
  have right : instantiate (oneGrounding eT) (fT unknownT) = fT eT :=
    congrArg fT (instantiate_unknownT (oneGrounding eT))
  exact cT_ne_eT (fT_injective (left.symm.trans (same.trans right)))

/-- It meets the other conditions of the class. -/
theorem makesUnknown_others : (∀ s : sig.Srt, Nonempty (ClosedTerm sig s)) ∧ makesUnknown.RespectsBag ∧
    ∀ x ∈ makesUnknown.reactions, ∀ (h : Grounding sig x.frame), ∀ t ∈ x.take,
      makesUnknown.former.IsMember (instantiate h t) := by
  refine ⟨inhabited, makesUnknown.respectsBag_of_syntactic syntactic_syntactic, fun x member h t inside => ?_⟩
  rcases List.mem_cons.mp member with rfl | member
  · obtain rfl := List.mem_singleton.mp inside
    have headed : former.Headed (cT : Term (signature sig oneProc.arity) [] former.proc) :=
      ⟨Op.c, .nil, rfl, (by intro same; cases same), (by intro same; cases same)⟩
    exact headed.isMember h
  · obtain rfl := List.mem_singleton.mp member
    obtain rfl := List.mem_singleton.mp inside
    have headed : former.Headed (fT (fT unknownT) : Term (signature sig oneProc.arity) [] former.proc) :=
      ⟨Op.f, .cons (fT unknownT) .nil, rfl, (by intro same; cases same), (by intro same; cases same)⟩
    exact headed.isMember h

/-- The soup made by an instance of a reaction that makes `f` of the unknown. -/
theorem makesUnknown_madeSoup (take : List (Term (signature sig oneProc.arity) [] former.proc))
    (spelling : Unit → String) (h : Grounding sig oneProc) :
    makesUnknown.madeSoup ⟨oneProc, take, [fT unknownT], spelling⟩ h = makesUnknown.soup (fT (h ())) := by
  have value : instantiate h (fT unknownT) = fT (h ()) := congrArg fT (instantiate_unknownT h)
  show [makesUnknown.soup (instantiate h (fT unknownT))].sum = _
  rw [List.sum_singleton, value]

/-- **The steps of the source from a member**: from `c` to `f v` for any `v`, and from `f (f v)` to `f v`. -/
theorem makesUnknown_step {m : ClosedTerm sig former.proc} (isMember : former.IsMember m)
    {b : (soupSource makesUnknown).Term} (step : (soupSource makesUnknown).Step (makesUnknown.stateOf m) b) :
    (m = cT ∧ ∃ v, b = makesUnknown.stateOf (fT v)) ∨ ∃ v, m = fT (fT v) ∧ b = makesUnknown.stateOf (fT v) := by
  obtain ⟨r, member, h, rest, w, taken, made, rfl⟩ := makesUnknown.step_from step
  rw [makesUnknown.soup_of_isMember isMember] at taken
  rcases List.mem_cons.mp member with rfl | member
  · obtain ⟨same, rfl⟩ := singleton_eq_coe_add taken
    have here : (cT : ClosedTerm sig former.proc) = m :=
      makesUnknown.similar_eq syntactic_syntactic (makesUnknown.classOf_eq_iff.mp same)
    refine .inl ⟨here.symm, h (), (makesUnknown.stateOf_eq_iff).mpr ?_⟩
    rw [made, makesUnknown_madeSoup, add_zero]
  · obtain rfl := List.mem_singleton.mp member
    obtain ⟨same, rfl⟩ := singleton_eq_coe_add taken
    have value : instantiate h (fT (fT unknownT)) = fT (fT (h ())) :=
      congrArg (fun t => fT (fT t)) (instantiate_unknownT h)
    have here : fT (fT (h ())) = m :=
      value.symm.trans (makesUnknown.similar_eq syntactic_syntactic (makesUnknown.classOf_eq_iff.mp same))
    refine .inr ⟨h (), here.symm, (makesUnknown.stateOf_eq_iff).mpr ?_⟩
    rw [made, makesUnknown_madeSoup, add_zero]

/-- Every source run from `f v` ends. -/
theorem makesUnknown_acc_fT : ∀ (n : ℕ) (v : ClosedTerm sig former.proc), termSize v < n →
    Acc (fun after before => (soupSource makesUnknown).Step before after) (makesUnknown.stateOf (fT v))
  | 0, _, small => absurd small (Nat.not_lt_zero _)
  | n + 1, v, small => Acc.intro _ fun b step => by
      rcases makesUnknown_step (fT_isMember v) step with ⟨impossible, -⟩ | ⟨v', same, rfl⟩
      · exact absurd impossible.symm (cT_ne_fT v)
      · obtain rfl := fT_injective same
        rw [termSize_fT] at small
        exact makesUnknown_acc_fT n v' (by omega)

/-- **Every source run from `c` ends.** -/
theorem makesUnknown_terminates :
    Acc (fun after before => (soupSource makesUnknown).Step before after) (makesUnknown.stateOf cT) :=
  Acc.intro _ fun b step => by
    rcases makesUnknown_step cT_isMember step with ⟨-, v, rfl⟩ | ⟨v, same, -⟩
    · exact makesUnknown_acc_fT _ v (Nat.lt_succ_self _)
    · exact absurd same (cT_ne_fT _)

/-- **An undecided occurrence**: for every closed term `v`, some solution of the knowledge labels the occurrence
`f v`. -/
def Undecided (s : SoupState sig) : Prop :=
  ∃ o ∈ s.present, ∀ v : ClosedTerm sig former.proc, ∃ g₀ : Grounding sig s.frame,
    (syntactic sig).Solves g₀ s.knowledge ∧ instantiateObservation g₀ (s.label o) = former.obs (fT v)

/-- A rule that takes one member and makes one, firing at an occurrence that every `f v` reads as an instance that
makes `f v`, leaves an undecided occurrence. -/
theorem undecided_of_fires {s : SoupState sig} (x : Reaction sig former.proc)
    (member : former.reactionRule x ∈ compile makesUnknown) {o : ℕ} (present : o ∈ s.present)
    (t u : Term (signature sig x.frame.arity) [] former.proc) (takeEq : x.take = [t]) (makeEq : x.make = [u])
    (every : ∀ v : ClosedTerm sig former.proc, ∃ (g₀ : Grounding sig s.frame) (h : Grounding sig x.frame),
      (syntactic sig).Solves g₀ s.knowledge ∧
        former.obs (instantiate h t) = instantiateObservation g₀ (s.label o) ∧ instantiate h u = fT v) :
    ∃ s', Undecided s' ∧ (soupTarget makesUnknown).Step s s' := by
  obtain ⟨made, madeLen, madeNodup, madeFresh⟩ := exists_fresh s.present x.make.length
  obtain ⟨o', rfl⟩ : ∃ o', made = [o'] := List.length_eq_one_iff.mp (by rw [madeLen, makeEq]; rfl)
  have matched : ∀ (g₀ : Grounding sig s.frame) (h : Grounding sig x.frame),
      former.obs (instantiate h t) = instantiateObservation g₀ (s.label o) →
        List.Forall₂ (fun t o => (syntactic sig).similar (former.obs (instantiate h t))
          (instantiateObservation g₀ (s.label o))) x.take [o] := by
    intro g₀ h same
    rw [takeEq]
    exact List.Forall₂.cons same List.Forall₂.nil
  obtain ⟨g₁, h₁, known₁, same₁, -⟩ := every cT
  obtain ⟨i, atSite⟩ := member
  let site : (compile makesUnknown).Occurrences (former.reactionRule x) := ⟨i, atSite⟩
  have admitted := reactionFiring_admits (syntactic sig) former x site known₁ h₁ (List.nodup_singleton o)
    (fun o'' inside => by rw [List.mem_singleton.mp inside]; exact present) (matched g₁ h₁ same₁) madeNodup
    madeFresh madeLen
  refine ⟨_, ⟨o', Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_singleton_self o')), fun v => ?_⟩,
    (soupTarget_step makesUnknown).mpr ⟨_, admitted, rfl⟩⟩
  obtain ⟨g₀, h, known, same, value⟩ := every v
  have labels := (reactionFiring_labels (syntactic sig) former x site g₀ h admitted.1).2
  have inMap := (congrArg (fun l => former.obs (instantiate h u) ∈ l) labels).mpr
    (List.mem_map.mpr ⟨u, by rw [makeEq]; exact List.mem_singleton_self u, rfl⟩)
  obtain ⟨o'', inMade, labelAt⟩ := List.mem_map.mp inMap
  obtain rfl := List.mem_singleton.mp inMade
  exact ⟨firingGrounding former x g₀ h,
    reactionFiring_solves (syntactic sig) former x site known h [o''] (matched g₀ h same),
    labelAt.trans (congrArg former.obs value)⟩

/-- **The program has a run from `c` that does not end**: `spawn` leaves an undecided occurrence, and `shrink`
fires at an undecided occurrence and leaves one. -/
theorem makesUnknown_diverges :
    ¬ Acc (fun next state => (soupTarget makesUnknown).Step state next) (initialState former cT) := by
  intro accessible
  obtain ⟨s₁, undecided, step⟩ := undecided_of_fires (s := initialState former cT) spawn
    (makesUnknown.reaction_mem List.mem_cons_self) (Finset.mem_singleton_self 0) cT (fT unknownT) rfl rfl
    (fun v => ⟨generator (noUnknowns sig), oneGrounding v, (fun _ absent => nomatch absent),
      (instantiateObservation_closed (generator (noUnknowns sig)) (former.obs cT)).symm,
      congrArg fT (instantiate_unknownT (oneGrounding v))⟩)
  refine not_acc_of_closed Undecided ?_ s₁ (accessible.inv step) undecided
  rintro s ⟨o, present, every⟩
  exact undecided_of_fires shrink (makesUnknown.reaction_mem (List.mem_cons_of_mem _ List.mem_cons_self)) present
    (fT (fT unknownT)) (fT unknownT) rfl rfl (fun v => by
      obtain ⟨g₀, known, labelled⟩ := every (fT v)
      exact ⟨g₀, oneGrounding v, known,
        (congrArg former.obs (congrArg (fun t => fT (fT t)) (instantiate_unknownT (oneGrounding v)))).trans
          labelled.symm,
        congrArg fT (instantiate_unknownT (oneGrounding v))⟩)

/-- **`determined` cannot be dropped**: no weak correspondence hosts `c` at its initial state. -/
theorem makesUnknown_not_hosted (C : WeakCorrespondence (soupSource makesUnknown) (soupTarget makesUnknown)) :
    ¬ C.related (makesUnknown.stateOf cT) (initialState former cT) :=
  makesUnknown.not_hosted_of_diverges makesUnknown_terminates makesUnknown_diverges C

end Witness

#print axioms Presentation.diverges_of_recurrent
#print axioms Presentation.not_related_of_empty_sort
#print axioms Witness.takesUnit_others
#print axioms Witness.takesUnit_not_hosted
#print axioms Witness.takesEmptyBag_others
#print axioms Witness.takesEmptyBag_not_hosted
#print axioms Witness.membersUnlike_violates
#print axioms Witness.membersUnlike_weight_alike
#print axioms Witness.membersUnlike_not_hosted
#print axioms Witness.weightUnlike_violates
#print axioms Witness.weightUnlike_members_alike
#print axioms Witness.weightUnlike_not_hosted
#print axioms Witness.makesUnknown_violates
#print axioms Witness.makesUnknown_others
#print axioms Witness.makesUnknown_not_hosted

end Mettapedia.GSLT.Compilation.Hosting.Soup
