module

public import Mettapedia.Logic.SaturatedModels.SaturationReadout.RegularLayer
public import Mettapedia.Logic.LP.Matching
public import Mettapedia.Logic.SaturatedModels.SaturationReadout.Readings

/-!
# A receiver that says what it checked

The receiver fixes a contract before it sees evidence: the program, the scope (the least model, or all
Herbrand models of the program) and the query (a closed atom with a polarity, or a closed existence
question `∃ x̄, A₁ ∧ … ∧ Aₙ` with a polarity). Evidence is untrusted data:

* a derivation: clause indices, values of the clause variables, derivations of the conditions;
* a witness: values for the query variables and a derivation of each atom;
* an automaton with representatives: checked to be closed under the program, so its accepted atoms form
  a model containing the least model.

`receive` checks the evidence against the contract and returns a verdict. `receive_sound` proves that each
verdict means what it says for that contract. The same automaton gives `holds` for `¬ fire` when the scope
is the least model and only `independent` when the scope is all models (`Template` examples in
`ReceiverExamples`): absence from the least model is not entailment of the negation.

Supported and decided: closed atoms and conjunctive existence questions, both polarities, in the two
scopes. A positive answer needs a derivation; a negative one needs a closed automaton refuting the query;
anything else returns no claim, with the reason. Exactness of the automaton is not needed for these
verdicts; it is needed only to answer without evidence (`RegularLayer.decideLeast_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.SaturationReadout

open Mettapedia.Logic.LP
open Mettapedia.Logic.SaturatedModels.Regular

universe u v

variable {σ : LPSignature.{u, u, v, u}}
variable [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] [DecidableEq σ.relationSymbols]

/-! ## Equality of closed atoms -/

instance groundTermDecEq : DecidableEq (GroundTerm σ) := GroundTerm.decEq

instance groundAtomDecEq : DecidableEq (GroundAtom σ) := fun a b =>
  if h : a.symbol = b.symbol then by
    obtain ⟨s, as⟩ := a
    obtain ⟨t, bs⟩ := b
    simp only at h
    subst h
    exact decidable_of_iff (∀ i, as i = bs i) (by
      constructor
      · intro hi; exact congrArg (GroundAtom.mk s) (funext hi)
      · intro he; cases he; intro i; rfl)
  else isFalse (fun he => h (congrArg GroundAtom.symbol he))

/-! ## Derivations -/

/-- A derivation tree: a clause of the program by index, the values of its variables, and derivations of
its conditions in order. -/
inductive Deriv (σ : LPSignature.{u, u, v, u}) where
  | node (clause : ℕ) (values : Grounding σ) (kids : List (Deriv σ))

mutual
/-- Check that a derivation derives the atom. -/
def Deriv.check (prog : Program σ) : Deriv σ → GroundAtom σ → Bool
  | .node i g kids, a =>
    match prog[i]? with
    | none => false
    | some c => decide (g.groundAtom c.head = a) && Deriv.checkAll prog kids (c.body.map g.groundAtom)

/-- Check a list of derivations against a list of atoms. -/
def Deriv.checkAll (prog : Program σ) : List (Deriv σ) → List (GroundAtom σ) → Bool
  | [], [] => true
  | d :: ds, a :: as => Deriv.check prog d a && Deriv.checkAll prog ds as
  | _, _ => false
end

mutual
theorem Deriv.check_sound (prog : Program σ) :
    ∀ (d : Deriv σ) (a : GroundAtom σ), d.check prog a = true → a ∈ leastHerbrandModel (kbOf prog)
  | .node i g kids, a, h => by
    unfold Deriv.check at h
    split at h
    · cases h
    · rename_i c hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, hk⟩ := h
      have hmem : c ∈ prog := List.mem_of_getElem? hc
      exact leastHerbrandModel_clause _ c hmem g fun b hb =>
        Deriv.checkAll_sound prog kids _ hk _ (List.mem_map_of_mem hb)

theorem Deriv.checkAll_sound (prog : Program σ) :
    ∀ (ds : List (Deriv σ)) (as : List (GroundAtom σ)), Deriv.checkAll prog ds as = true →
      ∀ a ∈ as, a ∈ leastHerbrandModel (kbOf prog)
  | [], [], _, a, ha => by simp at ha
  | d :: ds, b :: bs, h, a, ha => by
    unfold Deriv.checkAll at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact Deriv.check_sound prog d _ h.1
    · exact Deriv.checkAll_sound prog ds bs h.2 a ha'
  | [], _ :: _, h, _, _ => by simp [Deriv.checkAll] at h
  | _ :: _, [], h, _, _ => by simp [Deriv.checkAll] at h
end

/-! ## Automata as untrusted evidence -/

/-- A closed automaton offered as evidence: states, transitions, acceptance, representatives. -/
structure AutEvidence (σ : LPSignature.{u, u, v, u}) where
  S : Type
  [fin : Fintype S]
  [deq : DecidableEq S]
  A : DTA σ S
  rep : S → Option (GroundTerm σ)

attribute [instance] AutEvidence.fin AutEvidence.deq

variable [Fintype σ.vars] [DecidableEq σ.vars]
variable [Fintype σ.constants] [Fintype σ.functionSymbols] [Inhabited (GroundTerm σ)]

/-- The checkable conditions on the representatives. -/
def AutEvidence.repsOK (e : AutEvidence σ) : Prop :=
  (∀ q, ∀ t ∈ e.rep q, e.A.evalGround t = q) ∧ (∀ c, (e.rep (e.A.constState c)).isSome) ∧
    (∀ f (qs : Fin (σ.functionArity f) → e.S), (∀ i, (e.rep (qs i)).isSome) → (e.rep (e.A.funState f qs)).isSome)

instance (e : AutEvidence σ) : Decidable e.repsOK := by
  unfold AutEvidence.repsOK
  infer_instance

def AutEvidence.reps (e : AutEvidence σ) (h : e.repsOK) : Reps e.A where
  rep := e.rep
  rep_state q t ht := h.1 q t ht
  const_closed := h.2.1
  fun_closed := h.2.2

instance (e : AutEvidence σ) (h : e.repsOK) (prog : Program σ) : Decidable (ClosedUnder e.A (e.reps h) prog) := by
  unfold ClosedUnder Reps.Inh AutEvidence.reps
  infer_instance

/-- Some represented assignment accepts all atoms. -/
def AutEvidence.satisfiable (e : AutEvidence σ) (body : List (Atom σ)) : Prop :=
  ∃ qρ : σ.vars → e.S, (∀ x, (e.rep (qρ x)).isSome) ∧ ∀ b ∈ body, acceptsAt e.A qρ b = true

instance (e : AutEvidence σ) (body : List (Atom σ)) : Decidable (e.satisfiable body) := by
  unfold AutEvidence.satisfiable
  infer_instance

/-! ## Contracts, queries and verdicts -/

/-- The scope of a contract. -/
inductive Scope where
  | least
  | herbrand
  deriving DecidableEq

/-- A query: a closed atom, or a conjunctive existence question `∃ x̄, b₁ ∧ … ∧ bₙ` over the variables. -/
inductive Query (σ : LPSignature.{u, u, v, u}) where
  | atom (a : GroundAtom σ)
  | ex (body : List (Atom σ))

/-- Truth of a query in an interpretation. -/
def Query.TrueIn : Query σ → Interpretation σ → Prop
  | .atom a, I => a ∈ I
  | .ex body, I => ∃ g : Grounding σ, ∀ b ∈ body, g.groundAtom b ∈ I

/-- A contract, fixed before evidence: program, scope, query and polarity. -/
structure Contract (σ : LPSignature.{u, u, v, u}) where
  prog : Program σ
  scope : Scope
  query : Query σ
  positive : Bool

/-- The query with its polarity. -/
def Contract.Holds (K : Contract σ) (I : Interpretation σ) : Prop :=
  if K.positive then K.query.TrueIn I else ¬ K.query.TrueIn I

/-- What a receiver may return. -/
inductive Verdict where
  | holds
  | fails
  | entailed
  | negEntailed
  | independent
  | none (why : NoClaim)
  deriving DecidableEq

/-- The meaning of a verdict for a contract. Verdicts of the other scope mean nothing true. -/
def Verdict.Meaning (K : Contract σ) : Verdict → Prop
  | .holds => K.scope = .least ∧ K.Holds (leastHerbrandModel (kbOf K.prog))
  | .fails => K.scope = .least ∧ ¬ K.Holds (leastHerbrandModel (kbOf K.prog))
  | .entailed => K.scope = .herbrand ∧ ∀ I, isModel (kbOf K.prog) I → K.Holds I
  | .negEntailed => K.scope = .herbrand ∧ ∀ I, isModel (kbOf K.prog) I → ¬ K.Holds I
  | .independent => K.scope = .herbrand ∧ (∃ I, isModel (kbOf K.prog) I ∧ K.Holds I) ∧
      (∃ I, isModel (kbOf K.prog) I ∧ ¬ K.Holds I)
  | .none _ => True

/-- Evidence. -/
inductive Evidence (σ : LPSignature.{u, u, v, u}) where
  | derivation (d : Deriv σ)
  | witness (g : Grounding σ) (ds : List (Deriv σ))
  | automaton (e : AutEvidence σ)

/-- The query is true in the least model: by a derivation of the atom, or a witness whose atoms are derived. -/
def provesTrue (K : Contract σ) : Evidence σ → Bool
  | .derivation d => match K.query with
    | .atom a => d.check K.prog a
    | .ex _ => false
  | .witness g ds => match K.query with
    | .atom _ => false
    | .ex body => Deriv.checkAll K.prog ds (body.map g.groundAtom)
  | .automaton _ => false

/-- The query is false in a closed automaton (hence in the least model). -/
def provesFalse (K : Contract σ) : Evidence σ → Bool
  | .automaton e =>
    if h : e.repsOK then
      decide (ClosedUnder e.A (e.reps h) K.prog) &&
        match K.query with
        | .atom a => !(decideLeast e.A a)
        | .ex body => !(decide (e.satisfiable body))
    else false
  | _ => false

/-- Evidence that passes its own checks: an automaton with checked representatives that is closed under the
program. A derivation or witness that does not prove the query is invalid for it. -/
def selfChecks (K : Contract σ) : Evidence σ → Bool
  | .automaton e => if h : e.repsOK then decide (ClosedUnder e.A (e.reps h) K.prog) else false
  | _ => false

/-- The receiver. -/
def receive (K : Contract σ) (ev : Evidence σ) : Verdict :=
  if provesTrue K ev then
    match K.scope, K.positive with
    | .least, true => .holds
    | .least, false => .fails
    | .herbrand, true => .entailed
    | .herbrand, false => .negEntailed
  else if provesFalse K ev then
    match K.scope, K.positive with
    | .least, true => .fails
    | .least, false => .holds
    | .herbrand, _ => .independent
  else if selfChecks K ev then .none .insufficient
  else .none .invalid

/-! ## Soundness -/

omit [Fintype σ.vars] [DecidableEq σ.vars] [Fintype σ.constants] [Fintype σ.functionSymbols]
  [Inhabited (GroundTerm σ)] in
theorem provesTrue_sound (K : Contract σ) (ev : Evidence σ) (h : provesTrue K ev = true) :
    K.query.TrueIn (leastHerbrandModel (kbOf K.prog)) := by
  cases ev with
  | derivation d =>
    cases hq : K.query with
    | atom a => simp only [provesTrue, hq] at h; exact Deriv.check_sound _ d a h
    | ex body => simp [provesTrue, hq] at h
  | witness g ds =>
    cases hq : K.query with
    | atom a => simp [provesTrue, hq] at h
    | ex body =>
      simp only [provesTrue, hq] at h
      exact ⟨g, fun b hb => Deriv.checkAll_sound _ ds _ h _ (List.mem_map_of_mem hb)⟩
  | automaton e => simp [provesTrue] at h

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] [DecidableEq σ.relationSymbols]
  [Fintype σ.vars] [DecidableEq σ.vars] [Fintype σ.constants] [Fintype σ.functionSymbols]
  [Inhabited (GroundTerm σ)] in
/-- Truth in the least model transfers to every model. -/
theorem trueIn_mono {q : Query σ} {I J : Interpretation σ} (hIJ : I ⊆ J) (h : q.TrueIn I) : q.TrueIn J := by
  cases q with
  | atom a => exact hIJ h
  | ex body =>
    obtain ⟨g, hg⟩ := h
    exact ⟨g, fun b hb => hIJ (hg b hb)⟩

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] [DecidableEq σ.relationSymbols]
  [Inhabited (GroundTerm σ)] in
/-- A refuting closed automaton: the query fails in a model containing the least model. -/
theorem provesFalse_sound (K : Contract σ) (ev : Evidence σ) (h : provesFalse K ev = true) :
    ∃ I, isModel (kbOf K.prog) I ∧ leastHerbrandModel (kbOf K.prog) ⊆ I ∧ ¬ K.query.TrueIn I := by
  cases ev with
  | derivation d => simp [provesFalse] at h
  | witness g ds => simp [provesFalse] at h
  | automaton e =>
    simp only [provesFalse] at h
    split at h
    · rename_i hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hc, hq⟩ := h
      refine ⟨e.A.interp, isModel_of_closed hc, least_subset_interp hc, ?_⟩
      cases hK : K.query with
      | atom a =>
        rw [hK] at hq
        simp only [Bool.not_eq_true'] at hq
        intro ha
        change decideLeast e.A a = true at ha
        rw [hq] at ha; cases ha
      | ex body =>
        rw [hK] at hq
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hq
        rintro ⟨g, hg⟩
        exact hq ⟨fun x => e.A.evalGround (g x), fun x => (e.reps hr).reached (g x),
          fun b hb => (groundAtom_mem_interp g b).mp (hg b hb)⟩
    · cases h

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] [DecidableEq σ.relationSymbols]
  [Fintype σ.vars] [DecidableEq σ.vars] [Fintype σ.constants] [Fintype σ.functionSymbols]
  [Inhabited (GroundTerm σ)] in
theorem Contract.holds_pos {K : Contract σ} {I : Interpretation σ} (h : K.positive = true) :
    K.Holds I ↔ K.query.TrueIn I := by
  simp [Contract.Holds, h]

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] [DecidableEq σ.relationSymbols]
  [Fintype σ.vars] [DecidableEq σ.vars] [Fintype σ.constants] [Fintype σ.functionSymbols]
  [Inhabited (GroundTerm σ)] in
theorem Contract.holds_neg {K : Contract σ} {I : Interpretation σ} (h : K.positive = false) :
    K.Holds I ↔ ¬ K.query.TrueIn I := by
  simp [Contract.Holds, h]

/-- Every verdict of the receiver means what it says for the contract it was given. -/
theorem receive_sound (K : Contract σ) (ev : Evidence σ) : (receive K ev).Meaning K := by
  unfold receive
  by_cases ht : provesTrue K ev = true
  · rw [ite_eq_left ht]
    have hl := provesTrue_sound K ev ht
    have hall : ∀ I, isModel (kbOf K.prog) I → K.query.TrueIn I :=
      fun I hI => trueIn_mono (leastHerbrandModel_is_least _ I hI) hl
    cases hs : K.scope <;> cases hp : K.positive
    · exact ⟨hs, (Contract.holds_neg hp).not.mpr (fun hn => hn hl)⟩
    · exact ⟨hs, (Contract.holds_pos hp).mpr hl⟩
    · exact ⟨hs, fun I hI => fun hn => ((Contract.holds_neg hp).mp hn) (hall I hI)⟩
    · exact ⟨hs, fun I hI => (Contract.holds_pos hp).mpr (hall I hI)⟩
  · rw [ite_eq_right ht]
    by_cases hf : provesFalse K ev = true
    · rw [ite_eq_left hf]
      obtain ⟨I, hI, hsub, hnot⟩ := provesFalse_sound K ev hf
      have hleast : ¬ K.query.TrueIn (leastHerbrandModel (kbOf K.prog)) := fun h => hnot (trueIn_mono hsub h)
      have huniv : K.query.TrueIn Set.univ := by
        cases hq : K.query with
        | atom a => exact Set.mem_univ _
        | ex body => exact ⟨fun _ => default, fun _ _ => Set.mem_univ _⟩
      have hmodel : isModel (kbOf K.prog) Set.univ := fun _ _ => Set.mem_univ _
      cases hs : K.scope <;> cases hp : K.positive
      · exact ⟨hs, (Contract.holds_neg hp).mpr hleast⟩
      · exact ⟨hs, fun hn => hleast ((Contract.holds_pos hp).mp hn)⟩
      · exact ⟨hs, ⟨I, hI, (Contract.holds_neg hp).mpr hnot⟩,
          ⟨Set.univ, hmodel, fun hn => (Contract.holds_neg hp).mp hn huniv⟩⟩
      · exact ⟨hs, ⟨Set.univ, hmodel, (Contract.holds_pos hp).mpr huniv⟩,
          ⟨I, hI, fun hn => hnot ((Contract.holds_pos hp).mp hn)⟩⟩
    · rw [ite_eq_right hf]
      split <;> trivial

end Mettapedia.Logic.SaturatedModels.SaturationReadout
