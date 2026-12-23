module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.NamedHypotheses

/-!
# A proof determines its statement

The page with proofs derives a judgment with some proof exactly when the page derives it. For a checker this
is not enough: it is also true if every judgment has the same proof. `Page.Shows` says what a proof has to
show, and it is computed from the inferences: which inference was used last, what `record` lists for it, and
the proofs of its premises.

`Page.statement_unique`: then a proof has one statement in a given context and under named hypotheses.
`Page.last_unique`: and it determines the last inference with the values of all its unknowns, if all of them
are asked for in `rest`. So the proof determines the statement and every value, and only the tests are left.
`StatementProgram` computes them from the proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise Sequent)
open SortInstantiation (arities change)
open GuardedPremises (Local Facts Query)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open FamilyFormation (Instances DerivesWith derivesWith_closed)
open RecordedProofs (Instance Known SameOn mentioned record same_of_record same_concluded input)

variable {H : Sorts} {cs : Schemes H Constructor} {decl tests : Schemes H Relation}

/-- A term with its sorts forgotten, except those at its operations. Terms over different contexts can be
compared in this form. -/
abbrev shape {V : Type} {cs : Schemes H Constructor} {B : Frame (Constructor.signature cs V)} {Γ : List (Ty H V)}
    {s : Ty H V} (t : Term (ParameterTerms cs B) Γ s) :=
  CommonABT.lower (S := ParameterTerms cs B) t

/-- The hypotheses under which a premise is asked are named, when those of the inference are. -/
theorem Named.premise {U V : Type} {cs : Schemes H Constructor} {P : ProofSort H}
    {A : Frame (Constructor.signature cs U)} {B : Frame (Constructor.signature cs V)} {Ω : List (Ty H V)}
    {hs : Facts (table (withProofs P decl) tests) B Ω} (named : Named hs) (σ : U → Ty H V) {bs : List (Ty H U)}
    (hyps : List (JudgmentAt (arities cs (table decl tests) U) A (bs ++ [])))
    (θ : OpenAssignment ((change cs (table decl tests) σ).frame A).arity B.arity Ω) :
    Named (provedFacts σ hyps θ hs) := by
  have all (F : Front P hyps.length (bs.map (Ty.subst σ)) Ω) (standard : F = .standard P _ _ Ω) :
      Named (F.hypotheses (fun i => read σ θ bs (hyps.get i)) hs) := by
    subst standard
    exact named.further _
  exact all (Front.changed P σ hyps.length bs Ω) (Front.changed_eq σ _ _)

namespace Page

/-! ## The last inference of a derivation -/

section Last
variable {V : Type} (L : Page cs decl tests) {P : ProofSort H} (W : L.Proofs P)
  (B : Frame (Constructor.signature (CollectionSplices.extend cs) V))

/-- What the last inference of a derivation was, when its premises are in `D`. -/
inductive Last (D : Query (table (withProofs P decl) tests) B → Prop) :
    Query (table (withProofs P decl) tests) B → Prop
  | hypothesis {Γ : List (Ty H V)} {hs : Facts (table (withProofs P decl) tests) B Γ} {j} (mem : j ∈ hs) :
      Last D ⟨Γ, hs, j⟩
  | rule (s : L.Site) {Ω : List (Ty H V)} (σ : L.Parameters s → Ty H V) (θ : L.Values B Ω s σ)
      (p : L.Given B P Ω s σ) (hs : Facts (table (withProofs P decl) tests) B Ω)
      (asks : ∀ k, D ⟨_, provedFacts σ ((L.asks s).get k).hypotheses θ hs,
        asked (p k) (renamed (across P σ _ _) (read (rs := decl) σ θ _ ((L.asks s).get k).judgment))⟩) :
      Last D ⟨Ω, hs, answer (rs := table (withProofs P decl) tests) σ (L.values θ p) (W.answer s)⟩
  | test {Γ : List (Ty H V)} (hs : Facts (table (withProofs P decl) tests) B Γ)
      (j : JudgmentAt (arities (CollectionSplices.extend cs) tests V) B Γ) : Last D ⟨Γ, hs, tested j⟩

variable [DecidableEq V] (C : GuardedPremises.Interpretation B) (E : Laws tests B)

/-- What the page with proofs derives, together with further inferences for the tests. -/
abbrev Derivable (q : Query (table (withProofs P decl) tests) B) : Prop :=
  DerivesWith (L.checker W) B C (E.instances (withProofs P decl)) q

theorem Derivable.last {q : Query (table (withProofs P decl) tests) B} (derived : L.Derivable W B C E q) :
    L.Last W B (L.Derivable W B C E) q := by
  obtain ⟨closed, further⟩ := derivesWith_closed (L.checker W) B C (E.instances (withProofs P decl))
  have rules := (L.closed_checker B C W _).mp closed
  have both : L.Derivable W B C E q ∧ L.Last W B (L.Derivable W B C E) q := by
    refine derived (fun q => L.Derivable W B C E q ∧ L.Last W B (L.Derivable W B C E) q)
      ((L.closed_checker B C W _).mpr ⟨?_, ?_⟩) ?_
    · exact fun mem => ⟨rules.hypothesis mem, .hypothesis mem⟩
    · exact fun s Ω σ θ p hs asks checks =>
        ⟨rules.rule s σ θ p hs (fun k => (asks k).1) fun c mem => (checks c mem).1,
          .rule s σ θ p hs fun k => (asks k).1⟩
    · intro ps q instanced all
      refine ⟨further ps q instanced fun p mem => (all p mem).1, ?_⟩
      obtain ⟨hs, _⟩ := instanced
      exact .test hs _
  exact both.2
end Last

/-! ## What a proof shows -/

section Shown
variable (L : Page cs decl tests) {P : ProofSort H}

/-- The premises that ask for a proof. -/
def claims (s : L.Site) : List (HypotheticalPremise
    (arities (CollectionSplices.extend cs) (table decl tests) (L.Parameters s)) (L.frame s) []) :=
  (L.asks s).map fun a => ⟨a.binders, a.hypotheses, plain a.judgment⟩

variable [∀ s, DecidableEq (L.Parameters s)] [∀ s, DecidableEq (L.frame s).Names]
  (rest : ∀ s, Known (L.Parameters s) (L.frame s).Names)

/-- What a proof has to record at an inference: computed from its premises and its conclusion. -/
def recorded (s : L.Site) : Known (L.Parameters s) (L.frame s).Names :=
  record (L.claims s) (L.conclusion s) (rest s)

variable {V : Type} (B : Frame (Constructor.signature (CollectionSplices.extend cs) V))

/-- Sorts and values for an inference. -/
abbrev Use (Ω : List (Ty H V)) (s : L.Site) :=
  Instance (cs := CollectionSplices.extend cs) (table decl tests) (L.frame s) B Ω

/-- Two uses of one inference with the same record and the same proofs of the premises. -/
inductive Alike {Ω : List (Ty H V)} : (s : L.Site) → (I : L.Use B Ω s) → L.Given B P Ω s I.1 →
    (s' : L.Site) → (I' : L.Use B Ω s') → L.Given B P Ω s' I'.1 → Prop
  | same {s : L.Site} {I I' : L.Use B Ω s} {p : L.Given B P Ω s I.1} {p' : L.Given B P Ω s I'.1}
      (record : SameOn (L.recorded rest s) I I')
      (proofs : ∀ k, shape (p k) = shape (p' k)) : Alike s I p s I' p'

/-- **What a proof has to show**: that it is not a hypothesis, the inference that was used last, what the
inference records, and the proofs of its premises. -/
structure Shows (W : L.Proofs P) : Prop where
  inferred : ∀ {Ω : List (Ty H V)} (s : L.Site) (I : L.Use B Ω s) (p : L.Given B P Ω s I.1) {v j},
    answer (rs := table (withProofs P decl) tests) I.1 (L.values I.2 p) (W.answer s) ≠ asked (.var v) j
  parts : ∀ {Ω : List (Ty H V)} {s s' : L.Site} (I : L.Use B Ω s) (p : L.Given B P Ω s I.1) (I' : L.Use B Ω s')
    (p' : L.Given B P Ω s' I'.1) {t j j'},
    answer (rs := table (withProofs P decl) tests) I.1 (L.values I.2 p) (W.answer s) = asked t j →
      answer (rs := table (withProofs P decl) tests) I'.1 (L.values I'.2 p') (W.answer s') = asked t j' →
        L.Alike rest B s I p s' I' p'
end Shown

/-! ## The theorem -/

section Unique
variable (L : Page cs decl tests) {P : ProofSort H}

/-- What a use of an inference concludes, without its proof. -/
theorem forget_conclusion {V : Type} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
    (W : L.Proofs P) {Ω : List (Ty H V)} {s : L.Site} (I : L.Use B Ω s) (p : L.Given B P Ω s I.1) :
    forget (answer (rs := table (withProofs P decl) tests) I.1 (L.values I.2 p) (W.answer s)) =
      answer (rs := table decl tests) I.1 I.2 (L.conclusion s) := by
  refine (forget_answer I.1 (L.values I.2 p) (W.answer s)).trans ?_
  rw [W.forgets s]
  exact answer_lifted I.1 P (L.proofs P s) (L.values I.2 p) (L.conclusion s)

variable [∀ s, DecidableEq (L.Parameters s)] [∀ s, DecidableEq (L.frame s).Names]
  {rest : ∀ s, Known (L.Parameters s) (L.frame s).Names}
  {V : Type} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}

/-- **Two alike uses agree** on what their conclusion mentions and on the rest, when the proofs of the
premises of the first have one statement each. -/
theorem alike_agree {D : Query (table (withProofs P decl) tests) B → Prop} {Ω : List (Ty H V)}
    (hs : Facts (table (withProofs P decl) tests) B Ω) {s : L.Site} {I I' : L.Use B Ω s}
    {p : L.Given B P Ω s I.1} {p' : L.Given B P Ω s I'.1} (same : SameOn (L.recorded rest s) I I')
    (proofs : ∀ k, shape (p k) = shape (p' k))
    (unique : ∀ k j', D ⟨_, provedFacts I.1 ((L.asks s).get k).hypotheses I.2 hs, asked (p k) j'⟩ →
      renamed (across P I.1 _ _) (read (rs := decl) I.1 I.2 _ ((L.asks s).get k).judgment) = j')
    (second : ∀ k, D ⟨_, provedFacts I'.1 ((L.asks s).get k).hypotheses I'.2 hs,
      asked (p' k) (renamed (across P I'.1 _ _) (read (rs := decl) I'.1 I'.2 _ ((L.asks s).get k).judgment))⟩) :
    SameOn (mentioned (L.conclusion s)) I I' ∧ SameOn (rest s) I I' := by
  refine same_of_record (rs := table decl tests) [] (L.claims s) (L.conclusion s) same ?_
  intro q mem alike
  obtain ⟨a, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp inside
  have first := request_read (rs := table decl tests) I.1 I.2 []
    ⟨((L.asks s).get k).binders, ((L.asks s).get k).hypotheses, plain ((L.asks s).get k).judgment⟩
  have other := request_read (rs := table decl tests) I'.1 I'.2 []
    ⟨((L.asks s).get k).binders, ((L.asks s).get k).hypotheses, plain ((L.asks s).get k).judgment⟩
  refine first.trans (Eq.trans ?_ other.symm)
  exact answers_alike ((L.asks s).get k).hypotheses (Front.changed_eq I.1 _ _) (Front.changed_eq I'.1 _ _)
    (proofs k) hs (unique k) (second k) ((congrArg input first).symm.trans (alike.trans (congrArg input other)))

/-- Two alike uses conclude the same, and they are equal if the rest asks for everything. -/
theorem alike_equal {D : Query (table (withProofs P decl) tests) B → Prop} {Ω : List (Ty H V)}
    (hs : Facts (table (withProofs P decl) tests) B Ω) {s s' : L.Site} {I : L.Use B Ω s} {I' : L.Use B Ω s'}
    {p : L.Given B P Ω s I.1} {p' : L.Given B P Ω s' I'.1} (alike : L.Alike rest B s I p s' I' p')
    (unique : ∀ k j', D ⟨_, provedFacts I.1 ((L.asks s).get k).hypotheses I.2 hs, asked (p k) j'⟩ →
      renamed (across P I.1 _ _) (read (rs := decl) I.1 I.2 _ ((L.asks s).get k).judgment) = j')
    (second : ∀ k, D ⟨_, provedFacts I'.1 ((L.asks s').get k).hypotheses I'.2 hs,
      asked (p' k) (renamed (across P I'.1 _ _) (read (rs := decl) I'.1 I'.2 _ ((L.asks s').get k).judgment))⟩) :
    answer (rs := table decl tests) I.1 I.2 (L.conclusion s) =
        answer (rs := table decl tests) I'.1 I'.2 (L.conclusion s') ∧
      ((∀ s u, u ∈ (rest s).sorts) → (∀ s n, n ∈ (rest s).terms) →
        (⟨s, I, p⟩ : Σ s, Σ I : L.Use B Ω s, L.Given B P Ω s I.1) = ⟨s', I', p'⟩) := by
  cases alike with
  | same record proofs =>
      have agree := L.alike_agree hs record proofs unique second
      refine ⟨same_concluded agree.1, fun sorts terms => ?_⟩
      obtain rfl := RecordedProofs.Instance.ext (fun u => agree.2.sorts u (sorts _ u))
        fun n => agree.2.terms n (terms _ n)
      refine congrArg (fun q => (⟨s, I, q⟩ : Σ s, Σ I : L.Use B Ω s, L.Given B P Ω s I.1)) (funext fun k => ?_)
      exact CommonABT.lower_injective (S := ParameterTerms (CollectionSplices.extend cs) B) _ _ (proofs k)

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {E : Laws tests B} {W : L.Proofs P}

/-- Whatever is derivable by the same proof as a derived judgment has the same statement. -/
theorem statement_of_proof (shows : L.Shows rest B W) {q : Query (table (withProofs P decl) tests) B}
    (derived : L.Derivable W B C E q) : Named q.hypotheses → ∀ {t} {j j'}, q.conclusion = asked t j →
      L.Derivable W B C E ⟨q.context, q.hypotheses, asked t j'⟩ → j = j' := by
  obtain ⟨closed, further⟩ := derivesWith_closed (L.checker W) B C (E.instances (withProofs P decl))
  have rules := (L.closed_checker B C W _).mp closed
  have both : L.Derivable W B C E q ∧ (Named q.hypotheses → ∀ {t} {j j'}, q.conclusion = asked t j →
      L.Derivable W B C E ⟨q.context, q.hypotheses, asked t j'⟩ → j = j') := by
    refine derived (fun q => L.Derivable W B C E q ∧ (Named q.hypotheses → ∀ {t} {j j'},
      q.conclusion = asked t j → L.Derivable W B C E ⟨q.context, q.hypotheses, asked t j'⟩ → j = j'))
      ((L.closed_checker B C W _).mpr ⟨?_, ?_⟩) ?_
    · intro Γ hs i mem
      refine ⟨rules.hypothesis mem, ?_⟩
      dsimp only
      rintro named t j j' rfl second
      obtain ⟨v, rfl⟩ := named.names mem
      have last := Derivable.last L W B C E second
      generalize same : asked (tests := tests) (.var v) j' = i at last
      cases last with
      | hypothesis mem' =>
          subst same
          exact named.distinct mem mem'
      | rule s σ θ p hs asks => exact absurd same.symm (shows.inferred s ⟨σ, θ⟩ p)
      | test hs j => cases same
    · intro s Ω σ θ p hs asks checks
      refine ⟨rules.rule s σ θ p hs (fun k => (asks k).1) fun c mem => (checks c mem).1, ?_⟩
      dsimp only
      intro named t j j' judged second
      have last := Derivable.last L W B C E second
      generalize same : asked (tests := tests) t j' = i at last
      cases last with
      | hypothesis mem' =>
          subst same
          obtain ⟨v, rfl⟩ := named.names mem'
          exact absurd judged (shows.inferred s ⟨σ, θ⟩ p)
      | rule s' σ' θ' p' hs asks' =>
          have equal := (L.alike_equal hs (shows.parts ⟨σ, θ⟩ p ⟨σ', θ'⟩ p' judged same.symm)
            (fun k j' derived => (asks k).2 (named.premise σ _ θ) rfl derived) asks').1
          have one := (congrArg forget judged).symm.trans (L.forget_conclusion W ⟨σ, θ⟩ p)
          have other := (congrArg forget same).trans (L.forget_conclusion W ⟨σ', θ'⟩ p')
          exact plain_injective (tests := tests) (one.trans (equal.trans other.symm))
      | test hs j => cases same
    · intro ps q instanced all
      refine ⟨further ps q instanced fun p mem => (all p mem).1, ?_⟩
      obtain ⟨hs, _⟩ := instanced
      dsimp only
      intro named t j j' judged second
      cases judged
  exact both.2

/-- **A proof has one statement**, in a given context and under named hypotheses. -/
theorem statement_unique (shows : L.Shows rest B W) {Γ : List (Ty H V)}
    {hs : Facts (table (withProofs P decl) tests) B Γ} (named : Named hs) {t} {j j'}
    (first : L.Derivable W B C E ⟨Γ, hs, asked t j⟩) (second : L.Derivable W B C E ⟨Γ, hs, asked t j'⟩) :
    j = j' :=
  L.statement_of_proof shows first named rfl second

/-- **A proof determines the last inference**, the values of all its unknowns and the proofs of its premises,
when all of them are asked for in `rest`. -/
theorem last_unique (shows : L.Shows rest B W) (sorts : ∀ s u, u ∈ (rest s).sorts)
    (terms : ∀ s n, n ∈ (rest s).terms) {Ω : List (Ty H V)}
    {hs : Facts (table (withProofs P decl) tests) B Ω} (named : Named hs) {s s' : L.Site}
    {I : L.Use B Ω s} {p : L.Given B P Ω s I.1} {I' : L.Use B Ω s'} {p' : L.Given B P Ω s' I'.1} {t j j'}
    (asks : ∀ k, L.Derivable W B C E ⟨_, provedFacts I.1 ((L.asks s).get k).hypotheses I.2 hs,
      asked (p k) (renamed (across P I.1 _ _) (read (rs := decl) I.1 I.2 _ ((L.asks s).get k).judgment))⟩)
    (asks' : ∀ k, L.Derivable W B C E ⟨_, provedFacts I'.1 ((L.asks s').get k).hypotheses I'.2 hs,
      asked (p' k) (renamed (across P I'.1 _ _) (read (rs := decl) I'.1 I'.2 _ ((L.asks s').get k).judgment))⟩)
    (judged : answer (rs := table (withProofs P decl) tests) I.1 (L.values I.2 p) (W.answer s) = asked t j)
    (judged' : answer (rs := table (withProofs P decl) tests) I'.1 (L.values I'.2 p') (W.answer s') =
      asked t j') :
    (⟨s, I, p⟩ : Σ s, Σ I : L.Use B Ω s, L.Given B P Ω s I.1) = ⟨s', I', p'⟩ :=
  (L.alike_equal hs (shows.parts I p I' p' judged judged')
    (fun k _ derived => L.statement_unique shows (named.premise I.1 _ I.2) (asks k) derived) asks').2 sorts terms
end Unique

end Page

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
