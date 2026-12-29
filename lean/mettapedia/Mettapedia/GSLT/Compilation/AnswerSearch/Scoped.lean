module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Occurrences
public import Mettapedia.GSLT.Compilation.Hosting.Premises.WellModedInferences

/-!
# From signature-indexed inferences to finite menus

The existing matching compiler determines an input and a continuation
for each premise. A question contains a telescope and the locally
available hypotheses. In particular `Premise.question` extends the
telescope with the fresh binders, shifts retained assumptions, and
instantiates the hypotheses of a `with` block in the extended context.

Hypotheses are addressed by position. Thus even two identical local
assumptions can give two different derivations. Supplied facts here
are an extensional relation, enumerated once per pair. A multiset of
independent axioms is represented by distinct inference sites.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Scoped

open Hosting.Premises
open Hosting.Premises.ModedInferences
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)

variable {K : Type} [DecidableEq K] {F : Inferences K} [∀ s, DecidableEq (F.Names s)]

/-- Finite presentation of the available addresses. No enumerator of
answers to the premises is required. -/
structure Page (F : Inferences K) where
  sites : List F.Site
  distinct : sites.Nodup
  covers : ∀ s, s ∈ sites
  facts : Question K → List (Term K) := fun _ => []
  oncePerFact : ∀ q, (facts q).Nodup := by intro; simp

namespace Page

variable (p : Page F)

def supplies (q : Question K) (a : Term K) := a ∈ p.facts q

def addresses (q : Question K) : List (Citation F) :=
  ((List.range q.hypotheses.length).map Citation.hypothesis ++
    (p.facts q).map Citation.fact) ++ p.sites.map Citation.inference

omit [DecidableEq K] [∀ s, DecidableEq (F.Names s)] in
theorem distinct_addresses (q : Question K) : (p.addresses q).Nodup := by
  have hh : ((List.range q.hypotheses.length).map (Citation.hypothesis (F := F))).Nodup :=
    List.nodup_range.map (by intro i j h; cases h; rfl)
  have hf : ((p.facts q).map (Citation.fact (F := F))).Nodup :=
    (p.oncePerFact q).map (by intro i j h; cases h; rfl)
  have hi : (p.sites.map (Citation.inference (F := F))).Nodup :=
    p.distinct.map (by intro i j h; cases h; rfl)
  unfold addresses
  apply List.Nodup.append (hh.append hf ?_) hi
  · rw [List.disjoint_left]
    intro x h g
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp g
    simp at h
  · rw [List.disjoint_left]
    intro x h g
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    simp at g

/-- Look up a single address. Matching a premise's result is delayed
until that reply arrives. `body` is the ABT matcher from
`WellModedInferences`, including scope and family restriction. -/
def select (q : Question K) : Citation F → Option (CallReturn.Body (Question K) (Term K) Prop)
  | .hypothesis i => do
      let h ← q.hypotheses[i]?
      if h.input = q.input then some (.yield h.output) else none
  | .fact a => some (.yield a)
  | .inference s =>
    let rule := F.inference s
    (Found.matched [] 0 rule.conclusion.input q.input).map (body rule q rule.premises)

theorem select_iff (q : Question K) (i : Citation F) (b : CallReturn.Body (Question K) (Term K) Prop) :
    i ∈ p.addresses q ∧ select q i = some b ↔ (program F p.supplies).entry q i b := by
  cases i with
  | hypothesis n =>
    simp only [program,select,addresses,List.mem_append,List.mem_map,List.mem_range]
    cases e : q.hypotheses[n]? with
    | none => simp
    | some h =>
      have lt := (List.getElem?_eq_some_iff.mp e).choose
      by_cases same : h.input = q.input <;> simp [same,lt,eq_comm]
  | fact a =>
    simp [select,program,addresses,supplies,eq_comm]
  | inference s =>
    simp [select,program,addresses,p.covers,eq_comm]

def rows (q : Question K) :=
  (p.addresses q).filterMap fun i => (select q i).map (i, ·)

theorem mem_rows (q : Question K) (i : Citation F) (b : CallReturn.Body (Question K) (Term K) Prop) :
    (i,b) ∈ p.rows q ↔ (program F p.supplies).entry q i b := by
  rw [← select_iff, rows, List.mem_filterMap]
  constructor
  · rintro ⟨j,h,e⟩
    obtain ⟨c,g,pair⟩ := Option.map_eq_some_iff.mp e
    cases pair
    exact ⟨h,g⟩
  · rintro ⟨h,g⟩
    exact ⟨_,h,by rw [g];rfl⟩

theorem rows_unique (q : Question K) : ((p.rows q).map Prod.fst).Nodup := by
  rw [rows,List.map_filterMap]
  refine (p.distinct_addresses q).filterMap ?_
  intro a b t u v
  cases ea : select q a <;> cases eb : select q b <;> simp [ea,eb] at u v
  exact u.trans v.symm

def menu : Calls.Menu (program F p.supplies) where
  rows := p.rows
  mem := p.mem_rows
  unique := p.rows_unique
  finiteScope := rfl

/-- An extensional interpretation for arbitrary proposition-valued
side conditions. The executable variant below accepts local decisions. -/
noncomputable def clauses : Definition (Question K) (Term K) := by
  classical
  exact p.menu.clauses

theorem positive (q : Question K) : Positive (p.clauses q) := by
  classical
  exact p.menu.positive q

/-- The right hand side is the existing instance-based derivation
relation. It quantifies over substitutions and is independent of
the order in which the compiler matches unknowns. -/
theorem completed_iff (moded : ∀ s, (F.inference s).WellModed)
    {o : Order} {q : Question K} {b : Multiset (Term K)}
    (run : Equations.Returns (compile p.clauses) o q b) (a : Term K) :
    a ∈ b ↔ ModedInferences.Derives F p.supplies q a := by
  classical
  exact (p.menu.completed run a).trans (evaluation_iff moded)

/-- Counting retains the distinct rule and hypothesis positions that
the proposition-valued derivation relation forgets. -/
theorem count [DecidableEq (Term K)] {o : Order} {q : Question K} {b : Multiset (Term K)}
    (run : Equations.Returns (compile p.clauses) o q b) (a : Term K) :
    Finite {t // AnswerSearch.Derives p.clauses (p.clauses q) a t} ∧
    b.count a = Nat.card {t // AnswerSearch.Derives p.clauses (p.clauses q) a t} :=
  count_derivations p.positive run a

/-- In the original call semantics the citations, the requests, the
replies and the checks are all recorded. Counting those derivations
gives precisely the same multiplicities as counting branch trees. -/
theorem count_named [DecidableEq (Term K)] {o : Order} {q : Question K}
    {b : Multiset (Term K)} (run : Equations.Returns (compile p.clauses) o q b) (a : Term K) :
    Finite {t // CallReturn.Evaluation (program F p.supplies) (.call q) a t} ∧
    b.count a = Nat.card {t // CallReturn.Evaluation (program F p.supplies) (.call q) a t} := by
  classical
  exact p.menu.count run a

end Page

end Mettapedia.GSLT.Compilation.AnswerSearch.Scoped
