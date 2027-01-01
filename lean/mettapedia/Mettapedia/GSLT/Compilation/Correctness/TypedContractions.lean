module

public import Mettapedia.GSLT.Compilation.Correctness.SharedEvidence
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredDeclarationSearch
public import Mettapedia.GSLT.Compilation.Correctness.CallFirings
public import Mettapedia.GSLT.Compilation.Correctness.SharedStage
public import Mettapedia.GSLT.Core.OperationalColimitGraphs

/-!
# One typed contraction with read-only premise answers

The ambient store contains a request and a finite table of premise
answers. Every site of the compiled program has one take, one read per
test, and one result. Two tells relate the match to the initial bindings
and the emitted term to the proposed result. A local assignment links
the input and output bindings of successive ports. The selected store
occurrences supply the premise answers. Recursive calls require their
own native admission using this same program.

The table may reuse a fact and may have irrelevant facts. A site is
chosen at the firing, independently of other uses of the same rule.
In a filtered diagram of dependent stages, the edges of a finite graph
can all use one stage, one read-only table and one approved supply.
This concerns answers to separate requests. It imposes no schedule
for concurrent updates of a store.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedFirings

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open ScopedPremiseCorrespondence ToTransform
open TypedOccurrences (Formation Demand Residual)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax (Rule State Firing)
open CallFirings (Space Family Reindex point families extend)

namespace Contraction

structure Fact (S : Type) where
  context : List TypeExpr
  before : Bindings
  test : Test
  demand : Demand
  proof : Witness
  after : Bindings
  visits : List S

variable {n : ℕ} (P : Program n) (J : Typing)

/-- Only the flow of bindings and the shape of the ports are local. -/
inductive Wiring {S : Type} (Γ : List TypeExpr) (locals : TypedOccurrences.Context) :
    Bindings → List Test → List Demand → List (Fact S) →
    List Witness → Bindings → List S → Prop
  | nil {bs} : Residual J Γ locals bs → Wiring Γ locals bs [] [] [] [] bs []
  | cons {bs middle last p ps d ds w ws first rest facts} :
    available J Γ locals middle →
    Wiring Γ locals middle ps ds facts ws last rest →
    Wiring Γ locals bs (p :: ps) (d :: ds) (⟨Γ, bs, p, d, w, middle, first⟩ :: facts)
      (w :: ws) last (first ++ rest)

variable {P J}

theorem Wiring.length {S : Type} {Γ locals bs ps ds ws last ids} {facts : List (Fact S)}
    (h : Wiring J Γ locals bs ps ds facts ws last ids) : facts.length = ps.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Wiring.sequence {Γ locals bs ps ds ws last ids} {facts : List (Fact P.Site)}
    (h : Wiring J Γ locals bs ps ds facts ws last ids)
    (valid : ∀ q ∈ facts, Performs P J q.context [] q.before q.test q.demand q.proof q.after q.visits) :
    Sequence P J Γ locals bs ps ds ws last ids := by
  induction h with
  | nil filled => exact .nil filled
  | cons ready _ ih =>
    exact .cons (valid _ List.mem_cons_self) ready (ih (fun q hq => valid q (List.mem_cons_of_mem _ hq)))

inductive Atom (S : Type) where
  | request (context : List TypeExpr) (sort : TypeExpr) (term : Pattern)
  | fact (q : Fact S)
  | bindings (bs : Bindings)
  | result (t : Pattern)
  | answer (sort : TypeExpr) (proof : Witness) (term : Pattern) (visits : List S)

variable (P J)

/-- The provider is used to establish the facts in the store.
Neither the locals nor the rule contains that provider. -/
structure LocalData (S : Type) (form : Formation) (tests : List Test) where
  context : List TypeExpr
  input : Pattern
  initial : Bindings
  output : Pattern
  final : Bindings
  facts : List (Fact S)
  proofs : List Witness
  visits : List S
  start : J context input form.input
  choice : ℕ
  ready : available J context form.locals initial
  ports : Wiring J context form.locals initial tests
    form.premises facts proofs final visits
  finish : J context output form.output

abbrev Assignment (i : P.Site) := LocalData J P.Site (P.formation i) (P.code i).tests

def locals (i : P.Site) : Space := ⟨Option (Assignment P J i), ⟨none⟩⟩

def take (i : P.Site) (p : Assignment P J i) : Atom P.Site :=
  .request p.context (P.formation i).input p.input

def make (i : P.Site) (p : Assignment P J i) : Atom P.Site :=
  .answer (P.formation i).output (.rule (P.index i).val p.initial p.proofs) p.output (i :: p.visits)

def port (i : P.Site) (k : ℕ) : Family (Atom P.Site) (locals P J i) :=
  fun arg => arg.bind fun p => p.facts[k]?.map Atom.fact

def matchesAt (i : P.Site) (p : Assignment P J i) :=
  (ScopedPatterns.run (P.code i).left p.input)[p.choice]?

def emitsAt (i : P.Site) (p : Assignment P J i) :=
  ScopedPatterns.emit (P.code i).right p.final

def agree (i : P.Site) (p : Assignment P J i) : Prop :=
  matchesAt P J i p = some p.initial ∧ emitsAt P J i p = some p.output

def leftSide (i : P.Site) : Family (Atom P.Site) (locals P J i) :=
  fun arg => arg.bind fun p => (matchesAt P J i p).map Atom.bindings

def emits (i : P.Site) : Family (Atom P.Site) (locals P J i) :=
  fun arg => arg.bind fun p => (emitsAt P J i p).map Atom.result

def initial (i : P.Site) : Family (Atom P.Site) (locals P J i) :=
  Option.map fun p => .bindings p.initial

def output (i : P.Site) : Family (Atom P.Site) (locals P J i) :=
  Option.map fun p => .result p.output

def program : RuleSyntax.Program (Family (Atom P.Site)) where
  Site := P.Site
  rule i :=
    { locals := locals P J i
      body := ⟨[Option.map (take P J i)],
        (List.range (P.code i).tests.length).map (port P J i),
        [(leftSide P J i, initial P J i), (emits P J i, output P J i)],
        [], [Option.map (make P J i)]⟩
      collect := [] }

variable {S : Type}

def state (x : Atom S) (rows : List (Fact S)) : State (Family (Atom S)) ℕ where
  frame := point
  knowledge := []
  present := insert 0 ((List.range rows.length).map (· + 2)).toFinset
  label
    | 0 => fun _ => some x
    | 1 => fun _ => none
    | k+2 => fun _ => rows[k]?.map Atom.fact

abbrev Action (x : Atom P.Site) (rows : List (Fact P.Site)) :=
  Firing ℕ extend (program P J) (state x rows).frame

def openAt (i : P.Site) (x : Atom P.Site) (rows : List (Fact P.Site))
    (address : ℕ → ℕ) : Action P J x rows where
  rule := (program P J).rule i
  occurrence := (program P J).occurrence i
  ext := locals P J i
  opening := Prod.snd
  selection := ⟨[0], (List.range (P.code i).tests.length).map (fun k => address k + 2), [1]⟩
  seen := []

variable {P J} {i : P.Site}

variable {rows : List (Fact P.Site)} {address : ℕ → ℕ}

def SelectionAt (p : Assignment P J i) (rows : List (Fact P.Site)) (address : ℕ → ℕ) : Prop :=
  ∀ k, k < (P.code i).tests.length →
    address k < rows.length ∧ rows[address k]? = p.facts[k]?

def solve (p : Assignment P J i) (rows : List (Fact P.Site)) (address : ℕ → ℕ) :
    Reindex (extend.target (openAt P J i (take P J i p) rows address).ext) point :=
  fun _ => ((), some p)

theorem models (p : Assignment P J i) (ok : agree P J i p) (chosen : SelectionAt p rows address) :
    (families (Atom P.Site)).Models (solve p rows address)
      ((openAt P J i (take P J i p) rows address).information (families _)
        (state (take P J i p) rows)) := by
  intro eq mem
  let f := openAt P J i (take P J i p) rows address
  let s := state (take P J i p) rows
  change eq ∈ [(fun a => a.2.map (take P J i), fun _ => some (take P J i p))] ++
    List.zipWith (fun pat o => (pat, f.row (families _) s o))
      (((List.range (P.code i).tests.length).map (port P J i)).map
        ((families (Atom P.Site)).act f.opening))
      ((List.range (P.code i).tests.length).map (fun k => address k + 2)) ++
    [((families _).act f.opening (leftSide P J i), (families _).act f.opening (initial P J i)),
     ((families _).act f.opening (emits P J i), (families _).act f.opening (output P J i))] at mem
  rcases List.mem_append.mp mem with mem | tell
  case inr =>
    rcases List.mem_cons.mp tell with rfl | tail
    · change (fun _ : Unit => (matchesAt P J i p).map Atom.bindings) =
        fun _ => some (Atom.bindings p.initial)
      rw [ok.1]
      rfl
    · obtain rfl := List.mem_singleton.mp tail
      change (fun _ : Unit => (emitsAt P J i p).map Atom.result) =
        fun _ => some (Atom.result p.output)
      rw [ok.2]
      rfl
  rcases List.mem_append.mp mem with left | right
  · obtain rfl := List.mem_singleton.mp left
    rfl
  · erw [List.map_map, List.zipWith_map, List.zipWith_self] at right
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp right
    change (fun _ : Unit => p.facts[k]?.map Atom.fact) =
      fun _ => rows[address k]?.map Atom.fact
    rw [(chosen k (List.mem_range.mp hk)).2]

theorem admitted (p : Assignment P J i) (ok : agree P J i p) (chosen : SelectionAt p rows address) :
    (RuleSyntax.step (families (Atom P.Site)) ℕ extend (program P J)).Admits
      (s := state (take P J i p) rows) (openAt P J i (take P J i p) rows address) := by
  rw [RuleSyntax.admits_iff]
  refine ⟨?_, ?_, ?_, ⟨point, solve p rows address, models p ok chosen⟩, ?_, ?_⟩
  · intro b g h
    exact ⟨fun z => (g z, h z), fun _ _ => rfl, fun _ _ => rfl⟩
  · simp [openAt, program]; exact ⟨rfl, rfl⟩
  · constructor <;> simp [state, openAt, Selection.commit]
    intro o ho
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ho)
    exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨address k, List.mem_range.mpr (chosen k (List.mem_range.mp hk)).1, rfl⟩))
  · intro c member
    cases member
  · intro c member
    cases member

variable (P J)

/-- The observer asks only for the rule occurrence and the result.
It chooses neither the occurrence addresses nor the solution. -/
def Observed (i : P.Site) (x y : Atom P.Site) (rows : List (Fact P.Site)) : Prop :=
  ∃ (f : Action P J x rows) (σ : Reindex (extend.target f.ext) point) (made : ℕ),
    f.site = i ∧ (RuleSyntax.step (families _) ℕ extend (program P J)).Admits
      (s := state x rows) f ∧
    (families _).Models σ (f.information (families _) (state x rows)) ∧
    made ∈ f.selection.made ∧ (f.result (families _) (state x rows)).label made (σ ()) = some y

variable {P J}

theorem observe (p : Assignment P J i) (ok : agree P J i p) (chosen : SelectionAt p rows address) :
    Observed P J i (take P J i p) (make P J i p) rows := by
  let f := openAt P J i (take P J i p) rows address
  refine ⟨f, solve p rows address, 1, rfl, admitted p ok chosen, models p ok chosen, List.mem_singleton_self _, ?_⟩
  have shapes : f.Shapes (families _) (state (take P J i p) rows) := (admitted p ok chosen).1
  have eq := f.result_label_made shapes (o := 1)
    (t := (families _).act f.opening (Option.map (make P J i))) (by exact .head _)
  rw [eq]
  rfl

theorem select (p : Assignment P J i) (sub : ∀ q ∈ p.facts, q ∈ rows) :
    ∃ address, SelectionAt p rows address := by
  have choose (k : ℕ) : ∃ j, k < (P.code i).tests.length →
      j < rows.length ∧ rows[j]? = p.facts[k]? := by
    by_cases h : k < p.facts.length
    · obtain ⟨j,hj,same⟩ := List.mem_iff_getElem.mp (sub _ (List.getElem_mem h))
      exact ⟨j, fun _ => ⟨hj, by rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem h, same]⟩⟩
    · exact ⟨0, fun lt => (h (p.ports.length.symm ▸ lt)).elim⟩
  exact Classical.skolem.mp choose

theorem recover {Γ a s y rows}
    (obs : Observed P J i (.request Γ a s) y rows) :
    ∃ p : Assignment P J i, take P J i p = .request Γ a s ∧
      make P J i p = y ∧ agree P J i p ∧ ∀ q ∈ p.facts, q ∈ rows := by
  obtain ⟨f, σ, made, rfl, admitted, solved, present, out⟩ := obs
  let x : Atom P.Site := .request Γ a s
  change f.Admits (families _) (state x rows) at admitted
  have oneTake : f.selection.taken.length = 1 := by
    rw [← admitted.1.2.2.2.1, ← f.rule_site]
    rfl
  have oneMade : f.selection.made.length = 1 := by
    rw [← admitted.1.2.2.2.2.2.1, ← f.rule_site]
    rfl
  obtain ⟨old, taken⟩ := List.length_eq_one_iff.mp oneTake
  obtain ⟨new, written⟩ := List.length_eq_one_iff.mp oneMade
  rw [written, List.mem_singleton] at present
  subst new
  rcases f with ⟨r, ⟨site, rfl⟩, ext, opening, selection, seen⟩
  let f : Action P J x rows :=
    ⟨(program P J).rule site, (program P J).occurrence site, ext, opening, selection, seen⟩
  have source := f.take_solved solved (p := (families _).act opening (Option.map (take P J site)))
    (o := old) (by
      change _ ∈ [_].zip selection.taken
      change selection.taken = [old] at taken
      rw [taken]
      exact .head _)
  have target := f.result_label_made admitted.1 (o := made)
    (t := (families _).act opening (Option.map (make P J site)))
    (by
      change _ ∈ selection.made.zip [_]
      change selection.made = [made] at written
      rw [written]
      exact .head _)
  change (f.result (families _) (state x rows)).label made (σ ()) = some y at out
  rw [target] at out
  change Option.map (make P J site) (opening (σ ())) = some y at out
  obtain ⟨p, value, produced⟩ := Option.map_eq_some_iff.mp out
  have input : Option.map (take P J site) (opening (σ ())) =
      (state x rows).label old () := congrFun (show _ = _ from source) ()
  rw [value, Option.map_some] at input
  refine ⟨p, ?_, produced, ?_, ?_⟩
  · cases old with
    | zero => exact Option.some.inj input
    | succ old =>
      cases old with
      | zero => cases input
      | succ k =>
        change some (.request _ _ _) = rows[k]?.map Atom.fact at input
        obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.mp input.symm
        cases bad
  · have l := f.tell_solved solved
      (e := ((families _).act opening (leftSide P J site), (families _).act opening (initial P J site)))
      (by exact .head _)
    have r := f.tell_solved solved
      (e := ((families _).act opening (emits P J site), (families _).act opening (output P J site)))
      (by exact .tail _ (.head _))
    have lhs : leftSide P J site (opening (σ ())) = initial P J site (opening (σ ())) :=
      congrFun (show _ = _ from l) ()
    have rhs : emits P J site (opening (σ ())) = output P J site (opening (σ ())) :=
      congrFun (show _ = _ from r) ()
    rw [value] at lhs rhs
    change (matchesAt P J site p).map Atom.bindings = some (.bindings p.initial) at lhs
    change (emitsAt P J site p).map Atom.result = some (.result p.output) at rhs
    obtain ⟨bs, hit, eq⟩ := Option.map_eq_some_iff.mp lhs
    obtain ⟨t, built, eq'⟩ := Option.map_eq_some_iff.mp rhs
    exact ⟨hit.trans (congrArg some (Atom.bindings.inj eq)),
           built.trans (congrArg some (Atom.result.inj eq'))⟩
  · intro q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
    have guard : k < (P.code site).tests.length := p.ports.length ▸ hk
    have size : (P.code site).tests.length = selection.read.length := by
      have count := admitted.1.2.2.2.2.1
      change ((List.range (P.code site).tests.length).map (port P J site)).length = _ at count
      rwa [List.length_map, List.length_range] at count
    have idx := guard.trans_eq size
    have selected := f.read_solved solved (p := (families _).act opening (port P J site k))
      (o := selection.read[k]) (by
        let op : Reindex (locals P J site) (extend.target ext) := opening
        let ps := ((List.range (P.code site).tests.length).map (port P J site)).map
          ((families (Atom P.Site)).act op)
        change ((families _).act op (port P J site k), selection.read[k]) ∈ ps.zip selection.read
        have h : k < (ps.zip selection.read).length := by simp [ps, guard, idx]
        simpa [ps] using (List.getElem_mem (l := ps.zip selection.read) h))
    have label : port P J site k (opening (σ ())) =
        (state x rows).label selection.read[k] () := congrFun (show _ = _ from selected) ()
    rw [value] at label
    change p.facts[k]?.map Atom.fact = _ at label
    rw [List.getElem?_eq_getElem hk, Option.map_some] at label
    generalize selection.read[k] = addr at label
    cases addr with
    | zero => simp [state, x] at label
    | succ j =>
      cases j with
      | zero => cases label
      | succ m =>
        change some (.fact _) = rows[m]?.map Atom.fact at label
        obtain ⟨z, inside, same⟩ := Option.map_eq_some_iff.mp label.symm
        exact Atom.fact.inj same ▸ List.mem_of_getElem? inside

/-- The selected facts are exactly the local obligations. The table
may have more entries, and the same occurrence can serve several ports. -/
theorem observed_iff {Γ a s y rows} :
    Observed P J i (.request Γ a s) y rows ↔
      ∃ p : Assignment P J i, take P J i p = .request Γ a s ∧
        make P J i p = y ∧ agree P J i p ∧ p.facts ⊆ rows := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨p, input, out, ok, read⟩ := recover h
    exact ⟨p, input, out, ok, fun {_} mem => read _ mem⟩
  · rintro ⟨p, input, rfl, ok, read⟩
    obtain ⟨address, chosen⟩ := select p (fun _ mem => read mem)
    rw [← input]
    exact observe p ok chosen

theorem monotone {Γ a s y} {rows more : List (Fact P.Site)}
    (inc : rows ⊆ more) (fired : Observed P J i (.request Γ a s) y rows) :
    Observed P J i (.request Γ a s) y more := by
  obtain ⟨p, input, output, ok, sub⟩ := observed_iff.mp fired
  exact observed_iff.mpr ⟨p, input, output, ok, fun {_} member => inc (sub member)⟩

/-- Even a successful input match cannot replace a missing read. -/
theorem needs_answers {Γ a s y} (needs : (P.code i).tests ≠ []) :
    ¬ Observed P J i (.request Γ a s) y [] := by
  intro fired
  obtain ⟨p, _, _, _, sub⟩ := observed_iff.mp fired
  have empty : p.facts = [] := List.eq_nil_iff_forall_not_mem.mpr fun _ h => List.not_mem_nil (sub h)
  exact needs (List.length_eq_zero_iff.mp (p.ports.length.symm.trans (by rw [empty]; rfl)))

theorem has_site {Γ a b s w t ids} (h : Fires P J Γ a b s w t ids) : ids ≠ [] := by
  cases h
  exact List.cons_ne_nil _ _

open TypedOccurrences (compatible nested)

variable (P J)

mutual
/-- Finite derivations of native firings. A read may be justified by
a primitive relation or freshness answer, a recursive firing, or the
answers for all members in order. There is no circular table axiom. -/
inductive Execution :
    List TypeExpr → TypeExpr → TypeExpr → Pattern → Witness → Pattern → List P.Site → Prop
  | fire {Γ a b s w t i ids rows} :
      Observed P J i (.request Γ a s) (.answer b w t (i :: ids)) rows →
      (∀ q ∈ rows, Reply q.context [] q.before q.test q.demand q.proof q.after q.visits) →
      Execution Γ a b s w t (i :: ids)

inductive Reply :
    List TypeExpr → List TypeExpr → Bindings → Test → Demand → Witness → Bindings → List P.Site → Prop
  | fresh {Γ Ω before after x term} :
      after ∈ (Inspection.fresh before x term).results →
      Reply Γ Ω before (.fresh x term) .fresh (.base after) after []
  | relation {Γ Ω before after j args types} :
      after ∈ readRelation P j args before →
      (∃ values, args.offer after = some values ∧ List.Forall₂ (J (Ω ++ Γ)) values types) →
      Reply Γ Ω before (.relation j args) (.relation types) (.base after) after []
  | call {Γ Ω Δ a b before after matched names depth scope input output request reply proof visits} :
      fits Ω depth scope Δ a b →
      send before names after input = some request →
      Execution (Δ ++ Γ) a b request proof reply visits →
      matched ∈ ScopedPatterns.ReturnPattern.read (enter before names after) reply output →
      receive before names matched after = some after →
      Reply Γ Ω before (.solve names (.step depth scope input output)) (.call Δ a b)
        (.premiseStep proof reply matched after) after visits
  | each {Γ Ω Λ depth before c x a k elements body d proofs visits} :
      before.lookup c = some (.collection k elements none) →
      compatible Ω Λ depth →
      Members Γ (nested Ω Λ) Λ before x a body d elements proofs visits →
      Reply Γ Ω before (.each depth c x body) (.each Λ a d) (.forAll proofs) before visits

inductive Members :
    List TypeExpr → List TypeExpr → List TypeExpr → Bindings → String → TypeExpr → Test → Demand → List Pattern →
    List Witness → List P.Site → Prop
  | nil {Γ Ω Λ before x a body d} : Members Γ Ω Λ before x a body d [] [] []
  | cons {Γ Ω Λ before x a body d element elements proof proofs result first rest} :
      J (Λ ++ Γ) element a →
      Reply Γ Ω (bindParameter before x element) body d proof result first →
      Members Γ Ω Λ before x a body d elements proofs rest →
      Members Γ Ω Λ before x a body d (element :: elements) (proof :: proofs) (first ++ rest)
end

def Valid (q : Fact P.Site) : Prop :=
  Reply P J q.context [] q.before q.test q.demand q.proof q.after q.visits

variable {P J}

theorem execution_iff {Γ a b s w t ids} :
    Execution P J Γ a b s w t ids ↔ Fires P J Γ a b s w t ids := by
  constructor
  · intro step
    refine Execution.rec
      (motive_1 := fun Γ a b s w t ids _ => Fires P J Γ a b s w t ids)
      (motive_2 := fun Γ Ω bs p d w last ids _ => Performs P J Γ Ω bs p d w last ids)
      (motive_3 := fun Γ Ω Λ bs x a body d es ws ids _ => Traverse P J Γ Ω Λ bs x a body d es ws ids)
      ?_ (fun h => .fresh h) (fun h ok => .relation h ok)
      (fun fit sent _ got merged child => .call fit sent child got merged)
      (fun found share _ children => .each found share children)
      .nil (fun ok _ _ head tail => .cons ok head tail) step
    intro Γ a b s w t i ids rows observed _ valid
    obtain ⟨p, input, output, ok, reads⟩ := recover observed
    cases input
    cases output
    exact .rule i p.start (List.mem_of_getElem? ok.1) p.ready
      (p.ports.sequence fun q h => valid q (reads q h)) ok.2 p.finish
  · intro step
    refine Fires.rec
      (motive_1 := fun Γ a b s w t ids _ => Execution P J Γ a b s w t ids)
      (motive_2 := fun Γ Ω bs p d w last ids _ => Reply P J Γ Ω bs p d w last ids)
      (motive_3 := fun Γ Ω Λ bs x a body d es ws ids _ => Members P J Γ Ω Λ bs x a body d es ws ids)
      (motive_4 := fun Γ locals bs ps ds ws last ids _ =>
        ∃ facts : List (Fact P.Site), Wiring J Γ locals bs ps ds facts ws last ids ∧
          ∀ q ∈ facts, Valid P J q)
      ?_ (fun h => .fresh h) (fun h ok => .relation h ok)
      (fun fit sent _ got merged child => .call fit sent child got merged)
      (fun found share _ children => .each found share children)
      .nil (fun ok _ _ head tail => .cons ok head tail)
      (fun filled => ⟨[], .nil filled, by simp⟩) ?_ step
    · intro i Γ s t initial final proofs visits start matched ready _ produced finish supplied
      obtain ⟨facts, wiring, valid⟩ := supplied
      obtain ⟨j,hj,hmatch⟩ := List.mem_iff_getElem.mp matched
      refine .fire (rows := facts) (observed_iff.mpr ?_) valid
      exact ⟨⟨_, _, _, _, _, facts, _, _, start, j, ready, wiring, finish⟩,
        rfl, rfl, ⟨(List.getElem?_eq_getElem hj).trans (congrArg some hmatch), produced⟩, fun {_} mem => mem⟩
    · intro Γ locals before middle after p ps d ds proof proofs first rest _ ready _ tested supplied
      obtain ⟨facts, wiring, valid⟩ := supplied
      exact ⟨_, .cons ready wiring, List.forall_mem_cons.mpr ⟨tested, valid⟩⟩

/-- Each contraction uses one native firing with a finite supply of
answers. Each recursive answer in that supply has its own derivation. -/
theorem fires_iff {Γ a b s w t ids} :
    Fires P J Γ a b s w t (i :: ids) ↔
      ∃ rows, (∀ q ∈ rows, Valid P J q) ∧
        Observed P J i (.request Γ a s) (.answer b w t (i :: ids)) rows := by
  rw [← execution_iff]
  constructor
  · rintro ⟨hit, supplied⟩
    exact ⟨_, supplied, hit⟩
  · rintro ⟨_, supplied, hit⟩
    exact .fire hit supplied

/-- Each named formation and each local witness in the source trace
can be recovered from the firing at the same compiled occurrence. -/
theorem trace_iff {l : LanguageDef.Source} {S : TypedOccurrences.Sites l} {env : RelationEnv}
    {i : S.Site} {Γ a b s w t ids} :
    (∃ tr : TypedOccurrences.WithTyping.Trace env l S J Γ a b s w t,
      visits tr = i :: ids) ↔
    ∃ rows, (∀ q ∈ rows, Valid (compile env S) J q) ∧
      Observed (compile env S) J i (.request Γ a s) (.answer b w t (i :: ids)) rows :=
  exact_trace.symm.trans fires_iff

#print axioms observed_iff
#print axioms monotone
#print axioms needs_answers
#print axioms execution_iff
#print axioms fires_iff
#print axioms trace_iff

end Contraction
end Mettapedia.GSLT.Compilation.Correctness.TypedFirings

namespace Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading.ObjectProgram

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open DependentJudgments
open ModuleGrammar (Files Reader)
open TypedFirings (compile)
open TypedFirings.Contraction (Valid Observed)

variable {files : Files Atom} {r : Reading files} {γ : r.Caller} {a b : Term γ.depth}
  (p : r.ObjectProgram) (q : r.Boundary γ a b) (env : Engine.RelationEnv)
  (domain : Objects.Domain) (s : Pattern) (w : Witness) (t : Pattern) (data : List p.Offer)

/-- The selected applications all use the same compiled program. A caller
can contribute premise answers without changing its rules or their sites. -/
def Admission (v : r.Supply γ) : Prop :=
  let J := Objects.typing r.language.entry γ.context domain p.signature
  ∃ (i : p.Visit) (rest : List p.Visit),
    (i :: rest).map ResolvedCollections.Visit.offer = data ∧
    ∃ rows, (∀ fact ∈ rows, Valid (compile (v.provider env) p.sites) J fact) ∧
      Observed (compile env p.sites) J i (.request q.context.reverse q.input s)
        (.answer q.output w t (i :: rest)) rows

theorem executed_iff_admission (v : r.Supply γ) :
    p.Executed q env domain v s w t data ↔ p.Admission q env domain s w t data v := by
  constructor
  · rintro ⟨vs, firing, order⟩
    cases vs with
    | nil => exact (TypedFirings.Contraction.has_site firing rfl).elim
    | cons i rest =>
      obtain ⟨table, sound, used⟩ := TypedFirings.Contraction.fires_iff.mp firing
      exact ⟨i, rest, order, table, sound, used⟩
  · rintro ⟨i, rest, order, table, sound, used⟩
    exact ⟨i :: rest, TypedFirings.Contraction.fires_iff.mpr ⟨table, sound, used⟩, order⟩

theorem source_iff_admission :
    p.Source q env domain s w t data ↔
      Nonempty (Object (γ := γ) s a) ∧ Nonempty (Object (γ := γ) t b) ∧
      ∃ v, p.Admission q env domain s w t data v := by
  rw [← p.event_iff]
  constructor
  · rintro ⟨v, z, rfl, rfl, rfl⟩
    exact ⟨⟨z.input⟩, ⟨z.output⟩, v, (p.executed_iff_admission ..).mp z.checked⟩
  · rintro ⟨⟨start⟩, ⟨finish⟩, v, hit⟩
    exact ⟨v, ⟨start, w, t, finish, data, (p.executed_iff_admission ..).mpr hit⟩, rfl, rfl, rfl⟩

/-- Finite discovery in the authored reader and its search is equivalent
to parsing, endpoint formation and a native firing with recursive evidence. -/
theorem discovery_iff_admission (h : Objects.Advice) (R : Reader) (input : Files String) :
    (∃ n tree, (tree,⟨files,r⟩) ∈ R.enumerate input choose n ∧
      r.objects = .ok p ∧ r.boundary γ a b = some q ∧
      ∃ k, ∃ z ∈ p.explore q env domain h s k,
        z.2.proof = w ∧ z.2.target = t ∧ z.2.data = data) ↔
      R.Parses input files ∧
      Nonempty (Object (γ := γ) s a) ∧ Nonempty (Object (γ := γ) t b) ∧
      ∃ v, p.Admission q env domain s w t data v := by
  rw [p.from_source, p.source_iff_admission]

#print axioms source_iff_admission
#print axioms discovery_iff_admission

end Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading.ObjectProgram

/-! ## Shared answers at one stage of a filtered diagram -/

namespace Mettapedia.GSLT.Compilation.Correctness

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open TypedFirings TypedFirings.Contraction
open IndexedOperational IndexedOperational.OperationalColimits

namespace TypedFirings.Contraction

variable {l : LanguageDef.Source} {S : TypedOccurrences.Sites l} {J : Typing}
  {env : RelationEnv} {us vs : List RelationReads.Use}

/-- Extra provider answers preserve the same tuple choice, including the
bindings returned by the scoped match. -/
theorem read_more (inc : us ⊆ vs) {name columns bs after}
    (read : after ∈ readRelation (compile (RelationReads.extend env us) S) name columns bs) :
    after ∈ readRelation (compile (RelationReads.extend env vs) S) name columns bs := by
  obtain ⟨tuple, chosen, hit⟩ := List.mem_flatMap.mp read
  refine List.mem_flatMap.mpr ⟨tuple, ?_, hit⟩
  unfold ScopedPatterns.Columns.read at chosen ⊢
  cases offer : columns.offer bs with
  | none => simp [offer] at chosen
  | some terms =>
    simp only [offer] at chosen ⊢
    let u : RelationReads.Use := ⟨name,terms,tuple⟩
    exact (RelationReads.extend_iff (l := l) (env := env) vs u).mpr
      (((RelationReads.extend_iff (l := l) (env := env) us u).mp chosen).imp_right fun h => inc h)

/-- The same row, including its whole recursive evidence and selected
sites, remains valid when more answers are supplied. -/
theorem Valid.extend (inc : us ⊆ vs) {q : Fact S.Site}
    (h : Valid (compile (RelationReads.extend env us) S) J q) :
    Valid (compile (RelationReads.extend env vs) S) J q := by
  let Q := compile (RelationReads.extend env vs) S
  refine Reply.rec (P := compile (RelationReads.extend env us) S) (J := J)
    (motive_1 := fun Γ a b s w t ids _ => Execution Q J Γ a b s w t ids)
    (motive_2 := fun Γ Ω bs p d w last ids _ => Reply Q J Γ Ω bs p d w last ids)
    (motive_3 := fun Γ Ω Λ bs x a body d es ws ids _ => Members Q J Γ Ω Λ bs x a body d es ws ids)
    (fun fired _ good => .fire fired good) (fun ok => .fresh ok)
    (fun found ready => .relation (read_more (S := S) (env := env) inc found) ready)
    (fun fit sent _ got merged child => .call fit sent child got merged)
    (fun found share _ children => .each found share children)
    .nil (fun ok _ _ head tail => .cons ok head tail) h

end TypedFirings.Contraction

namespace DependentGuardStageTransport.SharedStage

open DependentJudgments

variable {n : ℕ} (A : SharedStage n)

abbrev Rows := List (Fact A.program.Visit)
abbrev judge := Objects.typing A.reading.language.entry A.context A.domain A.program.signature

abbrev Uses := List RelationReads.Use

def EqualWith (us : Uses) (x y : A.State) :=
  x.sort = y.sort ∧ A.Convertible x.ty y.ty ∧
  (ResolvedEquations.equality A.reading.entry.literals A.program.reading
    (RelationReads.extend A.env us)).r x.term y.term

theorem EqualWith.extend {A : SharedStage n} {us vs : Uses} {x y : A.State}
    (inc : us ⊆ vs) (h : A.EqualWith us x y) : A.EqualWith vs x y := by
  refine ⟨h.1,h.2.1,resolvedEquality_mono_env ?_ h.2.2⟩
  intro rel args tuple ht
  simp only [RelationReads.extend, List.mem_append, List.mem_filterMap] at ht ⊢
  exact ht.imp_right fun ⟨u,mem,hit⟩ => ⟨u,inc mem,hit⟩

def Supplied (us : Uses) (rows : A.Rows) :=
  (∀ u ∈ us, A.reading.grant A.caller u) ∧
  ∀ q ∈ rows, Valid (compile (RelationReads.extend A.env us) A.program.sites) A.judge q

def FiresIn (us : Uses) (rows : A.Rows) (x y : A.State) :=
  ∃ (s t : A.State), A.EqualWith us x s ∧ A.EqualWith us t y ∧
    ∃ (i : A.program.Visit) (w : Witness) (ids : List A.program.Visit),
      Observed (compile A.env A.program.sites) A.judge i (.request A.callerTypes.reverse s.sort s.term)
        (.answer t.sort w t.term (i :: ids)) rows

theorem step_iff_firesIn (x y : A.State) :
    A.Step x y ↔ ∃ us rows, A.Supplied us rows ∧ A.FiresIn us rows x y := by
  constructor
  · rintro ⟨s,t,⟨sx,tx,left,authl,eqx⟩,⟨w,data,src⟩,⟨sy,ty,right,authr,eqy⟩⟩
    obtain ⟨_,_,v,i,ids,_,rows,valid,fired⟩ :=
      (A.program.source_iff_admission (A.boundary s t) A.env A.domain s.term w t.term data).mp src
    let used := v.answers.map (·.use)
    have auth := (A.reading.batch A.caller used).mp ⟨v.answers,rfl,v.approved⟩
    have before : A.EqualWith left x s := ⟨sx,tx,eqx⟩
    have after : A.EqualWith right t y := ⟨sy,ty,eqy⟩
    refine ⟨left ++ used ++ right, rows, ⟨?_,?_⟩,s,t,
      before.extend (fun {_} h => List.mem_append_left _ (List.mem_append_left _ h)),
      after.extend (fun {_} h => List.mem_append_right _ h),i,w,ids,fired⟩
    · simp only [List.forall_mem_append]
      exact ⟨⟨authl,auth⟩,authr⟩
    · exact fun q h => Valid.extend (S := A.program.sites) (env := A.env) (us := used)
        (fun {_} m => List.mem_append_left _ (List.mem_append_right _ m)) (valid q h)
  · rintro ⟨us,rows,⟨auth,valid⟩,s,t,⟨sx,tx,eqx⟩,⟨sy,ty,eqy⟩,i,w,ids,fired⟩
    obtain ⟨ctx,checked⟩ := (A.reading.submitted_iff A.caller).mpr A.ready
    obtain ⟨ps,rfl,good⟩ := (A.reading.batch A.caller us).mpr auth
    let data := (i :: ids).map ResolvedCollections.Visit.offer
    refine ⟨s,t,⟨sx,tx,_,auth,eqx⟩,⟨w,data,?_⟩,⟨sy,ty,_,auth,eqy⟩⟩
    exact (A.program.source_iff_admission (A.boundary s t) A.env A.domain s.term w t.term data).mpr
      ⟨(Objects.formed_iff ..).mpr s.formed,(Objects.formed_iff ..).mpr t.formed,
        ⟨ctx,checked,ps,good⟩,i,ids,rfl,rows,valid,fired⟩

universe u v
variable {E : Type u} [Finite E]

/-- The caller provides one approved list of answers. All edges
use the same program and read from the same finite table. -/
def Realizes (x y : E → A.State) :=
  ∃ (v : A.reading.Supply A.caller) (rows : A.Rows),
    (∀ q ∈ rows, Valid (compile (v.provider A.env) A.program.sites) A.judge q) ∧
    ∀ e, A.FiresIn (v.answers.map (·.use)) rows (x e) (y e)

/-- Concatenating the evidence keeps every occurrence, even if different
requests supply equal rows. Both lists use the same order of requests. -/
theorem merge {uses : E → Uses} {tables : E → A.Rows}
    (supplied : ∀ e, A.Supplied (uses e) (tables e)) :
    ∃ (v : A.reading.Supply A.caller) (es : List E), es.Nodup ∧ (∀ e, e ∈ es) ∧
      v.answers.map (·.use) = es.flatMap uses ∧
      A.Supplied (v.answers.map (·.use)) (es.flatMap tables) := by
  classical
  let _ := Fintype.ofFinite E
  let es := (Finset.univ : Finset E).toList
  have approved : ∀ u ∈ es.flatMap uses, A.reading.grant A.caller u := by
    intro u hu
    obtain ⟨e,_,found⟩ := List.mem_flatMap.mp hu
    exact (supplied e).1 u found
  obtain ⟨ctx,checked⟩ := (A.reading.submitted_iff A.caller).mpr A.ready
  obtain ⟨ps,same,good⟩ := (A.reading.batch A.caller _).mpr approved
  refine ⟨⟨ctx,checked,ps,good⟩,es,Finset.nodup_toList _,by simp [es],same,?_⟩
  change A.Supplied (ps.map (·.use)) _
  rw [same]
  refine ⟨approved,fun q hq => ?_⟩
  obtain ⟨e,_,seen⟩ := List.mem_flatMap.mp hq
  have inc : uses e ⊆ es.flatMap uses :=
    fun {_} h => List.mem_flatMap.mpr ⟨e,by simp [es],h⟩
  exact Valid.extend (S := A.program.sites) (env := A.env) inc ((supplied e).2 q seen)

/-- Merge the proofs of all requests into a single approved supply
for both endpoint conversions and the recursive read derivations. -/
theorem together (x y : E → A.State) :
    (∀ e, A.Step (x e) (y e)) ↔ A.Realizes x y := by
  constructor
  · intro step
    choose uses tables supplied run using fun e => (A.step_iff_firesIn ..).mp (step e)
    obtain ⟨v,es,_,all,same,_,valid⟩ := A.merge supplied
    refine ⟨v,es.flatMap tables,valid,fun e => ?_⟩
    obtain ⟨a,b,left,right,i,w,ids,fired⟩ := run e
    have inc {α : Type} (f : E → List α) : f e ⊆ es.flatMap f :=
      fun {_} h => List.mem_flatMap.mpr ⟨e,all e,h⟩
    rw [same]
    exact ⟨a,b,left.extend (inc uses),right.extend (inc uses),i,w,ids,
      Contraction.monotone (inc tables) fired⟩
  · rintro ⟨v,rows,valid,steps⟩ e
    have auth := (A.reading.batch A.caller (v.answers.map (·.use))).mp ⟨v.answers,rfl,v.approved⟩
    exact (A.step_iff_firesIn ..).mpr ⟨_,rows,⟨auth,valid⟩,steps e⟩

variable {V : Type v} (X : IndDiagram (SharedStage n)) (atSite : V → X.I)
  (x : ∀ v, (X.F.obj (atSite v)).State) (src dst : E → V)

/-- A finite diagram of requests uses one common stage, one leg from
each origin, one approved supply and one read-only table. Each edge
selects its own rule occurrence and representatives modulo equations. -/
def Batch :=
  ∃ (j : X.I) (legs : ∀ i, i ∈ Set.range atSite → (i ⟶ j)),
    let arrived := fun v => (X.F.map (legs _ (Set.mem_range_self v))).mapState (x v)
    (X.F.obj j).Realizes (fun e => arrived (src e)) (fun e => arrived (dst e))

theorem common_iff [Finite V] :
    (∀ e, (indAmbient X).Step
      (inject (X.F ⋙ sharedOperational n) _ (x (src e)))
      (inject (X.F ⋙ sharedOperational n) _ (x (dst e)))) ↔ Batch X atSite x src dst := by
  apply Iff.trans (simultaneous (X.F ⋙ sharedOperational n) atSite x src dst (fun _ => .contraction))
  exact exists_congr fun j => exists_congr fun legs =>
    together (X.F.obj j)
      (fun e => (X.F.map (legs _ (Set.mem_range_self (src e)))).mapState (x (src e)))
      (fun e => (X.F.map (legs _ (Set.mem_range_self (dst e)))).mapState (x (dst e)))

/-- For any ind-morphism, one representative of the common stage
suffices for the entire graph, even if the image identifies vertices.
No choice of target stage or lifting of new transitions is assumed. -/
theorem carry_batch {Y : IndDiagram (SharedStage n)} (f : X.value ⟶ Y.value)
    (given : Batch X atSite x src dst) :
    ∃ (j : Y.I) (z : V → (Y.F.obj j).State),
      (∀ v, (indCarry f).mapTerm
        (inject (X.F ⋙ sharedOperational n) (atSite v) (x v)) =
          inject (Y.F ⋙ sharedOperational n) j (z v)) ∧
      (Y.F.obj j).Realizes (fun e => z (src e)) (fun e => z (dst e)) := by
  obtain ⟨i,legs,all⟩ := given
  obtain ⟨j,a,rep⟩ := IndDiagram.exists_rep f i
  let atCommon := fun v => (X.F.map (legs _ (Set.mem_range_self v))).mapState (x v)
  refine ⟨j,fun v => a.mapState (atCommon v),?_,?_⟩
  · intro v
    rw [inject_along (X.F ⋙ sharedOperational n) (legs _ (Set.mem_range_self v)) (x v)]
    exact transport_inject (sharedOperational n) rep (atCommon v)
  · apply ((Y.F.obj j).together ..).mp
    exact fun e => a.mapStep (((X.F.obj i).together _ _).mpr all e)

#print axioms together
#print axioms common_iff
#print axioms carry_batch

end DependentGuardStageTransport.SharedStage
end Mettapedia.GSLT.Compilation.Correctness

/-! ## Source judgments, finite search and one common table -/

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation

open Mettapedia.OSLF.MeTTaIL Syntax Engine ReferenceStep
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open ModuleGrammar (Files)
open ContextualReduction (Judgment)
open ModuleReplay (record Offer)
open TypedFirings (compile typing visits)
open TypedFirings.Contraction (Valid Observed Fact)

namespace Declaration

variable (d : Declaration)

/-- All the requests share one free-variable environment. Each one
chooses its ambient binders, endpoint sorts and occurrence sequence. -/
structure Call where
  context : List TypeExpr
  input : TypeExpr
  output : TypeExpr
  subject : Pattern
  proof : Witness
  result : Pattern
  choices : List (Offer d.installation.receiver)

variable {d} (env : RelationEnv) (free : LanguageDef.WellSorted.FreeTypeContext)

abbrev code (d : Declaration) := compile env d.installation.receiver.sites
abbrev Rows (d : Declaration) := List (Fact d.installation.receiver.sites.Site)

def Call.sent (q : d.Call) (rows : d.Rows) :=
  ∃ (i : d.installation.receiver.Selection) (ids : List d.installation.receiver.Selection),
    d.source.Respects d.installation.receiver (i :: ids) ∧
    (i :: ids).map (record d.installation.receiver) = q.choices ∧
    Observed (code env d) (typing d.language free) i
      (.request q.context q.input q.subject)
      (.answer q.output q.proof q.result (i :: ids)) rows

def Call.check (q : d.Call) (level : ℕ) :=
  replayAt env ⟨free,q.context,q.input,q.output⟩ q.subject q.proof q.result d q.choices level

/-- From a chosen reading, the witnesses named in the file can be
checked at a finite level exactly when their ordered positions can
be supplied by a native contraction. -/
theorem Call.check_iff (q : d.Call) :
    (∃ h, q.check env free h) ↔
      ∃ rows : d.Rows, (∀ x ∈ rows, Valid (code env d) (typing d.language free) x) ∧
        q.sent env free rows := by
  simp only [Call.check, replayAt, ModuleReplay.verifySource_iff]
  constructor
  · rintro ⟨tr,respects,same⟩
    have fired := TypedFirings.issue tr
    cases h : visits tr with
    | nil => exact (TypedFirings.Contraction.has_site fired h).elim
    | cons i ids =>
      rw [h] at respects same fired
      obtain ⟨rows, valid, hit⟩ := TypedFirings.Contraction.fires_iff.mp fired
      exact ⟨rows,valid,i,ids,respects,same,hit⟩
  · rintro ⟨rows,valid,i,ids,respects,same,hit⟩
    obtain ⟨tr,h⟩ := (TypedFirings.Contraction.trace_iff
      (S := d.installation.receiver.sites) (env := env) (J := typing d.language free)
      (i := i) (Γ := q.context) (a := q.input) (b := q.output)
      (s := q.subject) (w := q.proof) (t := q.result) (ids := ids)).mpr ⟨rows,valid,hit⟩
    exact ⟨tr,by rw [h]; exact respects,by rw [h]; exact same⟩


def Call.allowed (q : d.Call) :=
  AuthoredFormation.Observed env free q.context q.input q.output q.subject q.proof q.result
    d.installation q.choices

theorem Call.allowed_iff (q : d.Call) :
    q.allowed env free ↔ ∃ n, q.check env free n = true :=
  (ModuleReplay.verifySource_iff d.installation.receiver env free q.context q.input q.output
    q.subject q.proof q.result d.source q.choices).symm

/-- All the listed source observations have a joint realization.
Each visit uses its own selected formation. -/
theorem native_iff {I : Type*} [Finite I] (qs : I → d.Call) :
    (∀ i, (qs i).allowed env free) ↔
      ∃ rows : d.Rows, (∀ x ∈ rows, Valid (code env d) (typing d.language free) x) ∧
        ∀ i, (qs i).sent env free rows := by
  classical
  constructor
  · intro source
    let _ := Fintype.ofFinite I
    choose tables valid sent using fun i =>
      ((qs i).check_iff env free).mp (((qs i).allowed_iff env free).mp (source i))
    let all := (Finset.univ : Finset I).toList
    refine ⟨all.flatMap tables,?_,?_⟩
    · intro x mem
      obtain ⟨i,_,localMem⟩ := List.mem_flatMap.mp mem
      exact valid i x localMem
    · intro i
      obtain ⟨site,rest,kept,order,hit⟩ := sent i
      have sub : tables i ⊆ all.flatMap tables :=
        fun {_} h => List.mem_flatMap.mpr ⟨i,by simp [all],h⟩
      exact ⟨site,rest,kept,order,TypedFirings.Contraction.monotone sub hit⟩
  · rintro ⟨rows,valid,sent⟩ i
    exact ((qs i).allowed_iff env free).mpr (((qs i).check_iff env free).mpr ⟨rows,valid,sent i⟩)

variable (choices : Signatures) (text : String) (input : Files String) (pick : ApplicationPolicy)

/-- The grammar, complete tuple of parse choices, formation profiles and
addresses are fixed. Every finite family runs in a shared table in both
directions of this equivalence. Adding unrelated evidence cannot
invalidate any of these particular positive requests. -/
theorem from_files {I : Type*} [Finite I] (t : DeclaredImage) (qs : I → t.entry.Call) :
    (∃ n, ∀ k ≥ n, ∃ batch, atLevel choices env text input pick k = some batch ∧ t ∈ batch ∧
      ∀ i, (qs i).check env free k = true) ↔
    ReadingOf choices env text input pick t ∧
      ∃ rows : t.entry.Rows, (∀ x ∈ rows, Valid (code env t.entry) (typing t.entry.language free) x) ∧
        ∀ i, (qs i).sent env free rows := by
  rw [← native_iff]
  classical
  let _ := Fintype.ofFinite I
  constructor
  · rintro ⟨n,done⟩
    obtain ⟨batch,read,member,ok⟩ := done n le_rfl
    exact ⟨reading_of _ _ _ _ _ read member,fun i =>
      ((qs i).allowed_iff env free).mpr ⟨n,ok i⟩⟩
  · rintro ⟨reading,source⟩
    have replay (i : I) : ∃ n, ∀ k ≥ n, (qs i).check env free k = true := by
      obtain ⟨tr,respects,same⟩ := source i
      obtain ⟨n,done⟩ := ModuleReplay.verifySource_complete t.entry.installation.receiver
        env free (qs i).context (qs i).input (qs i).output (qs i).subject (qs i).proof
        (qs i).result t.entry.source tr respects
      rw [same] at done
      exact ⟨n,done⟩
    choose bounds checked using replay
    obtain ⟨n,available⟩ := cofinal _ _ _ _ _ reading
    refine ⟨max n (Finset.univ.sup bounds),fun k le => ?_⟩
    obtain ⟨batch,formed,here⟩ := available k (le_trans (le_max_left ..) le)
    exact ⟨batch,formed,here,fun i => checked i k
      (le_trans (Finset.le_sup (f := bounds) (Finset.mem_univ i)) (le_trans (le_max_right ..) le))⟩


/-- Start with a declaration and source conditions, before choosing a
parse or an emitted program. Any successful reading suffices. -/
theorem compile_iff {I : Type*} [Finite I] (qs : I → d.Call) :
    (Admits text input pick d.source ∧ d.submitted.signature ∈ choices d.source ∧
      ∀ i, (qs i).allowed env free) ↔
    ∃ p, ReadingOf choices env text input pick (present env Declaration.language p d) ∧
      ∃ rows : d.Rows, (∀ x ∈ rows, Valid (code env d) (typing d.language free) x) ∧
        ∀ i, (qs i).sent env free rows := by
  rw [native_iff]
  constructor
  · rintro ⟨⟨fmt,decoded,source⟩,chosen,valid⟩
    obtain ⟨p,h⟩ := (fmt.parser.entry_iff _ _ _).mpr source
    exact ⟨p,⟨⟨fmt,decoded,h⟩,chosen,rfl⟩,valid⟩
  · rintro ⟨p,⟨⟨fmt,decoded,source⟩,chosen,_⟩,valid⟩
    exact ⟨⟨fmt,decoded,(fmt.parser.entry_iff ..).mp ⟨p,source⟩⟩,chosen,valid⟩

/-- All visits erase to the same raw schematic witness on the emitted
program, for every choice of focus decomposition. -/
theorem erase {t : DeclaredImage} {q : t.entry.Call} {rows : t.entry.Rows}
    (reading : ReadingOf choices env text input pick t)
    (valid : ∀ x ∈ rows, Valid (code env t.entry) (typing t.entry.language free) x)
    (hit : q.sent env free rows) (order : ℕ → Bool) :
    ScopedContexts.fires .presentation order t.program q.subject q.proof q.result ∧
      StepValid env t.entry.language q.subject q.proof q.result ∧
      ReferenceStep.checkStep env t.entry.language q.subject q.proof = some q.result ∧
      LanguageDef.WellSorted.HasType t.entry.language free q.context q.subject q.input ∧
      LanguageDef.WellSorted.HasType t.entry.language free q.context q.result q.output := by
  obtain ⟨n,all⟩ := (from_files env free choices text input pick t (fun _ : Unit => q)).mpr
    ⟨reading,rows,valid,fun _ => hit⟩
  obtain ⟨output,known,used,replayed⟩ := all n le_rfl
  exact observed_step choices env text input pick ⟨free,q.context,q.input,q.output⟩
    q.subject q.proof q.result known used order (data := q.choices) (replayed ())

#print axioms compile_iff
#print axioms native_iff
#print axioms erase

#print axioms Call.check_iff
#print axioms from_files

end Declaration

open AuthoredFormation (Plan)
variable (env : Engine.RelationEnv) (text : String) (input : Files String)
  (pick : ApplicationPolicy) (modes : List Selection)

open LanguageDef.WellSorted (FreeTypeContext)

/-- The observer can select exact ordered receipts, including their
overloads and repetitions, or forget any part of them. -/
theorem source_native_iff (e : ModuleGrammar.Entry) (free : FreeTypeContext)
    {I : Type*} [Finite I] (scope : I → List TypeExpr) (a b : I → TypeExpr)
    (x y : I → Pattern) (w : I → Witness)
    (accept : ∀ {l : LanguageDef.Source} (R : TypedOccurrenceReader.Reading l), I → List (Offer R) → Prop) :
    (Admits text input pick e ∧ ∃ s ∈ signatures modes e,
      ∃ (p : Plan e s.proposals) (h : p.Formed), ∀ i,
        ∃ tr : TypedOccurrences.Trace env p.language (p.receiver s.origin h).sites
            free (scope i) (a i) (b i) (x i) (w i) (y i),
          e.Respects (p.receiver s.origin h) (TypedFirings.visits tr) ∧
          accept (p.receiver s.origin h) i ((TypedFirings.visits tr).map
            (ModuleReplay.record (p.receiver s.origin h)))) ↔
    ∃ t : DeclaredImage, t.entry.source = e ∧
      ReadingOf (signatures modes) env text input pick t ∧
      ∃ (rows : t.entry.Rows) (uses : I → List (Offer t.entry.installation.receiver)),
        (∀ r ∈ rows, Valid (Declaration.code env t.entry) (TypedFirings.typing t.entry.language free) r) ∧
        ∀ i, accept t.entry.installation.receiver i (uses i) ∧
          Declaration.Call.sent (d := t.entry) env free
            ⟨scope i,a i,b i,x i,w i,y i,uses i⟩ rows := by
  let admits : ∀ s, AuthoredFormation.Installation s → Prop := fun s c =>
    ∀ i, ∃ data, accept c.receiver i data ∧
      AuthoredFormation.Observed env free (scope i) (a i) (b i) (x i) (w i) (y i) c data
  refine Iff.trans ?_ ((installation_from_files env text input pick modes e admits).trans ?_)
  · apply and_congr_right
    intro _
    refine exists_congr fun s => and_congr_right fun _ => exists_congr fun p => exists_congr fun h => ?_
    constructor
    · intro seen i
      obtain ⟨tr,respects,kept⟩ := seen i
      exact ⟨_,kept,tr,respects,rfl⟩
    · intro seen i
      obtain ⟨data,kept,tr,respects,same⟩ := seen i
      exact ⟨tr,respects,same.symm ▸ kept⟩
  · refine exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => ?_
    let request (uses : I → List (Offer t.entry.installation.receiver)) (i : I) : t.entry.Call :=
      ⟨scope i,a i,b i,x i,w i,y i,uses i⟩
    constructor
    · intro seen
      choose uses kept observed using seen
      obtain ⟨rows,valid,fired⟩ := (Declaration.native_iff env free (request uses)).mp observed
      exact ⟨rows,uses,valid,fun i => ⟨kept i,fired i⟩⟩
    · rintro ⟨rows,uses,valid,fired⟩ i
      exact ⟨uses i,(fired i).1,(Declaration.native_iff env free (request uses)).mpr
        ⟨rows,valid,fun k => (fired k).2⟩ i⟩

#print axioms source_native_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation
