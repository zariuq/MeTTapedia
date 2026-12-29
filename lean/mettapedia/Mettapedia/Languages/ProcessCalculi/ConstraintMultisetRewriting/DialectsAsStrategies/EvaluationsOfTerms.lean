module

public import Mettapedia.GSLT.LanguageDef.PartlyKnownTerms
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.EvaluatorOfCalls

/-!
# A search that evaluates its calls

The parts put together: a search that runs any program over terms of first order, and tries, at any
call it likes, to evaluate this call as a function. It reads the call off the store, runs the
evaluator, copies what has to be copied, binds the results, and goes on. If the evaluator declines,
or its time is up, the search makes the call itself.

## What is proved

* `tryNext_right`: whatever somebody proposes for the next call, how it is read, how deep the
  evaluator may go and how long the copying takes, what comes of it is an evaluation in the sense of
  `EvaluationAt`, if the call is read in the right way.
* `placesOf_readAs`: for terms of first order a call can always be read in the right way: as places
  for results the variables that occur only once in it, and the rest as far as it goes, with its
  variables as the unknown parts.
* `decides_terms`, `computes_terms`: a test or a primitive may be done on values that are known in
  part, if it comes out the same, and without an error, for all values of the unknown parts. The
  functions of `termInsight` do this for closed arguments.
* `CallIndex.Right`: what an index has to fulfil. It may leave out only clauses that the call does
  not match, and what is left may cost only so much for one call. If more is left, the call is not
  evaluated. `matchingClauses_right`: such an index exists for every program and every bound.
* `CallIndex.Right.inspecting`: refutations may inspect the calls of all procedures that nobody can
  change (`Fixed`), as many of them one within another as one likes; the bound grows with this depth.
* `decides_unbound`: a test on an unbound variable that occurs nowhere else is decided, if it comes to
  the same for every variable. So one may ask whether something is a variable, a number, or an atom.
* **`evaluated_program`**, `evaluated_program_ends`, `evaluated_program_shows`: for every program,
  every query, every choice of the calls that are tried, every depth and every cost of copying, the
  search with evaluations shows the same answers as the search without, in the same order and
  number, and has the same end. All its work together is at most `b + (pace + share + step) * m`
  units of time for `m` steps of the search alone, where `b` is what the account holds in the
  beginning. The choices may depend on a memory of all that has happened before.

## What is assumed

Primitives and tests read their arguments through the store and do not see the names of variables
(`TermGoals.Blind`). The program does not change while the query runs; for programs that change, see
`evaluations_simulate`, where this is a condition on each call.

## What is not covered

Goals that wait for a variable. How long the index itself takes to find the clauses: it is counted
as part of the first unit of work, so it has to be found in constant time, or by what the call knows
of its arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies
  (TemplateLanguage StoreAlgebra instArgs unifyAll)
open Mettapedia.GSLT.LanguageDef.DestinationPassing (ExactStore TermValues)
open Mettapedia.Machines.CreditSimulation
  (Machine Simulates GoesOnFor Tariff Attempt WithAccount Covers)
open Search.Commitment

/-! ## The evaluator beside a search -/

section Trials

variable {Term Store Rel Op ε : Type} {L : TemplateLanguage Term} {S : StoreAlgebra Term Store Op}
  {X : ExactStore S}

/-- **First copy, then work, then copy again**: `before`, `work` and `after` units of time. -/
def timed {A : Type} (before work after : ℕ) (result : Option (A × ℕ)) : Attempt A where
  work := (before + work + after : ℕ)
  copied i := min i before + min (i - (before + work)) after
  result := result

/-- At each moment the time was used for copying and for work. -/
theorem timed_inTime {before work after i : ℕ} (le : (i : ℕ∞) ≤ (before + work + after : ℕ)) :
    i ≤ work + (min (i + 1) before + min (i + 1 - (before + work)) after) := by
  have le' : i ≤ before + work + after := Nat.cast_le.mp le
  omega

/-- **How a call is to be evaluated**: how it is read (`parts`, `places`), how deep the evaluator may
go, and how long it takes to copy the inputs and the results. If it finds something out, `claimed`
steps count as saved, or as many as were saved, if these are fewer. -/
structure Trial (L : TemplateLanguage Term) : Type where
  size : ℕ
  parts : Fin size → Term
  places : List (Option (L.Tmpl size))
  depth : ℕ
  before : ℕ
  after : ℕ
  claimed : ℕ

/-- **What is asked of a call** at the node `u`, if the goals `K` come after it: its first answer, if
a commitment comes next to a scope in which the call is; otherwise its only answer. -/
def askedAt (u : List ℕ) : List (Pending (Atom Rel Op Term) (List ℕ)) → Demand
  | .commit s :: _ => if s <+: u then .first else .only
  | _ => .only

/-- **Where the search is after the call**, if `σ` is the store then. If only the first answer was
asked for, the commitment has been made. -/
def afterCall (found : List Store) (u : List ℕ) (σ : Store)
    (rest : Waiting (Branch (Atom Rel Op Term) Store) Store) (raised : Option ε) :
    List (Pending (Atom Rel Op Term) (List ℕ)) → PrologState Term Store Rel Op ε
  | .commit s :: K =>
      if s <+: u then
        ⟨found, (u, .inr ⟨K, σ⟩) :: rest.filter (fun e => !addresses.covers s e.1), raised⟩
      else ⟨found, (u, .inr ⟨.commit s :: K, σ⟩) :: rest, raised⟩
  | K => ⟨found, (u, .inr ⟨K, σ⟩) :: rest, raised⟩

/-! ### Which clauses are tried -/

/-- **What is tried for a call**, after the answers `found`, if it is read as templates over `k` parts:
some clauses of the procedure; or nothing, and then such calls are not evaluated. And the same for a
call that is only inspected in a refutation (`ClauseIndex`). -/
abbrev CallIndex (L : TemplateLanguage Term) (Store Rel Op : Type) : Type :=
  List Store → (k : ℕ) → ClauseIndex L Rel Op k

/-- What an index gives after the answers `found`, said of the values that the templates have. -/
abbrev CallIndex.tries (index : CallIndex L Store Rel Op) (V : TermValues L X) (found : List Store)
    (k : ℕ) : ClausesTried Rel (Fin k → V.Value) V := (index found k).tries V

variable [DecidableEq Rel]

/-- **An index is right** if it leaves out only clauses that the call does not match; if what it gives
for a call in a refutation is right at every later moment, too; and if the clauses that it gives cost
at most `bound`, with the calls in them that are inspected. -/
structure CallIndex.Right (index : CallIndex L Store Rel Op) (V : TermValues L X)
    (W : World L Store Rel Op ε (Text L Rel Op)) (bound : ℕ) : Prop where
  sifted : ∀ {found : List Store} {k : ℕ} {rel : Rel} {as : List (Option (L.Tmpl k))}
    {rules : List (Rule L (Text L Rel Op))}, (index found k).now rel as = some rules →
      Sifted V Set.univ (patternOf V as) (rulesOf (W.program found) rel) rules
  lasts : ∀ {found found' : List Store} {k : ℕ} {rel : Rel} {as : List (Option (L.Tmpl k))}
    {rules : List (Rule L (Text L Rel Op))}, found <+: found' →
      (index found k).lasting rel as = some rules → (W.errors found).unknown rel = none →
        (W.errors found').unknown rel = none ∧
          Sifted V Set.univ (patternOf V as) (rulesOf (W.program found') rel) rules
  short : ∀ (found : List Store) (k : ℕ), ∃ T,
    (∀ {rel as rules}, (index found k).now rel as = some rules → rulesCost rules ≤ T) ∧
      (∀ {rel as rules}, (index found k).lasting rel as = some rules → rulesCost rules ≤ T) ∧
        T * inspectCost T (index found k).depth ≤ bound

section Indexes

variable {V : TermValues L X} {W : World L Store Rel Op ε (Text L Rel Op)} {bound : ℕ}
  {index : CallIndex L Store Rel Op}

theorem CallIndex.Right.sifts (right : index.Right V W bound) (found : List Store) (k : ℕ) :
    Sifts V Set.univ (index.tries V found k) W found where
  now := by
    rintro rel _ rules ⟨as, rfl, given⟩
    exact right.sifted given
  lasting := by
    rintro found' later rel _ rules ⟨as, rfl, given⟩ known
    exact right.lasts later given known

theorem CallIndex.Right.within (right : index.Right V W bound) (found : List Store) (k : ℕ) :
    (index.tries V found k).Within bound := by
  obtain ⟨T, now, lasting, fits⟩ := right.short found k
  refine ⟨T, ⟨?_, ?_⟩, fits⟩
  · rintro rel _ rules ⟨as, -, given⟩
    exact now given
  · rintro rel _ rules ⟨as, -, given⟩
    exact lasting given

/-- Anybody may decide, on any ground, that some calls are not evaluated or inspected. -/
theorem CallIndex.Right.less {index' : CallIndex L Store Rel Op} (right : index.Right V W bound)
    (now : ∀ {found k rel as rules}, (index' found k).now rel as = some rules →
      (index found k).now rel as = some rules)
    (lasting : ∀ {found k rel as rules}, (index' found k).lasting rel as = some rules →
      (index found k).lasting rel as = some rules)
    (depth : ∀ found k, (index' found k).depth = (index found k).depth) :
    index'.Right V W bound where
  sifted given := right.sifted (now given)
  lasts later given known := right.lasts later (lasting given) known
  short found k := by
    obtain ⟨T, now', lasting', fits⟩ := right.short found k
    exact ⟨T, fun given => now' (now given), fun given => lasting' (lasting given),
      (depth found k).symm ▸ fits⟩

variable (W) (bound) in
/-- **All clauses of a procedure**, if they cost at most `bound`. A procedure with more or longer
clauses is not evaluated. -/
def allClauses : CallIndex L Store Rel Op := fun found _ =>
  { now := fun rel _ =>
      if rulesCost (rulesOf (W.program found) rel) ≤ bound then
        some (rulesOf (W.program found) rel)
      else none }

theorem allClauses_right : (allClauses W bound).Right V W bound where
  sifted := by
    intro found k rel as rules given
    simp only [allClauses] at given
    split at given
    · obtain rfl := Option.some.inj given
      exact .all _
    · cases given
  lasts _ given _ := nomatch (show (none : Option (List (Rule L (Text L Rel Op)))) = _ from given)
  short := by
    refine fun found k => ⟨bound, fun {rel as rules} given => ?_, fun given =>
      (nomatch (show (none : Option (List (Rule L (Text L Rel Op)))) = _ from given)),
        (Nat.mul_one bound).le⟩
    simp only [allClauses] at given
    split at given
    · next short =>
        obtain rfl := Option.some.inj given
        exact short
    · cases given

omit [DecidableEq Rel] in
/-- Fewer clauses cost less. -/
theorem rulesCost_sublist {rules rules' : List (Rule L (Text L Rel Op))}
    (fewer : rules.Sublist rules') : rulesCost rules ≤ rulesCost rules' := by
  induction fewer with
  | slnil => exact le_rfl
  | cons rule _ ih =>
      simp only [rulesCost]
      omega
  | cons_cons rule _ ih =>
      simp only [rulesCost]
      omega

/-- If the bound is as large as the text of the whole program, no procedure is left out. -/
theorem allClauses_whole {found : List Store}
    (enough : rulesCost ((W.program found).map Prod.snd) ≤ bound) (rel : Rel) (k : ℕ)
    (as : List (Option (L.Tmpl k))) :
    (allClauses W bound found k).now rel as = some (rulesOf (W.program found) rel) :=
  ite_eq_left ((rulesCost_sublist (List.filter_sublist.map _)).trans enough)

variable (W) (bound) in
/-- **Only the clauses whose head the call may match**, if these cost at most `bound`. So a table of
any length may be evaluated for the calls that match only a few of its facts, and is not evaluated
for the others. -/
def matchingClauses (I : List Store → (k : ℕ) → Insight L Rel Op k) : CallIndex L Store Rel Op :=
  fun found k =>
    { now := fun rel as =>
        if rulesCost ((rulesOf (W.program found) rel).filter ((I found k).mayMatch as)) ≤ bound then
          some ((rulesOf (W.program found) rel).filter ((I found k).mayMatch as))
        else none }

theorem matchingClauses_right {I : List Store → (k : ℕ) → Insight L Rel Op k}
    (right : ∀ found k, (I found k).Right V (W.errors found)) :
    (matchingClauses W bound I).Right V W bound where
  sifted := by
    intro found k rel as rules given
    simp only [matchingClauses] at given
    split at given
    · obtain rfl := Option.some.inj given
      exact (right found k).sifted as _
    · cases given
  lasts _ given _ := nomatch (show (none : Option (List (Rule L (Text L Rel Op)))) = _ from given)
  short := by
    refine fun found k => ⟨bound, fun {rel as rules} given => ?_, fun given =>
      (nomatch (show (none : Option (List (Rule L (Text L Rel Op)))) = _ from given)),
        (Nat.mul_one bound).le⟩
    simp only [matchingClauses] at given
    split at given
    · next short =>
        obtain rfl := Option.some.inj given
        exact short
    · cases given

variable (W) in
/-- **Nobody can change a procedure**: once it exists, it exists and has the same clauses at every later
moment. -/
def Fixed (rel : Rel) : Prop :=
  ∀ found found', found <+: found' → (W.errors found).unknown rel = none →
    (W.errors found').unknown rel = none ∧
      rulesOf (W.program found') rel = rulesOf (W.program found) rel

omit [DecidableEq Rel] in
/-- **The same index, and refutations may inspect calls** of the procedures that `fixed` names, `depth`
of them one within another. -/
def CallIndex.inspecting (index : CallIndex L Store Rel Op) (fixed : Rel → Bool) (depth : ℕ) :
    CallIndex L Store Rel Op := fun found k =>
  { now := (index found k).now
    lasting := fun rel as => if fixed rel = true then (index found k).now rel as else none
    depth := depth }

/-- **Refutations may inspect the calls of all procedures that nobody can change**, as deep as one
likes. The bound grows with the depth. -/
theorem CallIndex.Right.inspecting {T : ℕ} (right : index.Right V W T) {fixed : Rel → Bool}
    (unchanged : ∀ rel, fixed rel = true → Fixed W rel) {depth : ℕ}
    (enough : T * inspectCost T depth ≤ bound) : (index.inspecting fixed depth).Right V W bound where
  sifted given := right.sifted given
  lasts {found found' k rel as rules} later given known := by
    simp only [CallIndex.inspecting] at given
    split at given
    · next named =>
        obtain ⟨knownThen, same⟩ := unchanged rel named found found' later known
        exact ⟨knownThen, same.symm ▸ right.sifted given⟩
    · cases given
  short found k := by
    obtain ⟨T', now, -, fits⟩ := right.short found k
    have less : T' ≤ T := (Nat.le_mul_of_pos_right _ (inspectCost_pos ..)).trans fits
    refine ⟨T, fun given => (now given).trans less, fun {rel as rules} given => ?_, enough⟩
    simp only [CallIndex.inspecting] at given
    split at given
    · exact (now given).trans less
    · cases given

end Indexes

/-! ### The next goal -/

variable (S) (I : List Store → (k : ℕ) → Insight L Rel Op k) (index : CallIndex L Store Rel Op)
  (rate : ℕ)

omit [DecidableEq Rel] in
/-- **Try the next goal**, if it is the call of a procedure that exists, `trial` has a proposal, and
the index gives clauses for it. One unit of work of the evaluator takes `rate` units of time. -/
def tryNext (trial : PrologState Term Store Rel Op ε → Option (Trial L))
    (x : PrologState Term Store Rel Op ε) : Option (Attempt (PrologState Term Store Rel Op ε)) :=
  match x with
  | ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩ =>
      (trial ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩).bind fun t =>
        if (I found t.size).known rel = true then
          ((index found t.size).now rel t.places).map fun rules =>
            match (evaluator (I found t.size) .careful (index found t.size) t.depth).clauses true
                (askedAt u K) rules t.places with
            | .found m n (_, some outs) => timed t.before (rate * m) t.after
                ((unifyAll S (outputsOf t.places args) (resultTerms t.places outs t.parts) σ).map
                  fun σ' => (afterCall found u σ' rest raised K, min t.claimed (n + 1)))
            | .found m n (_, none) => timed t.before (rate * m) 0
                (some (⟨found, rest, raised⟩, min t.claimed (n + 1)))
            | .declined m _ => timed t.before (rate * m) 0 none
            | .interrupted m _ => timed t.before (rate * m) 0 none
        else none
  | _ => none

variable {S I index rate} {W : World L Store Rel Op ε (Text L Rel Op)} {V : TermValues L X}
  {query : List Term} {bound : ℕ} {trial : PrologState Term Store Rel Op ε → Option (Trial L)}

/-- **Whatever is proposed, what comes of it is right**, if the call is read in the right way and the
index is right. -/
theorem tryNext_right (right : ∀ found k, (I found k).Right V (W.errors found))
    (any : ∀ n, Fin n → V.Value) (steady : ∀ found, Steady W found)
    (indexed : index.Right V W bound)
    (read : ∀ {found : List Store} {u : List ℕ} {rel : Rel} {args : List Term}
      {K : List (Pending (Atom Rel Op Term) (List ℕ))} {σ : Store}
      {rest : Waiting (Branch (Atom Rel Op Term) Store) Store} {raised : Option ε} {t : Trial L},
      Orderly V query ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩ →
        trial ⟨found, (u, .inr ⟨.atom (.call rel args) :: K, σ⟩) :: rest, raised⟩ = some t →
          ReadAs V σ args t.parts t.places)
    {x : PrologState Term Store Rel Op ε} {a : Attempt (PrologState Term Store Rel Op ε)}
    (orderly : Orderly V query x) (tried : tryNext S I index rate trial x = some a) :
    EvaluationAt V W rate bound x a := by
  unfold tryNext at tried
  split at tried
  · next found u rel args K σ rest raised =>
      obtain ⟨t, chosen, tried⟩ := Option.bind_eq_some_iff.mp tried
      split at tried
      · next known =>
          obtain ⟨rules, given, rfl⟩ := Option.map_eq_some_iff.mp tried
          have reads := read orderly chosen
          have here : EvaluableAt V W bound (index.tries V found t.size) found rel args σ t.parts
              t.places rules :=
            ⟨reads, (right found t.size).known known, steady found, indexed.sifts found t.size,
              ⟨_, rfl, given⟩, indexed.within found t.size⟩
          have report := (evaluator_right (tries := index.tries V found t.size)
            (right found t.size) any (index found t.size).gives t.depth).clauses true
              (askedAt u K) rules t.places
          generalize (evaluator (I found t.size) .careful (index found t.size) t.depth).clauses true
            (askedAt u K) rules t.places = r at report ⊢
          cases r with
          | found m n result =>
              have earned : min t.claimed (n + 1) ≤ n + 1 := Nat.min_le_right ..
              obtain ⟨waits, result⟩ := result
              cases result with
              | none => exact .none here report earned fun i le => timed_inTime le
              | some outs =>
                  obtain ⟨σ', unified, -⟩ := Evaluates.binds reads report
                  simp only [unified, Option.map_some]
                  cases K with
                  | nil => exact .only here report unified earned fun i le => timed_inTime le
                  | cons p K =>
                      cases p with
                      | commit s =>
                          by_cases within : s <+: u
                          · simp only [askedAt, ite_eq_left within] at report
                            simp only [afterCall, ite_eq_left within]
                            exact .first here within report unified earned
                              fun i le => timed_inTime le
                          · simp only [askedAt, ite_eq_right within] at report
                            simp only [afterCall, ite_eq_right within]
                            exact .only here report unified earned fun i le => timed_inTime le
                      | _ => exact .only here report unified earned fun i le => timed_inTime le
          | declined m n =>
              exact .unfinished here fun i less => ⟨true, m, n, report, timed_inTime less.le⟩
          | interrupted m n =>
              exact .unfinished here fun i less => ⟨true, m, n, report, timed_inTime less.le⟩
      · cases tried
  · cases tried

end Trials

/-! ## Terms of first order -/

section Terms

open Mettapedia.Logic.LP
open Mettapedia.GSLT.LanguageDef.CompiledTwoSidedHeadProgram
open Mettapedia.GSLT.LanguageDef.PartlyKnownTerms
open Mettapedia.GSLT.LanguageDef.DestinationPassing (substitutionValues substitutionExact map_absorbs)
open UnificationRenaming (rename)
open VariantMatching (Occurs VariantBatch)

universe r

variable {σ : LPSignature.{0, 0, r, 0}} [DecidableEq σ.vars] [DecidableEq σ.constants]
  [DecidableEq σ.functionSymbols] {name : ℕ → σ.vars} {injective : Function.Injective name}
  {Rel Op ε : Type} {k : ℕ}

/-- **Primitives and tests that read terms**: what they come to, and which errors they raise, on
arguments that were read through the store. -/
structure TermGoals (σ : LPSignature.{0, 0, r, 0}) (Op ε : Type) : Type where
  value : Op → List (Term σ) → Option (Term σ)
  holds : Op → List (Term σ) → Option Bool
  primRaises : Op → List (Term σ) → Option ε
  testRaises : Op → List (Term σ) → Option ε

/-- **They do not see the names of variables**, and a primitive makes no new variable. -/
structure TermGoals.Blind (G : TermGoals σ Op ε) : Prop where
  value : ∀ op ps (names : σ.vars → σ.vars), Set.InjOn names {x | Occurs ps x} →
    G.value op (ps.map (rename names)) = (G.value op ps).map (rename names)
  old : ∀ op ps t, G.value op ps = some t → ∀ x ∈ t.freeVars, Occurs ps x
  holds : ∀ op ps qs, VariantBatch ps qs → G.holds op ps = G.holds op qs
  primRaises : ∀ op ps qs, VariantBatch ps qs → G.primRaises op ps = G.primRaises op qs
  testRaises : ∀ op ps qs, VariantBatch ps qs → G.testRaises op ps = G.testRaises op qs

variable (name) in
/-- The stores of terms: substitutions with the general unifier. -/
abbrev termStore (G : TermGoals σ Op ε) : StoreAlgebra (Term σ) (Subst σ × ℕ) Op :=
  substitutionStore name (fun op args store => G.value op (args.map store.1.applyTerm))
    fun op args store => G.holds op (args.map store.1.applyTerm)

variable (injective) in
/-- The values of terms. -/
abbrev termValues (G : TermGoals σ Op ε) : TermValues (headTemplates σ)
    (substitutionExact name (fun op args store => G.value op (args.map store.1.applyTerm))
      fun op args store => G.holds op (args.map store.1.applyTerm)) :=
  substitutionValues (fun op args store => G.value op (args.map store.1.applyTerm))
    (fun op args store => G.holds op (args.map store.1.applyTerm)) injective

/-- Which goals raise an error. -/
abbrev termErrors (G : TermGoals σ Op ε) (unknown : Rel → Option ε) :
    Errors (Term σ) (Subst σ × ℕ) Rel Op ε where
  prim op args store := G.primRaises op (args.map store.1.applyTerm)
  test op args store := G.testRaises op (args.map store.1.applyTerm)
  unknown := unknown

/-- A program that does not change. -/
abbrev termWorld (P : Program (headTemplates σ) Rel (Text (headTemplates σ) Rel Op))
    (G : TermGoals σ Op ε) (unknown : Rel → Option ε) :
    World (headTemplates σ) (Subst σ × ℕ) Rel Op ε (Text (headTemplates σ) Rel Op) :=
  ⟨fun _ => P, fun _ => termErrors G unknown⟩

/-- **What an evaluator can do with terms** that are known in part: match and build them, and do
tests and primitives on closed arguments that raise no error. -/
def termInsight (G : TermGoals σ Op ε) (unknown : Rel → Option ε) (k : ℕ) :
    Insight (headTemplates σ) Rel Op k where
  matchWith _ p a env := matchWith p a env
  build _ p env := build p env
  slot _ p :=
    match p with
    | .var i => some i
    | _ => none
  test op as :=
    match allClosed as with
    | none => none
    | some ts =>
        match G.testRaises op ts with
        | some _ => none
        | none => some (decide (G.holds op ts = some true))
  prim op as :=
    match allClosed as with
    | none => none
    | some ts =>
        match G.primRaises op ts with
        | some _ => none
        | none =>
            match G.value op ts with
            | none => some none
            | some t => (constant t).map some
  known rel := (unknown rel).isNone

section Decided

variable {G : TermGoals σ Op ε} {unknown : Rel → Option ε} {as : List (HeadPattern σ (Fin k))}
  {args : List (Term σ)} {store : Subst σ × ℕ}

/-- Terms whose values together are those of some templates look like these templates in the
store. -/
theorem among_terms
    (among : Among (termValues injective G) (allValues (termValues injective G) as) args store) :
    ∃ ω : Fin k → Term σ, args.map store.1.applyTerm = as.map (instantiate ω) := by
  obtain ⟨_, ⟨ω, rfl⟩, same, -⟩ := among.inside store.1 among.good.1
  exact ⟨ω, same⟩

/-- **A test may be done on values that are known in part**, if it comes out the same, and without an
error, whatever the unknown parts are. -/
theorem decides_terms {op : Op} {b : Bool}
    (all : ∀ ω : Fin k → Term σ, G.testRaises op (as.map (instantiate ω)) = none ∧
      (G.holds op (as.map (instantiate ω)) = some true ↔ b = true)) :
    Decides (termValues injective G) (termErrors G unknown) op (allValues (termValues injective G) as)
      b := by
  intro args store among
  obtain ⟨ω, same⟩ := among_terms among
  change G.testRaises op (args.map store.1.applyTerm) = none ∧
    (G.holds op (args.map store.1.applyTerm) = some true ↔ b = true)
  rw [same]
  exact all ω

/-- **A test on an unbound variable that may become anything** is decided, if it comes to the same for
every variable: a term that may have every value is a variable. For an argument that is known in part
nothing follows. -/
theorem decides_unbound {op : Op} {b : Bool}
    (all : ∀ x : σ.vars, G.testRaises op [.var x] = none ∧ (G.holds op [.var x] = some true ↔ b = true)) :
    Decides (termValues injective G) (termErrors G unknown) op {{l | ∃ t : Term σ, l = [t]}} b := by
  intro args store among
  obtain ⟨_, rfl, ⟨t, one⟩, every⟩ := among.inside store.1 among.good.1
  obtain ⟨δ, member, turns⟩ := every [.var (name 0)] ⟨_, rfl⟩
  obtain ⟨a, rfl⟩ : ∃ a, args = [a] := by
    match args, one with
    | [a], _ => exact ⟨a, rfl⟩
  have absorbs : δ.applyTerm (store.1.applyTerm a) = δ.applyTerm a :=
    (show δ.Absorbs store.1 from member).applyTerm a
  have here : δ.applyTerm (store.1.applyTerm a) = .var (name 0) :=
    absorbs.trans (List.head_eq_of_cons_eq turns)
  obtain ⟨x, is⟩ : ∃ x, store.1.applyTerm a = .var x := by
    generalize store.1.applyTerm a = u at here
    cases u with
    | var x => exact ⟨x, rfl⟩
    | _ => cases here
  change G.testRaises op [store.1.applyTerm a] = none ∧
    (G.holds op [store.1.applyTerm a] = some true ↔ b = true)
  rw [is]
  exact all x

theorem hasNoValue_terms {op : Op}
    (all : ∀ ω : Fin k → Term σ, G.primRaises op (as.map (instantiate ω)) = none ∧
      G.value op (as.map (instantiate ω)) = none) :
    HasNoValue (termValues injective G) (termErrors G unknown) op
      (allValues (termValues injective G) as) := by
  intro args store among
  obtain ⟨ω, same⟩ := among_terms among
  change G.primRaises op (args.map store.1.applyTerm) = none ∧
    G.value op (args.map store.1.applyTerm) = none
  rw [same]
  exact all ω

/-- **A primitive may be done on values that are known in part**, if it raises no error and its value
is one template over the unknown parts, whatever these are. -/
theorem computes_terms (blind : G.Blind) {op : Op} {a : HeadPattern σ (Fin k)}
    (all : ∀ ω : Fin k → Term σ, G.primRaises op (as.map (instantiate ω)) = none ∧
      G.value op (as.map (instantiate ω)) = some (instantiate ω a)) :
    ∃ g, Computes (termValues injective G) (termErrors G unknown) op
      (allValues (termValues injective G) as) g ∧
        ∀ ω : Fin k → Term σ, g (as.map (instantiate ω)) = instantiate ω a := by
  refine ⟨fun l => (G.value op l).getD (.var (name 0)), fun args store among => ?_, fun ω => ?_⟩
  · obtain ⟨ω, same⟩ := among_terms among
    obtain ⟨calm, value⟩ := all ω
    rw [← same] at calm value
    have plain : ∀ δ : Subst σ, δ.Absorbs store.1 → δ.applyTerm (instantiate ω a) =
        (G.value op (args.map δ.applyTerm)).getD (.var (name 0)) := by
      intro δ absorbs
      have read : args.map δ.applyTerm = as.map (instantiate fun i => δ.applyTerm (ω i)) := by
        rw [← map_absorbs absorbs args, same, List.map_map]
        exact List.map_congr_left fun p _ => applyTerm_instantiate δ ω p
      rw [read, (all _).2, applyTerm_instantiate]
      rfl
    refine ⟨calm, instantiate ω a, value, fun x occurs => ?_, plain⟩
    obtain ⟨p, listed, inside⟩ := blind.old op _ _ value x occurs
    obtain ⟨u, member, rfl⟩ := List.mem_map.mp listed
    exact AvoidsSupply.applyTerm name among.good.2 (among.known u member) x inside
  · change (G.value op (as.map (instantiate ω))).getD (.var (name 0)) = _
    rw [(all ω).2]
    rfl

/-- **These functions are right where they answer.** -/
theorem termInsight_right (blind : G.Blind) :
    (termInsight G unknown k).Right (termValues injective G) (termErrors G unknown) where
  matches_ {n p a env env'} matched ω f := by
    have fit : ∀ env : Values (headTemplates σ) k n,
        Fits (valuesOf (termValues injective G) env) ω f ↔ Fit env ω f := fun env => by
      refine fits_valuesOf.trans
        (forall_congr' fun i => ⟨fun fits q same => ?_, fun fits x same => ?_⟩)
      · exact fits _ (congrArg (Option.map _) same)
      · obtain ⟨q, known, rfl⟩ := Option.map_eq_some_iff.mp same
        exact fits q known
    rw [fit, fit]
    exact matchWith_yes matched ω f
  differs {n p a env} matched ω f fits := by
    refine matchWith_no (env := env) matched (frame := ω) (f := f) fun i q same => ?_
    exact fits_valuesOf.mp fits i _ (congrArg (Option.map _) same)
  builds {n p a env} built ω f fits :=
    build_right (env := env) built (frame := ω) (f := f) fun i q same =>
      fits_valuesOf.mp fits i _ (congrArg (Option.map _) same)
  slot {n p i} is f := by
    cases p with
    | var j =>
        obtain rfl := Option.some.inj is
        rfl
    | _ => cases is
  test {op as b} tested := by
    simp only [termInsight] at tested
    split at tested
    · cases tested
    · next ts closed_ =>
        split at tested
        · cases tested
        · next calm =>
            obtain rfl := Option.some.inj tested
            refine decides_terms fun ω => ?_
            rw [allClosed_right closed_ ω]
            exact ⟨calm, decide_eq_true_iff.symm⟩
  value {op as a} computed := by
    simp only [termInsight] at computed
    split at computed
    · cases computed
    · next ts closed_ =>
        split at computed
        · cases computed
        · next calm =>
            split at computed
            · cases computed
            · next t value =>
                obtain ⟨p, is, same⟩ := Option.map_eq_some_iff.mp computed
                obtain rfl := Option.some.inj same
                refine computes_terms blind fun ω => ?_
                rw [allClosed_right closed_ ω, constant_right is ω]
                exact ⟨calm, value⟩
  noValue {op as} computed := by
    simp only [termInsight] at computed
    split at computed
    · cases computed
    · next ts closed_ =>
        split at computed
        · cases computed
        · next calm =>
            split at computed
            · next value =>
                refine hasNoValue_terms fun ω => ?_
                rw [allClosed_right closed_ ω]
                exact ⟨calm, value⟩
            · obtain ⟨p, -, same⟩ := Option.map_eq_some_iff.mp computed
              cases same
  known {rel} known := Option.isNone_iff_eq_none.mp known

end Decided

/-! ### How a call is read off the store -/

section Reading

variable {G : TermGoals σ Op ε} {args : List (Term σ)} {store : Subst σ × ℕ}

/-- **A call can always be read in the right way**: the variables that occur only once in it are the
places for results, and the other arguments are read as far as they go, with their variables as the
unknown parts. -/
theorem placesOf_readAs (good : (termValues injective G).Good store)
    (known : ∀ a ∈ args, (termValues injective G).Knows store a) :
    ReadAs (termValues injective G) store args
      (fun i => .var ((partsOf (args.map store.1.applyTerm)).get i))
        (placesOf (args.map store.1.applyTerm)) := by
  have listed : ∀ {a}, a ∈ args → store.1.applyTerm a ∈ args.map store.1.applyTerm :=
    fun member => List.mem_map_of_mem member
  have input : ∀ {a p}, placeOf (allVars (args.map store.1.applyTerm))
      (partsOf (args.map store.1.applyTerm)) (store.1.applyTerm a) = some p →
        soleVar (allVars (args.map store.1.applyTerm)) (store.1.applyTerm a) = none := by
    intro a p read
    cases one : soleVar (allVars (args.map store.1.applyTerm)) (store.1.applyTerm a) with
    | none => rfl
    | some x => simp only [placeOf, one, reduceCtorEq] at read
  refine readAs_of_test good known (fun i => ?_) (xs := resultVars (args.map store.1.applyTerm)) ?_
    (resultVars_nodup _) ?_ ?_ (placesOf_used _)
  · intro x occurs
    obtain rfl := Term.mem_freeVars_var.mp occurs
    obtain ⟨t, inside, member⟩ := List.mem_flatMap.mp (List.mem_dedup.mp (List.get_mem _ i))
    obtain ⟨a, there, rfl⟩ := List.mem_map.mp (List.mem_filter.mp inside).1
    exact AvoidsSupply.applyTerm name good.2 (known a there) _ (mem_varsOf.mp member)
  · have some_of : ∀ a ∈ args,
        soleVar (allVars (args.map store.1.applyTerm)) (store.1.applyTerm a) = none →
          ∃ p, placeOf (allVars (args.map store.1.applyTerm))
            (partsOf (args.map store.1.applyTerm)) (store.1.applyTerm a) = some p :=
      fun a member none_ => let ⟨_, read⟩ := placeOf_input (listed member) none_
        ⟨_, read⟩
    clear input listed
    simp only [placesOf, resultVars]
    generalize allVars (args.map store.1.applyTerm) = all at some_of ⊢
    generalize partsOf (args.map store.1.applyTerm) = xs at some_of ⊢
    clear known
    induction args with
    | nil => rfl
    | cons a args ih =>
        have later := ih fun b member => some_of b (List.mem_cons_of_mem _ member)
        cases one : soleVar all (store.1.applyTerm a) with
        | some x =>
            have read : placeOf all xs (store.1.applyTerm a) = none := by
              simp only [placeOf, one]
            simp only [List.map_cons, List.filterMap_cons, one, read, outputsOf, later]
            exact congrArg (· :: _) (soleVar_eq_some.mp one).1
        | none =>
            obtain ⟨p, read⟩ := some_of a (List.mem_cons_self ..) one
            simp only [List.map_cons, List.filterMap_cons, one, read, outputsOf, later]
  · refine List.forall₂_map_left_iff.mpr (List.forall₂_map_left_iff.mpr
      (List.forall₂_same.mpr fun a member is x place occurs => ?_))
    obtain ⟨p, read⟩ := Option.isSome_iff_exists.mp is
    exact resultVars_apart (listed member) (input read) place (mem_varsOf.mpr occurs)
  · refine List.forall₂_map_left_iff.mpr (List.forall₂_map_left_iff.mpr
      (List.forall₂_same.mpr fun a member p read => ?_))
    obtain ⟨inside, is⟩ := placeOf_input (listed member) (input read)
    obtain rfl := Option.some.inj (is.symm.trans read)
    rw [instantiate_asTemplate]
    exact (good.1.applyTerm a).symm

end Reading

/-! ### Every program -/

section Programs

variable [DecidableEq Rel]

/-- **What is left open**: which calls are tried, how deep the evaluator may go, how long it takes to
copy what is read and what is found, and how many steps count as saved if something is found (or as
many as were saved, if these are fewer). Each may depend on everything in the state. -/
structure Policy (X : Type) : Type where
  use : X → Bool
  depth : X → ℕ
  before : X → ℕ
  after : X → ℕ
  claimed : X → ℕ

/-- **Every call may be tried**, in the way that the policy says. -/
def tryCalls (policy : Policy (PrologState (Term σ) (Subst σ × ℕ) Rel Op ε))
    (x : PrologState (Term σ) (Subst σ × ℕ) Rel Op ε) : Option (Trial (headTemplates σ)) :=
  match x with
  | ⟨_, (_, .inr ⟨.atom (.call _ args) :: _, store⟩) :: _, _⟩ =>
      if policy.use x then
        some ⟨_, fun i => .var ((partsOf (args.map store.1.applyTerm)).get i),
          placesOf (args.map store.1.applyTerm), policy.depth x, policy.before x, policy.after x,
          policy.claimed x⟩
      else none
  | _ => none

variable {N : Type} {G : TermGoals σ Op ε} {unknown : Rel → Option ε} {query : List (Term σ)}
  {P : Program (headTemplates σ) Rel (Text (headTemplates σ) Rel Op)} {T : Tariff}
  {rate bound : ℕ} {allowed : N → ℤ → ℕ → Bool}
  {index : CallIndex (headTemplates σ) (Subst σ × ℕ) Rel Op}
  {policy : Policy (PrologState (Term σ) (Subst σ × ℕ) Rel Op ε)}
  {indexes : N → CallIndex (headTemplates σ) (Subst σ × ℕ) Rel Op}
  {policies : N → Policy (PrologState (Term σ) (Subst σ × ℕ) Rel Op ε)}
  {learn : N → WithAccount (PrologState (Term σ) (Subst σ × ℕ) Rel Op ε) →
    WithAccount (PrologState (Term σ) (Subst σ × ℕ) Rel Op ε) → N}

variable (injective) (query) (P) (G) (unknown) (T) (allowed) (indexes) (rate) (policies)
  (learn) in
/-- **The search that also evaluates the calls of a program**, as the policy says, with the clauses
that the index gives, and as far as the account allows it. All three may depend on a memory of what
has happened before, and `learn` says what is remembered. -/
abbrev programEvaluating :
    Machine (WithAccount (PrologState (Term σ) (Subst σ × ℕ) Rel Op ε) × N)
      (List (Set (List (termValues injective G).Value)) × Option ε) :=
  searchEvaluating (termValues injective G) query (termWorld P G unknown) T allowed
    (fun n => tryNext (termStore name G) (fun _ => termInsight G unknown) (indexes n) rate
      (tryCalls (policies n))) learn

omit [DecidableEq Rel] in
/-- Primitives and tests that do not see the names of variables see only values. -/
theorem seesValues_termWorld (blind : G.Blind) :
    SeesValues (termValues injective G) query (termWorld P G unknown) :=
  seesValues_firstOrder (W := termWorld P G unknown) (primRaises := fun _ => G.primRaises)
    (testRaises := fun _ => G.testRaises) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ => blind.primRaises) (fun _ => blind.testRaises) blind.holds
        blind.value blind.old

/-- **For every program and every bound there is an index**: it leaves out what the call does not
match, and gives nothing if more is left than the bound allows. -/
theorem index_for_terms (blind : G.Blind) :
    (matchingClauses (termWorld P G unknown) bound fun _ => termInsight G unknown).Right
      (termValues injective G) (termWorld P G unknown) bound :=
  matchingClauses_right fun _ _ => termInsight_right blind

/-- **And refutations may inspect calls**, as deep as one likes, if the bound allows it: nobody changes
this program. -/
theorem inspecting_for_terms (blind : G.Blind) {T depth : ℕ}
    (enough : T * inspectCost T depth ≤ bound) (named : Rel → Bool) :
    ((matchingClauses (termWorld P G unknown) T fun _ => termInsight G unknown).inspecting named
      depth).Right (termValues injective G) (termWorld P G unknown) bound :=
  (index_for_terms blind).inspecting (fun _ _ _ _ _ known => ⟨known, rfl⟩) enough

omit [DecidableEq Rel] in
/-- **The empty store is good**, whatever variable it gives out next. -/
theorem empty_good (G : TermGoals σ Op ε) (n : ℕ) :
    (termValues injective G).Good (Subst.id σ, n) :=
  ⟨fun _ => rfl, fun _ => ⟨fun _ => rfl, fun outside x member => by
    obtain rfl := Term.mem_freeVars_var.mp member
    exact outside⟩⟩

omit [DecidableEq Rel] in
/-- A store knows the variables that were given out before. -/
theorem knows_earlier (G : TermGoals σ Op ε) {i n : ℕ} (earlier : i < n) (θ : Subst σ) :
    (termValues injective G).Knows (θ, n) (.var (name i)) := fun x member => by
  obtain rfl := Term.mem_freeVars_var.mp member
  exact name_not_inSupply name injective earlier

omit [DecidableEq Rel] in
/-- **An argument that is fixed without being known is no unbound variable.** If a test tells a variable
from some closed term, it is not decided for an argument of which one knows only that it has some
value. So whoever takes a term like `f(Z)`, or a variable that occurs twice, for an unbound variable
decides what nobody can decide. -/
theorem fixed_is_not_unbound {op : Op} {t : Term σ} (closed_ : ∀ x, x ∉ t.freeVars)
    (tells : ¬ (G.holds op [.var (name 0)] = some true ↔ G.holds op [t] = some true)) (b : Bool) :
    ¬ Decides (termValues injective G) (termErrors G unknown) op
      (Set.range fun u : Term σ => {[u]}) b := by
  intro decides
  have on : ∀ u : Term σ, (termValues injective G).Knows (Subst.id σ, 1) u →
      (G.holds op [u] = some true ↔ b = true) := by
    intro u known
    have here := (decides [u] (Subst.id σ, 1) ⟨empty_good G 1, fun a member => by
      obtain rfl := List.mem_singleton.mp member
      exact known, fun v member => ⟨_, ⟨(termValues injective G).value v u, rfl⟩, rfl,
        fun l same => ⟨v, member, same.symm⟩⟩⟩).2
    change G.holds op [(Subst.id σ).applyTerm u] = some true ↔ b = true at here
    rwa [Subst.applyTerm_id] at here
  exact tells ((on _ (knows_earlier G Nat.one_pos _)).trans
    (on t fun x member => absurd member (closed_ x)).symm)

/-- What comes of a call that is tried is right, for every program. -/
theorem tryCalls_right (blind : G.Blind)
    (indexed : index.Right (termValues injective G) (termWorld P G unknown) bound)
    {x : PrologState (Term σ) (Subst σ × ℕ) Rel Op ε}
    {a : Attempt (PrologState (Term σ) (Subst σ × ℕ) Rel Op ε)}
    (orderly : Orderly (termValues injective G) query x)
    (tried : tryNext (termStore name G) (fun _ => termInsight G unknown) index rate
      (tryCalls policy) x = some a) :
    EvaluationAt (termValues injective G) (termWorld P G unknown) rate bound x a := by
  refine tryNext_right (fun _ _ => termInsight_right blind)
    (fun _ _ => (Term.var (name 0) : Term σ)) (fun _ _ _ => ⟨rfl, rfl⟩) indexed ?_ orderly tried
  intro found u rel args K store rest raised t orderly chosen
  simp only [tryCalls] at chosen
  split at chosen
  · obtain rfl := Option.some.inj chosen
    have inOrder := orderly.inOrder u _ (List.mem_cons_self ..)
    refine placesOf_readAs inOrder.good fun a member => inOrder.knows a ?_
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_cons_self .., member⟩)
  · cases chosen

/-- **Every program may be run with evaluations or without.** Whichever calls are tried, however
deep the evaluator goes, however long it takes to copy inputs and results, however few of the saved
steps are counted, and whatever is learned from what has happened before: from the start of every
query the search with evaluations goes on for the search without. It shows the same answers in the
same order and number, and has the same end. `b` is what the account holds in the beginning, and
`n₀` what is remembered then. The bound is for the clauses that the index gives for one call; there
is an index for every program and every bound (`index_for_terms`). -/
theorem evaluated_program (blind : G.Blind)
    (indexed : ∀ n, (indexes n).Right (termValues injective G) (termWorld P G unknown) bound)
    (positive : 0 < T.step) (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (enough : rate * (bound + 1) < T.pace)
    {q : Query (Term σ) (Subst σ × ℕ) (Text (headTemplates σ) Rel Op)}
    (good : (termValues injective G).Good q.store)
    (frame : ∀ i, (termValues injective G).Knows q.store (q.frame i))
    (seen : ∀ t ∈ query, (termValues injective G).Knows q.store t) (n₀ : N) (b : ℕ) :
    GoesOnFor
      (programEvaluating injective G unknown query P T rate allowed indexes policies learn)
      (searchSeen (termValues injective G) query (termWorld P G unknown)) T.factor b
        (⟨prologStart q, 0, 0, b⟩, n₀) (prologStart q) :=
  evaluated_query (seesValues_termWorld blind) positive holds enough
    (fun orderly tried => tryCalls_right blind (indexed _) orderly tried) good frame seen n₀ b

/-- **In time**: if the search alone ends after `m` steps, the search with evaluations ends after at
most `b + (pace + share + step) * m` units of time, with the same answers and the same error, if
there is one. Everything is counted in this: the steps that it makes itself, the evaluations, the
copying, and the evaluations that were lost. -/
theorem evaluated_program_ends (blind : G.Blind)
    (indexed : ∀ n, (indexes n).Right (termValues injective G) (termWorld P G unknown) bound)
    (positive : 0 < T.step) (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (enough : rate * (bound + 1) < T.pace)
    {q : Query (Term σ) (Subst σ × ℕ) (Text (headTemplates σ) Rel Op)}
    (good : (termValues injective G).Good q.store)
    (frame : ∀ i, (termValues injective G).Knows q.store (q.frame i))
    (seen : ∀ t ∈ query, (termValues injective G).Knows q.store t) (n₀ : N) (b : ℕ) {m : ℕ}
    {y : PrologState (Term σ) (Subst σ × ℕ) Rel Op ε}
    (ran : (treeMachine (prologRules (headTemplates σ) (termStore name G)
      (termWorld P G unknown))).run m (prologStart q) = some y)
    (stopped : (treeMachine (prologRules (headTemplates σ) (termStore name G)
      (termWorld P G unknown))).next y = none) :
    ∃ n ≤ b + T.factor * m, ∃ z,
      (programEvaluating injective G unknown query P T rate allowed indexes policies learn).run n
          (⟨prologStart q, 0, 0, b⟩, n₀) = some z ∧
        (programEvaluating injective G unknown query P T rate allowed indexes policies
          learn).next z = none ∧
        z.1.place.found.map ((termValues injective G).seen query) =
            y.found.map ((termValues injective G).seen query) ∧
          z.1.place.raised = y.raised :=
  evaluated_query_ends (seesValues_termWorld blind) positive holds enough
    (fun orderly tried => tryCalls_right blind (indexed _) orderly tried) good frame seen n₀ b ran
      stopped

/-- **Every answer comes in time**, whether the search ever ends or not: what the search alone has
found after `m` steps has been found after at most `b + (pace + share + step) * m` units of time. -/
theorem evaluated_program_shows (blind : G.Blind)
    (indexed : ∀ n, (indexes n).Right (termValues injective G) (termWorld P G unknown) bound)
    (positive : 0 < T.step) (holds : ∀ {n b c}, allowed n b c = true → (c : ℤ) ≤ b)
    (enough : rate * (bound + 1) < T.pace)
    {q : Query (Term σ) (Subst σ × ℕ) (Text (headTemplates σ) Rel Op)}
    (good : (termValues injective G).Good q.store)
    (frame : ∀ i, (termValues injective G).Knows q.store (q.frame i))
    (seen : ∀ t ∈ query, (termValues injective G).Knows q.store t) (n₀ : N) (b : ℕ) {m : ℕ}
    {y : PrologState (Term σ) (Subst σ × ℕ) Rel Op ε}
    (ran : (treeMachine (prologRules (headTemplates σ) (termStore name G)
      (termWorld P G unknown))).run m (prologStart q) = some y) :
    ∃ n ≤ b + T.factor * m, ∃ z,
      (programEvaluating injective G unknown query P T rate allowed indexes policies learn).run n
          (⟨prologStart q, 0, 0, b⟩, n₀) = some z ∧
        y.found.map ((termValues injective G).seen query) <+:
          z.1.place.found.map ((termValues injective G).seen query) :=
  evaluated_query_shows (seesValues_termWorld blind) positive holds enough
    (fun orderly tried => tryCalls_right blind (indexed _) orderly tried) good frame seen n₀ b ran

end Programs

end Terms

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

#print axioms ISOProlog.ClausesWithControl.tryNext_right
#print axioms ISOProlog.ClausesWithControl.decides_terms
#print axioms ISOProlog.ClausesWithControl.decides_unbound
#print axioms ISOProlog.ClausesWithControl.fixed_is_not_unbound
#print axioms ISOProlog.ClausesWithControl.inspecting_for_terms
#print axioms ISOProlog.ClausesWithControl.computes_terms
#print axioms ISOProlog.ClausesWithControl.termInsight_right
#print axioms ISOProlog.ClausesWithControl.placesOf_readAs
#print axioms ISOProlog.ClausesWithControl.index_for_terms
#print axioms ISOProlog.ClausesWithControl.evaluated_program
#print axioms ISOProlog.ClausesWithControl.evaluated_program_ends
#print axioms ISOProlog.ClausesWithControl.evaluated_program_shows

end Axioms
