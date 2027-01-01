module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedDecisions
public import Mettapedia.GSLT.Compilation.Correctness.SchematicEnumeration
public import Mettapedia.GSLT.Compilation.Correctness.SchematicFamilies
public import Mettapedia.GSLT.Compilation.Correctness.RightElaborationOfTyping
public import Mettapedia.OSLF.MeTTaIL.PatternEnumerationCoded

/-!
# The scoped interpreter, step by step

`ScopedSearch.steps` is the interpreter that runs: it evaluates the compiled image of a language level by level,
answering every request of one level from the level below, and the explorations of generated logics call it. This
file follows it exactly.

* **Its output, in order.** `mirror` lists, at each bound, the steps of a term with their witnesses: the rules in the
  order of the language, the matches of each left side in the order of the matcher, and the premises of each rule
  from left to right. A step premise tries, in order, the combinations of the suggested values for the names its
  source leaves open and then a prefix of all assignments, without repetition (`supplied`); for each, it asks the
  level below about its instantiated source and reads every answer with its target. The interpreter's output is
  `mirror`, as an ordered list with repetitions (`steps_eq_mirror`).
* **It is computable on codes, uniformly.** A level is a dialogue: its items (a rule, a match, the premises still to
  read) ask their requests in rounds, one premise per round, each round answered by the level below, for as many
  rounds as the rules have premises in all (`familyMirror_succ`). One premise is computed by recursion on its
  nesting (`portAt_uniform`), one level by rounds of questions (`familyMirror_uniform`), and the interpreter by
  recursion on the bound (`steps_uniform`), uniformly in coded rule lists, providers and suggested values. For one
  language with a computable provider the interpreter is computable (`steps_computable`) and its public step
  relation is enumerable without further hypotheses (`public_enumerable`).
* **Its outputs are the listed witnesses.** Every output is accepted by the checker and appears in the listing of
  witnesses by code (`steps_check`, `steps_listed`); every listed witness is output from some bound on
  (`listed_steps`); the outputs over all bounds are exactly the listed witnesses (`outputs_iff_listed`); at a bound
  the interpreter reports complete, its outputs are exactly the listed witnesses (`steps_iff_listed`).
* **It does not use the equations.** It answers every internal request at the written arguments, so each output is
  a step modulo the equations with a certificate of the uniform conversion checker (`steps_modulo`,
  `steps_certified`). The converse fails: where `B = A` and `A → C`, `B` steps to `C` modulo the equations, with a
  certificate, while the interpreter outputs nothing from `B` at any bound and outputs the step from `A`
  (`Missed.modulo_missed`). Steps modulo the equations are listed by their certificates and taken along compiled
  walks, which alternate contractions with conversions.
* **What it costs.** The output follows `mirror`: for each rule and each match of its left side, every premise in
  turn passes on some entries for each entry it receives. A freshness condition passes on at most one, and so does a
  quantification of freshness conditions; a relation query at most the provider's tuples and the two built-in ones;
  a step premise at most the assignments it tries, `|hints| ^ (open names) + 2k + 1` at bound `k + 1`
  (`supplied_length_le`), times the answers of the bound below. A pattern without bags or sets matches in at most
  one way (`matchPatternReading_length_le_one`). So for a language whose left sides, relation arguments and step
  targets have no bag or set, and whose quantified premises are freshness conditions (`deterministic`; first-order
  left sides have no bag or set, `bagFree_of_firstOrder`), the output at bound `k` has at most `levelBound` entries,
  whatever the term (`steps_length_le`). In closed form that is at most `c ^ growth P k` with
  `c = max 1 R · (A + 2) · (max H 1 ^ V + 2k + 1)` for `R` rules of at most `P` premises and `V` open names, `H`
  suggested values and a provider answering at most `A` tuples (`steps_length_le_growth`); the exponent
  `growth P k = (P + 1) · (1 + P + ⋯ + P ^ (k - 1))` (`growth_eq`) is `2k` when no rule has two premises
  (`growth_one`). It is at most the primitive recursive `closedBound R P V A H k = c ^ ((P + 1) ^ k)`
  (`steps_length_le_closed`, `closedBound_primrec`).
* **The operations it performs.** `work` counts the operations as the interpreter performs them: one matcher call
  for each rule; at every premise, one operation for each entry it receives (a freshness check, the instantiation of
  a query's arguments, finding a step premise's open names, the lookup of a collection), then the calls it makes (a
  query's request, one reading of each tuple and one merge of each reading; a step premise's merges of candidate
  assignments and the comparisons that remove duplicates (those of `List.eraseDups`, `dedupCounted_eq`), and for
  each assignment it tries one instantiation, one request, the operations below, one reading of each answer and one
  merge of each reading; the body of each member of a quantified premise, once for each combination of the entries
  of the members before it, `traverseWork`); and one instantiation of the right side for each entry that passes all
  premises. Each counts once whatever the size of the values it handles, so `work` counts operations, not time. It
  is at least the output (`mirror_length_le_work`) and at least the entries every premise passes on to the next
  (`entries_le_portsWork`). For a deterministic language without quantified premises it is at most `workBound`,
  whatever the term (`work_le`), in closed form `E ^ growth P k` with `S = max H 1 ^ V + 2k + 1` and
  `E = max 1 R · (8P + 2) · S · (A + 3) · S` (`work_le_closed`). A quantified premise checks every member, so the
  term enters a deterministic language through it (`Checks.work_eq`), and the combinations of its members multiply:
  `m` members known in two ways each pass on `2 ^ m` combinations, and the work is `7 · 2 ^ m - 4` at every positive
  bound, while the output is empty (`Combinations.entries_eq`, `Combinations.work_eq`, `Combinations.steps_eq`).
* **Budgets.** For every language, with or without binding declarations, a budget for the suggested values and for
  the provider's answers as functions of the request's size bounds the output, the size of the reducts and the
  operations by functions of the term's size (`mirror_within_budget`, `work_within_budget`); a declaration enters
  through the size of the arguments it writes (`ruleWidth`). The interpreter reads a rule through its declaration,
  which can change the reduct: where `X` reads the inner of two binders, `Box(^x. x)` steps to `Box(^y. Box(^z. z))`,
  and to `Box(^y. Box(^z. y))` without the declaration (`Inner.declared`, `Inner.captured`). With bags and sets the
  term enters: a pattern matches a term in at most `nodeCount term ^ nodeCount pattern` ways
  (`matchPatternReading_length_le`), and a one-rule language without premises whose left side is a bag has, from a
  bag of `n` distinct elements, `n` distinct steps at every positive bound, whatever the provider and the suggested
  values (`Bags.steps_bag`, `Bags.term_enters`). The provider enters too: for a fixed one-rule language and a fixed
  term, a computable provider answering with many distinct tuples makes the output, without repetition, arbitrarily
  long at every positive bound (`FanOut.steps_values`, `FanOut.no_size_bound`), and the work with it
  (`FanOut.work_values`, `FanOut.work_no_size_bound`); there the bounds are met up to two and six
  (`FanOut.levelBound_reading`, `FanOut.workBound_reading`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ScopedSearchCodes

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ScopedPremiseCorrespondence (Continuation Response answer Inspection inspect readCall onReply assign? Reply)
open ScopedPremiseCorrespondence.RequestInputs (readPort readPorts enter ask choose send)
open Hosting.Premises.CallReturn.Enumeration (bodyAnswers traverse traverse_answers)
open PatternEnumeration (initial)
open scoped PatternEnumeration

variable (env : Engine.RelationEnv) (lang : LanguageDef.Source) (hints : List Pattern)

/-- The compiled image the interpreter runs. -/
abbrev image := ScopedPremiseCorrespondence.RequestInputs.translate .schematic env lang

/-- The replies of the interpreter at each level, with each value its own representative. -/
abbrev replies := ScopedSearch.levelWith (image env lang) (fun _ x => [x]) hints

/-! ## The interpreter's choices, written out -/

/-- The assignments the interpreter tries at a rank for the names a step premise leaves open: the combinations of
the suggested values, then the assignments with codes up to the rank, without repetition. -/
def supplied (rank : ℕ) (current : Bindings) (names : List String) : List Bindings :=
  (((List.sections (names.map fun _ => hints)).map (List.zip names) ++ initial Bindings rank).filterMap
    (assign? current names)).eraseDups

/-- What a step premise passes on: for each assignment of its open names, the instance of its source, each answer
of the stepper there, and each reading of that answer by the target, merged into the bindings. -/
def stepAt (recursive : Pattern → List (Witness × Pattern)) (rank : ℕ) (sites : Frame) (current : Bindings)
    (p : Premise) (source target : Pattern) : List (Witness × Bindings) :=
  (supplied hints rank current (Inputs.missing current source)).flatMap fun known =>
    (Inputs.schematic.send sites known (Inputs.schematic.level sites p) source).toList.flatMap fun subject =>
      (recursive subject).flatMap fun reply =>
        (Inputs.schematic.outputs sites (Inputs.schematic.level sites p) target reply.2 (some known)).filterMap
          fun matched => (Inputs.schematic.combine known matched).map fun extended =>
            (.premiseStep reply.1 reply.2 matched extended, extended)

/-- What one premise passes on, at a rank, with a stepper for its requests. -/
def portAt (recursive : Pattern → List (Witness × Pattern)) (rank : ℕ) :
    Frame → Bindings → Premise → List (Witness × Bindings)
  | sites, current, .forAll collection parameter body =>
    match current.lookup collection with
    | some (.collection _ members none) =>
      (members.foldr (fun element rest =>
        ((portAt recursive rank (Inputs.schematic.localSites sites collection parameter body)
          (bindParameter current parameter element) body).map Prod.fst).flatMap fun proof =>
            rest.map (proof :: ·)) [[]]).map fun proofs => (.forAll proofs, current)
    | _ => []
  | sites, current, .freshness condition => (Guard.fresh (some sites) current condition).map fun b => (.base b, b)
  | sites, current, .relationQuery name arguments =>
    (Guard.query (some sites) env lang current name arguments).map fun b => (.base b, b)
  | sites, current, .congruence source target =>
    stepAt hints recursive rank sites current (.congruence source target) source target
  | sites, current, .scopedStep premise =>
    stepAt hints recursive rank sites current (.scopedStep premise) premise.source premise.target

/-- What a list of premises passes on, from left to right. -/
def portsAt (recursive : Pattern → List (Witness × Pattern)) (rank : ℕ) :
    Frame → List Premise → Bindings → List (List Witness × Bindings)
  | _, [], current => [([], current)]
  | sites, p :: ps, current =>
    (portAt env lang hints recursive rank sites current p).flatMap fun entry =>
      (portsAt recursive rank (Inputs.schematic.next sites) ps entry.2).map fun rest => (entry.1 :: rest.1, rest.2)

/-- **The interpreter's output at each bound**, written out: the rules in order, the matches of each left side in
order, and the premises of each rule from left to right, each request answered by the bound below. -/
def mirror : ℕ → Pattern → List (Witness × Pattern)
  | 0, _ => []
  | k + 1, source =>
    (List.finRange lang.rewrites.length).flatMap fun i =>
      (Inputs.schematic.matchLeft (lang.rewrites.get i) source).flatMap fun initial =>
        (portsAt env lang hints (mirror k) (2 * k) (Inputs.schematic.start (lang.rewrites.get i))
          (lang.rewrites.get i).premises initial).filterMap fun entry =>
            (ruleReduct? (lang.rewrites.get i) entry.2 .schematic).map fun target =>
              (.rule i.val initial entry.1, target)

/-! ## One level answers the requests of the next -/

variable {env lang hints}

theorem sections_singletons {α : Type} : ∀ values : List α, List.sections (values.map fun x => [x]) = [values]
  | [] => rfl
  | value :: values => by
      rw [List.map_cons, List.sections, sections_singletons values]
      rfl

section Layer

variable (k : ℕ) {recursive : Pattern → List (Witness × Pattern)}
  (lower : ∀ t, replies env lang hints (2 * k) (.inl t) = (recursive t).map answer)

theorem supply_answers (current : Bindings) (names : List String) (next : Bindings → Continuation) :
    bodyAnswers (fun q => replies env lang hints (2 * k + 1) (.inr q)) (inspect (.supply current names) next) =
      (supplied hints (2 * k) current names).flatMap fun known =>
        bodyAnswers (fun q => replies env lang hints (2 * k + 1) (.inr q)) (next known) := by
  simp only [inspect, bodyAnswers]
  change ((supplied hints (2 * k) current names).map Sum.inr).flatMap _ = _
  rw [List.flatMap_map]

theorem capture_answers (output : ScopedPatterns.Matcher) (value : Pattern) (next : Bindings → Continuation) :
    bodyAnswers (fun q => replies env lang hints (2 * k + 1) (.inr q)) (inspect (.capture output value) next) =
      (ScopedPatterns.run output value).flatMap fun matched =>
        bodyAnswers (fun q => replies env lang hints (2 * k + 1) (.inr q)) (next matched) := by
  simp only [inspect, bodyAnswers]
  change (([value].flatMap fun shown => (ScopedPatterns.run output shown).map Sum.inr)).flatMap _ = _
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]

theorem fresh_answers (sites : Frame) (current : Bindings) (condition : FreshnessCondition)
    (next : Bindings → Continuation) :
    bodyAnswers (fun q => replies env lang hints (2 * k + 1) (.inr q))
        (inspect (.fresh current (ScopedPatterns.nameOperand (some sites) condition.varName)
          (ScopedPatterns.subject (some sites) condition.term)) next) =
      (Guard.fresh (some sites) current condition).flatMap fun checked =>
        bodyAnswers (fun q => replies env lang hints (2 * k + 1) (.inr q)) (next checked) := by
  simp only [inspect, bodyAnswers]
  change ((Inspection.fresh current (ScopedPatterns.nameOperand (some sites) condition.varName)
    (ScopedPatterns.subject (some sites) condition.term)).results.map Sum.inr).flatMap _ = _
  rw [ScopedPremiseCorrespondence.fresh_exact, List.flatMap_map]

include lower in
theorem child_answers (subject : Pattern) (next : Response → Continuation) :
    bodyAnswers (fun q => replies env lang hints (2 * k + 1) (.inr q)) (.invoke (.inl (.step subject)) next) =
      (recursive subject).flatMap fun result =>
        bodyAnswers (fun q => replies env lang hints (2 * k + 1) (.inr q)) (next (answer result)) := by
  simp only [bodyAnswers]
  change (([subject].flatMap fun a => (replies env lang hints (2 * k) (.inl a)).flatMap fun
    | .inl (.reduced (w, b)) => [b].map fun t => answer (w, t)
    | _ => [])).flatMap _ = _
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, lower, List.flatMap_map]
  simp only [answer, List.map_cons, List.map_nil]
  rw [EngineCoded.flatMap_singleton_eq_map, List.flatMap_map]

theorem relation_answers (sites : Frame) (current : Bindings) (name : String) (arguments : List Pattern)
    (next : Witness → Bindings → Continuation) :
    bodyAnswers (fun q => replies env lang hints (2 * k + 1) (.inr q))
        (readPort .schematic sites current (.relationQuery name arguments) next) =
      (Guard.query (some sites) env lang current name arguments).flatMap fun extended =>
        bodyAnswers (fun q => replies env lang hints (2 * k + 1) (.inr q)) (next (.base extended) extended) := by
  simp only [readPort, readCall, bodyAnswers]
  change ((ScopedSearch.query (image env lang) (fun x => [x]) name current
    (ScopedPatterns.columns (some sites) arguments)).flatMap _) = _
  simp only [ScopedSearch.query, sections_singletons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    ScopedPatterns.accept_exact, Guard.query, List.flatMap_assoc]
  rw [show (ScopedPatterns.columns (some sites) arguments).read ((image env lang).query name) current =
    Guard.provided (some sites) env lang current name arguments from
      ScopedPatterns.provided_exact (some sites) env lang current name arguments]
  refine List.flatMap_congr fun tuple _ => ?_
  simp only [List.filterMap_eq_flatMap_toList, List.flatMap_assoc]
  refine List.flatMap_congr fun extra _ => ?_
  cases mergeBindings current extra <;> simp

include lower in
theorem step_answers (sites : Frame) (current : Bindings) {p : Premise} {source target : Pattern}
    (endpoints : stepEndpoints p = some (source, target)) (next : Witness → Bindings → Continuation) :
    bodyAnswers (fun q => replies env lang hints (2 * k + 1) (.inr q)) (ask .schematic sites current p next) =
      (stepAt hints recursive (2 * k) sites current p source target).flatMap fun entry =>
        bodyAnswers (fun q => replies env lang hints (2 * k + 1) (.inr q)) (next entry.1 entry.2) := by
  simp only [ask, endpoints, choose, supply_answers, stepAt, List.flatMap_assoc]
  refine List.flatMap_congr fun known _ => ?_
  simp only [send]
  cases Inputs.schematic.send sites known (Inputs.schematic.level sites p) source with
  | none => rfl
  | some subject =>
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      child_answers k lower]
    refine List.flatMap_congr fun reply _ => ?_
    simp only [answer, onReply, capture_answers, ScopedPatterns.reply_entered, ScopedPatterns.ReturnPattern.mode_ready,
      ScopedPatterns.reply_mode, List.filterMap_eq_flatMap_toList, List.flatMap_assoc]
    refine List.flatMap_congr fun matched _ => ?_
    cases Inputs.schematic.combine known matched <;> simp [bodyAnswers]

include lower in
theorem port_answers (sites : Frame) (current : Bindings) (p : Premise) (next : Witness → Bindings → Continuation) :
    bodyAnswers (fun q => replies env lang hints (2 * k + 1) (.inr q)) (readPort .schematic sites current p next) =
      (portAt env lang hints recursive (2 * k) sites current p).flatMap fun entry =>
        bodyAnswers (fun q => replies env lang hints (2 * k + 1) (.inr q)) (next entry.1 entry.2) := by
  cases p with
  | freshness condition =>
    simp only [readPort, readCall, Inputs.scope, fresh_answers, portAt, List.flatMap_map]
  | relationQuery name arguments =>
    rw [relation_answers]
    simp only [portAt, List.flatMap_map]
  | congruence source target =>
    exact step_answers k lower sites current (p := .congruence source target) rfl next
  | scopedStep premise =>
    exact step_answers k lower sites current (p := .scopedStep premise) rfl next
  | forAll collection parameter body =>
    simp only [readPort, portAt]
    split
    next kind members found =>
      rw [found]
      rw [traverse_answers _ _ (fun member =>
        (portAt env lang hints recursive (2 * k) (Inputs.schematic.localSites sites collection parameter body)
          (bindParameter current parameter member) body).map Prod.fst)]
      · simp only [List.flatMap_map]
      · intro element more
        rw [port_answers (Inputs.schematic.localSites sites collection parameter body)
          (bindParameter current parameter element) body]
        simp only [List.flatMap_map]
    next missing =>
      split
      next kind members found => exact (missing kind members found).elim
      next => rfl
termination_by sizeOf p

include lower in
theorem ports_answers (sites : Frame) (ps : List Premise) (current : Bindings)
    (next : List Witness → Bindings → Continuation) :
    bodyAnswers (fun q => replies env lang hints (2 * k + 1) (.inr q)) (readPorts .schematic sites ps current next) =
      (portsAt env lang hints recursive (2 * k) sites ps current).flatMap fun entry =>
        bodyAnswers (fun q => replies env lang hints (2 * k + 1) (.inr q)) (next entry.1 entry.2) := by
  induction ps generalizing sites current next with
  | nil => simp [readPorts, portsAt]
  | cons p tail ih =>
    simp only [readPorts, portsAt, port_answers k lower, List.flatMap_assoc, List.flatMap_map]
    refine List.flatMap_congr fun entry _ => ?_
    exact ih (Inputs.schematic.next sites) entry.2 (fun proofs => next (entry.1 :: proofs))

end Layer

/-- **The interpreter's replies at even levels are the written-out steps.** -/
theorem replies_eq_mirror : ∀ (k : ℕ) (source : Pattern),
    replies env lang hints (2 * k) (.inl source) = (mirror env lang hints k source).map answer
  | 0, _ => rfl
  | k + 1, source => by
      have lower := replies_eq_mirror k
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      change ((List.finRange lang.rewrites.length).flatMap fun i =>
        (ScopedPatterns.run ((image env lang).rules.get i).left source).flatMap fun bs =>
          bodyAnswers (fun q => replies env lang hints (2 * k + 1) (.inr q))
            (((image env lang).rules.get i).start i.val bs)) = _
      simp only [mirror, List.map_flatMap]
      refine List.flatMap_congr fun i _ => ?_
      rw [ScopedPremiseCorrespondence.RequestInputs.rule_at]
      change (ScopedPatterns.run (ScopedPatterns.entry .schematic (lang.rewrites.get i)) source).flatMap _ = _
      rw [ScopedPatterns.entry_exact]
      refine List.flatMap_congr fun initial _ => ?_
      rw [ScopedPremiseCorrespondence.RequestInputs.start, enter, ports_answers k lower,
        List.filterMap_eq_flatMap_toList, List.map_flatMap]
      refine List.flatMap_congr fun entry _ => ?_
      cases ruleReduct? (lang.rewrites.get i) entry.2 .schematic <;> rfl

/-- **The interpreter's output is the written-out list**, in order and with repetitions. -/
theorem steps_eq_mirror (n : ℕ) (source : Pattern) :
    ScopedSearch.steps env lang n source hints = mirror env lang hints n source := by
  change (replies env lang hints (2 * n) (.inl source)).filterMap _ = _
  rw [replies_eq_mirror, List.filterMap_map]
  exact List.filterMap_some

#print axioms replies_eq_mirror
#print axioms steps_eq_mirror

/-! ## The requests of a premise -/

section Requests

open EngineCoded.Schematic (elementsOf)

variable (hints)

/-- The requests a step premise makes: the instance of its source under each assignment of its open names. -/
def requestsAt (rank : ℕ) (sites : Frame) (current : Bindings) (p : Premise) (source : Pattern) : List Pattern :=
  (supplied hints rank current (Inputs.missing current source)).flatMap fun known =>
    (Inputs.schematic.send sites known (Inputs.schematic.level sites p) source).toList

/-- The requests a premise makes of the stepper, at a rank. -/
def questionsAt (rank : ℕ) : Frame → Bindings → Premise → List Pattern
  | sites, current, .forAll collection parameter body =>
    match current.lookup collection with
    | some (.collection _ members none) =>
      members.flatMap fun element =>
        questionsAt rank (Inputs.schematic.localSites sites collection parameter body)
          (bindParameter current parameter element) body
    | _ => []
  | _, _, .freshness _ => []
  | _, _, .relationQuery _ _ => []
  | sites, current, .congruence source target => requestsAt hints rank sites current (.congruence source target) source
  | sites, current, .scopedStep premise => requestsAt hints rank sites current (.scopedStep premise) premise.source

/-- A quantified premise passes on each choice of one proof per member, with the bindings unchanged. -/
def forAllProofs (current : Bindings) (values : List (List (Witness × Bindings))) : List (Witness × Bindings) :=
  (values.foldr (fun results rest => (results.map Prod.fst).flatMap fun proof => rest.map (proof :: ·)) [[]]).map
    fun proofs => (.forAll proofs, current)

theorem elementsOf_of_missing {value : Option Pattern}
    (missing : ∀ kind members, value = some (.collection kind members none) → False) : elementsOf value = none := by
  cases value with
  | none => rfl
  | some pattern =>
    cases pattern with
    | collection kind members rest =>
      cases rest with
      | none => exact (missing kind members rfl).elim
      | some _ => rfl
    | _ => rfl

theorem portAt_forAll (recursive : Pattern → List (Witness × Pattern)) (rank : ℕ) (sites : Frame) (current : Bindings)
    (collection parameter : String) (body : Premise) :
    portAt env lang hints recursive rank sites current (.forAll collection parameter body) =
      Option.casesOn (motive := fun _ => List (Witness × Bindings)) (elementsOf (current.lookup collection)) []
        fun members => forAllProofs current (members.map fun element =>
          portAt env lang hints recursive rank (Inputs.schematic.localSites sites collection parameter body)
            (bindParameter current parameter element) body) := by
  simp only [portAt]
  split
  next kind members found =>
    rw [found]
    simp only [elementsOf, forAllProofs, List.foldr_map]
  next missing => rw [elementsOf_of_missing missing]

theorem questionsAt_forAll (rank : ℕ) (sites : Frame) (current : Bindings) (collection parameter : String)
    (body : Premise) :
    questionsAt hints rank sites current (.forAll collection parameter body) =
      Option.casesOn (motive := fun _ => List Pattern) (elementsOf (current.lookup collection)) [] fun members =>
        members.flatMap fun element => questionsAt hints rank
          (Inputs.schematic.localSites sites collection parameter body) (bindParameter current parameter element) body := by
  simp only [questionsAt]
  split
  next kind members found =>
    rw [found]
    rfl
  next missing => rw [elementsOf_of_missing missing]

theorem stepAt_congr {recursive other : Pattern → List (Witness × Pattern)} (rank : ℕ) (sites : Frame)
    (current : Bindings) (p : Premise) (source target : Pattern)
    (agree : ∀ q ∈ requestsAt hints rank sites current p source, other q = recursive q) :
    stepAt hints other rank sites current p source target = stepAt hints recursive rank sites current p source target := by
  unfold stepAt
  refine List.flatMap_congr fun known chosen => List.flatMap_congr fun subject sent => ?_
  rw [agree subject (List.mem_flatMap.mpr ⟨known, chosen, sent⟩)]

/-- **A premise depends on its stepper only through its requests.** -/
theorem portAt_congr {recursive other : Pattern → List (Witness × Pattern)} (rank : ℕ) :
    ∀ (sites : Frame) (current : Bindings) (p : Premise),
      (∀ q ∈ questionsAt hints rank sites current p, other q = recursive q) →
        portAt env lang hints other rank sites current p = portAt env lang hints recursive rank sites current p
  | sites, current, .forAll collection parameter body, agree => by
      rw [questionsAt_forAll] at agree
      rw [portAt_forAll, portAt_forAll]
      cases found : elementsOf (current.lookup collection) with
      | none => rfl
      | some members =>
        rw [found] at agree
        change forAllProofs current _ = forAllProofs current _
        congr 1
        exact List.map_congr_left fun element mem => portAt_congr rank _ _ body fun q asked =>
          agree q (List.mem_flatMap.mpr ⟨element, mem, asked⟩)
  | _, _, .freshness _, _ => rfl
  | _, _, .relationQuery _ _, _ => rfl
  | sites, current, .congruence source target, agree =>
      stepAt_congr hints rank sites current (.congruence source target) source target agree
  | sites, current, .scopedStep premise, agree =>
      stepAt_congr hints rank sites current (.scopedStep premise) premise.source premise.target agree

end Requests

/-! ## Reading a premise within a fuel -/

section Fuel

open EngineCoded (Table lookupTable)
open EngineCoded.Schematic (elementsOf)
open EngineCoded.Schematic.Uniform (casePremise premiseCode premiseCode_body)

/-- What reading a premise reads: a context, the frame, the bindings and the premise. -/
abbrev Reading (κ : Type) := κ × Frame × Bindings × Premise

/-- The bodies a quantified premise reads, one per member of its collection. -/
def bodies {κ : Type} (x : Reading κ) : List (Reading κ) :=
  casePremise (fun _ => []) (fun _ _ => []) (fun _ => []) (fun _ _ => [])
    (fun collection parameter body => Option.casesOn (motive := fun _ => List (Reading κ))
      (elementsOf (x.2.2.1.lookup collection)) [] fun members =>
        members.map fun element => (x.1, Inputs.schematic.localSites x.2.1 collection parameter body,
          bindParameter x.2.2.1 parameter element, body)) x.2.2.2

variable {ι : Type} (proposals : ι → List Pattern)

/-- The requests of a premise from the requests of its bodies; the context is an index and a rank. -/
def questionsCombine (x : Reading (ι × ℕ)) (values : List (List Pattern)) : List Pattern :=
  casePremise (fun _ => []) (fun source _ => requestsAt (proposals x.1.1) x.1.2 x.2.1 x.2.2.1 x.2.2.2 source)
    (fun premise => requestsAt (proposals x.1.1) x.1.2 x.2.1 x.2.2.1 x.2.2.2 premise.source) (fun _ _ => [])
    (fun _ _ _ => values.flatten) x.2.2.2

/-- The requests of a premise within a fuel. -/
def questionsRun : ℕ → Reading (ι × ℕ) → List Pattern
  | 0, x => questionsCombine proposals x []
  | n + 1, x => questionsCombine proposals x ((bodies x).map (questionsRun n))

/-- **Within a fuel beyond the code of the premise, the run lists its requests.** -/
theorem questionsRun_eq : ∀ (n : ℕ) (x : Reading (ι × ℕ)), premiseCode x.2.2.2 < n →
    questionsRun proposals n x = questionsAt (proposals x.1.1) x.1.2 x.2.1 x.2.2.1 x.2.2.2
  | 0, _, impossible => absurd impossible (Nat.not_lt_zero _)
  | n + 1, (c, sites, current, p), bounded => by
      cases p with
      | forAll collection parameter body =>
        rw [questionsAt_forAll]
        simp only [questionsRun, questionsCombine, bodies, casePremise]
        cases elementsOf (current.lookup collection) with
        | none => rfl
        | some members =>
          change ((members.map _).map (questionsRun proposals n)).flatten = members.flatMap _
          rw [List.map_map, ← List.flatMap_def]
          exact List.flatMap_congr fun element _ => questionsRun_eq n _
            (Nat.lt_of_lt_of_le (premiseCode_body collection parameter body) (Nat.lt_succ_iff.mp bounded))
      | _ => rfl

variable (envs : ι → Engine.RelationEnv) (languages : ι → LanguageDef.Source)

/-- What reading a premise with the stepper's answers reads: the context is an index, a rank and the stepper's
answers. -/
abbrev PortReading (ι : Type) := Reading (ι × ℕ × Table (Witness × Pattern))

/-- What a freshness premise passes on. -/
def freshPass {ι : Type} (x : PortReading ι) (condition : FreshnessCondition) : List (Witness × Bindings) :=
  (Guard.fresh (some x.2.1) x.2.2.1 condition).map fun b => (.base b, b)

/-- What a step premise passes on, with the stepper's answers. -/
def stepPass (x : PortReading ι) (source target : Pattern) : List (Witness × Bindings) :=
  stepAt (proposals x.1.1) (lookupTable x.1.2.2) x.1.2.1 x.2.1 x.2.2.1 x.2.2.2 source target

/-- What a relation query passes on. -/
def queryPass (x : PortReading ι) (name : String) (arguments : List Pattern) : List (Witness × Bindings) :=
  (Guard.query (some x.2.1) (envs x.1.1) (languages x.1.1) x.2.2.1 name arguments).map fun b => (.base b, b)

/-- What a quantified premise passes on, from what its bodies pass on. -/
def forAllPass {ι : Type} (x : PortReading ι) (values : List (List (Witness × Bindings))) (collection : String) :
    List (Witness × Bindings) :=
  Option.casesOn (motive := fun _ => List (Witness × Bindings)) (elementsOf (x.2.2.1.lookup collection)) []
    fun _ => forAllProofs x.2.2.1 values

/-- What a premise passes on, from what its bodies pass on. -/
def portCombine (x : PortReading ι) (values : List (List (Witness × Bindings))) : List (Witness × Bindings) :=
  casePremise (freshPass x) (stepPass proposals x) (fun premise => stepPass proposals x premise.source premise.target)
    (queryPass envs languages x) (fun collection _ _ => forAllPass x values collection) x.2.2.2

/-- What a premise passes on within a fuel. -/
def portRun : ℕ → PortReading ι → List (Witness × Bindings)
  | 0, x => portCombine proposals envs languages x []
  | n + 1, x => portCombine proposals envs languages x ((bodies x).map (portRun n))

/-- **Within a fuel beyond the code of the premise, the run is what the premise passes on.** -/
theorem portRun_eq : ∀ (n : ℕ) (x : PortReading ι), premiseCode x.2.2.2 < n →
    portRun proposals envs languages n x =
      portAt (envs x.1.1) (languages x.1.1) (proposals x.1.1) (lookupTable x.1.2.2) x.1.2.1 x.2.1 x.2.2.1 x.2.2.2
  | 0, _, impossible => absurd impossible (Nat.not_lt_zero _)
  | n + 1, (c, sites, current, p), bounded => by
      cases p with
      | forAll collection parameter body =>
        rw [portAt_forAll]
        simp only [portRun, portCombine, forAllPass, bodies, casePremise]
        cases elementsOf (current.lookup collection) with
        | none => rfl
        | some members =>
          change forAllProofs current ((members.map _).map (portRun proposals envs languages n)) =
            forAllProofs current (members.map _)
          rw [List.map_map]
          congr 1
          exact List.map_congr_left fun element _ => portRun_eq n _
            (Nat.lt_of_lt_of_le (premiseCode_body collection parameter body) (Nat.lt_succ_iff.mp bounded))
      | _ => rfl

end Fuel

/-! ## Choices and premises on codes -/

section Codes

open Mettapedia.Computability CodeComputable
open EngineCoded (Table lookupTable lookupTable_computable lookup_computable mergeBindings_computable)
open EngineCoded.Schematic (TuplesComputable bindings_injective elementsOf elementsOf_computable agrees_computable
  mergeBindingsWith_computable)
open EngineCoded.Schematic.Uniform (casePremise premise_cases additions_computable' missing_computable' send_computable'
  outputs_computable' level_computable localSites_computable fresh_computable' query_computable'
  eraseDups_computable_of scoped_fields bindParameter_computable')

theorem option_toList {α β : Type} [Coded α] [Coded β] {option : α → Option β} (hOption : CodeComputable option) :
    CodeComputable fun a => (option a).toList :=
  (option_casesOn hOption (const []) (list_cons snd (const []))).of_eq fun a => by cases option a <;> rfl

theorem sections_const (hints : List Pattern) : ∀ names : List String,
    List.sections (names.map fun _ => hints) =
      names.foldr (fun _ chosen => chosen.flatMap fun s => hints.map (· :: s)) [[]]
  | [] => rfl
  | _ :: names => by rw [List.map_cons, List.sections, sections_const hints names, List.foldr_cons]

theorem bindingsBEq : CodeComputable₂ fun left right : Bindings => left == right :=
  (beq_of_injective bindings_injective).of_eq fun x => by rw [Bool.eq_iff_iff]; simp

theorem assign_computable : CodeComputable fun x : Bindings × List String × Bindings => assign? x.1 x.2.1 x.2.2 :=
  (option_casesOn (onNone := fun _ => (none : Option Bindings))
    (onSome := fun (x : Bindings × List String × Bindings) extra => mergeBindings x.1 extra)
    (additions_computable'.comp (pair (fst.comp snd) (snd.comp snd))) (const none)
    (mergeBindings_computable.comp (pair (fst.comp fst) snd))).of_eq fun x => by
    simp only [assign?]
    cases Inputs.additions x.2.1 x.2.2 <;> rfl

/-- **The interpreter's choices for the open names of a premise are computable on codes**, in the suggested values,
the rank, the bindings and the names. -/
theorem supplied_computable :
    CodeComputable fun x : List Pattern × ℕ × Bindings × List String => supplied x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have sections : CodeComputable fun x : List Pattern × ℕ × Bindings × List String =>
      x.2.2.2.foldr (fun _ chosen => chosen.flatMap fun s => x.1.map (· :: s)) [[]] :=
    list_foldr (start := fun _ => [[]])
      (step := fun (x : List Pattern × ℕ × Bindings × List String) (_ : String) (chosen : List (List Pattern)) =>
        chosen.flatMap fun s => x.1.map (· :: s))
      (snd.comp (snd.comp snd)) (const [[]])
      (list_flatMap (snd.comp snd) (list_map (fst.comp (fst.comp fst)) (list_cons snd (snd.comp fst))))
  have choices : CodeComputable fun x : List Pattern × ℕ × Bindings × List String =>
      (List.sections (x.2.2.2.map fun _ => x.1)).map (List.zip x.2.2.2) :=
    (list_map sections (list_zipWith (combine := fun _ (name : String) (value : Pattern) => (name, value)) ""
      (Pattern.bvar 0) (snd.comp (snd.comp (snd.comp fst))) snd (pair (fst.comp snd) (snd.comp snd)))).of_eq
      fun x => by rw [sections_const]
  have proposals : CodeComputable fun x : List Pattern × ℕ × Bindings × List String =>
      (List.sections (x.2.2.2.map fun _ => x.1)).map (List.zip x.2.2.2) ++ initial Bindings x.2.1 :=
    list_append choices (PatternEnumeration.initial_bindings_computable.comp (fst.comp snd))
  exact ((eraseDups_computable_of bindingsBEq).comp (list_filterMap proposals
    (assign_computable.comp (pair (fst.comp (snd.comp (snd.comp fst)))
      (pair (snd.comp (snd.comp (snd.comp fst))) snd))))).of_eq fun _ => rfl

/-- What a step premise's requests read: the suggested values, the rank, the frame, the bindings, the premise and
its source. -/
abbrev RequestInput := List Pattern × ℕ × Frame × Bindings × Premise × Pattern

theorem requestsAt_computable :
    CodeComputable fun z : RequestInput => requestsAt z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 := by
  have sites : CodeComputable fun z : RequestInput => z.2.2.1 := fst.comp (snd.comp snd)
  have current : CodeComputable fun z : RequestInput => z.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have premise : CodeComputable fun z : RequestInput => z.2.2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have source : CodeComputable fun z : RequestInput => z.2.2.2.2.2 := snd.comp (snd.comp (snd.comp (snd.comp snd)))
  have depth : CodeComputable fun z : RequestInput => Inputs.schematic.level z.2.2.1 z.2.2.2.2.1 :=
    level_computable.comp (pair sites premise)
  exact (list_flatMap (supplied_computable.comp (pair fst (pair (fst.comp snd) (pair current
      (missing_computable'.comp (pair current source))))))
    (option_toList (send_computable'.comp (pair (sites.comp fst) (pair snd (pair (depth.comp fst)
      (source.comp fst))))))).of_eq fun _ => rfl

/-- The body a quantified premise reads for one member. -/
def bodyAt {κ : Type} (x : Reading κ) (collection parameter : String) (body : Premise) (element : Pattern) :
    Reading κ :=
  (x.1, Inputs.schematic.localSites x.2.1 collection parameter body, bindParameter x.2.2.1 parameter element, body)

/-- The bodies a quantified premise reads. -/
def forAllBodies {κ : Type} (x : Reading κ) (collection parameter : String) (body : Premise) : List (Reading κ) :=
  Option.casesOn (motive := fun _ => List (Reading κ)) (elementsOf (x.2.2.1.lookup collection)) [] fun members =>
    members.map (bodyAt x collection parameter body)

theorem bodies_eq {κ : Type} (x : Reading κ) :
    bodies x = casePremise (fun _ => []) (fun _ _ => []) (fun _ => []) (fun _ _ => [])
      (forAllBodies x) x.2.2.2 := rfl

theorem bodyAt_computable {κ : Type} [Coded κ] :
    CodeComputable fun w : (Reading κ × String × String × Premise) × Pattern =>
      bodyAt w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2 w.2 := by
  have context : CodeComputable fun w : (Reading κ × String × String × Premise) × Pattern => w.1.1.1 :=
    fst.comp (fst.comp fst)
  have sites : CodeComputable fun w : (Reading κ × String × String × Premise) × Pattern => w.1.1.2.1 :=
    fst.comp (snd.comp (fst.comp fst))
  have current : CodeComputable fun w : (Reading κ × String × String × Premise) × Pattern => w.1.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp (fst.comp fst)))
  have collection : CodeComputable fun w : (Reading κ × String × String × Premise) × Pattern => w.1.2.1 :=
    fst.comp (snd.comp fst)
  have parameter : CodeComputable fun w : (Reading κ × String × String × Premise) × Pattern => w.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp fst))
  have body : CodeComputable fun w : (Reading κ × String × String × Premise) × Pattern => w.1.2.2.2 :=
    snd.comp (snd.comp (snd.comp fst))
  have local_ : CodeComputable fun w : (Reading κ × String × String × Premise) × Pattern =>
      Inputs.schematic.localSites w.1.1.2.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2 :=
    (localSites_computable.comp (pair sites (pair collection (pair parameter body)))).of_eq fun _ => rfl
  have bound : CodeComputable fun w : (Reading κ × String × String × Premise) × Pattern =>
      bindParameter w.1.1.2.2.1 w.1.2.2.1 w.2 :=
    (bindParameter_computable'.comp (pair current (pair parameter snd))).of_eq fun _ => rfl
  exact (pair context (pair local_ (pair bound body))).of_eq fun _ => rfl

theorem forAllBodies_computable {κ : Type} [Coded κ] :
    CodeComputable fun z : Reading κ × String × String × Premise => forAllBodies z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  have members : CodeComputable fun z : Reading κ × String × String × Premise => elementsOf (z.1.2.2.1.lookup z.2.1) :=
    (elementsOf_computable.comp (lookup_computable.comp (pair (fst.comp (snd.comp (snd.comp fst)))
      (fst.comp snd)))).of_eq fun _ => rfl
  have each : CodeComputable₂ fun (z : Reading κ × String × String × Premise) (members : List Pattern) =>
      members.map (bodyAt z.1 z.2.1 z.2.2.1 z.2.2.2) :=
    list_map (members := fun y : (Reading κ × String × String × Premise) × List Pattern => y.2)
      (image := fun y element => bodyAt y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 element) snd
      ((bodyAt_computable.comp (pair (fst.comp fst) snd)).of_eq fun _ => rfl)
  exact (option_casesOn (option := fun z : Reading κ × String × String × Premise => elementsOf (z.1.2.2.1.lookup z.2.1))
    (onNone := fun _ => ([] : List (Reading κ)))
    (onSome := fun z members => members.map (bodyAt z.1 z.2.1 z.2.2.1 z.2.2.2)) members (const []) each).of_eq
    fun _ => rfl

theorem bodies_computable {κ : Type} [Coded κ] : CodeComputable (bodies (κ := κ)) :=
  (premise_cases (premise := fun x : Reading κ => x.2.2.2)
    (onFresh := fun _ _ => ([] : List (Reading κ))) (onCongruence := fun _ _ _ => [])
    (onScoped := fun _ _ => []) (onQuery := fun _ _ _ => []) (onForAll := forAllBodies)
    (snd.comp (snd.comp snd)) (const []) (const []) (const []) (const []) forAllBodies_computable).of_eq
    fun x => (bodies_eq x).symm

variable {ι : Type} [Coded ι] (proposals : ι → List Pattern)

theorem questionsCombine_computable (suggested : CodeComputable proposals) :
    CodeComputable fun y : ℕ × Reading (ι × ℕ) × List (List Pattern) => questionsCombine proposals y.2.1 y.2.2 := by
  have hints : CodeComputable fun y : ℕ × Reading (ι × ℕ) × List (List Pattern) => proposals y.2.1.1.1 :=
    suggested.comp (fst.comp (fst.comp (fst.comp snd)))
  have rank : CodeComputable fun y : ℕ × Reading (ι × ℕ) × List (List Pattern) => y.2.1.1.2 :=
    snd.comp (fst.comp (fst.comp snd))
  have sites : CodeComputable fun y : ℕ × Reading (ι × ℕ) × List (List Pattern) => y.2.1.2.1 :=
    fst.comp (snd.comp (fst.comp snd))
  have current : CodeComputable fun y : ℕ × Reading (ι × ℕ) × List (List Pattern) => y.2.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp (fst.comp snd)))
  have premise : CodeComputable fun y : ℕ × Reading (ι × ℕ) × List (List Pattern) => y.2.1.2.2.2 :=
    snd.comp (snd.comp (snd.comp (fst.comp snd)))
  have requests : CodeComputable fun w : (ℕ × Reading (ι × ℕ) × List (List Pattern)) × Pattern =>
      requestsAt (proposals w.1.2.1.1.1) w.1.2.1.1.2 w.1.2.1.2.1 w.1.2.1.2.2.1 w.1.2.1.2.2.2 w.2 :=
    requestsAt_computable.comp (pair (hints.comp fst) (pair (rank.comp fst) (pair (sites.comp fst)
      (pair (current.comp fst) (pair (premise.comp fst) snd)))))
  exact (premise_cases (premise := fun y : ℕ × Reading (ι × ℕ) × List (List Pattern) => y.2.1.2.2.2)
    (onFresh := fun _ _ => ([] : List Pattern))
    (onCongruence := fun y source _ =>
      requestsAt (proposals y.2.1.1.1) y.2.1.1.2 y.2.1.2.1 y.2.1.2.2.1 y.2.1.2.2.2 source)
    (onScoped := fun y step =>
      requestsAt (proposals y.2.1.1.1) y.2.1.1.2 y.2.1.2.1 y.2.1.2.2.1 y.2.1.2.2.2 step.source)
    (onQuery := fun _ _ _ => []) (onForAll := fun y _ _ _ => y.2.2.flatten)
    premise (const []) (requests.comp (pair fst (fst.comp snd)))
    (requests.comp (pair fst ((fst.comp (snd.comp (snd.comp scoped_fields))).comp snd))) (const [])
    ((list_flatten (snd.comp snd)).comp fst)).of_eq fun _ => rfl

/-- **The requests of a premise are computable on codes**, in the index of the suggested values, the rank, the frame,
the bindings and the premise. -/
theorem questionsAt_uniform (suggested : CodeComputable proposals) :
    CodeComputable fun x : Reading (ι × ℕ) => questionsAt (proposals x.1.1) x.1.2 x.2.1 x.2.2.1 x.2.2.2 :=
  ((fuel (run := questionsRun proposals) (base := fun x => questionsCombine proposals x [])
    (calls := fun _ x => bodies x) (combine := fun _ x values => questionsCombine proposals x values)
    (fun _ => rfl) (fun _ _ => rfl)
    ((questionsCombine_computable proposals suggested).comp (pair (const 0) (pair id (const []))))
    (bodies_computable.comp snd) (questionsCombine_computable proposals suggested)).comp
    (pair (nat_add (code'.comp (snd.comp (snd.comp snd))) (const 1)) id)).of_eq fun x =>
    questionsRun_eq proposals _ x (Nat.lt_succ_self _)

/-- What one reply passes on: each reading of its value by the target, merged into the bindings. -/
def replyEntries (sites : Frame) (depth : ℕ) (target : Pattern) (known : Bindings) (reply : Witness × Pattern) :
    List (Witness × Bindings) :=
  (Inputs.schematic.outputs sites depth target reply.2 (some known)).filterMap fun matched =>
    (Inputs.schematic.combine known matched).map fun extended =>
      (.premiseStep reply.1 reply.2 matched extended, extended)

/-- What one assignment of the open names passes on: every reply to the instance of the source. -/
def knownEntries (table : Table (Witness × Pattern)) (sites : Frame) (depth : ℕ) (source target : Pattern)
    (known : Bindings) : List (Witness × Bindings) :=
  (Inputs.schematic.send sites known depth source).toList.flatMap fun subject =>
    (lookupTable table subject).flatMap (replyEntries sites depth target known)

theorem combine_computable : CodeComputable₂ Inputs.schematic.combine :=
  (mergeBindingsWith_computable agrees_computable).of_eq fun _ => rfl

theorem replyEntries_computable :
    CodeComputable fun y : (Frame × ℕ × Pattern × Bindings) × (Witness × Pattern) =>
      replyEntries y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2 := by
  have known : CodeComputable fun y : (Frame × ℕ × Pattern × Bindings) × (Witness × Pattern) => y.1.2.2.2 :=
    snd.comp (snd.comp (snd.comp fst))
  have readings : CodeComputable fun y : (Frame × ℕ × Pattern × Bindings) × (Witness × Pattern) =>
      Inputs.schematic.outputs y.1.1 y.1.2.1 y.1.2.2.1 y.2.2 (some y.1.2.2.2) :=
    outputs_computable'.comp (pair (fst.comp fst) (pair (fst.comp (snd.comp fst))
      (pair (fst.comp (snd.comp (snd.comp fst))) (pair (snd.comp snd) (option_some known)))))
  have entry : CodeComputable fun u : (((Frame × ℕ × Pattern × Bindings) × (Witness × Pattern)) × Bindings) × Bindings =>
      ((Witness.premiseStep u.1.1.2.1 u.1.1.2.2 u.1.2 u.2, u.2) : Witness × Bindings) :=
    pair (EngineCoded.premiseStep_computable.comp (pair (fst.comp (snd.comp (fst.comp fst)))
      (pair (snd.comp (snd.comp (fst.comp fst))) (pair (snd.comp fst) snd)))) snd
  exact (list_filterMap readings (option_map (combine_computable.comp (pair (known.comp fst) snd)) entry)).of_eq
    fun _ => rfl

/-- What a reply table answers for one assignment: its input. -/
abbrev KnownInput := (Table (Witness × Pattern) × Frame × ℕ × Pattern × Pattern) × Bindings

theorem knownEntries_computable :
    CodeComputable fun y : KnownInput => knownEntries y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2.1 y.1.2.2.2.2 y.2 := by
  have table : CodeComputable fun y : KnownInput => y.1.1 := fst.comp fst
  have sites : CodeComputable fun y : KnownInput => y.1.2.1 := fst.comp (snd.comp fst)
  have depth : CodeComputable fun y : KnownInput => y.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have source : CodeComputable fun y : KnownInput => y.1.2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have target : CodeComputable fun y : KnownInput => y.1.2.2.2.2 := snd.comp (snd.comp (snd.comp (snd.comp fst)))
  have subjects : CodeComputable fun y : KnownInput =>
      (Inputs.schematic.send y.1.2.1 y.2 y.1.2.2.1 y.1.2.2.2.1).toList :=
    option_toList (send_computable'.comp (pair sites (pair snd (pair depth source))))
  exact (list_flatMap subjects (list_flatMap (lookupTable_computable.comp (pair (table.comp fst) snd))
    (replyEntries_computable.comp (pair (pair (sites.comp (fst.comp fst)) (pair (depth.comp (fst.comp fst))
      (pair (target.comp (fst.comp fst)) (snd.comp (fst.comp fst))))) snd)))).of_eq fun _ => rfl

/-- What a step premise reads: the suggested values, the stepper's answers, the rank, the frame, the bindings, the
premise, and its source and target. -/
abbrev StepInput := List Pattern × Table (Witness × Pattern) × ℕ × Frame × Bindings × Premise × Pattern × Pattern

theorem stepAt_computable :
    CodeComputable fun z : StepInput =>
      stepAt z.1 (lookupTable z.2.1) z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2 := by
  have table : CodeComputable fun z : StepInput => z.2.1 := fst.comp snd
  have rank : CodeComputable fun z : StepInput => z.2.2.1 := fst.comp (snd.comp snd)
  have sites : CodeComputable fun z : StepInput => z.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have current : CodeComputable fun z : StepInput => z.2.2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have premise : CodeComputable fun z : StepInput => z.2.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have source : CodeComputable fun z : StepInput => z.2.2.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
  have target : CodeComputable fun z : StepInput => z.2.2.2.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
  have depth : CodeComputable fun z : StepInput => Inputs.schematic.level z.2.2.2.1 z.2.2.2.2.2.1 :=
    level_computable.comp (pair sites premise)
  exact (list_flatMap (supplied_computable.comp (pair fst (pair rank (pair current
      (missing_computable'.comp (pair current source))))))
    (knownEntries_computable.comp (pair (pair (table.comp fst) (pair (sites.comp fst) (pair (depth.comp fst)
      (pair (source.comp fst) (target.comp fst))))) snd))).of_eq fun _ => rfl

/-- What one member's proofs contribute to the choices of one proof per member. -/
abbrev ProofsInput := (Bindings × List (List (Witness × Bindings))) × List (Witness × Bindings) × List (List Witness)

theorem forAllProofs_computable :
    CodeComputable fun w : Bindings × List (List (Witness × Bindings)) => forAllProofs w.1 w.2 := by
  have proofs : CodeComputable fun v : ProofsInput => v.2.1.map Prod.fst :=
    list_map (members := fun v : ProofsInput => v.2.1) (image := fun _ result => result.1) (fst.comp snd)
      (fst.comp snd)
  have extend : CodeComputable₂ fun (v : ProofsInput) (proof : Witness) => v.2.2.map (proof :: ·) :=
    list_map (members := fun y : ProofsInput × Witness => y.1.2.2) (image := fun y rest => y.2 :: rest)
      (snd.comp (snd.comp fst)) (list_cons (snd.comp fst) snd)
  have step : CodeComputable fun v : ProofsInput => (v.2.1.map Prod.fst).flatMap fun proof => v.2.2.map (proof :: ·) :=
    list_flatMap (members := fun v : ProofsInput => v.2.1.map Prod.fst)
      (image := fun v proof => v.2.2.map (proof :: ·)) proofs extend
  have chosen : CodeComputable fun w : Bindings × List (List (Witness × Bindings)) =>
      w.2.foldr (fun results rest => (results.map Prod.fst).flatMap fun proof => rest.map (proof :: ·)) [[]] :=
    list_foldr (members := fun w : Bindings × List (List (Witness × Bindings)) => w.2) (start := fun _ => [[]])
      (step := fun _ results rest => (results.map Prod.fst).flatMap fun proof => rest.map (proof :: ·))
      snd (const [[]]) step
  have entry : CodeComputable₂ fun (w : Bindings × List (List (Witness × Bindings))) (proofs : List Witness) =>
      ((Witness.forAll proofs, w.1) : Witness × Bindings) :=
    pair (EngineCoded.forAll_computable.comp snd) (fst.comp fst)
  exact (list_map (members := fun w : Bindings × List (List (Witness × Bindings)) =>
      w.2.foldr (fun results rest => (results.map Prod.fst).flatMap fun proof => rest.map (proof :: ·)) [[]])
    (image := fun w proofs => ((Witness.forAll proofs, w.1) : Witness × Bindings)) chosen entry).of_eq fun _ => rfl

/-- What a premise reads within a fuel: the fuel, the reading and what its bodies pass on. -/
abbrev PortCall (ι : Type) := ℕ × PortReading ι × List (List (Witness × Bindings))

theorem freshPass_computable :
    CodeComputable₂ fun (y : PortCall ι) (condition : FreshnessCondition) => freshPass y.2.1 condition := by
  have guard : CodeComputable fun w : PortCall ι × FreshnessCondition =>
      Guard.fresh (some w.1.2.1.2.1) w.1.2.1.2.2.1 w.2 :=
    (fresh_computable'.comp (pair (fst.comp (snd.comp (fst.comp (snd.comp fst))))
      (pair (fst.comp (snd.comp (snd.comp (fst.comp (snd.comp fst))))) snd))).of_eq fun _ => rfl
  have base : CodeComputable₂ fun (_ : PortCall ι × FreshnessCondition) (b : Bindings) =>
      ((Witness.base b, b) : Witness × Bindings) :=
    pair (EngineCoded.base_computable.comp snd) snd
  exact (list_map (members := fun w : PortCall ι × FreshnessCondition =>
      Guard.fresh (some w.1.2.1.2.1) w.1.2.1.2.2.1 w.2)
    (image := fun _ b => ((Witness.base b, b) : Witness × Bindings)) guard base).of_eq fun _ => rfl

theorem stepPass_computable (suggested : CodeComputable proposals) :
    CodeComputable fun w : PortCall ι × Pattern × Pattern => stepPass proposals w.1.2.1 w.2.1 w.2.2 := by
  have reading : CodeComputable fun w : PortCall ι × Pattern × Pattern => w.1.2.1 := fst.comp (snd.comp fst)
  have hints : CodeComputable fun w : PortCall ι × Pattern × Pattern => proposals w.1.2.1.1.1 :=
    suggested.comp (fst.comp (fst.comp reading))
  have table : CodeComputable fun w : PortCall ι × Pattern × Pattern => w.1.2.1.1.2.2 :=
    snd.comp (snd.comp (fst.comp reading))
  have rank : CodeComputable fun w : PortCall ι × Pattern × Pattern => w.1.2.1.1.2.1 :=
    fst.comp (snd.comp (fst.comp reading))
  have sites : CodeComputable fun w : PortCall ι × Pattern × Pattern => w.1.2.1.2.1 := fst.comp (snd.comp reading)
  have current : CodeComputable fun w : PortCall ι × Pattern × Pattern => w.1.2.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp reading))
  have premise : CodeComputable fun w : PortCall ι × Pattern × Pattern => w.1.2.1.2.2.2 :=
    snd.comp (snd.comp (snd.comp reading))
  exact (stepAt_computable.comp (pair hints (pair table (pair rank (pair sites (pair current (pair premise
    (pair (fst.comp snd) (snd.comp snd))))))))).of_eq fun _ => rfl

variable (envs : ι → Engine.RelationEnv) (languages : ι → LanguageDef.Source)

theorem queryPass_computable (relations : TuplesComputable envs) :
    CodeComputable fun w : PortCall ι × String × List Pattern => queryPass envs languages w.1.2.1 w.2.1 w.2.2 := by
  have reading : CodeComputable fun w : PortCall ι × String × List Pattern => w.1.2.1 := fst.comp (snd.comp fst)
  have query : CodeComputable fun w : PortCall ι × String × List Pattern =>
      Guard.query (some w.1.2.1.2.1) (envs w.1.2.1.1.1) (languages w.1.2.1.1.1) w.1.2.1.2.2.1 w.2.1 w.2.2 :=
    ((query_computable' relations languages).comp (pair (fst.comp (fst.comp reading))
      (pair (fst.comp (snd.comp reading)) (pair (fst.comp (snd.comp (snd.comp reading)))
        (pair (fst.comp snd) (snd.comp snd)))))).of_eq fun _ => rfl
  have base : CodeComputable₂ fun (_ : PortCall ι × String × List Pattern) (b : Bindings) =>
      ((Witness.base b, b) : Witness × Bindings) :=
    pair (EngineCoded.base_computable.comp snd) snd
  exact (list_map (members := fun w : PortCall ι × String × List Pattern =>
      Guard.query (some w.1.2.1.2.1) (envs w.1.2.1.1.1) (languages w.1.2.1.1.1) w.1.2.1.2.2.1 w.2.1 w.2.2)
    (image := fun _ b => ((Witness.base b, b) : Witness × Bindings)) query base).of_eq fun _ => rfl

theorem forAllPass_computable :
    CodeComputable fun w : PortCall ι × String × String × Premise => forAllPass w.1.2.1 w.1.2.2 w.2.1 := by
  have current : CodeComputable fun w : PortCall ι × String × String × Premise => w.1.2.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp (fst.comp (snd.comp fst))))
  have members : CodeComputable fun w : PortCall ι × String × String × Premise =>
      elementsOf (w.1.2.1.2.2.1.lookup w.2.1) :=
    (elementsOf_computable.comp (lookup_computable.comp (pair current (fst.comp snd)))).of_eq fun _ => rfl
  have proofs : CodeComputable₂ fun (w : PortCall ι × String × String × Premise) (_ : List Pattern) =>
      forAllProofs w.1.2.1.2.2.1 w.1.2.2 :=
    (forAllProofs_computable.comp (pair (current.comp fst) (snd.comp (snd.comp (fst.comp fst))))).of_eq fun _ => rfl
  exact (option_casesOn (option := fun w : PortCall ι × String × String × Premise =>
      elementsOf (w.1.2.1.2.2.1.lookup w.2.1))
    (onNone := fun _ => ([] : List (Witness × Bindings))) (onSome := fun w _ => forAllProofs w.1.2.1.2.2.1 w.1.2.2)
    members (const []) proofs).of_eq fun _ => rfl

theorem portCombine_computable (relations : TuplesComputable envs) (suggested : CodeComputable proposals) :
    CodeComputable fun y : PortCall ι => portCombine proposals envs languages y.2.1 y.2.2 := by
  have source : CodeComputable fun p : ScopedStepPremise => p.source :=
    (fst.comp (snd.comp (snd.comp scoped_fields))).of_eq fun _ => rfl
  have target : CodeComputable fun p : ScopedStepPremise => p.target :=
    (snd.comp (snd.comp (snd.comp scoped_fields))).of_eq fun _ => rfl
  have stepped : CodeComputable₂ fun (y : PortCall ι) (premise : ScopedStepPremise) =>
      stepPass proposals y.2.1 premise.source premise.target :=
    ((stepPass_computable proposals suggested).comp (pair fst (pair (source.comp snd) (target.comp snd)))).of_eq
      fun _ => rfl
  exact (premise_cases (premise := fun y : PortCall ι => y.2.1.2.2.2)
    (onFresh := fun y => freshPass y.2.1) (onCongruence := fun y => stepPass proposals y.2.1)
    (onScoped := fun y premise => stepPass proposals y.2.1 premise.source premise.target)
    (onQuery := fun y => queryPass envs languages y.2.1)
    (onForAll := fun y collection _ _ => forAllPass y.2.1 y.2.2 collection)
    (snd.comp (snd.comp (snd.comp (fst.comp snd)))) freshPass_computable (stepPass_computable proposals suggested)
    stepped (queryPass_computable envs languages relations) forAllPass_computable).of_eq fun _ => rfl

/-- **What a premise passes on is computable on codes**, in the index of the language, the rank, the stepper's
answers, the frame, the bindings and the premise. -/
theorem portAt_uniform (relations : TuplesComputable envs) (suggested : CodeComputable proposals) :
    CodeComputable fun x : PortReading ι =>
      portAt (envs x.1.1) (languages x.1.1) (proposals x.1.1) (lookupTable x.1.2.2) x.1.2.1 x.2.1 x.2.2.1 x.2.2.2 :=
  ((fuel (run := portRun proposals envs languages) (base := fun x => portCombine proposals envs languages x [])
    (calls := fun _ x => bodies x) (combine := fun _ x values => portCombine proposals envs languages x values)
    (fun _ => rfl) (fun _ _ => rfl)
    ((portCombine_computable proposals envs languages relations suggested).comp (pair (const 0) (pair id (const []))))
    (bodies_computable.comp snd) (portCombine_computable proposals envs languages relations suggested)).comp
    (pair (nat_add (code'.comp (snd.comp (snd.comp snd))) (const 1)) id)).of_eq fun x =>
    portRun_eq proposals envs languages _ x (Nat.lt_succ_self _)

end Codes

/-! ## A level of the interpreter, in rounds of requests -/

section Rounds

open Mettapedia.Computability CodeComputable
open EngineCoded (Table lookupTable instancesAfter nextQuestions proceedFor instancesAfter_rounds
  instancesAfter_computable nextQuestions_computable conversation_eq ruleAt noRule)
open EngineCoded.Schematic (TuplesComputable)
open EngineCoded.Schematic.Uniform (matchLeft_computable' start_computable' next_computable' ruleReduct_computable'
  rule_premises)

/-- A rule instance part way through its premises: the index of the language and the rank of the level below, the
index of the rule, the rule, the frame of the next premise, the premises still to read, the bindings of the match,
the bindings so far, and the witnesses of the premises read so far. -/
abbrev Item (ι : Type) := (ι × ℕ) × ℕ × RewriteRule × Frame × List Premise × Bindings × Bindings × List Witness

namespace Item

variable {ι : Type} (it : Item ι)

/-- The index of the language. -/
abbrev language : ι := it.1.1
/-- The rank of the level below. -/
abbrev rank : ℕ := it.1.2
/-- The index of the rule. -/
abbrev index : ℕ := it.2.1
/-- The rule. -/
abbrev rule : RewriteRule := it.2.2.1
/-- The frame of the next premise. -/
abbrev sites : Frame := it.2.2.2.1
/-- The premises still to read. -/
abbrev pending : List Premise := it.2.2.2.2.1
/-- The bindings of the match. -/
abbrev initial : Bindings := it.2.2.2.2.2.1
/-- The bindings so far. -/
abbrev current : Bindings := it.2.2.2.2.2.2.1
/-- The witnesses of the premises read so far. -/
abbrev proofs : List Witness := it.2.2.2.2.2.2.2

end Item

variable {ι : Type} (envs : ι → Engine.RelationEnv) (languages : ι → LanguageDef.Source) (proposals : ι → List Pattern)

/-- The requests of an item in its round: those of its next premise. -/
def itemQuestions (_ : ℕ) (it : Item ι) : List Pattern :=
  Option.casesOn (motive := fun _ => List Pattern) it.pending.head? [] fun p =>
    questionsAt (proposals it.language) it.rank it.sites it.current p

/-- An item after reading its next premise with one of its results. -/
def advanceItem (it : Item ι) (entry : Witness × Bindings) : Item ι :=
  (it.1, it.index, it.rule, Inputs.schematic.next it.sites, it.pending.tail, it.initial, entry.2,
    it.proofs ++ [entry.1])

/-- An item after its round, with a stepper for its requests; an item with no premise left stays as it is. -/
def passItem (_ : ℕ) (recursive : Pattern → List (Witness × Pattern)) (it : Item ι) : List (Item ι) :=
  Option.casesOn (motive := fun _ => List (Item ι)) it.pending.head? [it] fun p =>
    (portAt (envs it.language) (languages it.language) (proposals it.language) recursive it.rank it.sites it.current
      p).map (advanceItem it)

/-- What an item completes to: its remaining premises read with the stepper, then the reduct of its rule. -/
def completeItem (recursive : Pattern → List (Witness × Pattern)) (it : Item ι) : List (Witness × Pattern) :=
  (portsAt (envs it.language) (languages it.language) (proposals it.language) recursive it.rank it.sites it.pending
    it.current).filterMap fun entry =>
      (ruleReduct? it.rule entry.2 .schematic).map fun target => (.rule it.index it.initial (it.proofs ++ entry.1), target)

/-- What an item with no premise left completes to. -/
def finalOf (it : Item ι) : List (Witness × Pattern) :=
  (ruleReduct? it.rule it.current .schematic).toList.map fun target => (.rule it.index it.initial it.proofs, target)

/-- The items a level starts from: every match of the left side of every rule, in the order of the rules and of the
matcher. -/
def startOf (k : ℕ) (i : ι) (source : Pattern) : List (Item ι) :=
  (List.range (languages i).rewrites.length).flatMap fun j =>
    (Inputs.schematic.matchLeft (ruleAt (languages i) j) source).map fun initial =>
      ((i, 2 * k), j, ruleAt (languages i) j, Inputs.schematic.start (ruleAt (languages i) j),
        (ruleAt (languages i) j).premises, initial, initial, [])

/-- The rounds a level takes: enough for every rule to read all its premises. -/
def roundCount (language : LanguageDef.Source) : ℕ := (language.rewrites.map fun rule => rule.premises.length).sum

/-- The questions of a level for the round after the given answers, in the language of the argument. -/
def levelAsk (k : ℕ) (x : ι × Pattern) (answers : List (List (List (Witness × Pattern)))) : List (ι × Pattern) :=
  (nextQuestions (itemQuestions proposals) (passItem envs languages proposals) (startOf languages k x.1 x.2)
    answers).map fun q => (x.1, q)

/-- The end of a level: what its items complete to after the rounds. -/
def levelFinish (k : ℕ) (x : ι × Pattern) (answers : List (List (List (Witness × Pattern)))) :
    List (Witness × Pattern) :=
  (instancesAfter (itemQuestions proposals) (passItem envs languages proposals) (startOf languages k x.1 x.2)
    answers).flatMap finalOf

/-- The interpreter's output, for a family of languages, environments and suggested values. -/
def familyMirror (k : ℕ) (x : ι × Pattern) : List (Witness × Pattern) :=
  mirror (envs x.1) (languages x.1) (proposals x.1) k x.2

theorem passItem_complete (r : ℕ) (recursive : Pattern → List (Witness × Pattern)) (it : Item ι) :
    (passItem envs languages proposals r recursive it).flatMap (completeItem envs languages proposals recursive) =
      completeItem envs languages proposals recursive it := by
  obtain ⟨context, index, rule, sites, pending, initial, current, proofs⟩ := it
  cases pending with
  | nil => simp [passItem, Item.pending]
  | cons p rest =>
    simp only [passItem, completeItem, advanceItem, Item.language, Item.rank, Item.index, Item.rule, Item.sites,
      Item.pending, Item.initial, Item.current, Item.proofs, List.head?_cons, List.tail_cons, portsAt,
      List.flatMap_map, List.filterMap_flatMap, List.filterMap_map]
    refine List.flatMap_congr fun entry _ => List.filterMap_congr fun rest' _ => ?_
    simp only [Function.comp_apply, List.append_assoc, List.singleton_append]

theorem completeItem_final (recursive : Pattern → List (Witness × Pattern)) (it : Item ι) (done : it.pending = []) :
    completeItem envs languages proposals recursive it = finalOf it := by
  obtain ⟨context, index, rule, sites, pending, initial, current, proofs⟩ := it
  simp only [Item.pending] at done
  subst done
  simp only [completeItem, finalOf, portsAt, Item.index, Item.rule, Item.initial, Item.current, Item.proofs,
    List.append_nil, List.filterMap_cons, List.filterMap_nil]
  cases ruleReduct? rule current .schematic <;> rfl

theorem proceedFor_complete (recursive : Pattern → List (Witness × Pattern)) (start : List (Item ι)) : ∀ r : ℕ,
    (proceedFor (passItem envs languages proposals) recursive start r).flatMap
        (completeItem envs languages proposals recursive) =
      start.flatMap (completeItem envs languages proposals recursive)
  | 0 => rfl
  | r + 1 => by
      rw [proceedFor, List.flatMap_assoc, ← proceedFor_complete recursive start r]
      exact List.flatMap_congr fun it _ => passItem_complete envs languages proposals r recursive it

theorem proceedFor_pending (recursive : Pattern → List (Witness × Pattern)) (start : List (Item ι)) (count : ℕ)
    (bounded : ∀ it ∈ start, it.pending.length ≤ count) : ∀ (r : ℕ),
      ∀ it ∈ proceedFor (passItem envs languages proposals) recursive start r, it.pending.length ≤ count - r
  | 0 => bounded
  | r + 1 => by
      intro after mem
      rw [proceedFor, List.mem_flatMap] at mem
      obtain ⟨it, before, passed⟩ := mem
      have earlier := proceedFor_pending recursive start count bounded r it before
      obtain ⟨context, index, rule, sites, pending, initial, current, proofs⟩ := it
      cases pending with
      | nil =>
        simp only [passItem, Item.pending, List.head?_nil, List.mem_singleton] at passed
        subst passed
        exact Nat.zero_le _
      | cons p rest =>
        simp only [passItem, Item.pending, List.head?_cons, List.mem_map] at passed
        obtain ⟨entry, _, rfl⟩ := passed
        simp only [advanceItem, Item.pending, List.tail_cons, List.length_cons] at earlier ⊢
        omega

theorem ruleAt_pending_le (language : LanguageDef.Source) (j : ℕ) :
    (ruleAt language j).premises.length ≤ roundCount language := by
  unfold ruleAt roundCount
  rw [List.getD_eq_getElem?_getD]
  by_cases inside : j < language.rewrites.length
  · rw [List.getElem?_eq_getElem inside, Option.getD_some]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem inside, rfl⟩)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt inside), Option.getD_none]
    simp [noRule]

theorem startOf_pending (k : ℕ) (i : ι) (source : Pattern) :
    ∀ it ∈ startOf languages k i source, it.pending.length ≤ roundCount (languages i) := by
  intro it mem
  simp only [startOf, List.mem_flatMap, List.mem_map] at mem
  obtain ⟨j, _, initial, _, rfl⟩ := mem
  exact ruleAt_pending_le (languages i) j

/-- **A round depends on its stepper only through its requests.** -/
theorem passItem_local (stepper : Pattern → List (Witness × Pattern)) :
    ∀ (r : ℕ) (it : Item ι) (other : Pattern → List (Witness × Pattern)),
      (∀ q ∈ itemQuestions proposals r it, other q = stepper q) →
        passItem envs languages proposals r other it = passItem envs languages proposals r stepper it := by
  intro r it other agree
  obtain ⟨context, index, rule, sites, pending, initial, current, proofs⟩ := it
  cases pending with
  | nil => rfl
  | cons p rest =>
    simp only [passItem, itemQuestions, Item.language, Item.rank, Item.sites, Item.pending, Item.current,
      List.head?_cons] at agree ⊢
    rw [portAt_congr (proposals context.1) context.2 sites current p agree]

/-- **A level, from the items it starts from.** -/
theorem mirror_succ_items (i : ι) (k : ℕ) (source : Pattern) :
    mirror (envs i) (languages i) (proposals i) (k + 1) source =
      (startOf languages k i source).flatMap
        (completeItem envs languages proposals (mirror (envs i) (languages i) (proposals i) k)) := by
  rw [mirror, startOf, List.flatMap_assoc, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun j _ => ?_
  have same : (languages i).rewrites.get j = ruleAt (languages i) j := by
    rw [ruleAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some, List.get_eq_getElem]
  rw [same, List.flatMap_map]
  refine List.flatMap_congr fun initial _ => ?_
  simp only [completeItem, Item.language, Item.rank, Item.index, Item.rule, Item.sites, Item.pending, Item.initial,
    Item.current, Item.proofs, List.nil_append]

/-- **A level is a dialogue**: the rounds of requests of its items, each answered by the level below, and then what
its items complete to. -/
theorem familyMirror_succ (k : ℕ) (x : ι × Pattern) :
    familyMirror envs languages proposals (k + 1) x =
      conversation (levelAsk envs languages proposals) (levelFinish envs languages proposals)
        (familyMirror envs languages proposals k) k x (roundCount (languages x.1)) [] := by
  obtain ⟨i, source⟩ := x
  rw [conversation_eq]
  have grow : (fun answers : List (List (List (Witness × Pattern))) => answers ++
      [(levelAsk envs languages proposals k (i, source) answers).map (familyMirror envs languages proposals k)]) =
      fun answers => answers ++ [(nextQuestions (itemQuestions proposals) (passItem envs languages proposals)
        (startOf languages k i source) answers).map (mirror (envs i) (languages i) (proposals i) k)] := by
    funext answers
    simp only [levelAsk, List.map_map]
    rfl
  rw [grow]
  dsimp only [levelFinish]
  rw [instancesAfter_rounds _ _ (passItem_local envs languages proposals _)]
  change mirror (envs i) (languages i) (proposals i) (k + 1) source = _
  rw [mirror_succ_items, ← proceedFor_complete envs languages proposals _ _ (roundCount (languages i))]
  refine List.flatMap_congr fun it mem => completeItem_final envs languages proposals _ it ?_
  have bounded := proceedFor_pending envs languages proposals _ _ (roundCount (languages i))
    (startOf_pending languages k i source) (roundCount (languages i)) it mem
  rw [Nat.sub_self] at bounded
  exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp bounded)

end Rounds

/-! ## The interpreter on codes -/

section RoundCodes

open Mettapedia.Computability CodeComputable
open EngineCoded (Table lookupTable instancesAfter nextQuestions instancesAfter_computable nextQuestions_computable
  ruleAt noRule)
open EngineCoded.Schematic (TuplesComputable)
open EngineCoded.Schematic.Uniform (matchLeft_computable' start_computable' next_computable' ruleReduct_computable'
  rule_premises)

variable {ι : Type} [Coded ι]

namespace Item

theorem language_computable : CodeComputable fun it : Item ι => it.language := (fst.comp fst).of_eq fun _ => rfl
theorem rank_computable : CodeComputable fun it : Item ι => it.rank := (snd.comp fst).of_eq fun _ => rfl
theorem index_computable : CodeComputable fun it : Item ι => it.index := (fst.comp snd).of_eq fun _ => rfl
theorem rule_computable : CodeComputable fun it : Item ι => it.rule := (fst.comp (snd.comp snd)).of_eq fun _ => rfl
theorem sites_computable : CodeComputable fun it : Item ι => it.sites :=
  (fst.comp (snd.comp (snd.comp snd))).of_eq fun _ => rfl
theorem pending_computable : CodeComputable fun it : Item ι => it.pending :=
  (fst.comp (snd.comp (snd.comp (snd.comp snd)))).of_eq fun _ => rfl
theorem initial_computable : CodeComputable fun it : Item ι => it.initial :=
  (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))).of_eq fun _ => rfl
theorem current_computable : CodeComputable fun it : Item ι => it.current :=
  (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))).of_eq fun _ => rfl
theorem proofs_computable : CodeComputable fun it : Item ι => it.proofs :=
  (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))).of_eq fun _ => rfl

end Item

variable (envs : ι → Engine.RelationEnv) (languages : ι → LanguageDef.Source) (proposals : ι → List Pattern)

theorem itemQuestions_computable (suggested : CodeComputable proposals) :
    CodeComputable fun input : ℕ × Item ι => itemQuestions proposals input.1 input.2 := by
  have item : CodeComputable fun y : (ℕ × Item ι) × Premise => y.1.2 := snd.comp fst
  have asked : CodeComputable₂ fun (input : ℕ × Item ι) (p : Premise) =>
      questionsAt (proposals input.2.language) input.2.rank input.2.sites input.2.current p :=
    ((questionsAt_uniform proposals suggested).comp (pair (pair (Item.language_computable.comp item)
      (Item.rank_computable.comp item)) (pair (Item.sites_computable.comp item)
        (pair (Item.current_computable.comp item) snd)))).of_eq fun _ => rfl
  exact (option_casesOn (option := fun input : ℕ × Item ι => input.2.pending.head?)
    (onNone := fun _ => ([] : List Pattern))
    (onSome := fun input p => questionsAt (proposals input.2.language) input.2.rank input.2.sites input.2.current p)
    (list_head? (Item.pending_computable.comp snd)) (const []) asked).of_eq fun _ => rfl

theorem advanceItem_computable : CodeComputable₂ (advanceItem (ι := ι)) := by
  have item : CodeComputable fun y : Item ι × (Witness × Bindings) => y.1 := fst
  exact (pair (fst.comp item) (pair (Item.index_computable.comp item) (pair (Item.rule_computable.comp item)
    (pair (next_computable'.comp (Item.sites_computable.comp item)) (pair (list_tail (Item.pending_computable.comp item))
      (pair (Item.initial_computable.comp item) (pair (snd.comp snd) (list_append (Item.proofs_computable.comp item)
        (list_cons (fst.comp snd) (const [])))))))))).of_eq fun _ => rfl

theorem passItem_computable (relations : TuplesComputable envs) (suggested : CodeComputable proposals) :
    CodeComputable fun input : ℕ × Table (Witness × Pattern) × Item ι =>
      passItem envs languages proposals input.1 (lookupTable input.2.1) input.2.2 := by
  have item : CodeComputable fun y : (ℕ × Table (Witness × Pattern) × Item ι) × Premise => y.1.2.2 :=
    snd.comp (snd.comp fst)
  have reading : CodeComputable fun y : (ℕ × Table (Witness × Pattern) × Item ι) × Premise =>
      (((y.1.2.2.language, y.1.2.2.rank, y.1.2.1), y.1.2.2.sites, y.1.2.2.current, y.2) : PortReading ι) :=
    (pair (pair (Item.language_computable.comp item) (pair (Item.rank_computable.comp item) (fst.comp (snd.comp fst))))
      (pair (Item.sites_computable.comp item) (pair (Item.current_computable.comp item) snd))).of_eq fun _ => rfl
  have passed : CodeComputable₂ fun (input : ℕ × Table (Witness × Pattern) × Item ι) (p : Premise) =>
      (portAt (envs input.2.2.language) (languages input.2.2.language) (proposals input.2.2.language)
        (lookupTable input.2.1) input.2.2.rank input.2.2.sites input.2.2.current p).map (advanceItem input.2.2) :=
    list_map (members := fun y : (ℕ × Table (Witness × Pattern) × Item ι) × Premise =>
        portAt (envs y.1.2.2.language) (languages y.1.2.2.language) (proposals y.1.2.2.language)
          (lookupTable y.1.2.1) y.1.2.2.rank y.1.2.2.sites y.1.2.2.current y.2)
      (image := fun y entry => advanceItem y.1.2.2 entry)
      (((portAt_uniform proposals envs languages relations suggested).comp reading).of_eq fun _ => rfl)
      ((advanceItem_computable.comp (pair (item.comp fst) snd)).of_eq fun _ => rfl)
  exact (option_casesOn (option := fun input : ℕ × Table (Witness × Pattern) × Item ι => input.2.2.pending.head?)
    (onNone := fun input => [input.2.2])
    (onSome := fun input p => (portAt (envs input.2.2.language) (languages input.2.2.language)
      (proposals input.2.2.language) (lookupTable input.2.1) input.2.2.rank input.2.2.sites input.2.2.current p).map
        (advanceItem input.2.2))
    (list_head? (Item.pending_computable.comp (snd.comp snd))) (list_cons (snd.comp snd) (const [])) passed).of_eq
    fun _ => rfl

theorem finalOf_computable : CodeComputable (finalOf (ι := ι)) := by
  have reduct : CodeComputable fun it : Item ι => ruleReduct? it.rule it.current .schematic :=
    (ruleReduct_computable'.comp (pair Item.rule_computable Item.current_computable)).of_eq fun _ => rfl
  have proof : CodeComputable fun it : Item ι => Witness.rule it.index it.initial it.proofs :=
    (EngineCoded.rule_computable.comp (pair Item.index_computable (pair Item.initial_computable
      Item.proofs_computable))).of_eq fun _ => rfl
  exact (list_map (members := fun it : Item ι => (ruleReduct? it.rule it.current .schematic).toList)
    (image := fun it target => (Witness.rule it.index it.initial it.proofs, target))
    (option_toList reduct) (pair (proof.comp fst) snd)).of_eq fun _ => rfl

theorem startOf_computable (rewrites : CodeComputable fun i => (languages i).rewrites) :
    CodeComputable fun x : ℕ × ι × Pattern => startOf languages x.1 x.2.1 x.2.2 := by
  have ruleOf : CodeComputable fun y : ι × ℕ => ruleAt (languages y.1) y.2 :=
    (list_getD noRule (rewrites.comp fst) snd).of_eq fun _ => rfl
  have chosen : CodeComputable fun y : ((ℕ × ι × Pattern) × ℕ) × Bindings => ruleAt (languages y.1.1.2.1) y.1.2 :=
    (ruleOf.comp (pair (fst.comp (snd.comp (fst.comp fst))) (snd.comp fst))).of_eq fun _ => rfl
  have item : CodeComputable₂ fun (y : (ℕ × ι × Pattern) × ℕ) (initial : Bindings) =>
      (((y.1.2.1, 2 * y.1.1), y.2, ruleAt (languages y.1.2.1) y.2,
        Inputs.schematic.start (ruleAt (languages y.1.2.1) y.2), (ruleAt (languages y.1.2.1) y.2).premises, initial,
        initial, []) : Item ι) :=
    (pair (pair (fst.comp (snd.comp (fst.comp fst))) (nat_mul (const 2) (fst.comp (fst.comp fst))))
      (pair (snd.comp fst) (pair chosen (pair (start_computable'.comp chosen) (pair (rule_premises.comp chosen)
        (pair snd (pair snd (const [])))))))).of_eq fun _ => rfl
  have matched : CodeComputable₂ fun (x : ℕ × ι × Pattern) (j : ℕ) =>
      (Inputs.schematic.matchLeft (ruleAt (languages x.2.1) j) x.2.2).map fun initial =>
        (((x.2.1, 2 * x.1), j, ruleAt (languages x.2.1) j, Inputs.schematic.start (ruleAt (languages x.2.1) j),
          (ruleAt (languages x.2.1) j).premises, initial, initial, []) : Item ι) :=
    list_map (members := fun y : (ℕ × ι × Pattern) × ℕ =>
        Inputs.schematic.matchLeft (ruleAt (languages y.1.2.1) y.2) y.1.2.2)
      (image := fun y initial => (((y.1.2.1, 2 * y.1.1), y.2, ruleAt (languages y.1.2.1) y.2,
        Inputs.schematic.start (ruleAt (languages y.1.2.1) y.2), (ruleAt (languages y.1.2.1) y.2).premises, initial,
        initial, []) : Item ι))
      ((matchLeft_computable'.comp (pair (ruleOf.comp (pair (fst.comp (snd.comp fst)) snd))
        (snd.comp (snd.comp fst)))).of_eq fun _ => rfl) item
  exact (list_flatMap (members := fun x : ℕ × ι × Pattern => List.range (languages x.2.1).rewrites.length)
    (image := fun x j => (Inputs.schematic.matchLeft (ruleAt (languages x.2.1) j) x.2.2).map fun initial =>
      (((x.2.1, 2 * x.1), j, ruleAt (languages x.2.1) j, Inputs.schematic.start (ruleAt (languages x.2.1) j),
        (ruleAt (languages x.2.1) j).premises, initial, initial, []) : Item ι))
    (list_range (list_length (rewrites.comp (fst.comp snd)))) matched).of_eq fun _ => rfl

theorem roundCount_computable (rewrites : CodeComputable fun i => (languages i).rewrites) :
    CodeComputable fun i => roundCount (languages i) :=
  (list_sum (list_map (members := fun i => (languages i).rewrites) (image := fun _ rule => rule.premises.length)
    rewrites (list_length (rule_premises.comp snd)))).of_eq fun _ => rfl

theorem levelAsk_computable (relations : TuplesComputable envs)
    (rewrites : CodeComputable fun i => (languages i).rewrites) (suggested : CodeComputable proposals) :
    CodeComputable fun input : ℕ × (ι × Pattern) × List (List (List (Witness × Pattern))) =>
      levelAsk envs languages proposals input.1 input.2.1 input.2.2 := by
  have asked : CodeComputable fun input : ℕ × (ι × Pattern) × List (List (List (Witness × Pattern))) =>
      nextQuestions (itemQuestions proposals) (passItem envs languages proposals)
        (startOf languages input.1 input.2.1.1 input.2.1.2) input.2.2 :=
    ((nextQuestions_computable (α := ℕ × ι × Pattern)
      (start := fun a => startOf languages a.1 a.2.1 a.2.2) (itemQuestions_computable proposals suggested)
      (passItem_computable envs languages proposals relations suggested)
      (startOf_computable languages rewrites)).comp (pair (pair fst (fst.comp snd)) (snd.comp snd))).of_eq
      fun _ => rfl
  exact (list_map (members := fun input : ℕ × (ι × Pattern) × List (List (List (Witness × Pattern))) =>
      nextQuestions (itemQuestions proposals) (passItem envs languages proposals)
        (startOf languages input.1 input.2.1.1 input.2.1.2) input.2.2)
    (image := fun input q => (input.2.1.1, q)) asked (pair (fst.comp (fst.comp (snd.comp fst))) snd)).of_eq
    fun _ => rfl

theorem levelFinish_computable (relations : TuplesComputable envs)
    (rewrites : CodeComputable fun i => (languages i).rewrites) (suggested : CodeComputable proposals) :
    CodeComputable fun input : ℕ × (ι × Pattern) × List (List (List (Witness × Pattern))) =>
      levelFinish envs languages proposals input.1 input.2.1 input.2.2 := by
  have items : CodeComputable fun input : ℕ × (ι × Pattern) × List (List (List (Witness × Pattern))) =>
      instancesAfter (itemQuestions proposals) (passItem envs languages proposals)
        (startOf languages input.1 input.2.1.1 input.2.1.2) input.2.2 :=
    ((instancesAfter_computable (α := ℕ × ι × Pattern)
      (start := fun a => startOf languages a.1 a.2.1 a.2.2) (itemQuestions_computable proposals suggested)
      (passItem_computable envs languages proposals relations suggested)
      (startOf_computable languages rewrites)).comp (pair (pair fst (fst.comp snd)) (snd.comp snd))).of_eq
      fun _ => rfl
  exact (list_flatMap (members := fun input : ℕ × (ι × Pattern) × List (List (List (Witness × Pattern))) =>
      instancesAfter (itemQuestions proposals) (passItem envs languages proposals)
        (startOf languages input.1 input.2.1.1 input.2.1.2) input.2.2)
    (image := fun _ it => finalOf it) items (finalOf_computable.comp snd)).of_eq fun _ => rfl

/-- **The interpreter is computable on codes, uniformly**: in an index of the language, its environment and its
suggested values, the bound and the term, when the environments' relations, the rule lists and the suggested values
are computable in the index. -/
theorem familyMirror_uniform (relations : TuplesComputable envs)
    (rewrites : CodeComputable fun i => (languages i).rewrites) (suggested : CodeComputable proposals) :
    CodeComputable₂ (familyMirror envs languages proposals) :=
  rounds (run := familyMirror envs languages proposals) (base := fun _ => [])
    (count := fun _ x => roundCount (languages x.1)) (ask := levelAsk envs languages proposals)
    (finish := levelFinish envs languages proposals) (fun _ => rfl) (familyMirror_succ envs languages proposals)
    (const []) ((roundCount_computable languages rewrites).comp (fst.comp snd))
    (levelAsk_computable envs languages proposals relations rewrites suggested)
    (levelFinish_computable envs languages proposals relations rewrites suggested)

/-- **The scoped interpreter is computable on codes, uniformly in coded languages**: in an index of the language,
its environment and its suggested values, the bound and the term. -/
theorem steps_uniform (relations : TuplesComputable envs)
    (rewrites : CodeComputable fun i => (languages i).rewrites) (suggested : CodeComputable proposals) :
    CodeComputable fun x : ι × ℕ × Pattern =>
      ScopedSearch.steps (envs x.1) (languages x.1) x.2.1 x.2.2 (proposals x.1) :=
  ((familyMirror_uniform envs languages proposals relations rewrites suggested).comp
    (pair (fst.comp snd) (pair fst (snd.comp snd)))).of_eq fun x => (steps_eq_mirror x.2.1 x.2.2).symm

end RoundCodes

/-- **The scoped interpreter of one language is computable on codes** when its environment's relations are. -/
theorem steps_computable (E : Engine.RelationEnv) (L : LanguageDef.Source) (hints : List Pattern)
    (relations : Mettapedia.Computability.CodeComputable₂ E.tuples) :
    Mettapedia.Computability.CodeComputable₂ fun n x => ScopedSearch.steps E L n x hints :=
  open Mettapedia.Computability.CodeComputable in
  ((steps_uniform (ι := ℕ) (fun _ => E) (fun _ => L) (fun _ => hints) (relations.comp snd) (const _) (const _)).comp
    (pair (const 0) id)).of_eq fun _ => rfl

/-- **The interpreter's enumeration, unconditionally**: for a language whose environment's relations are computable
on codes, the steps with their witnesses, the step relation and its finite paths are enumerable on codes, through
the interpreter itself. -/
theorem public_enumerable (E : Engine.RelationEnv) (L : LanguageDef.Source) (hints : List Pattern)
    (relations : Mettapedia.Computability.CodeComputable₂ E.tuples) :
    Mettapedia.Computability.EnumerableOnCodes (fun s (p : Witness × Pattern) => StepValid E L s p.1 p.2) ∧
      Mettapedia.Computability.EnumerableOnCodes (Step E L) ∧
        Mettapedia.Computability.EnumerableOnCodes (Relation.ReflTransGen (Step E L)) :=
  ScopedSearch.public_enumerable hints (steps_computable E L hints relations)

/-! ## The interpreter's outputs are the checker's listed witnesses -/

section Listed

open SchematicEnumeration (listing mem_listing_iff stepValid_iff_listed)
open Mettapedia.Computability (code)

variable (env : Engine.RelationEnv) (lang : LanguageDef.Source)

/-- **Every output of the interpreter is accepted by the checker.** -/
theorem steps_check {n : ℕ} {s : Pattern} {hints : List Pattern} {w : Witness} {t : Pattern}
    (out : (w, t) ∈ ScopedSearch.steps env lang n s hints) : checkStep env lang s w = some t :=
  (checkStep_eq_some_iff env lang w).mpr (ScopedSearch.steps_sound env lang out)

/-- **Every output of the interpreter is listed** by the checker's listing at every bound past its witness's
code. -/
theorem steps_listed {n : ℕ} {s : Pattern} {hints : List Pattern} {w : Witness} {t : Pattern}
    (out : (w, t) ∈ ScopedSearch.steps env lang n s hints) {bound : ℕ} (past : code w < bound) :
    (w, t) ∈ listing (fun _ : ℕ => env) lang 0 bound s :=
  (mem_listing_iff (fun _ : ℕ => env) lang).mpr ⟨past, ScopedSearch.steps_sound env lang out⟩

/-- **Every listed witness is an output of the interpreter from some bound on**, whatever values it suggests. -/
theorem listed_steps {bound : ℕ} {s : Pattern} {w : Witness} {t : Pattern} (hints : List Pattern)
    (listed : (w, t) ∈ listing (fun _ : ℕ => env) lang 0 bound s) :
    ∃ n, ∀ k ≥ n, (w, t) ∈ ScopedSearch.steps env lang k s hints :=
  (ScopedSearch.eventual_step env lang hints).mp ((mem_listing_iff (fun _ : ℕ => env) lang).mp listed).2

/-- **The interpreter's outputs over all bounds are exactly the listed witnesses.** -/
theorem outputs_iff_listed (hints : List Pattern) (s : Pattern) (w : Witness) (t : Pattern) :
    (∃ n, (w, t) ∈ ScopedSearch.steps env lang n s hints) ↔
      ∃ bound, (w, t) ∈ listing (fun _ : ℕ => env) lang 0 bound s :=
  (ScopedSearch.step_iff env lang hints).symm.trans (stepValid_iff_listed (fun _ : ℕ => env) lang 0 s w t)

/-- **At a bound the interpreter reports complete, its outputs are exactly the listed witnesses**, each at the
listing bound just past its witness's code: the interpreter is sound and complete up to that bound. -/
theorem steps_iff_listed {n : ℕ} {s : Pattern} {hints : List Pattern}
    (done : ScopedSearch.completeAt env lang n s hints) (w : Witness) (t : Pattern) :
    (w, t) ∈ ScopedSearch.steps env lang n s hints ↔ (w, t) ∈ listing (fun _ : ℕ => env) lang 0 (code w + 1) s :=
  ⟨fun out => steps_listed env lang out (Nat.lt_succ_self _),
    fun listed => (ScopedSearch.step_iff_of_complete env lang done).mp
      ((mem_listing_iff (fun _ : ℕ => env) lang).mp listed).2⟩

end Listed

/-! ## The interpreter and the equations -/

section Equations

open SchematicConversion (modulo_certified)
open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Conversion (rules dataOf)
open Mettapedia.Computability (certifies)

variable (env : Engine.RelationEnv) (lang : LanguageDef.Source)

/-- **Every output of the interpreter is a step modulo the equations**: it answers every internal request at the
written arguments, which conversion allows. -/
theorem steps_modulo {n : ℕ} {s : Pattern} {hints : List Pattern} {w : Witness} {t : Pattern}
    (out : (w, t) ∈ ScopedSearch.steps env lang n s hints) : StepModulo env lang s t :=
  ⟨s, t, (equivalentSetoid env lang).iseqv.refl s,
    ⟨w, stepValid_equational_of_presentation (equivalentSetoid env lang) w (ScopedSearch.steps_sound env lang out)⟩,
    (equivalentSetoid env lang).iseqv.refl t⟩

/-- **Every output of the interpreter has a certificate** of the uniform conversion checker, as a step modulo the
equations. -/
theorem steps_certified {n : ℕ} {s : Pattern} {hints : List Pattern} {w : Witness} {t : Pattern}
    (out : (w, t) ∈ ScopedSearch.steps env lang n s hints) :
    ∃ lines, certifies (rules env (dataOf lang)) lines (.modulo s t) = true :=
  (modulo_certified env lang s t).mp (steps_modulo env lang out)

end Equations

namespace Missed

open SchematicConversion (modulo_certified)
open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Conversion (rules dataOf)
open Mettapedia.Computability (certifies)
open SchematicFamilies (grown goRule grown_same)

theorem unmatched : Inputs.schematic.matchLeft goRule (.apply "B" []) = [] := by decide +kernel

theorem matched : Inputs.schematic.matchLeft goRule (.apply "A" []) = [[]] := by decide +kernel

/-- In the language where `B = A` and `A → C`, the interpreter outputs nothing from `B`, at every bound and with
any suggested values. -/
theorem steps_nil (n : ℕ) (hints : List Pattern) :
    ScopedSearch.steps Engine.RelationEnv.empty (grown 1) n (.apply "B" []) hints = [] := by
  rw [steps_eq_mirror]
  cases n with
  | zero => rfl
  | succ k =>
    rw [mirror_succ_items (fun _ : Unit => Engine.RelationEnv.empty) (fun _ => grown 1) (fun _ => hints) () k _]
    have started : startOf (fun _ : Unit => grown 1) k () (.apply "B" []) = [] := by
      have rules : List.range ((fun _ : Unit => grown 1) ()).rewrites.length = [0] := rfl
      rw [startOf, rules, List.flatMap_singleton]
      change (Inputs.schematic.matchLeft goRule (.apply "B" [])).map _ = []
      rw [unmatched]
      rfl
    rw [started]
    rfl

/-- In the same language, the interpreter steps `A` to `C` at every positive bound. -/
theorem steps_found (k : ℕ) (hints : List Pattern) :
    ScopedSearch.steps Engine.RelationEnv.empty (grown 1) (k + 1) (.apply "A" []) hints =
      [(.rule 0 [] [], .apply "C" [])] := by
  rw [steps_eq_mirror,
    mirror_succ_items (fun _ : Unit => Engine.RelationEnv.empty) (fun _ => grown 1) (fun _ => hints) () k _]
  have started : startOf (fun _ : Unit => grown 1) k () (.apply "A" []) =
      [(((), 2 * k), 0, goRule, Inputs.schematic.start goRule, goRule.premises, [], [], [])] := by
    have rules : List.range ((fun _ : Unit => grown 1) ()).rewrites.length = [0] := rfl
    rw [startOf, rules, List.flatMap_singleton]
    change (Inputs.schematic.matchLeft goRule (.apply "A" [])).map _ = _
    rw [matched]
    rfl
  rw [started, List.flatMap_singleton]
  rfl

/-- **The interpreter misses steps modulo the equations.** In the language where `B = A` and `A → C`, `B` steps to
`C` modulo the equations, with a certificate of the uniform conversion checker, while the interpreter outputs
nothing from `B` at any bound, with any suggested values; from `A` it outputs the step to `C`. -/
theorem modulo_missed :
    StepModulo Engine.RelationEnv.empty (grown 1) (.apply "B" []) (.apply "C" []) ∧
      (∃ lines, certifies (rules Engine.RelationEnv.empty (dataOf (grown 1))) lines
        (.modulo (.apply "B" []) (.apply "C" [])) = true) ∧
      (∀ n hints, ScopedSearch.steps Engine.RelationEnv.empty (grown 1) n (.apply "B" []) hints = []) ∧
      ∀ k hints, ScopedSearch.steps Engine.RelationEnv.empty (grown 1) (k + 1) (.apply "A" []) hints =
        [(.rule 0 [] [], .apply "C" [])] := by
  have checked : checkStep Engine.RelationEnv.empty (grown 1) (.apply "A" []) (.rule 0 [] []) =
      some (.apply "C" []) := by
    decide +kernel
  have modulo : StepModulo Engine.RelationEnv.empty (grown 1) (.apply "B" []) (.apply "C" []) :=
    ⟨.apply "A" [], .apply "C" [], grown_same,
      ⟨_, stepValid_equational_of_presentation (equivalentSetoid _ _) _
        ((checkStep_eq_some_iff _ _ _).mp checked)⟩,
      (equivalentSetoid _ _).iseqv.refl _⟩
  exact ⟨modulo, (modulo_certified _ _ _ _).mp modulo, steps_nil, steps_found⟩

end Missed

/-! ## What the interpreter costs

The output follows `mirror`. For each rule and each match of its left side, every premise in turn passes on some
entries for each entry it receives, and the output at a bound is at most the sum over the rules of the products of
their premises' factors (`levelBound`, `steps_length_le`). -/

section Cost

open RightElaborationOfTyping (bagFree bagFreeList)
open CoreReduction (nodeCount nodeCountList)

/-! ### Counting entries -/

/-- Expanding each item into at most `bound` entries gives at most `bound` entries per item. -/
theorem length_flatMap_le {α β : Type} (expand : α → List β) {bound : ℕ} :
    ∀ items : List α, (∀ item ∈ items, (expand item).length ≤ bound) →
      (items.flatMap expand).length ≤ items.length * bound
  | [], _ => by simp
  | item :: items, each => by
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have first := each item (List.mem_cons_self ..)
    have rest := length_flatMap_le expand items fun other member => each other (List.mem_cons_of_mem _ member)
    omega

/-- The same, with a bound for each item. -/
theorem length_flatMap_le_sum {α β : Type} (expand : α → List β) (bound : α → ℕ) :
    ∀ items : List α, (∀ item ∈ items, (expand item).length ≤ bound item) →
      (items.flatMap expand).length ≤ (items.map bound).sum
  | [], _ => by simp
  | item :: items, each => by
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    have first := each item (List.mem_cons_self ..)
    have rest := length_flatMap_le_sum expand bound items
      fun other member => each other (List.mem_cons_of_mem _ member)
    omega

/-- The same, with a factor on both sides. -/
theorem scaled_flatMap_le {α β : Type} (expand : α → List β) (scale : ℕ) {bound : ℕ} :
    ∀ items : List α, (∀ item ∈ items, scale * (expand item).length ≤ bound) →
      scale * (items.flatMap expand).length ≤ items.length * bound
  | [], _ => by simp
  | item :: items, each => by
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.mul_add]
    have first := each item (List.mem_cons_self ..)
    have rest := scaled_flatMap_le expand scale items fun other member => each other (List.mem_cons_of_mem _ member)
    omega

theorem flatMap_filterMap_le {α β γ : Type} (items : List α) (expand : α → List β) (keep : α → β → Option γ)
    {bound : ℕ} (each : ∀ item ∈ items, (expand item).length ≤ bound) :
    (items.flatMap fun item => (expand item).filterMap (keep item)).length ≤ items.length * bound :=
  length_flatMap_le _ items fun item member => (List.length_filterMap_le _ _).trans (each item member)

theorem product_le {T a b x y : ℕ} (positive : 1 ≤ T) (first : T * a ≤ T ^ x) (second : T * b ≤ T ^ y) :
    T * (a * b) ≤ T ^ (x + y) := by
  have grow : b ≤ T * b := Nat.le_mul_of_pos_left b positive
  calc T * (a * b) = (T * a) * b := (Nat.mul_assoc _ _ _).symm
    _ ≤ T ^ x * b := Nat.mul_le_mul_right _ first
    _ ≤ T ^ x * T ^ y := Nat.mul_le_mul_left _ (grow.trans second)
    _ = T ^ (x + y) := (pow_add T x y).symm

/-- Mathlib's `List.sum_le_length_nsmul`, for a sum of values of a function. -/
theorem sum_map_le {α : Type} (items : List α) (f : α → ℕ) {bound : ℕ} (each : ∀ x ∈ items, f x ≤ bound) :
    (items.map f).sum ≤ items.length * bound := by
  simpa using List.sum_le_length_nsmul (items.map f) bound (by simpa using each)

theorem map_finRange_get {α β : Type} (items : List α) (image : α → β) :
    (List.finRange items.length).map (fun i => image (items.get i)) = items.map image := by
  conv => rhs; rw [← List.map_get_finRange items]
  rw [List.map_map]
  rfl

/-- Erasing duplicates does not lengthen a list. -/
theorem length_eraseDups_le {α : Type} [BEq α] : ∀ values : List α, values.eraseDups.length ≤ values.length
  | [] => le_rfl
  | value :: values => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    exact Nat.succ_le_succ ((length_eraseDups_le _).trans (List.length_filter_le _ _))
termination_by values => values.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem length_sections_le {α : Type} (values : List α) : ∀ names : List String,
    (List.sections (names.map fun _ => values)).length ≤ values.length ^ names.length
  | [] => by simp [List.sections]
  | _ :: names => by
    rw [List.map_cons, List.sections, List.length_cons, pow_succ]
    exact (length_flatMap_le _ _ fun _ _ => (List.length_map ..).le).trans
      (Nat.mul_le_mul_right _ (length_sections_le values names))

/-! ### How many ways a pattern matches -/

mutual
/-- **A pattern without bags or sets matches a term in at most one way**, through any reading and any comparison of
repeated metavariables. -/
theorem matchPatternReading_length_le_one (equivalent : Pattern → Pattern → Bool) (reading : OccurrenceReading) :
    ∀ (path : List ℕ) (depth : ℕ) (pattern term : Pattern), bagFree pattern = true →
      (matchPatternReading equivalent reading path depth pattern term).length ≤ 1
  | path, depth, .fvar name, term, _ => by
    simp only [matchPatternReading, readBinding]
    cases reading name path depth term <;> simp
  | path, depth, .bvar left, term, _ => by
    cases term with
    | bvar right => simp only [matchPatternReading]; split <;> simp
    | _ => simp [matchPatternReading]
  | path, depth, .apply label arguments, term, free => by
    cases term with
    | apply label' arguments' =>
      simp only [matchPatternReading]
      split
      · exact matchArgsReading_length_le_one equivalent reading path depth 0 arguments arguments'
          (by simpa [bagFree] using free)
      · simp
    | _ => simp [matchPatternReading]
  | path, depth, .lambda _ body, term, free => by
    cases term with
    | lambda _ body' =>
      simp only [matchPatternReading]
      exact matchPatternReading_length_le_one equivalent reading _ _ body body' (by simpa [bagFree] using free)
    | _ => simp [matchPatternReading]
  | path, depth, .multiLambda arity _ body, term, free => by
    cases term with
    | multiLambda arity' _ body' =>
      simp only [matchPatternReading]
      split
      · exact matchPatternReading_length_le_one equivalent reading _ _ body body' (by simpa [bagFree] using free)
      · simp
    | _ => simp [matchPatternReading]
  | path, depth, .subst body replacement, term, free => by
    simp only [bagFree, Bool.and_eq_true] at free
    cases term with
    | subst body' replacement' =>
      simp only [matchPatternReading]
      exact (flatMap_filterMap_le _ _ _ fun _ _ =>
        matchPatternReading_length_le_one equivalent reading _ _ replacement replacement' free.2).trans
          (by simpa using matchPatternReading_length_le_one equivalent reading _ _ body body' free.1)
    | _ => simp [matchPatternReading]
  | path, depth, .collection kind elements rest, term, free => by
    cases kind with
    | hashBag => simp [bagFree] at free
    | hashSet => simp [bagFree] at free
    | vec =>
      have elementsFree : bagFreeList elements = true := by simpa [bagFree] using free
      cases term with
      | collection kind' elements' rest' =>
        simp only [matchPatternReading]
        split
        · cases rest with
          | none =>
            exact matchArgsReading_length_le_one equivalent reading path depth 0 elements elements' elementsFree
          | some name =>
            exact (List.length_filterMap_le _ _).trans
              (matchArgsReading_length_le_one equivalent reading path depth 0 elements _ elementsFree)
        · simp
      | _ => simp [matchPatternReading]

theorem matchArgsReading_length_le_one (equivalent : Pattern → Pattern → Bool) (reading : OccurrenceReading) :
    ∀ (path : List ℕ) (depth index : ℕ) (patterns terms : List Pattern), bagFreeList patterns = true →
      (matchArgsReading equivalent reading path depth index patterns terms).length ≤ 1
  | _, _, _, [], [], _ => by simp [matchArgsReading]
  | _, _, _, [], _ :: _, _ => by simp [matchArgsReading]
  | _, _, _, _ :: _, [], _ => by simp [matchArgsReading]
  | path, depth, index, pattern :: patterns, term :: terms, free => by
    simp only [bagFreeList, Bool.and_eq_true] at free
    simp only [matchArgsReading]
    exact (flatMap_filterMap_le _ _ _ fun _ _ =>
      matchArgsReading_length_le_one equivalent reading path depth (index + 1) patterns terms free.2).trans
        (by simpa using matchPatternReading_length_le_one equivalent reading _ depth pattern term free.1)
end

mutual
/-- **First-order patterns have no bag or set.** -/
theorem bagFree_of_firstOrder : ∀ {pattern : Pattern}, firstOrder pattern = true → bagFree pattern = true
  | .bvar _, _ => rfl
  | .fvar _, _ => rfl
  | .apply _ arguments, first => by
    simp only [firstOrder] at first
    simp only [bagFree]
    exact bagFreeList_of_firstOrderList first
  | .lambda _ _, first => by simp [firstOrder] at first
  | .multiLambda _ _ _, first => by simp [firstOrder] at first
  | .subst _ _, first => by simp [firstOrder] at first
  | .collection _ _ _, first => by simp [firstOrder] at first

theorem bagFreeList_of_firstOrderList : ∀ {patterns : List Pattern},
    firstOrderList patterns = true → bagFreeList patterns = true
  | [], _ => rfl
  | _ :: _, first => by
    simp only [firstOrderList, Bool.and_eq_true] at first
    simp only [bagFreeList, Bool.and_eq_true]
    exact ⟨bagFree_of_firstOrder first.1, bagFreeList_of_firstOrderList first.2⟩
end

mutual
/-- **Two first-order predicates.** A pattern of metavariables and constructor applications
(`GeneralFirstOrderProjection.FirstOrder`) is `firstOrder`, which also admits bound indices (`firstOrder_bvar`). -/
theorem firstOrder_of_FirstOrder {pattern : Pattern} (shape : GeneralFirstOrderProjection.FirstOrder pattern) :
    firstOrder pattern = true := by
  cases shape with
  | metavariable => rfl
  | constructor _ _ children =>
    simp only [firstOrder]
    exact firstOrderList_of_FirstOrder children
termination_by sizeOf pattern

theorem firstOrderList_of_FirstOrder {patterns : List Pattern}
    (shapes : ∀ pattern ∈ patterns, GeneralFirstOrderProjection.FirstOrder pattern) :
    firstOrderList patterns = true := by
  cases patterns with
  | nil => rfl
  | cons first rest =>
    exact Bool.and_eq_true_iff.mpr ⟨firstOrder_of_FirstOrder (shapes first List.mem_cons_self),
      firstOrderList_of_FirstOrder fun child member => shapes child (List.mem_cons_of_mem _ member)⟩
termination_by sizeOf patterns
end

/-- The converse fails on bound indices: `firstOrder` admits them, `FirstOrder` does not. -/
theorem firstOrder_bvar : firstOrder (.bvar 0) = true ∧ ¬ GeneralFirstOrderProjection.FirstOrder (.bvar 0) :=
  ⟨rfl, nofun⟩

theorem one_le_nodeCount (pattern : Pattern) : 1 ≤ nodeCount pattern := by
  cases pattern <;> simp [nodeCount]

theorem length_le_nodeCountList : ∀ patterns : List Pattern, patterns.length ≤ nodeCountList patterns
  | [] => le_rfl
  | pattern :: patterns => by
    simp only [List.length_cons, nodeCountList]
    have := one_le_nodeCount pattern
    have := length_le_nodeCountList patterns
    omega

theorem nodeCount_le_of_mem {pattern : Pattern} : ∀ {patterns : List Pattern}, pattern ∈ patterns →
    nodeCount pattern ≤ nodeCountList patterns
  | [], member => by cases member
  | other :: patterns, member => by
    simp only [nodeCountList]
    rcases List.mem_cons.mp member with same | inner
    · subst same; omega
    · have := nodeCount_le_of_mem inner; omega

mutual
/-- **How many ways a pattern matches**, scaled: for `T` at least the number of nodes of the term, `T` times the
number of matches is at most `T` to the number of nodes of the pattern. A bag or set pattern chooses, for each of its
elements, one of the fewer than `T` elements of the term. -/
theorem matchPatternReading_count (equivalent : Pattern → Pattern → Bool) (reading : OccurrenceReading) {T : ℕ}
    (positive : 1 ≤ T) :
    ∀ (path : List ℕ) (depth : ℕ) (pattern term : Pattern), nodeCount term ≤ T →
      T * (matchPatternReading equivalent reading path depth pattern term).length ≤ T ^ nodeCount pattern
  | path, depth, .fvar name, term, _ => by
    simp only [matchPatternReading, readBinding, nodeCount, pow_one]
    cases reading name path depth term <;> simp
  | path, depth, .bvar left, term, _ => by
    cases term with
    | bvar right => simp only [matchPatternReading, nodeCount, pow_one]; split <;> simp
    | _ => simp [matchPatternReading]
  | path, depth, .apply label arguments, term, small => by
    cases term with
    | apply label' arguments' =>
      simp only [matchPatternReading, nodeCount]
      split
      · have inner := matchArgsReading_count equivalent reading positive path depth 0 arguments arguments'
          fun t member => (nodeCount_le_of_mem member).trans (by simp only [nodeCount] at small; omega)
        have spread : 1 ≤ T ^ arguments.length := Nat.one_le_pow _ _ positive
        rw [pow_succ']
        calc T * _ ≤ T * (T ^ arguments.length * _) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ spread)
          _ ≤ T * T ^ nodeCountList arguments := Nat.mul_le_mul_left _ inner
      · simp
    | _ => simp [matchPatternReading]
  | path, depth, .lambda _ body, term, small => by
    cases term with
    | lambda _ body' =>
      simp only [matchPatternReading, nodeCount]
      exact (matchPatternReading_count equivalent reading positive _ _ body body'
        (by simp only [nodeCount] at small; omega)).trans (Nat.pow_le_pow_right positive (Nat.le_succ _))
    | _ => simp [matchPatternReading]
  | path, depth, .multiLambda arity _ body, term, small => by
    cases term with
    | multiLambda arity' _ body' =>
      simp only [matchPatternReading, nodeCount]
      split
      · exact (matchPatternReading_count equivalent reading positive _ _ body body'
          (by simp only [nodeCount] at small; omega)).trans (Nat.pow_le_pow_right positive (Nat.le_succ _))
      · simp
    | _ => simp [matchPatternReading]
  | path, depth, .subst body replacement, term, small => by
    cases term with
    | subst body' replacement' =>
      simp only [matchPatternReading, nodeCount]
      simp only [nodeCount] at small
      have first := matchPatternReading_count equivalent reading positive (path ++ [0]) (depth + 1) body body'
        (by omega)
      have second := matchPatternReading_count equivalent reading positive (path ++ [1]) depth replacement
        replacement' (by omega)
      calc T * _ ≤ T * ((matchPatternReading equivalent reading (path ++ [0]) (depth + 1) body body').length *
            (matchPatternReading equivalent reading (path ++ [1]) depth replacement replacement').length) :=
          Nat.mul_le_mul_left _ (flatMap_filterMap_le _ _ _ fun _ _ => le_rfl)
        _ ≤ T ^ (nodeCount body + nodeCount replacement) := product_le positive first second
        _ ≤ _ := Nat.pow_le_pow_right positive (Nat.le_succ _)
    | _ => simp [matchPatternReading]
  | path, depth, .collection kind elements rest, term, small => by
    cases term with
    | collection kind' elements' rest' =>
      simp only [nodeCount] at small
      have each : ∀ t ∈ elements', nodeCount t ≤ T := fun t member =>
        (nodeCount_le_of_mem member).trans (by omega)
      simp only [matchPatternReading, nodeCount]
      split
      · split
        · cases rest with
          | none =>
            have inner := matchArgsReading_count equivalent reading positive path depth 0 elements elements' each
            have spread : 1 ≤ T ^ elements.length := Nat.one_le_pow _ _ positive
            rw [pow_succ']
            calc T * _ ≤ T * (T ^ elements.length * _) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ spread)
              _ ≤ T * T ^ nodeCountList elements := Nat.mul_le_mul_left _ inner
          | some name =>
            have inner := matchArgsReading_count equivalent reading positive path depth 0 elements
              (elements'.take elements.length) fun t member => each t (List.mem_of_mem_take member)
            have spread : 1 ≤ T ^ elements.length := Nat.one_le_pow _ _ positive
            rw [pow_succ']
            calc T * _ ≤ T * (T ^ elements.length * (matchArgsReading equivalent reading path depth 0 elements
                  (elements'.take elements.length)).length) :=
                Nat.mul_le_mul_left _ ((List.length_filterMap_le _ _).trans (Nat.le_mul_of_pos_left _ spread))
              _ ≤ T * T ^ nodeCountList elements := Nat.mul_le_mul_left _ inner
        · have few : elements'.length ≤ T := (length_le_nodeCountList elements').trans (by omega)
          rw [pow_succ']
          exact Nat.mul_le_mul_left _
            (matchBagReading_count equivalent reading positive path depth 0 elements rest kind elements' few each)
      · simp
    | _ => simp [matchPatternReading]

theorem matchArgsReading_count (equivalent : Pattern → Pattern → Bool) (reading : OccurrenceReading) {T : ℕ}
    (positive : 1 ≤ T) :
    ∀ (path : List ℕ) (depth index : ℕ) (patterns terms : List Pattern), (∀ term ∈ terms, nodeCount term ≤ T) →
      T ^ patterns.length * (matchArgsReading equivalent reading path depth index patterns terms).length ≤
        T ^ nodeCountList patterns
  | _, _, _, [], [], _ => by simp [matchArgsReading, nodeCountList]
  | _, _, _, [], _ :: _, _ => by simp [matchArgsReading]
  | _, _, _, _ :: _, [], _ => by simp [matchArgsReading]
  | path, depth, index, pattern :: patterns, term :: terms, small => by
    simp only [matchArgsReading, nodeCountList, List.length_cons]
    have first := matchPatternReading_count equivalent reading positive (path ++ [index]) depth pattern term
      (small term (List.mem_cons_self ..))
    have second := matchArgsReading_count equivalent reading positive path depth (index + 1) patterns terms
      fun t member => small t (List.mem_cons_of_mem _ member)
    calc T ^ (patterns.length + 1) * _ ≤ T ^ (patterns.length + 1) *
          ((matchPatternReading equivalent reading (path ++ [index]) depth pattern term).length *
            (matchArgsReading equivalent reading path depth (index + 1) patterns terms).length) :=
        Nat.mul_le_mul_left _ (flatMap_filterMap_le _ _ _ fun _ _ => le_rfl)
      _ = (T * (matchPatternReading equivalent reading (path ++ [index]) depth pattern term).length) *
            (T ^ patterns.length *
              (matchArgsReading equivalent reading path depth (index + 1) patterns terms).length) := by
        rw [pow_succ', Nat.mul_mul_mul_comm]
      _ ≤ T ^ nodeCount pattern * T ^ nodeCountList patterns := Nat.mul_le_mul first second
      _ = T ^ (nodeCount pattern + nodeCountList patterns) := (pow_add T _ _).symm

theorem matchBagReading_count (equivalent : Pattern → Pattern → Bool) (reading : OccurrenceReading) {T : ℕ}
    (positive : 1 ≤ T) :
    ∀ (path : List ℕ) (depth index : ℕ) (patterns : List Pattern) (rest : Option String) (kind : CollType)
      (terms : List Pattern), terms.length ≤ T → (∀ term ∈ terms, nodeCount term ≤ T) →
        (matchBagReading equivalent reading path depth index patterns rest kind terms).length ≤
          T ^ nodeCountList patterns
  | path, depth, index, [], rest, kind, terms, _, _ => by
    cases rest with
    | none => simp only [matchBagReading, nodeCountList, pow_zero]; split <;> simp
    | some name =>
      simp only [matchBagReading, readBinding, nodeCountList, pow_zero]
      cases reading name (path ++ [index]) depth (.collection kind terms none) <;> simp
  | path, depth, index, pattern :: patterns, rest, kind, terms, few, small => by
    simp only [matchBagReading, nodeCountList]
    apply Nat.le_of_mul_le_mul_left _ positive
    refine (scaled_flatMap_le _ T terms.zipIdx (bound := T ^ (nodeCount pattern + nodeCountList patterns))
      fun item member => ?_).trans ?_
    · obtain ⟨element, selected⟩ := item
      obtain ⟨-, -, same⟩ := List.mem_zipIdx member
      have inTerms : element ∈ terms := by rw [same]; exact List.getElem_mem _
      have first := matchPatternReading_count equivalent reading positive (path ++ [index]) depth pattern element
        (small _ inTerms)
      have second := matchBagReading_count equivalent reading positive path depth (index + 1) patterns rest kind
        (terms.eraseIdx selected) ((List.length_eraseIdx_le _ _).trans few)
        fun t member => small t (List.mem_of_mem_eraseIdx member)
      calc T * _ ≤ T * ((matchPatternReading equivalent reading (path ++ [index]) depth pattern element).length *
            (matchBagReading equivalent reading path depth (index + 1) patterns rest kind
              (terms.eraseIdx selected)).length) :=
          Nat.mul_le_mul_left _ (flatMap_filterMap_le _ _ _ fun _ _ => le_rfl)
        _ = (T * (matchPatternReading equivalent reading (path ++ [index]) depth pattern element).length) *
            (matchBagReading equivalent reading path depth (index + 1) patterns rest kind
              (terms.eraseIdx selected)).length := (Nat.mul_assoc _ _ _).symm
        _ ≤ T ^ nodeCount pattern * T ^ nodeCountList patterns := Nat.mul_le_mul first second
        _ = T ^ (nodeCount pattern + nodeCountList patterns) := (pow_add T _ _).symm
    · rw [List.length_zipIdx]
      exact Nat.mul_le_mul_right _ few
end

/-- **A pattern matches a term in at most `nodeCount term ^ nodeCount pattern` ways**, through any reading: bags and
sets choose among the elements of the term, and every other node matches in at most one way. -/
theorem matchPatternReading_length_le (equivalent : Pattern → Pattern → Bool) (reading : OccurrenceReading)
    (path : List ℕ) (depth : ℕ) (pattern term : Pattern) :
    (matchPatternReading equivalent reading path depth pattern term).length ≤ nodeCount term ^ nodeCount pattern :=
  (Nat.le_mul_of_pos_left _ (one_le_nodeCount term)).trans
    (matchPatternReading_count equivalent reading (one_le_nodeCount term) path depth pattern term le_rfl)

/-- A left side without bags or sets matches a term in at most one way. -/
theorem matchLeft_length_le_one (rule : RewriteRule) (free : bagFree rule.left = true) (subject : Pattern) :
    (Inputs.schematic.matchLeft rule subject).length ≤ 1 :=
  matchPatternReading_length_le_one _ _ _ _ _ _ free

/-- Any left side matches a term in at most `nodeCount term ^ nodeCount left` ways. -/
theorem matchLeft_length_le (rule : RewriteRule) (subject : Pattern) :
    (Inputs.schematic.matchLeft rule subject).length ≤ nodeCount subject ^ nodeCount rule.left :=
  matchPatternReading_length_le _ _ _ _ _ _

/-! ### What each premise passes on -/

theorem initial_length_le (rank : ℕ) : (initial Bindings rank).length ≤ rank + 1 :=
  (List.length_filterMap_le _ _).trans (List.length_range ..).le

/-- **The assignments a step premise tries**: at most the combinations of the suggested values for its open names,
and the assignments with codes up to the rank. -/
theorem supplied_length_le (rank : ℕ) (current : Bindings) (names : List String) :
    (supplied hints rank current names).length ≤ hints.length ^ names.length + (rank + 1) := by
  unfold supplied
  refine (length_eraseDups_le _).trans ((List.length_filterMap_le _ _).trans ?_)
  rw [List.length_append, List.length_map]
  exact Nat.add_le_add (length_sections_le hints names) (initial_length_le rank)

theorem missing_length_le (current : Bindings) (source : Pattern) :
    (Inputs.missing current source).length ≤ source.freeFvarNames.length :=
  (length_eraseDups_le _).trans (List.length_filter_le _ _)

theorem outputs_length_le_one (sites : Frame) (depth : ℕ) {target : Pattern} (free : bagFree target = true)
    (value : Pattern) (entered : Option Bindings) :
    (Inputs.schematic.outputs sites depth target value entered).length ≤ 1 := by
  simp only [Inputs.outputs]
  split
  · exact matchPatternReading_length_le_one _ _ _ _ _ _ free
  · split
    · simp
    · exact matchPatternReading_length_le_one _ _ _ _ _ _ free

theorem receive_length_le_one (f : Frame) (bs : Bindings) (port : ℕ) {argument : Pattern}
    (free : bagFree argument = true) (value : Pattern) : (f.receive bs port argument value).length ≤ 1 := by
  unfold Frame.receive
  split
  · split
    · split <;> simp
    · exact matchPatternReading_length_le_one _ _ _ _ _ _ rfl
  · exact matchPatternReading_length_le_one _ _ _ _ _ _ free

theorem readFields_length_le_one (f : Frame) : ∀ (arguments : List Pattern) (seed : Bindings) (port : ℕ)
    (values : List Pattern), bagFreeList arguments = true → (f.readFields seed port arguments values).length ≤ 1
  | [], _, _, [], _ => by simp [Frame.readFields]
  | [], _, _, _ :: _, _ => by simp [Frame.readFields]
  | _ :: _, _, _, [], _ => by simp [Frame.readFields]
  | argument :: arguments, seed, port, value :: values, free => by
    simp only [bagFreeList, Bool.and_eq_true] at free
    rw [Frame.readFields]
    refine (length_flatMap_le (bound := 1) _ _ fun first _ => ?_).trans ?_
    · split
      · simp
      · exact (List.length_filterMap_le _ _).trans (readFields_length_le_one f arguments _ _ values free.2)
    · simpa using receive_length_le_one f seed port free.1 value

theorem builtin_length_le (language : LanguageDef.Source) (name : String) (request : List Pattern) :
    (Engine.builtinRelationTuples language name request).length ≤ 2 := by
  unfold Engine.builtinRelationTuples
  split <;> simp

/-- **A relation query passes on at most the provider's tuples and the two built-in ones**, when its arguments have
no bag or set. -/
theorem query_length_le (sites : Frame) (current : Bindings) (name : String) {arguments : List Pattern}
    (free : bagFreeList arguments = true) {answers : ℕ}
    (provider : ∀ name request, (env.tuples name request).length ≤ answers) :
    (Guard.query (some sites) env lang current name arguments).length ≤ answers + 2 := by
  unfold Guard.query
  refine (length_flatMap_le (bound := 1) _ _ fun tuple _ => (List.length_filterMap_le _ _).trans
    (readFields_length_le_one sites arguments current 0 tuple free)).trans ?_
  rw [Nat.mul_one]
  unfold Guard.provided
  split
  · simp
  · rename_i request _
    rw [List.length_append]
    have := builtin_length_le lang name request
    have := provider name request
    omega

theorem fresh_length_le_one (sites : Frame) (current : Bindings) (condition : FreshnessCondition) :
    (Guard.fresh (some sites) current condition).length ≤ 1 := by
  unfold Guard.fresh
  split
  · split <;> simp
  · simp

/-- **A premise that passes on at most one entry per entry**: a freshness condition, or such a premise quantified
over the members of a collection. -/
def freshnessOnly : Premise → Bool
  | .freshness _ => true
  | .forAll _ _ body => freshnessOnly body
  | _ => false

/-- **A premise read deterministically**: a relation query whose arguments have no bag or set, a step premise whose
target has none, or a premise that passes on at most one entry per entry. -/
def deterministicPremise : Premise → Bool
  | .relationQuery _ arguments => bagFreeList arguments
  | .congruence _ target => bagFree target
  | .scopedStep premise => bagFree premise.target
  | .freshness _ => true
  | .forAll _ _ body => freshnessOnly body

/-- **A language whose matching is deterministic**: no left side has a bag or a set, and every premise is read
deterministically. First-order left sides have no bag or set (`bagFree_of_firstOrder`). -/
def deterministic (language : LanguageDef.Source) : Bool :=
  language.rewrites.all fun rule => bagFree rule.left && rule.premises.all deterministicPremise

/-- **How many entries a premise of a deterministic language passes on per entry it receives**: at most the
provider's tuples and the two built-in ones for a relation query; for a step premise, at most the assignments it
tries times the answers of the bound below; at most one otherwise. -/
def premiseFactor (suggestions answers rank below : ℕ) : Premise → ℕ
  | .relationQuery _ _ => answers + 2
  | .congruence source _ => ((max suggestions 1) ^ source.freeFvarNames.length + (rank + 1)) * below
  | .scopedStep premise => ((max suggestions 1) ^ premise.source.freeFvarNames.length + (rank + 1)) * below
  | _ => 1

/-- **The output bound of the interpreter at each bound**, in the shape of `mirror`: none at bound zero; one bound
up, for each rule, the product of its premises' factors, with the step premises answered from the bound below. -/
def levelBound (suggestions answers : ℕ) (language : LanguageDef.Source) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (language.rewrites.map fun rule =>
      (rule.premises.map (premiseFactor suggestions answers (2 * k) (levelBound suggestions answers language k))).prod).sum

theorem portAt_freshnessOnly (recursive : Pattern → List (Witness × Pattern)) (rank : ℕ) :
    ∀ (p : Premise) (sites : Frame) (current : Bindings), freshnessOnly p = true →
      (portAt env lang hints recursive rank sites current p).length ≤ 1
  | .freshness condition, sites, current, _ => by
    simp only [portAt, List.length_map]
    exact fresh_length_le_one sites current condition
  | .forAll collection parameter body, sites, current, shape => by
    simp only [freshnessOnly] at shape
    simp only [portAt]
    split
    next kind members found =>
      clear found
      rw [List.length_map]
      induction members with
      | nil => simp
      | cons element members ih =>
        rw [List.foldr_cons]
        refine (length_flatMap_le (bound := 1) _ _ fun proof _ => ?_).trans ?_
        · rw [List.length_map]; exact ih
        · rw [List.length_map, Nat.mul_one]
          exact portAt_freshnessOnly recursive rank body _ _ shape
    next => simp
  | .relationQuery _ _, _, _, shape => by simp [freshnessOnly] at shape
  | .congruence _ _, _, _, shape => by simp [freshnessOnly] at shape
  | .scopedStep _, _, _, shape => by simp [freshnessOnly] at shape

/-- **A step premise passes on at most the assignments it tries times the answers of the level below**, when its
target has no bag or set. -/
theorem stepAt_length_le {recursive : Pattern → List (Witness × Pattern)} {below : ℕ}
    (lower : ∀ t, (recursive t).length ≤ below) (rank : ℕ) (sites : Frame) (current : Bindings) (p : Premise)
    (source : Pattern) {target : Pattern} (free : bagFree target = true) :
    (stepAt hints recursive rank sites current p source target).length ≤
      ((max hints.length 1) ^ source.freeFvarNames.length + (rank + 1)) * below := by
  unfold stepAt
  refine (length_flatMap_le (bound := below) _ _ fun known _ => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · refine (length_flatMap_le (bound := below) _ _ fun subject _ => ?_).trans ?_
    · refine (length_flatMap_le (bound := 1) _ _ fun reply _ =>
        (List.length_filterMap_le _ _).trans (outputs_length_le_one sites _ free _ _)).trans ?_
      rw [Nat.mul_one]
      exact lower subject
    · cases Inputs.schematic.send sites known (Inputs.schematic.level sites p) source <;> simp
  · refine (supplied_length_le rank current _).trans (Nat.add_le_add_right ?_ _)
    exact (Nat.pow_le_pow_left (le_max_left _ _) _).trans
      (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.one_pos (le_max_right _ _)) (missing_length_le current source))

theorem portAt_length_le {recursive : Pattern → List (Witness × Pattern)} {below : ℕ}
    (lower : ∀ t, (recursive t).length ≤ below) {answers : ℕ}
    (provider : ∀ name request, (env.tuples name request).length ≤ answers) (rank : ℕ) (sites : Frame)
    (current : Bindings) : ∀ p : Premise, deterministicPremise p = true →
      (portAt env lang hints recursive rank sites current p).length ≤
        premiseFactor hints.length answers rank below p
  | .freshness condition, _ => portAt_freshnessOnly recursive rank (.freshness condition) sites current rfl
  | .forAll collection parameter body, shape =>
    portAt_freshnessOnly recursive rank (.forAll collection parameter body) sites current shape
  | .relationQuery name arguments, shape => by
    simp only [portAt, List.length_map, premiseFactor]
    exact query_length_le sites current name shape provider
  | .congruence source target, shape => by
    simp only [portAt, premiseFactor]
    exact stepAt_length_le lower rank sites current _ source shape
  | .scopedStep premise, shape => by
    simp only [portAt, premiseFactor]
    exact stepAt_length_le lower rank sites current _ premise.source shape

theorem portsAt_length_le {recursive : Pattern → List (Witness × Pattern)} {below : ℕ}
    (lower : ∀ t, (recursive t).length ≤ below) {answers : ℕ}
    (provider : ∀ name request, (env.tuples name request).length ≤ answers) (rank : ℕ) :
    ∀ (ps : List Premise) (sites : Frame) (current : Bindings), (∀ p ∈ ps, deterministicPremise p = true) →
      (portsAt env lang hints recursive rank sites ps current).length ≤
        (ps.map (premiseFactor hints.length answers rank below)).prod
  | [], _, _, _ => by simp [portsAt]
  | p :: ps, sites, current, shape => by
    simp only [portsAt, List.map_cons, List.prod_cons]
    refine (length_flatMap_le _ _ fun entry _ => ?_).trans
      (Nat.mul_le_mul_right _ (portAt_length_le lower provider rank sites current p (shape p (List.mem_cons_self ..))))
    rw [List.length_map]
    exact portsAt_length_le lower provider rank ps _ _ fun q member => shape q (List.mem_cons_of_mem _ member)

theorem mirror_length_le (shape : deterministic lang = true) {answers : ℕ}
    (provider : ∀ name request, (env.tuples name request).length ≤ answers) :
    ∀ (k : ℕ) (source : Pattern), (mirror env lang hints k source).length ≤ levelBound hints.length answers lang k
  | 0, _ => le_rfl
  | k + 1, source => by
    have lower := mirror_length_le shape provider k
    rw [mirror, levelBound, ← map_finRange_get]
    refine length_flatMap_le_sum _ _ _ fun i _ => ?_
    have ruleShape := List.all_eq_true.mp shape (lang.rewrites.get i) (List.get_mem ..)
    simp only [Bool.and_eq_true, List.all_eq_true] at ruleShape
    refine (length_flatMap_le _ _ fun initial _ => (List.length_filterMap_le _ _).trans
      (portsAt_length_le lower provider (2 * k) _ _ _ ruleShape.2)).trans ?_
    calc _ ≤ 1 * _ := Nat.mul_le_mul_right _ (matchLeft_length_le_one _ ruleShape.1 source)
      _ = _ := Nat.one_mul _

/-- **The interpreter's output is bounded by `levelBound`** for a language whose matching is deterministic and a
provider that answers every lookup with at most `answers` tuples, whatever the term: at bound `k + 1`, for each
rule, the product of its premises' factors, a step premise counting the combinations of the suggested values for
its open names, the `2k + 1` enumerated assignments, and the output at bound `k`. -/
theorem steps_length_le (shape : deterministic lang = true) {answers : ℕ}
    (provider : ∀ name request, (env.tuples name request).length ≤ answers) (k : ℕ) (source : Pattern) :
    (ScopedSearch.steps env lang k source hints).length ≤ levelBound hints.length answers lang k := by
  rw [steps_eq_mirror]
  exact mirror_length_le shape provider k source

/-! ### The closed form

The most premises of a rule of the language is `EngineCoded.roundsOf`. -/

/-- The names the source of a step premise can leave open; none for the other premises. -/
def openNames : Premise → ℕ
  | .congruence source _ => source.freeFvarNames.length
  | .scopedStep premise => premise.source.freeFvarNames.length
  | _ => 0

/-- The most names a step premise of the language can leave open. -/
def openWidth (language : LanguageDef.Source) : ℕ :=
  (language.rewrites.map fun rule => (rule.premises.map openNames).foldr max 0).foldr max 0

/-- The exponent of the closed form: none at bound zero, and `1 + width + width * e` one bound up. -/
def growth (width : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + width + width * growth width k

/-- **The exponent in closed form**: `growth width k = (width + 1) * (1 + width + ⋯ + width ^ (k - 1))`. It is at most
one when no rule has a premise, linear in `k` when no rule has two (`growth_one`), and exponential in `k` from two
premises on. -/
theorem growth_eq (width : ℕ) : ∀ k, growth width k = (width + 1) * ∑ i ∈ Finset.range k, width ^ i
  | 0 => by simp [growth]
  | k + 1 => by
    rw [growth, growth_eq width k, Finset.sum_range_succ', Finset.sum_congr rfl fun i _ => pow_succ' width i,
      ← Finset.mul_sum]
    ring

/-- **One premise at most: the exponent is `2k`.** -/
theorem growth_one : ∀ k, growth 1 k = 2 * k
  | 0 => rfl
  | k + 1 => by rw [growth, growth_one k]; ring

theorem growth_le (width : ℕ) : ∀ k, growth width k ≤ (width + 1) ^ k
  | 0 => by simp [growth]
  | 1 => by simp [growth]; omega
  | k + 2 => by
    have below := growth_le width (k + 1)
    have big : width + 1 ≤ (width + 1) ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) _
    rw [growth, pow_succ]
    nlinarith

theorem premiseFactor_le {suggestions answers k n below : ℕ} (within : k ≤ n) {p : Premise}
    (open_ : openNames p ≤ openWidth lang) :
    premiseFactor suggestions answers (2 * k) below p ≤
      (answers + 2) * ((max suggestions 1) ^ openWidth lang + 2 * n + 1) * max 1 below := by
  have base : 1 ≤ max suggestions 1 := le_max_right _ _
  have spread : 1 ≤ (max suggestions 1) ^ openWidth lang + 2 * n + 1 := by omega
  have atLeast : 1 ≤ max 1 below := le_max_left _ _
  have chosen : ∀ v, v ≤ openWidth lang →
      ((max suggestions 1) ^ v + (2 * k + 1)) * below ≤
        (answers + 2) * ((max suggestions 1) ^ openWidth lang + 2 * n + 1) * max 1 below := by
    intro v small
    have powers := Nat.pow_le_pow_right base small
    calc ((max suggestions 1) ^ v + (2 * k + 1)) * below
        ≤ ((max suggestions 1) ^ openWidth lang + 2 * n + 1) * max 1 below :=
          Nat.mul_le_mul (by omega) (le_max_right _ _)
      _ ≤ (answers + 2) * ((max suggestions 1) ^ openWidth lang + 2 * n + 1) * max 1 below := by
          rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  cases p with
  | relationQuery _ _ =>
    simp only [premiseFactor]
    calc answers + 2 = (answers + 2) * 1 * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ spread) atLeast
  | congruence source _ => exact chosen _ open_
  | scopedStep premise => exact chosen _ open_
  | freshness _ =>
    simp only [premiseFactor]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega))
  | forAll _ _ _ =>
    simp only [premiseFactor]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega))

/-- **The closed form of the output bound**: with `c = max 1 R * ((A + 2) * (max H 1 ^ V + 2n + 1))` for `R` rules,
`V` open names, `H` suggested values and `A` tuples per lookup, the bound at every level up to `n` is at most `c` to
the `growth` of the most premises of a rule. -/
theorem levelBound_le (suggestions answers n : ℕ) : ∀ j ≤ n,
    levelBound suggestions answers lang j ≤
      (max 1 lang.rewrites.length * ((answers + 2) * ((max suggestions 1) ^ openWidth lang + 2 * n + 1))) ^
        growth (EngineCoded.roundsOf lang) j
  | 0, _ => by simp [levelBound]
  | j + 1, within => by
    set C := (answers + 2) * ((max suggestions 1) ^ openWidth lang + 2 * n + 1) with hC
    set c := max 1 lang.rewrites.length * C with hc
    set P := EngineCoded.roundsOf lang
    have Cpos : 1 ≤ C := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have Rc : max 1 lang.rewrites.length ≤ c := Nat.le_mul_of_pos_right _ Cpos
    have Cc : C ≤ c := Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.one_pos (le_max_left 1 lang.rewrites.length))
    have cpos : 1 ≤ c := Cpos.trans Cc
    have below := levelBound_le suggestions answers n j (by omega)
    have lifted : max 1 (levelBound suggestions answers lang j) ≤ c ^ growth P j :=
      max_le (Nat.one_le_pow _ _ cpos) below
    have each : ∀ rule ∈ lang.rewrites,
        (rule.premises.map (premiseFactor suggestions answers (2 * j)
          (levelBound suggestions answers lang j))).prod ≤ (C * c ^ growth P j) ^ P := by
      intro rule member
      have widthOf : rule.premises.length ≤ P :=
        EngineCoded.le_foldr_max _ _ (List.mem_map.mpr ⟨rule, member, rfl⟩)
      refine (List.prod_le_pow_length _ (C * c ^ growth P j) fun value inside => ?_).trans ?_
      · obtain ⟨p, pin, rfl⟩ := List.mem_map.mp inside
        have open_ : openNames p ≤ openWidth lang :=
          (EngineCoded.le_foldr_max _ _ (List.mem_map.mpr ⟨p, pin, rfl⟩)).trans
            (EngineCoded.le_foldr_max _ _ (List.mem_map.mpr ⟨rule, member, rfl⟩))
        exact (premiseFactor_le (by omega) open_).trans (Nat.mul_le_mul_left _ lifted)
      · rw [List.length_map]
        exact Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero (by omega) (by have := Nat.one_le_pow (growth P j) c cpos; omega))) widthOf
    calc levelBound suggestions answers lang (j + 1)
        ≤ lang.rewrites.length * (C * c ^ growth P j) ^ P := by
          rw [levelBound]
          exact sum_map_le _ _ each
      _ ≤ c * (c * c ^ growth P j) ^ P :=
          Nat.mul_le_mul ((le_max_right _ _).trans Rc) (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Cc) _)
      _ = c ^ growth P (j + 1) := by
          rw [growth, ← pow_succ', ← pow_mul, ← pow_succ']
          congr 1
          ring

/-- **The interpreter's output in closed form**: for a deterministic language with `R` rules of at most `P` premises
whose step premises leave at most `V` names open, a provider answering at most `A` tuples per lookup and `H`
suggested values, the output at bound `k` has at most `c ^ growth P k` entries with
`c = max 1 R * ((A + 2) * (max H 1 ^ V + 2k + 1))`, whatever the term. The exponent is
`(P + 1) * (1 + P + ⋯ + P ^ (k - 1))` (`growth_eq`): `2k` when no rule has two premises (`growth_one`), exponential in
`k` only from two premises on. -/
theorem steps_length_le_growth (shape : deterministic lang = true) {answers : ℕ}
    (provider : ∀ name request, (env.tuples name request).length ≤ answers) (k : ℕ) (source : Pattern) :
    (ScopedSearch.steps env lang k source hints).length ≤
      (max 1 lang.rewrites.length * ((answers + 2) * ((max hints.length 1) ^ openWidth lang + 2 * k + 1))) ^
        growth (EngineCoded.roundsOf lang) k :=
  (steps_length_le shape provider k source).trans (levelBound_le hints.length answers k k le_rfl)

/-- **The output bound with the exponent `(P + 1) ^ k`**, at least `growth P k` (`growth_le`), from the numbers it
reads: `R` rules of at most `P` premises, at most `V` names a step premise leaves open, at most `A` tuples per lookup,
`H` suggested values, and the bound `k`. -/
def closedBound (R P V A H k : ℕ) : ℕ :=
  (max 1 R * ((A + 2) * ((max H 1) ^ V + 2 * k + 1))) ^ ((P + 1) ^ k)

/-- The closed-form bound is primitive recursive. -/
theorem closedBound_primrec : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    closedBound x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have pow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have R : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.1 := Primrec.fst
  have P : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have V : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have A : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have H : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have k : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have rules := Primrec.nat_max.comp (Primrec.const 1) R
  have suggestions := Primrec.nat_max.comp H (Primrec.const 1)
  have assignments := Primrec.nat_add.comp (Primrec.nat_add.comp (pow.comp suggestions V)
    (Primrec.nat_mul.comp (Primrec.const 2) k)) (Primrec.const 1)
  have factor := Primrec.nat_mul.comp rules
    (Primrec.nat_mul.comp (Primrec.nat_add.comp A (Primrec.const 2)) assignments)
  exact pow.comp factor (pow.comp (Primrec.nat_add.comp P (Primrec.const 1)) k)

/-- **The interpreter's output in primitive recursive closed form**: under the hypotheses of `steps_length_le_growth`,
the output at bound `k` has at most
`closedBound R P V A H k = (max 1 R * ((A + 2) * (max H 1 ^ V + 2k + 1))) ^ ((P + 1) ^ k)` entries, whatever the
term. -/
theorem steps_length_le_closed (shape : deterministic lang = true) {answers : ℕ}
    (provider : ∀ name request, (env.tuples name request).length ≤ answers) (k : ℕ) (source : Pattern) :
    (ScopedSearch.steps env lang k source hints).length ≤
      closedBound lang.rewrites.length (EngineCoded.roundsOf lang) (openWidth lang) answers hints.length k := by
  refine (steps_length_le_growth shape provider k source).trans ?_
  apply Nat.pow_le_pow_right _ (growth_le _ k)
  exact Nat.mul_pos (lt_of_lt_of_le Nat.one_pos (le_max_left _ _))
    (Nat.mul_pos (by omega) (by omega))

end Cost

/-! ## What the interpreter does

The interpreter's operations, counted as it runs (`work`). For each rule it makes one matcher call on the left side;
each match is an entry for the first premise, and each entry that passes all of them costs one instantiation of the
right side. Every premise counts one operation for each entry it receives, and then the calls it makes (`portWork`,
`portsWork`):
* a freshness condition: the check, on receipt;
* a relation query: on receipt it instantiates its arguments; then it makes one request to the provider, reads each
  tuple offered with one matcher call and merges each reading into the bindings;
* a step premise (`stepWork`): on receipt it finds the names its source leaves open; then it merges each candidate
  assignment into the bindings (`candidates`) and compares each merged candidate with the assignments kept before it,
  up to the first equal one, to remove duplicates (`dedupWork`); for each assignment it tries, it instantiates its
  source, makes one request to the bound below for the instance, does the operations there, reads each answer with
  one matcher call and merges each reading into the bindings;
* a quantified premise: on receipt it looks up the collection; then it takes the members in order, as the
  interpreter does (`Enumeration.traverse`): the body of each member once for each combination of the entries of the
  members before it (`traverseWork`).

This follows `mirror`, except at a quantified premise: `mirror` lists the same combinations by a fold, while the
interpreter evaluates the body of a member once for each combination of the members before it, and `work` counts
that. Each operation counts once, whatever the size of the values it handles, so `work` counts operations, not time.
The other steps of the interpreter belong to these operations: binding a member to the parameter to the run of the
body, extending the witnesses of an entry to the entry, passing a reply on to the reading of it.

Every output costs an operation (`mirror_length_le_work`), and so does every entry a premise passes on to the next
(`entries_le_portsWork`). A quantified premise checks every member, so the term enters even for a deterministic
language (`Checks.work_eq`). For a deterministic language without quantified premises, the operations at bound `k`
are at most `workBound`, whatever the term (`work_le`), in closed form at most `E ^ growth P k`, the exponent of the
output bound (`work_le_closed`). -/

section Work

open RightElaborationOfTyping (bagFree)

variable (env lang hints)

/-- The candidate assignments a step premise merges into the bindings, before it removes duplicates: the combinations
of the suggested values for its open names, then the assignments with codes up to the rank. -/
def candidates (rank : ℕ) (names : List String) : List Bindings :=
  (List.sections (names.map fun _ => hints)).map (List.zip names) ++ initial Bindings rank

/-- The comparisons `List.any` makes: one for each element, up to and including the first that holds. -/
def anyWork {α : Type} (holds : α → Bool) : List α → ℕ
  | [] => 0
  | b :: bs => 1 + if holds b then 0 else anyWork holds bs

/-- **The comparisons that remove duplicates**, as `List.eraseDups` makes them (`List.eraseDupsBy.loop`): each element
is compared with the elements kept before it, up to the first equal one. -/
def dedupWork {α : Type} [BEq α] : List α → List α → ℕ
  | [], _ => 0
  | a :: as, kept =>
    anyWork (fun b => a == b) kept + if kept.any (fun b => a == b) then dedupWork as kept else dedupWork as (a :: kept)

/-- **The operations of a step premise for one entry**: on receipt, finding the names its source leaves open; one merge
of each candidate assignment into the bindings, and the comparisons that remove duplicates; for each assignment it
tries, one instantiation of its source; for the instance, one request to the bound below, the operations there, one
reading of each answer by its target and one merge of each reading into the bindings. -/
def stepWork (recursive : Pattern → List (Witness × Pattern)) (cost : Pattern → ℕ) (rank : ℕ) (sites : Frame)
    (current : Bindings) (p : Premise) (source target : Pattern) : ℕ :=
  1 + (candidates hints rank (Inputs.missing current source)).length +
    dedupWork ((candidates hints rank (Inputs.missing current source)).filterMap
      (assign? current (Inputs.missing current source))) [] +
    ((supplied hints rank current (Inputs.missing current source)).map fun known =>
      1 + ((Inputs.schematic.send sites known (Inputs.schematic.level sites p) source).toList.map fun subject =>
        1 + cost subject + ((recursive subject).map fun reply =>
          1 + (Inputs.schematic.outputs sites (Inputs.schematic.level sites p) target reply.2
            (some known)).length).sum).sum).sum

/-- **The operations of the members of a quantified premise**, given for each member the operations of its body and
the entries its body passes on, as the interpreter takes them (`Enumeration.traverse`): the body of each member once
for each combination of the entries of the members before it. -/
def traverseWork : List (ℕ × ℕ) → ℕ
  | [] => 0
  | member :: later => member.1 + member.2 * traverseWork later

/-- **The operations of one premise for one entry**: one on receipt, then the calls it makes. A freshness condition is
checked on receipt. A relation query instantiates its arguments on receipt, makes one request, reads each tuple offered
and merges each reading. A step premise as in `stepWork`. A quantified premise looks up its collection on receipt and
takes its members as in `traverseWork`. -/
def portWork (recursive : Pattern → List (Witness × Pattern)) (cost : Pattern → ℕ) (rank : ℕ) :
    Frame → Bindings → Premise → ℕ
  | sites, current, .forAll collection parameter body =>
    1 + match current.lookup collection with
      | some (.collection _ members none) =>
        traverseWork (members.map fun element =>
          (portWork recursive cost rank (Inputs.schematic.localSites sites collection parameter body)
              (bindParameter current parameter element) body,
            (portAt env lang hints recursive rank (Inputs.schematic.localSites sites collection parameter body)
              (bindParameter current parameter element) body).length))
      | _ => 0
  | _, _, .freshness _ => 1
  | sites, current, .relationQuery name arguments =>
    2 + ((Guard.provided (some sites) env lang current name arguments).map fun tuple =>
      1 + (Guard.accept (some sites) current arguments tuple).length).sum
  | sites, current, .congruence source target =>
    stepWork hints recursive cost rank sites current (.congruence source target) source target
  | sites, current, .scopedStep premise =>
    stepWork hints recursive cost rank sites current (.scopedStep premise) premise.source premise.target

/-- The operations of a list of premises, from left to right: the first premise's, then the rest's for each entry it
passes on. -/
def portsWork (recursive : Pattern → List (Witness × Pattern)) (cost : Pattern → ℕ) (rank : ℕ) :
    Frame → List Premise → Bindings → ℕ
  | _, [], _ => 0
  | sites, p :: ps, current =>
    portWork env lang hints recursive cost rank sites current p +
      ((portAt env lang hints recursive rank sites current p).map fun entry =>
        portsWork recursive cost rank (Inputs.schematic.next sites) ps entry.2).sum

/-- **The interpreter's work at each bound**, counted as it runs: for each rule, one matcher call on its left side; for
each match, the operations of its premises (`portsWork`), and one instantiation of the right side for each entry that
passes all of them. -/
def work : ℕ → Pattern → ℕ
  | 0, _ => 0
  | k + 1, source =>
    ((List.finRange lang.rewrites.length).map fun i =>
      1 + ((Inputs.schematic.matchLeft (lang.rewrites.get i) source).map fun initial =>
        portsWork env lang hints (mirror env lang hints k) (work k) (2 * k)
            (Inputs.schematic.start (lang.rewrites.get i)) (lang.rewrites.get i).premises initial +
          (portsAt env lang hints (mirror env lang hints k) (2 * k) (Inputs.schematic.start (lang.rewrites.get i))
            (lang.rewrites.get i).premises initial).length).sum).sum

variable {env lang hints}

/-- The assignments a step premise tries are its candidates merged into the bindings, without repetition. -/
theorem supplied_eq_candidates (rank : ℕ) (current : Bindings) (names : List String) :
    supplied hints rank current names = ((candidates hints rank names).filterMap (assign? current names)).eraseDups :=
  rfl

/-- At most the combinations of the suggested values for the open names and the assignments with codes up to the
rank. -/
theorem candidates_length_le (rank : ℕ) (names : List String) :
    (candidates hints rank names).length ≤ hints.length ^ names.length + (rank + 1) := by
  unfold candidates
  rw [List.length_append, List.length_map]
  exact Nat.add_le_add (length_sections_le hints names) (initial_length_le rank)

/-- **Every output costs an operation**: the output at a bound is at most the work there. -/
theorem mirror_length_le_work : ∀ (k : ℕ) (source : Pattern),
    (mirror env lang hints k source).length ≤ work env lang hints k source
  | 0, _ => le_rfl
  | k + 1, source => by
    rw [mirror, work]
    refine length_flatMap_le_sum _ _ _ fun i _ => ?_
    refine (length_flatMap_le_sum _ _ _ fun initial _ => List.length_filterMap_le _ _).trans ?_
    exact (List.sum_le_sum fun initial _ => Nat.le_add_left _ _).trans (Nat.le_add_left _ 1)

/-- Every premise does at least one operation for each entry it receives. -/
theorem one_le_portWork (recursive : Pattern → List (Witness × Pattern)) (cost : Pattern → ℕ) (rank : ℕ) :
    ∀ (sites : Frame) (current : Bindings) (p : Premise),
      1 ≤ portWork env lang hints recursive cost rank sites current p
  | _, _, .forAll _ _ _ => by simp only [portWork]; exact Nat.le_add_right 1 _
  | _, _, .freshness _ => by simp only [portWork]; exact le_rfl
  | _, _, .relationQuery _ _ => by simp only [portWork]; omega
  | _, _, .congruence _ _ => by simp only [portWork, stepWork]; omega
  | _, _, .scopedStep _ => by simp only [portWork, stepWork]; omega

/-- **Every entry a premise passes on costs an operation**: the next premise receives it. -/
theorem entries_le_portsWork (recursive : Pattern → List (Witness × Pattern)) (cost : Pattern → ℕ) (rank : ℕ)
    (sites : Frame) (current : Bindings) (p q : Premise) (ps : List Premise) :
    (portAt env lang hints recursive rank sites current p).length ≤
      portsWork env lang hints recursive cost rank sites (p :: q :: ps) current := by
  rw [portsWork]
  refine le_trans ?_ (Nat.le_add_left _ _)
  calc (portAt env lang hints recursive rank sites current p).length
      = ((portAt env lang hints recursive rank sites current p).map fun _ => 1).sum := by simp
    _ ≤ _ := List.sum_le_sum fun entry _ => by
        rw [portsWork]
        exact (one_le_portWork recursive cost rank _ _ q).trans (Nat.le_add_right _ _)

theorem anyWork_le {α : Type} (holds : α → Bool) : ∀ bs : List α, anyWork holds bs ≤ bs.length
  | [] => le_rfl
  | b :: bs => by
    have := anyWork_le holds bs
    simp only [anyWork, List.length_cons]
    split <;> omega

/-- Removing duplicates from `as`, with `kept` kept before, compares at most `|as| * (|kept| + |as|)` times. -/
theorem dedupWork_le {α : Type} [BEq α] : ∀ (as kept : List α), dedupWork as kept ≤ as.length * (kept.length + as.length)
  | [], _ => by simp [dedupWork]
  | a :: as, kept => by
    have compared := anyWork_le (fun b => a == b) kept
    have dropped := dedupWork_le as kept
    have added := dedupWork_le as (a :: kept)
    simp only [List.length_cons] at added
    simp only [dedupWork, List.length_cons]
    split
    · nlinarith
    · nlinarith

/-- **Removing duplicates compares at most `n * n` times** for a list of `n` elements. -/
theorem dedupWork_nil_le {α : Type} [BEq α] (as : List α) : dedupWork as [] ≤ as.length * as.length := by
  simpa using dedupWork_le as []

/-- The loop of `List.eraseDups` with its comparisons counted: for each element, the comparisons `List.any` makes with
the elements kept before it. -/
def dedupCounted {α : Type} [BEq α] : List α → List α → List α × ℕ
  | [], kept => (kept.reverse, 0)
  | a :: as, kept =>
    if kept.any (fun b => a == b) then
      ((dedupCounted as kept).1, anyWork (fun b => a == b) kept + (dedupCounted as kept).2)
    else ((dedupCounted as (a :: kept)).1, anyWork (fun b => a == b) kept + (dedupCounted as (a :: kept)).2)

/-- **`dedupWork` counts the comparisons of `List.eraseDups`**: the counted loop returns what the loop of
`List.eraseDups` returns, and counts `dedupWork`. -/
theorem dedupCounted_eq {α : Type} [BEq α] : ∀ (as kept : List α),
    dedupCounted as kept = (List.eraseDupsBy.loop (· == ·) as kept, dedupWork as kept)
  | [], kept => by simp [dedupCounted, List.eraseDupsBy.loop, dedupWork]
  | a :: as, kept => by
    have later := dedupCounted_eq as kept
    have added := dedupCounted_eq as (a :: kept)
    cases found : kept.any (fun b => a == b) <;>
      simp [dedupCounted, List.eraseDupsBy.loop, dedupWork, found, later, added]

theorem eraseDups_counted {α : Type} [BEq α] (as : List α) :
    dedupCounted as [] = (as.eraseDups, dedupWork as []) :=
  dedupCounted_eq as []

/-- **The members of a quantified premise**: at most `m * N ^ m * W` operations for `m` members whose bodies do at most
`W` operations and pass on at most `N ≥ 1` entries each. -/
theorem traverseWork_le {W N : ℕ} (positive : 1 ≤ N) : ∀ members : List (ℕ × ℕ),
    (∀ member ∈ members, member.1 ≤ W ∧ member.2 ≤ N) →
      traverseWork members ≤ members.length * N ^ members.length * W
  | [], _ => by simp [traverseWork]
  | member :: later, each => by
    have head := each member List.mem_cons_self
    have rest := traverseWork_le positive later fun other inside => each other (List.mem_cons_of_mem _ inside)
    simp only [traverseWork, List.length_cons]
    have spread : 1 ≤ N ^ (later.length + 1) := Nat.one_le_pow _ _ positive
    calc member.1 + member.2 * traverseWork later
        ≤ W + N * (later.length * N ^ later.length * W) :=
          Nat.add_le_add head.1 (Nat.mul_le_mul head.2 rest)
      _ = W + later.length * N ^ (later.length + 1) * W := by rw [pow_succ]; ring
      _ ≤ W * N ^ (later.length + 1) + later.length * N ^ (later.length + 1) * W :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_right _ spread) _
      _ = (later.length + 1) * N ^ (later.length + 1) * W := by ring

/-- A quantified premise. -/
def quantified : Premise → Bool
  | .forAll _ _ _ => true
  | _ => false

/-- **A language without quantified premises.** -/
def unquantified (language : LanguageDef.Source) : Bool :=
  language.rewrites.all fun rule => rule.premises.all fun p => !quantified p

/-- **The operations of a premise of a deterministic language for one entry**: a relation query instantiates its
arguments, makes one request, and reads and merges at most the provider's tuples and the two built-in ones, each in at
most one way; a step premise finds its open names, merges at most `F = |hints| ^ (open names) + rank + 1` candidate
assignments, compares them at most `F * F` times, tries at most `F`, and for each instantiates its source, makes one
request, does the operations of the bound below, and reads and merges each answer in at most one way; a freshness
condition is checked. A quantified premise checks every member and is not bounded here (`Checks.work_eq`). -/
def premiseWork (suggestions answers rank below belowWork : ℕ) : Premise → ℕ
  | .relationQuery _ _ => 2 * answers + 6
  | .congruence source _ =>
    1 + ((max suggestions 1) ^ source.freeFvarNames.length + (rank + 1)) +
      ((max suggestions 1) ^ source.freeFvarNames.length + (rank + 1)) *
        ((max suggestions 1) ^ source.freeFvarNames.length + (rank + 1)) +
      ((max suggestions 1) ^ source.freeFvarNames.length + (rank + 1)) * (2 + belowWork + 2 * below)
  | .scopedStep premise =>
    1 + ((max suggestions 1) ^ premise.source.freeFvarNames.length + (rank + 1)) +
      ((max suggestions 1) ^ premise.source.freeFvarNames.length + (rank + 1)) *
        ((max suggestions 1) ^ premise.source.freeFvarNames.length + (rank + 1)) +
      ((max suggestions 1) ^ premise.source.freeFvarNames.length + (rank + 1)) * (2 + belowWork + 2 * below)
  | .freshness _ => 1
  | .forAll _ _ _ => 0

/-- The work of the premises of a rule from one match, in the shape of `portsWork`, with one instantiation of the
right side for each entry that passes all of them. -/
def chainWork (suggestions answers rank below belowWork : ℕ) : List Premise → ℕ
  | [] => 1
  | p :: ps => premiseWork suggestions answers rank below belowWork p +
      premiseFactor suggestions answers rank below p * chainWork suggestions answers rank below belowWork ps

/-- **The work bound of the interpreter at each bound**, in the shape of `work`: none at bound zero; one bound up, for
each rule, one matcher call and the work of its premises, with the step premises answered from the bound below. -/
def workBound (suggestions answers : ℕ) (language : LanguageDef.Source) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (language.rewrites.map fun rule => 1 + chainWork suggestions answers (2 * k)
      (levelBound suggestions answers language k) (workBound suggestions answers language k) rule.premises).sum

/-- The operations of a step premise whose target has no bag or set, for one entry. -/
theorem stepWork_le {recursive : Pattern → List (Witness × Pattern)} {cost : Pattern → ℕ} {below belowWork : ℕ}
    (lower : ∀ t, (recursive t).length ≤ below) (spent : ∀ t, cost t ≤ belowWork) (rank : ℕ) (sites : Frame)
    (current : Bindings) (p : Premise) (source : Pattern) {target : Pattern} (free : bagFree target = true) :
    stepWork hints recursive cost rank sites current p source target ≤
      1 + ((max hints.length 1) ^ source.freeFvarNames.length + (rank + 1)) +
        ((max hints.length 1) ^ source.freeFvarNames.length + (rank + 1)) *
          ((max hints.length 1) ^ source.freeFvarNames.length + (rank + 1)) +
        ((max hints.length 1) ^ source.freeFvarNames.length + (rank + 1)) * (2 + belowWork + 2 * below) := by
  set F := (max hints.length 1) ^ source.freeFvarNames.length + (rank + 1)
  have factor : hints.length ^ (Inputs.missing current source).length + (rank + 1) ≤ F :=
    Nat.add_le_add_right ((Nat.pow_le_pow_left (le_max_left _ _) _).trans
      (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.one_pos (le_max_right _ _)) (missing_length_le current source))) _
  have merged : (candidates hints rank (Inputs.missing current source)).length ≤ F :=
    (candidates_length_le rank _).trans factor
  have compared : dedupWork ((candidates hints rank (Inputs.missing current source)).filterMap
      (assign? current (Inputs.missing current source))) [] ≤ F * F :=
    (dedupWork_nil_le _).trans (Nat.mul_le_mul ((List.length_filterMap_le _ _).trans merged)
      ((List.length_filterMap_le _ _).trans merged))
  have tried : ((supplied hints rank current (Inputs.missing current source)).map fun known =>
      1 + ((Inputs.schematic.send sites known (Inputs.schematic.level sites p) source).toList.map fun subject =>
        1 + cost subject + ((recursive subject).map fun reply =>
          1 + (Inputs.schematic.outputs sites (Inputs.schematic.level sites p) target reply.2
            (some known)).length).sum).sum).sum ≤ F * (2 + belowWork + 2 * below) := by
    refine (sum_map_le _ _ (bound := 2 + belowWork + 2 * below) fun known _ => ?_).trans
      (Nat.mul_le_mul_right _ ((supplied_length_le rank current _).trans factor))
    cases Inputs.schematic.send sites known (Inputs.schematic.level sites p) source with
    | none =>
      simp only [Option.toList_none, List.map_nil, List.sum_nil]
      omega
    | some subject =>
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have readings : ((recursive subject).map fun reply =>
          1 + (Inputs.schematic.outputs sites (Inputs.schematic.level sites p) target reply.2
            (some known)).length).sum ≤ (recursive subject).length * 2 :=
        sum_map_le _ _ fun reply _ => by
          have := outputs_length_le_one sites (Inputs.schematic.level sites p) free reply.2 (some known)
          omega
      have := spent subject
      have := lower subject
      omega
  unfold stepWork
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left merged 1) compared) tried

theorem provided_length_le (sites : Frame) (current : Bindings) (name : String) (arguments : List Pattern)
    {answers : ℕ} (provider : ∀ name request, (env.tuples name request).length ≤ answers) :
    (Guard.provided (some sites) env lang current name arguments).length ≤ answers + 2 := by
  unfold Guard.provided
  split
  · simp
  · rename_i request _
    rw [List.length_append]
    have := builtin_length_le lang name request
    have := provider name request
    omega

theorem portWork_le {recursive : Pattern → List (Witness × Pattern)} {cost : Pattern → ℕ} {below belowWork : ℕ}
    (lower : ∀ t, (recursive t).length ≤ below) (spent : ∀ t, cost t ≤ belowWork) {answers : ℕ}
    (provider : ∀ name request, (env.tuples name request).length ≤ answers) (rank : ℕ) (sites : Frame)
    (current : Bindings) : ∀ p : Premise, deterministicPremise p = true → quantified p = false →
      portWork env lang hints recursive cost rank sites current p ≤
        premiseWork hints.length answers rank below belowWork p
  | .freshness condition, _, _ => by simp [portWork, premiseWork]
  | .forAll collection parameter body, _, plain => by simp [quantified] at plain
  | .relationQuery name arguments, shape, _ => by
    simp only [portWork, premiseWork]
    have many := provided_length_le (lang := lang) sites current name arguments provider
    have each := sum_map_le (Guard.provided (some sites) env lang current name arguments)
      (fun tuple => 1 + (Guard.accept (some sites) current arguments tuple).length) (bound := 2)
      fun tuple _ => by
        have := readFields_length_le_one sites arguments current 0 tuple shape
        change 1 + (sites.readFields current 0 arguments tuple).length ≤ 2
        omega
    omega
  | .congruence source target, shape, _ => by
    simp only [portWork, premiseWork]
    exact stepWork_le lower spent rank sites current _ source shape
  | .scopedStep premise, shape, _ => by
    simp only [portWork, premiseWork]
    exact stepWork_le lower spent rank sites current _ premise.source shape

theorem portsWork_le {recursive : Pattern → List (Witness × Pattern)} {cost : Pattern → ℕ} {below belowWork : ℕ}
    (lower : ∀ t, (recursive t).length ≤ below) (spent : ∀ t, cost t ≤ belowWork) {answers : ℕ}
    (provider : ∀ name request, (env.tuples name request).length ≤ answers) (rank : ℕ) :
    ∀ (ps : List Premise) (sites : Frame) (current : Bindings),
      (∀ p ∈ ps, deterministicPremise p = true ∧ quantified p = false) →
      portsWork env lang hints recursive cost rank sites ps current +
          (portsAt env lang hints recursive rank sites ps current).length ≤
        chainWork hints.length answers rank below belowWork ps
  | [], _, _, _ => by simp [portsWork, portsAt, chainWork]
  | p :: ps, sites, current, shape => by
    have head := shape p (List.mem_cons_self ..)
    have rest := fun q member => shape q (List.mem_cons_of_mem p member)
    simp only [portsWork, portsAt, chainWork]
    have entries := portAt_length_le (hints := hints) (lang := lang) lower provider rank sites current p head.1
    have own := portWork_le (hints := hints) (lang := lang) lower spent provider rank sites current p head.1 head.2
    have later : ((portAt env lang hints recursive rank sites current p).map fun entry =>
          portsWork env lang hints recursive cost rank (Inputs.schematic.next sites) ps entry.2).sum +
        ((portAt env lang hints recursive rank sites current p).flatMap fun entry =>
          (portsAt env lang hints recursive rank (Inputs.schematic.next sites) ps entry.2).map
            fun later => (entry.1 :: later.1, later.2)).length ≤
        (portAt env lang hints recursive rank sites current p).length *
          chainWork hints.length answers rank below belowWork ps := by
      rw [List.length_flatMap, ← List.sum_map_add]
      refine sum_map_le _ _ fun entry _ => ?_
      rw [List.length_map]
      exact portsWork_le lower spent provider rank ps _ _ rest
    calc _ = portWork env lang hints recursive cost rank sites current p +
          (((portAt env lang hints recursive rank sites current p).map fun entry =>
            portsWork env lang hints recursive cost rank (Inputs.schematic.next sites) ps entry.2).sum +
          ((portAt env lang hints recursive rank sites current p).flatMap fun entry =>
            (portsAt env lang hints recursive rank (Inputs.schematic.next sites) ps entry.2).map
              fun later => (entry.1 :: later.1, later.2)).length) := by ring
      _ ≤ _ := Nat.add_le_add own (later.trans (Nat.mul_le_mul_right _ entries))

/-- **The interpreter's work is bounded by `workBound`** for a language whose matching is deterministic, without
quantified premises, and a provider that answers every lookup with at most `answers` tuples, whatever the term. -/
theorem work_le (shape : deterministic lang = true) (plain : unquantified lang = true) {answers : ℕ}
    (provider : ∀ name request, (env.tuples name request).length ≤ answers) :
    ∀ (k : ℕ) (source : Pattern), work env lang hints k source ≤ workBound hints.length answers lang k
  | 0, _ => le_rfl
  | k + 1, source => by
    have lower := mirror_length_le (hints := hints) shape provider k
    have spent := work_le shape plain provider k
    rw [work, workBound]
    conv_rhs => rw [← map_finRange_get]
    refine List.sum_le_sum fun i _ => Nat.add_le_add_left ?_ 1
    have ruleShape := List.all_eq_true.mp shape (lang.rewrites.get i) (List.get_mem ..)
    have rulePlain := List.all_eq_true.mp plain (lang.rewrites.get i) (List.get_mem ..)
    simp only [Bool.and_eq_true, List.all_eq_true] at ruleShape
    simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at rulePlain
    refine (sum_map_le _ _ fun initial _ => portsWork_le lower spent provider (2 * k) _ _ _
      fun p member => ⟨ruleShape.2 p member, rulePlain p member⟩).trans ?_
    calc _ ≤ 1 * _ := Nat.mul_le_mul_right _ (matchLeft_length_le_one _ ruleShape.1 source)
      _ = _ := Nat.one_mul _

theorem premiseWork_le {suggestions answers k n below belowWork : ℕ} (within : k ≤ n) {p : Premise}
    (open_ : openNames p ≤ openWidth lang) :
    premiseWork suggestions answers (2 * k) below belowWork p ≤
      (answers + 3) * ((max suggestions 1) ^ openWidth lang + 2 * n + 1) *
        ((max suggestions 1) ^ openWidth lang + 2 * n + 1) * (5 + belowWork + 2 * below) := by
  set S := (max suggestions 1) ^ openWidth lang + 2 * n + 1 with hS
  have base : 1 ≤ max suggestions 1 := le_max_right _ _
  have Spos : 1 ≤ S := by omega
  have SS : S ≤ S * S := Nat.le_mul_self S
  have spread : S * S * (5 + belowWork + 2 * below) ≤ (answers + 3) * S * S * (5 + belowWork + 2 * below) := by
    have h : (answers + 3) * S * S * (5 + belowWork + 2 * below) =
        (answers + 3) * (S * S * (5 + belowWork + 2 * below)) := by ring
    rw [h]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have least : 1 ≤ S * S * (5 + belowWork + 2 * below) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega))
  have chosen : ∀ v, v ≤ openWidth lang →
      1 + ((max suggestions 1) ^ v + (2 * k + 1)) +
          ((max suggestions 1) ^ v + (2 * k + 1)) * ((max suggestions 1) ^ v + (2 * k + 1)) +
          ((max suggestions 1) ^ v + (2 * k + 1)) * (2 + belowWork + 2 * below) ≤
        (answers + 3) * S * S * (5 + belowWork + 2 * below) := by
    intro v small
    have powers := Nat.pow_le_pow_right base small
    have FS : (max suggestions 1) ^ v + (2 * k + 1) ≤ S := by omega
    refine le_trans ?_ spread
    calc 1 + ((max suggestions 1) ^ v + (2 * k + 1)) +
          ((max suggestions 1) ^ v + (2 * k + 1)) * ((max suggestions 1) ^ v + (2 * k + 1)) +
          ((max suggestions 1) ^ v + (2 * k + 1)) * (2 + belowWork + 2 * below)
        ≤ 1 + S + S * S + S * (2 + belowWork + 2 * below) :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left FS 1) (Nat.mul_le_mul FS FS))
            (Nat.mul_le_mul_right _ FS)
      _ ≤ S * S * (5 + belowWork + 2 * below) := by
          have hW : S * belowWork ≤ S * S * belowWork := Nat.mul_le_mul_right _ SS
          have hL : S * below ≤ S * S * below := Nat.mul_le_mul_right _ SS
          have h1 : 1 ≤ S * S := Spos.trans SS
          nlinarith
  cases p with
  | relationQuery _ _ =>
    simp only [premiseWork]
    have five : 5 ≤ S * S * (5 + belowWork + 2 * below) :=
      (show 5 ≤ 5 + belowWork + 2 * below by omega).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos Spos Spos))
    have h : (answers + 3) * S * S * (5 + belowWork + 2 * below) =
        (answers + 3) * (S * S * (5 + belowWork + 2 * below)) := by ring
    rw [h]
    calc 2 * answers + 6 ≤ (answers + 3) * 5 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ five
  | congruence source _ => exact chosen _ open_
  | scopedStep premise => exact chosen _ open_
  | freshness _ =>
    simp only [premiseWork]
    exact least.trans spread
  | forAll _ _ _ => simp [premiseWork]

/-- The work of a nonempty list of premises whose factors are at most `F` and whose works are at most `w`: the work of
a premise is multiplied by the factors of the premises before it only. -/
theorem chainWork_le {suggestions answers rank below belowWork F w : ℕ} (positive : 1 ≤ F) :
    ∀ ps : List Premise, (∀ p ∈ ps, premiseFactor suggestions answers rank below p ≤ F) →
      (∀ p ∈ ps, premiseWork suggestions answers rank below belowWork p ≤ w) → ps ≠ [] →
        chainWork suggestions answers rank below belowWork ps ≤ (ps.length * w + F) * F ^ (ps.length - 1)
  | [], _, _, nonempty => absurd rfl nonempty
  | [p], factor, each, _ => by
    have f := factor p (List.mem_singleton_self p)
    have e := each p (List.mem_singleton_self p)
    simp only [chainWork, List.length_singleton, Nat.sub_self, pow_zero, Nat.mul_one, Nat.one_mul]
    omega
  | p :: q :: ps, factor, each, _ => by
    have f := factor p (List.mem_cons_self ..)
    have e := each p (List.mem_cons_self ..)
    have inner := chainWork_le positive (q :: ps) (fun r m => factor r (List.mem_cons_of_mem p m))
      (fun r m => each r (List.mem_cons_of_mem p m)) (List.cons_ne_nil q ps)
    rw [chainWork]
    simp only [List.length_cons, Nat.add_sub_cancel] at inner ⊢
    have spread : 1 ≤ F ^ (ps.length + 1) := Nat.one_le_pow _ _ positive
    calc _ ≤ w + F * (((ps.length + 1) * w + F) * F ^ ps.length) :=
          Nat.add_le_add e (Nat.mul_le_mul f inner)
      _ = w + ((ps.length + 1) * w + F) * F ^ (ps.length + 1) := by rw [pow_succ]; ring
      _ ≤ w * F ^ (ps.length + 1) + ((ps.length + 1) * w + F) * F ^ (ps.length + 1) :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_right _ spread) _
      _ = _ := by ring

/-- **The closed form of the work bound**: with `S = max H 1 ^ V + 2n + 1` and
`E = max 1 R * (8P + 2) * S * ((A + 3) * S)` for `R` rules of at most `P` premises, `V` open names, `H` suggested
values and `A` tuples per lookup, the work bound at every level up to `n` is at most `E` to the exponent of the output
bound, `growth P`. -/
theorem workBound_le (suggestions answers n : ℕ) : ∀ j ≤ n,
    workBound suggestions answers lang j ≤
      (max 1 lang.rewrites.length * (8 * EngineCoded.roundsOf lang + 2) *
        ((max suggestions 1) ^ openWidth lang + 2 * n + 1) *
        ((answers + 3) * ((max suggestions 1) ^ openWidth lang + 2 * n + 1))) ^
          growth (EngineCoded.roundsOf lang) j
  | 0, _ => by simp [workBound]
  | j + 1, within => by
    set S := (max suggestions 1) ^ openWidth lang + 2 * n + 1 with hS
    set C := (answers + 3) * S with hC
    set P := EngineCoded.roundsOf lang with hP
    set E := max 1 lang.rewrites.length * (8 * P + 2) * S * C with hE
    have Spos : 1 ≤ S := by omega
    have Cpos : 1 ≤ C := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have Rpos : 1 ≤ max 1 lang.rewrites.length := le_max_left _ _
    have RE : max 1 lang.rewrites.length * (8 * P + 2) * S ≤ E := Nat.le_mul_of_pos_right _ Cpos
    have CE : C ≤ E := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos Rpos (by omega)) Spos)
    have Epos : 1 ≤ E := Cpos.trans CE
    have cE : max 1 lang.rewrites.length * ((answers + 2) * S) ≤ E := by
      have first : max 1 lang.rewrites.length * ((answers + 2) * S) ≤ max 1 lang.rewrites.length * C :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      have second : max 1 lang.rewrites.length * C ≤ E := by
        have h : E = max 1 lang.rewrites.length * C * ((8 * P + 2) * S) := by rw [hE]; ring
        rw [h]
        exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) Spos)
      exact first.trans second
    set G := E ^ growth P j with hG
    have Gpos : 1 ≤ G := Nat.one_le_pow _ _ Epos
    have W : workBound suggestions answers lang j ≤ G := workBound_le suggestions answers n j (by omega)
    have L : levelBound suggestions answers lang j ≤ G :=
      (levelBound_le suggestions answers n j (by omega)).trans (Nat.pow_le_pow_left cE _)
    have CG : 1 ≤ C * G := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have perRule : ∀ rule ∈ lang.rewrites,
        1 + chainWork suggestions answers (2 * j) (levelBound suggestions answers lang j)
          (workBound suggestions answers lang j) rule.premises ≤ (8 * P + 2) * S * (C * G) ^ P := by
      intro rule member
      have width : rule.premises.length ≤ P :=
        EngineCoded.le_foldr_max _ _ (List.mem_map.mpr ⟨rule, member, rfl⟩)
      have openOf : ∀ p ∈ rule.premises, openNames p ≤ openWidth lang := fun p pin =>
        (EngineCoded.le_foldr_max _ _ (List.mem_map.mpr ⟨p, pin, rfl⟩)).trans
          (EngineCoded.le_foldr_max _ _ (List.mem_map.mpr ⟨rule, member, rfl⟩))
      have factor : ∀ p ∈ rule.premises,
          premiseFactor suggestions answers (2 * j) (levelBound suggestions answers lang j) p ≤ C * G := by
        intro p pin
        refine (premiseFactor_le (n := n) (by omega) (openOf p pin)).trans ?_
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (max_le Gpos L)
      have each : ∀ p ∈ rule.premises, premiseWork suggestions answers (2 * j)
          (levelBound suggestions answers lang j) (workBound suggestions answers lang j) p ≤ 8 * S * (C * G) := by
        intro p pin
        refine (premiseWork_le (n := n) (by omega) (openOf p pin)).trans ?_
        calc (answers + 3) * S * S *
              (5 + workBound suggestions answers lang j + 2 * levelBound suggestions answers lang j)
            ≤ (answers + 3) * S * S * (8 * G) := Nat.mul_le_mul_left _ (by omega)
          _ = 8 * S * (C * G) := by rw [hC]; ring
      have SCG : C * G ≤ S * (C * G) := Nat.le_mul_of_pos_left _ Spos
      by_cases bare : rule.premises = []
      · rw [bare, chainWork]
        have : 1 ≤ (C * G) ^ P := Nat.one_le_pow _ _ CG
        have one : 1 ≤ S * (C * G) ^ P := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        calc 1 + 1 ≤ 2 * (S * (C * G) ^ P) := by omega
          _ ≤ (8 * P + 2) * (S * (C * G) ^ P) := Nat.mul_le_mul_right _ (by omega)
          _ = (8 * P + 2) * S * (C * G) ^ P := by ring
      · have chain := chainWork_le CG rule.premises factor each bare
        have positiveLength : 1 ≤ rule.premises.length := List.length_pos_iff.mpr bare
        have grow : (C * G) ^ (rule.premises.length - 1) * (C * G) ≤ (C * G) ^ P := by
          rw [← pow_succ]
          exact Nat.pow_le_pow_right CG (by omega)
        have inner : rule.premises.length * (8 * S * (C * G)) + C * G ≤ (8 * P + 1) * S * (C * G) := by
          have := Nat.mul_le_mul_right (8 * S * (C * G)) width
          nlinarith
        calc 1 + chainWork suggestions answers (2 * j) (levelBound suggestions answers lang j)
              (workBound suggestions answers lang j) rule.premises
            ≤ 1 + (rule.premises.length * (8 * S * (C * G)) + C * G) * (C * G) ^ (rule.premises.length - 1) :=
              Nat.add_le_add_left chain 1
          _ ≤ 1 + (8 * P + 1) * S * (C * G) * (C * G) ^ (rule.premises.length - 1) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ inner) 1
          _ = 1 + (8 * P + 1) * S * ((C * G) ^ (rule.premises.length - 1) * (C * G)) := by ring
          _ ≤ 1 + (8 * P + 1) * S * (C * G) ^ P := Nat.add_le_add_left (Nat.mul_le_mul_left _ grow) 1
          _ ≤ (8 * P + 2) * S * (C * G) ^ P := by
              have : 1 ≤ (C * G) ^ P := Nat.one_le_pow _ _ CG
              have : 1 ≤ S * (C * G) ^ P := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
              nlinarith
    calc workBound suggestions answers lang (j + 1)
        ≤ lang.rewrites.length * ((8 * P + 2) * S * (C * G) ^ P) := by
          rw [workBound]
          exact sum_map_le _ _ fun rule member => perRule rule member
      _ ≤ (max 1 lang.rewrites.length * (8 * P + 2) * S) * C ^ P * G ^ P := by
          rw [mul_pow]
          have := le_max_right 1 lang.rewrites.length
          calc lang.rewrites.length * ((8 * P + 2) * S * (C ^ P * G ^ P))
              ≤ max 1 lang.rewrites.length * ((8 * P + 2) * S * (C ^ P * G ^ P)) := Nat.mul_le_mul_right _ this
            _ = _ := by ring
      _ ≤ E * E ^ P * G ^ P := Nat.mul_le_mul_right _ (Nat.mul_le_mul RE (Nat.pow_le_pow_left CE _))
      _ = E ^ growth P (j + 1) := by
          rw [hG, growth, ← pow_mul, ← pow_succ', ← pow_add]
          congr 1
          ring

/-- **The interpreter's work in closed form**: for a deterministic language without quantified premises, with `R`
rules of at most `P` premises whose step premises leave at most `V` names open, a provider answering at most `A`
tuples per lookup and `H` suggested values, the work at bound `k` is at most `E ^ growth P k` with
`E = max 1 R * (8P + 2) * S * ((A + 3) * S)` and `S = max H 1 ^ V + 2k + 1`, whatever the term. -/
theorem work_le_closed (shape : deterministic lang = true) (plain : unquantified lang = true) {answers : ℕ}
    (provider : ∀ name request, (env.tuples name request).length ≤ answers) (k : ℕ) (source : Pattern) :
    work env lang hints k source ≤
      (max 1 lang.rewrites.length * (8 * EngineCoded.roundsOf lang + 2) *
        ((max hints.length 1) ^ openWidth lang + 2 * k + 1) *
        ((answers + 3) * ((max hints.length 1) ^ openWidth lang + 2 * k + 1))) ^
          growth (EngineCoded.roundsOf lang) k :=
  (work_le shape plain provider k source).trans (workBound_le hints.length answers k k le_rfl)

end Work

/-! ## The provider's answers enter every cost bound

A rule `x ⟶ y` under the query `known(y)` reads its result from the provider. A provider that answers with the
first `count` numerals, pairwise distinct, makes the interpreter output `count` distinct steps from every term at
every positive bound, so no bound in the sizes of the language and the term and in the bound alone limits the
output, even when the provider's answers and the output have no repetition. -/

/-- A value captured and used at depth zero is not moved. -/
theorem moveBVars_zero (v : Pattern) : moveBVars 0 0 v = some v := by
  rw [moveBVars, ite_eq_left le_rfl, Nat.sub_self, Substitution.liftBVars_zero]

namespace FanOut

open Mettapedia.Computability CodeComputable
open ScopedSearch.Parameter (records)

/-- `x ⟶ y` when the provider knows `y`: the result is read from the provider. -/
def reads : RewriteRule :=
  ⟨"Read", [], [.relationQuery "known" [.fvar "y"]], .fvar "x", .fvar "y", none⟩

/-- The one-rule language of `reads`. -/
def reading := LanguageDef.Source.ofRows "Read" [] [] [] [reads]

/-- The numerals `Z`, `S(Z)`, `S(S(Z))`, … -/
def numeral (n : ℕ) : Pattern := (fun t => Pattern.apply "S" [t])^[n] (.apply "Z" [])

/-- A provider answering every lookup with the first `count` numerals, one tuple each. -/
def numerals (count : ℕ) : Engine.RelationEnv where
  tuples _ _ := (List.range count).map fun n => [numeral n]

/-- The bindings of `reads` after reading `v` for the term `p`. -/
def readOf (p v : Pattern) : Match.Bindings := [("y", v), ("x", p)]

/-- The step of `reads` from `p` to the `n`-th numeral. -/
def stepTo (p : Pattern) (n : ℕ) : Witness × Pattern :=
  (.rule 0 (records p) [.base (readOf p (numeral n))], numeral n)

theorem numeral_injective : Function.Injective numeral := by
  intro m n same
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [numeral, Function.iterate_zero_apply, Function.iterate_succ_apply'] at same
      simp at same
  | succ m ih =>
    cases n with
    | zero =>
      simp only [numeral, Function.iterate_zero_apply, Function.iterate_succ_apply'] at same
      simp at same
    | succ n =>
      simp only [numeral, Function.iterate_succ_apply'] at same
      simp only [Pattern.apply.injEq, List.cons.injEq, and_true, true_and] at same
      exact congrArg (· + 1) (ih same)

theorem numeral_computable : CodeComputable numeral :=
  (iterate (count := fun n : ℕ => n) (start := fun _ => Pattern.apply "Z" [])
    (step := fun _ t => Pattern.apply "S" [t]) CodeComputable.id (const _)
    (PatternCode.CodeComputable'.apply (const "S") (list_cons snd list_nil))).of_eq fun _ => rfl

/-- The provider is computable on codes. -/
theorem numerals_computable (count : ℕ) : CodeComputable₂ (numerals count).tuples :=
  (list_map (members := fun _ : String × List Pattern => List.range count) (image := fun _ n => [numeral n])
    (list_range (const count)) (list_cons (numeral_computable.comp snd) list_nil)).of_eq fun _ => rfl

/-- The provider's answers have no repetition. -/
theorem numerals_nodup (count : ℕ) (name : String) (request : List Pattern) :
    ((numerals count).tuples name request).Nodup :=
  List.nodup_range.map fun _ _ same => numeral_injective (List.cons.inj same).1

theorem left (p : Pattern) : Inputs.schematic.matchLeft reads p = [records p] := by
  change (moveBVars 0 0 p).toList.map (fun v => [("x", v)]) = _
  rw [moveBVars_zero]
  rfl

theorem accepted (p v : Pattern) :
    Guard.accept (some (Inputs.schematic.start reads)) (records p) [.fvar "y"] [v] = [[("y", v)]] := by
  let f := Inputs.schematic.start reads
  have act : (f.backward 0 "y" [] f.depth).act v = some v := moveBVars_zero v
  have same : f.receive (records p) 0 (.fvar "y") v = [[("y", v)]] := by
    change ((((f.backward 0 "y" [] f.depth).act v).map fun read => [("y", read)]).toList) = _
    rw [act]
    rfl
  show Guard.accept (some f) (records p) [.fvar "y"] [v] = _
  simp only [Guard.accept, Frame.readFields, same]
  rfl

theorem queried (count : ℕ) (p : Pattern) :
    Guard.query (some (Inputs.schematic.start reads)) (numerals count) reading (records p) "known" [.fvar "y"] =
      (List.range count).map fun n => readOf p (numeral n) := by
  unfold Guard.query
  change (([] ++ (List.range count).map fun n => [numeral n] : List (List Pattern)).flatMap fun tuple =>
    (Guard.accept (some (Inputs.schematic.start reads)) (records p) [.fvar "y"] tuple).filterMap
      (Match.mergeBindings (records p))) = _
  rw [List.nil_append, List.flatMap_map]
  simp only [accepted]
  exact List.map_eq_flatMap.symm

theorem reduct (p v : Pattern) : ruleReduct? reads (readOf p v) .schematic = some v := by
  have depth : captureDepth "y" 0 (Inputs.schematic.sites reads) = some 0 := rfl
  change (match captureDepth "y" 0 (Inputs.schematic.sites reads) with
    | some dc => moveBVars dc 0 v
    | none => some v) = some v
  rw [depth]
  exact moveBVars_zero v

/-- **The interpreter's output for `reading` at every positive bound**: one step to each numeral the provider
answers, from every term. -/
theorem steps_values (count k : ℕ) (p : Pattern) :
    ScopedSearch.steps (numerals count) reading (k + 1) p [] = (List.range count).map (stepTo p) := by
  rw [steps_eq_mirror, mirror_succ_items (fun _ : Unit => numerals count) (fun _ => reading) (fun _ => []) () k p]
  have started : startOf (fun _ : Unit => reading) k () p =
      [(((), 2 * k), 0, reads, Inputs.schematic.start reads, reads.premises, records p, records p, [])] := by
    have rules : List.range ((fun _ : Unit => reading) ()).rewrites.length = [0] := rfl
    rw [startOf, rules, List.flatMap_singleton]
    change (Inputs.schematic.matchLeft reads p).map _ = _
    rw [left]
    rfl
  rw [started, List.flatMap_singleton]
  change (portsAt (numerals count) reading [] (mirror (numerals count) reading [] k) (2 * k)
    (Inputs.schematic.start reads) [.relationQuery "known" [.fvar "y"]] (records p)).filterMap
      (fun entry => (ruleReduct? reads entry.2 .schematic).map fun target =>
        (Witness.rule 0 (records p) ([] ++ entry.1), target)) = _
  simp only [portsAt, portAt, queried]
  generalize List.range count = ns
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.map_cons, List.flatMap_cons, List.filterMap_append] at ih ⊢
    rw [ih]
    simp only [List.map_nil, List.cons_append, List.nil_append, List.filterMap_cons, reduct, Option.map_some]
    rfl

/-- The output has no repetition: its steps end at pairwise distinct numerals. -/
theorem steps_nodup (count k : ℕ) (p : Pattern) :
    (ScopedSearch.steps (numerals count) reading (k + 1) p []).Nodup := by
  rw [steps_values]
  exact List.nodup_range.map fun _ _ same => numeral_injective (congrArg Prod.snd same)

/-- **No cost bound in rule size, term size and bound alone.** However the sizes of a language and of a term are
measured, and whatever bound is proposed in them and the bound of the interpreter, a computable provider whose
answers have no repetition makes the interpreter's output for a fixed one-rule language and a fixed term, at every
positive bound, a list without repetition longer than the proposed bound; producing the output costs at least its
length. -/
theorem no_size_bound (ruleSize : LanguageDef.Source → ℕ) (termSize : Pattern → ℕ) (bound : ℕ → ℕ → ℕ → ℕ)
    (p : Pattern) (n : ℕ) :
    ∃ E : Engine.RelationEnv, CodeComputable₂ E.tuples ∧ (∀ name request, (E.tuples name request).Nodup) ∧
      (ScopedSearch.steps E reading (n + 1) p []).Nodup ∧
      bound (ruleSize reading) (termSize p) (n + 1) < (ScopedSearch.steps E reading (n + 1) p []).length :=
  ⟨numerals (bound (ruleSize reading) (termSize p) (n + 1) + 1), numerals_computable _, numerals_nodup _,
    steps_nodup _ _ _, by
      rw [steps_values, List.length_map, List.length_range]
      exact Nat.lt_succ_self _⟩

/-- `reading` is deterministic: its left side is a metavariable and its query argument has no bag or set. -/
theorem reading_deterministic : deterministic reading = true := rfl

/-- **The output bound is met up to two** at `reading`: `count + 2` against the `count` outputs of `steps_values`. -/
theorem levelBound_reading (count k : ℕ) : levelBound 0 count reading (k + 1) = count + 2 := by
  simp [levelBound, premiseFactor, reading, reads, LanguageDef.Source.ofRows]

/-- `reading` has no quantified premise. -/
theorem reading_unquantified : unquantified reading = true := rfl

/-- The work bound at `reading` is `3 * count + 9`. -/
theorem workBound_reading (count k : ℕ) : workBound 0 count reading (k + 1) = 3 * count + 9 := by
  simp [workBound, chainWork, premiseWork, premiseFactor, reading, reads, LanguageDef.Source.ofRows]
  omega

theorem provided_reading (count : ℕ) (p : Pattern) :
    Guard.provided (some (Inputs.schematic.start reads)) (numerals count) reading (records p) "known"
      [.fvar "y"] = (List.range count).map fun n => [numeral n] := by
  change ([] ++ (List.range count).map fun n => [numeral n] : List (List Pattern)) = _
  rw [List.nil_append]

/-- **The work at `reading`**: one matcher call on the left side; for the query, the instantiation of its argument on
receipt, one request, and one reading and one merge for each of the `count` tuples; and one instantiation of the right
side for each of the `count` outputs. It meets the work bound up to six (`workBound_reading`). -/
theorem work_values (count k : ℕ) (p : Pattern) :
    work (numerals count) reading [] (k + 1) p = 3 * count + 3 := by
  rw [work]
  show 1 + ((Inputs.schematic.matchLeft reads p).map fun initial =>
      portsWork (numerals count) reading [] (mirror (numerals count) reading [] k)
          (work (numerals count) reading [] k) (2 * k) (Inputs.schematic.start reads)
          [.relationQuery "known" [.fvar "y"]] initial +
        (portsAt (numerals count) reading [] (mirror (numerals count) reading [] k) (2 * k)
          (Inputs.schematic.start reads) [.relationQuery "known" [.fvar "y"]] initial).length).sum + 0 = _
  rw [left]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, portsWork, portsAt, portWork, portAt,
    provided_reading, queried, List.length_map, List.length_range, List.length_flatMap, List.length_cons,
    List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul, List.map_map, Function.comp_def, accepted]
  omega

/-- **No work bound in rule size, term size and bound alone.** For the same language and term, a computable provider
makes the work at every positive bound exceed any bound proposed in them. -/
theorem work_no_size_bound (ruleSize : LanguageDef.Source → ℕ) (termSize : Pattern → ℕ) (bound : ℕ → ℕ → ℕ → ℕ)
    (p : Pattern) (n : ℕ) :
    ∃ E : Engine.RelationEnv, CodeComputable₂ E.tuples ∧
      bound (ruleSize reading) (termSize p) (n + 1) < work E reading [] (n + 1) p :=
  ⟨numerals (bound (ruleSize reading) (termSize p) (n + 1)), numerals_computable _, by
    rw [work_values]
    omega⟩

end FanOut

/-! ## The combinations of a quantified premise

A quantified premise passes on every combination of the entries of its members. In `spreading`, each member of a
vector is known in two ways, and a freshness condition then discards every combination. -/

namespace Combinations

open FanOut (numerals)

/-- `xs ⟶ Done` when every member of `xs` is known, and `xs # xs`, which fails. -/
def spreads : RewriteRule :=
  ⟨"Spread", [], [.forAll "xs" "x" (.relationQuery "known" [.fvar "y"]), .freshness ⟨"xs", .fvar "xs"⟩],
    .fvar "xs", .apply "Done" [], none⟩

/-- The one-rule language of `spreads`. -/
def spreading : LanguageDef.Source := LanguageDef.Source.ofRows "Spread" [] [] [] [spreads]

/-- A vector of `m` members. -/
def members (m : ℕ) : Pattern := .collection .vec (List.replicate m (.apply "Z" [])) none

/-- The entries the quantified premise passes on at bound one, for each match of the left side. -/
def entries (count m : ℕ) : List ℕ :=
  (Inputs.schematic.matchLeft spreads (members m)).map fun initial =>
    (portAt (numerals count) spreading [] (fun _ => []) 0 (Inputs.schematic.start spreads) initial
      (.forAll "xs" "x" (.relationQuery "known" [.fvar "y"]))).length

theorem left (p : Pattern) : Inputs.schematic.matchLeft spreads p = [[("xs", p)]] := by
  change (moveBVars 0 0 p).toList.map (fun v => [("xs", v)]) = _
  rw [moveBVars_zero]
  rfl

/-- A member `Z` of the collection `v` is bound beside it. -/
theorem bound (v : Pattern) :
    bindParameter [("xs", v)] "x" (.apply "Z" []) = [("x", .apply "Z" []), ("xs", v)] :=
  rfl

theorem accepted (v w : Pattern) :
    Guard.accept (some (Inputs.schematic.localSites (Inputs.schematic.start spreads) "xs" "x"
      (.relationQuery "known" [.fvar "y"]))) [("x", .apply "Z" []), ("xs", v)] [.fvar "y"] [w] = [[("y", w)]] := by
  let f := Inputs.schematic.localSites (Inputs.schematic.start spreads) "xs" "x" (.relationQuery "known" [.fvar "y"])
  have act : (f.backward 0 "y" [] f.depth).act w = some w := moveBVars_zero w
  have same : f.receive [("x", .apply "Z" []), ("xs", v)] 0 (.fvar "y") w = [[("y", w)]] := by
    change ((((f.backward 0 "y" [] f.depth).act w).map fun read => [("y", read)]).toList) = _
    rw [act]
    rfl
  show Guard.accept (some f) [("x", .apply "Z" []), ("xs", v)] [.fvar "y"] [w] = _
  simp only [Guard.accept, Frame.readFields, same]
  rfl

theorem provided (v : Pattern) :
    Guard.provided (some (Inputs.schematic.localSites (Inputs.schematic.start spreads) "xs" "x"
      (.relationQuery "known" [.fvar "y"]))) (numerals 2) spreading [("x", .apply "Z" []), ("xs", v)] "known"
      [.fvar "y"] = [[FanOut.numeral 0], [FanOut.numeral 1]] :=
  rfl

/-- The body of a member does six operations: the instantiation of its argument on receipt, one request, and one
reading and one merge for each of the two tuples ... -/
theorem body_work (v : Pattern) (recursive : Pattern → List (Witness × Pattern)) (cost : Pattern → ℕ) (rank : ℕ) :
    portWork (numerals 2) spreading [] recursive cost rank
      (Inputs.schematic.localSites (Inputs.schematic.start spreads) "xs" "x" (.relationQuery "known" [.fvar "y"]))
      [("x", .apply "Z" []), ("xs", v)] (.relationQuery "known" [.fvar "y"]) = 6 := by
  simp only [portWork, provided, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, accepted,
    List.length_cons, List.length_nil]
  rfl

/-- ... and passes on two entries. -/
theorem body_entries (v : Pattern) (recursive : Pattern → List (Witness × Pattern)) (rank : ℕ) :
    (portAt (numerals 2) spreading [] recursive rank
      (Inputs.schematic.localSites (Inputs.schematic.start spreads) "xs" "x" (.relationQuery "known" [.fvar "y"]))
      [("x", .apply "Z" []), ("xs", v)] (.relationQuery "known" [.fvar "y"])).length = 2 := by
  simp only [portAt, List.length_map]
  unfold Guard.query
  rw [provided]
  simp only [List.flatMap_cons, List.flatMap_nil, accepted]
  rfl

/-- **The combinations**: `n` members pass on `2 ^ n` combinations of their entries. -/
theorem combinations_length (v : Pattern) (recursive : Pattern → List (Witness × Pattern)) (rank : ℕ) :
    ∀ n : ℕ, ((List.replicate n (Pattern.apply "Z" [])).foldr (fun element rest =>
      ((portAt (numerals 2) spreading [] recursive rank
        (Inputs.schematic.localSites (Inputs.schematic.start spreads) "xs" "x" (.relationQuery "known" [.fvar "y"]))
        (bindParameter [("xs", v)] "x" element) (.relationQuery "known" [.fvar "y"])).map Prod.fst).flatMap
          fun proof => rest.map (proof :: ·)) [[]]).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, List.foldr_cons, List.length_flatMap]
    simp only [List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [combinations_length v recursive rank n, bound, body_entries, pow_succ]
    ring

/-- **The bodies of the members**: the body of the `i`-th of `n` members runs once for each of the `2 ^ (i - 1)`
combinations of the entries before it, `6 * (2 ^ n - 1)` operations in all. -/
theorem members_work (v : Pattern) (recursive : Pattern → List (Witness × Pattern)) (cost : Pattern → ℕ)
    (rank : ℕ) : ∀ n : ℕ,
    traverseWork ((List.replicate n (Pattern.apply "Z" [])).map fun element =>
      (portWork (numerals 2) spreading [] recursive cost rank
          (Inputs.schematic.localSites (Inputs.schematic.start spreads) "xs" "x" (.relationQuery "known" [.fvar "y"]))
          (bindParameter [("xs", v)] "x" element) (.relationQuery "known" [.fvar "y"]),
        (portAt (numerals 2) spreading [] recursive rank
          (Inputs.schematic.localSites (Inputs.schematic.start spreads) "xs" "x" (.relationQuery "known" [.fvar "y"]))
          (bindParameter [("xs", v)] "x" element) (.relationQuery "known" [.fvar "y"])).length)) + 6 = 6 * 2 ^ n
  | 0 => rfl
  | n + 1 => by
    have below := members_work v recursive cost rank n
    rw [List.replicate_succ, List.map_cons, traverseWork, bound, body_work, body_entries, pow_succ]
    omega

/-- The quantified premise of `spreads` from the match of `members m`, written out. -/
theorem spread_entries (recursive : Pattern → List (Witness × Pattern)) (rank m : ℕ) :
    portAt (numerals 2) spreading [] recursive rank (Inputs.schematic.start spreads) [("xs", members m)]
        (.forAll "xs" "x" (.relationQuery "known" [.fvar "y"])) =
      ((List.replicate m (Pattern.apply "Z" [])).foldr (fun element rest =>
        ((portAt (numerals 2) spreading [] recursive rank
          (Inputs.schematic.localSites (Inputs.schematic.start spreads) "xs" "x"
            (.relationQuery "known" [.fvar "y"]))
          (bindParameter [("xs", members m)] "x" element) (.relationQuery "known" [.fvar "y"])).map
            Prod.fst).flatMap fun proof => rest.map (proof :: ·)) [[]]).map
        fun proofs => (Witness.forAll proofs, [("xs", members m)]) :=
  rfl

theorem spread_work (recursive : Pattern → List (Witness × Pattern)) (cost : Pattern → ℕ) (rank m : ℕ) :
    portWork (numerals 2) spreading [] recursive cost rank (Inputs.schematic.start spreads) [("xs", members m)]
        (.forAll "xs" "x" (.relationQuery "known" [.fvar "y"])) =
      1 + traverseWork ((List.replicate m (Pattern.apply "Z" [])).map fun element =>
        (portWork (numerals 2) spreading [] recursive cost rank
            (Inputs.schematic.localSites (Inputs.schematic.start spreads) "xs" "x"
              (.relationQuery "known" [.fvar "y"]))
            (bindParameter [("xs", members m)] "x" element) (.relationQuery "known" [.fvar "y"]),
          (portAt (numerals 2) spreading [] recursive rank
            (Inputs.schematic.localSites (Inputs.schematic.start spreads) "xs" "x"
              (.relationQuery "known" [.fvar "y"]))
            (bindParameter [("xs", members m)] "x" element) (.relationQuery "known" [.fvar "y"])).length)) :=
  rfl

/-- No combination passes the freshness condition. -/
theorem passes (recursive : Pattern → List (Witness × Pattern)) (rank m : ℕ) :
    portsAt (numerals 2) spreading [] recursive rank (Inputs.schematic.start spreads) spreads.premises
      [("xs", members m)] = [] := by
  show ((portAt (numerals 2) spreading [] recursive rank (Inputs.schematic.start spreads) [("xs", members m)]
      (.forAll "xs" "x" (.relationQuery "known" [.fvar "y"]))).flatMap fun entry =>
        (portsAt (numerals 2) spreading [] recursive rank (Inputs.schematic.next (Inputs.schematic.start spreads))
          [.freshness ⟨"xs", .fvar "xs"⟩] entry.2).map fun rest => (entry.1 :: rest.1, rest.2)) = []
  rw [List.flatMap_eq_nil_iff]
  intro entry member
  rw [spread_entries] at member
  obtain ⟨proofs, -, rfl⟩ := List.mem_map.mp member
  rfl

/-- **The entries**: for every `m`, the quantified premise passes on `2 ^ m` combinations to the freshness
condition ... -/
theorem entries_eq (m : ℕ) : entries 2 m = [2 ^ m] := by
  unfold entries
  rw [left, List.map_cons, List.map_nil, spread_entries, List.length_map, combinations_length]

/-- ... the interpreter outputs nothing at any bound ... -/
theorem steps_eq (k m : ℕ) : ScopedSearch.steps (numerals 2) spreading (k + 1) (members m) [] = [] := by
  rw [steps_eq_mirror, mirror, List.flatMap_eq_nil_iff]
  rintro ⟨_ | n, within⟩ -
  · show (Inputs.schematic.matchLeft spreads (members m)).flatMap (fun initial =>
      (portsAt (numerals 2) spreading [] (mirror (numerals 2) spreading [] k) (2 * k)
        (Inputs.schematic.start spreads) spreads.premises initial).filterMap _) = []
    rw [left, List.flatMap_singleton, passes]
    rfl
  · exact absurd within (by show ¬n + 1 < 1; omega)

/-- ... and the work at every positive bound is `7 * 2 ^ m - 4`: one matcher call; one lookup of the collection; the
bodies of the members (`members_work`); and one freshness check for each of the `2 ^ m` combinations. -/
theorem work_eq (k m : ℕ) : work (numerals 2) spreading [] (k + 1) (members m) + 4 = 7 * 2 ^ m := by
  have counted := combinations_length (members m) (mirror (numerals 2) spreading [] k) (2 * k) m
  have taken := members_work (members m) (mirror (numerals 2) spreading [] k) (work (numerals 2) spreading [] k)
    (2 * k) m
  have checked : portWork (numerals 2) spreading [] (mirror (numerals 2) spreading [] k)
      (work (numerals 2) spreading [] k) (2 * k) (Inputs.schematic.next (Inputs.schematic.start spreads))
      [("xs", members m)] (.freshness ⟨"xs", .fvar "xs"⟩) = 1 :=
    rfl
  have failed : portAt (numerals 2) spreading [] (mirror (numerals 2) spreading [] k) (2 * k)
      (Inputs.schematic.next (Inputs.schematic.start spreads)) [("xs", members m)]
      (.freshness ⟨"xs", .fvar "xs"⟩) = [] :=
    rfl
  rw [work]
  show 1 + ((Inputs.schematic.matchLeft spreads (members m)).map fun initial =>
      portsWork (numerals 2) spreading [] (mirror (numerals 2) spreading [] k) (work (numerals 2) spreading [] k)
          (2 * k) (Inputs.schematic.start spreads)
          [.forAll "xs" "x" (.relationQuery "known" [.fvar "y"]), .freshness ⟨"xs", .fvar "xs"⟩] initial +
        (portsAt (numerals 2) spreading [] (mirror (numerals 2) spreading [] k) (2 * k)
          (Inputs.schematic.start spreads)
          [.forAll "xs" "x" (.relationQuery "known" [.fvar "y"]), .freshness ⟨"xs", .fvar "xs"⟩]
          initial).length).sum + 0 + 4 = _
  rw [left]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, portsWork, portsAt]
  rw [spread_work, spread_entries]
  simp only [List.map_map, Function.comp_def, checked, failed, List.length_flatMap, List.map_nil, List.sum_nil,
    List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_zero, Nat.add_zero, Nat.mul_one, List.length_map]
  omega

/-- At six members, computed directly: 64 combinations ... -/
theorem entries_at_six : entries 2 6 = [64] := by
  decide +kernel

/-- ... no output ... -/
theorem steps_at_six : ScopedSearch.steps (numerals 2) spreading 1 (members 6) [] = [] := by
  rw [steps_eq_mirror]
  decide +kernel

/-- ... and 444 operations. -/
theorem work_at_six : work (numerals 2) spreading [] 1 (members 6) = 444 := by
  decide +kernel

end Combinations

/-! ## A quantified premise of a deterministic language

In `checking`, every member of a vector is checked by a freshness condition, which passes. The language is
deterministic, and the work at a positive bound grows with the members. -/

namespace Checks

open Combinations (members)

/-- `xs ⟶ Done` when the name `a` is fresh in every member of `xs`. -/
def checks : RewriteRule :=
  ⟨"Check", [], [.forAll "xs" "x" (.freshness ⟨"a", .fvar "x"⟩)], .fvar "xs", .apply "Done" [], none⟩

/-- The one-rule language of `checks`. -/
def checking : LanguageDef.Source := LanguageDef.Source.ofRows "Check" [] [] [] [checks]

/-- `checking` is deterministic ... -/
theorem checking_deterministic : deterministic checking = true := rfl

/-- ... and has a quantified premise. -/
theorem checking_quantified : unquantified checking = false := rfl

theorem left (p : Pattern) : Inputs.schematic.matchLeft checks p = [[("xs", p)]] := by
  change (moveBVars 0 0 p).toList.map (fun v => [("xs", v)]) = _
  rw [moveBVars_zero]
  rfl

theorem read (v : Pattern) :
    Guard.subject (some (Inputs.schematic.localSites (Inputs.schematic.start checks) "xs" "x"
      (.freshness ⟨"a", .fvar "x"⟩))) [("x", .apply "Z" []), ("xs", v)] (.fvar "x") = some (.apply "Z" []) :=
  rfl

theorem named (v : Pattern) :
    Guard.nameAt (some (Inputs.schematic.localSites (Inputs.schematic.start checks) "xs" "x"
      (.freshness ⟨"a", .fvar "x"⟩))) [("x", .apply "Z" []), ("xs", v)] "a" = some (.fvar "a") :=
  rfl

theorem apart : Guard.independent (.apply "Z" []) (.fvar "a") = true := by
  decide +kernel

/-- The check of a member passes. -/
theorem body_entries (v : Pattern) (recursive : Pattern → List (Witness × Pattern)) (rank : ℕ) :
    (portAt Engine.RelationEnv.empty checking [] recursive rank
      (Inputs.schematic.localSites (Inputs.schematic.start checks) "xs" "x" (.freshness ⟨"a", .fvar "x"⟩))
      [("x", .apply "Z" []), ("xs", v)] (.freshness ⟨"a", .fvar "x"⟩)).length = 1 := by
  simp only [portAt, List.length_map]
  unfold Guard.fresh
  simp only [read, named, apart, ite_true]
  rfl

theorem combinations_length (v : Pattern) (recursive : Pattern → List (Witness × Pattern)) (rank : ℕ) :
    ∀ n : ℕ, ((List.replicate n (Pattern.apply "Z" [])).foldr (fun element rest =>
      ((portAt Engine.RelationEnv.empty checking [] recursive rank
        (Inputs.schematic.localSites (Inputs.schematic.start checks) "xs" "x" (.freshness ⟨"a", .fvar "x"⟩))
        (bindParameter [("xs", v)] "x" element) (.freshness ⟨"a", .fvar "x"⟩)).map Prod.fst).flatMap
          fun proof => rest.map (proof :: ·)) [[]]).length = 1
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, List.foldr_cons, List.length_flatMap]
    simp only [List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [combinations_length v recursive rank n, Combinations.bound, body_entries]

/-- `n` members are checked once each. -/
theorem members_work (v : Pattern) (recursive : Pattern → List (Witness × Pattern)) (cost : Pattern → ℕ)
    (rank : ℕ) : ∀ n : ℕ,
    traverseWork ((List.replicate n (Pattern.apply "Z" [])).map fun element =>
      (portWork Engine.RelationEnv.empty checking [] recursive cost rank
          (Inputs.schematic.localSites (Inputs.schematic.start checks) "xs" "x" (.freshness ⟨"a", .fvar "x"⟩))
          (bindParameter [("xs", v)] "x" element) (.freshness ⟨"a", .fvar "x"⟩),
        (portAt Engine.RelationEnv.empty checking [] recursive rank
          (Inputs.schematic.localSites (Inputs.schematic.start checks) "xs" "x" (.freshness ⟨"a", .fvar "x"⟩))
          (bindParameter [("xs", v)] "x" element) (.freshness ⟨"a", .fvar "x"⟩)).length)) = n
  | 0 => rfl
  | n + 1 => by
    have below := members_work v recursive cost rank n
    rw [List.replicate_succ, List.map_cons, traverseWork, Combinations.bound, body_entries, below]
    simp only [portWork]
    omega

/-- **The term enters a deterministic language through a quantified premise**: at every positive bound the work on
a vector of `m` members is `m + 3`: one matcher call, one lookup of the collection, `m` freshness checks, and one
instantiation of the right side. -/
theorem work_eq (k m : ℕ) : work Engine.RelationEnv.empty checking [] (k + 1) (members m) = m + 3 := by
  have counted := combinations_length (members m) (mirror Engine.RelationEnv.empty checking [] k) (2 * k) m
  have taken := members_work (members m) (mirror Engine.RelationEnv.empty checking [] k)
    (work Engine.RelationEnv.empty checking [] k) (2 * k) m
  have quantified : portWork Engine.RelationEnv.empty checking [] (mirror Engine.RelationEnv.empty checking [] k)
      (work Engine.RelationEnv.empty checking [] k) (2 * k) (Inputs.schematic.start checks) [("xs", members m)]
      (.forAll "xs" "x" (.freshness ⟨"a", .fvar "x"⟩)) =
      1 + traverseWork ((List.replicate m (Pattern.apply "Z" [])).map fun element =>
        (portWork Engine.RelationEnv.empty checking [] (mirror Engine.RelationEnv.empty checking [] k)
            (work Engine.RelationEnv.empty checking [] k) (2 * k)
            (Inputs.schematic.localSites (Inputs.schematic.start checks) "xs" "x" (.freshness ⟨"a", .fvar "x"⟩))
            (bindParameter [("xs", members m)] "x" element) (.freshness ⟨"a", .fvar "x"⟩),
          (portAt Engine.RelationEnv.empty checking [] (mirror Engine.RelationEnv.empty checking [] k) (2 * k)
            (Inputs.schematic.localSites (Inputs.schematic.start checks) "xs" "x" (.freshness ⟨"a", .fvar "x"⟩))
            (bindParameter [("xs", members m)] "x" element) (.freshness ⟨"a", .fvar "x"⟩)).length)) :=
    rfl
  have entries : portAt Engine.RelationEnv.empty checking [] (mirror Engine.RelationEnv.empty checking [] k) (2 * k)
      (Inputs.schematic.start checks) [("xs", members m)] (.forAll "xs" "x" (.freshness ⟨"a", .fvar "x"⟩)) =
      ((List.replicate m (Pattern.apply "Z" [])).foldr (fun element rest =>
        ((portAt Engine.RelationEnv.empty checking [] (mirror Engine.RelationEnv.empty checking [] k) (2 * k)
          (Inputs.schematic.localSites (Inputs.schematic.start checks) "xs" "x" (.freshness ⟨"a", .fvar "x"⟩))
          (bindParameter [("xs", members m)] "x" element) (.freshness ⟨"a", .fvar "x"⟩)).map
            Prod.fst).flatMap fun proof => rest.map (proof :: ·)) [[]]).map
        fun proofs => (Witness.forAll proofs, [("xs", members m)]) :=
    rfl
  rw [work]
  show 1 + ((Inputs.schematic.matchLeft checks (members m)).map fun initial =>
      portsWork Engine.RelationEnv.empty checking [] (mirror Engine.RelationEnv.empty checking [] k)
          (work Engine.RelationEnv.empty checking [] k) (2 * k) (Inputs.schematic.start checks)
          [.forAll "xs" "x" (.freshness ⟨"a", .fvar "x"⟩)] initial +
        (portsAt Engine.RelationEnv.empty checking [] (mirror Engine.RelationEnv.empty checking [] k) (2 * k)
          (Inputs.schematic.start checks) [.forAll "xs" "x" (.freshness ⟨"a", .fvar "x"⟩)] initial).length).sum +
      0 = _
  rw [left]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, portsWork, portsAt]
  rw [quantified, entries]
  simp only [List.map_map, Function.comp_def, List.length_flatMap, List.length_cons, List.length_nil,
    List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_zero, Nat.add_zero]
  omega

/-- At six members, computed directly: nine operations. -/
theorem work_at_six : work Engine.RelationEnv.empty checking [] 1 (members 6) = 9 := by
  decide +kernel

end Checks

/-! ## The term enters once bags are allowed

A rule whose left side is a bag picks an element of the term, so the output grows with the term at every positive
bound, whatever the provider and the suggested values: `steps_length_le` needs `deterministic`. -/

namespace Bags

open FanOut (numeral numeral_injective)

/-- `{x, ...rest} ⟶ x`: pick an element of a bag. -/
def picks : RewriteRule :=
  ⟨"Pick", [], [], .collection .hashBag [.fvar "x"] (some "rest"), .fvar "x", none⟩

/-- The one-rule language of `picks`. -/
def picking := LanguageDef.Source.ofRows "Pick" [] [] [] [picks]

/-- The bindings of picking `e`, the element at position `i` of `elements`. -/
def pickOf (elements : List Pattern) (e : Pattern) (i : ℕ) : Match.Bindings :=
  [("rest", .collection .hashBag (elements.eraseIdx i) none), ("x", e)]

/-- The step picking an element of `elements`, given with its position. -/
def pickStep (elements : List Pattern) (item : Pattern × ℕ) : Witness × Pattern :=
  (.rule 0 (pickOf elements item.1 item.2) [], item.1)

theorem not_deterministic : deterministic picking = false := rfl

/-- The left side matches a bag once for each of its elements. -/
theorem matchLeft_bag (elements : List Pattern) :
    Inputs.schematic.matchLeft picks (.collection .hashBag elements none) =
      elements.zipIdx.map fun item => pickOf elements item.1 item.2 := by
  change matchBagReading Frame.agrees (Inputs.atBinding picks.left) [] 0 0 [.fvar "x"] (some "rest") .hashBag
    elements = _
  rw [matchBagReading, List.map_eq_flatMap]
  refine List.flatMap_congr fun item _ => ?_
  obtain ⟨e, i⟩ := item
  change ((moveBVars 0 0 e).map fun read => [("x", read)]).toList.flatMap (fun head =>
    (((moveBVars 0 0 (.collection .hashBag (elements.eraseIdx i) none)).map fun read =>
      [("rest", read)]).toList).filterMap fun tail => mergeBindingsWith Frame.agrees head tail) = _
  rw [moveBVars_zero, moveBVars_zero]
  rfl

theorem reduct (elements : List Pattern) (e : Pattern) (i : ℕ) :
    ruleReduct? picks (pickOf elements e i) .schematic = some e :=
  moveBVars_zero e

/-- **The interpreter's output for `picking` from a bag at every positive bound**: one step to each element, with
any provider and any suggested values. -/
theorem steps_bag (E : Engine.RelationEnv) (hints : List Pattern) (k : ℕ) (elements : List Pattern) :
    ScopedSearch.steps E picking (k + 1) (.collection .hashBag elements none) hints =
      elements.zipIdx.map (pickStep elements) := by
  rw [steps_eq_mirror, mirror_succ_items (fun _ : Unit => E) (fun _ => picking) (fun _ => hints) () k _]
  have rules : List.range ((fun _ : Unit => picking) ()).rewrites.length = [0] := rfl
  rw [startOf, rules, List.flatMap_singleton]
  change ((Inputs.schematic.matchLeft picks (.collection .hashBag elements none)).map _).flatMap _ = _
  rw [matchLeft_bag, List.map_map, List.flatMap_map, List.map_eq_flatMap]
  refine List.flatMap_congr fun item _ => ?_
  change (ruleReduct? picks (pickOf elements item.1 item.2) .schematic).toList.map _ = _
  rw [reduct]
  rfl

/-- **No bound without the size of the term.** For the one-rule language `picking`, which has no premise, every
provider, every list of suggested values, every positive bound and every proposed number, a bag of numerals has
more steps than that number, pairwise distinct. -/
theorem term_enters (E : Engine.RelationEnv) (hints : List Pattern) (k bound : ℕ) :
    ∃ source : Pattern, (ScopedSearch.steps E picking (k + 1) source hints).Nodup ∧
      bound < (ScopedSearch.steps E picking (k + 1) source hints).length := by
  let elements := (List.range (bound + 1)).map numeral
  refine ⟨.collection .hashBag elements none, ?_, ?_⟩
  · rw [steps_bag]
    apply List.Nodup.of_map Prod.snd
    rw [List.map_map]
    change (elements.zipIdx.map Prod.fst).Nodup
    rw [List.zipIdx_map_fst]
    exact List.nodup_range.map fun _ _ same => numeral_injective same
  · rw [steps_bag, List.length_map, List.length_zipIdx, List.length_map, List.length_range]
    exact Nat.lt_succ_self _

end Bags

/-! ## What the interpreter outputs and does, within a budget

`FanOut` and `Bags` show that a bound on the output must read the provider's answers and the size of the term. Here
both enter. A `Budget` gives the number and the size of the suggested values and, as functions of the size of a
request, the number of tuples the provider answers and the size of their fields. Every value the interpreter handles
is then bounded level by level: matching binds values no larger than what it reads (`matchPatternReading_small`), a
pattern of `n` nodes instantiated at values of at most `B` nodes has fewer than `(B + 2) ^ n` nodes
(`applyBindingsMoved?_size`), a request is such an instance, the fields of its tuples are bounded by its size, and a
quantified premise ranges over the members of a bound collection. The number of entries follows the matcher bound
`nodeCount term ^ nodeCount pattern` (`matchPatternReading_length_le`).

A rule with a binding declaration also moves values through its declared passages (`Passage.act` on `Passage.apply`):
recovery renames bound variables (`recoverValue?_size`), and instantiation replaces each by an argument
(`instantiateValue?_size`), so a passage multiplies the size of a value by at most the size of the largest argument.
The arguments a declaration writes have at most `ruleWidth` nodes; an operand evaluated from bindings of values of at
most `B` nodes has fewer than `(B + 2) ^ n` nodes for `n` written nodes (`expression_size`). So a value sent through
a frame grows at most by the factor `(B + 2) ^ w` (`sending_act_le`), a value read back at most by `w + 1`
(`backward_act_le`), a left side read through its declaration binds values of at most `w + 1` times the term
(`leftValue_within`), and a reduct, read by the capture convention, computed by `Frame.finish` or instantiated by
`DeclaredInstantiation.declaredReduct?`, has fewer than `(widen w B + 2) ^ n` nodes (`ruleReduct?_size`).

`mirror_within_budget` bounds, at every bound `k`, the number of outputs and the size of their reducts by functions of
the size of the term (`Budget.levelBounds`), for every language, and `steps_length_le_budget` states it for the
interpreter. `work_within_budget` bounds the operations counted by `work` in the same way (`Budget.workBounds`). -/

section Sizes

open CoreReduction (nodeCount nodeCountList)

/-! ### Moving and substituting -/

mutual
/-- **Shifting bound variables keeps the size.** -/
theorem nodeCount_liftBVars : ∀ (cutoff shift : ℕ) (pattern : Pattern),
    nodeCount (Substitution.liftBVars cutoff shift pattern) = nodeCount pattern
  | cutoff, shift, .bvar index => by simp only [Substitution.liftBVars]; split <;> rfl
  | _, _, .fvar _ => rfl
  | cutoff, shift, .apply _ arguments => by
    simp only [Substitution.liftBVars, nodeCount, nodeCountList_liftBVarsList cutoff shift arguments]
  | _, _, .lambda _ body => by simp only [Substitution.liftBVars, nodeCount, nodeCount_liftBVars _ _ body]
  | _, _, .multiLambda _ _ body => by simp only [Substitution.liftBVars, nodeCount, nodeCount_liftBVars _ _ body]
  | _, _, .subst body replacement => by
    simp only [Substitution.liftBVars, nodeCount, nodeCount_liftBVars _ _ body, nodeCount_liftBVars _ _ replacement]
  | cutoff, shift, .collection _ elements _ => by
    simp only [Substitution.liftBVars, nodeCount, nodeCountList_liftBVarsList cutoff shift elements]

theorem nodeCountList_liftBVarsList : ∀ (cutoff shift : ℕ) (patterns : List Pattern),
    nodeCountList (Substitution.liftBVarsList cutoff shift patterns) = nodeCountList patterns
  | _, _, [] => rfl
  | cutoff, shift, pattern :: patterns => by
    simp only [Substitution.liftBVarsList, nodeCountList, nodeCount_liftBVars cutoff shift pattern,
      nodeCountList_liftBVarsList cutoff shift patterns]
end

mutual
/-- **Lowering bound variables keeps the size.** -/
theorem nodeCount_lowerBVars? : ∀ (cutoff shift : ℕ) (pattern : Pattern) {lowered : Pattern},
    Substitution.lowerBVars? cutoff shift pattern = some lowered → nodeCount lowered = nodeCount pattern
  | cutoff, shift, .bvar index, lowered, h => by
    simp only [Substitution.lowerBVars?] at h
    split at h
    · cases h; rfl
    · split at h
      · cases h
      · cases h; rfl
  | _, _, .fvar _, lowered, h => by simp only [Substitution.lowerBVars?, Option.some.injEq] at h; subst h; rfl
  | cutoff, shift, .apply _ arguments, lowered, h => by
    simp only [Substitution.lowerBVars?, Option.map_eq_some_iff] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    simp only [nodeCount, nodeCountList_lowerBVarsList? cutoff shift arguments hinner]
  | _, _, .lambda _ body, lowered, h => by
    simp only [Substitution.lowerBVars?, Option.map_eq_some_iff] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    simp only [nodeCount, nodeCount_lowerBVars? _ _ body hinner]
  | _, _, .multiLambda _ _ body, lowered, h => by
    simp only [Substitution.lowerBVars?, Option.map_eq_some_iff] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    simp only [nodeCount, nodeCount_lowerBVars? _ _ body hinner]
  | _, _, .subst body replacement, lowered, h => by
    simp only [Substitution.lowerBVars?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨body', hbody, replacement', hreplacement, rfl⟩ := h
    simp only [nodeCount, nodeCount_lowerBVars? _ _ body hbody, nodeCount_lowerBVars? _ _ replacement hreplacement]
  | cutoff, shift, .collection _ elements _, lowered, h => by
    simp only [Substitution.lowerBVars?, Option.map_eq_some_iff] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    simp only [nodeCount, nodeCountList_lowerBVarsList? cutoff shift elements hinner]

theorem nodeCountList_lowerBVarsList? : ∀ (cutoff shift : ℕ) (patterns : List Pattern) {lowered : List Pattern},
    Substitution.lowerBVarsList? cutoff shift patterns = some lowered → nodeCountList lowered = nodeCountList patterns
  | _, _, [], lowered, h => by simp only [Substitution.lowerBVarsList?, Option.some.injEq] at h; subst h; rfl
  | cutoff, shift, pattern :: patterns, lowered, h => by
    simp only [Substitution.lowerBVarsList?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨first, hfirst, rest, hrest, rfl⟩ := h
    simp only [nodeCountList, nodeCount_lowerBVars? cutoff shift pattern hfirst,
      nodeCountList_lowerBVarsList? cutoff shift patterns hrest]
end

/-- **Moving a value across binders keeps its size.** -/
theorem nodeCount_moveBVars {capture use : ℕ} {value moved : Pattern} (h : moveBVars capture use value = some moved) :
    nodeCount moved = nodeCount value := by
  unfold moveBVars at h
  split at h
  · cases h; exact nodeCount_liftBVars _ _ _
  · exact nodeCount_lowerBVars? _ _ _ h

theorem nodeCountList_mapM {act : Pattern → Option Pattern}
    (keeps : ∀ {value result : Pattern}, act value = some result → nodeCount result = nodeCount value) :
    ∀ {values moved : List Pattern}, values.mapM act = some moved → nodeCountList moved = nodeCountList values
  | [], moved, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | value :: values, moved, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨first, hfirst, rest, hrest, rfl⟩ := h
    simp only [nodeCountList, keeps hfirst, nodeCountList_mapM keeps hrest]

mutual
/-- **Eliminating a bound level multiplies sizes at most**: each occurrence of the level becomes a copy of the
replacement. -/
theorem nodeCount_instantiateBVarAt : ∀ (depth : ℕ) (replacement body : Pattern),
    nodeCount (Substitution.instantiateBVarAt depth replacement body) ≤ nodeCount body * nodeCount replacement
  | depth, replacement, .bvar index => by
    have := one_le_nodeCount replacement
    rw [Substitution.instantiateBVarAt]
    split
    · simp only [nodeCount, Nat.one_mul]; exact this
    · split
      · rw [nodeCount_liftBVars]; simp [nodeCount]
      · simp only [nodeCount, Nat.one_mul]; exact this
  | depth, replacement, .fvar _ => by
    rw [Substitution.instantiateBVarAt]
    simp only [nodeCount, Nat.one_mul]; exact one_le_nodeCount replacement
  | depth, replacement, .apply _ arguments => by
    rw [Substitution.instantiateBVarAt]
    simp only [nodeCount]
    have := nodeCountList_instantiateBVarAt depth replacement arguments
    have := one_le_nodeCount replacement
    nlinarith
  | depth, replacement, .lambda _ body => by
    rw [Substitution.instantiateBVarAt]
    simp only [nodeCount]
    have := nodeCount_instantiateBVarAt (depth + 1) replacement body
    have := one_le_nodeCount replacement
    nlinarith
  | depth, replacement, .multiLambda arity _ body => by
    rw [Substitution.instantiateBVarAt]
    simp only [nodeCount]
    have := nodeCount_instantiateBVarAt (depth + arity) replacement body
    have := one_le_nodeCount replacement
    nlinarith
  | depth, replacement, .subst body nested => by
    rw [Substitution.instantiateBVarAt]
    simp only [nodeCount]
    have := nodeCount_instantiateBVarAt (depth + 1) replacement body
    have := nodeCount_instantiateBVarAt depth replacement nested
    have := one_le_nodeCount replacement
    nlinarith
  | depth, replacement, .collection _ elements _ => by
    rw [Substitution.instantiateBVarAt]
    simp only [nodeCount]
    have := nodeCountList_instantiateBVarAt depth replacement elements
    have := one_le_nodeCount replacement
    nlinarith

theorem nodeCountList_instantiateBVarAt : ∀ (depth : ℕ) (replacement : Pattern) (patterns : List Pattern),
    nodeCountList (patterns.map (Substitution.instantiateBVarAt depth replacement)) ≤
      nodeCountList patterns * nodeCount replacement
  | _, _, [] => by simp [nodeCountList]
  | depth, replacement, pattern :: patterns => by
    simp only [List.map_cons, nodeCountList]
    have := nodeCount_instantiateBVarAt depth replacement pattern
    have := nodeCountList_instantiateBVarAt depth replacement patterns
    nlinarith
end

/-! ### Values of bindings -/

/-- **Bindings of values with at most `B` nodes.** -/
def Small (B : ℕ) (bindings : Bindings) : Prop := ∀ entry ∈ bindings, nodeCount entry.2 ≤ B

theorem Small.mono {B C : ℕ} {bindings : Bindings} (small : Small B bindings) (le : B ≤ C) : Small C bindings :=
  fun entry member => (small entry member).trans le

theorem Small.find {B : ℕ} {bindings : Bindings} (small : Small B bindings) {test : String × Pattern → Bool}
    {entry : String × Pattern} (found : bindings.find? test = some entry) : nodeCount entry.2 ≤ B :=
  small entry (List.mem_of_find?_eq_some found)

theorem Small.lookup {B : ℕ} {bindings : Bindings} (small : Small B bindings) {name : String} {value : Pattern}
    (found : bindings.lookup name = some value) : nodeCount value ≤ B := by
  simp only [Bindings.lookup, Option.map_eq_some_iff] at found
  obtain ⟨entry, inside, rfl⟩ := found
  exact small.find inside

theorem small_nil (B : ℕ) : Small B [] := fun _ member => by cases member

theorem nodeCountList_append (first second : List Pattern) :
    nodeCountList (first ++ second) = nodeCountList first + nodeCountList second := by
  simp

theorem nodeCountList_le_of_sublist {first second : List Pattern} (sub : first.Sublist second) :
    nodeCountList first ≤ nodeCountList second := by
  simpa using (sub.map nodeCount).sum_le_sum fun _ _ => Nat.zero_le _

/-- Two sizes below `a` and `b` add below the product. -/
theorem add_succ_le_mul {x y a b : ℕ} (first : x + 1 ≤ a) (second : y + 1 ≤ b) : x + y + 1 ≤ a * b := by
  nlinarith

/-- Two sizes below `a` and `b` multiply below the product. -/
theorem mul_succ_le_mul {x y a b : ℕ} (first : x + 1 ≤ a) (second : y + 1 ≤ b) : x * y + 1 ≤ a * b :=
  calc x * y + 1 ≤ (x + 1) * (y + 1) := by nlinarith
    _ ≤ a * b := Nat.mul_le_mul first second

/-- A collection rest splices in the elements of its binding, fewer nodes than the binding has. -/
theorem restSpliceMoved?_size {lhs : Pattern} {bindings : Bindings} {B depth : ℕ} {kind : CollType}
    (small : Small B bindings) {rest : Option String} {spliced : List Pattern × Option String}
    (h : restSpliceMoved? lhs bindings depth kind rest = some spliced) : nodeCountList spliced.1 ≤ B := by
  unfold restSpliceMoved? at h
  split at h
  · cases h; simp [nodeCountList]
  · split at h
    · rename_i found
      have bound := small.find found
      simp only [nodeCount] at bound
      split at h
      · split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨moved, hmoved, rfl⟩ := h
          rw [nodeCountList_mapM nodeCount_moveBVars hmoved]; omega
        · cases h; simp only; omega
      · cases h; simp [nodeCountList]
    · cases h; simp [nodeCountList]

mutual
/-- **Instantiation by the capture convention, sized**: with bindings of values of at most `B` nodes, the instance of a
pattern of `n` nodes has fewer than `(B + 2) ^ n` nodes. Substitutions multiply, and a collection rest adds the
values of its binding. -/
theorem applyBindingsMoved?_size {lhs : Pattern} {bindings : Bindings} {B : ℕ} (small : Small B bindings) :
    ∀ (depth : ℕ) (pattern : Pattern) {result : Pattern},
      applyBindingsMoved? lhs bindings depth pattern = some result → nodeCount result + 1 ≤ (B + 2) ^ nodeCount pattern
  | depth, .fvar name, result, h => by
    simp only [applyBindingsMoved?] at h
    simp only [nodeCount, pow_one]
    split at h
    · rename_i entry found
      have bound := small.find found
      dsimp only at bound
      split at h
      · rw [nodeCount_moveBVars h]; omega
      · cases h; omega
    · cases h; simp [nodeCount]
  | depth, .bvar index, result, h => by
    simp only [applyBindingsMoved?, Option.some.injEq] at h
    subst h
    simp [nodeCount]
  | depth, .apply _ arguments, result, h => by
    simp only [applyBindingsMoved?, Option.map_eq_some_iff] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    have := applyBindingsMovedList?_size small depth arguments hinner
    simp only [nodeCount, pow_succ]
    nlinarith
  | depth, .lambda _ body, result, h => by
    simp only [applyBindingsMoved?, Option.map_eq_some_iff] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    have := applyBindingsMoved?_size small (depth + 1) body hinner
    simp only [nodeCount, pow_succ]
    nlinarith
  | depth, .multiLambda arity _ body, result, h => by
    simp only [applyBindingsMoved?, Option.map_eq_some_iff] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    have := applyBindingsMoved?_size small (depth + arity) body hinner
    simp only [nodeCount, pow_succ]
    nlinarith
  | depth, .subst body replacement, result, h => by
    simp only [applyBindingsMoved?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨value, hvalue, hole, hhole, rfl⟩ := h
    have first := applyBindingsMoved?_size small depth replacement hvalue
    have second := applyBindingsMoved?_size small (depth + 1) body hhole
    have grown := nodeCount_instantiateBVarAt 0 value hole
    have both := mul_succ_le_mul second first
    have spread : 1 ≤ B + 2 := by omega
    simp only [nodeCount, pow_succ, pow_add]
    unfold Substitution.instantiateBVar
    calc _ ≤ nodeCount hole * nodeCount value + 1 := Nat.add_le_add_right grown 1
      _ ≤ (B + 2) ^ nodeCount body * (B + 2) ^ nodeCount replacement := both
      _ ≤ _ := Nat.le_mul_of_pos_right _ spread
  | depth, .collection kind elements rest, result, h => by
    simp only [applyBindingsMoved?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨fields, hfields, spliced, hspliced, rfl⟩ := h
    have first := applyBindingsMovedList?_size small depth elements hfields
    have second := restSpliceMoved?_size small hspliced
    simp only [nodeCount, pow_succ, nodeCountList_append]
    have := Nat.one_le_pow (nodeCountList elements) (B + 2) (by omega)
    nlinarith

theorem applyBindingsMovedList?_size {lhs : Pattern} {bindings : Bindings} {B : ℕ} (small : Small B bindings) :
    ∀ (depth : ℕ) (patterns : List Pattern) {results : List Pattern},
      applyBindingsMovedList? lhs bindings depth patterns = some results →
        nodeCountList results + 1 ≤ (B + 2) ^ nodeCountList patterns
  | _, [], results, h => by
    simp only [applyBindingsMovedList?, Option.some.injEq] at h
    subst h; simp [nodeCountList]
  | depth, pattern :: patterns, results, h => by
    simp only [applyBindingsMovedList?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨first, hfirst, rest, hrest, rfl⟩ := h
    simp only [nodeCountList, pow_add]
    exact add_succ_le_mul (applyBindingsMoved?_size small depth pattern hfirst)
      (applyBindingsMovedList?_size small depth patterns hrest)
end

/-! ### Merging and matching keep the values they meet -/

theorem Small.mergeWith {B : ℕ} (equivalent : Pattern → Pattern → Bool) :
    ∀ {first second merged : Bindings}, Small B first → Small B second →
      mergeBindingsWith equivalent first second = some merged → Small B merged
  | first, [], merged, small, _, h => by
    simp only [mergeBindingsWith, List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact small
  | first, (name, value) :: rest, merged, small, small', h => by
    have head : nodeCount value ≤ B := small' (name, value) List.mem_cons_self
    have tail : Small B rest := fun entry member => small' entry (List.mem_cons_of_mem _ member)
    simp only [mergeBindingsWith, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨step, hstep, h⟩ := h
    have smallStep : Small B step := by
      split at hstep
      · cases hstep
        intro entry member
        rcases List.mem_cons.mp member with same | inner
        · subst same; exact head
        · exact small entry inner
      · split at hstep
        · cases hstep; exact small
        · cases hstep
    exact Small.mergeWith equivalent smallStep tail h

theorem Small.merge {B : ℕ} {first second merged : Bindings} (small : Small B first) (small' : Small B second)
    (h : mergeBindings first second = some merged) : Small B merged :=
  small.mergeWith (· == ·) small' h

/-- **A reading within `C` and `K`**: each value it reads has at most `C` nodes or `K` times the nodes of the value it
is given. -/
def ReadsWithin (C K : ℕ) (reading : OccurrenceReading) : Prop :=
  ∀ name path depth value result, reading name path depth value = some result →
    nodeCount result ≤ max C (nodeCount value * K)

theorem ReadsWithin.mono {C K C' K' : ℕ} {reading : OccurrenceReading} (read : ReadsWithin C K reading) (le : C ≤ C')
    (le' : K ≤ K') : ReadsWithin C' K' reading := fun name path depth value result h =>
  (read name path depth value result h).trans (max_le_max le (Nat.mul_le_mul_left _ le'))

section Matching

variable (equivalent : Pattern → Pattern → Bool) (reading : OccurrenceReading) {C K : ℕ}

theorem readBinding_small (read : ReadsWithin C K reading) {name : String} {path : List ℕ} {depth : ℕ}
    {value : Pattern} {T : ℕ} (small : nodeCount value ≤ T) :
    ∀ b ∈ readBinding reading name path depth value, Small (max C (T * K)) b := by
  intro b member
  simp only [readBinding] at member
  cases found : reading name path depth value with
  | none => simp [found] at member
  | some result =>
    simp only [found, Option.map_some, Option.toList_some, List.mem_singleton] at member
    subst member
    intro entry inside
    simp only [List.mem_singleton] at inside
    subst inside
    exact (read _ _ _ _ _ found).trans (max_le_max le_rfl (Nat.mul_le_mul_right K small))

mutual
/-- **Matching keeps the values it meets**: through a reading within `C` and `K`, every value bound has at most `C`
nodes or `K` times the size of the term. -/
theorem matchPatternReading_small (read : ReadsWithin C K reading) :
    ∀ (path : List ℕ) (depth : ℕ) (pattern term : Pattern),
      ∀ b ∈ matchPatternReading equivalent reading path depth pattern term, Small (max C (nodeCount term * K)) b
  | path, depth, .fvar name, term => readBinding_small reading read le_rfl
  | path, depth, .bvar left, term => by
    intro b member
    cases term with
    | bvar right =>
      simp only [matchPatternReading] at member
      split at member
      · simp only [List.mem_singleton] at member; subst member; exact small_nil _
      · cases member
    | _ => simp [matchPatternReading] at member
  | path, depth, .apply label arguments, term => by
    intro b member
    cases term with
    | apply label' arguments' =>
      simp only [matchPatternReading] at member
      split at member
      · exact matchArgsReading_small read path depth 0 arguments arguments'
          (fun t inside => (nodeCount_le_of_mem inside).trans (by simp only [nodeCount]; omega)) b member
      · cases member
    | _ => simp [matchPatternReading] at member
  | path, depth, .lambda _ body, term => by
    intro b member
    cases term with
    | lambda _ body' =>
      simp only [matchPatternReading] at member
      exact (matchPatternReading_small read _ _ body body' b member).mono
        (max_le_max le_rfl (Nat.mul_le_mul_right K (by simp [nodeCount])))
    | _ => simp [matchPatternReading] at member
  | path, depth, .multiLambda arity _ body, term => by
    intro b member
    cases term with
    | multiLambda arity' _ body' =>
      simp only [matchPatternReading] at member
      split at member
      · exact (matchPatternReading_small read _ _ body body' b member).mono
          (max_le_max le_rfl (Nat.mul_le_mul_right K (by simp [nodeCount])))
      · cases member
    | _ => simp [matchPatternReading] at member
  | path, depth, .subst body replacement, term => by
    intro b member
    cases term with
    | subst body' replacement' =>
      simp only [matchPatternReading, List.mem_flatMap, List.mem_filterMap] at member
      obtain ⟨first, hfirst, second, hsecond, merged⟩ := member
      have s1 : Small (max C (nodeCount (.subst body' replacement') * K)) first :=
        (matchPatternReading_small read _ _ body body' first hfirst).mono
          (max_le_max le_rfl (Nat.mul_le_mul_right K (by simp only [nodeCount]; omega)))
      have s2 : Small (max C (nodeCount (.subst body' replacement') * K)) second :=
        (matchPatternReading_small read _ _ replacement replacement' second hsecond).mono
          (max_le_max le_rfl (Nat.mul_le_mul_right K (by simp only [nodeCount]; omega)))
      exact s1.mergeWith equivalent s2 merged
    | _ => simp [matchPatternReading] at member
  | path, depth, .collection kind elements rest, term => by
    intro b member
    cases term with
    | collection kind' elements' rest' =>
      have whole : nodeCountList elements' + 1 = nodeCount (.collection kind' elements' rest') := by
        simp [nodeCount]
      simp only [matchPatternReading] at member
      split at member
      · split at member
        · cases rest with
          | none =>
            exact matchArgsReading_small read path depth 0 elements elements'
              (fun t inside => (nodeCount_le_of_mem inside).trans (by omega)) b member
          | some name =>
            simp only [List.mem_filterMap, Option.bind_eq_some_iff] at member
            obtain ⟨first, hfirst, result, hresult, merged⟩ := member
            have s1 := matchArgsReading_small read path depth 0 elements (elements'.take elements.length)
              (T := nodeCount (.collection kind' elements' rest'))
              (fun t inside => (nodeCount_le_of_mem inside).trans
                ((nodeCountList_le_of_sublist (List.take_sublist _ _)).trans (by omega))) first hfirst
            have s2 : Small (max C (nodeCount (.collection kind' elements' rest') * K)) [(name, result)] := by
              intro entry inside
              simp only [List.mem_singleton] at inside
              subst inside
              refine (read _ _ _ _ _ hresult).trans (max_le_max le_rfl (Nat.mul_le_mul_right K ?_))
              have := nodeCountList_le_of_sublist (List.drop_sublist elements.length elements')
              simp only [nodeCount]; omega
            exact s1.mergeWith equivalent s2 merged
        · exact matchBagReading_small read path depth 0 elements rest kind elements' (by omega) b member
      · cases member
    | _ => simp [matchPatternReading] at member

theorem matchArgsReading_small (read : ReadsWithin C K reading) :
    ∀ (path : List ℕ) (depth index : ℕ) (patterns terms : List Pattern) {T : ℕ},
      (∀ t ∈ terms, nodeCount t ≤ T) →
        ∀ b ∈ matchArgsReading equivalent reading path depth index patterns terms, Small (max C (T * K)) b
  | _, _, _, [], [], _, _ => by
    intro b member
    simp only [matchArgsReading, List.mem_singleton] at member
    subst member; exact small_nil _
  | _, _, _, [], _ :: _, _, _ => by intro b member; simp [matchArgsReading] at member
  | _, _, _, _ :: _, [], _, _ => by intro b member; simp [matchArgsReading] at member
  | path, depth, index, pattern :: patterns, term :: terms, T, small => by
    intro b member
    simp only [matchArgsReading, List.mem_flatMap, List.mem_filterMap] at member
    obtain ⟨first, hfirst, second, hsecond, merged⟩ := member
    have s1 := (matchPatternReading_small read _ _ pattern term first hfirst).mono
      (max_le_max le_rfl (Nat.mul_le_mul_right K (small term List.mem_cons_self)))
    have s2 := matchArgsReading_small read path depth (index + 1) patterns terms
      (fun t inside => small t (List.mem_cons_of_mem _ inside)) second hsecond
    exact s1.mergeWith equivalent s2 merged

theorem matchBagReading_small (read : ReadsWithin C K reading) :
    ∀ (path : List ℕ) (depth index : ℕ) (patterns : List Pattern) (rest : Option String) (kind : CollType)
      (terms : List Pattern) {T : ℕ}, nodeCountList terms + 1 ≤ T →
        ∀ b ∈ matchBagReading equivalent reading path depth index patterns rest kind terms, Small (max C (T * K)) b
  | path, depth, index, [], rest, kind, terms, T, small => by
    intro b member
    cases rest with
    | none =>
      simp only [matchBagReading] at member
      split at member
      · simp only [List.mem_singleton] at member; subst member; exact small_nil _
      · cases member
    | some name =>
      simp only [matchBagReading] at member
      exact readBinding_small reading read (by simp only [nodeCount]; omega) b member
  | path, depth, index, pattern :: patterns, rest, kind, terms, T, small => by
    intro b member
    simp only [matchBagReading, List.mem_flatMap, List.mem_filterMap] at member
    obtain ⟨⟨element, selected⟩, inZip, first, hfirst, second, hsecond, merged⟩ := member
    obtain ⟨-, -, same⟩ := List.mem_zipIdx inZip
    have inTerms : element ∈ terms := by rw [same]; exact List.getElem_mem _
    have s1 : Small (max C (T * K)) first := (matchPatternReading_small read _ _ pattern element first hfirst).mono
      (max_le_max le_rfl (Nat.mul_le_mul_right K ((nodeCount_le_of_mem inTerms).trans (by omega))))
    have s2 := matchBagReading_small read path depth (index + 1) patterns rest kind (terms.eraseIdx selected)
      ((Nat.add_le_add_right (nodeCountList_le_of_sublist (List.eraseIdx_sublist terms selected)) 1).trans small)
      second hsecond
    exact s1.mergeWith equivalent s2 merged
end

end Matching

/-! ### Declared passages multiply sizes at most

A binding declaration moves a value by recovering its body from the arguments of one occurrence and instantiating it at
the arguments of another (`Passage.act` on `Passage.apply`). Recovery renames bound variables, so the body has at most
the nodes of the value (`recoverValue?_size`); instantiation replaces each bound variable by an argument, so the result
has at most the nodes of the body times those of the largest argument (`instantiateValue?_size`). The arguments a
declaration writes have at most `argumentWidth` nodes, and an operand evaluated from bindings of values of at most `B`
nodes has fewer than `(B + 2) ^ n` nodes for `n` written nodes (`expression_size`). -/

theorem nodeCount_lift_le {σ : ContextSubstitution.Assignment} {M : ℕ} (positive : 1 ≤ M)
    (images : ∀ i, nodeCount (σ i) ≤ M) (arity : ℕ) : ∀ i, nodeCount (ContextSubstitution.lift arity σ i) ≤ M := by
  intro i
  unfold ContextSubstitution.lift
  split
  · simpa [nodeCount] using positive
  · rw [nodeCount_liftBVars]; exact images _

mutual
/-- **Substitution multiplies sizes at most**: each bound variable becomes an image of at most `M` nodes. -/
theorem nodeCount_substitute_le {M : ℕ} (positive : 1 ≤ M) : ∀ (σ : ContextSubstitution.Assignment),
    (∀ i, nodeCount (σ i) ≤ M) → ∀ p, nodeCount (ContextSubstitution.substitute σ p) ≤ nodeCount p * M
  | σ, images, .bvar i => by
    simp only [ContextSubstitution.substitute, nodeCount, Nat.one_mul]; exact images i
  | σ, images, .fvar _ => by
    simp only [ContextSubstitution.substitute, nodeCount, Nat.one_mul]; exact positive
  | σ, images, .apply _ arguments => by
    simp only [ContextSubstitution.substitute, nodeCount]
    have := nodeCountList_substitute_le positive σ images arguments
    nlinarith
  | σ, images, .lambda _ body => by
    simp only [ContextSubstitution.substitute, nodeCount]
    have := nodeCount_substitute_le positive _ (nodeCount_lift_le positive images 1) body
    nlinarith
  | σ, images, .multiLambda arity _ body => by
    simp only [ContextSubstitution.substitute, nodeCount]
    have := nodeCount_substitute_le positive _ (nodeCount_lift_le positive images arity) body
    nlinarith
  | σ, images, .subst body replacement => by
    simp only [ContextSubstitution.substitute, nodeCount]
    have := nodeCount_substitute_le positive _ (nodeCount_lift_le positive images 1) body
    have := nodeCount_substitute_le positive σ images replacement
    nlinarith
  | σ, images, .collection _ elements _ => by
    simp only [ContextSubstitution.substitute, nodeCount]
    have := nodeCountList_substitute_le positive σ images elements
    nlinarith

theorem nodeCountList_substitute_le {M : ℕ} (positive : 1 ≤ M) : ∀ (σ : ContextSubstitution.Assignment),
    (∀ i, nodeCount (σ i) ≤ M) → ∀ ps,
      nodeCountList (ContextSubstitution.substituteList σ ps) ≤ nodeCountList ps * M
  | _, _, [] => by simp [ContextSubstitution.substituteList, nodeCountList]
  | σ, images, p :: ps => by
    simp only [ContextSubstitution.substituteList, nodeCountList]
    have := nodeCount_substitute_le positive σ images p
    have := nodeCountList_substitute_le positive σ images ps
    nlinarith
end

/-- **Instantiating a contextual value** at arguments of at most `M` nodes gives at most the nodes of its body times
`M`. -/
theorem instantiateValue?_size {value : RuleBinding.ContextualValue} {ambient depth : ℕ} {arguments : List Pattern}
    {result : Pattern} (h : RuleBinding.instantiateValue? value ambient depth arguments = some result) {M : ℕ}
    (positive : 1 ≤ M) (each : ∀ a ∈ arguments, nodeCount a ≤ M) : nodeCount result ≤ nodeCount value.body * M := by
  unfold RuleBinding.instantiateValue? at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  dsimp only at h
  split at h <;> cases h
  refine nodeCount_substitute_le positive _ (fun i => ?_) _
  unfold RuleBinding.occurrenceAssignment
  split
  · rw [List.getD_eq_getElem?_getD]
    cases found : arguments[i]? with
    | none => simpa [nodeCount] using positive
    | some a => simpa using each a (List.mem_of_getElem? found)
  · simpa [nodeCount] using positive

/-- **Recovering a contextual value** renames bound variables, so its body has at most the nodes of the value. -/
theorem recoverValue?_size {dependencies : List TypeExpr} {ambient depth : ℕ} {arguments : List Pattern}
    {target : Pattern} {value : RuleBinding.ContextualValue}
    (h : RuleBinding.recoverValue? dependencies ambient depth arguments target = some value) :
    nodeCount value.body ≤ nodeCount target := by
  unfold RuleBinding.recoverValue? at h
  split at h <;> try cases h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨indices, -, h⟩
  split at h <;> try cases h
  split at h <;> cases h
  have := nodeCount_substitute_le (M := 1) le_rfl
    (RuleBinding.recoveryAssignment depth dependencies.length ambient indices) (fun i => by
      unfold RuleBinding.recoveryAssignment
      split
      · split <;> simp [nodeCount]
      · simp [nodeCount]) target
  simpa using this

/-- **A declared passage** recovers a body from the value and instantiates it at its arguments. -/
theorem act_apply_size {ds : List TypeExpr} {d : ℕ} {xs : List Pattern} {e : ℕ} {ys : List Pattern} {outer : ℕ}
    {t r : Pattern} (h : (Passage.apply ds d xs e ys outer).act t = some r) {M : ℕ} (positive : 1 ≤ M)
    (each : ∀ y ∈ ys, nodeCount y ≤ M) : nodeCount r ≤ nodeCount t * M := by
  obtain ⟨v, read, output⟩ := Option.bind_eq_some_iff.mp h
  exact (instantiateValue?_size output positive each).trans (Nat.mul_le_mul_right _ (recoverValue?_size read))

/-- **Any passage supplied with arguments of at most `M` nodes** gives at most the nodes of the value times `M`. -/
theorem supply_act_size {args : List Pattern} {M : ℕ} (positive : 1 ≤ M) (each : ∀ a ∈ args, nodeCount a ≤ M) :
    ∀ (P : Passage) {t r : Pattern}, (P.supply args).act t = some r → nodeCount r ≤ nodeCount t * M
  | .keep, t, r, h => by
    simp only [Passage.supply] at h
    split at h
    · simp only [Passage.act, Option.some.injEq] at h; subst h; exact Nat.le_mul_of_pos_right _ positive
    · simp [Passage.act] at h
  | .move s u, t, r, h => by
    simp only [Passage.supply] at h
    split at h
    · simp only [Passage.act] at h; rw [nodeCount_moveBVars h]; exact Nat.le_mul_of_pos_right _ positive
    · simp [Passage.act] at h
  | .apply ds d xs e ys outer, t, r, h => by
    simp only [Passage.supply] at h
    exact act_apply_size h positive each
  | .blocked, t, r, h => by
    simp only [Passage.supply] at h
    split at h <;> simp [Passage.act] at h

/-- The most nodes of an argument a binding declaration writes at an occurrence. -/
def argumentWidth (spec : RuleBindingSpec) : ℕ :=
  (spec.occurrences.map fun occurrence => (occurrence.arguments.map nodeCount).foldr max 0).foldr max 0

/-- The arguments a declaration gives an occurrence are among those it writes. -/
theorem arguments?_width {rule : RewriteRule} {spec : RuleBindingSpec} {name : String} {site : RulePatternSite}
    {path : List ℕ} {arguments : List Pattern} (h : RuleBinding.arguments? rule spec name site path = some arguments) :
    ∀ a ∈ arguments, nodeCount a ≤ argumentWidth spec := by
  intro a inside
  unfold RuleBinding.arguments? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨dependencies, _, _, _, chosen⟩ := h
  split at chosen
  · split at chosen
    · cases chosen; cases inside
    · cases chosen
  · rename_i occurrence selected
    split at chosen
    · cases chosen
      have member : occurrence ∈ spec.occurrences.filter
          (fun candidate => candidate.name == name && candidate.site == site && candidate.path == path) := by
        rw [selected]
        exact List.mem_singleton_self occurrence
      have inSpec := (List.mem_filter.mp member).1
      exact (EngineCoded.le_foldr_max _ _ (List.mem_map.mpr ⟨a, inside, rfl⟩)).trans
        (EngineCoded.le_foldr_max _ _ (List.mem_map.mpr ⟨occurrence, inSpec, rfl⟩))
    · cases chosen
  · cases chosen

/-- The arguments at a binding occurrence: those the declaration writes, or bound variables. -/
theorem bindingArguments?_width {rule : RewriteRule} {spec : RuleBindingSpec} {capture : ℕ} {name : String}
    {arguments : List Pattern} (h : DeclaredInstantiation.bindingArguments? rule spec capture name = some arguments) :
    ∀ a ∈ arguments, nodeCount a ≤ argumentWidth spec + 1 := by
  unfold DeclaredInstantiation.bindingArguments? at h
  split at h
  · intro a inside; exact (arguments?_width h a inside).trans (Nat.le_succ _)
  · cases h
    intro a inside
    simp only [CaptureBindingSpec.captureSpine, List.mem_map] at inside
    obtain ⟨i, -, rfl⟩ := inside
    simp [nodeCount]

/-- The arguments an address gives a binding site. -/
theorem binding?_width {a : Address} {name : String} {d : ℕ} {result : List TypeExpr × ℕ × List Pattern}
    (h : a.binding? name d = some result) : ∀ p ∈ result.2.2, nodeCount p ≤ argumentWidth a.spec + 1 := by
  unfold Address.binding? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨domains, -, h⟩ := h
  split at h
  · obtain ⟨arguments, found, eq⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at eq
    subst eq
    exact bindingArguments?_width found
  · cases h
    intro p inside
    simp only [CaptureBindingSpec.captureSpine, List.mem_map] at inside
    obtain ⟨i, -, rfl⟩ := inside
    simp [nodeCount]

/-- **A call of a value** at arguments of at most `M` nodes, from bindings of values of at most `B` nodes. -/
theorem call_size {f : Frame} {bs : Bindings} {B : ℕ} (small : Small B bs) {d : ℕ} {x : String}
    {args : List Pattern} {r : Pattern} (h : f.call bs d x args = some r) {M : ℕ} (positive : 1 ≤ M)
    (each : ∀ a ∈ args, nodeCount a ≤ M) : nodeCount r ≤ B * M := by
  unfold Frame.call at h
  obtain ⟨value, found, act⟩ := Option.bind_eq_some_iff.mp h
  exact (supply_act_size positive each _ act).trans (Nat.mul_le_mul_right _ (small.lookup found))

theorem closedElements_size {kind : CollType} {p : Pattern} {xs : List Pattern}
    (h : closedElements kind p = some xs) : nodeCountList xs ≤ nodeCount p := by
  cases p <;> try cases h
  rename_i actual values rest
  cases rest with
  | some _ => cases h
  | none =>
    rw [closedElements] at h
    split at h
    · cases h; simp [nodeCount]
    · cases h

mutual
/-- **An operand, evaluated**, from bindings of values of at most `B` nodes, has fewer than `(B + 2) ^ n` nodes for an
operand of `n` nodes. -/
theorem expression_size {f : Frame} {bs : Bindings} {B : ℕ} (small : Small B bs) :
    ∀ (d : ℕ) (p : Pattern) {r : Pattern}, f.expression bs d p = some r → nodeCount r + 1 ≤ (B + 2) ^ nodeCount p
  | d, .fvar x, r, h => by
    simp only [Frame.expression] at h
    have := call_size small h le_rfl (fun _ inside => by cases inside)
    simp only [nodeCount, pow_one]; omega
  | d, .bvar i, r, h => by
    simp only [Frame.expression, Option.some.injEq] at h; subst h; simp [nodeCount]
  | d, .apply c args, r, h => by
    rw [Frame.expression.eq_def] at h
    dsimp only at h
    have ordinary : ∀ {r : Pattern}, (f.expressions bs d args).map (.apply c) = some r →
        nodeCount r + 1 ≤ (B + 2) ^ nodeCount (.apply c args) := by
      intro r h
      obtain ⟨inner, hinner, rfl⟩ := Option.map_eq_some_iff.mp h
      have := expressions_size small d args hinner
      simp only [nodeCount, pow_succ]
      nlinarith
    split at h
    · rename_i x xs
      split at h
      · obtain ⟨actual, hactual, called⟩ := Option.bind_eq_some_iff.mp h
        have sizes := expressions_size small d xs hactual
        have spread : 1 ≤ (B + 2) ^ nodeCountList xs := Nat.one_le_pow _ _ (by omega)
        have each : ∀ a ∈ actual, nodeCount a ≤ (B + 2) ^ nodeCountList xs := fun a inside => by
          have := nodeCount_le_of_mem inside
          omega
        have result := call_size small called spread each
        simp only [nodeCount, nodeCountList, pow_succ, pow_add]
        nlinarith
      · exact ordinary h
    · exact ordinary h
  | d, .lambda n t, r, h => by
    simp only [Frame.expression, Option.map_eq_some_iff] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    have := expression_size small (d + 1) t hinner
    simp only [nodeCount, pow_succ]
    nlinarith
  | d, .multiLambda k ns t, r, h => by
    simp only [Frame.expression, Option.map_eq_some_iff] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    have := expression_size small (d + k) t hinner
    simp only [nodeCount, pow_succ]
    nlinarith
  | d, .subst t u, r, h => by
    simp only [Frame.expression, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨body, hbody, value, hvalue, rfl⟩ := h
    have first := expression_size small (d + 1) t hbody
    have second := expression_size small d u hvalue
    have grown := nodeCount_instantiateBVarAt 0 value body
    have both := mul_succ_le_mul first second
    have spread : 1 ≤ B + 2 := by omega
    simp only [nodeCount, pow_succ, pow_add]
    unfold Substitution.instantiateBVar
    calc _ ≤ nodeCount body * nodeCount value + 1 := Nat.add_le_add_right grown 1
      _ ≤ (B + 2) ^ nodeCount t * (B + 2) ^ nodeCount u := both
      _ ≤ _ := Nat.le_mul_of_pos_right _ spread
  | d, .collection k xs rest, r, h => by
    simp only [Frame.expression, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨fields, hfields, suffix, hsuffix, rfl⟩ := h
    have first := expressions_size small d xs hfields
    have second : nodeCountList suffix ≤ B := by
      unfold Frame.splice at hsuffix
      split at hsuffix
      · cases hsuffix; simp [nodeCountList]
      · obtain ⟨called, hcalled, chosen⟩ := Option.bind_eq_some_iff.mp hsuffix
        have bound := call_size small hcalled le_rfl (fun _ inside => by cases inside)
        exact (closedElements_size chosen).trans (by simpa using bound)
    simp only [nodeCount, pow_succ, nodeCountList_append]
    have := Nat.one_le_pow (nodeCountList xs) (B + 2) (by omega)
    nlinarith

theorem expressions_size {f : Frame} {bs : Bindings} {B : ℕ} (small : Small B bs) :
    ∀ (d : ℕ) (ps : List Pattern) {rs : List Pattern}, f.expressions bs d ps = some rs →
      nodeCountList rs + 1 ≤ (B + 2) ^ nodeCountList ps
  | _, [], rs, h => by
    simp only [Frame.expressions, Option.some.injEq] at h
    subst h; simp [nodeCountList]
  | d, p :: ps, rs, h => by
    simp only [Frame.expressions, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨first, hfirst, rest, hrest, rfl⟩ := h
    simp only [nodeCountList, pow_add]
    exact add_succ_le_mul (expression_size small d p hfirst) (expressions_size small d ps hrest)
end

/-- **Evaluated operands of at most `A` nodes each** have fewer than `(B + 2) ^ A` nodes each. -/
theorem expressions_each {f : Frame} {bs : Bindings} {B : ℕ} (small : Small B bs) {A : ℕ} :
    ∀ (d : ℕ) (ps : List Pattern) {rs : List Pattern}, f.expressions bs d ps = some rs →
      (∀ p ∈ ps, nodeCount p ≤ A) → ∀ r ∈ rs, nodeCount r + 1 ≤ (B + 2) ^ A
  | _, [], rs, h, _ => by
    simp only [Frame.expressions, Option.some.injEq] at h
    subst h; intro r inside; cases inside
  | d, p :: ps, rs, h, narrow => by
    simp only [Frame.expressions, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨first, hfirst, rest, hrest, rfl⟩ := h
    intro r inside
    rcases List.mem_cons.mp inside with same | later
    · subst same
      exact (expression_size small d p hfirst).trans
        (Nat.pow_le_pow_right (by omega) (narrow p List.mem_cons_self))
    · exact expressions_each small d ps hrest (fun q member => narrow q (List.mem_cons_of_mem _ member)) r later

/-- **A passage whose operands are evaluated**, from bindings of values of at most `B` nodes, with operands of at most
`A` nodes, gives at most the nodes of the value times `(B + 2) ^ A`. -/
theorem resolveUse_act_size {f : Frame} {bs : Bindings} {B : ℕ} (small : Small B bs) {A : ℕ} :
    ∀ (P : Passage), (∀ {ds d xs e operands outer}, P = .apply ds d xs e operands outer →
        ∀ o ∈ operands, nodeCount o ≤ A) →
      ∀ {t r : Pattern}, (f.resolveUse bs P).act t = some r → nodeCount r ≤ nodeCount t * (B + 2) ^ A
  | .keep, _, t, r, h => by
    simp only [Frame.resolveUse, Passage.act, Option.some.injEq] at h
    subst h; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
  | .move s u, _, t, r, h => by
    simp only [Frame.resolveUse, Passage.act] at h
    rw [nodeCount_moveBVars h]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
  | .apply ds d xs e operands outer, narrow, t, r, h => by
    simp only [Frame.resolveUse] at h
    split at h
    · rename_i actual evaluated
      refine act_apply_size h (Nat.one_le_pow _ _ (by omega)) fun y inside => ?_
      have := expressions_each small e operands evaluated (narrow rfl) y inside
      omega
    · simp [Passage.act] at h
  | .blocked, _, t, r, h => by
    simp [Frame.resolveUse, Passage.act] at h

/-- The most nodes of an argument the declaration of a rule writes, and zero for a rule without one. -/
def ruleWidth (rule : RewriteRule) : ℕ :=
  match rule.bindings with
  | none => 0
  | some spec => argumentWidth spec

theorem ruleWidth_of_none {rule : RewriteRule} (undeclared : rule.bindings = none) : ruleWidth rule = 0 := by
  simp [ruleWidth, undeclared]

theorem ruleWidth_of_some {rule : RewriteRule} {spec : RuleBindingSpec} (declared : rule.bindings = some spec) :
    ruleWidth rule = argumentWidth spec := by
  simp [ruleWidth, declared]

/-- **A frame whose declaration writes arguments of at most `w` nodes**; a frame without an address writes none. -/
def ArgumentsWithin (w : ℕ) (f : Frame) : Prop := ∀ a, f.address = some a → argumentWidth a.spec ≤ w

theorem ArgumentsWithin.next {w : ℕ} {f : Frame} (narrow : ArgumentsWithin w f) :
    ArgumentsWithin w (Inputs.schematic.next f) := by
  intro a found
  simp only [Inputs.next, Option.map_eq_some_iff] at found
  obtain ⟨outer, inside, rfl⟩ := found
  exact narrow outer inside

theorem ArgumentsWithin.localSites {w : ℕ} {f : Frame} (narrow : ArgumentsWithin w f) (collection parameter : String)
    (body : Premise) : ArgumentsWithin w (Inputs.schematic.localSites f collection parameter body) := by
  intro a found
  simp only [Inputs.localSites, Option.map_eq_some_iff] at found
  obtain ⟨outer, inside, rfl⟩ := found
  exact narrow outer inside

/-- The first frame of a rule reads its declaration. -/
theorem start_within (rule : RewriteRule) : ArgumentsWithin (ruleWidth rule) (Inputs.schematic.start rule) := by
  intro a found
  change Address.start rule = some a at found
  unfold Address.start at found
  cases declared : rule.bindings with
  | none => simp [declared] at found
  | some spec =>
    rw [ruleWidth_of_some declared]
    simp only [declared] at found
    split at found
    · cases found
    · split at found
      · cases found; exact le_rfl
      · cases found

theorem outputFrame_within (rule : RewriteRule) (spec : RuleBindingSpec) :
    ArgumentsWithin (argumentWidth spec) (outputFrame rule spec) := by
  intro a found
  simp only [outputFrame, Option.some.injEq] at found
  subst found
  exact le_rfl

/-- **The values a frame sends** from bindings of values of at most `B` nodes, through a declaration that writes
arguments of at most `w` nodes, have at most `widen w B` nodes. -/
def widen (w B : ℕ) : ℕ := B * (B + 2) ^ w

theorem succ_le_pow (w B : ℕ) : w + 1 ≤ (B + 2) ^ w := by
  induction w with
  | zero => simp
  | succ w ih => rw [pow_succ]; nlinarith

theorem le_widen (w B : ℕ) : B ≤ widen w B := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))

theorem widen_mono (w : ℕ) {B C : ℕ} (le : B ≤ C) : widen w B ≤ widen w C :=
  Nat.mul_le_mul le (Nat.pow_le_pow_left (by omega) _)

theorem nodeCountList_mapM_le {act : Pattern → Option Pattern} {K : ℕ}
    (scales : ∀ {value result : Pattern}, act value = some result → nodeCount result ≤ nodeCount value * K) :
    ∀ {values moved : List Pattern}, values.mapM act = some moved → nodeCountList moved ≤ nodeCountList values * K
  | [], moved, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp [nodeCountList]
  | value :: values, moved, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨first, hfirst, rest, hrest, rfl⟩ := h
    simp only [nodeCountList, Nat.add_mul]
    exact Nat.add_le_add (scales hfirst) (nodeCountList_mapM_le scales hrest)

theorem contribution_le {act : Pattern → Option Pattern} {K : ℕ}
    (scales : ∀ {value result : Pattern}, act value = some result → nodeCount result ≤ nodeCount value * K)
    {k : CollType} {name : String} {v : Pattern} {more : List Pattern × Option String}
    (h : restContribution k name act v = some more) :
    nodeCountList more.1 ≤ nodeCount v * K := by
  cases v with
  | bvar i =>
    rw [restContribution, Option.some.injEq] at h
    subst more
    cases got : act (.bvar i) with
    | none => exact Nat.zero_le _
    | some p =>
      rw [Option.bind_some]
      cases members : closedElements k p with
      | none => exact Nat.zero_le _
      | some xs => exact (closedElements_size members).trans (scales got)
  | collection actual xs tail =>
    cases tail with
    | some => cases h; exact Nat.zero_le _
    | none =>
      rw [restContribution] at h
      split at h
      · obtain ⟨ys, moved, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (nodeCountList_mapM_le scales moved).trans
          (Nat.mul_le_mul_right _ (by simp [nodeCount]))
      · cases h; exact Nat.zero_le _
  | _ => cases h; exact Nat.zero_le _

/-! ### Frames move values within their declaration's arguments -/

section Frames

variable {f : Frame} {w : ℕ} (narrow : ArgumentsWithin w f)
include narrow

/-- The operands a frame evaluates on the way to a premise are arguments its declaration writes. -/
theorem forward_operands (port : ℕ) (name : String) (path : List ℕ) (depth : ℕ) {ds : List TypeExpr} {d : ℕ}
    {xs : List Pattern} {e : ℕ} {operands : List Pattern} {outer : ℕ}
    (h : f.forward port name path depth = .apply ds d xs e operands outer) : ∀ o ∈ operands, nodeCount o ≤ w := by
  unfold Frame.forward atUse at h
  cases address : f.address with
  | none =>
    simp only [address, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> cases h
  | some a =>
    simp only [address, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · split at h <;> cases h
    · cases hb : a.binding? name ((captureDepth name 0 f.sites).getD 0) with
      | none => simp [hb] at h
      | some found =>
        cases ha : RuleBinding.arguments? a.rule a.spec name (.premise a.index a.nested port) path with
        | none => simp [hb, ha] at h
        | some args =>
          obtain ⟨domains, d', params⟩ := found
          simp only [hb, ha, Passage.apply.injEq] at h
          obtain ⟨-, -, -, -, rfl, -⟩ := h
          intro o inside
          exact (arguments?_width ha o inside).trans (narrow a address)

/-- **A value sent through a frame** grows at most by the factor `(B + 2) ^ w`. -/
theorem sending_act_le {bs : Bindings} {B : ℕ} (small : Small B bs) (port : ℕ) (name : String) (path : List ℕ)
    (depth : ℕ) {value result : Pattern} (h : (f.sending bs port name path depth).act value = some result) :
    nodeCount result ≤ nodeCount value * (B + 2) ^ w :=
  resolveUse_act_size small (f.forward port name path depth)
    (fun same => forward_operands narrow port name path depth same) h

/-- **A value read back through a frame** grows at most by the factor `w + 1`. -/
theorem backward_act_le (port : ℕ) (name : String) (path : List ℕ) (depth : ℕ) {value result : Pattern}
    (h : (f.backward port name path depth).act value = some result) : nodeCount result ≤ nodeCount value * (w + 1) := by
  have keeps : nodeCount result = nodeCount value → nodeCount result ≤ nodeCount value * (w + 1) := fun same =>
    same ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  unfold Frame.backward atUse at h
  cases address : f.address with
  | none =>
    simp only [address, ↓reduceIte, Passage.act] at h
    exact keeps (nodeCount_moveBVars h)
  | some a =>
    simp only [address, ↓reduceIte] at h
    split at h
    · simp only [Passage.act] at h; exact keeps (nodeCount_moveBVars h)
    · cases hb : a.binding? name ((captureDepth name 0 f.sites).getD 0) with
      | none => simp [hb, Passage.act] at h
      | some found =>
        cases ha : RuleBinding.arguments? a.rule a.spec name (.premise a.index a.nested port) path with
        | none => simp [hb, ha, Passage.act] at h
        | some args =>
          obtain ⟨domains, d', params⟩ := found
          simp only [hb, ha] at h
          refine act_apply_size h (Nat.succ_pos w) fun y inside => ?_
          exact (binding?_width hb y inside).trans (Nat.add_le_add_right (narrow a address) 1)

theorem rest_le {port : ℕ} {bs : Bindings} {B : ℕ} (small : Small B bs) {kind : CollType} {path : List ℕ}
    {depth : ℕ} {tail : Option String} {more : List Pattern × Option String}
    (h : Frame.rest f port bs kind path depth tail = some more) : nodeCountList more.1 ≤ widen w B := by
  unfold Frame.rest at h
  split at h
  · cases h; simp [nodeCountList]
  · split at h
    · rename_i found
      exact (contribution_le (sending_act_le narrow small port _ path depth) h).trans
        (Nat.mul_le_mul_right _ (small.find found))
    · cases h; simp [nodeCountList]

omit narrow in
mutual
/-- **Instantiation in a frame, sized**: as `applyBindingsMoved?_size`, at values of at most `widen w B` nodes. -/
theorem instantiate_size (narrow : ArgumentsWithin w f) {port : ℕ} {bs : Bindings} {B : ℕ} (small : Small B bs) :
    ∀ (path : List ℕ) (depth : ℕ) (pattern : Pattern) {result : Pattern},
      Frame.instantiate f port bs path depth pattern = some result →
        nodeCount result + 1 ≤ (widen w B + 2) ^ nodeCount pattern
  | path, depth, .fvar name, result, h => by
    simp only [Frame.instantiate] at h
    simp only [nodeCount, pow_one]
    split at h
    · rename_i entry found
      have bound := small.find found
      dsimp only at bound
      have := (sending_act_le narrow small port name path depth h).trans (Nat.mul_le_mul_right ((B + 2) ^ w) bound)
      unfold widen; omega
    · cases h; simp [nodeCount]
  | _, _, .bvar _, result, h => by
    simp only [Frame.instantiate, Option.some.injEq] at h
    subst h; simp [nodeCount]
  | path, depth, .apply _ arguments, result, h => by
    simp only [Frame.instantiate, Option.map_eq_some_iff] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    have := arguments_size narrow small path depth 0 arguments hinner
    simp only [nodeCount, pow_succ]
    nlinarith
  | path, depth, .lambda _ body, result, h => by
    simp only [Frame.instantiate, Option.map_eq_some_iff] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    have := instantiate_size narrow small (path ++ [0]) (depth + 1) body hinner
    simp only [nodeCount, pow_succ]
    nlinarith
  | path, depth, .multiLambda arity _ body, result, h => by
    simp only [Frame.instantiate, Option.map_eq_some_iff] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    have := instantiate_size narrow small (path ++ [0]) (depth + arity) body hinner
    simp only [nodeCount, pow_succ]
    nlinarith
  | path, depth, .subst body replacement, result, h => by
    simp only [Frame.instantiate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨value, hvalue, hole, hhole, rfl⟩ := h
    have first := instantiate_size narrow small (path ++ [1]) depth replacement hvalue
    have second := instantiate_size narrow small (path ++ [0]) (depth + 1) body hhole
    have grown := nodeCount_instantiateBVarAt 0 value hole
    have both := mul_succ_le_mul second first
    have spread : 1 ≤ widen w B + 2 := by omega
    simp only [nodeCount, pow_succ, pow_add]
    unfold Substitution.instantiateBVar
    calc _ ≤ nodeCount hole * nodeCount value + 1 := Nat.add_le_add_right grown 1
      _ ≤ (widen w B + 2) ^ nodeCount body * (widen w B + 2) ^ nodeCount replacement := both
      _ ≤ _ := Nat.le_mul_of_pos_right _ spread
  | path, depth, .collection kind elements tail, result, h => by
    simp only [Frame.instantiate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨fields, hfields, more, hmore, rfl⟩ := h
    have first := arguments_size narrow small path depth 0 elements hfields
    have second := rest_le narrow small hmore
    simp only [nodeCount, pow_succ, nodeCountList_append]
    have := Nat.one_le_pow (nodeCountList elements) (widen w B + 2) (by omega)
    nlinarith

theorem arguments_size (narrow : ArgumentsWithin w f) {port : ℕ} {bs : Bindings} {B : ℕ} (small : Small B bs) :
    ∀ (path : List ℕ) (depth index : ℕ) (patterns : List Pattern) {results : List Pattern},
      Frame.arguments f port bs path depth index patterns = some results →
        nodeCountList results + 1 ≤ (widen w B + 2) ^ nodeCountList patterns
  | _, _, _, [], results, h => by
    simp only [Frame.arguments, Option.some.injEq] at h
    subst h; simp [nodeCountList]
  | path, depth, index, pattern :: patterns, results, h => by
    simp only [Frame.arguments, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨first, hfirst, rest, hrest, rfl⟩ := h
    simp only [nodeCountList, pow_add]
    exact add_succ_le_mul (instantiate_size narrow small _ _ pattern hfirst)
      (arguments_size narrow small path depth _ patterns hrest)
end

/-- **A request has fewer than `(widen w B + 2) ^ n` nodes** for arguments of `n` nodes and bindings of values of at
most `B` nodes. -/
theorem offer_size {bs : Bindings} {B : ℕ} (small : Small B bs) :
    ∀ (index : ℕ) (arguments : List Pattern) {request : List Pattern}, f.offer bs index arguments = some request →
      nodeCountList request + 1 ≤ (widen w B + 2) ^ nodeCountList arguments
  | _, [], request, h => by
    simp only [Frame.offer, Option.some.injEq] at h
    subst h; simp [nodeCountList]
  | index, argument :: arguments, request, h => by
    simp only [Frame.offer, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨first, hfirst, rest, hrest, rfl⟩ := h
    simp only [nodeCountList, pow_add]
    exact add_succ_le_mul (instantiate_size narrow small _ _ argument hfirst) (offer_size small _ arguments hrest)

theorem compareAt_size {bs : Bindings} {B : ℕ} (small : Small B bs) (port : ℕ) :
    ReadsWithin B (w + 1) (f.compareAt bs port) := by
  intro name path depth actual result h
  simp only [Frame.compareAt] at h
  split at h
  · rename_i held found
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨expected, -, h⟩ := h
    split at h
    · cases h; exact (small.lookup found).trans (le_max_left _ _)
    · cases h
  · exact (backward_act_le narrow port name path depth h).trans (le_max_right _ _)

theorem receive_small {bs : Bindings} {B : ℕ} (small : Small B bs) (port : ℕ) (argument value : Pattern) :
    ∀ b ∈ f.receive bs port argument value, Small (max B (nodeCount value * (w + 1))) b := by
  intro b member
  unfold Frame.receive at member
  split at member
  · split at member
    · split at member
      · simp only [List.mem_singleton] at member; subst member; exact small_nil _
      · cases member
    · unfold Frame.readback at member
      exact (matchPatternReading_small (· == ·) _ (C := 0) (K := w + 1) (fun name path depth v r h =>
          (backward_act_le narrow _ _ _ _ h).trans (le_max_right _ _)) [] f.depth _ value b member).mono
        (max_le_max (Nat.zero_le _) le_rfl)
  · exact matchPatternReading_small Frame.agrees _ (compareAt_size narrow small port) [] f.depth argument value b member

/-- **Reading the fields of a tuple keeps the values it meets**, up to the factor `w + 1`. -/
theorem readFields_small {F : ℕ} : ∀ (arguments values : List Pattern) (seed : Bindings) (port : ℕ) {B : ℕ},
    Small B seed → (∀ v ∈ values, nodeCount v ≤ F) →
      ∀ b ∈ f.readFields seed port arguments values, Small (max B (F * (w + 1))) b
  | [], [], seed, port, B, small, fields => by
    intro b member
    simp only [Frame.readFields, List.mem_singleton] at member
    subst member; exact small_nil _
  | [], _ :: _, seed, port, B, small, fields => by
    intro b member; simp [Frame.readFields] at member
  | _ :: _, [], seed, port, B, small, fields => by
    intro b member; simp [Frame.readFields] at member
  | argument :: arguments, value :: values, seed, port, B, small, fields => by
    intro b member
    simp only [Frame.readFields, List.mem_flatMap] at member
    obtain ⟨first, hfirst, member⟩ := member
    have s1 : Small (max B (F * (w + 1))) first := (receive_small narrow small port argument value first hfirst).mono
      (max_le_max le_rfl (Nat.mul_le_mul_right _ (fields value List.mem_cons_self)))
    split at member
    · cases member
    · rename_i current merged
      have sc : Small (max B (F * (w + 1))) current := (small.mono (le_max_left _ _)).merge s1 merged
      simp only [List.mem_filterMap] at member
      obtain ⟨later, hlater, merged'⟩ := member
      have s2 := readFields_small arguments values current (port + 1) sc
        (fun v inside => fields v (List.mem_cons_of_mem _ inside)) later hlater
      exact s1.merge (s2.mono (max_le le_rfl (le_max_right _ _))) merged'

/-- The operands a frame evaluates for a produced occurrence are arguments its declaration writes. -/
theorem production_operands (x : String) (path : List ℕ) (d : ℕ) {ds : List TypeExpr} {d' : ℕ}
    {xs : List Pattern} {e : ℕ} {operands : List Pattern} {outer : ℕ}
    (h : f.production x path d = .apply ds d' xs e operands outer) : ∀ o ∈ operands, nodeCount o ≤ w := by
  unfold Frame.production at h
  cases address : f.address with
  | none => simp [address] at h
  | some a =>
    simp only [address] at h
    split at h
    · unfold Frame.parameter at h
      simp only [address] at h
      split at h
      · split at h <;> cases h
      · split at h
        · simp only [Passage.apply.injEq] at h
          obtain ⟨-, -, -, -, rfl, -⟩ := h
          intro o inside; cases inside
        · split at h <;> cases h
    · cases hb : a.binding? x ((captureDepth x 0 f.sites).getD 0) with
      | none => simp [hb] at h
      | some found =>
        cases ha : RuleBinding.arguments? a.rule a.spec x .right path with
        | none => simp [hb, ha] at h
        | some args =>
          obtain ⟨domains, origin, spine⟩ := found
          simp only [hb, ha, Passage.apply.injEq] at h
          obtain ⟨-, -, -, -, rfl, -⟩ := h
          intro o inside
          exact (arguments?_width ha o inside).trans (narrow a address)

/-- **A produced occurrence** has at most `widen w B` nodes. -/
theorem conclusion_size {bs : Bindings} {B : ℕ} (small : Small B bs) {x : String} {path : List ℕ} {d : ℕ}
    {r : Pattern} (h : f.conclusion bs x path d = some r) : nodeCount r ≤ widen w B := by
  unfold Frame.conclusion at h
  obtain ⟨value, found, act⟩ := Option.bind_eq_some_iff.mp h
  exact (resolveUse_act_size small _ (fun same => production_operands narrow x path d same) act).trans
    (Nat.mul_le_mul_right _ (small.lookup found))

theorem finishRest_size {bs : Bindings} {B : ℕ} (small : Small B bs) {path : List ℕ} {d : ℕ} {kind : CollType}
    {rest : Option String} {values : List Pattern} (h : f.finishRest bs path d kind rest = some values) :
    nodeCountList values ≤ widen w B := by
  unfold Frame.finishRest at h
  split at h
  · cases h; simp [nodeCountList]
  · obtain ⟨called, hcalled, chosen⟩ := Option.bind_eq_some_iff.mp h
    have bound := conclusion_size narrow small hcalled
    exact (closedElements_size chosen).trans bound

omit narrow in
mutual
/-- **A computed reduct, sized**: the right side finished at bindings of values of at most `B` nodes. -/
theorem finish_size (narrow : ArgumentsWithin w f) {bs : Bindings} {B : ℕ} (small : Small B bs) :
    ∀ (path : List ℕ) (d : ℕ) (pattern : Pattern) {result : Pattern},
      f.finish bs path d pattern = some result → nodeCount result + 1 ≤ (widen w B + 2) ^ nodeCount pattern
  | path, d, .fvar x, result, h => by
    simp only [Frame.finish] at h
    have := conclusion_size narrow small h
    simp only [nodeCount, pow_one]; omega
  | _, _, .bvar _, result, h => by
    simp only [Frame.finish, Option.some.injEq] at h
    subst h; simp [nodeCount]
  | path, d, .apply _ arguments, result, h => by
    simp only [Frame.finish, Option.map_eq_some_iff] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    have := finished_size narrow small path d 0 arguments hinner
    simp only [nodeCount, pow_succ]
    nlinarith
  | path, d, .lambda _ body, result, h => by
    simp only [Frame.finish, Option.map_eq_some_iff] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    have := finish_size narrow small (path ++ [0]) (d + 1) body hinner
    simp only [nodeCount, pow_succ]
    nlinarith
  | path, d, .multiLambda arity _ body, result, h => by
    simp only [Frame.finish, Option.map_eq_some_iff] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    have := finish_size narrow small (path ++ [0]) (d + arity) body hinner
    simp only [nodeCount, pow_succ]
    nlinarith
  | path, d, .subst body replacement, result, h => by
    simp only [Frame.finish, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨value, hvalue, hole, hhole, rfl⟩ := h
    have first := finish_size narrow small (path ++ [1]) d replacement hvalue
    have second := finish_size narrow small (path ++ [0]) (d + 1) body hhole
    have grown := nodeCount_instantiateBVarAt 0 value hole
    have both := mul_succ_le_mul second first
    have spread : 1 ≤ widen w B + 2 := by omega
    simp only [nodeCount, pow_succ, pow_add]
    unfold Substitution.instantiateBVar
    calc _ ≤ nodeCount hole * nodeCount value + 1 := Nat.add_le_add_right grown 1
      _ ≤ (widen w B + 2) ^ nodeCount body * (widen w B + 2) ^ nodeCount replacement := both
      _ ≤ _ := Nat.le_mul_of_pos_right _ spread
  | path, d, .collection kind elements rest, result, h => by
    simp only [Frame.finish, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨fields, hfields, more, hmore, rfl⟩ := h
    have first := finished_size narrow small path d 0 elements hfields
    have second := finishRest_size narrow small hmore
    simp only [nodeCount, pow_succ, nodeCountList_append]
    have := Nat.one_le_pow (nodeCountList elements) (widen w B + 2) (by omega)
    nlinarith

theorem finished_size (narrow : ArgumentsWithin w f) {bs : Bindings} {B : ℕ} (small : Small B bs) :
    ∀ (path : List ℕ) (d i : ℕ) (patterns : List Pattern) {results : List Pattern},
      f.finished bs path d i patterns = some results →
        nodeCountList results + 1 ≤ (widen w B + 2) ^ nodeCountList patterns
  | _, _, _, [], results, h => by
    simp only [Frame.finished, Option.some.injEq] at h
    subst h; simp [nodeCountList]
  | path, d, i, pattern :: patterns, results, h => by
    simp only [Frame.finished, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨first, hfirst, rest, hrest, rfl⟩ := h
    simp only [nodeCountList, pow_add]
    exact add_succ_le_mul (finish_size narrow small _ _ pattern hfirst)
      (finished_size narrow small path d _ patterns hrest)
end

end Frames

/-! ### The reading of a left side and the reduct of a rule -/

theorem atBinding_size (sites : Pattern) : ReadsWithin 0 1 (Inputs.atBinding sites) := by
  intro name path depth value result h
  simp only [Inputs.atBinding] at h
  rw [nodeCount_moveBVars h, Nat.mul_one]
  exact le_max_right _ _

/-- **A left side read through its declaration** binds values of at most `ruleWidth + 1` times the nodes of what it
meets: recovery renames bound variables, and instantiation at the binding occurrence replaces each by an argument. -/
theorem leftValue_within (rule : RewriteRule) :
    ReadsWithin 0 (ruleWidth rule + 1) (Inputs.schematic.leftValue rule) := by
  have moved := (atBinding_size rule.left).mono le_rfl (Nat.le_add_left 1 (ruleWidth rule))
  intro name path depth value result h
  unfold Inputs.leftValue at h
  cases declared : rule.bindings with
  | none =>
    simp only [declared] at h
    exact moved name path depth value result h
  | some spec =>
    simp only [declared] at h
    by_cases implicit : RuleBinding.implicitCapture rule spec name = true
    · simp only [implicit, ↓reduceIte] at h
      exact moved name path depth value result h
    · simp only [implicit, Bool.false_eq_true, ↓reduceIte, ruleReading, declared, declaredReading,
        Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨dependencies, -, arguments, -, contextual, recovered, binding, bound, instantiated⟩ := h
      have grown := instantiateValue?_size instantiated (M := ruleWidth rule + 1) (Nat.succ_pos _) fun a inside => by
        rw [ruleWidth_of_some declared]
        exact bindingArguments?_width bound a inside
      exact (grown.trans (Nat.mul_le_mul_right _ (recoverValue?_size recovered))).trans (le_max_right _ _)

/-- The contextual values of bindings of values of at most `B` nodes have bodies of at most `B` nodes. -/
theorem assignment_small {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern} {ambient B : ℕ} :
    ∀ {bindings : Bindings}, Small B bindings →
      ∀ entry ∈ DeclaredInstantiation.assignment rule spec sites ambient bindings, nodeCount entry.2.body ≤ B
  | [], _, entry, inside => by simp [DeclaredInstantiation.assignment] at inside
  | (name, value) :: rest, small, entry, inside => by
    have later : ∀ e ∈ (DeclaredInstantiation.assignment rule spec sites ambient rest).filter
        (fun entry => entry.1 != name), nodeCount e.2.body ≤ B := fun e member =>
      assignment_small (fun x m => small x (List.mem_cons_of_mem _ m)) e (List.mem_filter.mp member).1
    simp only [DeclaredInstantiation.assignment] at inside
    split at inside
    · rename_i contextual found
      rcases List.mem_cons.mp inside with same | other
      · subst same
        unfold DeclaredInstantiation.contextualValue? at found
        dsimp only at found
        split at found
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at found
          obtain ⟨dependencies, -, binding, -, read, recovered, rfl⟩ := found
          exact (recoverValue?_size recovered).trans (small _ List.mem_cons_self)
        · cases found
      · exact later entry other
    · exact later entry inside

theorem lookup_small {assignment : ScopedRuleMatching.Assignment} {B : ℕ}
    (small : ∀ entry ∈ assignment, nodeCount entry.2.body ≤ B) {name : String}
    {value : RuleBinding.ContextualValue} (found : ScopedRuleMatching.lookup assignment name = some value) :
    nodeCount value.body ≤ B := by
  simp only [ScopedRuleMatching.lookup, Option.map_eq_some_iff] at found
  obtain ⟨entry, inside, rfl⟩ := found
  exact small entry (List.mem_of_find?_eq_some inside)

mutual
/-- **A declared reduct, sized**: the right side instantiated at contextual values with bodies of at most `B` nodes. -/
theorem instantiateWith?_size {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : ℕ} {site : RulePatternSite}
    {assignment : ScopedRuleMatching.Assignment} {B : ℕ} (small : ∀ entry ∈ assignment, nodeCount entry.2.body ≤ B) :
    ∀ (path : List ℕ) (depth : ℕ) (pattern : Pattern) {result : Pattern},
      ScopedRuleMatching.instantiateWith? Substitution.instantiateBVar rule spec ambient site path depth assignment
          pattern = some result →
        nodeCount result + 1 ≤ (widen (argumentWidth spec) B + 2) ^ nodeCount pattern
  | path, depth, .fvar name, result, h => by
    simp only [ScopedRuleMatching.instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨value, found, arguments, hargs, instantiated⟩ := h
    have grown := instantiateValue?_size instantiated (Nat.one_le_pow _ _ (by omega)) fun a inside =>
      ((arguments?_width hargs a inside).trans (Nat.le_succ _)).trans (succ_le_pow _ B)
    have := grown.trans (Nat.mul_le_mul_right _ (lookup_small small found))
    simp only [nodeCount, pow_one]; unfold widen; omega
  | _, _, .bvar _, result, h => by
    simp only [ScopedRuleMatching.instantiateWith?, Option.some.injEq] at h
    subst h; simp [nodeCount]
  | path, depth, .apply _ arguments, result, h => by
    simp only [ScopedRuleMatching.instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    have := instantiateArgsWith?_size small path depth 0 arguments hinner
    simp only [nodeCount, pow_succ]
    nlinarith
  | path, depth, .lambda _ body, result, h => by
    simp only [ScopedRuleMatching.instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    have := instantiateWith?_size small (path ++ [0]) (depth + 1) body hinner
    simp only [nodeCount, pow_succ]
    nlinarith
  | path, depth, .multiLambda arity _ body, result, h => by
    simp only [ScopedRuleMatching.instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    have := instantiateWith?_size small (path ++ [0]) (depth + arity) body hinner
    simp only [nodeCount, pow_succ]
    nlinarith
  | path, depth, .subst body replacement, result, h => by
    simp only [ScopedRuleMatching.instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨hole, hhole, value, hvalue, rfl⟩ := h
    have first := instantiateWith?_size small (path ++ [1]) depth replacement hvalue
    have second := instantiateWith?_size small (path ++ [0]) (depth + 1) body hhole
    have grown := nodeCount_instantiateBVarAt 0 value hole
    have both := mul_succ_le_mul second first
    have spread : 1 ≤ widen (argumentWidth spec) B + 2 := by omega
    simp only [nodeCount, pow_succ, pow_add]
    unfold Substitution.instantiateBVar
    calc _ ≤ nodeCount hole * nodeCount value + 1 := Nat.add_le_add_right grown 1
      _ ≤ (widen (argumentWidth spec) B + 2) ^ nodeCount body *
          (widen (argumentWidth spec) B + 2) ^ nodeCount replacement := both
      _ ≤ _ := Nat.le_mul_of_pos_right _ spread
  | path, depth, .collection kind elements rest, result, h => by
    simp only [ScopedRuleMatching.instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨explicit, hexplicit, h⟩ := h
    have first := instantiateArgsWith?_size small path depth 0 elements hexplicit
    have spread := Nat.one_le_pow (nodeCountList elements) (widen (argumentWidth spec) B + 2) (by omega)
    cases rest with
    | none =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [nodeCount, pow_succ]
      nlinarith
    | some name =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨value, found, arguments, hargs, made, hmade, h⟩ := h
      have grown := instantiateValue?_size hmade (Nat.one_le_pow _ _ (by omega)) fun a inside =>
        ((arguments?_width hargs a inside).trans (Nat.le_succ _)).trans (succ_le_pow _ B)
      have bound := grown.trans (Nat.mul_le_mul_right _ (lookup_small small found))
      split at h
      · rename_i actualKind residual
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          simp only [nodeCount] at bound
          unfold widen at first spread ⊢
          simp only [nodeCount, pow_succ, nodeCountList_append]
          nlinarith
        · cases h
      · cases h

theorem instantiateArgsWith?_size {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : ℕ}
    {site : RulePatternSite} {assignment : ScopedRuleMatching.Assignment} {B : ℕ}
    (small : ∀ entry ∈ assignment, nodeCount entry.2.body ≤ B) :
    ∀ (path : List ℕ) (depth index : ℕ) (patterns : List Pattern) {results : List Pattern},
      ScopedRuleMatching.instantiateArgsWith? Substitution.instantiateBVar rule spec ambient site path depth assignment
          index patterns = some results →
        nodeCountList results + 1 ≤ (widen (argumentWidth spec) B + 2) ^ nodeCountList patterns
  | _, _, _, [], results, h => by
    simp only [ScopedRuleMatching.instantiateArgsWith?, Option.some.injEq] at h
    subst h; simp [nodeCountList]
  | path, depth, index, pattern :: patterns, results, h => by
    simp only [ScopedRuleMatching.instantiateArgsWith?, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨first, hfirst, rest, hrest, rfl⟩ := h
    simp only [nodeCountList, pow_add]
    exact add_succ_le_mul (instantiateWith?_size small _ _ pattern hfirst)
      (instantiateArgsWith?_size small path depth _ patterns hrest)
end

/-- **The reduct of a rule, sized**: from bindings of values of at most `B` nodes, fewer than
`(widen (ruleWidth rule) B + 2) ^ n` nodes for a right side of `n` nodes, whether the rule is read by the capture
convention, computes its result, or has its declared reduct. -/
theorem ruleReduct?_size {rule : RewriteRule} {bindings : Bindings} {B : ℕ} (small : Small B bindings)
    {reduct : Pattern} (h : ruleReduct? rule bindings .schematic = some reduct) :
    nodeCount reduct + 1 ≤ (widen (ruleWidth rule) B + 2) ^ nodeCount rule.right := by
  simp only [ruleReduct?] at h
  cases declared : rule.bindings with
  | none =>
    simp only [declared] at h
    rw [ruleWidth_of_none declared]
    refine (applyBindingsMoved?_size small _ _ h).trans (Nat.pow_le_pow_left ?_ _)
    simp [widen]
  | some spec =>
    simp only [declared] at h
    rw [ruleWidth_of_some declared]
    split at h
    · exact finish_size (outputFrame_within rule spec) small [] 0 rule.right h
    · exact instantiateWith?_size (assignment_small small) [] 0 rule.right h

/-! ### The bound -/

/-- The largest value of a function up to an argument. -/
def upTo (f : ℕ → ℕ) (n : ℕ) : ℕ := (Finset.range (n + 1)).sup f

theorem le_upTo (f : ℕ → ℕ) {m n : ℕ} (le : m ≤ n) : f m ≤ upTo f n :=
  Finset.le_sup (Finset.mem_range.mpr (by omega))

theorem upTo_mono (f : ℕ → ℕ) {m n : ℕ} (le : m ≤ n) : upTo f m ≤ upTo f n :=
  Finset.sup_mono (Finset.range_subset_range.mpr (by omega))

/-- The largest value of the assignments with codes up to a rank. -/
def codeSize (rank : ℕ) : ℕ :=
  ((initial Bindings rank).map fun b => (b.map fun entry => nodeCount entry.2).foldr max 0).foldr max 0

/-- The nodes of a request for arguments of `n` nodes from bindings of values of at most `B` nodes, in a frame whose
declaration writes arguments of at most `w` nodes. -/
def requestSize (w : ℕ) (arguments : List Pattern) (B : ℕ) : ℕ := (widen w B + 2) ^ nodeCountList arguments

theorem small_initial {rank : ℕ} {b : Bindings} (member : b ∈ initial Bindings rank) :
    Small (codeSize rank) b := fun entry inside =>
  (EngineCoded.le_foldr_max (b.map fun entry => nodeCount entry.2) _ (List.mem_map.mpr ⟨entry, inside, rfl⟩)).trans
    (EngineCoded.le_foldr_max ((initial Bindings rank).map fun b => (b.map fun entry => nodeCount entry.2).foldr max 0)
      _ (List.mem_map.mpr ⟨b, member, rfl⟩))

/-- **What the interpreter reads from outside**: how many suggested values there are and how large they are, and, for
a request of `n` nodes, how many tuples the provider answers and how large their fields are. -/
structure Budget where
  suggestions : ℕ
  hintSize : ℕ
  answers : ℕ → ℕ
  fieldSize : ℕ → ℕ

namespace Budget

variable (budget : Budget)

/-- The nodes of a field of a tuple answering such a request. -/
def tupleSize (w : ℕ) (arguments : List Pattern) (B : ℕ) : ℕ :=
  max (requestSize w arguments B) (upTo budget.fieldSize (requestSize w arguments B))

/-- The values of an assignment a step premise tries. -/
def knownSize (rank B : ℕ) : ℕ := max B (max budget.hintSize (codeSize rank))

/-- The nodes of the instance of a step premise's source. -/
def subjectSize (rank w : ℕ) (source : Pattern) (B : ℕ) : ℕ :=
  (widen w (budget.knownSize rank B) + 2) ^ nodeCount source

/-- **The values a premise passes on**, from bindings of values of at most `B` nodes and reducts below of at most
`belowSize n` nodes for a term of `n` nodes, in frames whose declaration writes arguments of at most `w` nodes: a value
read back through the declaration grows at most by the factor `w + 1`. -/
def premiseSize (rank w : ℕ) (belowSize : ℕ → ℕ) : Premise → ℕ → ℕ
  | .relationQuery _ arguments, B => max B (budget.tupleSize w arguments B * (w + 1))
  | .congruence source _, B =>
    max (budget.knownSize rank B) (belowSize (budget.subjectSize rank w source B) * (w + 1))
  | .scopedStep premise, B =>
    max (budget.knownSize rank B) (belowSize (budget.subjectSize rank w premise.source B) * (w + 1))
  | _, B => B

/-- **The entries a premise passes on**, with `below n` outputs below for a term of `n` nodes. -/
def premiseCount (rank w : ℕ) (below belowSize : ℕ → ℕ) : Premise → ℕ → ℕ
  | .relationQuery _ arguments, B =>
    (upTo budget.answers (requestSize w arguments B) + 2) *
      (max (budget.tupleSize w arguments B) 1) ^ nodeCountList arguments
  | .congruence source target, B =>
    ((max budget.suggestions 1) ^ source.freeFvarNames.length + (rank + 1)) *
      below (budget.subjectSize rank w source B) *
        (max (belowSize (budget.subjectSize rank w source B)) 1) ^ nodeCount target
  | .scopedStep premise, B =>
    ((max budget.suggestions 1) ^ premise.source.freeFvarNames.length + (rank + 1)) *
      below (budget.subjectSize rank w premise.source B) *
        (max (belowSize (budget.subjectSize rank w premise.source B)) 1) ^ nodeCount premise.target
  | .forAll _ _ body, B => (max (premiseCount rank w below belowSize body B) 1) ^ B
  | .freshness _, _ => 1

/-- The entries the premises of a rule pass on, from left to right. -/
def chainCount (rank w : ℕ) (below belowSize : ℕ → ℕ) : List Premise → ℕ → ℕ
  | [], _ => 1
  | p :: ps, B => budget.premiseCount rank w below belowSize p B *
      chainCount rank w below belowSize ps (budget.premiseSize rank w belowSize p B)

/-- The values the premises of a rule pass on. -/
def chainSize (rank w : ℕ) (belowSize : ℕ → ℕ) : List Premise → ℕ → ℕ
  | [], B => B
  | p :: ps, B => chainSize rank w belowSize ps (budget.premiseSize rank w belowSize p B)

/-- **The output and reduct bounds at each bound**, as functions of the nodes of the term: none at bound zero; one bound
up, for each rule, the matches of its left side times the entries its premises pass on from values of at most
`ruleWidth + 1` times the term, and its right side instantiated at the values they pass on. Each is made monotone by
`upTo`. -/
def levelBounds (language : LanguageDef.Source) : ℕ → (ℕ → ℕ) × (ℕ → ℕ)
  | 0 => (fun _ => 0, fun _ => 0)
  | k + 1 =>
    (upTo fun s => (language.rewrites.map fun rule =>
        s ^ nodeCount rule.left *
          budget.chainCount (2 * k) (ruleWidth rule) (levelBounds language k).1 (levelBounds language k).2
            rule.premises (s * (ruleWidth rule + 1))).sum,
      upTo fun s => (language.rewrites.map fun rule =>
        (widen (ruleWidth rule) (budget.chainSize (2 * k) (ruleWidth rule) (levelBounds language k).2 rule.premises
          (s * (ruleWidth rule + 1))) + 2) ^ nodeCount rule.right).foldr max 0)

theorem levelBounds_mono (language : LanguageDef.Source) : ∀ (k : ℕ) {m n : ℕ}, m ≤ n →
    (budget.levelBounds language k).1 m ≤ (budget.levelBounds language k).1 n ∧
      (budget.levelBounds language k).2 m ≤ (budget.levelBounds language k).2 n
  | 0, _, _, _ => ⟨le_rfl, le_rfl⟩
  | _ + 1, _, _, le => ⟨upTo_mono _ le, upTo_mono _ le⟩

/-- **The operations of a step premise for one entry** (`stepWork`), from bindings of values of at most `B` nodes: on
receipt, one; at most `F` candidate merges and `F * F` comparisons; for each of at most `F` assignments, one
instantiation, one request, the operations below, and for each answer one reading and its merges, at most the matcher
bound for answers of at most `belowSize` nodes. -/
def stepWork (rank w : ℕ) (below belowSize belowWork : ℕ → ℕ) (source target : Pattern) (B : ℕ) : ℕ :=
  1 + ((max budget.suggestions 1) ^ source.freeFvarNames.length + (rank + 1)) +
    ((max budget.suggestions 1) ^ source.freeFvarNames.length + (rank + 1)) *
      ((max budget.suggestions 1) ^ source.freeFvarNames.length + (rank + 1)) +
    ((max budget.suggestions 1) ^ source.freeFvarNames.length + (rank + 1)) *
      (2 + belowWork (budget.subjectSize rank w source B) + below (budget.subjectSize rank w source B) *
        (1 + (max (belowSize (budget.subjectSize rank w source B)) 1) ^ nodeCount target))

/-- **The operations of a premise for one entry** (`portWork`), from bindings of values of at most `B` nodes, with
`below n` outputs of at most `belowSize n` nodes and `belowWork n` operations below for a term of `n` nodes: one on
receipt; a relation query then makes one request, and reads and merges each tuple offered, in at most the matcher
bound; a step premise as in `stepWork`; a quantified premise takes each of at most `B` members once for each
combination of the entries of the members before it. -/
def premiseWork (rank w : ℕ) (below belowSize belowWork : ℕ → ℕ) : Premise → ℕ → ℕ
  | .relationQuery _ arguments, B =>
    2 + (upTo budget.answers (requestSize w arguments B) + 2) *
      (1 + (max (budget.tupleSize w arguments B) 1) ^ nodeCountList arguments)
  | .congruence source target, B => budget.stepWork rank w below belowSize belowWork source target B
  | .scopedStep premise, B => budget.stepWork rank w below belowSize belowWork premise.source premise.target B
  | .forAll _ _ body, B =>
    1 + B * (max (budget.premiseCount rank w below belowSize body B) 1) ^ B *
      premiseWork rank w below belowSize belowWork body B
  | .freshness _, _ => 1

/-- The operations of the premises of a rule from one match, from left to right, with one instantiation of the right
side for each entry that passes all of them. -/
def chainWork (rank w : ℕ) (below belowSize belowWork : ℕ → ℕ) : List Premise → ℕ → ℕ
  | [], _ => 1
  | p :: ps, B => budget.premiseWork rank w below belowSize belowWork p B +
      budget.premiseCount rank w below belowSize p B *
        chainWork rank w below belowSize belowWork ps (budget.premiseSize rank w belowSize p B)

/-- **The operation bound at each bound**, in the shape of `work`, as a function of the nodes of the term: none at
bound zero; one bound up, for each rule, one matcher call and, for each match of its left side, the operations of its
premises, answered from the bound below. -/
def workBounds (language : LanguageDef.Source) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | k + 1 => upTo fun s => (language.rewrites.map fun rule =>
      1 + s ^ nodeCount rule.left * budget.chainWork (2 * k) (ruleWidth rule) (budget.levelBounds language k).1
        (budget.levelBounds language k).2 (workBounds language k) rule.premises (s * (ruleWidth rule + 1))).sum

theorem workBounds_mono (language : LanguageDef.Source) : ∀ (k : ℕ) {m n : ℕ}, m ≤ n →
    budget.workBounds language k m ≤ budget.workBounds language k n
  | 0, _, _, _ => le_rfl
  | _ + 1, _, _, le => upTo_mono _ le

end Budget

/-! ### Premises -/

theorem builtin_fields {language : LanguageDef.Source} {name : String} {request : List Pattern} {tuple : List Pattern}
    (member : tuple ∈ Engine.builtinRelationTuples language name request) : ∀ field ∈ tuple, field ∈ request := by
  unfold Engine.builtinRelationTuples at member
  split at member
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp
  · cases member

/-- **The fields a premise reads**: from the matches of its arguments, in at most `X ^ n` ways for arguments of `n`
nodes and fields of at most `X` nodes. -/
theorem receive_length_le {f : Frame} (bs : Bindings) (port : ℕ) (argument value : Pattern) {X : ℕ}
    (small : nodeCount value ≤ X) : (f.receive bs port argument value).length ≤ X ^ nodeCount argument := by
  have positive : 1 ≤ X := (one_le_nodeCount value).trans small
  unfold Frame.receive
  split
  · split
    · split <;> simp [nodeCount]; omega
    · unfold Frame.readback
      exact (matchPatternReading_length_le _ _ _ _ _ _).trans (Nat.pow_le_pow_left small _)
  · exact (matchPatternReading_length_le _ _ _ _ _ _).trans (Nat.pow_le_pow_left small _)

theorem readFields_length_le {f : Frame} {X : ℕ} (positive : 1 ≤ X) :
    ∀ (arguments values : List Pattern) (seed : Bindings) (port : ℕ), (∀ v ∈ values, nodeCount v ≤ X) →
      (f.readFields seed port arguments values).length ≤ X ^ nodeCountList arguments
  | [], [], seed, port, _ => by simp [Frame.readFields, nodeCountList]
  | [], _ :: _, seed, port, _ => by simp [Frame.readFields]
  | _ :: _, [], seed, port, _ => by simp [Frame.readFields]
  | argument :: arguments, value :: values, seed, port, fields => by
    simp only [Frame.readFields, nodeCountList, pow_add]
    refine (length_flatMap_le _ _ fun first _ => ?_).trans
      (Nat.mul_le_mul_right _ (receive_length_le seed port argument value (fields value List.mem_cons_self)))
    split
    · exact Nat.zero_le _
    · exact (List.length_filterMap_le _ _).trans
        (readFields_length_le positive arguments values _ (port + 1)
          fun v inside => fields v (List.mem_cons_of_mem _ inside))

theorem small_additions {C : ℕ} {proposal : Bindings} (small : Small C proposal) :
    ∀ (names : List String) {extra : Bindings}, Inputs.additions names proposal = some extra → Small C extra
  | [], extra, h => by
    simp only [Inputs.additions, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact small_nil _
  | name :: names, extra, h => by
    simp only [Inputs.additions, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Option.map_eq_some_iff] at h
    obtain ⟨first, ⟨value, found, rfl⟩, rest, hrest, rfl⟩ := h
    intro entry inside
    rcases List.mem_cons.mp inside with same | later
    · subst same; exact small.lookup found
    · exact small_additions small names (by unfold Inputs.additions; exact hrest) entry later

theorem small_bindParameter {B : ℕ} {current : Bindings} (small : Small B current) (parameter : String)
    {element : Pattern} (le : nodeCount element ≤ B) : Small B (bindParameter current parameter element) := by
  intro entry inside
  simp only [bindParameter, List.mem_cons, List.mem_filter] at inside
  rcases inside with rfl | ⟨inner, -⟩
  · exact le
  · exact small entry inner

/-- The proofs of a quantified premise: one choice for each member. -/
theorem length_foldr_proofs {α β : Type} (expand : α → List β) {G : ℕ} :
    ∀ items : List α, (∀ x ∈ items, (expand x).length ≤ G) →
      (items.foldr (fun x rest => (expand x).flatMap fun proof => rest.map (proof :: ·)) [[]]).length ≤
        G ^ items.length
  | [], _ => by simp
  | x :: items, each => by
    simp only [List.foldr_cons, List.length_cons]
    refine (length_flatMap_le _ _ fun proof _ => (List.length_map _).le).trans ?_
    rw [pow_succ']
    exact Nat.mul_le_mul (each x List.mem_cons_self)
      (length_foldr_proofs expand items fun y member => each y (List.mem_cons_of_mem _ member))

/-- **The outputs a step premise matches** against its target: at most the matcher bound. -/
theorem outputs_length_le (f : Frame) (depth : ℕ) (target value : Pattern) (entered : Option Bindings) :
    (Inputs.schematic.outputs f depth target value entered).length ≤ nodeCount value ^ nodeCount target := by
  simp only [Inputs.outputs]
  split
  · exact matchPatternReading_length_le _ _ _ _ _ _
  · split
    · simp
    · exact matchPatternReading_length_le _ _ _ _ _ _

/-- **The bindings a step premise reads from an answer**: values held already, or values read back through the
frame, of at most `w + 1` times the nodes of the answer. -/
theorem outputs_small {w : ℕ} {f : Frame} (narrow : ArgumentsWithin w f) {B : ℕ} {known : Bindings}
    (small : Small B known) (depth : ℕ) (target value : Pattern) :
    ∀ b ∈ Inputs.schematic.outputs f depth target value (some known), Small (max B (nodeCount value * (w + 1))) b := by
  intro b member
  simp only [Inputs.outputs] at member
  split at member
  · exact matchPatternReading_small Frame.agrees _ ((atBinding_size f.sites).mono (Nat.zero_le _) (by omega)) [] depth
      target value b member
  · exact matchPatternReading_small Frame.agrees _ (compareAt_size narrow small 1) [] depth target value b member

section Premises

variable (budget : Budget) (hintsFew : hints.length ≤ budget.suggestions)
  (hintsSmall : ∀ hint ∈ hints, nodeCount hint ≤ budget.hintSize)
  (provider : ∀ name request, (env.tuples name request).length ≤ budget.answers (nodeCountList request))
  (fields : ∀ name request, ∀ tuple ∈ env.tuples name request, ∀ field ∈ tuple,
    nodeCount field ≤ budget.fieldSize (nodeCountList request))

include fields in
/-- **The tuples a relation query reads** have fields of at most `tupleSize` nodes: the request is an instance of the
arguments, and the fields of the provider's tuples are bounded by its size. -/
theorem provided_small {w : ℕ} {f : Frame} (narrow : ArgumentsWithin w f) {B : ℕ} {current : Bindings}
    (small : Small B current) (name : String) (arguments : List Pattern) :
    ∀ tuple ∈ Guard.provided (some f) env lang current name arguments, ∀ field ∈ tuple,
      nodeCount field ≤ budget.tupleSize w arguments B := by
  intro tuple member field inside
  unfold Budget.tupleSize
  unfold Guard.provided Guard.offer at member
  split at member
  · cases member
  · rename_i request offered
    have sized := offer_size narrow small 0 arguments offered
    rcases List.mem_append.mp member with builtin | given
    · have := nodeCount_le_of_mem (builtin_fields builtin field inside)
      exact (this.trans (by simp only [requestSize]; omega)).trans (le_max_left _ _)
    · refine (fields name request tuple given field inside).trans ((le_upTo _ ?_).trans (le_max_right _ _))
      simp only [requestSize]; omega

include provider in
/-- **A relation query reads** at most the provider's tuples for its request and the two built-in ones. -/
theorem provided_length_le_budget {w : ℕ} {f : Frame} (narrow : ArgumentsWithin w f) {B : ℕ} {current : Bindings}
    (small : Small B current) (name : String) (arguments : List Pattern) :
    (Guard.provided (some f) env lang current name arguments).length ≤
      upTo budget.answers (requestSize w arguments B) + 2 := by
  unfold Guard.provided Guard.offer
  split
  · simp
  · rename_i request offered
    have sized := offer_size narrow small 0 arguments offered
    rw [List.length_append]
    have := builtin_length_le lang name request
    have := (provider name request).trans (le_upTo budget.answers (m := nodeCountList request)
      (n := requestSize w arguments B) (by simp only [requestSize]; omega))
    omega

include provider fields in
/-- **A relation query, sized**: the request is an instance of the arguments, the provider's tuples and their fields
are bounded by its size, and their fields are read in at most `X ^ n` ways. -/
theorem query_bound (rank : ℕ) (below belowSize : ℕ → ℕ) {w : ℕ} {f : Frame} (narrow : ArgumentsWithin w f) {B : ℕ}
    {current : Bindings} (small : Small B current) (name : String) (arguments : List Pattern) :
    (Guard.query (some f) env lang current name arguments).length ≤
        budget.premiseCount rank w below belowSize (.relationQuery name arguments) B ∧
      ∀ b ∈ Guard.query (some f) env lang current name arguments,
        Small (budget.premiseSize rank w belowSize (.relationQuery name arguments) B) b := by
  have tuples := provided_small (lang := lang) budget fields narrow small name arguments
  have many := provided_length_le_budget (lang := lang) budget provider narrow small name arguments
  constructor
  · unfold Guard.query
    simp only [Budget.premiseCount]
    refine (length_flatMap_le _ _ fun tuple member => ?_).trans (Nat.mul_le_mul_right _ many)
    refine (List.length_filterMap_le _ _).trans ?_
    exact readFields_length_le (le_max_right _ _) arguments tuple current 0
      fun v inside => (tuples tuple member v inside).trans (le_max_left _ _)
  · intro b member
    unfold Guard.query at member
    simp only [List.mem_flatMap, List.mem_filterMap] at member
    obtain ⟨tuple, inTuples, accepted, hAccepted, merged⟩ := member
    have read := readFields_small narrow arguments tuple current 0 small (tuples tuple inTuples) accepted hAccepted
    exact (small.mono (le_max_left _ _)).merge read merged

include hintsSmall in
/-- **The assignments a step premise tries** have values of at most `knownSize` nodes: the current bindings, the
suggested values, and the assignments with codes up to the rank. -/
theorem supplied_small (rank : ℕ) {B : ℕ} {current : Bindings} (small : Small B current) (names : List String) :
    ∀ known ∈ supplied hints rank current names, Small (budget.knownSize rank B) known := by
  intro known member
  unfold supplied at member
  have inside := (List.mem_eraseDups.mp member)
  obtain ⟨proposal, proposed, assigned⟩ := List.mem_filterMap.mp inside
  have smallProposal : Small (budget.knownSize rank B) proposal := by
    rcases List.mem_append.mp proposed with suggested | coded
    · obtain ⟨values, chosen, rfl⟩ := List.mem_map.mp suggested
      intro entry inZip
      have chosenIn := List.forall₂_map_right_iff.mp (List.mem_sections.mp chosen)
      have : entry.2 ∈ hints := ((List.forall₂_and_left (R := fun value (_ : String) => value ∈ hints) _ _).mp
        (chosenIn.imp fun _ _ inside => ⟨inside, inside⟩)).1 _ (List.of_mem_zip inZip).2
      exact (hintsSmall _ this).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (small_initial coded).mono ((le_max_right _ _).trans (le_max_right _ _))
  unfold assign? at assigned
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at assigned
  obtain ⟨extra, hextra, merged⟩ := assigned
  exact (small.mono (le_max_left _ _)).merge (small_additions smallProposal names hextra) merged

include hintsSmall in
/-- **The instance a step premise sends below**, for an assignment it tries, has at most `subjectSize` nodes. -/
theorem sent_small (rank : ℕ) {w : ℕ} {f : Frame} (narrow : ArgumentsWithin w f) {B : ℕ} {current : Bindings}
    (small : Small B current) (p : Premise) (source : Pattern) :
    ∀ known ∈ supplied hints rank current (Inputs.missing current source),
      ∀ subject ∈ (Inputs.schematic.send f known (Inputs.schematic.level f p) source).toList,
        nodeCount subject ≤ budget.subjectSize rank w source B := by
  intro known member subject inside
  have smallKnown := supplied_small budget hintsSmall rank small _ known member
  simp only [Budget.subjectSize]
  simp only [Inputs.send, Option.mem_toList] at inside
  split at inside
  · have := applyBindingsMoved?_size smallKnown _ _ inside
    have := Nat.pow_le_pow_left (Nat.add_le_add_right (le_widen w (budget.knownSize rank B)) 2) (nodeCount source)
    omega
  · have := instantiate_size narrow smallKnown [] _ source inside
    omega

include hintsFew hintsSmall in
/-- **A step premise, sized**: each tried assignment instantiates the source, each output below is matched against the
target. -/
theorem step_bound (rank : ℕ) {below belowSize : ℕ → ℕ} (belowMono : ∀ {m n : ℕ}, m ≤ n → below m ≤ below n)
    (belowSizeMono : ∀ {m n : ℕ}, m ≤ n → belowSize m ≤ belowSize n)
    {recursive : Pattern → List (Witness × Pattern)} (lower : ∀ t, (recursive t).length ≤ below (nodeCount t))
    (reducts : ∀ t, ∀ reply ∈ recursive t, nodeCount reply.2 ≤ belowSize (nodeCount t))
    {w : ℕ} {f : Frame} (narrow : ArgumentsWithin w f) {B : ℕ} {current : Bindings} (small : Small B current)
    (p : Premise) (source target : Pattern) :
    (stepAt hints recursive rank f current p source target).length ≤
        ((max budget.suggestions 1) ^ source.freeFvarNames.length + (rank + 1)) *
          below (budget.subjectSize rank w source B) *
            (max (belowSize (budget.subjectSize rank w source B)) 1) ^ nodeCount target ∧
      ∀ entry ∈ stepAt hints recursive rank f current p source target,
        Small (max (budget.knownSize rank B) (belowSize (budget.subjectSize rank w source B) * (w + 1))) entry.2 := by
  set S := budget.subjectSize rank w source B
  have subjects : ∀ known ∈ supplied hints rank current (Inputs.missing current source),
      ∀ subject ∈ (Inputs.schematic.send f known (Inputs.schematic.level f p) source).toList,
        nodeCount subject ≤ S :=
    sent_small budget hintsSmall rank narrow small p source
  constructor
  · unfold stepAt
    calc _ ≤ (supplied hints rank current (Inputs.missing current source)).length *
          (below S * (max (belowSize S) 1) ^ nodeCount target) := by
          refine length_flatMap_le _ _ fun known member => ?_
          calc _ ≤ (Inputs.schematic.send f known (Inputs.schematic.level f p) source).toList.length *
                (below S * (max (belowSize S) 1) ^ nodeCount target) := by
                refine length_flatMap_le _ _ fun subject inside => ?_
                calc _ ≤ (recursive subject).length * (max (belowSize S) 1) ^ nodeCount target := by
                      refine length_flatMap_le _ _ fun reply replied => ?_
                      refine (List.length_filterMap_le _ _).trans ?_
                      refine (outputs_length_le _ _ _ _ _).trans (Nat.pow_le_pow_left ?_ _)
                      exact ((reducts subject reply replied).trans
                        (belowSizeMono (subjects known member subject inside))).trans (le_max_left _ _)
                  _ ≤ below S * (max (belowSize S) 1) ^ nodeCount target :=
                      Nat.mul_le_mul_right _ ((lower subject).trans (belowMono (subjects known member subject inside)))
            _ ≤ 1 * (below S * (max (belowSize S) 1) ^ nodeCount target) :=
                Nat.mul_le_mul_right _ (by
                  cases Inputs.schematic.send f known (Inputs.schematic.level f p) source <;> simp)
            _ = _ := Nat.one_mul _
      _ ≤ ((max budget.suggestions 1) ^ source.freeFvarNames.length + (rank + 1)) *
          (below S * (max (belowSize S) 1) ^ nodeCount target) := by
          refine Nat.mul_le_mul_right _ ((supplied_length_le rank current _).trans (Nat.add_le_add_right ?_ _))
          exact (Nat.pow_le_pow_left (hintsFew.trans (le_max_left _ _)) _).trans
            (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
              (missing_length_le current source))
      _ = _ := (Nat.mul_assoc _ _ _).symm
  · intro entry member
    unfold stepAt at member
    simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at member
    obtain ⟨known, hknown, subject, hsubject, reply, hreply, matched, hmatched, extended, hextended, rfl⟩ := member
    have smallKnown := supplied_small budget hintsSmall rank small _ known hknown
    have smallMatched := outputs_small narrow smallKnown _ target reply.2 matched hmatched
    have replySmall : nodeCount reply.2 * (w + 1) ≤ belowSize S * (w + 1) :=
      Nat.mul_le_mul_right _
        ((reducts subject reply hreply).trans (belowSizeMono (subjects known hknown subject hsubject)))
    exact (smallKnown.mono (le_max_left _ _)).mergeWith _ (smallMatched.mono (max_le_max le_rfl replySmall))
      hextended

include hintsFew hintsSmall provider fields in
/-- **A premise, sized**: at most `premiseCount` entries, with values of at most `premiseSize` nodes. A quantified
premise ranges over at most `B` members, each of at most `B` nodes. -/
theorem portAt_bound (rank : ℕ) {below belowSize : ℕ → ℕ} (belowMono : ∀ {m n : ℕ}, m ≤ n → below m ≤ below n)
    (belowSizeMono : ∀ {m n : ℕ}, m ≤ n → belowSize m ≤ belowSize n)
    {recursive : Pattern → List (Witness × Pattern)} (lower : ∀ t, (recursive t).length ≤ below (nodeCount t))
    (reducts : ∀ t, ∀ reply ∈ recursive t, nodeCount reply.2 ≤ belowSize (nodeCount t)) {w : ℕ} :
    ∀ (p : Premise) {f : Frame}, ArgumentsWithin w f → ∀ {B : ℕ} {current : Bindings}, Small B current →
      (portAt env lang hints recursive rank f current p).length ≤ budget.premiseCount rank w below belowSize p B ∧
        ∀ entry ∈ portAt env lang hints recursive rank f current p,
          Small (budget.premiseSize rank w belowSize p B) entry.2
  | .forAll collection parameter body, f, narrow, B, current, small => by
    have localNarrow := narrow.localSites collection parameter body
    constructor
    · simp only [portAt, Budget.premiseCount]
      split
      · rename_i kind members found
        have whole := small.lookup found
        simp only [nodeCount] at whole
        have few : members.length ≤ B := (length_le_nodeCountList members).trans (by omega)
        rw [List.length_map]
        refine (length_foldr_proofs _ members fun element inside => ?_).trans
          (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)) few)
        rw [List.length_map]
        have bound := small_bindParameter small parameter
          ((nodeCount_le_of_mem inside).trans (by omega) : nodeCount element ≤ B)
        exact (portAt_bound rank belowMono belowSizeMono lower reducts body localNarrow bound).1.trans
          (le_max_left _ _)
      · simp
    · intro entry member
      simp only [portAt] at member
      split at member
      · obtain ⟨proofs, -, rfl⟩ := List.mem_map.mp member
        simpa [Budget.premiseSize] using small
      · cases member
  | .freshness condition, f, narrow, B, current, small => by
    constructor
    · simp only [portAt, List.length_map, Budget.premiseCount]
      exact fresh_length_le_one f current condition
    · intro entry member
      simp only [portAt, List.mem_map] at member
      obtain ⟨b, hb, rfl⟩ := member
      unfold Guard.fresh at hb
      split at hb
      · split at hb
        · simp only [List.mem_singleton] at hb; subst hb; simpa [Budget.premiseSize] using small
        · cases hb
      · cases hb
  | .relationQuery name arguments, f, narrow, B, current, small => by
    have q := query_bound (lang := lang) budget provider fields rank below belowSize narrow small name arguments
    constructor
    · simp only [portAt, List.length_map]; exact q.1
    · intro entry member
      simp only [portAt, List.mem_map] at member
      obtain ⟨b, hb, rfl⟩ := member
      exact q.2 b hb
  | .congruence source target, f, narrow, B, current, small => by
    have s := step_bound budget hintsFew hintsSmall rank belowMono belowSizeMono lower reducts narrow small
      (.congruence source target) source target
    exact ⟨by simpa only [portAt, Budget.premiseCount] using s.1,
      fun entry member => by simpa only [Budget.premiseSize] using s.2 entry (by simpa only [portAt] using member)⟩
  | .scopedStep premise, f, narrow, B, current, small => by
    have s := step_bound budget hintsFew hintsSmall rank belowMono belowSizeMono lower reducts narrow small
      (.scopedStep premise) premise.source premise.target
    exact ⟨by simpa only [portAt, Budget.premiseCount] using s.1,
      fun entry member => by simpa only [Budget.premiseSize] using s.2 entry (by simpa only [portAt] using member)⟩

include hintsFew hintsSmall provider fields in
/-- **The premises of a rule, sized.** -/
theorem portsAt_bound (rank : ℕ) {below belowSize : ℕ → ℕ} (belowMono : ∀ {m n : ℕ}, m ≤ n → below m ≤ below n)
    (belowSizeMono : ∀ {m n : ℕ}, m ≤ n → belowSize m ≤ belowSize n)
    {recursive : Pattern → List (Witness × Pattern)} (lower : ∀ t, (recursive t).length ≤ below (nodeCount t))
    (reducts : ∀ t, ∀ reply ∈ recursive t, nodeCount reply.2 ≤ belowSize (nodeCount t)) {w : ℕ} :
    ∀ (ps : List Premise) {f : Frame}, ArgumentsWithin w f → ∀ {B : ℕ} {current : Bindings}, Small B current →
      (portsAt env lang hints recursive rank f ps current).length ≤ budget.chainCount rank w below belowSize ps B ∧
        ∀ entry ∈ portsAt env lang hints recursive rank f ps current,
          Small (budget.chainSize rank w belowSize ps B) entry.2
  | [], f, narrow, B, current, small => by
    simp only [portsAt, Budget.chainCount, Budget.chainSize, List.length_singleton, List.mem_singleton]
    exact ⟨le_rfl, fun entry same => same ▸ small⟩
  | p :: ps, f, narrow, B, current, small => by
    have head := portAt_bound (lang := lang) budget hintsFew hintsSmall provider fields rank belowMono belowSizeMono
      lower reducts p narrow small
    constructor
    · simp only [portsAt, Budget.chainCount]
      refine (length_flatMap_le _ _ fun entry member => ?_).trans (Nat.mul_le_mul_right _ head.1)
      rw [List.length_map]
      exact (portsAt_bound rank belowMono belowSizeMono lower reducts ps narrow.next (head.2 entry member)).1
    · intro entry member
      simp only [portsAt, List.mem_flatMap, List.mem_map] at member
      obtain ⟨first, hfirst, rest, hrest, rfl⟩ := member
      simp only [Budget.chainSize]
      exact (portsAt_bound rank belowMono belowSizeMono lower reducts ps narrow.next (head.2 first hfirst)).2 rest hrest

/-- **The bindings a rule's left side reads** from a term of `n` nodes have values of at most `n * (ruleWidth + 1)`
nodes. -/
theorem matchLeft_small (rule : RewriteRule) (source : Pattern) :
    ∀ initial ∈ Inputs.schematic.matchLeft rule source, Small (nodeCount source * (ruleWidth rule + 1)) initial :=
  fun initial member => (matchPatternReading_small _ _ (leftValue_within rule) [] 0 _ source initial member).mono
    (max_le (Nat.zero_le _) le_rfl)

include hintsFew hintsSmall provider fields in
/-- **The output and the reducts at each bound**: at most `(levelBounds k).1` outputs and reducts of at most
`(levelBounds k).2` nodes, as functions of the nodes of the term. The bound reads the rules (with the widths of their
binding declarations), `k`, the number and size of the suggested values, and the provider's answer count and field size
as functions of the request's size. -/
theorem mirror_within_budget :
    ∀ (k : ℕ) (source : Pattern),
      (mirror env lang hints k source).length ≤ (budget.levelBounds lang k).1 (nodeCount source) ∧
        ∀ reply ∈ mirror env lang hints k source, nodeCount reply.2 ≤ (budget.levelBounds lang k).2 (nodeCount source)
  | 0, source => by simp [mirror]
  | k + 1, source => by
    have lower := fun t => (mirror_within_budget k t).1
    have reducts := fun t => (mirror_within_budget k t).2
    have belowMono : ∀ {m n : ℕ}, m ≤ n → (budget.levelBounds lang k).1 m ≤ (budget.levelBounds lang k).1 n :=
      fun le => (budget.levelBounds_mono lang k le).1
    have belowSizeMono : ∀ {m n : ℕ}, m ≤ n → (budget.levelBounds lang k).2 m ≤ (budget.levelBounds lang k).2 n :=
      fun le => (budget.levelBounds_mono lang k le).2
    have chains := fun (i : Fin lang.rewrites.length) initial
        (member : initial ∈ Inputs.schematic.matchLeft (lang.rewrites.get i) source) =>
      portsAt_bound (lang := lang) budget hintsFew hintsSmall provider fields (2 * k) belowMono belowSizeMono lower
        reducts (lang.rewrites.get i).premises (start_within (lang.rewrites.get i))
        (matchLeft_small (lang.rewrites.get i) source initial member)
    constructor
    · rw [mirror]
      refine (length_flatMap_le_sum _ (fun i : Fin lang.rewrites.length =>
          nodeCount source ^ nodeCount (lang.rewrites.get i).left *
            budget.chainCount (2 * k) (ruleWidth (lang.rewrites.get i)) (budget.levelBounds lang k).1
              (budget.levelBounds lang k).2 (lang.rewrites.get i).premises
                (nodeCount source * (ruleWidth (lang.rewrites.get i) + 1))) _ fun i _ => ?_).trans ?_
      · refine (length_flatMap_le _ _ fun initial member =>
          (List.length_filterMap_le _ _).trans (chains i initial member).1).trans ?_
        exact Nat.mul_le_mul_right _ (matchLeft_length_le _ source)
      · simp only [Budget.levelBounds]
        refine le_trans (le_of_eq ?_) (le_upTo _ (le_refl (nodeCount source)))
        exact map_finRange_get lang.rewrites (fun rule => nodeCount source ^ nodeCount rule.left *
          budget.chainCount (2 * k) (ruleWidth rule) (budget.levelBounds lang k).1 (budget.levelBounds lang k).2
            rule.premises (nodeCount source * (ruleWidth rule + 1))) ▸ rfl
    · intro reply member
      rw [mirror] at member
      simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at member
      obtain ⟨i, -, initial, hinitial, entry, hentry, target, htarget, rfl⟩ := member
      have sized := ruleReduct?_size ((chains i initial hinitial).2 entry hentry) htarget
      simp only [Budget.levelBounds]
      refine le_trans ?_ (le_upTo _ (le_refl (nodeCount source)))
      refine le_trans ?_
        (EngineCoded.le_foldr_max _ _ (List.mem_map.mpr ⟨lang.rewrites.get i, List.get_mem _ _, rfl⟩))
      omega

include hintsFew hintsSmall provider fields in
/-- **The interpreter's output**: at most `(levelBounds k).1` steps from a term of `n` nodes at bound `k`, whatever the
provider, as long as its number of tuples and the size of their fields are bounded by functions of the request's
size. -/
theorem steps_length_le_budget (k : ℕ) (source : Pattern) :
    (ScopedSearch.steps env lang k source hints).length ≤ (budget.levelBounds lang k).1 (nodeCount source) := by
  rw [steps_eq_mirror]
  exact (mirror_within_budget budget hintsFew hintsSmall provider fields k source).1

/-! ### The operations, within the budget -/

include hintsFew hintsSmall in
/-- **The operations of a step premise for one entry**, at most `Budget.stepWork`: one on receipt; at most `F`
candidate merges and `F * F` comparisons; for each of at most `F` assignments, one instantiation, one request, the
operations below, and for each answer one reading and the merges of its readings. -/
theorem stepWork_bound (rank : ℕ) {below belowSize belowWork : ℕ → ℕ}
    (belowMono : ∀ {m n : ℕ}, m ≤ n → below m ≤ below n)
    (belowSizeMono : ∀ {m n : ℕ}, m ≤ n → belowSize m ≤ belowSize n)
    (belowWorkMono : ∀ {m n : ℕ}, m ≤ n → belowWork m ≤ belowWork n)
    {recursive : Pattern → List (Witness × Pattern)} (lower : ∀ t, (recursive t).length ≤ below (nodeCount t))
    (reducts : ∀ t, ∀ reply ∈ recursive t, nodeCount reply.2 ≤ belowSize (nodeCount t))
    {cost : Pattern → ℕ} (spent : ∀ t, cost t ≤ belowWork (nodeCount t))
    {w : ℕ} {f : Frame} (narrow : ArgumentsWithin w f) {B : ℕ} {current : Bindings} (small : Small B current)
    (p : Premise) (source target : Pattern) :
    stepWork hints recursive cost rank f current p source target ≤
      budget.stepWork rank w below belowSize belowWork source target B := by
  set S := budget.subjectSize rank w source B
  set F := (max budget.suggestions 1) ^ source.freeFvarNames.length + (rank + 1)
  set X := (max (belowSize S) 1) ^ nodeCount target
  have factor : hints.length ^ (Inputs.missing current source).length + (rank + 1) ≤ F :=
    Nat.add_le_add_right ((Nat.pow_le_pow_left (hintsFew.trans (le_max_left _ _)) _).trans
      (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
        (missing_length_le current source))) _
  have merged : (candidates hints rank (Inputs.missing current source)).length ≤ F :=
    (candidates_length_le rank _).trans factor
  have compared : dedupWork ((candidates hints rank (Inputs.missing current source)).filterMap
      (assign? current (Inputs.missing current source))) [] ≤ F * F :=
    (dedupWork_nil_le _).trans (Nat.mul_le_mul ((List.length_filterMap_le _ _).trans merged)
      ((List.length_filterMap_le _ _).trans merged))
  have tried : ((supplied hints rank current (Inputs.missing current source)).map fun known =>
      1 + ((Inputs.schematic.send f known (Inputs.schematic.level f p) source).toList.map fun subject =>
        1 + cost subject + ((recursive subject).map fun reply =>
          1 + (Inputs.schematic.outputs f (Inputs.schematic.level f p) target reply.2
            (some known)).length).sum).sum).sum ≤ F * (2 + belowWork S + below S * (1 + X)) := by
    refine (sum_map_le _ _ (bound := 2 + belowWork S + below S * (1 + X)) fun known member => ?_).trans
      (Nat.mul_le_mul_right _ ((supplied_length_le rank current _).trans factor))
    cases sent : Inputs.schematic.send f known (Inputs.schematic.level f p) source with
    | none =>
      simp only [Option.toList_none, List.map_nil, List.sum_nil]
      omega
    | some subject =>
      have inside : subject ∈ (Inputs.schematic.send f known (Inputs.schematic.level f p) source).toList := by
        simp [sent]
      have sizeSubject : nodeCount subject ≤ S :=
        sent_small budget hintsSmall rank narrow small p source known member subject inside
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have readings : ((recursive subject).map fun reply =>
          1 + (Inputs.schematic.outputs f (Inputs.schematic.level f p) target reply.2
            (some known)).length).sum ≤ (recursive subject).length * (1 + X) :=
        sum_map_le _ _ fun reply replied => by
          have read : (Inputs.schematic.outputs f (Inputs.schematic.level f p) target reply.2
              (some known)).length ≤ X :=
            (outputs_length_le _ _ _ _ _).trans (Nat.pow_le_pow_left
              (((reducts subject reply replied).trans (belowSizeMono sizeSubject)).trans (le_max_left _ _))
              (nodeCount target))
          omega
      have spentBelow : cost subject ≤ belowWork S := (spent subject).trans (belowWorkMono sizeSubject)
      have answered : (recursive subject).length * (1 + X) ≤ below S * (1 + X) :=
        Nat.mul_le_mul_right (1 + X) ((lower subject).trans (belowMono sizeSubject))
      omega
  unfold stepWork Budget.stepWork
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left merged 1) compared) tried

include hintsFew hintsSmall provider fields in
/-- **The operations of a premise for one entry**, at most `premiseWork`. A quantified premise ranges over at most `B`
members, and the body of each runs once for each of at most `max (premiseCount body B) 1 ^ B` combinations of the
entries of the members before it. -/
theorem portWork_bound (rank : ℕ) {below belowSize belowWork : ℕ → ℕ}
    (belowMono : ∀ {m n : ℕ}, m ≤ n → below m ≤ below n)
    (belowSizeMono : ∀ {m n : ℕ}, m ≤ n → belowSize m ≤ belowSize n)
    (belowWorkMono : ∀ {m n : ℕ}, m ≤ n → belowWork m ≤ belowWork n)
    {recursive : Pattern → List (Witness × Pattern)} (lower : ∀ t, (recursive t).length ≤ below (nodeCount t))
    (reducts : ∀ t, ∀ reply ∈ recursive t, nodeCount reply.2 ≤ belowSize (nodeCount t))
    {cost : Pattern → ℕ} (spent : ∀ t, cost t ≤ belowWork (nodeCount t)) {w : ℕ} :
    ∀ (p : Premise) {f : Frame}, ArgumentsWithin w f → ∀ {B : ℕ} {current : Bindings}, Small B current →
      portWork env lang hints recursive cost rank f current p ≤
        budget.premiseWork rank w below belowSize belowWork p B
  | .forAll collection parameter body, f, narrow, B, current, small => by
    have localNarrow := narrow.localSites collection parameter body
    simp only [portWork, Budget.premiseWork]
    refine Nat.add_le_add_left ?_ 1
    split
    · rename_i kind members found
      have whole := small.lookup found
      simp only [nodeCount] at whole
      have few : members.length ≤ B := (length_le_nodeCountList members).trans (by omega)
      have positive : 1 ≤ max (budget.premiseCount rank w below belowSize body B) 1 := le_max_right _ _
      refine (traverseWork_le (W := budget.premiseWork rank w below belowSize belowWork body B) positive _
        fun member inside => ?_).trans ?_
      · obtain ⟨element, elementIn, rfl⟩ := List.mem_map.mp inside
        have bound := small_bindParameter small parameter
          ((nodeCount_le_of_mem elementIn).trans (by omega) : nodeCount element ≤ B)
        exact ⟨portWork_bound rank belowMono belowSizeMono belowWorkMono lower reducts spent body localNarrow bound,
          (portAt_bound (lang := lang) budget hintsFew hintsSmall provider fields rank belowMono belowSizeMono lower
            reducts body localNarrow bound).1.trans (le_max_left _ _)⟩
      · rw [List.length_map]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul few (Nat.pow_le_pow_right positive few))
    · exact Nat.zero_le _
  | .freshness _, _, _, _, _, _ => by simp [portWork, Budget.premiseWork]
  | .relationQuery name arguments, f, narrow, B, current, small => by
    simp only [portWork, Budget.premiseWork]
    have tuples := provided_small (lang := lang) budget fields narrow small name arguments
    have many := provided_length_le_budget (lang := lang) budget provider narrow small name arguments
    have each := sum_map_le (Guard.provided (some f) env lang current name arguments)
      (fun tuple => 1 + (Guard.accept (some f) current arguments tuple).length)
      (bound := 1 + (max (budget.tupleSize w arguments B) 1) ^ nodeCountList arguments) fun tuple member => by
        have := readFields_length_le (f := f) (le_max_right _ _) arguments tuple current 0
          fun v inside => (tuples tuple member v inside).trans (le_max_left _ _)
        change 1 + (f.readFields current 0 arguments tuple).length ≤ _
        omega
    have scaled := Nat.mul_le_mul_right (1 + (max (budget.tupleSize w arguments B) 1) ^ nodeCountList arguments) many
    omega
  | .congruence source target, f, narrow, B, current, small => by
    simpa only [portWork, Budget.premiseWork] using
      stepWork_bound budget hintsFew hintsSmall rank belowMono belowSizeMono belowWorkMono lower reducts spent narrow
        small (.congruence source target) source target
  | .scopedStep premise, f, narrow, B, current, small => by
    simpa only [portWork, Budget.premiseWork] using
      stepWork_bound budget hintsFew hintsSmall rank belowMono belowSizeMono belowWorkMono lower reducts spent narrow
        small (.scopedStep premise) premise.source premise.target

include hintsFew hintsSmall provider fields in
/-- **The operations of the premises of a rule from one entry**, with one instantiation for each entry that passes all
of them, at most `chainWork`. -/
theorem portsWork_bound (rank : ℕ) {below belowSize belowWork : ℕ → ℕ}
    (belowMono : ∀ {m n : ℕ}, m ≤ n → below m ≤ below n)
    (belowSizeMono : ∀ {m n : ℕ}, m ≤ n → belowSize m ≤ belowSize n)
    (belowWorkMono : ∀ {m n : ℕ}, m ≤ n → belowWork m ≤ belowWork n)
    {recursive : Pattern → List (Witness × Pattern)} (lower : ∀ t, (recursive t).length ≤ below (nodeCount t))
    (reducts : ∀ t, ∀ reply ∈ recursive t, nodeCount reply.2 ≤ belowSize (nodeCount t))
    {cost : Pattern → ℕ} (spent : ∀ t, cost t ≤ belowWork (nodeCount t)) {w : ℕ} :
    ∀ (ps : List Premise) {f : Frame}, ArgumentsWithin w f → ∀ {B : ℕ} {current : Bindings}, Small B current →
      portsWork env lang hints recursive cost rank f ps current +
          (portsAt env lang hints recursive rank f ps current).length ≤
        budget.chainWork rank w below belowSize belowWork ps B
  | [], f, narrow, B, current, small => by simp [portsWork, portsAt, Budget.chainWork]
  | p :: ps, f, narrow, B, current, small => by
    have head := portAt_bound (lang := lang) budget hintsFew hintsSmall provider fields rank belowMono belowSizeMono
      lower reducts p narrow small
    have first := portWork_bound (lang := lang) budget hintsFew hintsSmall provider fields rank belowMono
      belowSizeMono belowWorkMono lower reducts spent p narrow small
    have rest : ((portAt env lang hints recursive rank f current p).map fun entry =>
        portsWork env lang hints recursive cost rank (Inputs.schematic.next f) ps entry.2 +
          (portsAt env lang hints recursive rank (Inputs.schematic.next f) ps entry.2).length).sum ≤
        (portAt env lang hints recursive rank f current p).length *
          budget.chainWork rank w below belowSize belowWork ps (budget.premiseSize rank w belowSize p B) :=
      sum_map_le _ _ fun entry member =>
        portsWork_bound rank belowMono belowSizeMono belowWorkMono lower reducts spent ps narrow.next
          (head.2 entry member)
    rw [List.sum_map_add] at rest
    have scaled := Nat.mul_le_mul_right
      (budget.chainWork rank w below belowSize belowWork ps (budget.premiseSize rank w belowSize p B)) head.1
    simp only [portsWork, portsAt, Budget.chainWork, List.length_flatMap, List.length_map]
    omega

include hintsFew hintsSmall provider fields in
/-- **The interpreter's operations**: at bound `k`, from a term of `n` nodes, at most `workBounds k n` operations,
counted as the interpreter performs them (`work`). The bound reads the rules (with the widths of their binding
declarations), `k`, the number and size of the suggested values, and the provider's answer count and field size as
functions of the request's size. -/
theorem work_within_budget :
    ∀ (k : ℕ) (source : Pattern), work env lang hints k source ≤ budget.workBounds lang k (nodeCount source)
  | 0, source => by simp [work, Budget.workBounds]
  | k + 1, source => by
    have lower := fun t => (mirror_within_budget (lang := lang) budget hintsFew hintsSmall provider fields k t).1
    have reducts := fun t => (mirror_within_budget (lang := lang) budget hintsFew hintsSmall provider fields k t).2
    have spent := fun t => work_within_budget k t
    have belowMono : ∀ {m n : ℕ}, m ≤ n → (budget.levelBounds lang k).1 m ≤ (budget.levelBounds lang k).1 n :=
      fun le => (budget.levelBounds_mono lang k le).1
    have belowSizeMono : ∀ {m n : ℕ}, m ≤ n → (budget.levelBounds lang k).2 m ≤ (budget.levelBounds lang k).2 n :=
      fun le => (budget.levelBounds_mono lang k le).2
    have belowWorkMono : ∀ {m n : ℕ}, m ≤ n → budget.workBounds lang k m ≤ budget.workBounds lang k n :=
      fun le => budget.workBounds_mono lang k le
    rw [work]
    calc _ ≤ ((List.finRange lang.rewrites.length).map fun i =>
          1 + nodeCount source ^ nodeCount (lang.rewrites.get i).left *
            budget.chainWork (2 * k) (ruleWidth (lang.rewrites.get i)) (budget.levelBounds lang k).1
              (budget.levelBounds lang k).2 (budget.workBounds lang k) (lang.rewrites.get i).premises
                (nodeCount source * (ruleWidth (lang.rewrites.get i) + 1))).sum := by
          refine List.sum_le_sum fun i _ => Nat.add_le_add_left ?_ 1
          refine (sum_map_le _ _ fun initial member => ?_).trans
            (Nat.mul_le_mul_right _ (matchLeft_length_le _ source))
          exact portsWork_bound budget hintsFew hintsSmall provider fields (2 * k) belowMono belowSizeMono
            belowWorkMono lower reducts spent (lang.rewrites.get i).premises (start_within (lang.rewrites.get i))
            (matchLeft_small (lang.rewrites.get i) source initial member)
      _ ≤ budget.workBounds lang (k + 1) (nodeCount source) := by
          simp only [Budget.workBounds]
          refine le_trans (le_of_eq ?_) (le_upTo _ (le_refl (nodeCount source)))
          exact map_finRange_get lang.rewrites (fun rule => 1 + nodeCount source ^ nodeCount rule.left *
            budget.chainWork (2 * k) (ruleWidth rule) (budget.levelBounds lang k).1 (budget.levelBounds lang k).2
              (budget.workBounds lang k) rule.premises (nodeCount source * (ruleWidth rule + 1))) ▸ rfl

end Premises

/-! ### A language with an equation

In `grown 1`, with the equation `B = A` and the rule `A → C`, a budget of no suggested values and a provider that
answers nothing bounds the output and the operations, and both bounds are met at `A`. -/

namespace Grown

open SchematicFamilies (grown)

/-- No suggested values, and a provider that answers nothing. -/
def silent : Budget := ⟨0, 0, fun _ => 0, fun _ => 0⟩

/-- The operations of the interpreter on `grown 1` are within the budget `silent`. -/
theorem work_within (k : ℕ) (source : Pattern) :
    work Engine.RelationEnv.empty (grown 1) [] k source ≤ silent.workBounds (grown 1) k (nodeCount source) :=
  work_within_budget (env := Engine.RelationEnv.empty) (lang := grown 1) (hints := []) silent (Nat.le_refl 0)
    (fun _ member => by cases member) (fun _ _ => by simp [Engine.RelationEnv.empty, silent])
    (fun _ _ _ member => by simp [Engine.RelationEnv.empty] at member) k source

/-- At `A`, bound one, the interpreter does two operations: the matcher call on `A`, and the instantiation of `C`. -/
theorem work_at_A : work Engine.RelationEnv.empty (grown 1) [] 1 (.apply "A" []) = 2 := by
  decide +kernel

/-- The bound there is two as well. -/
theorem workBounds_at_A : silent.workBounds (grown 1) 1 (nodeCount (.apply "A" [])) = 2 := by
  decide

end Grown

/-! ### A language with binding declarations

Every rule of the language of `Box(^x. X[x]) ~> Box(^y. Box(^z. X[y]))`, `{Y} ~> {Y, Zero}` and
`[...R] ~> [Zero, ...R]` carries a binding declaration, and the first writes arguments of one node. The budget
`Grown.silent` bounds its output, the size of its reducts and its operations. At `Box(^x. Zero)`, bound one, the
interpreter reads the left side of the first rule through its declaration and gives the declared reduct
`Box(^y. Box(^z. Zero))`, in four operations: three matcher calls and one instantiation. -/

namespace Rebox

open RightElaborationOfTyping.Controls (controlLanguage reboxRule)

/-- `Box(^x. Zero)` -/
def box : Pattern := .apply "Box" [.lambda none (.apply "Zero" [])]

/-- `Box(^y. Box(^z. Zero))` -/
def boxed : Pattern := .apply "Box" [.lambda none (.apply "Box" [.lambda none (.apply "Zero" [])])]

theorem declared : ∀ rule ∈ controlLanguage.rewrites, rule.bindings.isSome = true := by decide

theorem width : ruleWidth reboxRule = 1 := by decide

/-- The output and the reducts of the interpreter on this language are within the budget `Grown.silent`. -/
theorem mirror_within (k : ℕ) (source : Pattern) :
    (mirror Engine.RelationEnv.empty controlLanguage [] k source).length ≤
        (Grown.silent.levelBounds controlLanguage k).1 (nodeCount source) ∧
      ∀ reply ∈ mirror Engine.RelationEnv.empty controlLanguage [] k source,
        nodeCount reply.2 ≤ (Grown.silent.levelBounds controlLanguage k).2 (nodeCount source) :=
  mirror_within_budget (env := Engine.RelationEnv.empty) (lang := controlLanguage) (hints := []) Grown.silent
    (Nat.le_refl 0) (fun _ member => by cases member) (fun _ _ => by simp [Engine.RelationEnv.empty, Grown.silent])
    (fun _ _ _ member => by simp [Engine.RelationEnv.empty] at member) k source

/-- The operations of the interpreter on this language are within the budget `Grown.silent`. -/
theorem work_within (k : ℕ) (source : Pattern) :
    work Engine.RelationEnv.empty controlLanguage [] k source ≤
      Grown.silent.workBounds controlLanguage k (nodeCount source) :=
  work_within_budget (env := Engine.RelationEnv.empty) (lang := controlLanguage) (hints := []) Grown.silent
    (Nat.le_refl 0) (fun _ member => by cases member) (fun _ _ => by simp [Engine.RelationEnv.empty, Grown.silent])
    (fun _ _ _ member => by simp [Engine.RelationEnv.empty] at member) k source

/-- At `Box(^x. Zero)`, bound one, the one reduct is the declared `Box(^y. Box(^z. Zero))`. -/
theorem reducts_at_box : (mirror Engine.RelationEnv.empty controlLanguage [] 1 box).map (·.2) = [boxed] := by
  decide +kernel

/-- There the interpreter does four operations. -/
theorem work_at_box : work Engine.RelationEnv.empty controlLanguage [] 1 box = 4 := by
  decide +kernel

/-- The bounds there: 39 outputs, reducts of 312500000 nodes and 42 operations. -/
theorem bounds_at_box :
    (Grown.silent.levelBounds controlLanguage 1).1 (nodeCount box) = 39 ∧
      (Grown.silent.levelBounds controlLanguage 1).2 (nodeCount box) = 312500000 ∧
        Grown.silent.workBounds controlLanguage 1 (nodeCount box) = 42 := by
  decide

end Rebox

/-! ### A declaration that changes the reduct

`Box(^x. X[x]) ~> Box(^y. Box(^z. X[z]))` declares that `X` reads the inner of the two binders. At `Box(^x. x)`, bound
one, the interpreter gives the declared reduct `Box(^y. Box(^z. z))`. Without its declaration the same rule reads `X`
by capture and gives `Box(^y. Box(^z. y))`, which is also what the declaration of `X[y]` in `Rebox` gives. -/

namespace Inner

open RightElaborationOfTyping.Controls (controlLanguage reboxRule)
open LeftElaborationAtFiring.Controls (binderSort boxDeclaration zeroDeclaration)

/-- `X` depends on the variable `Box` binds; its produced occurrence reads the inner of two binders. -/
def innerSpec : RuleBindingSpec :=
  { dependencies := [("X", [binderSort])],
    occurrences := [⟨"X", .left, [0, 0], [.bvar 0]⟩, ⟨"X", .right, [0, 0, 0, 0], [.bvar 0]⟩] }

/-- `Box(^x. X[x]) ~> Box(^y. Box(^z. X[z]))` -/
def innerRule : RewriteRule := { reboxRule with name := "inner", bindings := some innerSpec }

/-- The same rule without a binding declaration. -/
def plainRule : RewriteRule := { reboxRule with name := "plain", bindings := none }

def innerLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "inner" ["T", "U"] [boxDeclaration, zeroDeclaration] [] [innerRule]

def plainLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "plain" ["T", "U"] [boxDeclaration, zeroDeclaration] [] [plainRule]

/-- `Box(^x. x)` -/
def identity : Pattern := .apply "Box" [.lambda none (.bvar 0)]

/-- `Box(^y. Box(^z. z))` -/
def toInner : Pattern := .apply "Box" [.lambda none (.apply "Box" [.lambda none (.bvar 0)])]

/-- `Box(^y. Box(^z. y))` -/
def toOuter : Pattern := .apply "Box" [.lambda none (.apply "Box" [.lambda none (.bvar 1)])]

/-- **The declared reading**: one step, to `Box(^y. Box(^z. z))` ... -/
theorem declared : (ScopedSearch.steps Engine.RelationEnv.empty innerLanguage 1 identity []).map (·.2) = [toInner] := by
  rw [steps_eq_mirror]
  decide +kernel

/-- ... while without the declaration the step goes to `Box(^y. Box(^z. y))` ... -/
theorem captured : (ScopedSearch.steps Engine.RelationEnv.empty plainLanguage 1 identity []).map (·.2) = [toOuter] := by
  rw [steps_eq_mirror]
  decide +kernel

/-- ... as it does under the declaration of `X[y]` ... -/
theorem outer :
    (ScopedSearch.steps Engine.RelationEnv.empty controlLanguage 1 identity []).map (·.2) = [toOuter] := by
  rw [steps_eq_mirror]
  decide +kernel

/-- ... and the two reducts differ. -/
theorem differ : toInner ≠ toOuter := by
  decide

end Inner

end Sizes

#print axioms familyMirror_uniform
#print axioms steps_uniform
#print axioms steps_computable
#print axioms public_enumerable
#print axioms steps_check
#print axioms steps_listed
#print axioms listed_steps
#print axioms outputs_iff_listed
#print axioms steps_iff_listed
#print axioms steps_modulo
#print axioms steps_certified
#print axioms Missed.modulo_missed
#print axioms matchPatternReading_length_le_one
#print axioms matchPatternReading_length_le
#print axioms bagFree_of_firstOrder
#print axioms firstOrder_of_FirstOrder
#print axioms firstOrder_bvar
#print axioms supplied_length_le
#print axioms query_length_le
#print axioms steps_length_le
#print axioms levelBound_le
#print axioms growth_eq
#print axioms growth_one
#print axioms steps_length_le_growth
#print axioms steps_length_le_closed
#print axioms closedBound_primrec
#print axioms candidates_length_le
#print axioms mirror_length_le_work
#print axioms one_le_portWork
#print axioms entries_le_portsWork
#print axioms anyWork_le
#print axioms dedupWork_le
#print axioms dedupWork_nil_le
#print axioms dedupCounted_eq
#print axioms eraseDups_counted
#print axioms traverseWork_le
#print axioms stepWork_le
#print axioms portWork_le
#print axioms premiseWork_le
#print axioms work_le
#print axioms workBound_le
#print axioms work_le_closed
#print axioms FanOut.steps_values
#print axioms FanOut.steps_nodup
#print axioms FanOut.no_size_bound
#print axioms FanOut.reading_deterministic
#print axioms FanOut.levelBound_reading
#print axioms FanOut.reading_unquantified
#print axioms FanOut.workBound_reading
#print axioms FanOut.work_values
#print axioms FanOut.work_no_size_bound
#print axioms Combinations.spread_entries
#print axioms Combinations.spread_work
#print axioms Combinations.passes
#print axioms Combinations.combinations_length
#print axioms Combinations.members_work
#print axioms Combinations.entries_eq
#print axioms Combinations.steps_eq
#print axioms Combinations.work_eq
#print axioms Combinations.entries_at_six
#print axioms Combinations.steps_at_six
#print axioms Combinations.work_at_six
#print axioms Checks.checking_deterministic
#print axioms Checks.checking_quantified
#print axioms Checks.work_eq
#print axioms Checks.work_at_six
#print axioms Bags.steps_bag
#print axioms Bags.term_enters
#print axioms nodeCount_instantiateBVarAt
#print axioms applyBindingsMoved?_size
#print axioms matchPatternReading_small
#print axioms nodeCount_substitute_le
#print axioms instantiateValue?_size
#print axioms recoverValue?_size
#print axioms act_apply_size
#print axioms expression_size
#print axioms resolveUse_act_size
#print axioms start_within
#print axioms sending_act_le
#print axioms backward_act_le
#print axioms instantiate_size
#print axioms offer_size
#print axioms compareAt_size
#print axioms readFields_small
#print axioms conclusion_size
#print axioms finish_size
#print axioms leftValue_within
#print axioms assignment_small
#print axioms instantiateWith?_size
#print axioms ruleReduct?_size
#print axioms outputs_small
#print axioms matchLeft_small
#print axioms provided_small
#print axioms provided_length_le_budget
#print axioms query_bound
#print axioms supplied_small
#print axioms sent_small
#print axioms step_bound
#print axioms portAt_bound
#print axioms portsAt_bound
#print axioms mirror_within_budget
#print axioms steps_length_le_budget
#print axioms stepWork_bound
#print axioms portWork_bound
#print axioms portsWork_bound
#print axioms work_within_budget
#print axioms Grown.work_within
#print axioms Grown.work_at_A
#print axioms Grown.workBounds_at_A
#print axioms Rebox.declared
#print axioms Rebox.width
#print axioms Rebox.mirror_within
#print axioms Rebox.work_within
#print axioms Rebox.reducts_at_box
#print axioms Rebox.work_at_box
#print axioms Rebox.bounds_at_box
#print axioms Inner.declared
#print axioms Inner.captured
#print axioms Inner.outer
#print axioms Inner.differ

end Mettapedia.GSLT.Compilation.Correctness.ScopedSearchCodes
