module

public import Mettapedia.GSLT.Compilation.Hosting.Bag
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.FirstOrderIndependence

/-!
# Independent bag steps interchange on the first-order step

Interchange of two source steps, in the sense of `Interface.Transport.Independent`, needs a transport of the target
step. The tree has one for the first-order step (`AnnotatedRuns.firstOrderTransport`), where a configuration is its
knowledge and its present occurrences, every occurrence carries a label, and firings are rule instances with
selections. For the step of a program at one frame (`RuleSyntax.step`) it has the order-independence of positive
firings of two private systems (`Scope.isolation`) and the transport whose isomorphisms are identities
(`DemandRun.identityTransport`), but no transport built from the isolation. So interchange is stated here on the
ground first-order step (`NamesOnTheStep.IssuingControls.ground`; an occurrence is a row and a copy number, labelled by
its row), for the ground instances of the compiled rules (`instances`).

* **Hosting** (`Hosts`): a configuration hosts a bag of members when its knowledge is trivial and the labels of its
  present occurrences are the rows of the members. Every bag is hosted (`exists_hosts`), and an admitted firing of an
  instance of a compiled rule, which takes the rows of `m` out of a configuration that hosts `m + frame`, ends at one
  that hosts `p + frame` when the instance rewrites the rows of `m` to those of `p` (`hosts_result`).
* **Independent source steps** (`IndependentSteps`): two steps from one bag that rewrite disjoint parts of it, each a
  source step of its part alone. They are source steps of the whole bag (`independentSteps_steps`), since a source
  step keeps any frame (`bagStep_frame`).
* **Interchange preserved** (`interchange`, `preservesInterchange`): at a configuration that hosts the bag, two firings
  of instances of compiled rules complete the two steps and are independent in `firstOrderTransport`; both orders end
  at configurations that host the bag where both parts have moved.
* **Controls** (`Controls.race_two_tokens`, `Controls.race_one_token`): the two rules of `race` on two tokens are
  independent steps, whose interchange is preserved; on one token every firing that completes either of them takes
  the one occurrence, so no interchange of the two is preserved, in the first-order transport or any other.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.BagInterchange

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (Step engineBasePremises)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (fire mem_fire)
open NamesOnTheStep (Expr)
open NamesOnTheStep.IssuingControls (ground Occ Conf)
open LogicOverTheStep.ProgramAdequacy (occSupply freshList)
open RuleSyntax
open RuleSyntax.Presentation (bagOf Trivial consistent_iff_trivial equations_trivial exists_taken bagOf_split
  bag_of_valid guards_of_valid)
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines
open RootRewritesOnTheStep (encode encode_injective)
open BagRewritesOnTheStep
open Bag (rule_shape)

/-! ## Admission from chosen occurrences -/

section Choice

variable {O : Type} [DecidableEq O] (label : O → Expr)

/-- **A selection of present occurrences carrying the rows a rule instance takes and reads, and of fresh occurrences
for the rows it makes, is admitted on the ground step**, when the knowledge and the tells are trivial and every check
is an equation between identical sides. -/
theorem valid_of_choice {rule : RuleInstance Expr} {C : Configuration Expr O} {sel : Selection O}
    (knowledge : Trivial C.equations) (tells : Trivial rule.tell)
    (checks : ∀ c ∈ rule.checks, ∃ t, c = .equal t t)
    (takenNodup : sel.taken.Nodup) (takenIn : ∀ o ∈ sel.taken, o ∈ C.present)
    (takenLabels : sel.taken.map label = rule.take)
    (readIn : ∀ o ∈ sel.read, o ∈ C.present ∧ o ∉ sel.taken) (readLabels : sel.read.map label = rule.read)
    (madeNodup : sel.made.Nodup) (madeFresh : ∀ o ∈ sel.made, o ∉ C.present)
    (madeLabels : sel.made.map label = rule.produce) :
    sel.Valid ground label rule C := by
  have problemTrivial : Trivial (sel.problem label rule C) := by
    intro e member
    simp only [Selection.problem, List.mem_append] at member
    rcases member with ((old | taking) | reading) | told
    · exact knowledge e old
    · rw [← takenLabels] at taking
      exact equations_trivial label sel.taken e taking
    · rw [← readLabels] at reading
      exact equations_trivial label sel.read e reading
    · exact tells e told
  exact {
    take_distinct := takenNodup
    output_distinct := madeNodup
    take_length := by rw [← takenLabels, List.length_map]
    read_length := by rw [← readLabels, List.length_map]
    outputs := madeLabels
    occurrences := ⟨fun o member => takenIn o (List.mem_toFinset.mp member),
      fun o member => (readIn o (List.mem_toFinset.mp member)).1,
      Finset.disjoint_left.mpr fun o taking reading =>
        (readIn o (List.mem_toFinset.mp reading)).2 (List.mem_toFinset.mp taking),
      Finset.disjoint_left.mpr fun o member present => madeFresh o (List.mem_toFinset.mp member) present,
      fun query member => by simp [Selection.commit] at member⟩
    consistent := (consistent_iff_trivial _).mpr problemTrivial
    checks := by
      intro c member σ _
      obtain ⟨t, rfl⟩ := checks c member
      rfl }

end Choice

/-! ## Hosting on the first-order step -/

/-- **A configuration hosts a bag of members**: its knowledge is trivial, and the labels of its present occurrences
are the rows of the members. -/
def Hosts (a : Multiset Pattern) (C : Conf) : Prop := Trivial C.equations ∧ bagOf Prod.fst C = a.map encode

/-- The ground instances of the rules of a program. -/
def instances (program : List SRule) : Set (RuleInstance Expr) :=
  {I | ∃ r ∈ program, ∃ θ : ℕ → Expr, I = r.body.map (inst θ)}

/-- **Every bag is hosted.** -/
theorem exists_hosts (a : Multiset Pattern) : ∃ C : Conf, Hosts a C := by
  obtain ⟨made, nodup, -, labels⟩ := freshList Prod.fst occSupply ∅ (a.map encode).toList
  refine ⟨⟨[], made.toFinset⟩, fun _ member => absurd member List.not_mem_nil, ?_⟩
  show made.toFinset.val.map Prod.fst = a.map encode
  rw [Presentation.toFinset_val_of_nodup nodup, Multiset.map_coe, labels, Multiset.coe_toList]

/-- **An admitted firing that rewrites the rows of `m` to those of `p` moves a configuration that hosts `m + frame` to
one that hosts `p + frame`.** -/
theorem hosts_result {rule : RuleInstance Expr} {sel : Selection Occ} {C : Conf} {m p frame : Multiset Pattern}
    {restm : Multiset Expr} (hosts : Hosts (m + frame) C) (valid : sel.Valid ground Prod.fst rule C)
    (reads : rule.read = []) (takes : (rule.take : Multiset Expr) + restm = m.map encode)
    (makes : (rule.produce : Multiset Expr) + restm = p.map encode) :
    Hosts (p + frame) (sel.result Prod.fst rule C) := by
  obtain ⟨rest, before, afterBag⟩ := bag_of_valid Prod.fst valid
  refine ⟨(guards_of_valid Prod.fst valid).2.2, ?_⟩
  rw [reads] at before afterBag
  simp only [List.dedup_nil, List.append_nil] at before afterBag
  rw [hosts.2, Multiset.map_add, ← takes, add_assoc] at before
  have restIs : rest = restm + frame.map encode := add_left_cancel before
  rw [afterBag, restIs, ← add_assoc, makes, Multiset.map_add]

variable {relEnv : RelationEnv} {language : LanguageDef.Source} {program : List SRule}

/-! ## Independent source steps -/

/-- **A source step keeps any frame.** -/
theorem bagStep_frame (compiled : compile language = .ok program) {m p : Multiset Pattern}
    (stepped : BagStep relEnv language m p) (frame : Multiset Pattern) :
    BagStep relEnv language (m + frame) (p + frame) := by
  obtain ⟨r, member, θ, rest, split, readsIn, equations, after⟩ := rewrites_of_bagStep compiled stepped
  have framed : Rewrites program ((m + frame).map encode) ((p + frame).map encode) := by
    refine ⟨r, member, θ, rest + frame.map encode, ?_,
      fun q inside => Multiset.mem_add.mpr (.inl (readsIn q inside)),
      equations, ?_⟩
    · rw [Multiset.map_add, ← split, add_assoc]
    · rw [Multiset.map_add, after, add_assoc]
  obtain ⟨result, resultStep, resultIs⟩ := bagStep_of_rewrites (relEnv := relEnv) compiled framed
  rw [Multiset.map_injective encode_injective resultIs]
  exact resultStep

/-- **Two independent steps from one bag**: they rewrite disjoint parts of it, each a source step of its part
alone. -/
def IndependentSteps (relEnv : RelationEnv) (language : LanguageDef.Source) (a b b' : Multiset Pattern) : Prop :=
  ∃ m m' p p' rest : Multiset Pattern, a = m + m' + rest ∧ b = p + m' + rest ∧ b' = m + p' + rest ∧
    BagStep relEnv language m p ∧ BagStep relEnv language m' p'

/-- **Independent steps are source steps of the whole bag.** -/
theorem independentSteps_steps (compiled : compile language = .ok program) {a b b' : Multiset Pattern}
    (independent : IndependentSteps relEnv language a b b') :
    BagStep relEnv language a b ∧ BagStep relEnv language a b' := by
  obtain ⟨m, m', p, p', rest, rfl, rfl, rfl, first, second⟩ := independent
  refine ⟨?_, ?_⟩
  · have framed := bagStep_frame compiled first (m' + rest)
    rwa [← add_assoc, ← add_assoc] at framed
  · have framed := bagStep_frame compiled second (m + rest)
    have before : m' + (m + rest) = m + m' + rest := by abel
    have after : p' + (m + rest) = m + p' + rest := by abel
    rwa [before, after] at framed

/-! ## Interchange -/

/-- **The firing of a source step of a part**: from a source step `m ~> p` and a configuration that hosts `m + frame`,
with a set `used` of occurrences to avoid for what it makes, an instance of a compiled rule and a selection that takes
present occurrences of rows of `m`, reads nothing, makes fresh occurrences outside `used`, and rewrites the rows of
`m` to those of `p` beside a rest. -/
theorem exists_choice (compiled : compile language = .ok program) {m p : Multiset Pattern} {frame : Multiset Expr}
    (stepped : BagStep relEnv language m p) (present : Finset Occ)
    (hosted : present.val.map Prod.fst = m.map encode + frame) (used : Finset Occ) :
    ∃ (rule : RuleInstance Expr) (sel : Selection Occ) (restm : Multiset Expr), rule ∈ instances program ∧
      rule.read = [] ∧ rule.tell = [] ∧ rule.checks = [] ∧ sel.read = [] ∧
      sel.taken.Nodup ∧ (∀ o ∈ sel.taken, o ∈ present) ∧ sel.taken.map Prod.fst = rule.take ∧
      sel.made.Nodup ∧ (∀ o ∈ sel.made, o ∉ used) ∧ sel.made.map Prod.fst = rule.produce ∧
      (rule.take : Multiset Expr) + restm = m.map encode ∧ (rule.produce : Multiset Expr) + restm = p.map encode := by
  obtain ⟨r, member, θ, restm, split, -, -, after⟩ := rewrites_of_bagStep compiled stepped
  obtain ⟨taken, made, rfl⟩ := rule_shape compiled member
  have takeLe : ((taken.map (inst θ) : List Expr) : Multiset Expr) ≤ present.val.map Prod.fst := by
    rw [hosted, ← split, add_assoc]
    exact Multiset.le_add_right _ _
  obtain ⟨os, nodup, inside, labels⟩ := exists_taken Prod.fst (taken.map (inst θ)) present takeLe
  obtain ⟨ms, madeNodup, fresh, madeLabels⟩ := freshList Prod.fst occSupply used (made.map (inst θ))
  exact ⟨(bagRule taken made).body.map (inst θ), ⟨os, [], ms⟩, restm, ⟨bagRule taken made, member, θ, rfl⟩,
    rfl, rfl,
    rfl, rfl, nodup, inside, labels, madeNodup, fresh, madeLabels, split, after.symm⟩

/-- **Independent source steps interchange on the first-order step.** At a configuration that hosts the bag, two
firings of instances of compiled rules complete the two steps, are independent in the transport of the first-order
step, and end, in either order, at configurations that host the bag where both parts have moved. -/
theorem interchange (compiled : compile language = .ok program) {a b b' : Multiset Pattern}
    (independent : IndependentSteps relEnv language a b b') {C : Conf} (hosts : Hosts a C) :
    ∃ f g : AnnotatedRuns.Firing Expr Unit Occ, f.rule ∈ instances program ∧ g.rule ∈ instances program ∧
      (AnnotatedRuns.firstOrderTransport ground Prod.fst).Independent C f g ∧
      Hosts b (f.result Prod.fst C) ∧ Hosts b' (g.result Prod.fst C) ∧
      ∃ joined : Multiset Pattern, Hosts joined (g.result Prod.fst (f.result Prod.fst C)) ∧
        Hosts joined (f.result Prod.fst (g.result Prod.fst C)) := by
  obtain ⟨m, m', p, p', rest, rfl, rfl, rfl, first, second⟩ := independent
  obtain ⟨trivial, bag⟩ := hosts
  -- the first firing, at the configuration
  have bagFirst : C.present.val.map Prod.fst = m.map encode + (m' + rest).map encode := by
    rw [← Multiset.map_add, ← add_assoc]
    exact bag
  obtain ⟨I, sel, restI, inI, readI, tellI, checksI, selReadI, nodupI, insideI, labelsI, madeNodupI, freshI,
    madeLabelsI, takesI, makesI⟩ := exists_choice compiled first C.present bagFirst C.present
  -- the second firing, at the occurrences the first does not take
  have bagSecond : (C.present \ sel.taken.toFinset).val.map Prod.fst =
      m'.map encode + (restI + rest.map encode) := by
    have whole := bagOf_split Prod.fst (C := C) nodupI fun o member => insideI o (List.mem_toFinset.mp member)
    rw [bag, labelsI, Multiset.map_add, Multiset.map_add, ← takesI] at whole
    have cancelled : ((I.take : List Expr) : Multiset Expr) + (restI + m'.map encode + rest.map encode) =
        (I.take : Multiset Expr) + (C.present \ sel.taken.toFinset).val.map Prod.fst := by
      rw [← whole]
      abel
    have restIs := add_left_cancel cancelled
    rw [← restIs]
    abel
  obtain ⟨J, sel', restJ, inJ, readJ, tellJ, checksJ, selReadJ, nodupJ, insideJ, labelsJ, madeNodupJ, freshJ,
    madeLabelsJ, takesJ, makesJ⟩ := exists_choice compiled second (C.present \ sel.taken.toFinset) bagSecond
      (C.present ∪ sel.made.toFinset)
  have insideJ' : ∀ o ∈ sel'.taken, o ∈ C.present ∧ o ∉ sel.taken := fun o member => by
    obtain ⟨present, notTaken⟩ := Finset.mem_sdiff.mp (insideJ o member)
    exact ⟨present, fun taken => notTaken (List.mem_toFinset.mpr taken)⟩
  have freshJ' : ∀ o ∈ sel'.made, o ∉ C.present ∧ o ∉ sel.made := fun o member => by
    have outside := freshJ o member
    exact ⟨fun present => outside (Finset.mem_union_left _ present),
      fun made => outside (Finset.mem_union_right _ (List.mem_toFinset.mpr made))⟩
  have noRead : ∀ {sel'' : Selection Occ}, sel''.read = [] → ∀ {D : Conf},
      ∀ o ∈ sel''.read, o ∈ D.present ∧ o ∉ sel''.taken :=
    fun none _ o member => by rw [none] at member; exact absurd member List.not_mem_nil
  have tellsTrivial : ∀ {K : RuleInstance Expr}, K.tell = [] → Trivial K.tell :=
    fun none e member => by rw [none] at member; exact absurd member List.not_mem_nil
  have checksTrivial : ∀ {K : RuleInstance Expr}, K.checks = [] → ∀ c ∈ K.checks, ∃ t, c = .equal t t :=
    fun none c member => by rw [none] at member; exact absurd member List.not_mem_nil
  -- admissions
  have validI : sel.Valid ground Prod.fst I C :=
    valid_of_choice Prod.fst trivial (tellsTrivial tellI) (checksTrivial checksI) nodupI insideI labelsI
      (noRead selReadI) (by rw [selReadI, readI, List.map_nil]) madeNodupI freshI madeLabelsI
  have validJ : sel'.Valid ground Prod.fst J C :=
    valid_of_choice Prod.fst trivial (tellsTrivial tellJ) (checksTrivial checksJ) nodupJ
      (fun o member => (insideJ' o member).1) labelsJ (noRead selReadJ) (by rw [selReadJ, readJ, List.map_nil])
      madeNodupJ
      (fun o member => (freshJ' o member).1) madeLabelsJ
  have validJAfter : sel'.Valid ground Prod.fst J (sel.result Prod.fst I C) :=
    valid_of_choice Prod.fst (guards_of_valid Prod.fst validI).2.2 (tellsTrivial tellJ) (checksTrivial checksJ)
      nodupJ
      (fun o member => by
        show o ∈ fire C.present (sel.commit (T := Expr))
        rw [mem_fire]
        exact .inl ⟨(insideJ' o member).1, fun taken => (insideJ' o member).2 (List.mem_toFinset.mp taken)⟩)
      labelsJ (noRead selReadJ) (by rw [selReadJ, readJ, List.map_nil]) madeNodupJ
      (fun o member => by
        show o ∉ fire C.present (sel.commit (T := Expr))
        rw [mem_fire]
        rintro (⟨present, -⟩ | made)
        · exact (freshJ' o member).1 present
        · exact (freshJ' o member).2 (List.mem_toFinset.mp made))
      madeLabelsJ
  have validIAfter : sel.Valid ground Prod.fst I (sel'.result Prod.fst J C) :=
    valid_of_choice Prod.fst (guards_of_valid Prod.fst validJ).2.2 (tellsTrivial tellI) (checksTrivial checksI)
      nodupI
      (fun o member => by
        show o ∈ fire C.present (sel'.commit (T := Expr))
        rw [mem_fire]
        exact .inl ⟨insideI o member, fun taken => (insideJ' o (List.mem_toFinset.mp taken)).2 member⟩)
      labelsI (noRead selReadI) (by rw [selReadI, readI, List.map_nil]) madeNodupI
      (fun o member => by
        show o ∉ fire C.present (sel'.commit (T := Expr))
        rw [mem_fire]
        rintro (⟨present, -⟩ | made)
        · exact freshI o member present
        · exact (freshJ' o (List.mem_toFinset.mp made)).2 member)
      madeLabelsI
  -- hosting of the results
  have hostsFirst : Hosts (m + (m' + rest)) C := ⟨trivial, by rw [← add_assoc]; exact bag⟩
  have hostsSecond : Hosts (m' + (m + rest)) C := ⟨trivial, by
    have same : m' + (m + rest) = m + m' + rest := by abel
    rw [same]
    exact bag⟩
  have afterI := hosts_result hostsFirst validI readI takesI makesI
  have afterJ := hosts_result hostsSecond validJ readJ takesJ makesJ
  have afterI' : Hosts (m' + (p + rest)) (sel.result Prod.fst I C) := by
    have same : m' + (p + rest) = p + (m' + rest) := by abel
    rw [same]
    exact afterI
  have afterJ' : Hosts (m + (p' + rest)) (sel'.result Prod.fst J C) := by
    have same : m + (p' + rest) = p' + (m + rest) := by abel
    rw [same]
    exact afterJ
  have bothIJ := hosts_result afterI' validJAfter readJ takesJ makesJ
  have bothJI := hosts_result afterJ' validIAfter readI takesI makesI
  refine ⟨AnnotatedRuns.Firing.ofPlain (I, sel), AnnotatedRuns.Firing.ofPlain (J, sel'), inI, inJ,
    (AnnotatedRuns.firstOrder_independent_iff ground Prod.fst).mpr
      ⟨(AnnotatedRuns.Firing.valid_ofPlain_iff ground Prod.fst (I, sel) C).mpr validI,
        (AnnotatedRuns.Firing.valid_ofPlain_iff ground Prod.fst (J, sel') C).mpr validJ,
        (AnnotatedRuns.Firing.valid_ofPlain_iff ground Prod.fst (J, sel') _).mpr validJAfter,
        (AnnotatedRuns.Firing.valid_ofPlain_iff ground Prod.fst (I, sel) _).mpr validIAfter⟩,
    ?_, ?_, p' + (p + rest), bothIJ, ?_⟩
  · have same : p + m' + rest = p + (m' + rest) := add_assoc _ _ _
    rw [same]
    exact afterI
  · have same : m + p' + rest = p' + (m + rest) := by abel
    rw [same]
    exact afterJ
  · have same : p' + (p + rest) = p + (p' + rest) := by abel
    rw [same]
    exact bothJI

/-- **The bag hosting preserves the interchange of independent source steps** on the first-order step, in the sense
of `Hosting.Measures`. -/
theorem preservesInterchange (compiled : compile language = .ok program) {a b b' : Multiset Pattern}
    (independent : IndependentSteps relEnv language a b b') {C : Conf} (hosts : Hosts a C) :
    PreservesInterchange (AnnotatedRuns.firstOrder ground Prod.fst).toStep Hosts
      (AnnotatedRuns.firstOrderTransport ground Prod.fst) b b' C := by
  obtain ⟨f, g, -, -, independentFirings, hostsB, hostsB', -⟩ := interchange compiled independent hosts
  obtain ⟨admittedF, admittedG, -, -⟩ :=
    (AnnotatedRuns.firstOrder_independent_iff ground Prod.fst).mp independentFirings
  exact ⟨f, g, independentFirings, ⟨admittedF, hostsB⟩, ⟨admittedG, hostsB'⟩⟩

/-! ## Controls -/

namespace Controls

open BagRewritesOnTheStep.Controls (race race_compiles race_steps token leftWon rightWon)

theorem token_step (relEnv : RelationEnv) (won : Pattern) (wins : won = leftWon ∨ won = rightWon) :
    BagStep relEnv race {token} {won} :=
  ⟨[token], [won], rfl, rfl, (race_steps (relEnv := relEnv) (bag [won])).mpr (by
    rcases wins with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl)⟩

/-- **Control: on two tokens, the two rules of `race` are independent steps**, and the bag hosting preserves their
interchange at every configuration that hosts the two tokens. -/
theorem race_two_tokens (relEnv : RelationEnv) :
    IndependentSteps relEnv race ({token} + {token} + 0) ({leftWon} + {token} + 0) ({token} + {rightWon} + 0) ∧
      ∀ C : Conf, Hosts ({token} + {token} + 0) C →
        PreservesInterchange (AnnotatedRuns.firstOrder ground Prod.fst).toStep Hosts
          (AnnotatedRuns.firstOrderTransport ground Prod.fst) ({leftWon} + {token} + 0)
          ({token} + {rightWon} + 0) C := by
  have independent : IndependentSteps relEnv race ({token} + {token} + 0) ({leftWon} + {token} + 0)
      ({token} + {rightWon} + 0) :=
    ⟨{token}, {token}, {leftWon}, {rightWon}, 0, rfl, rfl, rfl, token_step relEnv leftWon (.inl rfl),
      token_step relEnv rightWon (.inr rfl)⟩
  obtain ⟨program, compiled⟩ := race_compiles
  exact ⟨independent, fun _ hosts => preservesInterchange compiled independent hosts⟩

/-- **Control: on one token, every firing that completes either rule of `race` takes the one occurrence**, so no
interchange of the two steps is preserved, in the first-order transport or any other. Both are source steps. -/
theorem race_one_token (relEnv : RelationEnv) {C : Conf} (hosts : Hosts {token} C)
    (T : Interface.Transport (AnnotatedRuns.firstOrder ground Prod.fst).toStep) :
    BagStep relEnv race {token} {leftWon} ∧ BagStep relEnv race {token} {rightWon} ∧
      ¬ PreservesInterchange (AnnotatedRuns.firstOrder ground Prod.fst).toStep Hosts T {leftWon} {rightWon} C := by
  obtain ⟨o, present, labelled⟩ : ∃ o ∈ C.present, o.1 = encode token := by
    have inside : encode token ∈ bagOf Prod.fst C := by
      rw [hosts.2]
      exact Multiset.mem_map_of_mem _ (Multiset.mem_singleton_self _)
    obtain ⟨o, member, labelled⟩ := Multiset.mem_map.mp inside
    exact ⟨o, Finset.mem_val.mp member, labelled⟩
  have takes : ∀ won : Pattern, won ≠ token →
      ∀ (f : AnnotatedRuns.Firing Expr Unit Occ)
        (admitted : (AnnotatedRuns.firstOrder ground Prod.fst).toStep.Admits (s := C) f),
        Hosts {won} ((AnnotatedRuns.firstOrder ground Prod.fst).toStep.result (s := C) f admitted) →
          o ∈ ((AnnotatedRuns.firstOrder ground Prod.fst).toStep.selection (s := C) f).taken := by
    intro won other f _ after
    by_contra kept
    have stays : o ∈ (f.result Prod.fst C).present := by
      show o ∈ fire C.present (f.selection.commit (T := Expr))
      rw [mem_fire]
      exact .inl ⟨present, fun taken => kept (List.mem_toFinset.mp taken)⟩
    have labelIn : o.1 ∈ bagOf Prod.fst (f.result Prod.fst C) :=
      Multiset.mem_map_of_mem _ (Finset.mem_val.mpr stays)
    have onlyWon : bagOf Prod.fst (f.result Prod.fst C) = ({won} : Multiset Pattern).map encode := after.2
    rw [onlyWon, labelled] at labelIn
    simp only [Multiset.map_singleton, Multiset.mem_singleton] at labelIn
    exact other (encode_injective labelIn).symm
  refine ⟨token_step relEnv leftWon (.inl rfl), token_step relEnv rightWon (.inr rfl), ?_⟩
  exact not_preservesInterchange_of_common_take _ Hosts T (takes leftWon (by simp [leftWon, token]))
    (takes rightWon (by simp [rightWon, token]))

end Controls

#print axioms valid_of_choice
#print axioms exists_hosts
#print axioms hosts_result
#print axioms bagStep_frame
#print axioms independentSteps_steps
#print axioms interchange
#print axioms preservesInterchange
#print axioms Controls.race_two_tokens
#print axioms Controls.race_one_token

end Mettapedia.GSLT.Compilation.Hosting.BagInterchange
