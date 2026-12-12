module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.FirstOrderNames
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.FirstOrderIndependence
public import Mettapedia.OSLF.Framework.GSLTTypeSynthesis

/-!
# A ledger store over ground atoms

The layer shared by the hostings whose atoms are terms of the source: the first-order step over ground atoms, where
the identity is the only solution and equal means identical (`ground`), with the ledger of issued names
(`NamesOnTheStep.withLedger`) under the issuing discipline, no predicate query, and a predicate on the rules of the
hosting (`store`). Its firings take, read and make atoms, without tells or checks (`rule`).

* **Reading admission**: an admitted firing takes present occurrences labelled by its take patterns (`taken_labels`,
  `taken_present`), reads present occurrences it does not take (`read_labels`, `read_present`, `read_not_taken`) and
  makes absent ones (`made_absent`); the equations stay trivial (`equations_after`); the result's occurrences and
  ledger are read off the selection (`mem_present_after`, `ledger_after`).
* **Admitting a firing of occurrences** (`admits_occurrences`), at a state whose equations are trivial and whose hidden
  names are issued, when it writes nothing hidden beyond what it takes, reads and issues.
* **Enumerations** of a state (`Enumerates`): the occurrences after a firing are those it makes, then those it leaves
  (`occurrences_after`). A ledger and a list of occurrences make a state with no knowledge, which they enumerate
  (`stateOf`, `enumerates_stateOf`).
* **The transport of the store** (`transport`): the first-order step's, with one ledger, under any rules. Diamonds
  close whenever both orders are admitted (`transport_closes`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Ledger

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Transport)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GuardFreeProcessOrders (SameUpTo)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (Enabled fire mem_fire)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)

variable {T : Type} [DecidableEq T] {N : Type}

/-! ## Atoms, the step and its ledger -/

/-- Atoms are ground: the identity is the only solution, and equal means identical. -/
def ground (T : Type) : SubstitutionAction T Unit where
  E := Eq
  equivalence := ⟨fun _ => rfl, fun same => same.symm, fun first second => first.trans second⟩
  apply := fun _ P => P
  identity := ()
  compose := fun _ _ => ()
  apply_identity := fun _ => rfl
  apply_compose := fun _ _ _ => rfl
  preserves := fun _ _ _ same => same

/-- An occurrence: its atom and a copy number. -/
abbrev Occ (T : Type) := T × ℕ
abbrev Conf (T : Type) := Configuration T (Occ T)
abbrev Fir (T : Type) := AnnotatedRuns.Firing T Unit (Occ T)

/-- **The first-order step over atoms.** -/
abbrev base (T : Type) [DecidableEq T] := (AnnotatedRuns.firstOrder (ground T) (Prod.fst : Occ T → T)).toStep

/-- The naming of the step: the hidden names of its atoms. -/
abbrev naming (hidden : T → Set N) : Mentions (base T) N := firstOrderMentions (ground T) Prod.fst hidden

abbrev Disc (T N : Type) [DecidableEq T] := Discipline (Conf T) (fun _ => Fir T) N

/-- A rule instance that takes, reads and makes atoms, without tells or checks. -/
def rule (take read produce : List T) : RuleInstance T := ⟨take, read, [], [], produce⟩

/-- **The discipline**: the ledger's issuing, no query, and the rules of a hosting with the names each issues. -/
abbrev disciplined (hidden : T → Set N) (Rules : RuleInstance T → List N → Prop) : Disc T N :=
  fun s issued f fresh => Issues (naming hidden) s issued f fresh ∧ f.queries = [] ∧ Rules f.rule fresh

/-- **The store**: the step over atoms with the ledger of issued names. -/
abbrev store (hidden : T → Set N) (Rules : RuleInstance T → List N → Prop) :=
  withLedger (base T) (disciplined hidden Rules)

/-- A state of the store: a configuration of atoms and the names it has issued. -/
abbrev State (T N : Type) := Conf T × Set N

/-- **The store as a system**: its admitted firings. -/
def target (hidden : T → Set N) (Rules : RuleInstance T → List N → Prop) : GSLT :=
  equalityGSLT (State T N) fun σ σ' => ∃ (f : Fir T × List N) (admitted : (store hidden Rules).Admits (s := σ) f),
    (store hidden Rules).result (s := σ) f admitted = σ'

theorem checksUses (hidden : T → Set N) (Rules : RuleInstance T → List N → Prop) :
    ChecksUses (naming hidden) (disciplined hidden Rules) :=
  fun _ _ _ _ discipline => discipline.1.2.2

theorem issuesFresh (hidden : T → Set N) (Rules : RuleInstance T → List N → Prop) :
    IssuesFresh (disciplined hidden Rules) :=
  fun _ _ _ _ discipline => ⟨discipline.1.1, discipline.1.2.1⟩

/-! ## Reading admission -/

section Reading

variable {hidden : T → Set N} {Rules : RuleInstance T → List N → Prop}

theorem valid_of {σ : State T N} {f : Fir T × List N} (admitted : (store hidden Rules).Admits (s := σ) f) :
    f.1.selection.Valid (ground T) Prod.fst f.1.rule σ.1 :=
  (show f.1.Valid (ground T) Prod.fst σ.1 from admitted.1).firing

theorem rules_of {σ : State T N} {f : Fir T × List N} (admitted : (store hidden Rules).Admits (s := σ) f) :
    Rules f.1.rule f.2 :=
  admitted.2.2.2

theorem mem_present_after {σ : State T N} {f : Fir T × List N} (admitted : (store hidden Rules).Admits (s := σ) f)
    {o : Occ T} : o ∈ ((store hidden Rules).result (s := σ) f admitted).1.present ↔
      (o ∈ σ.1.present ∧ o ∉ f.1.selection.taken) ∨ o ∈ f.1.selection.made := by
  change o ∈ fire σ.1.present (f.1.selection.commit (T := T)) ↔ _
  rw [mem_fire]
  simp [Selection.commit]

theorem ledger_after {σ : State T N} {f : Fir T × List N} (admitted : (store hidden Rules).Admits (s := σ) f)
    {n : N} : n ∈ ((store hidden Rules).result (s := σ) f admitted).2 ↔ n ∈ σ.2 ∨ n ∈ f.2 := Iff.rfl

omit [DecidableEq T] in
theorem labels_of_forall₂ : ∀ {patterns : List T} {selected : List (Occ T)},
    List.Forall₂ (fun p (o : Occ T) => p = o.1) patterns selected → selected.map Prod.fst = patterns
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons head tail => by rw [List.map_cons, labels_of_forall₂ tail, head]

theorem taken_labels {σ : State T N} {f : Fir T × List N} (admitted : (store hidden Rules).Admits (s := σ) f) :
    f.1.selection.taken.map Prod.fst = f.1.rule.take := by
  obtain ⟨u, solved⟩ := (valid_of admitted).consistent
  exact labels_of_forall₂ (Selection.models_problem (ground T) (valid_of admitted) solved).2.1

theorem read_labels {σ : State T N} {f : Fir T × List N} (admitted : (store hidden Rules).Admits (s := σ) f) :
    f.1.selection.read.map Prod.fst = f.1.rule.read := by
  obtain ⟨u, solved⟩ := (valid_of admitted).consistent
  exact labels_of_forall₂ (Selection.models_problem (ground T) (valid_of admitted) solved).2.2.1

theorem made_labels {σ : State T N} {f : Fir T × List N} (admitted : (store hidden Rules).Admits (s := σ) f) :
    f.1.selection.made.map Prod.fst = f.1.rule.produce :=
  (valid_of admitted).outputs

theorem taken_present {σ : State T N} {f : Fir T × List N} (admitted : (store hidden Rules).Admits (s := σ) f)
    {o : Occ T} (member : o ∈ f.1.selection.taken) : o ∈ σ.1.present :=
  (valid_of admitted).occurrences.taken_subset (show o ∈ f.1.selection.taken.toFinset from List.mem_toFinset.mpr member)

theorem read_present {σ : State T N} {f : Fir T × List N} (admitted : (store hidden Rules).Admits (s := σ) f)
    {o : Occ T} (member : o ∈ f.1.selection.read) : o ∈ σ.1.present :=
  (valid_of admitted).occurrences.kept_subset (show o ∈ f.1.selection.read.toFinset from List.mem_toFinset.mpr member)

/-- **A read occurrence is not taken.** -/
theorem read_not_taken {σ : State T N} {f : Fir T × List N} (admitted : (store hidden Rules).Admits (s := σ) f)
    {o : Occ T} (member : o ∈ f.1.selection.read) : o ∉ f.1.selection.taken := fun taken =>
  Finset.disjoint_left.mp (valid_of admitted).occurrences.apart
    (show o ∈ f.1.selection.taken.toFinset from List.mem_toFinset.mpr taken)
    (show o ∈ f.1.selection.read.toFinset from List.mem_toFinset.mpr member)

theorem made_absent {σ : State T N} {f : Fir T × List N} (admitted : (store hidden Rules).Admits (s := σ) f)
    {o : Occ T} (member : o ∈ f.1.selection.made) : o ∉ σ.1.present :=
  Finset.disjoint_left.mp (valid_of admitted).occurrences.fresh
    (show o ∈ f.1.selection.made.toFinset from List.mem_toFinset.mpr member)

/-- **The equations after a firing are trivial**: ground atoms solve only identical sides. -/
theorem equations_after {σ : State T N} {f : Fir T × List N} (admitted : (store hidden Rules).Admits (s := σ) f) :
    ∀ e ∈ ((store hidden Rules).result (s := σ) f admitted).1.equations, e.1 = e.2 := by
  obtain ⟨u, solved⟩ := (valid_of admitted).consistent
  exact fun e member => solved e member

omit [DecidableEq T] in
theorem equations_self : ∀ {l : List (Occ T)} {e : Equation T},
    e ∈ Selection.equations Prod.fst (l.map Prod.fst) l → e.1 = e.2
  | [], _, member => by simp [Selection.equations] at member
  | _ :: _, _, member => by
      simp only [List.map_cons, Selection.equations, List.zipWith_cons_cons, List.mem_cons] at member
      rcases member with here | later
      · subst here
        rfl
      · exact equations_self later

/-- **Admitting a firing of the store** that takes, reads and makes atoms. -/
theorem admits_of {σ : State T N} {r : RuleInstance T} {sel : Selection (Occ T)} {fresh : List N}
    (takenDistinct : sel.taken.Nodup) (madeDistinct : sel.made.Nodup)
    (takes : r.take = sel.taken.map Prod.fst) (reads : r.read = sel.read.map Prod.fst)
    (outputs : sel.made.map Prod.fst = r.produce)
    (enabled : Enabled Prod.fst σ.1.present (sel.commit (T := T)))
    (knowledge : ∀ e ∈ σ.1.equations, e.1 = e.2) (noTells : r.tell = []) (noChecks : r.checks = [])
    (discipline : disciplined hidden Rules σ.1 σ.2 ⟨r, [], sel⟩ fresh) :
    (store hidden Rules).Admits (s := σ) (⟨r, [], sel⟩, fresh) := by
  refine ⟨PredicateQueryAdmission.regionValid_nil_iff.mpr
    ⟨takenDistinct, madeDistinct, by rw [takes, List.length_map], by rw [reads, List.length_map],
      outputs, enabled, ⟨(), ?_⟩, ?_⟩, discipline⟩
  · intro e member
    simp only [Selection.problem, List.mem_append, noTells, List.not_mem_nil, or_false] at member
    rcases member with (old | taken) | read
    · exact knowledge e old
    · rw [takes] at taken
      exact equations_self taken
    · rw [reads] at read
      exact equations_self read
  · intro c member
    rw [noChecks] at member
    exact absurd member List.not_mem_nil

/-- **Admitting a firing of occurrences** at a state whose equations are trivial and whose hidden names are issued:
it takes present occurrences, reads present occurrences it does not take, makes absent ones, issues new names, and
writes nothing hidden beyond what it takes, reads and issues. -/
theorem admits_occurrences {σ : State T N} (knowledge : ∀ e ∈ σ.1.equations, e.1 = e.2)
    (invariant : Invariant (naming hidden) σ) {take read produce : List T} {taken kept made : List (Occ T)}
    {fresh : List N} (takenDistinct : taken.Nodup) (madeDistinct : made.Nodup)
    (takes : taken.map Prod.fst = take) (reads : kept.map Prod.fst = read) (outputs : made.map Prod.fst = produce)
    (takenIn : ∀ o ∈ taken, o ∈ σ.1.present) (keptIn : ∀ o ∈ kept, o ∈ σ.1.present)
    (apart : ∀ o ∈ kept, o ∉ taken) (madeOut : ∀ o ∈ made, o ∉ σ.1.present)
    (nodup : fresh.Nodup) (unissued : ∀ n ∈ fresh, n ∉ σ.2)
    (writes : ∀ P ∈ produce, ∀ n ∈ hidden P, n ∈ fresh ∨ ∃ S ∈ take ++ read, n ∈ hidden S)
    (rules : Rules (rule take read produce) fresh) :
    (store hidden Rules).Admits (s := σ) (⟨rule take read produce, [], ⟨taken, kept, made⟩⟩, fresh) := by
  have issuedOf : ∀ S ∈ take ++ read, ∀ n ∈ hidden S, n ∈ σ.2 := by
    intro S member n hid
    rcases List.mem_append.mp member with inTake | inRead
    · rw [← takes] at inTake
      obtain ⟨o, inTaken, rfl⟩ := List.mem_map.mp inTake
      exact invariant (Or.inr ⟨o, takenIn o inTaken, hid⟩)
    · rw [← reads] at inRead
      obtain ⟨o, inKept, rfl⟩ := List.mem_map.mp inRead
      exact invariant (Or.inr ⟨o, keptIn o inKept, hid⟩)
  refine admits_of (r := rule take read produce) (sel := ⟨taken, kept, made⟩) takenDistinct madeDistinct
    takes.symm reads.symm outputs ?_ knowledge rfl rfl ⟨⟨nodup, unissued, ?_⟩, rfl, rules⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro o member
      exact takenIn o (List.mem_toFinset.mp member)
    · intro o member
      exact keptIn o (List.mem_toFinset.mp member)
    · rw [Finset.disjoint_left]
      intro o inTaken inKept
      exact apart o (List.mem_toFinset.mp inKept) (List.mem_toFinset.mp inTaken)
    · rw [Finset.disjoint_left]
      intro o member
      exact madeOut o (List.mem_toFinset.mp member)
    · simp [Selection.commit]
  · intro n member
    rcases mem_firingNames.mp member with ⟨S, inTake, hid⟩ | ⟨S, inRead, hid⟩ | ⟨e, inTell, -⟩ |
      ⟨S, inProduce, hid⟩
    · exact Set.mem_union_left _ (issuedOf S (List.mem_append_left _ inTake) n hid)
    · exact Set.mem_union_left _ (issuedOf S (List.mem_append_right _ inRead) n hid)
    · exact absurd inTell List.not_mem_nil
    · rcases writes S inProduce n hid with new | ⟨S', inBoth, hid'⟩
      · exact Set.mem_union_right _ new
      · exact Set.mem_union_left _ (issuedOf S' inBoth n hid')

end Reading

/-! ## Fresh copies -/

/-- **A copy number above every copy** of a state. -/
def freshCopy (σ : State T N) : ℕ := σ.1.present.sup Prod.snd + 1

omit [DecidableEq T] in
theorem absent_of_freshCopy {σ : State T N} {P : T} {k : ℕ} (above : freshCopy σ ≤ k) :
    (P, k) ∉ σ.1.present := fun present => by
  have bounded : k ≤ σ.1.present.sup Prod.snd := Finset.le_sup (f := Prod.snd) present
  unfold freshCopy at above
  omega

/-! ## Enumerations -/

/-- Lists that enumerate the ledger and the occurrences of a state, each once. -/
structure Enumerates (σ : State T N) (names : List N) (occurrences : List (Occ T)) : Prop where
  names_nodup : names.Nodup
  mem_names : ∀ n, n ∈ names ↔ n ∈ σ.2
  occurrences_nodup : occurrences.Nodup
  mem_occurrences : ∀ o, o ∈ occurrences ↔ o ∈ σ.1.present

omit [DecidableEq T] in
/-- **Two enumerations of a state are permutations of each other.** -/
theorem Enumerates.perm {σ : State T N} {names names' : List N} {occurrences occurrences' : List (Occ T)}
    (first : Enumerates σ names occurrences) (second : Enumerates σ names' occurrences') :
    names.Perm names' ∧ occurrences.Perm occurrences' :=
  ⟨(List.perm_ext_iff_of_nodup first.names_nodup second.names_nodup).mpr
      fun n => (first.mem_names n).trans (second.mem_names n).symm,
    (List.perm_ext_iff_of_nodup first.occurrences_nodup second.occurrences_nodup).mpr
      fun o => (first.mem_occurrences o).trans (second.mem_occurrences o).symm⟩

omit [DecidableEq T] in
/-- **Every state with a finite ledger is enumerated.** -/
theorem exists_enumerates {σ : State T N} (finite : σ.2.Finite) : ∃ names occurrences, Enumerates σ names occurrences :=
  ⟨finite.toFinset.toList, σ.1.present.toList, ⟨Finset.nodup_toList _, fun n => by simp,
    Finset.nodup_toList _, fun o => by simp⟩⟩

/-- **The state of a ledger and occurrences**, with no knowledge. -/
def stateOf (names : List N) (occurrences : List (Occ T)) : State T N :=
  (⟨[], occurrences.toFinset⟩, {n | n ∈ names})

theorem enumerates_stateOf {names : List N} {occurrences : List (Occ T)} (namesNodup : names.Nodup)
    (occurrencesNodup : occurrences.Nodup) : Enumerates (stateOf names occurrences) names occurrences :=
  ⟨namesNodup, fun _ => Iff.rfl, occurrencesNodup, fun _ => List.mem_toFinset.symm⟩

section Firing

variable {hidden : T → Set N} {Rules : RuleInstance T → List N → Prop} {σ : State T N} {f : Fir T × List N}

/-- **The occurrences after a firing**: those it makes, then those it leaves. -/
theorem occurrences_after (admitted : (store hidden Rules).Admits (s := σ) f) {names : List N}
    {occurrences : List (Occ T)} (enumerates : Enumerates σ names occurrences) {names' : List N}
    (namesNodup : names'.Nodup) (memNames : ∀ n, n ∈ names' ↔ n ∈ σ.2 ∨ n ∈ f.2) :
    occurrences.Perm (f.1.selection.taken ++ occurrences.filter fun o => o ∉ f.1.selection.taken) ∧
      Enumerates ((store hidden Rules).result (s := σ) f admitted) names'
        (f.1.selection.made ++ occurrences.filter fun o => o ∉ f.1.selection.taken) := by
  have valid := valid_of admitted
  have restNodup := enumerates.occurrences_nodup.filter (fun o => decide (o ∉ f.1.selection.taken))
  refine ⟨(List.perm_ext_iff_of_nodup enumerates.occurrences_nodup ?_).mpr fun o => ?_, namesNodup,
    fun n => (memNames n).trans (ledger_after admitted).symm, ?_, fun o => ?_⟩
  · refine List.nodup_append.mpr ⟨valid.take_distinct, restNodup, fun first firstIn second secondIn same => ?_⟩
    subst same
    simp only [List.mem_filter, decide_eq_true_eq] at secondIn
    exact secondIn.2 firstIn
  · simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro inOccurrences
      by_cases taken : o ∈ f.1.selection.taken
      · exact .inl taken
      · exact .inr ⟨inOccurrences, taken⟩
    · rintro (taken | ⟨inOccurrences, _⟩)
      · exact (enumerates.mem_occurrences o).mpr (taken_present admitted taken)
      · exact inOccurrences
  · refine List.nodup_append.mpr ⟨valid.output_distinct, restNodup, fun first firstIn second secondIn same => ?_⟩
    subst same
    simp only [List.mem_filter, decide_eq_true_eq] at secondIn
    exact made_absent admitted firstIn ((enumerates.mem_occurrences first).mp secondIn.1)
  · rw [mem_present_after admitted]
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, enumerates.mem_occurrences]
    tauto

/-- **The labels before a firing**: the taken atoms beside the atoms of the occurrences it leaves. -/
theorem labels_before (admitted : (store hidden Rules).Admits (s := σ) f) {occurrences : List (Occ T)}
    (perm : occurrences.Perm (f.1.selection.taken ++ occurrences.filter fun o => o ∉ f.1.selection.taken)) :
    (occurrences.map Prod.fst).Perm
      (f.1.rule.take ++ (occurrences.filter fun o => o ∉ f.1.selection.taken).map Prod.fst) := by
  rw [← taken_labels admitted, ← List.map_append]
  exact perm.map Prod.fst

/-- **The labels after a firing**: the made atoms beside the atoms of the occurrences it leaves. -/
theorem labels_after (admitted : (store hidden Rules).Admits (s := σ) f) (occurrences : List (Occ T)) :
    (f.1.selection.made ++ occurrences.filter fun o => o ∉ f.1.selection.taken).map Prod.fst =
      f.1.rule.produce ++ (occurrences.filter fun o => o ∉ f.1.selection.taken).map Prod.fst := by
  rw [List.map_append, made_labels admitted]

/-- **Every admitted firing keeps the hidden names issued.** -/
theorem invariant_after (admitted : (store hidden Rules).Admits (s := σ) f) (invariant : Invariant (naming hidden) σ) :
    Invariant (naming hidden) ((store hidden Rules).result (s := σ) f admitted) :=
  invariant_result (checksUses hidden Rules) f admitted invariant

/-- **A firing issues names new to the ledger and to every atom.** -/
theorem issued_fresh (admitted : (store hidden Rules).Admits (s := σ) f) (invariant : Invariant (naming hidden) σ)
    {n : N} (member : n ∈ f.2) : n ∉ σ.2 ∧ ∀ o ∈ σ.1.present, n ∉ hidden o.1 := by
  have unissued := (issued_new (issuesFresh hidden Rules) f admitted invariant) n member
  exact ⟨unissued.2, fun o present inside => unissued.1 (Or.inr ⟨o, present, inside⟩)⟩

end Firing

/-! ## The transport of the store -/

section Transport

/-- The discipline reads the ledger, not the configuration. -/
theorem disciplined_congr {hidden : T → Set N} {Rules : RuleInstance T → List N → Prop} {C D : Conf T}
    {I J : Set N} {f : Fir T} {fresh : List N} (same : I = J) :
    disciplined hidden Rules C I f fresh ↔ disciplined hidden Rules D J f fresh := by
  subst same
  exact Iff.rfl

/-- **The transport of the store**, under any rules: states with the same solutions, occurrences and ledger are
isomorphic over the first-order step's isomorphism, and a firing moves and has residuals as itself. -/
def transport (hidden : T → Set N) (Rules : RuleInstance T → List N → Prop) : Transport (store hidden Rules) where
  Iso σ τ := PLift (SameUpTo (ground T) σ.1 τ.1 ∧ σ.2 = τ.2)
  toStateIso i := ⟨(AnnotatedRuns.sameStateIso (ground T) Prod.fst i.down.1).frame,
    (AnnotatedRuns.sameStateIso (ground T) Prod.fst i.down.1).knowledge,
    (AnnotatedRuns.sameStateIso (ground T) Prod.fst i.down.1).rename,
    (AnnotatedRuns.sameStateIso (ground T) Prod.fst i.down.1).present⟩
  refl σ := ⟨⟨GuardFreeProcessOrders.SameUpTo.refl (ground T) σ.1, rfl⟩⟩
  symm i := ⟨⟨AnnotatedRuns.sameUpTo_symm (ground T) i.down.1, i.down.2.symm⟩⟩
  trans i j := ⟨⟨GuardFreeProcessOrders.SameUpTo.trans (ground T) i.down.1 j.down.1, i.down.2.trans j.down.2⟩⟩
  Alike f f' := f = f'
  alike_equivalence _ := ⟨Eq.refl, Eq.symm, Eq.trans⟩
  selection_alike same := congrArg _ same
  admits_alike same := same ▸ Iff.rfl
  result_alike {σ} {f} _ same _ _ := by
    subst same
    exact ⟨⟨GuardFreeProcessOrders.SameUpTo.refl (ground T) _, rfl⟩⟩
  move _ f := f
  move_alike _ _ _ same := same
  move_refl _ := rfl
  move_trans _ _ _ := rfl
  move_symm _ _ := rfl
  selection_move _ f := (Interface.renameSelection_refl f.1.selection).symm
  admits_move i f := and_congr (AnnotatedRuns.Firing.valid_congr (ground T) Prod.fst i.down.1 (f := f.1)).symm
    (disciplined_congr i.down.2.symm)
  result_move i f _ := ⟨⟨f.1.result_congr (ground T) Prod.fst i.down.1, congrArg (· ∪ {n | n ∈ f.2}) i.down.2⟩⟩
  residual _ _ f := f
  selection_residual _ _ _ := rfl
  move_residual _ _ _ _ := rfl

/-- **Diamonds close in the store** whenever both orders are admitted: the first-order step's diamonds close, and the
two ledgers are one union. -/
theorem transport_closes (hidden : T → Set N) (Rules : RuleInstance T → List N → Prop) :
    (transport hidden Rules).Closes := by
  intro σ f g first second afterFirst afterSecond
  obtain ⟨same⟩ := AnnotatedRuns.firstOrder_closes (ground T) Prod.fst first.1 second.1 afterFirst.1 afterSecond.1
  exact ⟨⟨same.down, Set.union_right_comm _ _ _⟩⟩

end Transport

#print axioms read_not_taken
#print axioms admits_of
#print axioms admits_occurrences
#print axioms occurrences_after
#print axioms labels_before
#print axioms issued_fresh
#print axioms transport_closes

end Mettapedia.GSLT.Compilation.Hosting.Ledger
