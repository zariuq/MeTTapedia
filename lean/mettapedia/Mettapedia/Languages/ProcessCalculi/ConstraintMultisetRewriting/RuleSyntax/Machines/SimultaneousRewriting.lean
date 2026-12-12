module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.TestedRewriting
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Every

/-!
# `every` on states that read as bags: all matches at once

`JointFirings.Every` defines `every` over a set of rules: a bag of matches, jointly admitted with the guards of
each member at its own information, within the rules, each match once, every match (`Bag.AdmitsEvery`). At the
one first-order frame, for a program of the tested fragment, at a state that reads as rows, this module says
what that step is.

## Every match at once

A **planned match** (`Planned`) is a rule at one of its sites in the program, an instantiation and the taken
and read occurrences. Given a list of planned matches that are matches (`Matches`), **complete** (every match
by occurrences, at every site, has the key of one) and with distinct keys:

* `every_of_matches`: when no occurrence is taken by two of them and no match reads an occurrence another
  takes, **`every` has a step**: the bag of the planned matches, each opened beyond the state and beyond the
  others (`layout`), with fresh made identities;
* `every_result`: **every step of `every` there leads to a state that reads as the rows taken by no match,
  beside the instances of the made rows of every match** (`simultaneous`).

Absences and counts are read at the entry state, by each member at its own information: no member sees what
another makes or takes.

## When two matches conflict, `every` has no step

`no_every_of_conflict`, over every frame action: two admitted firings with different keys, the second taking
a row the first takes or reads, leave no bag admitted as `every`. Completeness puts both in every such bag,
and the joint commit refuses them together.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines

open Mettapedia.Logic.LP
open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled fire mem_fire)
open OneFrame (frames ext)
open NamesOnTheStep (Expr)
open Presentation (exists_fresh)
open Presentation.Schematic
open JointFirings (Member Bag Realized realized_nil realized_cons firingKey)

universe uO uT uH uE uOcc uObj

/-! ## Conflicting matches -/

section Conflict

variable {Obj : Type uObj} {Tm' : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  (X' : Frames Tm' Hom) {O : Type uOcc} [DecidableEq O] {E' : Extensions.{uObj, uH, uE} Hom}
  {P : Program Tm'} {s : State Tm' O}

/-- **When two admitted matches conflict, `every` has no step**: the second takes a row that the first takes or
reads. -/
theorem no_every_of_conflict {Q : Set (Rule Tm')} {g g' : Firing O E' P s.frame} (inQ : g.rule ∈ Q)
    (inQ' : g'.rule ∈ Q) (admitted : g.Admits X' s) (admitted' : g'.Admits X' s)
    (differ : firingKey g ≠ firingKey g') {o : O} (takes : o ∈ g'.selection.taken)
    (touches : o ∈ g.selection.taken ∨ o ∈ g.selection.read) :
    ∀ f : Bag O E' P s.frame, ¬ f.AdmitsEvery X' s Q := by
  intro f every
  obtain ⟨m, inM, keyM⟩ := List.mem_map.mp (every.2.2.2 g inQ admitted)
  obtain ⟨m', inM', keyM'⟩ := List.mem_map.mp (every.2.2.2 g' inQ' admitted')
  have apart : m ≠ m' := fun same => differ (keyM.symm.trans ((congrArg Member.key same).trans keyM'))
  have takenM' : o ∈ m'.selection.taken := by
    have := congrArg (fun k => k.2.1) keyM'
    simp only [Member.key, firingKey] at this
    rw [this]
    exact takes
  have inJointTaken : o ∈ f.selection.taken := List.mem_flatMap.mpr ⟨m', inM', takenM'⟩
  rcases touches with taken | read
  · have takenM : o ∈ m.selection.taken := by
      have := congrArg (fun k => k.2.1) keyM
      simp only [Member.key, firingKey] at this
      rw [this]
      exact taken
    have nodup : (f.members.flatMap fun m => m.selection.taken).Nodup := every.1.1.2.1
    obtain ⟨-, pairwise⟩ := List.nodup_flatMap.mp nodup
    have : Std.Symm (Function.onFun List.Disjoint fun m : Member O E' P f.ext => m.selection.taken) :=
      ⟨fun _ _ h => h.symm⟩
    exact pairwise.forall inM inM' apart takenM takenM'
  · have readM : o ∈ m.selection.read := by
      have := congrArg (fun k => k.2.2) keyM
      simp only [Member.key, firingKey] at this
      rw [this]
      exact read
    have inJointRead : o ∈ f.selection.read := List.mem_flatMap.mpr ⟨m, inM, readM⟩
    exact Finset.disjoint_left.mp every.1.2.1.apart (List.mem_toFinset.mpr inJointTaken)
      (List.mem_toFinset.mpr inJointRead)

end Conflict

/-! ## Planned matches -/

variable {O : Type uO} {rules : List SRule}

/-- **A planned match**: a rule at one of its sites in the program, an instantiation of its unknowns, and
the taken and read occurrences. -/
structure Planned (O : Type uO) (rules : List SRule) where
  rule : SRule
  occurrence : (Program.ofList rules).Occurrences rule
  θ : ℕ → Expr
  taken : List O
  read : List O

namespace Planned

/-- The site of a planned match. -/
abbrev site (p : Planned O rules) : (Program.ofList rules).Site := p.occurrence.1

/-- The rule of a planned match is a rule of the program. -/
theorem member (p : Planned O rules) : p.rule ∈ rules :=
  Program.mem_ofList.mp ⟨p.occurrence.1, p.occurrence.2⟩

/-- What identifies a match: the site and the selected occurrences. -/
def key (p : Planned O rules) : (Program.ofList rules).Site × List O × List O := (p.site, p.taken, p.read)

/-- The instances of the made rows. -/
def produced (p : Planned O rules) : List Expr := p.rule.body.produce.map (inst p.θ)

/-- The member of a planned match, opened by `shift offset`, with the given made identities. -/
def toMember (p : Planned O rules) (offset : ℕ) (made : List O) :
    Member O E (Program.ofList rules) (a := PUnit.unit) PUnit.unit :=
  ⟨p.rule, p.occurrence, shift offset, ⟨p.taken, p.read, made⟩, []⟩

end Planned

/-- **The rows after every match at once**: the rows taken by no match, beside the made rows of every match. -/
noncomputable def simultaneous [DecidableEq O] (s : SState O) (rows : O → Expr) (ps : List (Planned O rules)) :
    Multiset Expr :=
  (s.present \ (ps.flatMap Planned.taken).toFinset).val.map rows +
    ((ps.flatMap Planned.produced : List Expr) : Multiset Expr)

/-- A bound beyond every unknown of every term of every rule. -/
def ruleBound (rules : List SRule) : ℕ := ((rules.flatMap Rule.terms).flatMap unknowns).foldr max 0 + 1

theorem lt_ruleBound {r : SRule} (inRules : r ∈ rules) {t : Tm} (inTerms : t ∈ r.terms) {x : ℕ}
    (vars : x ∈ Term.freeVars (σ := rowSig) t) : x < ruleBound rules := by
  have listed : x ∈ (rules.flatMap Rule.terms).flatMap unknowns :=
    List.mem_flatMap.mpr ⟨t, List.mem_flatMap.mpr ⟨r, inRules, inTerms⟩, mem_unknowns t vars⟩
  have := le_foldr_max listed
  unfold ruleBound
  omega

/-! ## Laying out the members -/

section Layout

variable [DecidableEq O] [Infinite O]

/-- **The members of planned matches**: the `i`-th opened by `shift (N + i * M)`, its made identities fresh,
apart from `used` and from those before. -/
noncomputable def layout (M : ℕ) : List (Planned O rules) → ℕ → Finset O →
    List (Member O E (Program.ofList rules) (a := PUnit.unit) PUnit.unit)
  | [], _, _ => []
  | p :: ps, N, used =>
      p.toMember N (exists_fresh used p.rule.body.produce.length).choose ::
        layout M ps (N + M) (used ∪ (exists_fresh used p.rule.body.produce.length).choose.toFinset)

theorem layout_keys (M : ℕ) :
    ∀ (ps : List (Planned O rules)) (N : ℕ) (used : Finset O),
      (layout M ps N used).map Member.key = ps.map Planned.key
  | [], _, _ => rfl
  | p :: ps, N, used => by
      simp only [layout, List.map_cons, layout_keys M ps]
      rfl

theorem layout_taken (M : ℕ) :
    ∀ (ps : List (Planned O rules)) (N : ℕ) (used : Finset O),
      (layout M ps N used).flatMap (fun m => m.selection.taken) = ps.flatMap Planned.taken
  | [], _, _ => rfl
  | p :: ps, N, used => by
      simp only [layout, List.flatMap_cons, layout_taken M ps]
      rfl

theorem layout_read (M : ℕ) :
    ∀ (ps : List (Planned O rules)) (N : ℕ) (used : Finset O),
      (layout M ps N used).flatMap (fun m => m.selection.read) = ps.flatMap Planned.read
  | [], _, _ => rfl
  | p :: ps, N, used => by
      simp only [layout, List.flatMap_cons, layout_read M ps]
      rfl

/-- Each member of the layout is a planned match opened at least at `N`, with fresh distinct made
identities of the right number. -/
theorem mem_layout (M : ℕ) :
    ∀ (ps : List (Planned O rules)) (N : ℕ) (used : Finset O) {m}, m ∈ layout M ps N used →
      ∃ p ∈ ps, ∃ k made, N ≤ k ∧ made.Nodup ∧ made.length = p.rule.body.produce.length ∧
        (∀ o ∈ made, o ∉ used) ∧ m = p.toMember k made
  | [], _, _, _, inside => absurd inside List.not_mem_nil
  | p :: ps, N, used, m, inside => by
      obtain ⟨nodup, length, fresh⟩ := (exists_fresh used p.rule.body.produce.length).choose_spec
      rcases List.mem_cons.mp inside with rfl | later
      · exact ⟨p, List.mem_cons_self, N, _, le_rfl, nodup, length, fresh, rfl⟩
      · obtain ⟨q, inQ, k, made, below, nodup', length', fresh', rfl⟩ := mem_layout M ps _ _ later
        exact ⟨q, List.mem_cons_of_mem _ inQ, k, made, by omega, nodup', length',
          fun o inMade inUsed => fresh' o inMade (Finset.mem_union_left _ inUsed), rfl⟩

/-- The made identities of the layout are distinct and apart from `used`. -/
theorem layout_made (M : ℕ) :
    ∀ (ps : List (Planned O rules)) (N : ℕ) (used : Finset O),
      ((layout M ps N used).flatMap fun m => m.selection.made).Nodup ∧
        ∀ o ∈ (layout M ps N used).flatMap (fun m => m.selection.made), o ∉ used
  | [], _, _ => ⟨List.nodup_nil, fun _ inside => absurd inside List.not_mem_nil⟩
  | p :: ps, N, used => by
      obtain ⟨nodup, -, fresh⟩ := (exists_fresh used p.rule.body.produce.length).choose_spec
      obtain ⟨restNodup, restFresh⟩ := layout_made M ps (N + M)
        (used ∪ (exists_fresh used p.rule.body.produce.length).choose.toFinset)
      simp only [layout, List.flatMap_cons]
      refine ⟨List.nodup_append.mpr ⟨nodup, restNodup, fun a inFirst b inRest same => ?_⟩, fun o inside => ?_⟩
      · subst same
        exact restFresh a inRest (Finset.mem_union_right _ (List.mem_toFinset.mpr inFirst))
      · rcases List.mem_append.mp inside with inFirst | inRest
        · exact fresh o inFirst
        · exact fun inUsed => restFresh o inRest (Finset.mem_union_left _ inUsed)

/-- **Members laid out apart are jointly realized**: every instantiation of the unknowns below `N` and every
instantiation of each member's rule are realized at once. -/
theorem layout_realized {M : ℕ} (bound : ∀ p : Planned O rules, ∀ t ∈ p.rule.terms,
      ∀ x ∈ Term.freeVars (σ := rowSig) t, x < M) :
    ∀ (ps : List (Planned O rules)) (N : ℕ) (used : Finset O) (D : ℕ → Prop) (base : Subst rowSig),
      (∀ v, D v → v < N) →
      Realized X PUnit.unit (layout M ps N used) fun u : Subst rowSig => ∀ v, D v → u v = base v
  | [], _, _, D, base, _ => (realized_nil X _).mpr ⟨base, fun _ _ => rfl⟩
  | p :: ps, N, used, D, base, below => by
      refine (realized_cons X _ _ _).mpr fun h => ?_
      let base' : Subst rowSig := fun v => if N ≤ v then h (v - N) else base v
      have later := layout_realized bound ps (N + M)
        (used ∪ (exists_fresh used p.rule.body.produce.length).choose.toFinset)
        (fun v => D v ∨ (N ≤ v ∧ v < N + M)) base' (fun v inside => by
          rcases inside with old | ⟨-, new⟩
          · exact lt_of_lt_of_le (below v old) (Nat.le_add_right _ _)
          · exact new)
      refine Realized.mono X _ (fun u agrees => ⟨fun v old => ?_, fun t inTerms => ?_⟩) later
      · rw [agrees v (Or.inl old)]
        exact ite_eq_right (Nat.not_le.mpr (below v old))
      · show u.applyTerm ((shift N).applyTerm t) = h.applyTerm t
        rw [← Subst.applyTerm_comp]
        refine Subst.applyTerm_congr fun x vars => ?_
        have small := bound p t inTerms x vars
        show u.applyTerm (Term.var (x + N)) = h x
        have inRange : x + N < N + M := by
          rw [Nat.add_comm]
          exact Nat.add_lt_add_left small N
        rw [Subst.applyTerm_var, agrees (x + N) (Or.inr ⟨Nat.le_add_left _ _, inRange⟩)]
        show (if N ≤ x + N then h (x + N - N) else base (x + N)) = h x
        rw [ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel]

end Layout

/-! ## Readings of a member -/

section Members

variable [DecidableEq O] {s : SState O} {rows : O → Expr}

/-- The instantiation of a member, when it is a match. -/
noncomputable def memberθ (s : SState O) (rows : O → Expr) {x : E.Ext s.frame}
    (m : Member O E (Program.ofList rules) x) : ℕ → Expr := by
  classical
  exact if found : ∃ θ, Matches s rows m.rule θ m.selection.taken m.selection.read then found.choose
    else fun _ => .sym 0

omit [DecidableEq O] in
theorem memberθ_matches {x : E.Ext s.frame} {m : Member O E (Program.ofList rules) x}
    (found : ∃ θ, Matches s rows m.rule θ m.selection.taken m.selection.read) :
    Matches s rows m.rule (memberθ s rows m) m.selection.taken m.selection.read := by
  classical
  unfold memberθ
  rw [dite_eq_left found]
  exact found.choose_spec

/-- The rows a member makes, at its instantiation. -/
noncomputable def memberProduced (s : SState O) (rows : O → Expr) {x : E.Ext s.frame}
    (m : Member O E (Program.ofList rules) x) : List Expr :=
  m.rule.body.produce.map (inst (memberθ s rows m))

/-- Relabelling identities by opened rows that a solution reads as given rows reads as the rows after. -/
theorem relabel_reads_zip {σ : Subst rowSig} (old : O → Tm) (rows : O → Expr) {o : O} :
    ∀ (made : List O) (opened : List Tm) (vals : List Expr), made.length = opened.length →
      opened.length = vals.length → (∀ x ∈ opened.zip vals, σ.applyTerm x.1 = toTerm x.2) →
      (o ∉ made → σ.applyTerm (old o) = toTerm (rows o)) →
      σ.applyTerm (relabel (Tm := OneFrame.Terms Tm) (a := PUnit.unit) old made opened o) =
        toTerm (rowsAfter rows made vals o)
  | [], [], [], _, _, _, other => other List.not_mem_nil
  | [], _ :: _, _, lengths, _, _, _ => by simp at lengths
  | _ :: _, [], _, lengths, _, _, _ => by simp at lengths
  | _ :: _, _ :: _, [], _, lengths, _, _ => by simp at lengths
  | [], [], _ :: _, _, lengths, _, _ => by simp at lengths
  | o' :: rest, p :: ps, e :: es, lengths, lengths', each, other => by
      by_cases same : o = o'
      · simp only [relabel, rowsAfter, ite_eq_left same]
        exact each (p, e) List.mem_cons_self
      · simp only [relabel, rowsAfter, ite_eq_right same]
        exact relabel_reads_zip old rows rest ps es (Nat.succ.inj lengths) (Nat.succ.inj lengths')
          (fun x member => each x (List.mem_cons_of_mem _ member))
          (fun absent => other fun inside => (List.mem_cons.mp inside).elim same absent)

/-- A pair of the zip of two flattened lists, with pieces of equal lengths, is a pair of one piece. -/
theorem mem_zip_flatMap {α β γ : Type*} {F : α → List β} {G : α → List γ} :
    ∀ (l : List α), (∀ a ∈ l, (F a).length = (G a).length) →
      ∀ {x : β × γ}, x ∈ (l.flatMap F).zip (l.flatMap G) → ∃ a ∈ l, x ∈ (F a).zip (G a)
  | [], _, _, inside => by simp at inside
  | a :: l, lengths, x, inside => by
      rw [List.flatMap_cons, List.flatMap_cons, List.zip_append (lengths a List.mem_cons_self)] at inside
      rcases List.mem_append.mp inside with here | later
      · exact ⟨a, List.mem_cons_self, here⟩
      · obtain ⟨b, inL, pair⟩ := mem_zip_flatMap l (fun b inside => lengths b (List.mem_cons_of_mem _ inside))
          later
        exact ⟨b, List.mem_cons_of_mem _ inL, pair⟩

end Members

/-! ## `every` has the simultaneous step -/

section Every

variable [DecidableEq O] {s : SState O} {rows : O → Expr}

/-- **Every bag admitted as `every` leads to the rows after every match at once.** Given the matches at every
site, complete and with distinct keys, every step of `every` over the program has as result a state that reads
as the rows taken by no match beside the made rows of every match. -/
theorem every_result [Infinite O] (reads : Reads s rows) (fragment : ∀ r ∈ rules, RangeRestrictedTested r)
    (ps : List (Planned O rules)) (matched : ∀ p ∈ ps, Matches s rows p.rule p.θ p.taken p.read)
    (complete : ∀ (i : (Program.ofList rules).Site) θ taken read,
      Matches s rows ((Program.ofList rules).rule i) θ taken read → (i, taken, read) ∈ ps.map Planned.key)
    (distinct : (ps.map Planned.key).Nodup) {f : Bag O E (Program.ofList rules) s.frame}
    (every : f.AdmitsEvery X s {r | r ∈ rules}) :
    ReadsBag (f.result X s) (simultaneous s rows ps) := by
  have inhabited : ∀ (r : SRule) (b : PUnit.{1}), Nonempty (Subst rowSig) := fun _ _ => ⟨Subst.id rowSig⟩
  obtain ⟨⟨⟨-, takenNodup, madeNodup, lengths⟩, enabled, solvable, -⟩, -, keysNodup, completeF⟩ := id every
  -- each member is an admitted match
  have admittedM : ∀ m ∈ f.members, m.firing.Admits X s := fun m inside =>
    Bag.admits_member X inhabited every.1 inside
  have matchesM : ∀ m ∈ f.members, Matches s rows m.rule (memberθ s rows m) m.selection.taken m.selection.read :=
    fun m inside => memberθ_matches (by
      obtain ⟨θ, matched', -⟩ := matches_of_admitted reads fragment m.firing (admittedM m inside)
      exact ⟨θ, matched'⟩)
  -- the keys of the bag are the keys of the planned matches
  have keysPerm : (f.members.map Member.key).Perm (ps.map Planned.key) := by
    refine (List.perm_ext_iff_of_nodup keysNodup distinct).mpr fun k => ⟨fun inside => ?_, fun inside => ?_⟩
    · obtain ⟨m, inM, rfl⟩ := List.mem_map.mp inside
      have atSite : Matches s rows ((Program.ofList rules).rule m.site) (memberθ s rows m) m.selection.taken
          m.selection.read := by
        rw [show (Program.ofList rules).rule m.site = m.rule from m.occurrence.2]
        exact matchesM m inM
      exact complete m.site _ _ _ atSite
    · obtain ⟨p, inP, rfl⟩ := List.mem_map.mp inside
      obtain ⟨made, madeNodup', madeLength, madeFresh⟩ := exists_fresh s.present p.rule.body.produce.length
      obtain ⟨admitted, -⟩ := admitted_of_matches reads p.occurrence (fragment p.rule p.member) (matched p inP)
        le_rfl madeNodup' madeLength madeFresh
      exact completeF _ p.member admitted
  -- the result reads as the rows after the bag's matches
  have produceLengths : ∀ m ∈ f.members, ((m.firing.opened X).produce).length = (memberProduced s rows m).length := by
    intro m _
    simp [Firing.opened, RuleInstance.map, memberProduced]
  have madeLengths : f.selection.made.length = (f.produce X).length := by
    show (f.members.flatMap fun m => m.selection.made).length =
      (f.members.flatMap fun m => (m.firing.opened X).produce).length
    simp only [List.length_flatMap]
    congr 1
    refine List.map_congr_left fun m inside => ?_
    rw [← (lengths m inside).2.2.1]
    simp [Firing.opened, RuleInstance.map]
  have valsLength : (f.produce X).length = (f.members.flatMap (memberProduced s rows)).length := by
    show (f.members.flatMap fun m => (m.firing.opened X).produce).length = _
    rw [List.length_flatMap, List.length_flatMap]
    congr 1
    exact List.map_congr_left fun m inside => produceLengths m inside
  have resultReads : Reads (f.result X s)
      (rowsAfter rows f.selection.made (f.members.flatMap (memberProduced s rows))) := by
    refine ⟨(Frames.ofSubstitution_solvable_iff A _).mp solvable, fun σ solved o present => ?_⟩
    have solvedJoint : A.Models σ (f.information X s) := solved
    have knownStore : X.applyStore ((ext A).weaken f.ext) s.knowledge = s.knowledge :=
      Frames.applyStore_id (X := X) s.knowledge
    have knownσ : A.Models σ s.knowledge := by
      intro e member
      exact solvedJoint _ (List.mem_append_left _ (by
        rw [knownStore]
        exact member))
    have inFire : o ∈ fire s.present (f.selection.commit (T := Unit)) := present
    refine relabel_reads_zip (fun o => X.act ((ext A).weaken f.ext) (s.label o)) rows f.selection.made (f.produce X)
      (f.members.flatMap (memberProduced s rows)) madeLengths valsLength (fun x inside => ?_) (fun notMade => ?_)
    · obtain ⟨m, inM, pair⟩ := mem_zip_flatMap f.members produceLengths inside
      have solvedM : A.Models σ (m.firing.information X s) := Bag.models_member X (b := PUnit.unit) inM solvedJoint
      have matchedM := matchesM m inM
      have takeLength : m.rule.body.take.length = m.selection.taken.length := (lengths m inM).1
      have readLength : m.rule.body.read.length = m.selection.read.length := (lengths m inM).2.1
      have agree := agree_of_reads reads m.firing (memberθ s rows m) takeLength readLength matchedM.taken_present
        matchedM.read_present (pairs_of_map_eq matchedM.takes) (pairs_of_map_eq matchedM.reads) solvedM
      have openedEq : (m.firing.opened X).produce = m.rule.body.produce.map m.opening.applyTerm := rfl
      rw [openedEq, memberProduced, List.zip_map'] at pair
      obtain ⟨p, inP, rfl⟩ := List.mem_map.mp pair
      exact written_reads m.firing agree ((fragment m.rule (Program.mem_ofList.mp m.member)).produce inP)
    · rcases mem_fire.mp inFire with ⟨inStore, -⟩ | made
      · show σ.applyTerm (Subst.applyTerm (Subst.id rowSig) (s.label o)) = _
        rw [Subst.applyTerm_id]
        exact reads.reads σ knownσ o inStore
      · exact absurd (List.mem_toFinset.mp made) notMade
  have afterBag := bag_after s.present rows f.selection madeNodup (madeLengths.trans valsLength) enabled.fresh
  refine ⟨_, resultReads, afterBag.trans ?_⟩
  -- the rows taken and made by the bag are those of the planned matches
  have takenSame : f.selection.taken.toFinset = (ps.flatMap Planned.taken).toFinset := by
    ext o
    simp only [List.mem_toFinset]
    rw [Bag.mem_taken_iff_key]
    constructor
    · rintro ⟨k, inside, inTaken⟩
      obtain ⟨p, inP, rfl⟩ := List.mem_map.mp (keysPerm.mem_iff.mp inside)
      exact List.mem_flatMap.mpr ⟨p, inP, inTaken⟩
    · intro inside
      obtain ⟨p, inP, inTaken⟩ := List.mem_flatMap.mp inside
      exact ⟨p.key, keysPerm.mem_iff.mpr (List.mem_map_of_mem inP), inTaken⟩
  classical
  let F : (Program.ofList rules).Site × List O × List O → List Expr := fun k =>
    if found : ∃ p ∈ ps, p.key = k then found.choose.produced else []
  have atPlanned : ∀ p ∈ ps, F p.key = p.produced := by
    intro p inP
    have found : ∃ q ∈ ps, q.key = p.key := ⟨p, inP, rfl⟩
    simp only [F, dite_eq_left found]
    have same : found.choose = p :=
      List.inj_on_of_nodup_map distinct found.choose_spec.1 inP found.choose_spec.2
    rw [same]
  have atMember : ∀ m ∈ f.members, F m.key = memberProduced s rows m := by
    intro m inM
    obtain ⟨p, inP, keyEq⟩ := List.mem_map.mp (keysPerm.mem_iff.mp (List.mem_map_of_mem inM))
    rw [← keyEq, atPlanned p inP]
    have ruleEq : p.rule = m.rule :=
      p.occurrence.2.symm.trans ((congrArg (Program.ofList rules).rule (congrArg Prod.fst keyEq)).trans
        m.occurrence.2)
    have takenEq : p.taken = m.selection.taken := congrArg (fun k => k.2.1) keyEq
    have readEq : p.read = m.selection.read := congrArg (fun k => k.2.2) keyEq
    have matchedP := matched p inP
    rw [ruleEq, takenEq, readEq] at matchedP
    have agree := matchedP.agree (matchesM m inM)
    unfold Planned.produced memberProduced
    rw [ruleEq]
    refine List.map_congr_left fun q inside => inst_congr q fun x vars => agree x
      ((fragment m.rule (Program.mem_ofList.mp m.member)).produce inside x vars)
  have producedPerm : (f.members.flatMap (memberProduced s rows)).Perm (ps.flatMap Planned.produced) := by
    have left : f.members.flatMap (memberProduced s rows) = (f.members.map Member.key).flatMap F := by
      rw [List.flatMap_map]
      exact List.flatMap_congr fun m inM => (atMember m inM).symm
    have right : ps.flatMap Planned.produced = (ps.map Planned.key).flatMap F := by
      rw [List.flatMap_map]
      exact List.flatMap_congr fun p inP => (atPlanned p inP).symm
    rw [left, right]
    exact keysPerm.flatMap_right F
  unfold simultaneous
  rw [takenSame, Multiset.coe_eq_coe.mpr producedPerm]

/-- **`every` has a step**: the planned matches at every site, complete and with distinct keys, taking distinct
occurrences, none read by another, laid out apart with fresh made identities, form a bag admitted as
`every`. -/
theorem every_of_matches [Infinite O] (reads : Reads s rows) (fragment : ∀ r ∈ rules, RangeRestrictedTested r)
    (ps : List (Planned O rules)) (matched : ∀ p ∈ ps, Matches s rows p.rule p.θ p.taken p.read)
    (complete : ∀ (i : (Program.ofList rules).Site) θ taken read,
      Matches s rows ((Program.ofList rules).rule i) θ taken read → (i, taken, read) ∈ ps.map Planned.key)
    (distinct : (ps.map Planned.key).Nodup) (takenApart : (ps.flatMap Planned.taken).Nodup)
    (readApart : ∀ p ∈ ps, ∀ p' ∈ ps, ∀ o ∈ p.read, o ∉ p'.taken) :
    ∃ f : Bag O E (Program.ofList rules) s.frame, f.AdmitsEvery X s {r | r ∈ rules} := by
  let M := ruleBound rules
  let N := stateBound s
  let f : Bag O E (Program.ofList rules) s.frame := ⟨PUnit.unit, layout M ps N s.present⟩
  have bound : ∀ p : Planned O rules, ∀ t ∈ p.rule.terms, ∀ x ∈ Term.freeVars (σ := rowSig) t, x < M :=
    fun p t inTerms x vars => lt_ruleBound p.member inTerms vars
  obtain ⟨madeNodup, madeFresh⟩ := layout_made M ps N s.present
  have each : ∀ m ∈ f.members, ∃ p ∈ ps, ∃ k made, N ≤ k ∧ made.Nodup ∧ made.length = p.rule.body.produce.length ∧
      (∀ o ∈ made, o ∉ s.present) ∧ m = p.toMember k made := fun m inside => mem_layout M ps N s.present inside
  have admittedM : ∀ m ∈ f.members, m.firing.Admits X s := by
    intro m inside
    obtain ⟨p, inP, k, made, below, nodup, length, fresh, rfl⟩ := each m inside
    exact (admitted_of_matches reads p.occurrence (fragment p.rule p.member) (matched p inP) below nodup length
      fresh).1
  refine ⟨f, ⟨⟨⟨fun b g => ?_, ?_, madeNodup, fun m inside => ?_⟩, ?_, ?_, fun m inside => (admittedM m inside).2.2.2⟩,
    fun m _ => Program.mem_ofList.mp m.member, ?_, fun g inQ admitted => ?_⟩⟩
  · -- joint freshness
    refine Realized.mono X _ (fun u agrees t mentioned => ?_) (layout_realized bound ps N s.present
      (fun v => v < N) g fun v below => below)
    show u.applyTerm ((Subst.id rowSig).applyTerm t) = Subst.applyTerm g t
    rw [Subst.applyTerm_id]
    exact Subst.applyTerm_congr fun v vars => agrees v (lt_stateBound mentioned vars)
  · show ((layout M ps N s.present).flatMap fun m => m.selection.taken).Nodup
    rw [layout_taken]
    exact takenApart
  · obtain ⟨⟨-, -, -, lengthsM⟩, -⟩ := admittedM m inside
    exact lengthsM
  · -- the joint commit
    refine ⟨fun o inside => ?_, fun o inside => ?_, Finset.disjoint_left.mpr fun o taking reading => ?_,
      Finset.disjoint_left.mpr fun o inside present => madeFresh o (List.mem_toFinset.mp inside) present,
      fun q inside => by simp [Selection.commit] at inside⟩
    · have inTaken : o ∈ ps.flatMap Planned.taken := by
        rw [← layout_taken M ps N s.present]
        exact List.mem_toFinset.mp inside
      obtain ⟨p, inP, inP'⟩ := List.mem_flatMap.mp inTaken
      exact (matched p inP).taken_present o inP'
    · have inRead : o ∈ ps.flatMap Planned.read := by
        rw [← layout_read M ps N s.present]
        exact List.mem_toFinset.mp inside
      obtain ⟨p, inP, inP'⟩ := List.mem_flatMap.mp inRead
      exact (matched p inP).read_present o inP'
    · have inTaken : o ∈ ps.flatMap Planned.taken := by
        rw [← layout_taken M ps N s.present]
        exact List.mem_toFinset.mp taking
      have inRead : o ∈ ps.flatMap Planned.read := by
        rw [← layout_read M ps N s.present]
        exact List.mem_toFinset.mp reading
      obtain ⟨p, inP, takenP⟩ := List.mem_flatMap.mp inTaken
      obtain ⟨p', inP', readP'⟩ := List.mem_flatMap.mp inRead
      exact readApart p' inP' p inP o readP' takenP
  · -- the joint information is solvable
    obtain ⟨σ₀, solved₀⟩ := reads.solvable
    classical
    let choice : (m : Member O E (Program.ofList rules) f.ext) → Subst rowSig :=
      fun m => lift (memberθ s rows m)
    obtain ⟨u, agrees, realized⟩ := Realized.pick X choice f.members
      (layout_realized bound ps N s.present (fun v => v < N) σ₀ fun v below => below)
    refine (Frames.ofSubstitution_solvable_iff A _).mpr ⟨u, fun e inside => ?_⟩
    have labelRead : ∀ o ∈ s.present, u.applyTerm (s.label o) = toTerm (rows o) := by
      intro o present
      rw [Subst.applyTerm_congr (θ' := σ₀) fun v vars =>
        agrees v (lt_stateBound (Or.inr (Or.inr ⟨o, present, rfl⟩)) vars)]
      exact reads.reads σ₀ solved₀ o present
    have knownStore : X.applyStore ((ext A).weaken f.ext) s.knowledge = s.knowledge :=
      Frames.applyStore_id (X := X) s.knowledge
    rcases List.mem_append.mp inside with known | own
    · rw [knownStore] at known
      show u.applyTerm e.1 = u.applyTerm e.2
      rw [Subst.applyTerm_congr (θ' := σ₀) fun v vars =>
          agrees v (lt_stateBound (Or.inl (List.mem_map_of_mem known)) vars),
        Subst.applyTerm_congr (θ' := σ₀) fun v vars =>
          agrees v (lt_stateBound (Or.inr (Or.inl (List.mem_map_of_mem known))) vars)]
      exact solved₀ e known
    · obtain ⟨m, inM, inOwn⟩ := List.mem_flatMap.mp own
      have matchedM : Matches s rows m.rule (memberθ s rows m) m.selection.taken m.selection.read := by
        obtain ⟨p, inP, k, made, -, -, -, -, rfl⟩ := each m inM
        exact memberθ_matches ⟨p.θ, matched p inP⟩
      have opened : ∀ t ∈ m.rule.terms, u.applyTerm (m.opening.applyTerm t) = toTerm (inst (memberθ s rows m) t) := by
        intro t inTerms
        rw [← applyTerm_lift]
        exact realized m inM t inTerms
      unfold Member.own at inOwn
      simp only [List.mem_append] at inOwn
      rcases inOwn with (taking | reading) | told
      · obtain ⟨p', o', pair, rfl⟩ := mem_matching m.firing taking
        show u.applyTerm (m.opening.applyTerm p') = u.applyTerm (s.label o')
        rw [opened p' (mem_terms_of_take (List.of_mem_zip pair).1), pairs_of_map_eq matchedM.takes _ pair,
          labelRead o' (matchedM.taken_present o' (List.of_mem_zip pair).2)]
      · obtain ⟨p', o', pair, rfl⟩ := mem_matching m.firing reading
        show u.applyTerm (m.opening.applyTerm p') = u.applyTerm (s.label o')
        rw [opened p' (mem_terms_of_read (List.of_mem_zip pair).1), pairs_of_map_eq matchedM.reads _ pair,
          labelRead o' (matchedM.read_present o' (List.of_mem_zip pair).2)]
      · obtain ⟨pair, inTell, rfl⟩ := List.mem_map.mp told
        show u.applyTerm (m.opening.applyTerm pair.1) = u.applyTerm (m.opening.applyTerm pair.2)
        rw [opened pair.1 (mem_terms_of_tell_left inTell), opened pair.2 (mem_terms_of_tell_right inTell),
          matchedM.tells pair inTell]
  · show ((layout M ps N s.present).map Member.key).Nodup
    rw [layout_keys]
    exact distinct
  · obtain ⟨θ, matched', -⟩ := matches_of_admitted reads fragment g admitted
    show firingKey g ∈ (layout M ps N s.present).map Member.key
    rw [layout_keys]
    exact complete g.site θ _ _ (by rw [g.rule_site]; exact matched')

end Every

#print axioms no_every_of_conflict
#print axioms layout_realized
#print axioms every_result
#print axioms every_of_matches

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines
