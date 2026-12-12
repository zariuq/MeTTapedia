module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.SchematicFacts.Admission

/-!
# Specialization: reading schematic facts is firing rule variants

A program reads finitely many schematic facts. **Its firings at a state with facts are the firings of the
core step over its variants at the core state** (`firingEquiv`): a bijection between the admitted firings of
`SchematicRows.singleFiring` over the rules and the admitted firings of `RuleSyntax.step` over
`variants facts rules`, each with the rule and choice it comes from. The bijection keeps the rule, the taken,
read and made occurrences, and the collect sets; its result is the state with facts of the variant's result,
with the knowledge in another order (`result_eq`, `information_perm`).

This is partial evaluation of schematic reads into rule variants. A read chosen as a fact becomes a tell
equating the read pattern with the fact renamed apart; the step's solver does the unification.

## The converse construction

`coreOf f` reads an admitted schematic firing as a firing of a variant: the choice is where its reads select
facts, the opening joins its rule opening with the openings of its fact reads (`combine`), and its occurrences
are its own at `inl`. An admitted firing of a rule that leaves the facts alone never takes a fact
(`taken_left`), never makes one (`made_left`), and never collects one (`seen_left`).

## Runs

`Represents s t`: `t` is the state with facts of `s`, its knowledge in another order. It is a bisimulation
between the core step over the variants and the schematic step (`zig`, `zag`): runs from `withFacts facts s`
are runs from `s` (`reachable_of_schematic`, `reachable_of_core`), and the two are stuck together
(`terminal_iff`). The core step reads its knowledge only up to order (`admits_reorder`, `result_reorder`).

## Hypotheses

Every rule leaves the facts alone (`LeavesFacts`): no take, check or collect pattern is ever an instance in
common with a fact. It is inhabited by every program whose facts have heads its takes, checks and collects do
not use (`apart_of_head`), and it is needed: a fact that a take could match would be consumed, and a count
that could match a fact would count it.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.SchematicFacts

open Mettapedia.Logic.LP
open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled fire mem_fire regionOf mem_regionOf)
open OneFrame (frames ext)
open Presentation.Schematic
open SchematicRows (Row Closure RowUse)
open LogicOverTheStep.StepSpan (Succ)

universe uO uT uH uE uOcc

/-! ## The core step reads its knowledge up to order -/

section Reorder

variable {Obj : Type uO} {Tm' : Obj → Type uT} {Hom : Obj → Obj → Type uH} {X' : Frames Tm' Hom}
  {O : Type uOcc} [DecidableEq O] {E' : Extensions.{uO, uH, uE} Hom} {P : Program Tm'}

/-- The state with its knowledge replaced. -/
def withKnowledge (s : State Tm' O) (K : EquationStore (Tm' s.frame)) : State Tm' O :=
  ⟨s.frame, K, s.present, s.label⟩

theorem models_of_perm {a b : Obj} {L L' : EquationStore (Tm' a)} (same : L.Perm L') (σ : Hom a b) :
    X'.Models σ L ↔ X'.Models σ L' :=
  ⟨fun solved e inside => solved e (same.mem_iff.mpr inside), fun solved e inside => solved e (same.mem_iff.mp inside)⟩

variable (s : State Tm' O) {K : EquationStore (Tm' s.frame)} (same : K.Perm s.knowledge)
  (g : Firing O E' P s.frame)
include same

omit [DecidableEq O] in
theorem information_reorder :
    (g.information X' (withKnowledge s K)).Perm (g.information X' s) := by
  unfold Firing.information Frames.applyStore
  exact ((same.map _).append_right _).append_right _ |>.append_right _

omit [DecidableEq O] in
theorem fresh_reorder : g.Fresh X' (withKnowledge s K) ↔ g.Fresh X' s := by
  have mentions : ∀ t, (withKnowledge s K).Mentions t ↔ s.Mentions t := fun t =>
    or_congr (same.map Prod.fst).mem_iff (or_congr (same.map Prod.snd).mem_iff Iff.rfl)
  unfold Firing.Fresh
  exact forall_congr' fun b => forall_congr' fun g' => forall_congr' fun h => exists_congr fun u =>
    and_congr (forall_congr' fun t => imp_congr_left (mentions t)) Iff.rfl

/-- **The core step admits a firing whatever the order of the knowledge.** -/
theorem admits_reorder :
    (step X' O E' P).Admits (s := withKnowledge s K) g ↔ (step X' O E' P).Admits (s := s) g := by
  change g.Admits X' (withKnowledge s K) ↔ g.Admits X' s
  have perm := information_reorder (X' := X') s same g
  unfold Firing.Admits Firing.Shapes
  rw [fresh_reorder s same g]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
  · exact exists_congr fun b => exists_congr fun σ => models_of_perm perm σ
  · exact forall_congr' fun b => forall_congr' fun σ => imp_congr_left (models_of_perm perm σ)

omit same in
/-- **Its result differs only by the order of its knowledge.** -/
theorem result_reorder :
    g.result X' (withKnowledge s K) =
      withKnowledge (g.result X' s) (g.information X' (withKnowledge s K)) := rfl

end Reorder

/-! ## Firings determined by their data -/

variable {O : Type uO} [DecidableEq O] {n : ℕ} {facts : Fin n → Tm} {rules : List SRule}

omit [DecidableEq O] in
theorem schematicFiring_ext {t : SchematicRows.State (OneFrame.Terms Tm) (O ⊕ Fin n)}
    {f₁ f₂ : SchematicRows.Firing (O ⊕ Fin n) E (program rules) t}
    (rule : f₁.rule = f₂.rule) (opening : f₁.opening = f₂.opening) (selection : f₁.selection = f₂.selection)
    (seen : f₁.seen = f₂.seen)
    (taken : ∀ i (h₁ : i < f₁.selection.taken.length) (h₂ : i < f₂.selection.taken.length),
      opening? (f₁.taken ⟨i, h₁⟩) = opening? (f₂.taken ⟨i, h₂⟩))
    (read : ∀ i (h₁ : i < f₁.selection.read.length) (h₂ : i < f₂.selection.read.length),
      opening? (f₁.read ⟨i, h₁⟩) = opening? (f₂.read ⟨i, h₂⟩)) : f₁ = f₂ := by
  obtain ⟨r₁, m₁, e₁, o₁, s₁, t₁, d₁, n₁⟩ := f₁
  obtain ⟨r₂, m₂, e₂, o₂, s₂, t₂, d₂, n₂⟩ := f₂
  dsimp only at rule opening selection seen taken read
  subst rule selection seen
  cases e₁
  cases e₂
  subst opening
  have takenSame : t₁ = t₂ := funext fun i => use_ext _ _ (taken i.1 i.2 i.2)
  have readSame : d₁ = d₂ := funext fun i => use_ext _ _ (read i.1 i.2 i.2)
  subst takenSame readSame
  rfl

omit [DecidableEq O] in
theorem coreFiring_ext {R : Set (Rule (OneFrame.Terms Tm))} {a : PUnit.{1}}
    {g₁ g₂ : Firing O E (Program.ofSet R) a}
    (rule : g₁.rule = g₂.rule) (opening : g₁.opening = g₂.opening) (selection : g₁.selection = g₂.selection)
    (seen : g₁.seen = g₂.seen) : g₁ = g₂ := by
  obtain ⟨r₁, m₁, e₁, o₁, s₁, n₁⟩ := g₁
  obtain ⟨r₂, m₂, e₂, o₂, s₂, n₂⟩ := g₂
  dsimp only at rule opening selection seen
  subst rule selection seen
  obtain rfl : m₁ = m₂ := Subsingleton.elim _ _
  cases e₁
  cases e₂
  subst opening
  rfl

/-! ## What an admitted schematic firing never does -/

section Admitted

variable {s : SState O} (f : SchematicRows.Firing (O ⊕ Fin n) E (program rules) (withFacts facts s))

omit [DecidableEq O] in
theorem value_of_fact {w : Subst rowSig} : ∀ {row : Row (OneFrame.Terms Tm) s.frame}
    (u : RowUse (OneFrame.Terms Tm) (fun _ _ : PUnit.{1} => Subst rowSig) s.frame row) {t : Tm},
    row = .schematic (fact t) → ∃ h : Subst rowSig, RowUse.value X w u = h.applyTerm t
  | _, .shared _, _, same => by cases same
  | _, .schematic c h, t, same => by
      cases same
      exact ⟨h, rfl⟩

/-- **An admitted firing never takes a fact.** -/
theorem taken_left (apart : LeavesFacts facts f.rule.basic)
    (admitted : (schematicRowStep (O ⊕ Fin n) rules).Admits f) :
    ∀ x ∈ f.selection.taken, ∃ o, x = .inl o := by
  obtain ⟨⟨-, -, -, takeLength, -⟩, -, ⟨_, σ, solved⟩, -⟩ := admitted
  intro x inside
  cases x with
  | inl o => exact ⟨o, rfl⟩
  | inr k =>
      exfalso
      obtain ⟨i, inRange, entry⟩ := List.mem_iff_getElem.mp inside
      have zipLength : i < ((f.rule.basic.body.take.map f.opening.applyTerm).zip (f.takenValues X)).length := by
        simp [SchematicRows.Firing.takenValues_length, takeLength, inRange]
      have pairInside := List.getElem_mem zipLength
      rw [List.getElem_zip] at pairInside
      have equation := solved _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        pairInside)))
      obtain ⟨h, value⟩ := value_of_fact (w := Subst.id rowSig) (f.taken ⟨i, inRange⟩) (t := facts k)
        (by rw [List.get_eq_getElem, entry]; rfl)
      have takenValue : (f.takenValues X)[i]'(by simpa [SchematicRows.Firing.takenValues_length] using inRange) =
          RowUse.value X (Subst.id rowSig) (f.taken ⟨i, inRange⟩) := by
        simp [SchematicRows.Firing.takenValues, SchematicRows.Firing.takenUses]
        rfl
      change σ.applyTerm _ = σ.applyTerm _ at equation
      rw [takenValue, value, List.getElem_map, ← Subst.applyTerm_comp, ← Subst.applyTerm_comp] at equation
      exact (apart k).1 _ (List.getElem_mem _) _ _ equation

/-- **An admitted firing never makes a fact**: every fact is present. -/
theorem made_left (admitted : (schematicRowStep (O ⊕ Fin n) rules).Admits f) :
    ∀ x ∈ f.selection.made, ∃ o, x = .inl o := by
  obtain ⟨-, enabled, -⟩ := admitted
  intro x inside
  cases x with
  | inl o => exact ⟨o, rfl⟩
  | inr k =>
      exact absurd (Finset.inr_mem_disjSum.mpr (Finset.mem_univ k))
        (Finset.disjoint_left.mp enabled.fresh (List.mem_toFinset.mpr inside))

/-- **An admitted firing of a rule that leaves the facts alone never collects a fact.** -/
theorem seen_left (apart : LeavesFacts facts f.rule.basic)
    (admitted : (schematicRowStep (O ⊕ Fin n) rules).Admits f) :
    ∀ A ∈ f.seen, A = A.toLeft.map Function.Embedding.inl := by
  obtain ⟨⟨-, -, -, -, -, -, collectLength, -⟩, -, ⟨_, σ, solved⟩, asks⟩ := admitted
  intro A inside
  obtain ⟨i, inRange, rfl⟩ := List.mem_iff_getElem.mp inside
  have inCollect : i < f.rule.basic.collect.length := by rw [collectLength]; exact inRange
  have zipLength : i < ((f.rule.basic.collect.map f.opening.applyTerm).zip f.seen).length := by
    simp [collectLength, inRange]
  have pairInside := List.getElem_mem zipLength
  rw [List.getElem_zip] at pairInside
  have holds := (asks _ σ solved).2 _ pairInside
  have region := region_withFacts facts s ((f.rule.basic.collect.map f.opening.applyTerm)[i]'(by simpa using inCollect)) σ
    (fun k τ => by
      rw [List.getElem_map, ← Subst.applyTerm_comp]
      exact (apart k).2.2 _ (List.getElem_mem _) _ τ)
  change regionOf (fun x => Row.act X (b := PUnit.unit) (Subst.id rowSig) ((withFacts facts s).label x))
    (withFacts facts s).present (SchematicRows.Regions.membership X (a := PUnit.unit) _ (b := PUnit.unit) σ) =
      f.seen[i] at holds
  rw [region] at holds
  rw [← holds]
  ext x
  cases x <;> simp [Finset.mem_toLeft]

end Admitted

/-! ## The variant's firing of a schematic firing -/

section CoreOf

variable {s : SState O} (f : SchematicRows.Firing (O ⊕ Fin n) E (program rules) (withFacts facts s))

/-- The openings of a firing's fact reads, in order. -/
def factOpenings : List (Subst rowSig) := (List.ofFn fun i => opening? (f.read i)).filterMap id

/-- **The origin of a schematic firing**: its rule, and where its reads select facts. -/
def originOf (length : f.selection.read.length = f.rule.basic.body.read.length) : Origin rules n :=
  ⟨f.rule.basic, Program.mem_ofList.mp f.member.1, f.selection.read.map Sum.getRight?,
    by rw [List.length_map]; exact length⟩

/-- **The variant's firing of a schematic firing**: the opening joins the rule's opening with the openings of
its fact reads, and its occurrences are its own at `inl`. -/
def coreOf (length : f.selection.read.length = f.rule.basic.body.read.length) :
    Firing O E (Program.ofSet {v | v ∈ variants facts rules}) s.frame :=
  ⟨variant facts f.rule.basic (f.selection.read.map Sum.getRight?),
    Program.ofSetOccurrence ((originOf f length).variant_mem facts), f.ext,
    combine (width (f.selection.read.map Sum.getRight?)) f.opening (factOpenings f),
    ⟨f.selection.taken.filterMap Sum.getLeft?, f.selection.read.filterMap Sum.getLeft?,
      f.selection.made.filterMap Sum.getLeft?⟩,
    f.seen.map Finset.toLeft⟩

omit [DecidableEq O] in
theorem map_inl_left {L : List (O ⊕ Fin n)} (left : ∀ x ∈ L, ∃ o, x = .inl o) :
    (L.filterMap Sum.getLeft?).map Sum.inl = L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
      obtain ⟨o, rfl⟩ := left x List.mem_cons_self
      exact congrArg (List.cons (Sum.inl o)) (ih fun y inside => left y (List.mem_cons_of_mem _ inside))

omit [DecidableEq O] in
theorem opening?_read (i : ℕ) (inside : i < f.selection.read.length) :
    opening? (f.read ⟨i, inside⟩) = if (f.selection.read[i]).isRight then
      (List.ofFn fun j => opening? (f.read j))[i]'(by simpa using inside) else none := by
  have isSome : (opening? (f.read ⟨i, inside⟩)).isSome = (f.selection.read[i]).isRight :=
    (isSome_opening? _).trans (isSchematic_label facts s _)
  rw [List.getElem_ofFn]
  split_ifs with right
  · rfl
  · exact Option.not_isSome_iff_eq_none.mp (by simp [isSome, right])

omit [DecidableEq O] in
theorem countP_of_shape {L : List (Option (Subst rowSig))} {R : List (O ⊕ Fin n)}
    (shape : L.map Option.isSome = R.map Sum.isRight) : L.countP Option.isSome = R.countP Sum.isRight := by
  have counted := congrArg (List.countP id) shape
  simpa [List.countP_map] using counted

omit [DecidableEq O] in
theorem shape_reads :
    (List.ofFn fun j => opening? (f.read j)).map Option.isSome = f.selection.read.map Sum.isRight := by
  apply List.ext_getElem (by simp)
  intro i one two
  simp only [List.getElem_map, List.getElem_ofFn]
  exact (isSome_opening? _).trans (isSchematic_label facts s _)

/-- **An admitted firing is the schematic firing of its variant's firing.** -/
theorem inline_coreOf (apart : LeavesFacts facts f.rule.basic)
    (admitted : (schematicRowStep (O ⊕ Fin n) rules).Admits f)
    (length : f.selection.read.length = f.rule.basic.body.read.length) :
    inline facts (originOf f length) (coreOf f length) = f := by
  have taken := taken_left f apart admitted
  have made := made_left f admitted
  have seen := seen_left f apart admitted
  have shape := shape_reads f
  have rank : ∀ i, ((List.ofFn fun j => opening? (f.read j)).take i).countP Option.isSome =
      rankAt f.selection.read i := fun i =>
    countP_of_shape (by rw [List.map_take, List.map_take, shape])
  have count : (factOpenings f).length = f.selection.read.countP Sum.isRight := by
    unfold factOpenings
    rw [List.length_filterMap_eq_countP]
    exact countP_of_shape shape
  have chosenEq : (chosen (f.selection.read.map Sum.getRight?)).length = f.selection.read.countP Sum.isRight := by
    rw [← countP_merge (f.selection.read.map Sum.getRight?) (f.selection.read.filterMap Sum.getLeft?),
      merge_choiceOf]
  have widthEq : (factOpenings f).length + 1 ≤ width (f.selection.read.map Sum.getRight?) := by
    simp [width, count, chosenEq]
  have positive : 0 < width (f.selection.read.map Sum.getRight?) := Nat.succ_pos _
  have sameReads : merge (f.selection.read.map Sum.getRight?) (f.selection.read.filterMap Sum.getLeft?) =
      f.selection.read := merge_choiceOf _
  refine schematicFiring_ext ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨⟨basic, outputs⟩, ⟨_, empty⟩⟩ := f
    dsimp only at empty
    subst empty
    rfl
  · exact combine_comp_own positive _ _
  · change Selection.mk ((f.selection.taken.filterMap Sum.getLeft?).map Sum.inl)
        (merge (f.selection.read.map Sum.getRight?) (f.selection.read.filterMap Sum.getLeft?))
        ((f.selection.made.filterMap Sum.getLeft?).map Sum.inl) = f.selection
    rw [map_inl_left taken, sameReads, map_inl_left made]
  · change (f.seen.map Finset.toLeft).map (Finset.map Function.Embedding.inl) = f.seen
    rw [List.map_map]
    exact (List.map_congr_left fun A inside => (seen A inside).symm).trans (List.map_id _)
  · intro i one two
    obtain ⟨o, entry⟩ := taken _ (List.getElem_mem two)
    have isSome : (opening? (f.taken ⟨i, two⟩)).isSome = (f.selection.taken[i]).isRight :=
      (isSome_opening? _).trans (isSchematic_label facts s _)
    rw [entry] at isSome
    have member := List.get_mem ((f.selection.taken.filterMap Sum.getLeft?).map Sum.inl) ⟨i, one⟩
    change (opening? (useOf (Subst.id rowSig) ((withFacts facts s).label
      (((f.selection.taken.filterMap Sum.getLeft?).map Sum.inl).get ⟨i, one⟩)))) = _
    generalize ((f.selection.taken.filterMap Sum.getLeft?).map Sum.inl).get ⟨i, one⟩ = x at member ⊢
    obtain ⟨o', -, rfl⟩ := List.mem_map.mp member
    exact (Option.not_isSome_iff_eq_none.mp (by simp [isSome])).symm
  · intro i one two
    change opening? (useOf ((combine (width (f.selection.read.map Sum.getRight?)) f.opening (factOpenings f)) ∘ₛ
      slot (width (f.selection.read.map Sum.getRight?))
        (rankAt (merge (f.selection.read.map Sum.getRight?) (f.selection.read.filterMap Sum.getLeft?)) i))
      ((withFacts facts s).label ((merge (f.selection.read.map Sum.getRight?)
        (f.selection.read.filterMap Sum.getLeft?)).get ⟨i, one⟩))) = _
    have key : isSchematic ((withFacts facts s).label ((merge (f.selection.read.map Sum.getRight?)
        (f.selection.read.filterMap Sum.getLeft?)).get ⟨i, one⟩)) = (f.selection.read[i]).isRight := by
      rw [isSchematic_label, List.get_eq_getElem]
      exact congrArg Sum.isRight (List.getElem_of_eq sameReads one)
    rw [opening?_useOf, key, opening?_read f i two, sameReads]
    split_ifs with right
    · have inL : i < (List.ofFn fun j => opening? (f.read j)).length := by simpa using two
      have isSome : ((List.ofFn fun j => opening? (f.read j))[i]'inL).isSome := by
        rw [List.getElem_ofFn]
        exact ((isSome_opening? _).trans (isSchematic_label facts s _)).trans right
      obtain ⟨h, entry⟩ := Option.isSome_iff_exists.mp isSome
      obtain ⟨bound, value⟩ := getElem_filterMap_rank _ i inL h entry
      rw [entry, ← rank i]
      unfold factOpenings
      rw [combine_comp_slot _ _ bound widthEq]
      exact congrArg some value
    · rfl

omit [DecidableEq O] in
/-- **The variant's firing of an inlined firing is the firing.** -/
theorem coreOf_inline (o : Origin rules n) (g : Firing O E (Program.ofSet {v | v ∈ variants facts rules}) s.frame)
    (rule : g.rule = variant facts o.rule o.choice) (holesEq : g.selection.read.length = holes o.choice)
    (length : (inline facts o g).selection.read.length = (inline facts o g).rule.basic.body.read.length) :
    originOf (inline facts o g) length = o ∧ coreOf (inline facts o g) length = g := by
  have choices : (merge o.choice g.selection.read).map Sum.getRight? = o.choice :=
    choiceOf_merge o.choice g.selection.read holesEq
  refine ⟨Origin.ext' rfl choices, ?_⟩
  have openings : factOpenings (inline facts o g) =
      (List.range (chosen o.choice).length).map fun l => g.opening ∘ₛ slot (width o.choice) l := by
    unfold factOpenings
    have walked := ofFn_eq_walk (fun x l => if x.isRight then some (g.opening ∘ₛ slot (width o.choice) l) else none)
      (merge o.choice g.selection.read) 0
    simp only [Nat.zero_add] at walked
    change (List.ofFn fun i => opening? (useOf (g.opening ∘ₛ slot (width o.choice)
      (rankAt (merge o.choice g.selection.read) i)) ((withFacts facts s).label
        ((merge o.choice g.selection.read).get i)))).filterMap id = _
    simp only [opening?_useOf, isSchematic_label]
    rw [walked, filterMap_walk, countP_merge, List.range_eq_range']
  refine coreFiring_ext ?_ ?_ ?_ ?_
  · change variant facts o.rule ((merge o.choice g.selection.read).map Sum.getRight?) = g.rule
    rw [choices, rule]
  · change combine (width ((merge o.choice g.selection.read).map Sum.getRight?))
      (g.opening ∘ₛ own (width o.choice)) (factOpenings (inline facts o g)) = g.opening
    rw [choices, openings]
    exact combine_eta g.opening _
  · change Selection.mk ((g.selection.taken.map Sum.inl).filterMap Sum.getLeft?)
      ((merge o.choice g.selection.read).filterMap Sum.getLeft?)
      ((g.selection.made.map Sum.inl).filterMap Sum.getLeft?) = g.selection
    rw [left_map_inl, left_merge, left_map_inl]
  · change (g.seen.map (Finset.map Function.Embedding.inl)).map Finset.toLeft = g.seen
    rw [List.map_map]
    refine (List.map_congr_left fun A _ => ?_).trans (List.map_id _)
    ext o
    simp [Finset.mem_toLeft]

end CoreOf

/-! ## The firing bijection -/

theorem readLength_of_admits {s : SState O}
    {f : SchematicRows.Firing (O ⊕ Fin n) E (program rules) (withFacts facts s)}
    (admitted : (schematicRowStep (O ⊕ Fin n) rules).Admits f) :
    f.selection.read.length = f.rule.basic.body.read.length :=
  admitted.1.2.2.2.2.1.symm

theorem holes_of_admits {s : SState O} {P : Program (OneFrame.Terms Tm)} (o : Origin rules n)
    {g : Firing O E P s.frame} (rule : g.rule = variant facts o.rule o.choice) (admitted : (step X O E P).Admits g) :
    g.selection.read.length = holes o.choice := by
  obtain ⟨⟨-, -, -, -, readLength, -⟩, -⟩ := admitted
  rw [← readLength, rule]
  exact length_kept _ _ (by rw [List.length_map]; exact o.length.symm)

/-- **Specialization.** The admitted firings of the schematic step at a state with facts are in bijection with
the admitted firings of the core step over the variants at the core state, each with its origin. -/
def firingEquiv (apart : ∀ r ∈ rules, LeavesFacts facts r) (s : SState O) :
    {f : SchematicRows.Firing (O ⊕ Fin n) E (program rules) (withFacts facts s) //
        (schematicRowStep (O ⊕ Fin n) rules).Admits f} ≃
      {p : Origin rules n × Firing O E (Program.ofSet {v | v ∈ variants facts rules}) s.frame //
        p.2.rule = variant facts p.1.rule p.1.choice ∧ (step X O E (Program.ofSet {v | v ∈ variants facts rules})).Admits p.2} where
  toFun f :=
    ⟨(originOf f.1 (readLength_of_admits f.2), coreOf f.1 (readLength_of_admits f.2)), rfl, by
      have back := inline_coreOf f.1 (apart _ (Program.mem_ofList.mp f.1.member.1)) f.2 (readLength_of_admits f.2)
      refine (admits_iff (originOf f.1 (readLength_of_admits f.2)) (coreOf f.1 (readLength_of_admits f.2))
        (apart _ (Program.mem_ofList.mp f.1.member.1)) rfl).mp ?_
      rw [back]
      exact f.2⟩
  invFun p := ⟨inline facts p.1.1 p.1.2, (admits_iff p.1.1 p.1.2 (apart _ p.1.1.member) p.2.1).mpr p.2.2⟩
  left_inv f := Subtype.ext (inline_coreOf f.1 (apart _ (Program.mem_ofList.mp f.1.member.1)) f.2 (readLength_of_admits f.2))
  right_inv p := by
    obtain ⟨⟨o, g⟩, rule, admitted⟩ := p
    have both := coreOf_inline o g rule (holes_of_admits o rule admitted)
      (readLength_of_admits ((admits_iff o g (apart _ o.member) rule).mpr admitted))
    exact Subtype.ext (Prod.ext both.1 both.2)

/-- **The bijection keeps the occurrences**: the taken and made occurrences are the variant firing's at `inl`,
and the reads are the variant firing's shared reads merged with the facts its choice reads. -/
theorem firingEquiv_selection (apart : ∀ r ∈ rules, LeavesFacts facts r) (s : SState O)
    (p : {p : Origin rules n × Firing O E (Program.ofSet {v | v ∈ variants facts rules}) s.frame //
        p.2.rule = variant facts p.1.rule p.1.choice ∧ (step X O E (Program.ofSet {v | v ∈ variants facts rules})).Admits p.2}) :
    ((firingEquiv apart s).symm p).1.selection =
      ⟨p.1.2.selection.taken.map Sum.inl, merge p.1.1.choice p.1.2.selection.read, p.1.2.selection.made.map Sum.inl⟩ :=
  rfl

/-- **The bijection keeps results**: the schematic result is the state with facts of the variant's result, with
the knowledge in another order. -/
theorem firingEquiv_result (apart : ∀ r ∈ rules, LeavesFacts facts r) (s : SState O)
    (p : {p : Origin rules n × Firing O E (Program.ofSet {v | v ∈ variants facts rules}) s.frame //
        p.2.rule = variant facts p.1.rule p.1.choice ∧ (step X O E (Program.ofSet {v | v ∈ variants facts rules})).Admits p.2}) :
    ∃ K : EquationStore Tm, K.Perm (p.1.2.information X s) ∧
      (schematicRowStep (O ⊕ Fin n) rules).result ((firingEquiv apart s).symm p).1 ((firingEquiv apart s).symm p).2 =
        withFacts facts (withKnowledge
          ((step X O E (Program.ofSet {v | v ∈ variants facts rules})).result p.1.2 p.2.2) K) :=
  ⟨_, information_perm p.1.1 p.1.2 p.2.1 (holes_of_admits p.1.1 p.2.1 p.2.2), result_eq p.1.1 p.1.2 p.2.1⟩

/-! ## Runs -/

/-- **`t` represents `s`**: it is the state with facts of `s`, its knowledge in another order. -/
def Represents (facts : Fin n → Tm) (s : SState O) (t : SchematicRows.State (OneFrame.Terms Tm) (O ⊕ Fin n)) :
    Prop :=
  ∃ K : EquationStore Tm, K.Perm s.knowledge ∧ t = withFacts facts (withKnowledge s K)

omit [DecidableEq O] in
theorem represents_withFacts (s : SState O) : Represents facts s (withFacts facts s) :=
  ⟨s.knowledge, List.Perm.refl _, rfl⟩

/-- **Zig**: a step of the core program over the variants is a step of the schematic program. -/
theorem zig (apart : ∀ r ∈ rules, LeavesFacts facts r) {s s' : SState O}
    {t : SchematicRows.State (OneFrame.Terms Tm) (O ⊕ Fin n)} (represents : Represents facts s t)
    (stepped : Succ (schematicStep O (variants facts rules)).toStep s s') :
    ∃ t', Succ (schematicRowStep (O ⊕ Fin n) rules).toStep t t' ∧ Represents facts s' t' := by
  obtain ⟨K, same, rfl⟩ := represents
  have stepped' : Succ (step X O E (Program.ofSet {v | v ∈ variants facts rules})).toStep s s' :=
    (transition_iff_of_support (by simp) s s').mp stepped
  obtain ⟨g, admitted, rfl⟩ := stepped'
  obtain ⟨r, member, c, length, origin⟩ := mem_variants.mp (Program.mem_ofSet.mp g.member)
  let o : Origin rules n := ⟨r, member, c, length⟩
  let g' : Firing O E (Program.ofSet {v | v ∈ variants facts rules}) (withKnowledge s K).frame := g
  have rule : g'.rule = variant facts o.rule o.choice := origin.symm
  have admitted' : (step X O E (Program.ofSet {v | v ∈ variants facts rules})).Admits
      (s := withKnowledge s K) g' :=
    (admits_reorder s same g).mpr admitted
  refine ⟨_, ⟨inline facts o g', (admits_iff o g' (apart r member) rule).mpr admitted', rfl⟩, ?_⟩
  refine ⟨(inline facts o g').information X, ?_, ?_⟩
  · exact (information_perm o g' rule (holes_of_admits o rule admitted')).trans (information_reorder s same g)
  · exact result_eq o g' rule

/-- **Zag**: a step of the schematic program is a step of the core program over the variants. -/
theorem zag (apart : ∀ r ∈ rules, LeavesFacts facts r) {s : SState O}
    {t t' : SchematicRows.State (OneFrame.Terms Tm) (O ⊕ Fin n)} (represents : Represents facts s t)
    (stepped : Succ (schematicRowStep (O ⊕ Fin n) rules).toStep t t') :
    ∃ s', Succ (schematicStep O (variants facts rules)).toStep s s' ∧ Represents facts s' t' := by
  obtain ⟨K, same, rfl⟩ := represents
  obtain ⟨f, admitted, rfl⟩ := stepped
  have length := readLength_of_admits admitted
  have back := inline_coreOf f (apart _ (Program.mem_ofList.mp f.member.1)) admitted length
  let o := originOf f length
  let g := coreOf f length
  have admittedCore : (step X O E (Program.ofSet {v | v ∈ variants facts rules})).Admits
      (s := withKnowledge s K) g :=
    (admits_iff o g (apart _ (Program.mem_ofList.mp f.member.1)) rfl).mp (back ▸ admitted)
  let g' : Firing O E (Program.ofSet {v | v ∈ variants facts rules}) s.frame := g
  refine ⟨_, (transition_iff_of_support (by simp) s _).mpr ⟨g', (admits_reorder s same g').mp admittedCore, rfl⟩,
    ?_⟩
  refine ⟨(inline facts o g).information X, ?_, ?_⟩
  · exact (information_perm o g rfl (holes_of_admits o rfl admittedCore)).trans (information_reorder s same g')
  · calc f.result X = (inline facts o g).result X := by rw [back]
      _ = _ := result_eq o g rfl

/-- **Runs of the schematic program are runs of the core program over the variants.** -/
theorem reachable_of_schematic (apart : ∀ r ∈ rules, LeavesFacts facts r) {s : SState O}
    {t t' : SchematicRows.State (OneFrame.Terms Tm) (O ⊕ Fin n)} (represents : Represents facts s t)
    (path : Relation.ReflTransGen (Succ (schematicRowStep (O ⊕ Fin n) rules).toStep) t t') :
    ∃ s', Relation.ReflTransGen (Succ (schematicStep O (variants facts rules)).toStep) s s' ∧
      Represents facts s' t' := by
  induction path with
  | refl => exact ⟨s, .refl, represents⟩
  | tail _ last ih =>
      obtain ⟨s₁, path₁, represents₁⟩ := ih
      obtain ⟨s₂, step₂, represents₂⟩ := zag apart represents₁ last
      exact ⟨s₂, path₁.tail step₂, represents₂⟩

/-- **Runs of the core program over the variants are runs of the schematic program.** -/
theorem reachable_of_core (apart : ∀ r ∈ rules, LeavesFacts facts r) {s s' : SState O}
    {t : SchematicRows.State (OneFrame.Terms Tm) (O ⊕ Fin n)} (represents : Represents facts s t)
    (path : Relation.ReflTransGen (Succ (schematicStep O (variants facts rules)).toStep) s s') :
    ∃ t', Relation.ReflTransGen (Succ (schematicRowStep (O ⊕ Fin n) rules).toStep) t t' ∧
      Represents facts s' t' := by
  induction path with
  | refl => exact ⟨t, .refl, represents⟩
  | tail _ last ih =>
      obtain ⟨t₁, path₁, represents₁⟩ := ih
      obtain ⟨t₂, step₂, represents₂⟩ := zig apart represents₁ last
      exact ⟨t₂, path₁.tail step₂, represents₂⟩

/-- **The two are stuck together.** -/
theorem terminal_iff (apart : ∀ r ∈ rules, LeavesFacts facts r) {s : SState O}
    {t : SchematicRows.State (OneFrame.Terms Tm) (O ⊕ Fin n)} (represents : Represents facts s t) :
    (∀ t', ¬ Succ (schematicRowStep (O ⊕ Fin n) rules).toStep t t') ↔
      ∀ s', ¬ Succ (schematicStep O (variants facts rules)).toStep s s' := by
  constructor
  · intro stuck s' stepped
    obtain ⟨t', step', -⟩ := zig apart represents stepped
    exact stuck t' step'
  · intro stuck t' stepped
    obtain ⟨s', step', -⟩ := zag apart represents stepped
    exact stuck s' step'

#print axioms admits_reorder
#print axioms taken_left
#print axioms seen_left
#print axioms inline_coreOf
#print axioms coreOf_inline
#print axioms firingEquiv
#print axioms firingEquiv_result
#print axioms zig
#print axioms zag
#print axioms reachable_of_schematic
#print axioms reachable_of_core
#print axioms terminal_iff

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.SchematicFacts
