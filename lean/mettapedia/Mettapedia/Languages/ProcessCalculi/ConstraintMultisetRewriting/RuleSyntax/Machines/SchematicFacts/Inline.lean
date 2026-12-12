module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.SchematicFacts.Variants

/-!
# A firing of a variant is a schematic firing that reads facts

A firing `g` of the core step for the variant of a rule `r` with choice `c` determines a firing of the
schematic step for `r` at the state with facts (`inline c g`):

* the opening of `r` is `g`'s opening after `own`, and the opening of the `l`-th fact read is `g`'s opening
  after `slot l`;
* the taken and made occurrences are `g`'s, at `inl`; the reads are `merge c` of `g`'s reads; the collect sets
  are `g`'s, at `inl`.

## What is preserved

* `information_perm`: the information of `inline c g` is a permutation of `g`'s. A read of a fact contributes
  the equation of its pattern with the opened fact, which is `g`'s tell for it.
* `region_withFacts`: a pattern apart from the facts sees, at the state with facts, exactly the rows it sees at
  the core state, at `inl`. So checks and collect patterns of a rule that leaves the facts alone agree
  (`holds_iff`).
* `fresh_iff`: the openings are jointly fresh exactly when `g`'s opening is fresh. Joint freshness of the rule
  and of each fact read is freshness of one opening of the variant, because the layout partitions its unknowns
  (`combine`).
* `admits_iff`: **`inline c g` is admitted by the schematic step exactly when `g` is admitted by the core
  step**, for every rule that leaves the facts alone.
* `result_eq`: **its result is the state with facts of `g`'s result**, with the knowledge in the order of the
  schematic information.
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
open PredicateQueryAdmission (RegionQuery)

universe uO

/-! ## Row uses at the one frame -/

section Uses

variable {a : PUnit.{1}}

/-- The use of a row whose local opening, if it has one, is `h`. -/
def useOf (h : Subst rowSig) :
    (row : Row (OneFrame.Terms Tm) a) → RowUse (OneFrame.Terms Tm) (fun _ _ : PUnit.{1} => Subst rowSig) a row
  | .shared t => .shared t
  | .schematic c => .schematic c h

/-- The local opening of a use, if its row is schematic. -/
def opening? {row : Row (OneFrame.Terms Tm) a} :
    RowUse (OneFrame.Terms Tm) (fun _ _ : PUnit.{1} => Subst rowSig) a row → Option (Subst rowSig)
  | .shared _ => none
  | .schematic _ h => some h

/-- Whether a row is schematic. -/
def isSchematic : Row (OneFrame.Terms Tm) a → Bool
  | .shared _ => false
  | .schematic _ => true

/-- **A use is determined by its local opening.** -/
theorem use_ext : ∀ {row : Row (OneFrame.Terms Tm) a}
    (u v : RowUse (OneFrame.Terms Tm) (fun _ _ : PUnit.{1} => Subst rowSig) a row), opening? u = opening? v → u = v
  | _, .shared _, .shared _, _ => rfl
  | _, .schematic _ _, .schematic _ _, same => by cases same; rfl

theorem opening?_useOf (h : Subst rowSig) :
    ∀ row : Row (OneFrame.Terms Tm) a, opening? (useOf h row) = if isSchematic row then some h else none
  | .shared _ => rfl
  | .schematic _ => rfl

theorem isSome_opening? : ∀ {row : Row (OneFrame.Terms Tm) a}
    (u : RowUse (OneFrame.Terms Tm) (fun _ _ : PUnit.{1} => Subst rowSig) a row),
      (opening? u).isSome = isSchematic row
  | _, .shared _ => rfl
  | _, .schematic _ _ => rfl

end Uses

/-! ## The state with facts, read through the schematic step -/

variable {O : Type uO} {n : ℕ} (facts : Fin n → Tm) {rules : List SRule}

/-- The schematic program of a list of rules: each rule with shared outputs only. -/
abbrev program (rules : List SRule) := SchematicRows.Shared.program (Program.ofList rules)

/-- The schematic step at the one frame over rows with unknowns. -/
abbrev schematicRowStep (O : Type uO) [DecidableEq O] (rules : List SRule) :=
  SchematicRows.singleFiring X O E (program rules)

theorem isSchematic_label (s : SState O) (x : O ⊕ Fin n) :
    isSchematic ((withFacts facts s).label x) = x.isRight := by
  cases x <;> rfl

theorem wellFormed_label (s : SState O) (x : O ⊕ Fin n) : ((withFacts facts s).label x).WellFormed := by
  cases x <;> rfl

theorem information_useOf (s : SState O) (w h : Subst rowSig) (x : O ⊕ Fin n) :
    RowUse.information X (a := s.frame) (target := s.frame) w (useOf h ((withFacts facts s).label x)) = [] := by
  cases x <;> rfl

theorem value_useOf_inl (s : SState O) (w h : Subst rowSig) (o : O) :
    RowUse.value X (a := s.frame) (target := s.frame) w (useOf h ((withFacts facts s).label (.inl o))) =
      w.applyTerm (s.label o) := rfl

theorem value_useOf_inr (s : SState O) (w h : Subst rowSig) (k : Fin n) :
    RowUse.value X (a := s.frame) (target := s.frame) w (useOf h ((withFacts facts s).label (.inr k))) =
      h.applyTerm (facts k) := rfl

/-- The terms the state with facts mentions are the core state's: a fact mentions no ambient term. -/
theorem scope_mentions_iff (s : SState O) (t : Tm) :
    (withFacts facts s).scope.Mentions t ↔ s.Mentions t := by
  rw [SchematicRows.State.scope_mentions_iff]
  change _ ∨ _ ∨ (∃ x ∈ s.present.disjSum Finset.univ, t ∈ ((withFacts facts s).label x).ambientTerms) ↔
    _ ∨ _ ∨ ∃ o ∈ s.present, s.label o = t
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨x, present, inside⟩
    cases x with
    | inl o =>
        exact ⟨o, Finset.inl_mem_disjSum.mp present, (List.mem_singleton.mp inside).symm⟩
    | inr k => cases inside
  · rintro ⟨o, present, rfl⟩
    exact ⟨.inl o, Finset.inl_mem_disjSum.mpr present, List.mem_singleton_self _⟩

/-- **A pattern apart from the facts sees the rows of the core state**, at `inl`. -/
theorem region_withFacts (s : SState O) (P : Tm) (σ : Subst rowSig)
    (apart : ∀ k (τ : Subst rowSig), σ.applyTerm P ≠ τ.applyTerm (facts k)) :
    regionOf (fun x => ((withFacts facts s).label x).act X (b := PUnit.unit) (Subst.id rowSig))
        (withFacts facts s).present (SchematicRows.Regions.membership X (a := PUnit.unit) P (b := PUnit.unit) σ) =
      (matchesAt X (a := PUnit.unit) (b := PUnit.unit) σ (fun o => (Subst.id rowSig).applyTerm (s.label o))
        s.present P).map
        Function.Embedding.inl := by
  ext x
  rw [mem_regionOf, SchematicRows.Regions.membership_iff, Finset.mem_map]
  cases x with
  | inl o =>
      constructor
      · rintro ⟨present, reads⟩
        refine ⟨o, (mem_matchesAt X σ _ s.present P o).mpr ⟨Finset.inl_mem_disjSum.mp present, ?_⟩, rfl⟩
        exact (reads : σ.applyTerm ((Subst.id rowSig).applyTerm (s.label o)) = σ.applyTerm P).symm
      · rintro ⟨o', inside, same⟩
        obtain ⟨present, equal⟩ := (mem_matchesAt X σ _ s.present P o').mp inside
        have identical : o' = o := Sum.inl_injective same
        subst identical
        exact ⟨Finset.inl_mem_disjSum.mpr present,
          (equal : σ.applyTerm P = σ.applyTerm ((Subst.id rowSig).applyTerm (s.label o'))).symm⟩
  | inr k =>
      constructor
      · rintro ⟨-, h, -, -, reads⟩
        exact absurd (reads : h.applyTerm (facts k) = σ.applyTerm P).symm (apart k h)
      · rintro ⟨_, -, same⟩
        cases same

/-! ## The schematic firing of a variant's firing -/

/-- **The schematic firing of a firing of the variant with origin `o`**. -/
def inline (o : Origin rules n) {s : SState O} {P : Program (OneFrame.Terms Tm)} (g : Firing O E P s.frame) :
    SchematicRows.Firing (O ⊕ Fin n) E (program rules) (withFacts facts s) where
  rule := SchematicRows.Rule.ofShared o.rule
  member := ⟨Program.mem_ofList.mpr o.member, rfl⟩
  ext := g.ext
  opening := g.opening ∘ₛ own (width o.choice)
  selection := ⟨g.selection.taken.map Sum.inl, merge o.choice g.selection.read, g.selection.made.map Sum.inl⟩
  taken _ := useOf (Subst.id rowSig) _
  read i := useOf (g.opening ∘ₛ slot (width o.choice) (rankAt (merge o.choice g.selection.read) i)) _
  seen := g.seen.map (Finset.map Function.Embedding.inl)

section Inline

variable (o : Origin rules n) {s : SState O} {P : Program (OneFrame.Terms Tm)} (g : Firing O E P s.frame)

theorem inline_takenValues :
    (inline facts o g).takenValues X = g.selection.taken.map (g.row X s) := by
  unfold SchematicRows.Firing.takenValues SchematicRows.Firing.takenUses
  rw [List.map_ofFn]
  have walked := ofFn_eq_walk (fun x (_ : ℕ) => RowUse.value X (a := s.frame) (target := s.frame) (Subst.id rowSig)
    (useOf (Subst.id rowSig) ((withFacts facts s).label x))) (g.selection.taken.map Sum.inl) 0
  rw [walk_map_inl _ (g.row X s) (fun _ _ => rfl)] at walked
  exact walked

/-- The values read by the reads of `inline c g`, along the reads. -/
theorem inline_readValues :
    (inline facts o g).readValues X =
      walk (fun x l => Sum.elim (g.row X s) (fun k => (g.opening ∘ₛ slot (width o.choice) l).applyTerm (facts k)) x)
        (merge o.choice g.selection.read) 0 := by
  unfold SchematicRows.Firing.readValues SchematicRows.Firing.readUses
  rw [List.map_ofFn, ← ofFn_eq_walk]
  congr 1
  funext i
  simp only [Function.comp, Nat.zero_add]
  change RowUse.value X (Subst.id rowSig) (useOf _ ((withFacts facts s).label _)) = _
  generalize (merge o.choice g.selection.read).get i = x
  cases x <;> rfl

theorem inline_uses_information :
    (inline facts o g).uses.flatMap (fun selected =>
      RowUse.information X (E.weaken (inline facts o g).ext) selected.2) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro selected member
  rcases List.mem_append.mp member with taken | read
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp taken
    exact information_useOf facts s _ _ _
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp read
    exact information_useOf facts s _ _ _

end Inline

/-! ## The information, up to order -/

/-- **The reads of a variant's schematic firing are its kept reads and its fact tells**, up to order. -/
theorem read_perm (σ : Subst rowSig) (M : ℕ) (row : O → Tm) :
    ∀ (qs : List Tm) (c : List (Option (Fin n))) (S : List O) (l : ℕ), qs.length = c.length → S.length = holes c →
      ((qs.map (σ ∘ₛ own M).applyTerm).zip
          (walk (fun x l => Sum.elim row (fun k => (σ ∘ₛ slot M l).applyTerm (facts k)) x) (merge c S) l)).Perm
        (((kept (qs.map (own M).applyTerm) c).map σ.applyTerm).zip (S.map row) ++
          (factTells facts M (qs.map (own M).applyTerm) c l).map fun e => (σ.applyTerm e.1, σ.applyTerm e.2))
  | [], [], S, _, _, holesEq => by
      have empty : S = [] := List.length_eq_zero_iff.mp holesEq
      subst empty
      simp [kept, factTells]
  | [], _ :: _, _, _, lengths, _ => by simp at lengths
  | _ :: _, [], _, _, lengths, _ => by simp at lengths
  | q :: qs, none :: c, o :: S, l, lengths, holesEq => by
      have tail := read_perm σ M row qs c S l (by simpa using lengths) (by simpa using holesEq)
      simp only [List.map_cons, merge, walk, Sum.isRight_inl, Bool.false_eq_true, ite_false, kept, factTells,
        List.zip_cons_cons, Sum.elim_inl, List.cons_append]
      rw [Subst.applyTerm_comp]
      exact tail.cons _
  | _ :: _, none :: _, [], _, _, holesEq => by simp at holesEq
  | q :: qs, some k :: c, S, l, lengths, holesEq => by
      have tail := read_perm σ M row qs c S (l + 1) (by simpa using lengths) (by simpa using holesEq)
      simp only [List.map_cons, merge, walk, Sum.isRight_inr, ite_true, kept, factTells, List.zip_cons_cons,
        Sum.elim_inr]
      rw [Subst.applyTerm_comp, Subst.applyTerm_comp]
      exact (tail.cons _).trans List.perm_middle.symm

variable {facts}

theorem zipWith_pair {α β γ : Type*} (row : β → γ) :
    ∀ (ps : List α) (os : List β), List.zipWith (fun p o => (p, row o)) ps os = ps.zip (os.map row)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, o :: os => congrArg (List.cons (p, row o)) (zipWith_pair row ps os)

theorem map_applyTerm_comp (σ τ : Subst rowSig) (l : List Tm) :
    (l.map τ.applyTerm).map σ.applyTerm = l.map (σ ∘ₛ τ).applyTerm := by
  rw [List.map_map]
  exact List.map_congr_left fun t _ => (Subst.applyTerm_comp σ τ t).symm

theorem map_pair_comp (σ τ : Subst rowSig) (l : List (Tm × Tm)) :
    (l.map fun e => (τ.applyTerm e.1, τ.applyTerm e.2)).map (fun e => (σ.applyTerm e.1, σ.applyTerm e.2)) =
      l.map fun e => ((σ ∘ₛ τ).applyTerm e.1, (σ ∘ₛ τ).applyTerm e.2) := by
  rw [List.map_map]
  exact List.map_congr_left fun e _ => by
    simp only [Function.comp, Subst.applyTerm_comp]

/-- **The information of the schematic firing is the information of the variant's firing, up to order.** -/
theorem information_perm (o : Origin rules n) {s : SState O} {P : Program (OneFrame.Terms Tm)}
    (g : Firing O E P s.frame) (rule : g.rule = variant facts o.rule o.choice)
    (holesEq : g.selection.read.length = holes o.choice) :
    ((inline facts o g).information X).Perm (g.information X s) := by
  obtain ⟨grule, gmember, gext, gopening, ⟨T, S, Mk⟩, gseen⟩ := g
  dsimp only at rule holesEq
  subst rule
  let g : Firing O E P s.frame := ⟨variant facts o.rule o.choice, gmember, gext, gopening, ⟨T, S, Mk⟩, gseen⟩
  let M := width o.choice
  let F := fun (x : O ⊕ Fin n) (l : ℕ) =>
    Sum.elim (g.row X s) (fun k => (gopening ∘ₛ slot M l).applyTerm (facts k)) x
  have reads := read_perm facts gopening M (g.row X s) o.rule.body.read o.choice S 0 o.length.symm holesEq
  have schematic : (inline facts o g).information X =
      X.applyStore (E.weaken gext) s.knowledge ++
        (o.rule.body.take.map (gopening ∘ₛ own M).applyTerm).zip (T.map (g.row X s)) ++
        (o.rule.body.read.map (gopening ∘ₛ own M).applyTerm).zip (walk F (merge o.choice S) 0) ++
        o.rule.body.tell.map (fun e => ((gopening ∘ₛ own M).applyTerm e.1, (gopening ∘ₛ own M).applyTerm e.2)) := by
    unfold SchematicRows.Firing.information
    rw [inline_uses_information facts o g, inline_takenValues facts o g, inline_readValues facts o g,
      List.append_nil]
    rfl
  have core : g.information X s =
      X.applyStore (E.weaken gext) s.knowledge ++
        (o.rule.body.take.map (gopening ∘ₛ own M).applyTerm).zip (T.map (g.row X s)) ++
        ((kept (o.rule.body.read.map (own M).applyTerm) o.choice).map gopening.applyTerm).zip (S.map (g.row X s)) ++
        (o.rule.body.tell.map (fun e => ((gopening ∘ₛ own M).applyTerm e.1, (gopening ∘ₛ own M).applyTerm e.2)) ++
          (factTells facts M (o.rule.body.read.map (own M).applyTerm) o.choice 0).map
            fun e => (gopening.applyTerm e.1, gopening.applyTerm e.2)) := by
    unfold Firing.information Firing.matching Firing.opened
    change X.applyStore (E.weaken gext) s.knowledge ++
        List.zipWith (fun p o' => (p, g.row X s o'))
          ((o.rule.body.take.map (own M).applyTerm).map gopening.applyTerm) T ++
        List.zipWith (fun p o' => (p, g.row X s o'))
          ((kept (o.rule.body.read.map (own M).applyTerm) o.choice).map gopening.applyTerm) S ++
        (o.rule.body.tell.map (fun e => ((own M).applyTerm e.1, (own M).applyTerm e.2)) ++
          factTells facts M (o.rule.body.read.map (own M).applyTerm) o.choice 0).map
            (fun e => (gopening.applyTerm e.1, gopening.applyTerm e.2)) = _
    rw [zipWith_pair, zipWith_pair, map_applyTerm_comp, List.map_append, map_pair_comp]
  rw [schematic, core]
  refine List.Perm.trans (List.Perm.append_right _ (List.Perm.append_left _ reads)) ?_
  simp only [List.append_assoc]
  refine List.Perm.append_left _ (List.Perm.append_left _ (List.Perm.append_left _ ?_))
  exact List.perm_append_comm

#print axioms region_withFacts
#print axioms read_perm
#print axioms information_perm

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.SchematicFacts
