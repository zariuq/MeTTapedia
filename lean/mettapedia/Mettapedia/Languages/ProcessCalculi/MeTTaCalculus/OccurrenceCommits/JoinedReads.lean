module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.SourceSemantics
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.LaneSpecialization

/-!
# Two reads are the pairs of separate reads that agree

A match with two patterns, `(match space (, p q) template)`, is a transform with two read
sources (`matchBoth`). Its rows are found one after the other: the second read starts from the
bindings that the first one has made. An index does not work like this. It knows what `p` alone
finds in the store and what `q` alone finds there, before anybody has asked. This module says
that this is enough.

* `step_after_iff`: from the bindings of a step of `p`, the steps of `q` are exactly the steps
  that `q` makes from no bindings, for those that agree with the first ones on the variables that
  the two patterns share. The shared variables keep the values that `p` has given them.
* `matcher_after`: so a matcher that is sound, complete and minimal answers from the bindings of
  `p` what it answers from none, filtered by this agreement, each answer once.
* `answers_matchBoth`: hence the answers of the match are made from the pairs of an answer to `p`
  alone and an answer to `q` alone that agree, one instance of the template for each pair. An
  answer to a pattern alone counts once for each occurrence that gives it (`found`), so an atom
  that is stored twice is there twice.

This holds for every term layer, whatever its theory `E` is. If `E` is equality the two bags are
equal (`answers_matchBoth_eq`). If it is not, they are related by `E`, answer by answer, and
`rel_iff_classes` says what this means for the multiplicities: every class of equal values comes
as often in the one bag as in the other. No answer is lost and none is doubled. What may differ
is which of several equal values stands for its class: from the bindings of `p` a matcher need
not give the same representatives as from none.

The hypotheses on the matcher are those of `SourceSemantics`, and they are needed already for one
read: a matcher that answers twice makes the template twice
(`Controls.raw_every_makes_twice` in `SourceControls`), and one that is not complete misses a row
(`Controls.incomplete_every_misses_row`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources

open Equivalence.Lanes (answers instBag rows_read readRows_makes)

universe uO uV uT uP

variable {O : Type uO} {V : Type uV} {T : Type uT} {P : Type uP}

/-- Nothing is bound. -/
abbrev unbound : Subst V T := fun _ => none

/-! ## Bags up to an equivalence -/

/-- **Bags are related by an equivalence exactly when every class comes as often in both.** -/
theorem rel_iff_classes {α : Type*} {r : α → α → Prop} (equivalence : Equivalence r) {s t : Multiset α} :
    Multiset.Rel r s t ↔ s.map (Quotient.mk ⟨r, equivalence⟩) = t.map (Quotient.mk ⟨r, equivalence⟩) := by
  rw [← Multiset.rel_eq, Multiset.rel_map]
  exact ⟨fun rel => rel.mono fun _ _ _ _ related => Quotient.sound related,
    fun rel => rel.mono fun _ _ _ _ same => Quotient.exact same⟩

/-- Two bags without two related members that cover each other are related. -/
theorem rel_of_cover {α : Type*} {r : α → α → Prop} (equivalence : Equivalence r) {s t : Multiset α}
    (once : (s.map (Quotient.mk ⟨r, equivalence⟩)).Nodup) (once' : (t.map (Quotient.mk ⟨r, equivalence⟩)).Nodup)
    (cover : ∀ x ∈ s, ∃ y ∈ t, r x y) (back : ∀ y ∈ t, ∃ x ∈ s, r x y) : Multiset.Rel r s t := by
  refine (rel_iff_classes equivalence).mpr ((Multiset.Nodup.ext once once').mpr fun c => ?_)
  simp only [Multiset.mem_map]
  constructor
  · rintro ⟨x, held, rfl⟩
    obtain ⟨y, there, related⟩ := cover x held
    exact ⟨y, there, Quotient.sound (equivalence.symm related)⟩
  · rintro ⟨y, held, rfl⟩
    obtain ⟨x, there, related⟩ := back y held
    exact ⟨x, there, Quotient.sound related⟩

/-! ## Agreement on the shared variables -/

section Agree

variable (L : TermLayer V T P)

/-- Two substitutions agree on the variables that two patterns share, up to the theory. -/
def Agree (p q : P) (τ ρ : Subst V T) : Prop := ∀ v ∈ L.vars p, v ∈ L.vars q → Option.Rel L.E (τ v) (ρ v)

variable {L}

private theorem related_symm {a b : Option T} (related : Option.Rel L.E a b) : Option.Rel L.E b a :=
  SubstEquiv.symm (V := Unit) (σ := fun _ => a) (τ := fun _ => b) L.equivalence (fun _ => related) ()

private theorem related_trans {a b c : Option T} (first : Option.Rel L.E a b) (second : Option.Rel L.E b c) :
    Option.Rel L.E a c :=
  SubstEquiv.trans (V := Unit) (σ := fun _ => a) (τ := fun _ => b) (υ := fun _ => c) L.equivalence (fun _ => first)
    (fun _ => second) ()

theorem Agree.of_equiv {p q : P} {τ ρ ρ' : Subst V T} (agree : Agree L p q τ ρ) (same : SubstEquiv L.E ρ ρ') :
    Agree L p q τ ρ' :=
  fun v first second => related_trans (agree v first second) (same v)

/-- A step from no bindings binds the variables of its pattern and no others. -/
theorem TermLayer.Step.unbound_outside {p : P} {t : T} {τ : Subst V T} (step : L.Step unbound p t τ) {v : V}
    (outside : v ∉ L.vars p) : τ v = none := step.only v outside

theorem TermLayer.Step.bound_inside {p : P} {t : T} {τ : Subst V T} (step : L.Step unbound p t τ) {v : V}
    (inside : v ∈ L.vars p) : ∃ u, τ v = some u :=
  Option.isSome_iff_exists.mp ((step.isSome_iff v).mpr (.inr inside))

theorem substEquiv_equivalence : Equivalence (SubstEquiv L.E : Subst V T → Subst V T → Prop) :=
  ⟨SubstEquiv.refl L.equivalence, SubstEquiv.symm L.equivalence, SubstEquiv.trans L.equivalence⟩

variable [DecidableEq V]

/-- **The second read after the first one.** From the bindings that a step of `p` has made, `q`
makes exactly the steps that it makes from no bindings and that agree with `p`'s on the shared
variables. The result has `p`'s bindings on the variables of `p` and `q`'s on the others. -/
theorem step_after_iff {p q : P} {s t : T} {τ υ : Subst V T} (first : L.Step unbound p s τ) :
    L.Step τ q t υ ↔ ∃ ρ, L.Step unbound q t ρ ∧ Agree L p q τ ρ ∧ υ = L.onVars p ρ τ := by
  constructor
  · intro step
    have kept {v : V} (inside : v ∈ L.vars p) : υ v = τ v := by
      obtain ⟨u, bound⟩ := first.bound_inside inside
      rw [bound, step.extends_ v u bound]
    refine ⟨fun v => if v ∈ L.vars q then υ v else none, ⟨fun v u bound => ?_, fun v outside => ?_, ?_⟩, fun v one two => ?_, ?_⟩
    · cases bound
    · simp [outside]
    · obtain ⟨u, inst, same⟩ := step.solves
      exact ⟨u, (L.inst_local _ υ q fun v inside => by simp [inside]).trans inst, same⟩
    · simp only [two, ite_true, kept one]
      exact optionRel_refl L.equivalence _
    · funext v
      unfold TermLayer.onVars
      by_cases one : v ∈ L.vars p
      · simp [one, kept one]
      · by_cases two : v ∈ L.vars q
        · simp [one, two]
        · simp [one, two, step.only v two, first.unbound_outside one]
  · rintro ⟨ρ, second, agree, rfl⟩
    refine ⟨fun v u bound => ?_, fun v outside => ?_, ?_⟩
    · have inside : v ∈ L.vars p := by
        by_contra outside
        rw [first.unbound_outside outside] at bound
        cases bound
      simp [TermLayer.onVars, inside, bound]
    · by_cases one : v ∈ L.vars p
      · simp [TermLayer.onVars, one]
      · simp [TermLayer.onVars, one, second.unbound_outside outside, first.unbound_outside one]
    · obtain ⟨u, inst, same⟩ := second.solves
      have related := L.inst_congr (L.onVars p ρ τ) ρ q fun v two => by
        by_cases one : v ∈ L.vars p
        · simpa [TermLayer.onVars, one] using agree v one two
        · simpa [TermLayer.onVars, one] using optionRel_refl L.equivalence (ρ v)
      rw [inst] at related
      rcases optionRel_iff.mp related with ⟨_, none_⟩ | ⟨w, x, one, two, equal⟩
      · cases none_
      · cases two
        exact ⟨w, one, L.equivalence.trans equal same⟩

/-- Joined with the same first bindings, two answers to the second pattern are equal only if they
were equal alone. -/
theorem equiv_of_onVars {p q : P} {t : T} {τ ρ ρ' : Subst V T} (one : L.Step unbound q t ρ) (two : L.Step unbound q t ρ')
    (agree : Agree L p q τ ρ) (agree' : Agree L p q τ ρ')
    (same : SubstEquiv L.E (L.onVars p ρ τ) (L.onVars p ρ' τ)) : SubstEquiv L.E ρ ρ' := by
  intro v
  by_cases first : v ∈ L.vars p
  · by_cases second : v ∈ L.vars q
    · exact related_trans (related_symm (agree v first second)) (agree' v first second)
    · rw [one.unbound_outside second, two.unbound_outside second]
      exact Option.Rel.none
  · simpa [TermLayer.onVars, first] using same v

theorem onVars_equiv {p : P} {τ ρ ρ' : Subst V T} (same : SubstEquiv L.E ρ ρ') :
    SubstEquiv L.E (L.onVars p ρ τ) (L.onVars p ρ' τ) := by
  intro v
  by_cases first : v ∈ L.vars p
  · simpa [TermLayer.onVars, first] using optionRel_refl L.equivalence (τ v)
  · simpa [TermLayer.onVars, first] using same v

variable {m : Matcher V T P}

open Classical in
/-- **A matcher after a first read**: from the bindings of `p` it answers what it answers from
none, filtered by the agreement on the shared variables, and each answer once. -/
theorem matcher_after (sound : Matcher.Sound L m) (complete : Matcher.Complete L m) (minimal : Matcher.Minimal L m)
    {p q : P} {s : T} (t : T) {τ : Subst V T} (first : L.Step unbound p s τ) :
    Multiset.Rel (SubstEquiv L.E) (m q τ t : Multiset (Subst V T))
      (((m q unbound t : Multiset (Subst V T)).filter (Agree L p q τ)).map fun ρ => L.onVars p ρ τ) := by
  refine rel_of_cover (substEquiv_equivalence (L := L)) ?_ ?_ ?_ ?_
  · rw [Multiset.map_coe, Multiset.coe_nodup, List.Nodup, List.pairwise_map]
    exact (minimal q τ t).imp fun different same => different (Quotient.exact same)
  · rw [Multiset.filter_coe, Multiset.map_coe, Multiset.map_coe, Multiset.coe_nodup, List.Nodup, List.pairwise_map,
      List.pairwise_map]
    refine ((minimal q unbound t).filter _).imp_of_mem fun {ρ ρ'} one two different same => different ?_
    obtain ⟨answer, agree⟩ := List.mem_filter.mp one
    obtain ⟨answer', agree'⟩ := List.mem_filter.mp two
    exact equiv_of_onVars (sound answer) (sound answer') (of_decide_eq_true agree) (of_decide_eq_true agree')
      (Quotient.exact same)
  · intro υ answer
    obtain ⟨ρ, step, agree, rfl⟩ := (step_after_iff first).mp (sound (Multiset.mem_coe.mp answer))
    obtain ⟨ρ', answered, same⟩ := complete (SubstEquiv.refl L.equivalence unbound) step
    refine ⟨L.onVars p ρ' τ, Multiset.mem_map.mpr ⟨ρ', Multiset.mem_filter.mpr ⟨answered, ?_⟩, rfl⟩, ?_⟩
    · exact agree.of_equiv (SubstEquiv.symm L.equivalence same)
    · exact onVars_equiv (SubstEquiv.symm L.equivalence same)
  · intro υ member
    obtain ⟨ρ, held, rfl⟩ := Multiset.mem_map.mp member
    obtain ⟨answer, agree⟩ := Multiset.mem_filter.mp held
    obtain ⟨υ, answered, same⟩ := complete (SubstEquiv.refl L.equivalence τ)
      ((step_after_iff first).mpr ⟨ρ, sound (Multiset.mem_coe.mp answer), agree, rfl⟩)
    exact ⟨υ, answered, same⟩

end Agree

/-! ## The match with two patterns -/

section Match

/-- `(match space (, p q) template)` as a transform: read every match of `p`, for each of them
every match of `q`, and make the template. -/
def matchBoth (p q : P) (template : List P) : Transform V T P := ⟨.cons (.read p) (.cons (.read q) .done), template⟩

variable [DecidableEq O] (L : TermLayer V T P) (m : Matcher V T P) (label : O → T) (S : Finset O)

/-- What a read of `p` alone finds in the store: one substitution for each occurrence and each
answer of the matcher to it. -/
def found (p : P) : Multiset (Subst V T) := (stepRows m label S (.read p) unbound).map Prod.fst

theorem found_eq (p : P) : found m label S p = S.val.bind fun o => (m p unbound (label o) : Multiset (Subst V T)) := by
  simp [found, stepRows, Multiset.map_bind, Function.comp_def]

variable {m label S}

theorem mem_found {p : P} {τ : Subst V T} : τ ∈ found m label S p ↔ ∃ o ∈ S, τ ∈ m p unbound (label o) := by
  simp [found_eq]

variable {L}

/-- The answers of the match, in the order in which its two reads are made. -/
theorem answers_matchBoth_reads (p q : P) (template : List P) :
    answers L m label (matchBoth p q template) S = (found m label S p).bind fun τ =>
      S.val.bind fun o => (m q τ (label o) : Multiset (Subst V T)).bind (instBag L template) := by
  have second (σ : Subst V T) : ((rows L m label S template (.cons (.read q) .done) σ).map fun y => (footprintOf y.2).makes).sum =
      S.val.bind fun o => (m q σ (label o) : Multiset (Subst V T)).bind (instBag L template) := by
    rw [rows_read, Multiset.map_bind, Multiset.sum_bind, Multiset.bind]
    congr 1
    refine Multiset.map_congr rfl fun o _ => ?_
    rw [Multiset.map_bind, Multiset.sum_bind, Multiset.bind]
    congr 1
    exact Multiset.map_congr rfl fun τ _ => readRows_makes template o τ
  have keeps {x : Subst V T × Pick O T} (member : x ∈ stepRows m label S (.read p) unbound) : x.2.footprint.makes = 0 := by
    obtain ⟨o, _, τ, _, rfl⟩ := mem_stepRows_read.mp member
    rfl
  unfold answers Transform.rows matchBoth
  rw [rows, Multiset.map_bind, Multiset.sum_bind, found, Multiset.bind_map, Multiset.bind]
  congr 1
  refine Multiset.map_congr rfl fun x member => ?_
  rw [Multiset.map_map, ← second]
  congr 1
  refine Multiset.map_congr rfl fun y _ => ?_
  rw [Function.comp_apply, footprintOf_cons, Footprint.makes_add, keeps member, zero_add]

omit [DecidableEq O] in
/-- Equal substitutions make equal instances of the template. -/
theorem instBag_rel {σ σ' : Subst V T} (same : SubstEquiv L.E σ σ') (template : List P) :
    Multiset.Rel L.E (instBag L template σ) (instBag L template σ') := by
  unfold instBag
  rcases optionRel_iff.mp (instTemplate_congr same template) with ⟨one, two⟩ | ⟨l, l', one, two, related⟩
  · rw [one, two]
    exact Multiset.Rel.zero
  · rw [one, two]
    exact multisetRel_of_forall₂ related

variable [DecidableEq V]

open Classical in
/-- **The answers of a match with two patterns are made from the pairs that agree**: an answer to
`p` alone and an answer to `q` alone with the same values, up to the theory, for the variables
that the patterns share. Each pair makes one instance of the template. -/
theorem answers_matchBoth (sound : Matcher.Sound L m) (complete : Matcher.Complete L m) (minimal : Matcher.Minimal L m)
    (p q : P) (template : List P) :
    Multiset.Rel L.E (answers L m label (matchBoth p q template) S)
      ((found m label S p).bind fun τ => ((found m label S q).filter (Agree L p q τ)).bind fun ρ =>
        instBag L template (L.onVars p ρ τ)) := by
  rw [answers_matchBoth_reads]
  refine Multiset.rel_bind (r := fun τ τ' => τ = τ' ∧ ∃ s, L.Step unbound p s τ) ?_
    (Multiset.rel_refl_of_refl_on fun τ member => ⟨rfl, ?_⟩)
  · rintro τ _ ⟨rfl, s, first⟩
    dsimp only
    rw [found_eq, Multiset.filter_bind, Multiset.bind_assoc]
    refine Multiset.rel_bind (r := (· = ·)) ?_ Multiset.rel_eq_refl
    rintro o _ rfl
    have second := matcher_after sound complete minimal (q := q) (label o) first
    have made := Multiset.rel_bind (p := L.E) (f := instBag L template) (g := instBag L template)
      (fun _ _ same => instBag_rel same template) second
    rwa [Multiset.bind_map] at made
  · obtain ⟨o, _, answer⟩ := mem_found.mp member
    exact ⟨label o, sound answer⟩

open Classical in
/-- **With equality as the theory the two bags are equal.** -/
theorem answers_matchBoth_eq (sound : Matcher.Sound L m) (complete : Matcher.Complete L m) (minimal : Matcher.Minimal L m)
    (syntactic : ∀ s t, L.E s t → s = t) (p q : P) (template : List P) :
    answers L m label (matchBoth p q template) S =
      (found m label S p).bind fun τ => ((found m label S q).filter (Agree L p q τ)).bind fun ρ =>
        instBag L template (L.onVars p ρ τ) :=
  Multiset.rel_eq.mp ((answers_matchBoth sound complete minimal p q template).mono fun s _ t _ related => syntactic s t related)

end Match

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
