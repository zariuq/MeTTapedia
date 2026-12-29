module

public import Mathlib.Order.WellFoundedSet

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Locality
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.AnnotatedRunsFunding

/-!
# Prices on rule occurrences

A price attaches to a site. It adds a fixed number of takes to that site's
rule without changing its local frame or opening. The extra pattern is a
closed term in the sense that it is preserved by every substitution.

The charged and original firings at one store have the same solutions
when the selected payments really are coins. A comparison between stores
with and without coins also has to respect the regions of every observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Prices

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled fire mem_fire)

universe uO uT uH uE uOcc uSite

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {O : Type uOcc} {E : Extensions.{uO, uH, uE} Hom} {P : Program.{uO, uT, uSite} Tm}

/-- A token that is unchanged by weakening, opening or solving. -/
structure Coin (X : Frames Tm Hom) where
  term : (a : Obj) → Tm a
  fixed : ∀ {a b : Obj} (u : Hom a b), X.act u (term a) = term b

variable {X : Frames Tm Hom} (c : Coin X) (price : P.Site → ℕ)

def charge (n : ℕ) (r : Rule Tm) : Rule Tm :=
  { r with body := { r.body with take := r.body.take ++ List.replicate n (c.term r.locals) } }

def program (P : Program Tm) (cost : P.Site → ℕ) : Program Tm :=
  ⟨P.Site, fun i => charge c (cost i) (P.rule i)⟩

/-- Preserve the site, opening, all witnesses and the original selection in order. -/
def pay {a : Obj} (f : Firing O E P a) (coins : List O) : Firing O E (program c P price) a where
  rule := charge c (price f.site) f.rule
  occurrence := ⟨f.site, congrArg (charge c (price f.site)) f.rule_site⟩
  ext := f.ext
  opening := f.opening
  selection := { f.selection with taken := f.selection.taken ++ coins }
  seen := f.seen

variable {s : State Tm O} (f : Firing O E P s.frame) {coins : List O}

/-- At the opened terms, the rule and selection are the token-metered
ones. All region queries and their witnesses are retained. -/
theorem opened_pay (size : coins.length = price f.site)
    {S : Type*} (queries : List (PredicateQueryAdmission.RegionQuery (Tm (E.target f.ext)) S O)) :
    AnnotatedRuns.Firing.mk ((pay c price f coins).opened X) queries (pay c price f coins).selection =
      (AnnotatedRuns.Firing.mk (f.opened X) queries f.selection).metered (c.term _) coins := by
  have copies : coins.map (fun _ => c.term (E.target f.ext)) =
      List.replicate (price f.site) (c.term (E.target f.ext)) := by
    rw [← size]
    clear size
    induction coins with
    | nil => rfl
    | cons o rest ih => simp only [List.map_cons, List.length_cons, List.replicate_succ, ih]
  simp only [AnnotatedRuns.Firing.metered, pay, charge, Firing.opened, RuleInstance.map,
    List.map_append, List.map_replicate, c.fixed, copies]

theorem fresh_pay (coins : List O) : (pay c price f coins).Fresh X s ↔ f.Fresh X s := by
  have terms (t : Tm f.rule.locals) :
      t ∈ (pay c price f coins).rule.terms ↔ t ∈ f.rule.terms ∨
        (price f.site ≠ 0 ∧ t = c.term f.rule.locals) := by
    change t ∈ (f.rule.body.take ++ List.replicate (price f.site) (c.term f.rule.locals)) ++
      f.rule.body.read ++ f.rule.body.tell.map Prod.fst ++ f.rule.body.tell.map Prod.snd ++
      f.rule.body.checks.flatMap checkTerms ++ f.rule.body.produce ++ f.rule.collect ↔ _
    simp only [Rule.terms, List.mem_append, List.mem_replicate]
    tauto
  constructor
  · intro fresh b g h
    obtain ⟨u, state, rule⟩ := fresh b g h
    exact ⟨u, state, fun t member => rule t ((terms t).mpr (.inl member))⟩
  · intro fresh b g h
    change Hom f.rule.locals b at h
    obtain ⟨u, state, rule⟩ := fresh b g h
    refine ⟨u, state, fun t member => ?_⟩
    rcases (terms t).mp member with inside | ⟨_, rfl⟩
    · exact rule t inside
    · change X.E (X.act u (X.act f.opening (c.term _))) (X.act h (c.term _))
      rw [c.fixed, c.fixed, c.fixed]
      exact (X.equivalence _).refl _

/-- Knowledge after inserting any number of reflexive payment equations.
The syntactic condition controls the terms mentioned by freshness as well
as the solutions inspected by guards. -/
structure Extra {a : Obj} (K K' : EquationStore (Tm a)) : Prop where
  keeps : K ⊆ K'
  only : ∀ e ∈ K', e ∈ K ∨ e = (c.term a, c.term a)

namespace Extra

variable {c} {a b : Obj} {K K' L L' : EquationStore (Tm a)}

theorem refl (c : Coin X) (K : EquationStore (Tm a)) : Extra c K K :=
  ⟨List.Subset.refl _, fun _ member => .inl member⟩

theorem same (h : Extra c K K') : X.Equivalent K' K := by
  intro b u
  refine ⟨Frames.models_of_subset (fun _ m => h.keeps m), ?_⟩
  intro solved e member
  rcases h.only e member with present | rfl
  · exact solved _ present
  · exact (X.equivalence _).refl _

theorem append (h : Extra c K K') (g : Extra c L L') : Extra c (K ++ L) (K' ++ L') := by
  refine ⟨?_, ?_⟩
  · intro e member
    exact List.mem_append.mpr ((List.mem_append.mp member).imp (fun m => h.keeps m) (fun m => g.keeps m))
  · intro e member
    rcases List.mem_append.mp member with left | right
    · exact (h.only e left).imp_left (List.mem_append_left _)
    · exact (g.only e right).imp_left (List.mem_append_right _)

theorem along (h : Extra c K K') (u : Hom a b) :
    Extra c (X.applyStore u K) (X.applyStore u K') := by
  refine ⟨?_, ?_⟩
  · intro e member
    obtain ⟨p, present, rfl⟩ := List.mem_map.mp member
    exact List.mem_map.mpr ⟨p, h.keeps present, rfl⟩
  · intro e member
    obtain ⟨p, present, rfl⟩ := List.mem_map.mp member
    rcases h.only p present with old | rfl
    · exact .inl (List.mem_map.mpr ⟨p, old, rfl⟩)
    · exact .inr (Prod.ext (c.fixed u) (c.fixed u))

end Extra

def stocked (s : State Tm O) [DecidableEq O] (purse : List O) (K : EquationStore (Tm s.frame)) :
    State Tm O := ⟨s.frame, K, s.present ∪ purse.toFinset, s.label⟩

theorem extra_matching (size : coins.length = price f.site)
    (labelled : ∀ o ∈ coins, s.label o = c.term s.frame)
    (lengths : f.rule.body.take.length = f.selection.taken.length) :
    Extra c (f.matching X s (f.opened X).take f.selection.taken)
      ((pay c price f coins).matching X s ((pay c price f coins).opened X).take
        (pay c price f coins).selection.taken) := by
  have split : (f.rule.body.take.map (X.act f.opening)).length = f.selection.taken.length := by
    simpa using lengths
  change Extra c (f.matching X s (f.opened X).take f.selection.taken)
    (f.matching X s ((f.rule.body.take ++ List.replicate (price f.site) (c.term _)).map
      (X.act f.opening)) (f.selection.taken ++ coins))
  simp only [Firing.matching, Firing.opened, RuleInstance.map, List.map_append,
    List.map_replicate, c.fixed, ← size]
  rw [List.zipWith_append split]
  refine ⟨fun _ h => List.mem_append_left _ h, fun e member =>
    (List.mem_append.mp member).imp_right ?_⟩
  clear size member
  induction coins with
  | nil => simp
  | cons o rest ih =>
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.mem_cons]
    rintro (rfl | later)
    · exact Prod.ext rfl (by unfold Firing.row; rw [labelled o List.mem_cons_self, c.fixed])
    · exact ih (fun x mem => labelled x (List.mem_cons_of_mem _ mem)) later

/-- Matching the extra rows adds only reflexive equations. -/
theorem information_pay (size : coins.length = price f.site)
    (labelled : ∀ o ∈ coins, s.label o = c.term s.frame)
    (lengths : f.rule.body.take.length = f.selection.taken.length) :
    X.Equivalent ((pay c price f coins).information X s) (f.information X s) := by
  have extra := extra_matching c price f size labelled lengths
  exact ((((Extra.refl c (X.applyStore (E.weaken f.ext) s.knowledge)).append extra).append
    (Extra.refl c (f.matching X s (f.opened X).read f.selection.read))).append
    (Extra.refl c (f.opened X).tell)).same

variable [DecidableEq O]

/-- Admission at the same store. Payment must be present, distinct and
unused by any take or read of the original firing. -/
theorem admits_pay (size : coins.length = price f.site)
    (labelled : ∀ o ∈ coins, s.label o = c.term s.frame) :
    (pay c price f coins).Admits X s ↔ f.Admits X s ∧ coins.Nodup ∧ coins.toFinset ⊆ s.present ∧
      Disjoint f.selection.taken.toFinset coins.toFinset ∧
      Disjoint coins.toFinset f.selection.read.toFinset := by
  have shape : (pay c price f coins).Shapes X s ↔ f.Shapes X s ∧ coins.Nodup ∧
      Disjoint f.selection.taken.toFinset coins.toFinset := by
    unfold Firing.Shapes
    rw [fresh_pay]
    simp only [pay, charge, List.length_append, List.length_replicate, size, Nat.add_right_cancel_iff,
      List.nodup_append, Finset.disjoint_left, List.mem_toFinset]
    have separate : (∀ a ∈ f.selection.taken, ∀ b ∈ coins, a ≠ b) ↔
        ∀ ⦃a⦄, a ∈ f.selection.taken → a ∉ coins := by
      exact ⟨fun h a ha hb => h a ha a hb rfl, fun h a ha b hb eq => h ha (eq ▸ hb)⟩
    rw [separate]
    tauto
  have enabled : Enabled (fun _ : O => ()) s.present ((pay c price f coins).selection.commit (T := Unit)) ↔
      Enabled (fun _ : O => ()) s.present (f.selection.commit (T := Unit)) ∧ coins.toFinset ⊆ s.present ∧
        Disjoint coins.toFinset f.selection.read.toFinset := by
    simp only [pay, Selection.commit, List.toFinset_append]
    constructor
    · rintro ⟨take, read, apart, fresh, queries⟩
      obtain ⟨old, more⟩ := Finset.union_subset_iff.mp take
      obtain ⟨used, other⟩ := Finset.disjoint_union_left.mp apart
      exact ⟨⟨old, read, used, fresh, queries⟩, more, other⟩
    · rintro ⟨⟨take, read, apart, fresh, queries⟩, more, other⟩
      exact ⟨Finset.union_subset_iff.mpr ⟨take, more⟩, read, Finset.disjoint_union_left.mpr
        ⟨apart, other⟩, fresh, queries⟩
  constructor
  · rintro ⟨shapes, present, ⟨b, u, solved⟩, asks⟩
    obtain ⟨old, distinct, disjoint⟩ := shape.mp shapes
    obtain ⟨yes, funds, kept⟩ := enabled.mp present
    have same := information_pay c price f size labelled old.2.2.2.1
    exact ⟨⟨old, yes, ⟨b, u, (same b u).mp solved⟩, fun d v h => asks d v ((same d v).mpr h)⟩,
      distinct, funds, disjoint, kept⟩
  · rintro ⟨⟨old, yes, ⟨b, u, solved⟩, asks⟩, distinct, funds, disjoint, kept⟩
    have same := information_pay c price f size labelled old.2.2.2.1
    exact ⟨shape.mpr ⟨old, distinct, disjoint⟩, enabled.mpr ⟨yes, funds, kept⟩,
      ⟨b, u, (same b u).mpr solved⟩, fun d v h => asks d v ((same d v).mp h)⟩

omit [DecidableEq O] in
/-- Every well-shaped firing of the priced program splits at
the original take arity into a firing and its list of payment rows. -/
theorem decompose (g : Firing O E (program c P price) s.frame) (shape : g.Shapes X s) :
    ∃ (old : Firing O E P s.frame) (money : List O), g = pay c price old money ∧
      money.length = price old.site ∧ old.rule.body.take.length = old.selection.taken.length := by
  rcases g with ⟨rule, ⟨i, rfl⟩, ext, opening, ⟨taken, read, made⟩, seen⟩
  let n := (P.rule i).body.take.length
  have arity : taken.length = n + price i := by
    simpa [n, program, charge] using shape.2.2.2.1.symm
  let old : Firing O E P s.frame :=
    ⟨P.rule i, P.occurrence i, ext, opening, ⟨taken.take n, read, made⟩, seen⟩
  refine ⟨old, taken.drop n, ?_, ?_, ?_⟩
  · simp only [pay, old, List.take_append_drop]
    rfl
  · change (taken.drop n).length = price i
    simp [arity]
  · change n = (taken.take n).length
    simp [arity]

/-- A store separates its coins if no future substitution can make
a different row into a coin. No restriction is needed on its other labels. -/
def Separated (s : State Tm O) : Prop :=
  ∀ o ∈ s.present, ∀ b (u : Hom s.frame b),
    X.E (c.term b) (X.act u (s.label o)) → s.label o = c.term s.frame

theorem payment_label (size : coins.length = price f.site)
    (lengths : f.rule.body.take.length = f.selection.taken.length)
    (separated : Separated c s) (admits : (pay c price f coins).Admits X s) :
    ∀ o ∈ coins, s.label o = c.term s.frame := by
  intro o member
  obtain ⟨b, u, solved⟩ := admits.2.2.1
  change Hom (E.target f.ext) b at u
  have present : o ∈ s.present :=
    admits.2.1.taken_subset (by simp [pay, Selection.commit, member])
  apply separated o present b (X.comp u (E.weaken f.ext))
  have paired : (c.term (E.target f.ext), o) ∈
      ((pay c price f coins).opened X).take.zip (pay c price f coins).selection.taken := by
    change _ ∈ ((f.rule.body.take ++ List.replicate (price f.site) (c.term _)).map
      (X.act f.opening)).zip (f.selection.taken ++ coins)
    rw [List.map_append, List.map_replicate, c.fixed, List.zip_append (by simpa using lengths)]
    apply List.mem_append_right
    obtain ⟨p, hp⟩ := exists_mem_zip_right (List.replicate (price f.site) (c.term (E.target f.ext)))
      coins (by rw [List.length_replicate, size]) o member
    obtain rfl := (List.mem_replicate.mp (List.of_mem_zip hp).1).2
    exact hp
  have holds := (pay c price f coins).take_solved (s := s) (X := X) solved paired
  change X.E (X.act u (c.term _)) (X.act u (X.act (E.weaken f.ext) (s.label o))) at holds
  rw [X.act_comp, ← c.fixed u]
  exact holds

/-- All and only the funded firings. The quantified firing on the left
can use any site, extension, opening and selection of the priced program. -/
theorem admitted_iff (separated : Separated c s) (g : Firing O E (program c P price) s.frame) :
    g.Admits X s ↔ ∃ (old : Firing O E P s.frame) (money : List O),
      g = pay c price old money ∧ old.Admits X s ∧ money.length = price old.site ∧
      (∀ o ∈ money, s.label o = c.term s.frame) ∧ money.Nodup ∧ money.toFinset ⊆ s.present ∧
      Disjoint old.selection.taken.toFinset money.toFinset ∧
      Disjoint money.toFinset old.selection.read.toFinset := by
  constructor
  · intro admits
    obtain ⟨old, money, rfl, size, lengths⟩ := decompose c price g admits.1
    have labels := payment_label c price old size lengths separated admits
    obtain ⟨valid, funded⟩ := (admits_pay c price old size labels).mp admits
    exact ⟨old, money, rfl, valid, size, labels, funded⟩
  · rintro ⟨old, money, rfl, valid, size, labels, funded⟩
    exact (admits_pay c price old size labels).mpr ⟨valid, funded⟩

theorem result_pay (size : coins.length = price f.site)
    (labelled : ∀ o ∈ coins, s.label o = c.term s.frame)
    (admits : (pay c price f coins).Admits X s) :
    X.Equivalent ((pay c price f coins).result X s).knowledge (f.result X s).knowledge ∧
      ((pay c price f coins).result X s).label = (f.result X s).label ∧
      ((pay c price f coins).result X s).present = (f.result X s).present \ coins.toFinset := by
  obtain ⟨valid, _, supplied, _⟩ := (admits_pay c price f size labelled).mp admits
  refine ⟨information_pay c price f size labelled valid.1.2.2.2.1, rfl, ?_⟩
  have apart := Finset.disjoint_of_subset_right supplied valid.2.1.fresh
  ext o
  have outside : o ∈ f.selection.made → o ∈ coins → False :=
    fun made paid => Finset.disjoint_left.mp apart (by simpa [Selection.commit] using made)
      (List.mem_toFinset.mpr paid)
  simp only [Firing.result, pay, mem_fire, Selection.commit, List.mem_toFinset, List.mem_append,
    Finset.mem_sdiff]
  tauto

variable {K : EquationStore (Tm s.frame)} {purse : List O}

/-- A fresh opening remains fresh after adding closed rows and their
reflexive equations. This is stronger than preserving just solvability. -/
theorem fresh_stocked (fresh : f.Fresh X s)
    (extra : Extra c s.knowledge K) (labels : ∀ o ∈ purse, s.label o = c.term s.frame) :
    f.Fresh X (stocked s purse K) := by
  intro b g h
  change Hom s.frame b at g
  obtain ⟨u, state, rule⟩ := fresh b g h
  have fixed : X.E (X.act u (X.act (E.weaken f.ext) (c.term s.frame))) (X.act g (c.term s.frame)) := by
    simp only [c.fixed]
    exact (X.equivalence _).refl _
  refine ⟨u, ?_, rule⟩
  intro t mentioned
  change Tm s.frame at t
  change t ∈ K.map Prod.fst ∨ t ∈ K.map Prod.snd ∨ ∃ o ∈ s.present ∪ purse.toFinset, s.label o = t at mentioned
  rcases mentioned with left | right | ⟨o, present, rfl⟩
  · obtain ⟨e, mem, rfl⟩ := List.mem_map.mp left
    rcases extra.only e mem with old | rfl
    · exact state _ (.inl (List.mem_map.mpr ⟨_, old, rfl⟩))
    · exact fixed
  · obtain ⟨e, mem, rfl⟩ := List.mem_map.mp right
    rcases extra.only e mem with old | rfl
    · exact state _ (.inr (.inl (List.mem_map.mpr ⟨_, old, rfl⟩)))
    · exact fixed
  · rcases Finset.mem_union.mp present with old | money
    · exact state _ (.inr (.inr ⟨o, old, rfl⟩))
    · rw [labels o (List.mem_toFinset.mp money)]
      exact fixed

/-- Absence, existence, count and collect do not see a token at any
solution of this firing. Equation guards need no such restriction. -/
def Blind {a : Obj} (g : Firing O E P a) : Prop :=
  ∀ (b : Obj) (u : Hom (E.target g.ext) b), ∀ p ∈ g.queryPatterns X, ¬ X.E (X.act u p) (c.term b)

theorem admits_stocked (admits : f.Admits X s)
    (extra : Extra c s.knowledge K) (labels : ∀ o ∈ purse, s.label o = c.term s.frame)
    (mint : Disjoint f.selection.made.toFinset purse.toFinset) (blind : Blind c f) : f.Admits X (stocked s purse K) := by
  have outside : OutsideRegions X s (s.present ∪ purse.toFinset) f := by
    constructor
    · intro o touched
      refine ⟨fun m => Finset.mem_union_left _ m, fun m => ?_⟩
      rcases touched with took | read | made
      · exact admits.2.1.taken_subset (List.mem_toFinset.mpr took)
      · exact admits.2.1.kept_subset (List.mem_toFinset.mpr read)
      · exact (Finset.mem_union.mp m).resolve_right (Finset.disjoint_left.mp mint (List.mem_toFinset.mpr made))
    · intro b u _ p member o changed
      have inside : o ∈ purse.toFinset := by
        by_contra absent
        exact changed (by simp [absent])
      simp only [Firing.row, labels o (List.mem_toFinset.mp inside), c.fixed]
      exact blind b u p member
  have info : Extra c (f.information X s) (f.information X (stocked s purse K)) :=
    (((extra.along (E.weaken f.ext)).append
      (Extra.refl c (f.matching X s (f.opened X).take f.selection.taken))).append
        (Extra.refl c (f.matching X s (f.opened X).read f.selection.read))).append
          (Extra.refl c (f.opened X).tell)
  refine ⟨⟨fresh_stocked c f admits.1.1 extra labels, admits.1.2⟩,
    (enabled_iff_of_outsideRegions outside).mp admits.2.1,
    info.same.solvable_iff.mpr admits.2.2.1, ?_⟩
  intro b u solved
  have original := (info.same b u).mp solved
  exact (holds_iff_of_outsideRegions outside original).mp (admits.2.2.2 b u original)

/-- The selected prefix disappears and every remaining coin keeps its
label through the chosen extension of frames. -/
theorem stocked_step (admits : f.Admits X s)
    (extra : Extra c s.knowledge K) (labels : ∀ o ∈ purse, s.label o = c.term s.frame)
    (apart : Disjoint s.present purse.toFinset) (mint : Disjoint f.selection.made.toFinset purse.toFinset)
    (blind : Blind c f) (distinct : purse.Nodup) (fits : price f.site ≤ purse.length) :
    let spent := purse.take (price f.site)
    let left := purse.drop (price f.site)
    let g := pay c price f spent
    let t := stocked s purse K
    g.Admits X t ∧
      (∃ next, Extra c (f.result X s).knowledge next ∧
        g.result X t = stocked (f.result X s) left next) ∧
      Disjoint (f.result X s).present left.toFinset ∧
      ∀ o ∈ left, (f.result X s).label o = c.term (f.result X s).frame := by
  let spent := purse.take (price f.site)
  let left := purse.drop (price f.site)
  let t := stocked s purse K
  let g := pay c price f spent
  have split : spent ++ left = purse := List.take_append_drop _ _
  have parts := List.nodup_append.mp (show (spent ++ left).Nodup from split.symm ▸ distinct)
  have both : purse.toFinset = spent.toFinset ∪ left.toFinset :=
    (congrArg List.toFinset split).symm.trans List.toFinset_append
  have size : spent.length = price f.site := by exact (List.length_take.trans (min_eq_left fits))
  have before : spent.toFinset ⊆ purse.toFinset := both.symm ▸ Finset.subset_union_left
  have after : left.toFinset ⊆ purse.toFinset := both.symm ▸ Finset.subset_union_right
  have reserve : Disjoint spent.toFinset left.toFinset :=
    Finset.disjoint_iff_ne.mpr (by simpa only [List.mem_toFinset] using parts.2.2)
  have payment : ∀ o ∈ spent, s.label o = c.term s.frame :=
    fun o m => labels o (List.take_subset _ _ m)
  have used := Finset.disjoint_of_subset_left admits.2.1.taken_subset apart
  have read := Finset.disjoint_of_subset_left admits.2.1.kept_subset apart
  have funded : g.Admits X t :=
    (admits_pay (s := t) c price f size payment).mpr
      ⟨admits_stocked c f admits extra labels mint blind, parts.1, before.trans Finset.subset_union_right,
       Finset.disjoint_of_subset_right before used, Finset.disjoint_of_subset_left before read.symm⟩
  have clean : Disjoint (f.result X s).present purse.toFinset := by
    refine Finset.disjoint_left.mpr fun o mem money => ?_
    rcases mem_fire.mp mem with ⟨old, _⟩ | new
    · exact Finset.disjoint_left.mp apart old money
    · exact Finset.disjoint_left.mp mint new money
  refine ⟨funded, ⟨(g.result X t).knowledge, ?_, ?_⟩, Finset.disjoint_of_subset_right after clean, ?_⟩
  · exact (((extra.along (E.weaken f.ext)).append
        (extra_matching c price f size payment admits.1.2.2.2.1)).append
          (Extra.refl c (f.matching X s (f.opened X).read f.selection.read))).append
            (Extra.refl c (f.opened X).tell)
  · have same := (result_pay (s := t) c price f size payment funded).2.2
    have present : (g.result X t).present = (f.result X s).present ∪ left.toFinset := by
      refine same.trans ?_
      change fire (s.present ∪ purse.toFinset) (f.selection.commit (T := Unit)) \ spent.toFinset = _
      rw [MeTTaCalculus.OccurrenceCommits.fire_union_frame used, Finset.union_sdiff_distrib]
      change (f.result X s).present \ spent.toFinset ∪ purse.toFinset \ spent.toFinset = _
      rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_of_subset_right before clean), both]
      ext o
      have noOverlap : o ∈ spent.toFinset → o ∈ left.toFinset → False :=
        fun h => Finset.disjoint_left.mp reserve h
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    change State.mk _ _ (g.result X t).present _ = _
    rw [present]
    rfl
  · intro o member
    have old : o ∉ f.selection.made :=
      fun made => Finset.disjoint_left.mp mint (List.mem_toFinset.mpr made) (after (List.mem_toFinset.mpr member))
    rw [f.result_label_other old]
    change X.act (E.weaken f.ext) (s.label o) = c.term _
    rw [labels o (List.drop_subset _ _ member), c.fixed]

abbrev Run (X : Frames Tm Hom) (E : Extensions.{uO, uH, uE} Hom) (P : Program Tm)
    (s : State Tm O) := (step X O E P).toStep.Run s

def sites (r : Run X E P s) : List P.Site := r.word.map fun e => e.2.site

private theorem prepend {t : State Tm O} (admits : f.Admits X s)
    (target : f.result X s = t) (rest : Run X E P t) :
    ∃ r : Run X E P s, sites r = f.site :: sites rest ∧ r.last = rest.last := by
  subst t
  exact ⟨.cons f admits rest, rfl, rfl⟩

/-- **Lifting a complete run across changing frames.** Every original
site fires in the same order. Only the unused suffix is added to the
terminal store and the extra knowledge is reflexive. The initial purse
can be given in any order, with fresh identities disjoint from the
output choices of this particular run. -/
theorem funded_run (r : Run X E P s) (extra : Extra c s.knowledge K)
    (distinct : purse.Nodup) (labels : ∀ o ∈ purse, s.label o = c.term s.frame)
    (apart : Disjoint s.present purse.toFinset)
    (blind : ∀ e ∈ r.word, Blind c e.2)
    (unmade : ∀ e ∈ r.word, Disjoint e.2.selection.made.toFinset purse.toFinset)
    (fits : ((sites r).map price).sum ≤ purse.length) :
    ∃ q : Run X E (program c P price) (stocked s purse K), sites q = sites r ∧
      ∃ last, Extra c r.last.knowledge last ∧
        q.last = stocked r.last (purse.drop ((sites r).map price).sum) last := by
  induction r generalizing purse with
  | nil => exact ⟨.nil _, rfl, K, extra, rfl⟩
  | @cons s head admits rest ih =>
    change price head.site + ((sites rest).map price).sum ≤ purse.length at fits
    obtain ⟨ready, ⟨next, extra', target⟩, outside, remains⟩ :=
      stocked_step c price (s := s) head admits extra labels apart (unmade _ List.mem_cons_self)
        (blind _ List.mem_cons_self) distinct (by omega)
    have disjoint : (purse.drop (price head.site)).toFinset ⊆ purse.toFinset :=
      fun _ h => List.mem_toFinset.mpr (List.drop_subset _ _ (List.mem_toFinset.mp h))
    obtain ⟨suffix, same, last, certified, final⟩ := ih extra'
      ((List.drop_sublist _ _).nodup distinct) remains outside
      (fun e mem => blind e (List.mem_cons_of_mem _ mem))
      (fun e mem => Finset.disjoint_of_subset_right disjoint (unmade e (List.mem_cons_of_mem _ mem)))
      (by rw [List.length_drop]; omega)
    obtain ⟨run, word, result⟩ :=
      prepend (s := stocked s purse K) (pay c price head (purse.take (price head.site))) ready target suffix
    refine ⟨run, ?_, last, certified, ?_⟩
    · exact word.trans (congrArg (List.cons head.site) same)
    · rw [List.drop_drop] at final
      exact result.trans final

/-! ## Conservation and source steps -/

/-- No take or product in the original syntax can be instantiated to a
token. This prevents a second debit, and prevents minting. -/
def Reserved (P : Program Tm) : Prop :=
  ∀ i : P.Site, ∀ b (u : Hom (P.rule i).locals b),
    ∀ t ∈ (P.rule i).body.take ++ (P.rule i).body.produce, ¬ X.E (X.act u t) (c.term b)

noncomputable def funds (s : State Tm O) : Finset O := by
  classical
  exact s.present.filter fun o => s.label o = c.term s.frame

omit [DecidableEq O] in
theorem mem_funds (s : State Tm O) (o : O) :
    o ∈ funds c s ↔ o ∈ s.present ∧ s.label o = c.term s.frame := by
  classical
  exact Finset.mem_filter

omit [DecidableEq O] in
theorem reserved_opened (safe : Reserved c P) {b : Obj} (u : Hom (E.target f.ext) b)
    {t : Tm (E.target f.ext)} (member : t ∈ (f.opened X).take ++ (f.opened X).produce) :
    ¬ X.E (X.act u t) (c.term b) := by
  have rule := safe f.site
  rw [f.rule_site] at rule
  change t ∈ f.rule.body.take.map (X.act f.opening) ++ f.rule.body.produce.map (X.act f.opening) at member
  rw [← List.map_append] at member
  obtain ⟨p, present, rfl⟩ := List.mem_map.mp member
  rw [← X.act_comp]
  exact rule b _ p present

theorem plain_preserves (safe : Reserved c P) (separated : Separated c s) (admits : f.Admits X s) :
    Separated c (f.result X s) ∧ funds c (f.result X s) = funds c s := by
  have onlyOld : ∀ o ∈ (f.result X s).present, ∀ b (u : Hom (E.target f.ext) b),
      X.E (c.term b) (X.act u ((f.result X s).label o)) →
        o ∈ funds c s ∧ (f.result X s).label o = c.term (E.target f.ext) := by
    intro o present b u same
    rcases mem_fire.mp present with ⟨old, _⟩ | made
    · have kept : o ∉ f.selection.made :=
        fun m => Finset.disjoint_left.mp admits.2.1.fresh (List.mem_toFinset.mpr m) old
      rw [f.result_label_other kept] at same ⊢
      have label : s.label o = c.term s.frame :=
        separated o old b (X.comp u (E.weaken f.ext)) (by rw [X.act_comp]; exact same)
      refine ⟨(mem_funds c s o).mpr ⟨old, label⟩, ?_⟩
      change X.act (E.weaken f.ext) (s.label o) = c.term (E.target f.ext)
      rw [label, c.fixed]
    · have lengths : (f.opened X).produce.length = f.selection.made.length := by
        simpa [Firing.opened, RuleInstance.map] using admits.1.2.2.2.2.2.1
      obtain ⟨p, pair⟩ := exists_mem_zip_right _ _ lengths o (List.mem_toFinset.mp made)
      have swapped : (o, p) ∈ f.selection.made.zip (f.opened X).produce := by
        rw [← List.zip_swap]
        exact List.mem_map.mpr ⟨_, pair, rfl⟩
      rw [f.result_label_made admits.1 swapped] at same
      exact absurd ((X.equivalence b).symm same)
        (reserved_opened c f safe u (List.mem_append_right _ (List.of_mem_zip pair).1))
  refine ⟨fun o current b u same => (onlyOld o current b u same).2, ?_⟩
  ext o
  rw [mem_funds]
  constructor
  · rintro ⟨present, label⟩
    have holds : X.E (c.term (f.result X s).frame) (X.act (X.id _) ((f.result X s).label o)) := by
      rw [X.act_id, label]
      exact (X.equivalence _).refl _
    exact (onlyOld o present _ (X.id _) holds).1
  · intro token
    obtain ⟨old, label⟩ := (mem_funds c s o).mp token
    have kept : o ∉ f.selection.made :=
      fun m => Finset.disjoint_left.mp admits.2.1.fresh (List.mem_toFinset.mpr m) old
    refine ⟨mem_fire.mpr (.inl ⟨old, ?_⟩), ?_⟩
    · intro taken
      have lengths : (f.opened X).take.length = f.selection.taken.length := by
        simpa [Firing.opened, RuleInstance.map] using admits.1.2.2.2.1
      obtain ⟨p, pair⟩ := exists_mem_zip_right _ _ lengths o (List.mem_toFinset.mp taken)
      obtain ⟨b, u, solved⟩ := admits.2.2.1
      have same := f.take_solved (s := s) (X := X) solved pair
      simp only [Firing.row, label, c.fixed] at same
      exact reserved_opened c f safe u (List.mem_append_left _ (List.of_mem_zip pair).1) same
    · rw [f.result_label_other kept]
      simp only [Firing.result, Firing.row, label, c.fixed]

/-- Every admitted firing subtracts exactly its own price, even in a
run that never reaches a successful answer. -/
theorem conservation (safe : Reserved c P) (separated : Separated c s)
    (g : Firing O E (program c P price) s.frame) (admits : g.Admits X s) :
    Separated c (g.result X s) ∧
      (funds c (g.result X s)).card + price g.site = (funds c s).card := by
  obtain ⟨old, money, rfl, valid, size, labels, distinct, present, _⟩ :=
    (admitted_iff c price separated g).mp admits
  obtain ⟨next, same⟩ := plain_preserves c old safe separated valid
  have changeRows := (result_pay c price old size labels admits).2.2
  have subset : money.toFinset ⊆ funds c s :=
    fun o m => (mem_funds c s o).mpr ⟨present m, labels o (List.mem_toFinset.mp m)⟩
  constructor
  · intro o member
    rw [changeRows] at member
    exact next o (Finset.mem_sdiff.mp member).1
  · have update : funds c ((pay c price old money).result X s) = funds c s \ money.toFinset := by
      ext o
      rw [mem_funds, changeRows, ← same, Finset.mem_sdiff, Finset.mem_sdiff, mem_funds]
      exact and_assoc.trans (and_congr_right (fun _ => and_comm) |>.trans and_assoc.symm)
    rw [update]
    change _ + price old.site = _
    rw [← size, ← List.toFinset_card_of_nodup distinct]
    exact Finset.card_sdiff_add_card_eq_card subset

theorem run_conservation (safe : Reserved c P) (separated : Separated c s)
    (r : Run X E (program c P price) s) :
    Separated c r.last ∧ (funds c r.last).card + ((sites r).map price).sum = (funds c s).card := by
  induction r with
  | nil => exact ⟨separated, Nat.add_zero _⟩
  | @cons s head admits rest ih =>
    obtain ⟨next, here⟩ := conservation c price (s := s) safe separated head admits
    obtain ⟨last, later⟩ := ih next
    refine ⟨last, ?_⟩
    change (funds c rest.last).card + (price head.site + ((sites rest).map price).sum) = _
    rw [Nat.add_comm (price head.site), ← Nat.add_assoc, later]
    exact here

/-- An origin identifies a source occurrence. Administrative sites have
no origin. Distinct visits to the same site are distinct occurrences. -/
def units {Source : Type*} (origin : P.Site → Option Source) (i : P.Site) : ℕ :=
  (origin i).elim 0 (fun _ => 1)

/-- The number of source firings is recovered just from the two
stores, independently of the cost or number of administrative steps. -/
theorem source_count {Source : Type*} (origin : P.Site → Option Source)
    (safe : Reserved c P) (separated : Separated c s)
    (r : Run X E (program c P (units (P := P) origin)) s) :
    (funds c r.last).card + ((sites r).filterMap origin).length = (funds c s).card := by
  have count (w : List P.Site) :
      (w.filterMap origin).length = (w.map (units (P := P) origin)).sum := by
    induction w with
    | nil => rfl
    | cons i rest ih =>
      cases h : origin i <;> simp [units, h, ih, Nat.add_comm]
  let word := sites r
  have quantity := count word
  exact (congrArg ((funds c r.last).card + ·) quantity).trans
    (run_conservation c (units (P := P) origin) safe separated r).2

/-! ## When every run ends -/

variable (O E)

/-- Relations are oriented from a state to its predecessor for `WellFounded`. -/
def Next (target start : State Tm O) : Prop :=
  Separated c start ∧ Transition X O E (program c P price) start target

def Free (target start : State Tm O) : Prop :=
  Separated c start ∧ ∃ g : Firing O E (program c P price) start.frame,
    g.Admits X start ∧ price g.site = 0 ∧ g.result X start = target

/-- Finite stock rules out infinitely many paid steps. The remaining
obligation is just termination of the free steps. -/
theorem terminates (safe : Reserved c P) (free : WellFounded (Free (P := P) (O := O) (E := E) c price)) :
    WellFounded (Next (P := P) (O := O) (E := E) c price) := by
  apply (InvImage.wf (fun t : State Tm O => ((funds c t).card, t))
    (Nat.lt_wfRel.wf.prod_lex free)).mono
  rintro target start ⟨separated, g, allowed, rfl⟩
  have book := (conservation c price (s := start) safe separated g allowed).2
  change Prod.Lex (· < ·) (Free (P := P) (O := O) (E := E) c price)
    ((funds c (g.result X start)).card, g.result X start) ((funds c start).card, start)
  by_cases zero : price g.site = 0
  · have same : (funds c (g.result X start)).card = (funds c start).card := by omega
    rw [same]
    exact .right _ ⟨separated, g, allowed, zero, rfl⟩
  · exact .left _ _ (by omega)

variable {O E}

/-- Finite control suffices, even if the stores themselves are infinite
in number. A free cycle in the control graph would defeat this test. -/
theorem terminates_of_finite_control {Control : Type*} [Finite Control]
    (safe : Reserved c P) (view : State Tm O → Control) (edge : Control → Control → Prop)
    (moves : ∀ t s, Free (P := P) (O := O) (E := E) c price t s → edge (view t) (view s))
    (noFreeLoop : ∀ a, ¬ Relation.TransGen edge a a) :
    WellFounded (Next (P := P) (O := O) (E := E) c price) := by
  let : IsStrictOrder Control (Relation.TransGen edge) :=
    { irrefl := noFreeLoop, trans := fun _ _ _ a b => a.trans b }
  have wf : WellFounded (Relation.TransGen edge) :=
    Set.wellFoundedOn_univ.mp Set.finite_univ.wellFoundedOn
  exact terminates (O := O) (E := E) c price safe ((InvImage.wf view wf).mono
    fun t s step => Relation.TransGen.single (moves t s step))

/-- Acyclicity alone fails on infinite control. The free successor
chain has no loop and yet never stops. -/
theorem free_chain :
    (∀ n, ¬ Relation.TransGen (fun i j : ℕ => i = j + 1) n n) ∧
      ¬ WellFounded (fun i j : ℕ => i = j + 1) := by
  have decreases {i j : ℕ} (p : Relation.TransGen (fun i j : ℕ => i = j + 1) i j) : j < i := by
    induction p with
    | single step => omega
    | tail _ step ih => omega
  exact ⟨fun n loop => Nat.lt_irrefl n (decreases loop), fun wf =>
    (wellFounded_iff_isEmpty_descending_chain.mp wf).false ⟨id, fun _ => rfl⟩⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Prices

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Prices.Controls

open Examples

/-- Resource 9 at all reserved identities. The work row is 1 at identity 0. -/
def token : Coin Examples.X := ⟨fun _ => Examples.c 9, fun _ => rfl⟩

def initial : State Examples.Tm ℕ :=
  ⟨PUnit.unit, [], {0}, fun o => if o = 0 then Examples.c 1 else Examples.c 9⟩

theorem plain : consumeFiring.Admits Examples.X initial := by
  have work : consumeFiring.Admits Examples.X tokenState := consume_admitted
  refine ⟨⟨?_, work.1.2⟩, work.2.1, work.2.2.1, ?_⟩
  · intro b g h
    obtain ⟨u, agrees, opened⟩ := work.1.1 b g h
    refine ⟨u, ?_, opened⟩
    rintro t (left | right | ⟨o, present, rfl⟩)
    · exact agrees t (.inl left)
    · exact agrees t (.inr (.inl right))
    · obtain rfl : o = 0 := Finset.mem_singleton.mp present
      exact agrees _ (.inr (.inr ⟨0, Finset.mem_singleton_self _, rfl⟩))
  · intro b u _
    simp [Firing.Holds, Firing.opened, Firing.collectOpened, RuleInstance.map, consumeFiring, consume]

def fee (n : ℕ) (_ : demo.Site) := n

/-- The extra row pays exactly one unit. Decreasing the available
purse by one blocks the very same take, opening and reply. -/
theorem one_unit :
    (pay token (fee 1) consumeFiring [2]).Admits Examples.X (stocked initial [2] []) ∧
      ¬ (pay token (fee 1) consumeFiring [2]).Admits Examples.X initial := by
  have named : ∀ o ∈ [2], initial.label o = token.term initial.frame := by
    intro o member
    obtain rfl := List.mem_singleton.mp member
    rfl
  have blind : Blind token consumeFiring := by
    simp [Blind, Firing.queryPatterns, Firing.opened, Firing.collectOpened, RuleInstance.map,
      consumeFiring, consume]
  constructor
  · exact (stocked_step token (fee 1) (s := initial) consumeFiring plain (Extra.refl _ _) named
      (by decide) (by decide) blind (by decide) (by decide)).1
  · intro wrong
    have present := ((admits_pay token (fee 1) (s := initial) consumeFiring rfl named).mp wrong).2.2.1
    exact (by decide : (2 : ℕ) ∉ initial.present) (present (by simp))

/-- The absence test of the same program cannot be moved past funding. -/
theorem observes_token : ¬ Blind token absentFiring := by
  intro blind
  exact blind PUnit.unit (Examples.X.id PUnit.unit) (Examples.c 9) List.mem_cons_self rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Prices.Controls
