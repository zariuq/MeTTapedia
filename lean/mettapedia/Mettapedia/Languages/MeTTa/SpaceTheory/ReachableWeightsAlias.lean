module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableWeights
public import Mettapedia.Languages.MeTTa.SpaceTheory.AliasHeadProjection

/-!
# Graded rule locality and completeness under equational aliases

Extends `ReachableWeights` across equational aliases (`=e`) modeled by
`FiniteGroundCongruence.Entails` and `AliasHeadProjection`.

The key separation mirrors a two-tier engine:
1. When no equational alias touches a call (in particular, when the alias set
   is empty on a canonical term graph), exact syntactic lookup agrees with the
   full alias-closed graded read and visits zero extra rules.
2. When equational aliases are active, an alias-class prefilter preserving
   `InheritsHead` and all alias equations is complete for the full graded read,
   retains every matching clause's semiring grade, and still pays zero visits
   for graded rules outside the call's alias class.
3. Dropping grades during alias dispatch (returning unit `1`) or prefiltering
   only by raw syntactic head loses weights on aliased calls, and a bare
   symbol-head class check misses compound application aliases.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.ReachableWeightsAlias

open Mettapedia.Logic.FiniteGroundCongruence
open Mettapedia.Languages.MeTTa.SpaceTheory.AliasHeadProjection
open Mettapedia.Languages.MeTTa.SpaceTheory.ReachableWeights
open WeightedAnswerAlgebra (Ans)

section General

variable {V H Clause K Y : Type} [DecidableEq V] [Fintype V] [DecidableEq H] [Semiring K]

/-- Whether a clause's left side is congruent to `call` under `equations`. -/
def aliasEligible (shape : Shape V) (equations : Finset (V × V))
    (head : Clause → V) (call : V) (c : Clause) : Bool :=
  decide ((head c, call) ∈ decidePairs shape equations)

/-- Full alias-closed graded read preserving every matching clause's semiring grade. -/
noncomputable def aliasAnswers (shape : Shape V) (equations : Finset (V × V))
    (head : Clause → V) (call : V) (clauses : List Clause)
    (grade : Clause → K) (deliver : Clause → Ans K Y) : Ans K Y :=
  answers (clauses.filter (aliasEligible shape equations head call))
    Ans.pure grade deliver

/-- Alias-class head prefilter followed by exact congruence matching. -/
noncomputable def prefilteredAliasAnswers (shape : Shape V) (equations : Finset (V × V))
    (key : V → Option H) (head : Clause → V) (call : V) (clauses : List Clause)
    (grade : Clause → K) (deliver : Clause → Ans K Y) : Ans K Y :=
  answers ((clauses.filter (fun c => decide (key (head c) = key call))).filter
    (aliasEligible shape equations head call))
    Ans.pure grade deliver

/-- Direct syntactic lookup without alias closure (fast path when no alias applies). -/
noncomputable def directAnswers (head : Clause → V) (call : V) (clauses : List Clause)
    (grade : Clause → K) (deliver : Clause → Ans K Y) : Ans K Y :=
  answers (clauses.filter (fun c => decide (head c = call)))
    Ans.pure grade deliver

/-- Ungraded alias read collapsing every clause's weight to the semiring unit `1`. -/
noncomputable def unweightedAliasAnswers (shape : Shape V) (equations : Finset (V × V))
    (head : Clause → V) (call : V) (clauses : List Clause)
    (deliver : Clause → Ans K Y) : Ans K Y :=
  aliasAnswers shape equations head call clauses (fun _ => (1 : K)) deliver

/-- Singleton alias-closed graded read when the clause's left side is congruent to `call`. -/
theorem aliasAnswers_singleton_of_entails
    (shape : Shape V) (equations : Finset (V × V))
    (head : Clause → V) (call : V) (c : Clause)
    (grade : Clause → K) (deliver : Clause → Ans K Y)
    (h : Entails shape equations (head c) call) :
    aliasAnswers shape equations head call [c] grade deliver =
      grade c • deliver c := by
  have hmem : (head c, call) ∈ decidePairs shape equations := (decidePairs_iff ..).mpr h
  have hpos : aliasEligible shape equations head call c = true := by
    unfold aliasEligible
    exact decide_eq_true hmem
  unfold aliasAnswers
  rw [List.filter_cons_of_pos hpos, List.filter_nil, answers_cons, answers_nil, add_zero,
      GradedWhere.gmatch_pure, Ans.pure_bind]

/-- Completeness of an alias-class head prefilter for graded alias reads. -/
theorem prefilter_complete_weighted
    (shape : Shape V) (equations : Finset (V × V)) (key : V → Option H)
    (inherits : InheritsHead shape key) (preserves : ∀ p ∈ equations, key p.1 = key p.2)
    (head : Clause → V) (call : V) (clauses : List Clause)
    (grade : Clause → K) (deliver : Clause → Ans K Y) :
    prefilteredAliasAnswers shape equations key head call clauses grade deliver =
      aliasAnswers shape equations head call clauses grade deliver := by
  unfold prefilteredAliasAnswers aliasAnswers aliasEligible
  rw [ordered_prefilter_complete shape equations key inherits preserves head call clauses]

/-- Adding clauses whose head lies outside `call`'s alias class changes neither
the graded alias answer nor the number of prefilter-selected visits. -/
theorem outside_class_preserves_weighted_and_visits
    (shape : Shape V) (equations : Finset (V × V)) (key : V → Option H)
    (inherits : InheritsHead shape key) (preserves : ∀ p ∈ equations, key p.1 = key p.2)
    (head : Clause → V) (call : V) (clauses extra : List Clause)
    (grade : Clause → K) (deliver : Clause → Ans K Y)
    (outside : ∀ c ∈ extra, key (head c) ≠ key call) :
    aliasAnswers shape equations head call (clauses ++ extra) grade deliver =
      aliasAnswers shape equations head call clauses grade deliver ∧
    ((clauses ++ extra).filter (fun c => decide (key (head c) = key call))).length =
      (clauses.filter (fun c => decide (key (head c) = key call))).length := by
  have noneExtra : extra.filter (fun c => decide (key (head c) = key call)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    simp [outside c hc]
  have sameFilter :
      (clauses ++ extra).filter (fun c => decide (key (head c) = key call)) =
        clauses.filter (fun c => decide (key (head c) = key call)) := by
    rw [List.filter_append, noneExtra, List.append_nil]
  constructor
  · rw [← prefilter_complete_weighted shape equations key inherits preserves,
        ← prefilter_complete_weighted shape equations key inherits preserves]
    unfold prefilteredAliasAnswers
    rw [sameFilter]
  · rw [sameFilter]

/-- If no clause in `call`'s alias class carries a non-unit grade, the ungraded
alias path agrees exactly with the full graded alias read. -/
theorem unweighted_exact_when_class_unit
    (shape : Shape V) (equations : Finset (V × V)) (key : V → Option H)
    (inherits : InheritsHead shape key) (preserves : ∀ p ∈ equations, key p.1 = key p.2)
    (head : Clause → V) (call : V) (clauses : List Clause)
    (grade : Clause → K) (deliver : Clause → Ans K Y)
    (unitClass : ∀ c ∈ clauses, key (head c) = key call → grade c = 1) :
    aliasAnswers shape equations head call clauses grade deliver =
      unweightedAliasAnswers shape equations head call clauses deliver := by
  unfold unweightedAliasAnswers
  rw [← prefilter_complete_weighted shape equations key inherits preserves,
      ← prefilter_complete_weighted shape equations key inherits preserves]
  unfold prefilteredAliasAnswers
  have hsub : ∀ c ∈ (clauses.filter (fun c => decide (key (head c) = key call))).filter
      (aliasEligible shape equations head call), grade c = 1 := by
    intro c hc
    have hc1 := (List.mem_filter.mp hc).1
    have ⟨hmem, hkey⟩ := List.mem_filter.mp hc1
    exact unitClass c hmem (of_decide_eq_true hkey)
  generalize
      ((clauses.filter (fun c => decide (key (head c) = key call))).filter
        (aliasEligible shape equations head call)) = rows at hsub ⊢
  induction rows with
  | nil => simp
  | cons c rest ih =>
    rw [answers_cons, answers_cons,
        GradedWhere.gmatch_pure, GradedWhere.gmatch_pure,
        ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))]
    have hc : grade c = 1 := hsub c List.mem_cons_self
    simp [hc]

/-- A hash-consed / canonical term inventory gives each application vertex a
unique child list (no two distinct vertices share the exact same children). -/
def CanonicalShape (shape : Shape V) : Prop :=
  ∀ a b xs, shape a = some xs → shape b = some xs → a = b

omit [DecidableEq V] [Fintype V] in
theorem entails_empty_eq {shape : Shape V} (canon : CanonicalShape shape)
    {a b : V} (proof : Entails shape ∅ a b) : a = b := by
  induction proof with
  | given h => cases h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | @application a b xs ys hx hy hlen _ ih =>
    have hxy : xs = ys := by
      apply List.ext_getElem hlen
      intro i hi1 hi2
      exact ih (xs[i], ys[i]) (by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hi1, hi2], by simp⟩)
    exact canon a b xs hx (hxy ▸ hy)

/-- Zero-overhead non-alias shortcut: when no equational aliases exist on a
canonical term graph, direct syntactic lookup equals the full alias-closed
graded read and visits the exact same clauses. -/
theorem empty_equations_direct_exact
    (shape : Shape V) (canon : CanonicalShape shape)
    (head : Clause → V) (call : V) (clauses : List Clause)
    (grade : Clause → K) (deliver : Clause → Ans K Y) :
    directAnswers head call clauses grade deliver =
      aliasAnswers shape ∅ head call clauses grade deliver ∧
    (clauses.filter (fun c => decide (head c = call))).length =
      (clauses.filter (aliasEligible shape ∅ head call)).length := by
  have hfilt :
      clauses.filter (fun c => decide (head c = call)) =
        clauses.filter (aliasEligible shape ∅ head call) := by
    apply List.filter_congr
    intro c _
    unfold aliasEligible
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, decidePairs_iff]
    exact ⟨fun h => h ▸ Entails.refl _, entails_empty_eq canon⟩
  exact ⟨by unfold directAnswers aliasAnswers; rw [hfilt], congrArg List.length hfilt⟩

/-- Even when `=e` equations exist elsewhere in the space, if `color` assigns
every vertex equivalent to `call` a unique witness distinct from all vertices
outside `call`'s syntactic match, direct lookup remains exact. -/
theorem isolated_call_direct_exact
    (shape : Shape V) (equations : Finset (V × V)) (color : V → Bool)
    (seeds : ∀ p ∈ equations, color p.1 = color p.2)
    (constructors : ∀ a b, respectsApplications shape color a b)
    (head : Clause → V) (call : V) (clauses : List Clause)
    (grade : Clause → K) (deliver : Clause → Ans K Y)
    (callTrue : color call = true)
    (onlyExact : ∀ c ∈ clauses, color (head c) = true → head c = call) :
    directAnswers head call clauses grade deliver =
      aliasAnswers shape equations head call clauses grade deliver := by
  have hfilt :
      clauses.filter (fun c => decide (head c = call)) =
        clauses.filter (aliasEligible shape equations head call) := by
    apply List.filter_congr
    intro c hc
    unfold aliasEligible
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, decidePairs_iff]
    constructor
    · intro h
      exact h ▸ Entails.refl _
    · intro hent
      have hcol : color (head c) = color call :=
        entails_respects color seeds constructors hent
      exact onlyExact c hc (hcol.trans callTrue)
  unfold directAnswers aliasAnswers
  rw [hfilt]

end General

section Controls

/-! ### Positive and negative controls mirroring live CeTTa `=e` + `=w` behavior

Finite vertex inventory (`Fin 7`):
- `0`: symbol `coin`
- `1`: symbol `heads`
- `2`: symbol `other`
- `3`: argument `1`
- `4`: application `(coin 1)`
- `5`: application `(heads 1)`
- `6`: application `(other 1)`
-/

def sampleShape : Shape (Fin 7)
  | 4 => some [0, 3]
  | 5 => some [1, 3]
  | 6 => some [2, 3]
  | _ => none

/-- Head-symbol alias `(=e coin heads)` equates vertices `0` and `1`. -/
def headAliasEqs : Finset (Fin 7 × Fin 7) := {(0, 1)}

/-- Alias-class head key equating `{coin, heads}` -> `some 0`, `other` -> `some 2`. -/
def aliasClassKey : Fin 7 → Option Nat
  | 0 | 1 | 4 | 5 => some 0
  | 2 | 6 => some 2
  | 3 => some 3

/-- Raw syntactic head key ignoring `(=e coin heads)`. -/
def rawHeadKey : Fin 7 → Option Nat
  | 0 | 4 => some 0
  | 1 | 5 => some 1
  | 2 | 6 => some 2
  | 3 => some 3

/-- Weighted clause `(lhsVertex, answerSymbol, NatGrade)`. -/
abbrev WClause := Fin 7 × String × Nat

def headsWeighted : WClause := (5, "H", 2)
def otherWeighted : WClause := (6, "X", 9)

theorem sample_aliasClassKey_inherits : InheritsHead sampleShape aliasClassKey := by
  intro a xs h
  fin_cases a <;> simp [sampleShape] at h <;> subst h <;> rfl

theorem sample_aliasClassKey_preserves :
    ∀ p ∈ headAliasEqs, aliasClassKey p.1 = aliasClassKey p.2 := by
  intro p hp
  simp only [headAliasEqs, Finset.mem_singleton] at hp
  subst hp
  rfl

/-- Positive + negative control for `(=e coin heads)` + `(=w (heads 1) H 2)` +
unrelated `(=w (other 1) X 9)`:
1. Full alias-closed graded read for `(coin 1)` preserves weight `2` (`Finsupp.single "H" 2`).
2. Alias-class prefilter agrees exactly and adds `0` visits for unrelated `otherWeighted`.
3. Dropping weights during alias dispatch gives weight `1 ≠ 2`.
4. Raw syntactic head prefilter (ignoring `=e`) loses the rule completely (`0 ≠ Finsupp.single "H" 2`). -/
theorem head_alias_preserves_grade :
    let base : List WClause := [headsWeighted]
    let withOther : List WClause := [headsWeighted, otherWeighted]
    let grade : WClause → Nat := fun c => c.2.2
    let deliver : WClause → Ans Nat String := fun c => Ans.pure c.2.1
    aliasAnswers sampleShape headAliasEqs Prod.fst 4 base grade deliver =
        Finsupp.single "H" 2 ∧
      aliasAnswers sampleShape headAliasEqs Prod.fst 4 withOther grade deliver =
        Finsupp.single "H" 2 ∧
      (withOther.filter (fun c => decide (aliasClassKey c.1 = aliasClassKey 4))).length = 1 ∧
      unweightedAliasAnswers sampleShape headAliasEqs Prod.fst 4 base deliver =
        Finsupp.single "H" 1 ∧
      unweightedAliasAnswers sampleShape headAliasEqs Prod.fst 4 base deliver ≠
        aliasAnswers sampleShape headAliasEqs Prod.fst 4 base grade deliver ∧
      prefilteredAliasAnswers sampleShape headAliasEqs rawHeadKey Prod.fst 4 base grade deliver = 0 := by
  intro base withOther grade deliver
  have h54 : Entails sampleShape headAliasEqs headsWeighted.1 4 := by
    refine Entails.application (xs := [1, 3]) (ys := [0, 3]) rfl rfl rfl ?_
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Entails.symm (Entails.given (by simp [headAliasEqs]))
    · exact Entails.refl 3
  have hbase :
      aliasAnswers sampleShape headAliasEqs Prod.fst 4 base grade deliver =
        Finsupp.single "H" 2 := by
    rw [show base = [headsWeighted] from rfl,
        aliasAnswers_singleton_of_entails sampleShape headAliasEqs Prod.fst 4 headsWeighted grade deliver h54]
    simp [headsWeighted, deliver, grade, Ans.pure, Finsupp.smul_single]
  have hunw :
      unweightedAliasAnswers sampleShape headAliasEqs Prod.fst 4 base deliver =
        Finsupp.single "H" 1 := by
    unfold unweightedAliasAnswers
    rw [show base = [headsWeighted] from rfl,
        aliasAnswers_singleton_of_entails sampleShape headAliasEqs Prod.fst 4 headsWeighted _ deliver h54]
    simp [headsWeighted, deliver, Ans.pure]
  have hother :=
    outside_class_preserves_weighted_and_visits sampleShape headAliasEqs aliasClassKey
      sample_aliasClassKey_inherits sample_aliasClassKey_preserves
      Prod.fst 4 base [otherWeighted] grade deliver (by
        intro c hc
        simp only [List.mem_singleton] at hc
        subst hc
        decide)
  refine ⟨hbase, ?_, ?_, hunw, ?_, ?_⟩
  · simpa [withOther, base] using hother.1.trans hbase
  · have hlen := hother.2
    simpa [withOther, base, headsWeighted, aliasClassKey] using hlen
  · rw [hunw, hbase]
    intro heq
    have hval := congrArg (fun f : Ans Nat String => f "H") heq
    simp at hval
  · unfold prefilteredAliasAnswers
    rw [show base.filter (fun c => decide (rawHeadKey c.1 = rawHeadKey 4)) = [] by
          simp only [base, headsWeighted, rawHeadKey, List.filter_cons, List.filter_nil]
          decide]
    rw [List.filter_nil, answers_nil]

/-- Compound application alias `(=e (coin 1) (heads 1))` without equating bare
`coin` and `heads`: a symbol-head prefilter misses the weighted rule `(=w (heads 1) H 2)`,
whereas the full alias-closed graded read still recovers `Finsupp.single "H" 2`. -/
theorem compound_alias_bypasses_head_prefilter :
    let compoundEqs : Finset (Fin 7 × Fin 7) := {(4, 5)}
    let base : List WClause := [headsWeighted]
    let grade : WClause → Nat := fun c => c.2.2
    let deliver : WClause → Ans Nat String := fun c => Ans.pure c.2.1
    prefilteredAliasAnswers sampleShape compoundEqs rawHeadKey Prod.fst 4 base grade deliver = 0 ∧
      aliasAnswers sampleShape compoundEqs Prod.fst 4 base grade deliver =
        Finsupp.single "H" 2 := by
  intro compoundEqs base grade deliver
  have h54 : Entails sampleShape compoundEqs headsWeighted.1 4 :=
    Entails.symm (Entails.given (by simp [compoundEqs, headsWeighted]))
  constructor
  · unfold prefilteredAliasAnswers
    rw [show base.filter (fun c => decide (rawHeadKey c.1 = rawHeadKey 4)) = [] by
          simp only [base, headsWeighted, rawHeadKey, List.filter_cons, List.filter_nil]
          decide]
    rw [List.filter_nil, answers_nil]
  · rw [show base = [headsWeighted] from rfl,
        aliasAnswers_singleton_of_entails sampleShape compoundEqs Prod.fst 4 headsWeighted grade deliver h54]
    simp [headsWeighted, deliver, grade, Ans.pure, Finsupp.smul_single]

end Controls

end Mettapedia.Languages.MeTTa.SpaceTheory.ReachableWeightsAlias
