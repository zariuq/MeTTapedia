module

public import Mettapedia.GSLT.Dynamics.OrderedListFold
public import Mettapedia.LearningTheory.FiniteClass
public import Mettapedia.GSLT.Dynamics.PositiveWitnesses

/-!
# Finite-learning observation traces

Candidate filtering realizes the denotational version space. A complete path
retains one event per observation and finalization, even when repeated events
leave the candidate set unchanged. Online mistake counts remain order-sensitive.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Dynamics.FiniteLearning
open Mettapedia.LearningTheory

/-- Every complete execution computes the specified candidate set and entry count. -/
theorem complete_path {Point : Type} (hypotheses result : Finset (Point → Bool))
    (observations : List (Point × Bool))
    (path : (OrderedListFold.theory updateCandidates).RewritePath
      (.active observations hypotheses) (.done result)) :
    result = versionSpace hypotheses observations ∧ path.length = observations.length + 1 := by
  obtain ⟨value, length⟩ := OrderedListFold.complete_path updateCandidates observations hypotheses result path
  exact ⟨value.trans (foldl_updateCandidates hypotheses observations), length⟩

/-! ## Which source withdrawals can keep one selected program?

A trial can have several independent or overlapping explanations. A
failed comparison supplies a witness against a rival. A suspended one
does not. Fix the selected occurrence separately from the other entries
so that two copies in the candidate list remain distinct.
-/

namespace Study

open Mettapedia.Data
open PositiveWitnesses SupportProfiles

structure Trial (S E : Type) where
  proof : PositiveTest S
  value : E

variable {S E H : Type} (judge : H → E → Option Bool) (ts : List (Trial S E))

def Fits (live : Set S) (h : H) : Prop :=
  ∀ t ∈ ts, t.proof.Holds (· ∈ live) → judge h t.value = some true

def Refuted (live : Set S) (h : H) : Prop :=
  ∃ t ∈ ts, t.proof.Holds (· ∈ live) ∧ judge h t.value = some false

/-- At the chosen position every active comparison succeeded. Every
other position needs its own witnessed contradiction. -/
def Selected (live : Set S) (h : H) (rivals : List H) : Prop :=
  Fits judge ts live h ∧ ∀ g ∈ rivals, Refuted judge ts live g

/-- Cache the explanations behind failures and open comparisons.
Successful comparisons need no entry. -/
structure Row (S : Type) where
  against : List (PositiveTest S)
  pending : List (PositiveTest S)

def record (h : H) (r : Row S) (t : Trial S E) : Row S :=
  match judge h t.value with
  | some true => r
  | some false => { r with against := t.proof :: r.against }
  | none => { r with pending := t.proof :: r.pending }

def Active (live : Set S) (ls : List (PositiveTest S)) : Prop :=
  ∃ p ∈ ls, p.Holds (· ∈ live)

def Row.clear (r : Row S) (live : Set S) : Prop :=
  ¬ Active live r.against ∧ ¬ Active live r.pending

/-- Adding a batch needs only the new comparisons. Its row is valid
at every cut, including cuts where old observations are withdrawn. -/
theorem record_spec (live : Set S) (h : H) (r : Row S) :
    let next := ts.foldl (record judge h) r
    (Active live next.against ↔ Active live r.against ∨ Refuted judge ts live h) ∧
    (next.clear live ↔ r.clear live ∧ Fits judge ts live h) := by
  induction ts generalizing r with
  | nil => simp [Fits, Refuted]
  | cons t ts ih =>
    dsimp only [List.foldl_cons]
    rw [(ih _).1, (ih _).2]
    by_cases on : t.proof.Holds (· ∈ live)
    all_goals
      cases hit : judge h t.value with
      | none => simp [record, hit, Fits, Refuted, Row.clear, Active, on]
      | some b => cases b <;> simp [record, hit, Fits, Refuted, Row.clear, Active, on]

/-- The selected occurrence after an extension agrees with assessment
of the full sample, even if an old unresolved trial is now inactive. -/
theorem selection_after (extra : List (Trial S E)) (live : Set S) (h : H) (gs : List H) :
    let next := fun m => extra.foldl (record judge m) (ts.foldl (record judge m) ⟨[],[]⟩)
    ((next h).clear live ∧ ∀ g ∈ gs, Active live (next g).against) ↔
      Selected judge (ts ++ extra) live h gs := by
  have full (m : H) := record_spec judge (ts ++ extra) live m ⟨[],[]⟩
  have blank : ¬ Active live [] := by simp [Active]
  have clear : (Row.mk [] []).clear live := ⟨blank,blank⟩
  simp only [blank, clear, false_or, true_and, List.foldl_append] at full
  exact and_congr (full h).2 (forall_congr' fun g => forall_congr' fun _ => (full g).1)

namespace Revision

variable {K : Type}

/-- Each trial sees only the selected part of a candidate. Failure to
select one part leaves that comparison undecided. -/
def compare (pick : H → E → Option K) (test : K → E → Option Bool)
    (m : H) (e : E) : Option Bool :=
  (pick m e).bind (fun k => test k e)

/-- With an unrestricted pure test, equality of the two selections
is necessary as well as sufficient for uniform reuse at one trial. -/
theorem reuse_iff (pick : H → E → Option K) (m m' : H) (e : E) :
    (∀ test : K → E → Option Bool, compare pick test m e = compare pick test m' e) ↔
      pick m e = pick m' e := by
  classical
  constructor
  · intro h
    cases old : pick m e with
    | none =>
      cases new : pick m' e with
      | none => rfl
      | some k => simpa [compare, old, new] using h (fun _ _ => some true)
    | some k =>
      have witness := h (fun x _ => some (decide (k = x)))
      cases new : pick m' e with
      | none => simp [compare, old, new] at witness
      | some j => simpa [compare, old, new] using witness
  · intro h test
    rw [compare, compare, h]

structure Reading (S E K : Type) where
  trial : Trial S E
  part : Option K
  verdict : Option Bool

variable (pick : H → E → Option K) (test : K → E → Option Bool)

def observe (m : H) (t : Trial S E) : Reading S E K :=
  ⟨t, pick m t.value, compare pick test m t.value⟩

/-- Only a newly selected input invokes the test. Missing operands
and retained negative or pending answers stay distinguishable. -/
def revise [DecidableEq K] (m : H) (r : Reading S E K) : Reading S E K :=
  match pick m r.trial.value with
  | none => ⟨r.trial, none, none⟩
  | some k =>
    if r.part = some k then r else ⟨r.trial, some k, test k r.trial.value⟩

def summarize (xs : List (Reading S E K)) : Row S :=
  xs.foldl (fun row x => record (fun _ _ => x.verdict) () row x.trial) ⟨[], []⟩

theorem revised_row [DecidableEq K] (m m' : H) (extra : List (Trial S E)) :
    let old := ts.map (observe pick test m)
    summarize (old.map (revise pick test m') ++ extra.map (observe pick test m')) =
      (ts ++ extra).foldl (record (compare pick test) m') ⟨[], []⟩ := by
  have one (t : Trial S E) : revise pick test m' (observe pick test m t) = observe pick test m' t := by
    unfold revise observe compare
    dsimp only
    cases h : pick m' t.value with
    | none => rfl
    | some k =>
      by_cases same : pick m t.value = some k
      · simp [same]
      · simp [same]
  dsimp only
  rw [List.map_map, show revise pick test m' ∘ observe (S := S) pick test m =
    observe pick test m' from funext one, ← List.map_append]
  rw [summarize, List.foldl_map]
  rfl

/-- Selection after changing any subset of the candidates, extending
the trial list and withdrawing sources is exactly selection from scratch.
Each rival keeps its own old program, even when two new programs agree. -/
theorem revised_choice {I : Type} [DecidableEq K] (old now : I → H)
    (extra : List (Trial S E)) (live : Set S) (m : I) (rivals : List I) :
    let after := fun i =>
      summarize ((ts.map (observe pick test (old i))).map (revise pick test (now i)) ++
        extra.map (observe pick test (now i)))
    ((after m).clear live ∧ ∀ g ∈ rivals, Active live (after g).against) ↔
      Selected (fun i => compare pick test (now i)) (ts ++ extra) live m rivals := by
  dsimp only
  simp only [revised_row, List.foldl_append]
  exact selection_after (fun i => compare pick test (now i)) ts extra live m rivals

#print axioms reuse_iff
#print axioms revised_row
#print axioms revised_choice

end Revision

def against (h : H) : PositiveTest S :=
  ts.foldr (fun t rest => if judge h t.value = some false then .either t.proof rest else rest) .none

def exclude (rivals : List H) : PositiveTest S :=
  rivals.foldr (fun g rest => .both (against judge ts g) rest) .all

theorem against_iff (live : Set S) (h : H) :
    (against judge ts h).Holds (· ∈ live) ↔ Refuted judge ts live h := by
  induction ts with
  | nil => simp [against, PositiveTest.Holds, Refuted]
  | cons t ts ih =>
    by_cases test : judge h t.value = some false
    · simp [Refuted, against, test, PositiveTest.Holds] at ih ⊢
      exact or_congr Iff.rfl ih
    · simpa [Refuted, against, test] using ih

theorem exclude_iff (live : Set S) (rivals : List H) :
    (exclude judge ts rivals).Holds (· ∈ live) ↔ ∀ g ∈ rivals, Refuted judge ts live g := by
  induction rivals with
  | nil => simp [exclude, PositiveTest.Holds]
  | cons g rest ih =>
    change ((against judge ts g).Holds (· ∈ live) ∧ (exclude judge ts rest).Holds (· ∈ live)) ↔ _
    simp [against_iff, ih]

theorem fits_restrict {a b : Set S} (le : a ⊆ b) {h : H}
    (old : Fits judge ts b h) : Fits judge ts a h :=
  fun t m on => old t m (t.proof.mono (fun _ x => le x) on)

theorem refuted_extend {a b : Set S} (le : a ⊆ b) {h : H}
    (bad : Refuted judge ts a h) : Refuted judge ts b h := by
  obtain ⟨t, m, on, e⟩ := bad
  exact ⟨t, m, t.proof.mono (fun _ x => le x) on, e⟩

/-- New evidence cannot restore an excluded rival while the former
evidence remains. It can still contradict the selected program. -/
theorem extend_iff {a b : Set S} (le : a ⊆ b) {h : H} {gs : List H}
    (old : Selected judge ts a h gs) :
    Selected judge ts b h gs ↔ Fits judge ts b h :=
  ⟨And.left, fun fit => ⟨fit, fun g m => refuted_extend judge ts le (old.2 g m)⟩⟩

variable [DecidableEq S]

/-- Every sufficient set contains a minimal one. Multiple choices may
have identical footprints, including two copies of the same report. -/
private theorem justified (p : PositiveTest S) (live : Set S) :
    possible List.toFinset (paths id p) live ↔ p.Holds (· ∈ live) := by
  induction p with
  | none => simp [paths, possible, PositiveTest.Holds]
  | all => simp [paths, possible, PositiveTest.Holds]
  | atom a => simp [paths, possible, PositiveTest.Holds]
  | either p q hp hq =>
    rw [PositiveTest.Holds, ← hp, ← hq]
    simp only [paths, possible, List.mem_append, or_and_right, exists_or]
  | both p q hp hq =>
    rw [PositiveTest.Holds, ← hp, ← hq]
    constructor
    · rintro ⟨xs, mem, sub⟩
      obtain ⟨ys, ym, rest⟩ := List.mem_flatMap.mp mem
      obtain ⟨zs, zm, rfl⟩ := List.mem_map.mp rest
      rw [List.toFinset_append, Finset.coe_union, Set.union_subset_iff] at sub
      exact ⟨⟨ys,ym,sub.1⟩,⟨zs,zm,sub.2⟩⟩
    · rintro ⟨⟨ys,ym,sy⟩,⟨zs,zm,sz⟩⟩
      exact ⟨ys ++ zs, List.mem_flatMap.mpr ⟨ys,ym,List.mem_map.mpr ⟨zs,zm,rfl⟩⟩,
        by simpa [List.toFinset_append] using Set.union_subset sy sz⟩

def reasons (active : Finset S) (gs : List H) : Finset (Finset S) :=
  (basis List.toFinset (paths id (exclude judge ts gs))).filter (· ⊆ active)

/-- A family of sufficient supports computed once answers every
withdrawal query. This includes removal of all supporting occurrences. -/
theorem withdrawal_iff (active left : Finset S) (le : left ⊆ active)
    (h : H) (gs : List H) (fit : Fits judge ts active h) :
    Selected judge ts left h gs ↔ ∃ s ∈ reasons judge ts active gs, s ⊆ left := by
  have yes := fits_restrict judge ts (Finset.coe_subset.mpr le) fit
  rw [Selected, and_iff_right yes, ← exclude_iff, ← justified, possible_iff]
  simp only [reasons, Finset.mem_filter, Finset.coe_subset]
  exact ⟨fun ⟨s,m,sl⟩ => ⟨s,⟨m,sl.trans le⟩,sl⟩, fun ⟨s,m,sl⟩ => ⟨s,m.1,sl⟩⟩

theorem reasons_iff (active : Finset S) (h : H) (gs : List H)
    (fit : Fits judge ts active h) (s : Finset S) :
    s ∈ reasons judge ts active gs ↔ s ⊆ active ∧ Selected judge ts s h gs ∧
      ∀ t ⊆ s, Selected judge ts t h gs → s ⊆ t := by
  have exactAt (t : Finset S) (m : t ⊆ active) :
      possible List.toFinset (paths id (exclude judge ts gs)) t ↔ Selected judge ts t h gs := by
    have yes := fits_restrict judge ts (Finset.coe_subset.mpr m) fit
    rw [justified, exclude_iff, Selected, and_iff_right yes]
  rw [reasons, Finset.mem_filter, mem_basis_iff]
  constructor
  · rintro ⟨⟨hit, least⟩, m⟩
    exact ⟨m, (exactAt s m).mp hit, fun t sub pick =>
      least t sub ((exactAt t (sub.trans m)).mpr pick)⟩
  · rintro ⟨m, hit, least⟩
    exact ⟨⟨(exactAt s m).mpr hit, fun t sub pick =>
      least t sub ((exactAt t (sub.trans m)).mp pick)⟩,m⟩

/-- A withdrawal can only remove old minima. -/
theorem restrict_reasons (active left : Finset S) (le : left ⊆ active) (gs : List H) :
    reasons judge ts left gs = (reasons judge ts active gs).filter (· ⊆ left) := by
  ext s
  simp only [reasons, Finset.mem_filter]
  exact ⟨fun ⟨m,sl⟩ => ⟨⟨m,sl.trans le⟩,sl⟩, fun ⟨m,sl⟩ => ⟨m.1,sl⟩⟩

/-- Drop strict supersets. This retains incomparable reasons of different sizes. -/
def prune (sets : Finset (Finset S)) : Finset (Finset S) :=
  sets.filter fun s => ∀ t ∈ sets, t ⊆ s → s ⊆ t

def Covers (sets : Finset (Finset S)) (cut : Finset S) :=
  ∃ t ∈ sets, t ⊆ cut

private theorem prune_eq (sets : Finset (Finset S)) :
    prune sets = basis id sets.toList := by
  simp [prune, basis, supports]

theorem covers_prune (sets : Finset (Finset S)) (cut : Finset S) :
    Covers (prune sets) cut ↔ Covers sets cut := by
  rw [prune_eq]
  have ok := possible_iff id sets.toList (cut : Set S)
  simpa only [Covers, possible, Finset.mem_toList, id_eq, Finset.coe_subset] using ok.symm

theorem covers_reasons (active : Finset S) (gs : List H) (s : Finset S) :
    Covers (reasons judge ts active gs) s ↔
      ∀ g ∈ gs, Refuted judge ts ↑(active ∩ s) g := by
  rw [← exclude_iff, ← justified, possible_iff]
  simp only [Covers, reasons, Finset.mem_filter, Finset.coe_subset, Finset.subset_inter_iff]
  exact ⟨fun ⟨t,⟨m,a⟩,b⟩ => ⟨t,m,a,b⟩, fun ⟨t,m,a,b⟩ => ⟨t,⟨m,a⟩,b⟩⟩

private theorem unique_minima (active : Finset S) (gs : List H) (sets : Finset (Finset S))
    (ok : ∀ s, Covers sets s ↔ Covers (reasons judge ts active gs) s) :
    prune sets = reasons judge ts active gs := by
  ext s
  rw [prune_eq, mem_basis_iff]
  simp only [possible, id_eq, Finset.mem_toList, Finset.coe_subset]
  simp only [Covers] at ok
  simp only [ok]
  constructor
  · rintro ⟨⟨t,m,sub⟩,least⟩
    rwa [Finset.Subset.antisymm (least t sub ⟨t,m,Finset.Subset.refl _⟩) sub]
  · intro m
    refine ⟨⟨s,m,Finset.Subset.refl _⟩, ?_⟩
    rintro t sub ⟨u,n,ut⟩
    have least := ((mem_basis_iff _ _ _).mp (Finset.mem_filter.mp m).1).2
    exact (least u (ut.trans sub) ((mem_basis_iff _ _ _).mp (Finset.mem_filter.mp n).1).1).trans ut

/-- Two groups of rivals can share a source. Prune after forming
the unions, even when both input families were minimal. -/
theorem append_reasons (active : Finset S) (l r : List H) :
    reasons judge ts active (l ++ r) =
      prune ((reasons judge ts active l ×ˢ reasons judge ts active r).image
        (fun p => p.1 ∪ p.2)) := by
  symm
  apply unique_minima
  intro s
  rw [covers_reasons, List.forall_mem_append, ← covers_reasons, ← covers_reasons]
  simp only [Covers, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨_,⟨p,⟨m,n⟩,rfl⟩,sub⟩
    exact ⟨⟨_,m,Finset.subset_union_left.trans sub⟩,⟨_,n,Finset.subset_union_right.trans sub⟩⟩
  · rintro ⟨⟨u,m,a⟩,⟨v,n,b⟩⟩
    exact ⟨_,⟨(u,v),⟨m,n⟩,rfl⟩,Finset.union_subset a b⟩

/-- Thread the current minima through a positive test. Conjunction
feeds the left result into the right. Alternatives use the same input. -/
def extend (active : Finset S) : PositiveTest S → Finset (Finset S) → Finset (Finset S)
  | .none, _ => ∅
  | .all, b => b
  | .atom x, b => if x ∈ active then prune (b.image (insert x)) else ∅
  | .both p q, b => extend active q (extend active p b)
  | .either p q, b => prune (extend active p b ∪ extend active q b)

theorem covers_extend (active cut : Finset S) (p : PositiveTest S) (b : Finset (Finset S)) :
    Covers (extend active p b) cut ↔
      Covers b cut ∧ p.Holds (fun x => x ∈ active ∩ cut) := by
  induction p generalizing b with
  | none => simp [extend, Covers, PositiveTest.Holds]
  | all => simp [extend, PositiveTest.Holds]
  | atom x =>
    by_cases h : x ∈ active
    · rw [extend, ite_eq_left h, covers_prune]
      simp only [PositiveTest.Holds, Finset.mem_inter, h, true_and, Covers, Finset.mem_image]
      constructor
      · rintro ⟨_,⟨s,m,rfl⟩,sub⟩
        exact ⟨⟨_,m,Finset.subset_insert _ _ |>.trans sub⟩,sub (Finset.mem_insert_self _ _)⟩
      · rintro ⟨⟨s,m,sub⟩,mem⟩
        exact ⟨_,⟨s,m,rfl⟩,Finset.insert_subset mem sub⟩
    · simp [extend, h, Covers, PositiveTest.Holds]
  | both p q hp hq => rw [extend, hq, hp, PositiveTest.Holds, and_assoc]
  | either p q hp hq =>
    rw [extend, covers_prune, PositiveTest.Holds, and_or_left, ← hp, ← hq]
    simp only [Covers, Finset.mem_union, or_and_right, exists_or]

/-- The incremental evaluation computes every minimal explanation
without enumerating the full family of derivations. -/
theorem incremental (active : Finset S) (gs : List H) :
    prune (extend active (exclude judge ts gs) {∅}) = reasons judge ts active gs := by
  apply unique_minima
  intro s
  rw [covers_extend, covers_reasons, ← exclude_iff]
  have unit : Covers ({∅} : Finset (Finset S)) s := ⟨∅, by simp, Finset.empty_subset _⟩
  exact and_iff_right unit

/-- Boolean observations with total predictions recover the usual
finite-class version space, including repeated trials. -/
theorem fits_versionSpace {X : Type} (pool : Finset (X → Bool))
    (reports : List (Trial S (X × Bool))) (active : Finset S) (h : X → Bool) :
    h ∈ versionSpace pool
      ((reports.filter (fun t => t.proof.eval (fun s => decide (s ∈ active)))).map Trial.value) ↔
    h ∈ pool ∧ Fits (fun f e => some (f e.1 == e.2)) reports active h := by
  have on := PositiveTest.eval_iff (test := fun s => decide (s ∈ active))
    (w := fun s => s ∈ active) (by simp)
  simp only [versionSpace, Finset.mem_filter, List.all_eq_true, List.mem_map, List.mem_filter, on]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro ok t m a
    exact congrArg some (ok t.value ⟨t, ⟨m, a⟩, rfl⟩)
  · rintro ok e ⟨t,⟨m,a⟩,rfl⟩
    exact Option.some.inj (ok t m a)

end Study

namespace Controls

open Study Mettapedia.Data

/-- Withdrawing a shared origin defeats two reports made from it.
A genuinely independent second report survives the same withdrawal. -/
theorem shared_origin :
    let compare := fun (x y : ℕ) => some (x == y)
    let east : PositiveTest ℕ := .atom 0
    let west : PositiveTest ℕ := .atom 1
    let reports := fun p => [Trial.mk (.either east p) 1]
    Selected compare (reports west) {1} 1 [0] ∧
    ¬ Selected compare (reports (.both east west)) {1} 1 [0] ∧
    ¬ Selected (fun _ _ => none) (reports west) {1} 1 [0] := by
  simp [Selected, Fits, Refuted, PositiveTest.Holds]

def threeHypotheses : Finset (Bool → Bool) := {fun _ => false, id, fun _ => true}

/-- The final candidate set can agree while the online mistakes differ. -/
theorem order_changes_halving_mistakes :
    halvingMistakes id threeHypotheses [false, true] = 1 ∧
      halvingMistakes id threeHypotheses [true, false] = 0 := by decide

end Controls
end Mettapedia.GSLT.Dynamics.FiniteLearning
