module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.VectorPositions
public import Mettapedia.Languages.MeTTa.Relay.RegionVisits
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Reusing results on unfinished inputs

Old and new selections of the same input induce equations between
the input positions. The selection can include just the positions
already observed. An input may still have missing values.

All completions permit reuse precisely when every required equality
is already forced. Some completion permits reuse precisely when the
known values agree along every path of required equalities. These
are different questions, even for one missing input. The tests
supply dependent evidence, refutations or a fresh request to the
same interpretation tree as gradual model finding.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.PartialSelections

open Mettapedia.Languages.MeTTa.Relay
open Handler AllResults RetainedAnswers PartialInterpretation
open Mettapedia.TypeTheory.IndexedPolynomial VectorExample VectorRepresentation
open VectorPositions

variable {n m : ℕ} {A : Type}

abbrev Input (n : ℕ) (A : Type) := Known (fun _ : Fin n => A)

variable (s t : Fin m → Fin n)

/-- At every requested occurrence, exhibit a value with its two
provenances. The input positions themselves can differ. -/
def Evidence (u : Fin n → A) :=
  ∀ i, {v : A // u (s i) = v ∧ u (t i) = v}

theorem agrees (u : Fin n → A) :
    Nonempty (Evidence s t u) ↔ ∀ i, u (s i) = u (t i) :=
  ⟨fun ⟨e⟩ i => (e i).2.1.trans (e i).2.2.symm,
   fun eq => ⟨fun i => ⟨_, rfl, (eq i).symm⟩⟩⟩

theorem vector (x : VectorP A n) :
    Nonempty (Evidence s t (entries n x)) ↔ gather s A x = gather t A x := by
  rw [agrees, ← (entries m).injective.eq_iff]
  simp only [funext_iff, read_gather]

def graph : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ∃ k, (s k = i ∧ t k = j) ∨ (s k = j ∧ t k = i)
  symm := ⟨by
    rintro i j ⟨ne,k,h⟩
    exact ⟨ne.symm,k,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance adj : DecidableRel (graph s t).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ∃ k, (s k = i ∧ t k = j) ∨ (s k = j ∧ t k = i)))

theorem linked (k : Fin m) : (graph s t).Reachable (s k) (t k) := by
  by_cases eq : s k = t k
  · rw [eq]
  · have edge : (graph s t).Adj (s k) (t k) := ⟨eq,k,.inl ⟨rfl,rfl⟩⟩
    exact edge.reachable

variable (w : Input n A)

/-- A known value in the component of i. -/
def KnownAt (i : Fin n) (x : A) :=
  ∃ j, (graph s t).Reachable i j ∧ w j = some x

def Consistent := ∀ i j, (graph s t).Reachable i j →
  (w i).isSome → (w j).isSome → w i = w j

theorem constant_on {u : Fin n → A} (valid : Evidence s t u)
    {i j : Fin n} (path : (graph s t).Reachable i j) : u i = u j := by
  have eq := (agrees s t u).mp ⟨valid⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at path
  induction path with
  | refl => rfl
  | tail _ edge ih =>
    apply ih.trans
    obtain ⟨_,k,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := edge
    · exact eq k
    · exact (eq k).symm

theorem consistency {u : Fin n → A} (extendsInput : Extends w u) (valid : Evidence s t u) :
    Consistent s t w := by
  intro i j path sx sy
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp sx
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp sy
  rw [hx, hy, ← extendsInput i x hx, ← extendsInput j y hy, constant_on s t valid path]

theorem unique_value (ok : Consistent s t w) {i : Fin n} {a b : A}
    (left : KnownAt s t w i a) (right : KnownAt s t w i b) : a = b := by
  obtain ⟨j,hj,ex⟩ := left
  obtain ⟨k,hk,ey⟩ := right
  exact Option.some.inj (ex.symm.trans ((ok j k (hj.symm.trans hk)
    (by simp [ex]) (by simp [ey])).trans ey))

/-- Assign one value to each component, defaulting only on components
that contain no recorded value. -/
theorem possible (d : A) :
    (∃ u : Region w, Nonempty (Evidence s t u.val)) ↔ Consistent s t w := by
  classical
  constructor
  · rintro ⟨u,⟨ev⟩⟩
    exact consistency s t w u.property ev
  · intro ok
    let fill (i : Fin n) : A :=
      if known : ∃ a, KnownAt s t w i a then known.choose else d
    have forced {i : Fin n} {a : A} (h : KnownAt s t w i a) : fill i = a := by
      have ex : ∃ a, KnownAt s t w i a := ⟨_,h⟩
      simp only [fill, dite_eq_left ex]
      exact unique_value s t w ok ex.choose_spec h
    have extend : Extends w fill := fun i a h => forced ⟨i,.rfl,h⟩
    refine ⟨⟨fill,extend⟩,(agrees s t fill).mpr ?_⟩
    intro k
    have across {a : A} : KnownAt s t w (s k) a ↔ KnownAt s t w (t k) a := by
      constructor
      · rintro ⟨i,p,h⟩
        exact ⟨i,(linked s t k).symm.trans p,h⟩
      · rintro ⟨i,p,h⟩
        exact ⟨i,(linked s t k).trans p,h⟩
    by_cases ex : ∃ a, KnownAt s t w (s k) a
    · obtain ⟨a,yes⟩ := ex
      exact (forced yes).trans (forced (across.mp yes)).symm
    · have no : ¬∃ a, KnownAt s t w (t k) a := fun ⟨_,y⟩ => ex ⟨_,across.mpr y⟩
      simp only [fill, dite_eq_right ex, dite_eq_right no]

def Settled := ∀ j, s j = t j ∨ ((w (s j)).isSome ∧ w (s j) = w (t j))

def certify (settled : Settled s t w) (u : Region w) : Evidence s t u.val :=
  fun i => ⟨u.val (s i), rfl, by
    rcases settled i with eq | ⟨read,eq⟩
    · rw [eq]
    obtain ⟨a,yes⟩ := Option.isSome_iff_exists.mp read
    exact (u.property _ a (eq.symm.trans yes)).trans (u.property _ a yes).symm⟩

def Active (i : Fin n) :=
  w i = none ∧ ∃ k, s k ≠ t k ∧ (s k = i ∨ t k = i)

/-- If no such cell remains, consistency already suffices. -/
theorem has_work (ok : Consistent s t w) (waiting : ¬ Settled s t w) :
    ∃ i, Active s t w i := by
  by_contra stuck
  apply waiting
  intro j
  by_cases same : s j = t j
  · exact .inl same
  have x : (w (s j)).isSome :=
    Option.isSome_iff_ne_none.mpr fun no => stuck ⟨_,no,j,same,.inl rfl⟩
  have y : (w (t j)).isSome :=
    Option.isSome_iff_ne_none.mpr fun no => stuck ⟨_,no,j,same,.inr rfl⟩
  exact .inr ⟨x,ok _ _ (linked s t j) x y⟩

/-- At a feasible region, every active unknown is essential. There
are two completions differing only there, with opposite verdicts. -/
theorem essential [Nontrivial A] (ok : Consistent s t w) {i : Fin n} (act : Active s t w i) :
    ∃ u v : Region w, (∀ j, j ≠ i → u.val j = v.val j) ∧
      Nonempty (Evidence s t u.val) ∧ ¬Nonempty (Evidence s t v.val) := by
  obtain ⟨d⟩ := (inferInstance : Nonempty A)
  obtain ⟨u,yes⟩ := (possible s t w d).mpr ok
  obtain ⟨a,different⟩ := exists_ne (u.val i)
  let v := withReply act.1 a u.val u.property
  have next := (fresh act.1 a v.val).mp v.property
  have same (j) (ne : j ≠ i) : u.val j = v.val j := by
    exact (Function.update_of_ne ne a u.val).symm
  refine ⟨u,⟨v.val,next.2⟩,same,yes,?_⟩
  intro bad
  obtain ⟨k,ne,eq⟩ := act.2
  have before := (agrees s t u.val).mp yes k
  have after := (agrees s t v.val).mp bad k
  apply different
  rw [← next.1]
  rcases eq with e | e
  · rw [e] at before after
    exact after.trans ((same _ (e ▸ ne.symm)).symm.trans before.symm)
  · rw [e] at before after
    exact after.symm.trans ((same _ (e ▸ ne)).symm.trans before)

theorem uniform [Nontrivial A] :
    (∀ u : Region w, Nonempty (Evidence s t u.val)) ↔ Settled s t w := by
  refine ⟨?_,fun settled u => ⟨certify s t w settled u⟩⟩
  intro all
  obtain ⟨d⟩ := (inferInstance : Nonempty A)
  let u : Region w := ⟨fun i => (w i).getD d, by intro i v h; simp [h]⟩
  have ok := (possible s t w d).mp ⟨u, all u⟩
  by_contra waiting
  obtain ⟨i,act⟩ := has_work s t w ok waiting
  obtain ⟨_,v,_,_,contra⟩ := essential s t w ok act
  exact contra (all v)

variable [DecidableEq A]

instance settledDecision : Decidable (Settled s t w) := by unfold Settled; infer_instance

instance consistencyDecision : Decidable (Consistent s t w) := by unfold Consistent; infer_instance

instance activeDecision (i : Fin n) : Decidable (Active s t w i) := by unfold Active; infer_instance

/-- One step chooses a fresh essential cell or settles the entire
region. The conflict test uses paths, without enumerating worlds. -/
def visit : (fuel : ℕ) → (partialInput : Input n A) →
    Study (Evidence (A := A) s t) partialInput
  | 0, _ => .pending
  | fuel+1, current =>
    if accepted : Settled s t current then .accept (certify s t current accepted)
    else if possibleNow : Consistent s t current then
      let ex := has_work s t current possibleNow accepted
      let q := Fin.find _ ex
      .split q (Fin.find_spec ex).1 fun a => visit fuel (learn current q a)
    else .exclude fun u e => (possibleNow (consistency s t _ u.property e)).elim

theorem finishes (fuel : ℕ) (large : (Study.unfixed w).card < fuel) :
    (visit s t fuel w).Finished := by
  induction fuel generalizing w with
  | zero => omega
  | succ fuel ih =>
    rw [visit]
    split
    · intro u ok
      simp [Study.observe]
    · split
      · rename_i no yes
        let ex := has_work s t w yes no
        let q := Fin.find _ ex
        have free : w q = none := (Fin.find_spec ex).1
        intro u ext
        have decrease := Study.decreases free (u q)
        exact ih (learn w q (u q)) (by omega) u ((fresh free _ _).mpr ⟨rfl,ext⟩)
      · intro u ok
        simp [Study.observe]

def complete (prior : Study (Evidence s t) w) : Study (Evidence s t) w :=
  prior.resumeWith (fun v => visit s t ((Study.unfixed v).card+1) v)

theorem final_visit (prior : Study (Evidence s t) w) : (complete s t w prior).Finished :=
  prior.finishes _ (fun _ => finishes s t _ _ (by omega))

theorem retains (prior : Study (Evidence s t) w) (u : Fin n → A)
    (settled : prior.observe u ≠ .waiting) :
    (complete s t w prior).observe u = prior.observe u :=
  prior.retains _ u settled

theorem result (prior : Study (Evidence s t) w) (u : Region w) :
    (complete s t w prior).observe u.val = .yes ↔ ∀ i, u.val (s i) = u.val (t i) :=
  ((complete s t w prior).decides u.val u.property
    (final_visit s t w prior u.val u.property)).trans (agrees ..)

/-- The decision is exactly whether a worker can keep all the
selected observations on this particular completion. -/
theorem reuse (prior : Study (Evidence s t) w) (x : VectorP A n)
    (extendsInput : Extends w (entries n x)) (extra : ℕ) :
    (complete s t w prior).observe (entries n x) = .yes ↔
      MapQuestions.advance (request t x) extra
          (MapQuestions.advance (request s x) m (MapQuestions.start A (order m))) =
        MapQuestions.advance (request t x) (m + extra) (MapQuestions.start A (order m)) := by
  rw [VectorPositions.resume]
  refine (result s t w prior ⟨entries n x,extendsInput⟩).trans ?_
  exact ⟨fun h p _ => h p, fun h p => h p p.isLt⟩

theorem count [Fintype A] (prior : Study (Evidence s t) w) :
    (complete s t w prior).count .yes (Nat.card (Region w)) =
      Nat.card (Slice w fun u => ∀ i, u (s i) = u (t i)) := by
  rw [Study.exact_result _ (final_visit s t w prior)]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun u => and_congr_right fun _ => agrees ..

omit [DecidableEq A] in
/-- An older decision tree can be preserved with its pauses exactly
when every earlier terminal justifies the new observation on its region.
The new completion can still choose different cells at the remaining leaves. -/
theorem revision (prior : Study (Evidence s t) w) (s' t' : Fin m → Fin n) :
    (∃ next : Study (Evidence s' t') w, next.program = prior.program) ↔
    ∀ u, Extends w u →
      (prior.observe u = .yes → ∀ i, u (s' i) = u (t' i)) ∧
      (prior.observe u = .no → ¬∀ i, u (s' i) = u (t' i)) := by
  rw [Study.reuse_iff]
  simp only [← not_nonempty_iff, agrees]

section Readings

open Mettapedia.Computability.ComputationalTrinity

/-- This comparison applies to a paused study as well as a complete
one. Only its accepted inputs have yet supplied positive evidence. -/
abbrev Success (work : Study (Evidence s t) w) :=
  {u : Region w // work.observe u.val = .yes}

structure Judgment where
  input : VectorP A n
  respects : Extends w (entries n input)
  picks : Evidence s t (entries n input)

omit [DecidableEq A] in
theorem equal_outputs (j : Judgment s t w) : gather s A j.input = gather t A j.input :=
  (vector s t _).mp ⟨j.picks⟩

noncomputable def toJudgment (work : Study (Evidence s t) w) (a : Success s t w work) :
    Judgment s t w :=
  ⟨(entries n).symm a.val.val, by rw [Equiv.apply_symm_apply]; exact a.val.property,
    by
      rw [Equiv.apply_symm_apply]
      exact work.prove _ a.val.property a.property⟩

noncomputable def toModel (j : Judgment s t w) := entries n j.input

def forget (work : Study (Evidence s t) w) (a : Success s t w work) : Fin n → A :=
  a.val.val

omit [DecidableEq A] in
theorem triangle (work : Study (Evidence s t) w) (a : Success s t w work) :
    toModel s t w (toJudgment s t w work a) = forget s t w work a :=
  (entries n).apply_symm_apply _

noncomputable def comparison (work : Study (Evidence s t) w) : Comparison.{0,0,0} Closed :=
  triangleOfThree (toJudgment s t w work) (toModel s t w) (forget s t w work)
    (triangle s t w work)

theorem exact_range (prior : Study (Evidence s t) w) :
    Set.range (forget s t w (complete s t w prior)) =
      {u | Extends w u ∧ ∀ i, u (s i) = u (t i)} := by
  ext u
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.val.property, (result s t w prior a.val).mp a.property⟩
  · rintro ⟨ext,eq⟩
    exact ⟨⟨⟨u,ext⟩,(result s t w prior ⟨u,ext⟩).mpr eq⟩,rfl⟩

end Readings

section Drop

/-- Dropping the head and painting with it agree precisely on
constant nonempty inputs. The choice of head is unconstrained. -/
def constants (n : ℕ) (A : Type) :
    Slice (R := fun _ : Fin (n+1) => A) (fun _ => none)
      (fun u => ∀ i : Fin n, u i.succ = u 0) ≃ A where
  toFun u := u.val 0
  invFun a := ⟨fun _ => a, extends_nothing _, fun _ => rfl⟩
  left_inv u := by
    apply Subtype.ext
    funext j
    induction j using Fin.cases with
    | zero => rfl
    | succ i => exact (u.property.2 i).symm
  right_inv _ := rfl

theorem drop_count [Fintype A] (n : ℕ)
    (prior : Study (Evidence (A := A) (n := n+1) (m := n) Fin.succ (fun _ => 0))
      (fun _ => none)) :
    (complete _ _ _ prior).count .yes (Nat.card (Region (R := fun _ : Fin (n+1) => A)
       (fun _ => none))) = Fintype.card A := by
  rw [count, Nat.card_congr (constants n A), Nat.card_eq_fintype_card]

omit [DecidableEq A] in
/-- Every single reading has an agreeing completion if the head is
unknown. Distinct known tail values rule out a joint completion. -/
theorem separate_vs_joint (u : Input (n+1) A) (free : u 0 = none)
    (i j : Fin n) (x y : A) (left : u i.succ = some x) (right : u j.succ = some y)
    (ne : x ≠ y) :
    (∀ k : Fin n, ∃ v : Region u, v.val k.succ = v.val 0) ∧
    ¬∃ v : Region u, Nonempty (Evidence (n := n+1) (m := n) Fin.succ (fun _ => 0) v.val) := by
  constructor
  · intro k
    let fill (z : Fin (n+1)) := (u z).getD x
    have ext : Extends u fill := by intro z a h; simp [fill,h]
    let v := withReply free (fill k.succ) fill ext
    have p := (fresh free _ _).mp v.property
    refine ⟨⟨v.val,p.2⟩,?_⟩
    exact (Function.update_of_ne (Fin.succ_ne_zero k) (fill k.succ) fill).trans p.1.symm
  · rintro ⟨v,yes⟩
    have eq := (agrees _ _ v.val).mp yes
    exact ne (((v.property _ _ left).symm.trans (eq i)).trans
      ((eq j).symm.trans (v.property _ _ right)))

end Drop

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.PartialSelections
