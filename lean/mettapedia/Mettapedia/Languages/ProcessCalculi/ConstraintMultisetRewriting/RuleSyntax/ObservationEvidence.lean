module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.CheckAccepts
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualNonprincipalCountControls

/-!
# Predicate observations over a complete family of solutions

At a representative solution, equalities and positive matches persist
under further substitution. Absence, exact counts and collect claims
must also exclude additional matches. One report per representative
keeps alternative witnesses separate. A principal solution needs only
one report. No finiteness of the family is presumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Observations

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled)

universe uO uT uH uE uOcc uSite uI

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Frames Tm Hom} {O : Type uOcc} {a b d : Obj} {I : Type uI}

/-- The factorization condition makes every solution an instance
of a reported one, up to the frame's equality. -/
structure Complete (X : Frames Tm Hom) (K : EquationStore (Tm a)) (I : Type uI) where
  target : I → Obj
  solution : ∀ i, Hom a (target i)
  sound : ∀ i, X.Models (solution i) K
  covers : ∀ (b : Obj) (σ : Hom a b), X.Models σ K →
    ∃ (i : I) (δ : Hom (target i) b), ∀ p : Tm a, X.E (X.act σ p) (X.act (X.comp δ (solution i)) p)

variable {K : EquationStore (Tm a)}

def single {μ : Hom a d} (principal : X.Principal K μ) : Complete X K Unit where
  target _ := d
  solution _ := μ
  sound _ := principal.sound
  covers b σ ok := ⟨(),principal.factors b σ ok⟩

/-- A lower bound in a positive observation and an exact census
license different uses of the same set. -/
inductive Report (O : Type uOcc)
  | equality
  | witnesses (rows : Finset O)
  | exactSet (rows : Finset O)

variable (X) (row : O → Tm a) (present : Finset O) (μ : Hom a d)

/-- An outsider cannot become a match after further instantiation
of this particular solution. -/
def Closed (p : Tm a) (seen : Finset O) : Prop :=
  ∀ o ∈ present, o ∉ seen → ¬ X.Solvable [(X.act μ p,X.act μ (row o))]

inductive Records : Check (Tm a) → Report O → Prop
  | equal {p q} (same : X.E (X.act μ p) (X.act μ q)) : Records (.equal p q) .equality
  | any {p} (hit : (matchesAt X μ row present p).Nonempty) :
      Records (.predicate .any p) (.witnesses (matchesAt X μ row present p))
  | none {p} (outside : Closed X row present μ p ∅) : Records (.predicate .none p) (.exactSet ∅)
  | count {p n} (size : (matchesAt X μ row present p).card = n)
      (outside : Closed X row present μ p (matchesAt X μ row present p)) :
      Records (.count p n) (.exactSet (matchesAt X μ row present p))

noncomputable def report : Check (Tm a) → Report O
  | .equal _ _ => .equality
  | .predicate .any p => .witnesses (matchesAt X μ row present p)
  | .predicate .none _ => .exactSet ∅
  | .count p _ => .exactSet (matchesAt X μ row present p)

/-- A fixed family of representatives gives no extra choice of
proof through a choice of one witness among equal copies. -/
theorem unique {c : Check (Tm a)} {v : Report O} (checked : Records X row present μ c v) :
    v = report X row present μ c := by cases checked <;> rfl

variable {X row present μ}

private theorem through {σ : Hom a b} {δ : Hom d b}
    (fact : ∀ p : Tm a, X.E (X.act σ p) (X.act (X.comp δ μ) p)) {p q : Tm a} :
    X.E (X.act σ p) (X.act σ q) ↔ X.E (X.act δ (X.act μ p)) (X.act δ (X.act μ q)) := by
  rw [← X.act_comp, ← X.act_comp]
  have eq := X.equivalence b
  exact ⟨fun h => eq.trans (eq.symm (fact p)) (eq.trans h (fact q)),
    fun h => eq.trans (fact p) (eq.trans h (eq.symm (fact q)))⟩

theorem lower {σ : Hom a b} {δ : Hom d b}
    (fact : ∀ p : Tm a, X.E (X.act σ p) (X.act (X.comp δ μ) p)) (p : Tm a) :
    matchesAt X μ row present p ⊆ matchesAt X σ row present p := by
  intro o h
  obtain ⟨inside,same⟩ := (mem_matchesAt ..).mp h
  exact (mem_matchesAt ..).mpr ⟨inside,(through fact).mpr (X.preserves δ same)⟩

theorem upper {σ : Hom a b} {δ : Hom d b}
    (fact : ∀ p : Tm a, X.E (X.act σ p) (X.act (X.comp δ μ) p))
    {p : Tm a} {seen : Finset O} (closed : Closed X row present μ p seen) :
    matchesAt X σ row present p ⊆ seen := by
  intro o h
  obtain ⟨inside,same⟩ := (mem_matchesAt ..).mp h
  by_contra extra
  refine closed o inside extra ⟨b,δ,?_⟩
  intro e member
  obtain rfl := List.mem_singleton.mp member
  exact (through fact).mp same

private theorem close {p : Tm a} {seen : Finset O}
    (bounded : ∀ (b : Obj) (δ : Hom d b), matchesAt X (X.comp δ μ) row present p ⊆ seen) :
    Closed X row present μ p seen := by
  rintro o inside extra ⟨b,δ,ok⟩
  apply extra
  apply bounded b δ
  apply (mem_matchesAt ..).mpr
  refine ⟨inside,?_⟩
  rw [X.act_comp,X.act_comp]
  exact ok _ (List.mem_singleton_self _)

theorem read {σ : Hom a b} {δ : Hom d b}
    (fact : ∀ p : Tm a, X.E (X.act σ p) (X.act (X.comp δ μ) p))
    {c : Check (Tm a)} {v : Report O} (checked : Records X row present μ c v) :
    checkHolds X σ row present c := by
  cases checked with
  | equal h => exact (through fact).mpr (X.preserves δ h)
  | any hit =>
    exact (checkHolds_predicate_iff ..).mpr (hit.mono (lower fact _))
  | none closed =>
    exact (checkHolds_predicate_iff ..).mpr (Finset.Subset.antisymm (upper fact closed) (Finset.empty_subset _))
  | count size closed =>
    exact (congrArg Finset.card (Finset.Subset.antisymm (upper fact closed) (lower fact _))).trans size

theorem issue (solved : X.Models μ K) {c : Check (Tm a)}
    (holds : X.Entails K (fun _ σ => checkHolds X σ row present c)) :
    Records X row present μ c (report X row present μ c) := by
  have here := holds d μ solved
  cases c with
  | equal p q => exact .equal here
  | predicate q p =>
    cases q with
    | any => exact .any ((checkHolds_predicate_iff ..).mp here)
    | none =>
      refine .none (close fun b δ => ?_)
      have empty : matchesAt X (X.comp δ μ) row present p = ∅ :=
        (checkHolds_predicate_iff ..).mp (holds _ _ (Frames.models_comp solved δ))
      rw [empty]
  | count p n =>
    refine .count here (close fun b δ => ?_)
    have sub : matchesAt X μ row present p ⊆ matchesAt X (X.comp δ μ) row present p :=
      lower (δ := δ) (fun _ => (X.equivalence b).refl _) p
    have later : (matchesAt X (X.comp δ μ) row present p).card = n :=
      holds _ _ (Frames.models_comp solved δ)
    have size : (matchesAt X μ row present p).card = n := here
    exact (Finset.eq_of_subset_of_card_le sub (le_of_eq (later.trans size.symm))).ge

#print axioms issue
#print axioms read

theorem any_iff (family : Complete X K I) (p : Tm a) :
    X.Entails K (fun _ σ => checkHolds X σ row present (.predicate .any p)) ↔
      ∀ i, (matchesAt X (family.solution i) row present p).Nonempty := by
  constructor
  · intro h i
    exact (checkHolds_predicate_iff ..).mp (h _ _ (family.sound i))
  · intro h b σ solved
    obtain ⟨i,δ,factor⟩ := family.covers b σ solved
    exact read factor (.any (h i))

/-- With a principal solution one fixed witness suffices over all solutions. -/
theorem fixed_witness (principal : X.Principal K μ) (p : Tm a) :
    X.Entails K (fun _ σ => checkHolds X σ row present (.predicate .any p)) ↔
      ∃ o ∈ present, X.Entails K (fun _ σ => X.E (X.act σ p) (X.act σ (row o))) := by
  constructor
  · intro h
    obtain ⟨o,seen⟩ := (any_iff (single principal) p).mp h ()
    refine ⟨o,((mem_matchesAt ..).mp seen).1,?_⟩
    intro b σ solved
    obtain ⟨δ,factor⟩ := principal.factors b σ solved
    exact ((mem_matchesAt ..).mp (lower factor p seen)).2
  · rintro ⟨o,inside,h⟩ b σ solved
    exact ⟨o,inside,h b σ solved⟩

private theorem determined {cs : List (Check (Tm a))} {rs : List (Report O)}
    (ok : List.Forall₂ (Records X row present μ) cs rs) :
    rs = cs.map (report X row present μ) := by
  induction ok with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, unique X row present μ h, ih]

variable {E : Extensions.{uO, uH, uE} Hom} {P : Program.{uO, uT, uSite} Tm}
    (X) (s : State Tm O) (f : Firing O E P s.frame)
    (family : Complete X (f.information X s) I)

/-- An exact collect claim is part of the firing. It needs the
same named set at every branch, unlike an exact count. -/
def Checked (data : I → List (Report O)) : Prop :=
  ∀ i, List.Forall₂ (Records X (f.row X s) s.present (family.solution i)) (f.opened X).checks (data i) ∧
    ∀ q ∈ (f.collectOpened X).zip f.seen,
      matchesAt X (family.solution i) (f.row X s) s.present q.1 = q.2 ∧
      Closed X (f.row X s) s.present (family.solution i) q.1 q.2

noncomputable def reports (i : I) : List (Report O) :=
  (f.opened X).checks.map (report X (f.row X s) s.present (family.solution i))

theorem issue_all (asks : X.Entails (f.information X s) (fun _ σ => f.Holds X s σ)) :
    Checked X s f family (reports X s f family) := by
  intro i
  constructor
  · rw [reports,List.forall₂_map_right_iff,List.forall₂_same]
    exact fun c h => issue (family.sound i) (fun b σ ok => (asks b σ ok).1 c h)
  · intro q h
    refine ⟨(asks _ _ (family.sound i)).2 _ h,close fun b δ => ?_⟩
    exact ((asks _ _ (Frames.models_comp (family.sound i) δ)).2 q h).le

theorem read_all {data : I → List (Report O)} (ok : Checked X s f family data) :
    X.Entails (f.information X s) (fun _ σ => f.Holds X s σ) := by
  intro b σ solved
  obtain ⟨i,δ,factor⟩ := family.covers b σ solved
  obtain ⟨certified,collect⟩ := ok i
  constructor
  · rw [determined certified,List.forall₂_map_right_iff,List.forall₂_same] at certified
    exact fun c h => read factor (certified c h)
  · intro q h
    obtain ⟨eq,closed⟩ := collect q h
    exact Finset.Subset.antisymm (upper factor closed) (eq ▸ lower factor q.1)

variable [DecidableEq O]

/-- Admission with explicit observations at a fixed complete family.
A cover with no members cannot witness consistency. -/
def Recorded (data : I → List (Report O)) : Prop :=
  f.Shapes X s ∧ Enabled (fun _ : O => ()) s.present (f.selection.commit (T := Unit)) ∧
    Nonempty I ∧ Checked X s f family data

theorem recorded_iff :
    (step X O E P).Admits (s := s) f ↔ ∃! data, Recorded X s f family data := by
  constructor
  · rintro ⟨shapes,enabled,⟨b,σ,solved⟩,holds⟩
    obtain ⟨i,_,_⟩ := family.covers b σ solved
    refine ⟨reports X s f family,⟨shapes,enabled,⟨i⟩,issue_all X s f family holds⟩,?_⟩
    intro other ok
    exact funext fun j => determined (ok.2.2.2 j).1
  · rintro ⟨data,⟨shapes,enabled,⟨i⟩,checked⟩,_⟩
    exact ⟨shapes,enabled,⟨_,_,family.sound i⟩,read_all X s f family checked⟩

#print axioms fixed_witness
#print axioms recorded_iff

namespace TwoSolutions

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open ContextualNonprincipalCountControls
open Interface.Frames (Frame contextual)

abbrev source : Frame base := ⟨_,active⟩
abbrev action := contextual base
abbrev ask : Observation base active := observe pattern
abbrev datum (n : ℕ) : Observation base active := observe (literal (Γ := []) n)

/-- At F(0,1) = 0 the only solutions are constant zero and first
projection. The proof covers assignments into arbitrary future frames. -/
def branches (i : Bool) : Assignment active active :=
  if i then model active (.var .zero) else model active (literal 0)

def both : Complete action (a := source) information Bool where
  target _ := source
  solution := branches
  sound i := by
    cases i
    · exact constant_model active
    · exact projection_model active
  covers := by
    intro future candidate solved
    have equation := solved (observe (nativeCall (literal 0) (literal 1)), datum 0)
      (by rw [information_explicit]; exact List.mem_singleton_self _)
    change observe (instantiate candidate (nativeCall (literal 0) (literal 1))) =
      observe (literal (declaration := future.arity) (Γ := []) 0) at equation
    have body := observe_injective equation
    change runBody (candidate (.inr ())) (literal 0) (literal 1) = literal 0 at body
    have shape : ∃ i, candidate = Assignment.compose candidate (branches i) := by
      rcases body_choices _ body with k | fst
      · refine ⟨false,?_⟩
        funext x
        rcases x with name | ⟨⟩
        · exact nomatch name.name
        · exact k
      · refine ⟨true,?_⟩
        funext x
        rcases x with name | ⟨⟩
        · exact nomatch name.name
        · exact fst
    obtain ⟨i,eq⟩ := shape
    exact ⟨i,candidate,fun p => congrArg (fun σ => instantiateObservation σ p) eq⟩

private theorem matching {target : Frame base} (σ : Assignment active target.arity)
    (n : ℕ) (inside : n ∈ ({0,1} : Finset ℕ))
    (h : instantiate σ pattern = literal n) :
    matchesAt action (a := source) (b := target) σ datum {0,1} ask = {n} := by
  ext i
  rw [mem_matchesAt,Finset.mem_singleton]
  change (i ∈ ({0,1} : Finset ℕ) ∧ observe (instantiate σ pattern) =
    observe (literal (declaration := target.arity) (Γ := []) i)) ↔ i = n
  rw [h]
  constructor
  · intro pair
    exact (Sum.inl.inj (Term.op.inj (observe_injective pair.2)).1).symm
  · rintro rfl
    exact ⟨inside,rfl⟩

theorem at_branch (i : Bool) :
    matchesAt action (a := source) (b := source) (branches i) datum {0,1} ask =
      {if i then 1 else 0} := by
  cases i <;> apply matching (target := source) <;> decide

/-- F(1,0) always matches exactly one row. The row can change. -/
theorem one : action.Entails (a := source) information fun _ σ =>
    checkHolds action σ datum {0,1} (.count ask 1) := by
  intro target σ solved
  change (matchesAt action (a := source) (b := target) σ datum {0,1} ask).card = 1
  rcases value_cases target.arity σ solved with k | fst
  · exact (congrArg Finset.card (matching (target := target) σ 0 (by decide) k)).trans (Finset.card_singleton _)
  · exact (congrArg Finset.card (matching (target := target) σ 1 (by decide) fst)).trans (Finset.card_singleton _)

theorem some_match : action.Entails (a := source) information fun _ σ =>
    checkHolds action σ datum {0,1} (.predicate .any ask) := by
  apply (any_iff both ask).mpr
  intro i
  exact (at_branch i).symm ▸ Finset.singleton_nonempty _

theorem no_uniform_row :
    ¬ ∃ o ∈ ({0,1} : Finset ℕ), action.Entails (a := source) information
      (fun _ σ => action.E (action.act σ ask) (action.act σ (datum o))) := by
  rintro ⟨o,inside,all⟩
  have seen (i : Bool) : o = if i then 1 else 0 := by
    have m := (mem_matchesAt action (a := source) (b := source) (branches i) datum {0,1} ask o).mpr
      ⟨inside,all source (branches i) (both.sound i)⟩
    rw [at_branch i,Finset.mem_singleton] at m
    exact m
  have h : (0 : ℕ) = 1 := (seen false).symm.trans (seen true)
  exact Nat.zero_ne_one h

theorem no_principal {m : Frame base} (μ : Assignment active m.arity) :
    ¬ action.Principal (a := source) (m := m) information μ := by
  intro principal
  exact no_uniform_row ((fixed_witness (X := action) (a := source) (d := m) (row := datum)
    (present := {0,1}) principal ask).mp some_match)

/-- The evidence can be a pair of finite sets even though it cannot
be a single fixed set. -/
theorem report_changes :
    report action (a := source) (d := source) datum {0,1} (branches false) (.count ask 1) ≠
    report action (a := source) (d := source) datum {0,1} (branches true) (.count ask 1) := by
  intro same
  have eq := Report.exactSet.inj same
  rw [at_branch,at_branch] at eq
  exact (by decide : ({0} : Finset ℕ) ≠ {1}) eq

#print axioms both
#print axioms one
#print axioms no_principal
#print axioms report_changes

end TwoSolutions

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Observations
