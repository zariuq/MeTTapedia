module

public import Mettapedia.Logic.WorldModel.TrialCorrespondence
public import Mettapedia.GSLT.Memo.PositiveReads

/-!
# Discovering which evidence suffices to align a result

Distinguish a target from each rival giving a different answer. This
is the relative discernibility calculation for information tables.
The rivals here range over extendible trial correspondences. Compiling
an adaptive set of tests gives all minimal supports, not one guessed key.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.CalibrationQuestions

open Mettapedia.Logic.WorldModel.TrialCorrespondence
open Mettapedia.GSLT.Memo PositiveReads SupportProfiles

variable {A B P V H : Type*}

def someAvailable (next : Calls P Bool Bool) : List P → Calls P Bool Bool
  | [] => .pure false
  | p :: ps => .call p fun seen => if seen then next else someAvailable next ps

theorem some_iff (next : Calls P Bool Bool) (ps : List P) (w : Set P) :
    passes id (someAvailable next ps) w ↔
      (∃ p ∈ ps, p ∈ w) ∧ passes id next w := by
  induction ps with
  | nil => simp [someAvailable,passes,Calls.run]
  | cons p ps ih =>
    cases seen : answers w p
    · simpa [someAvailable,passes,Calls.run,seen,no.mp seen] using ih
    · simp [someAvailable,passes,Calls.run,seen,yes.mp seen]

variable [DecidableEq V] [DecidableEq H]
  (left : A → P → V) (right : B → P → V) (x : A) (read : B → H) (h : H) (keys : List P)

def requireDifferences : List B → Calls P Bool Bool
  | [] => .pure true
  | y :: ys =>
    let rest := requireDifferences ys
    if read y = h then rest
    else someAvailable rest (keys.filter fun p => decide (left x p ≠ right y p))

local notation "query" => requireDifferences left right x read h keys

theorem requirements (ys : List B) (w : Set P) :
    passes id (query ys) w ↔
      ∀ y ∈ ys, read y ≠ h → ∃ p ∈ keys, p ∈ w ∧ left x p ≠ right y p := by
  induction ys with
  | nil => simp [requireDifferences,passes,Calls.run]
  | cons y ys ih =>
    rw [requireDifferences]
    by_cases same : read y = h
    · simp [same,ih]
    simp only [same, ↓reduceIte, some_iff, ih, List.mem_filter,decide_eq_true_eq,
      List.mem_cons, forall_eq_or_imp]
    exact and_congr_left fun _ =>
      ⟨fun ⟨p,⟨m,e⟩,atP⟩ => fun _ => ⟨p,m,atP,e⟩,fun off => by
        obtain ⟨p,m,atP,e⟩ := off same
        exact ⟨p,⟨m,e⟩,atP⟩⟩

theorem positive (ys : List B) : Monotone (passes id (query ys)) := by
  intro u w sub ok
  rw [requirements] at ok ⊢
  intro y m bad
  obtain ⟨p,t,k,e⟩ := ok y m bad
  exact ⟨p,t,sub k,e⟩

def selected (tests : List P) (w : Set P) : Set P := {p | p ∈ tests ∧ p ∈ w}

theorem exact_result (ys : List B) (complete : ∀ y, y ∈ ys) (w : Set P)
    (ok : (feasible left right (selected keys w)).Nonempty) :
    passes id (query ys) w ↔
      ∀ e ∈ feasible left right (selected keys w), read (e x) = h := by
  rw [requirements, probes_iff _ _ _ ok]
  exact ⟨fun test y different => by
    obtain ⟨p,m,atP,e⟩ := test y (complete y) different
    exact ⟨p,⟨m,atP⟩,e⟩,
    fun test y _ different => by
      obtain ⟨p,⟨m,atP⟩,e⟩ := test y different
      exact ⟨p,m,atP,e⟩⟩

variable [DecidableEq P]

def reasons (ys : List B) := basis id (candidates id (query ys))

theorem enough (ys : List B) (complete : ∀ y, y ∈ ys) (w : Set P)
    (ok : (feasible left right (selected keys w)).Nonempty) :
    (∃ s ∈ reasons left right x read h keys ys, (s : Set P) ⊆ w) ↔
      ∀ e ∈ feasible left right (selected keys w), read (e x) = h :=
  ((compile_iff id _).mpr (positive left right x read h keys ys) w).trans
    (exact_result left right x read h keys ys complete w ok)

/-- Minimality is semantic: compare all subsets of the proposed stock.
Feasibility at this stock implies feasibility at all of those subsets. -/
theorem minimal_iff (ys : List B) (complete : ∀ y, y ∈ ys) (s : Finset P)
    (ok : (feasible left right (selected keys (↑s))).Nonempty) :
    s ∈ reasons left right x read h keys ys ↔
      (∀ e ∈ feasible left right (selected keys (↑s)), read (e x) = h) ∧
      ∀ t : Finset P, t ⊆ s →
        (∀ e ∈ feasible left right (selected keys (↑t)), read (e x) = h) → s ⊆ t := by
  have eq (t : Finset P) (sub : t ⊆ s) :
      possible id (candidates id (query ys)) t ↔
        ∀ e ∈ feasible left right (selected keys (↑t)), read (e x) = h := by
    obtain ⟨e,he⟩ := ok
    have working : (feasible left right (selected keys (↑t))).Nonempty :=
      ⟨e,fun {_} m => he ⟨m.1,sub m.2⟩⟩
    exact (possible_iff ..).trans (enough left right x read h keys ys complete t working)
  rw [reasons,mem_basis_iff,eq s Finset.Subset.rfl]
  exact and_congr_right fun _ => ⟨fun f t sub m => f t sub ((eq t sub).mpr m),
    fun f t sub m => f t sub ((eq t sub).mp m)⟩

/-- An executable strategy need only try deleting each individual key.
A smaller stock that still settles the question cannot settle on a
different answer: the original compatible alignment remains possible. -/
theorem one_deletion (ys : List B) (complete : ∀ y, y ∈ ys) (s : Finset P)
    (ok : (feasible left right (selected keys (↑s))).Nonempty) :
    s ∈ reasons left right x read h keys ys ↔
      (∀ e ∈ feasible left right (selected keys (↑s)), read (e x) = h) ∧
      ∀ p ∈ s, ¬ ∃ val, ∀ e ∈ feasible left right (selected keys ↑(s.erase p)),
         read (e x) = val := by
  rw [minimal_iff _ _ _ _ _ _ _ complete s ok]
  constructor
  · rintro ⟨stable,small⟩
    refine ⟨stable,?_⟩
    rintro p hp ⟨val,settled⟩
    obtain ⟨e,he⟩ := ok
    have mem : e ∈ feasible left right (selected keys ↑(s.erase p)) :=
      fun {_} m => he ⟨m.1,Finset.mem_of_mem_erase m.2⟩
    have eq := (settled e mem).symm.trans (stable e he)
    subst val
    exact Finset.notMem_erase p s (small _ (Finset.erase_subset p s) settled hp)
  · rintro ⟨stable,drop⟩
    refine ⟨stable,fun t sub test p hp => ?_⟩
    by_contra miss
    have le := Finset.subset_erase.mpr ⟨sub,miss⟩
    exact drop p hp ⟨h,fun e m => test e fun {_} k => m ⟨k.1,le k.2⟩⟩

namespace Experiment

inductive Channel where
  | batch | phase | stamp
  deriving DecidableEq

open Channel

abbrev Name := Bool × Bool

def remap : Equiv.Perm Name where
  toFun x := (!x.1,x.2)
  invFun x := (!x.1,x.2)
  left_inv x := by simp
  right_inv x := by simp

def west (x : Name) : Channel → Bool
  | batch => x.1
  | phase => x.2
  | stamp => xor x.1 x.2

def east (y : Name) := west (remap.symm y)

theorem aligned (w : Set Channel) : remap ∈ feasible west east w := by
  intro p _ a
  simp [east]

def fields := [batch,phase,stamp]
def names : List Name := [(false,false),(false,true),(true,false),(true,true)]
def prediction (y : Name) := !(y.1)

def outcome := reasons west east (false,false) prediction false fields names
def partner := reasons west east (false,false) id (true,false) fields names

theorem cheaper_question :
    outcome = {{batch},{phase,stamp}} ∧
    partner = {{batch,phase},{batch,stamp},{phase,stamp}} := by
  decide +kernel

theorem calibrated :
    (∀ e ∈ feasible west east {batch}, prediction (e (false,false)) = false) ∧
    (∃ e ∈ feasible west east {batch}, e (false,false) = (true,true)) ∧
    (∃ e ∈ feasible west east {batch}, e (false,false) = (true,false)) := by
  have ok : (feasible west east {batch}).Nonempty := ⟨remap,aligned _⟩
  refine ⟨(forced_iff _ _ _ ok _ _ _).mpr ?_, (partner_iff _ _ _ ok _ _).mpr ?_,
    ⟨remap,aligned _,rfl⟩⟩
  · intro y h
    exact (congrFun h ⟨batch,rfl⟩).symm
  · funext p
    have e : p.val = batch := p.property
    simp [signatureOf,e,east,west,remap]

end Experiment
end Mettapedia.GSLT.Dynamics.CalibrationQuestions
