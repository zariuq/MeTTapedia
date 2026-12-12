module

public import Mettapedia.GSLT.Causality.SemiringFactStores

/-! # Semi-naive rounds for semiring-annotated positive facts
An increment is a contribution of new derivations, not a newly occupied
key and not subtraction in the semiring. Each product is charged to
the first premise occurrence using its increment. Earlier premises use
the previous stage, later ones may use the whole current stage.
Nullary firings and seeds belong to the initial round only. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Causality.ResourceInteraction.Deltas

variable {R K : Type*}

section Product
variable [Semiring K]
/-- A single pass computes the total and the part using a fresh
premise. Multiplication respects the supplied premise order. -/
def sweep (old fresh : R → K) : List R → K × K
  | [] => (1,0)
  | r::rs =>
    let tail := sweep old fresh rs
    ((old r + fresh r)*tail.1, fresh r*tail.1 + old r*tail.2)

theorem product (old fresh : R → K) (rs : List R) :
    (sweep old fresh rs).1=(rs.map (fun r => old r+fresh r)).prod ∧
    (rs.map old).prod+(sweep old fresh rs).2=(sweep old fresh rs).1 := by
  induction rs with
  | nil => simp [sweep]
  | cons r rs ih =>
    refine ⟨by simp [sweep,ih.1],?_⟩
    change old r*(rs.map old).prod + (fresh r*(sweep old fresh rs).1+old r*(sweep old fresh rs).2) =
      (old r+fresh r)*(sweep old fresh rs).1
    rw [add_mul,← ih.2]
    noncomm_ring

theorem cold (old fresh : R → K) (rs : List R) (quiet : ∀ r ∈ rs, fresh r=0) :
    (sweep old fresh rs).2=0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [sweep,quiet r (List.mem_cons_self ..),ih (fun x mem => quiet x (List.mem_cons_of_mem _ mem))]

/-- Every summand designates an occurrence, not a distinct atom. -/
def pivots (old fresh : R → K) : List R → List K
  | [] => []
  | r::rs => fresh r * (rs.map (fun x => old x+fresh x)).prod ::
    (pivots old fresh rs).map (fun v => old r*v)

theorem first_new (old fresh : R → K) (rs : List R) :
    (sweep old fresh rs).2=(pivots old fresh rs).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [sweep,pivots,List.sum_cons,(product old fresh rs).1,ih]
    exact congrArg (_ + ·) (by simpa using (List.sum_map_mul_left (pivots old fresh rs) id (old r)).symm)

end Product

/-- An authored or planned order of the occurrences in the existing read
bag. A different order is allowed, but omitting a repeated read is not. -/
structure Layout (S : System R) where
  args : S.Entry → List R
  exact : ∀ e, (args e : Multiset R)=S.read e.2

variable [DecidableEq R] [CommSemiring K] (S : System R) (layout : Layout S)

def contribution (weight : S.Entry → K) (old fresh : R → K) (e : S.Entry) :=
  weight e * (sweep old fresh (layout.args e)).2
def increment (rules : List S.Entry) (weight : S.Entry → K) (old fresh : R → K) (r : R) :=
  (rules.map fun e => ((S.produce e.2).count r : K) * contribution S layout weight old fresh e).sum

omit [DecidableEq R] in
theorem value_change (weight : S.Entry → K) (old fresh : R → K) (e : S.Entry) :
    S.firingValue weight old e + contribution S layout weight old fresh e =
      S.firingValue weight (old+fresh) e := by
  simp only [System.firingValue,contribution,← layout.exact e,Multiset.map_coe,Multiset.prod_coe,← mul_add]
  exact congrArg (weight e * ·) ((product old fresh (layout.args e)).2.trans (product old fresh (layout.args e)).1)

theorem step_change (rules : List S.Entry) (seed : R → K) (weight : S.Entry → K) (old fresh : R → K) :
    S.kStep rules seed weight old + increment S layout rules weight old fresh =
      S.kStep rules seed weight (old+fresh) := by
  funext r
  simp only [System.kStep,increment,Pi.add_apply,add_assoc]
  congr 1
  induction rules with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [add_add_add_comm,← mul_add,value_change,ih]

@[ext] structure State (R K : Type*) where
  before : R → K
  fresh : R → K

def State.total (s : State R K) := s.before+s.fresh
def start (rules : List S.Entry) (seed : R → K) (weight : S.Entry → K) : State R K :=
  ⟨0,S.kStep rules seed weight 0⟩
def advance (rules : List S.Entry) (weight : S.Entry → K) (s : State R K) : State R K :=
  ⟨s.total, increment S layout rules weight s.before s.fresh⟩

/-- A cursor after one initial round and n more rounds. No round at all
has stage zero; an initial nullary rule need not read any seed. -/
def after (rules : List S.Entry) (seed : R → K) (weight : S.Entry → K) : Nat → State R K
  | 0 => start S rules seed weight
  | n+1 => advance S layout rules weight (after rules seed weight n)

theorem after_exact (rules : List S.Entry) (seed : R → K) (weight : S.Entry → K) (n : Nat) :
    let s := after S layout rules seed weight n
    s.before=S.kStage rules seed weight n ∧ s.total=S.kStage rules seed weight (n+1) := by
  induction n with
  | zero => exact ⟨rfl,by simp [after,start,State.total,System.kStage_succ,System.kStage_zero]⟩
  | succ n ih =>
    let s := after S layout rules seed weight n
    have olds : s.before=S.kStage rules seed weight n := ih.1
    have totals : s.total=S.kStage rules seed weight (n+1) := ih.2
    have oldStep : S.kStep rules seed weight s.before=s.total := by rw [olds,totals,System.kStage_succ]
    refine ⟨totals,?_⟩
    change s.total+increment S layout rules weight s.before s.fresh=S.kStage rules seed weight (n+1+1)
    rw [← oldStep,step_change,System.kStage_succ,← totals]; rfl

end Mettapedia.GSLT.Causality.ResourceInteraction.Deltas

