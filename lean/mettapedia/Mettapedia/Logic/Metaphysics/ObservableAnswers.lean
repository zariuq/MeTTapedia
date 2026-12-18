module

public import Mettapedia.Logic.Metaphysics.ObserverEvents
public import Mathlib.Topology.Clopen
public import Mettapedia.Logic.TheoryModel.DisjunctiveAnswers

/-!
# When every justified finite disjunction admits a witness program

A caller conditions on a finite report prefix. A finite set of candidate
answers is known to cover the remaining worlds. The requested program
can inspect further reports before committing to one accepted answer.
A particular program can always ignore extra information; the class of
covering menus can change when a new observation is available.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.Ultrainfinite.DisjunctiveReports

open Mettapedia.Logic.TheoryModel DisjunctiveAnswers
open Set

abbrev Report := ℕ → Bool
variable {X A : Type*}
variable (m : X → Report) (sat : X → A → Prop)

def fibre (x : X) := {y | m y = m x}

def context (n : ℕ) (x : X) := {y | depth n (m y) = depth n (m x)}

def extracts :=
  ∀ (n : ℕ) (x : X) (S : Set A), S.Finite → covers sat (context m n x) S →
    ∃ d : DecisionTree A, ∀ y ∈ context m n x, d.run (m y) ∈ S ∧ sat y (d.run (m y))

variable {m sat}

theorem obstruction (h : extracts m sat) {n : ℕ} {x : X} {S : Set A}
    (fin : S.Finite) (hit : covers sat (context m n x) S) :
    certainMember sat (fibre m x) S := by
  obtain ⟨d,works⟩ := h n x S fin hit
  refine ⟨_,(works x rfl).1,?_⟩
  intro y same
  have e : m y = m x := same
  exact e ▸ (works y (congrArg (depth n) e)).2

variable [TopologicalSpace X]

theorem closed (hm : Continuous m) (n : ℕ) (x : X) :
    IsClosed (context m n x) :=
  isClosed_singleton.preimage ((continuous_depth n).comp hm)

theorem covered_open (op : ∀ a, IsOpen {w | sat w a}) (S : Set A) :
    IsOpen {w | ∃ a ∈ S, sat w a} := by
  have e : {w | ∃ a ∈ S, sat w a} = ⋃ a ∈ S, {w | sat w a} := by ext; simp
  rw [e]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => op _

variable [CompactSpace X] [Nonempty A]

theorem extracts_iff (hm : Continuous m) (op : ∀ a, IsOpen {w | sat w a}) :
    extracts m sat ↔ ∀ x, disjunctionProperty sat (fibre m x) := by
  constructor
  · intro programs x S fin hit
    obtain ⟨n,ok⟩ := Reports.finite_evidence hm (covered_open op S)
      (x := x) (fun y e => hit y e)
    exact obstruction programs (n := n) fin ok
  intro all n x S fin valid
  let R (y : X) (a : A) := y ∈ context m n x → a ∈ S ∧ sat y a
  have opened (a : A) : IsOpen {y | R y a} := by
    have comp := (closed hm n x).isOpen_compl
    by_cases mem : a ∈ S
    · have eq : {y | R y a} = (context m n x)ᶜ ∪ {w | sat w a} := by
        ext w
        simp [R,mem,imp_iff_not_or]
      rw [eq]
      exact comp.union (op _)
    simpa [R,mem,compl_def] using comp
  have common (z : X) : ∃ a, ∀ y, m y = m z → R y a := by
    have here (y : X) (e : m y = m z) : y ∈ context m n x ↔ z ∈ context m n x := by
      simp only [context,mem_ofPred_eq,e]
    by_cases hz : z ∈ context m n x
    · obtain ⟨a,ma,ok⟩ := all z _ fin (fun y e => valid y ((here y e).mpr hz))
      exact ⟨a,fun y eq _ => ⟨ma,ok eq⟩⟩
    exact ⟨Classical.arbitrary A,fun y eq e => (hz ((here y eq).mp e)).elim⟩
  exact (Reports.selection_open_iff hm opened).mpr common

theorem materialization (hm : Continuous m) (op : ∀ a, IsOpen {w | sat w a}) :
    extracts m sat ↔ ∀ x, materializable sat (fibre m x) := by
  rw [extracts_iff hm op]
  exact forall_congr' fun x =>
    compact_iff (show IsClosed (fibre m x) from isClosed_singleton.preimage hm).isCompact op

/-- Adding the result of a yes/no question. The other addresses retain
their answers at even positions. -/
noncomputable def announce (m : X → Report) (U : Set X) :=
  Reports.pool m fun w _ => U.boolIndicator w

omit [CompactSpace X] in
theorem announce_continuous (hm : Continuous m) {U : Set X} (hu : IsClopen U) :
    Continuous (announce m U) := by
  apply continuous_pi
  intro i
  unfold announce Reports.pool
  cases Equiv.natSumNatEquivNat.symm i with
  | inl k => exact (continuous_apply k).comp hm
  | inr _ => exact (continuous_boolIndicator_iff_isClopen _).mpr hu

def robust (m : X → Report) (sat : X → A → Prop) :=
  ∀ n : X → Report, Continuous n → (∀ x y, n x = n y → m x = m y) → extracts n sat

omit [TopologicalSpace X] [CompactSpace X] [Nonempty A] in
theorem announce_eq {x y : X} {U : Set X} (hx : x ∈ U) (hy : y ∈ U) (eq : m x = m y) :
    announce m U x = announce m U y := by
  apply (Reports.pool_eq_iff ..).mpr
  exact ⟨eq,funext fun _ => ((U.mem_iff_boolIndicator x).mp hx).trans
    ((U.mem_iff_boolIndicator y).mp hy).symm⟩

omit [TopologicalSpace X] [CompactSpace X] [Nonempty A] in
/-- A single extra bit reporting that at least one of two replies works
exposes any crossing. On the yes side this message does not say which. -/
theorem one_bit {x : X} (bad : ¬ nested sat (fibre m x)) :
    ∃ a b, ¬ extracts (announce m ({w | sat w a} ∪ {w | sat w b})) sat := by
  obtain ⟨u,hu,v,hv,a,b,ua,va,vb,ub⟩ := crossing bad
  let U := {w | sat w a} ∪ {w | sat w b}
  have inu : u ∈ U := Or.inl ua
  have inv : v ∈ U := Or.inr vb
  have same : announce m U v = announce m U u :=
    announce_eq inv inu ((show m v = m x from hv).trans (show m u = m x from hu).symm)
  have cover : covers sat (context (announce m U) 2 u) {a,b} := by
    intro w e
    have read := depth_eq_depth_iff.mp
      (show depth 2 (announce m U w) = depth 2 (announce m U u) from e) (2*0+1) (by decide)
    simp only [announce,Reports.pool_right] at read
    have mem : w ∈ U := (U.mem_iff_boolIndicator w).mpr (read.trans
      ((U.mem_iff_boolIndicator u).mp inu))
    exact mem.elim (fun h => ⟨a,by simp,h⟩) (fun h => ⟨b,by simp,h⟩)
  refine ⟨a,b,?_⟩
  intro choose
  obtain ⟨c,mc,valid⟩ := obstruction choose (by simp) cover
  rcases mc with rfl|rfl
  · exact va (valid same)
  exact ub (valid (show u ∈ fibre (announce m U) u from rfl))

theorem robust_iff (hm : Continuous m) (test : ∀ a, IsClopen {w | sat w a}) :
    robust m sat ↔ ∀ x, nested sat (fibre m x) := by
  constructor
  · intro good x
    by_contra no
    obtain ⟨a,b,bad⟩ := one_bit no
    exact bad (good _ (announce_continuous hm ((test a).union (test b)))
      (fun x y h => ((Reports.pool_eq_iff ..).mp h).1))
  intro chain n hn more
  apply (extracts_iff hn (fun a => (test a).isOpen)).mpr
  intro x
  exact (hereditary_iff sat _).mpr (chain x) _ (fun y e => more y x e) ⟨x,rfl⟩

namespace Three

def accepts (w : Fin 3) (a : ℕ) := a = 0 ∨ a = w.val

def blind (_ : Fin 3) : Report := fun _ => false
def available (w : Fin 3) : Report := fun _ => decide (w ≠ 0)
def identity (w : Fin 3) : Report := fun i => decide (w.val = i)

theorem before : extracts blind accepts := by
  intro n x S _ valid
  obtain ⟨a,ma,ok⟩ := valid 0 rfl
  have eq : a = 0 := ok.elim id id
  subst a
  exact ⟨.answer 0,fun _ _ => ⟨ma,Or.inl rfl⟩⟩

theorem both : covers accepts (context available 1 1) {1,2} := by
  intro w e
  have bit := depth_eq_depth_iff.mp
    (show depth 1 (available w) = depth 1 (available 1) from e) 0 (by decide)
  fin_cases w
  · contradiction
  · exact ⟨1,by simp,Or.inr rfl⟩
  exact ⟨2,by simp,Or.inr rfl⟩

theorem after : ¬ extracts available accepts := by
  intro able
  obtain ⟨a,ma,v⟩ := obstruction able (by simp) both
  rcases ma with rfl|rfl
  · exact (by unfold accepts; decide : ¬ accepts 2 1) (v (show 2 ∈ fibre available 1 from rfl))
  exact (by unfold accepts; decide : ¬ accepts 1 2) (v (show 1 ∈ fibre available 1 from rfl))

theorem reveals {x y : Fin 3} (same : identity x = identity y) : x = y := by
  have e := congrFun same y.val
  apply Fin.ext
  simpa [identity] using e

theorem restored : robust identity accepts := by
  apply (robust_iff continuous_of_discreteTopology (fun a =>
    ⟨isClosed_discrete _,isOpen_discrete _⟩)).mpr
  intro x y hy z hz
  obtain rfl := reveals (show identity y = identity x from hy)
  obtain rfl := reveals (show identity z = identity y from hz)
  exact Or.inl Subset.rfl

end Three

end Mettapedia.Logic.Metaphysics.Ultrainfinite.DisjunctiveReports
