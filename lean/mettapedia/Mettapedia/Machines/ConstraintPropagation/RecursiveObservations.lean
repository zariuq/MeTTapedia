module

public import Mettapedia.Logic.ASP.WellFounded
public import Mettapedia.Machines.ConstraintPropagation.OrderedAnswers

/-!
# Recursive observations of a fixed family of guarded outcomes

A decision may test the very head whose support it defines. Expanding
every accepting path gives an ordinary ground normal program. Naming
each subtree instead gives at most two defining rules per distinct
decision. Its low branch tests absence of the question and its high
branch tests presence. Each branch uses its child positively.

The two translations agree at both bounds of the well-founded model.
The family of contributions must already be fixed. Discovering new
positive contributions can change the decisions themselves.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.RecursiveObservations

open Mettapedia.Logic.ASP AFT AFT.Approx OrderedAnswers

variable {A : Type*}

abbrev Specification (A : Type*) := List (A × Decision A)
abbrev Atom (A : Type*) := A ⊕ Decision A

/-- In a reduct, positive questions use the growing consequence set.
Negative questions use the fixed assumption. -/
def holds (I N : Set A) : Decision A → Prop
  | .accept => True
  | .reject => False
  | .ask a lo hi => (a ∉ N ∧ holds I N lo) ∨ (a ∈ I ∧ holds I N hi)

theorem holds_resolved (I : Set A) [DecidablePred (· ∈ I)] (d : Decision A) :
    holds I I d ↔ decideAt (fun a => decide (a ∈ I)) d = true := by
  induction d with
  | accept => simp [holds, decideAt]
  | reject => simp [holds, decideAt]
  | ask a lo hi low high =>
    by_cases h : a ∈ I <;> simp [holds, decideAt, h, low, high]

/-- Accumulate the literals seen along one path. -/
def paths (h : A) (pos neg : List A) : Decision A → Program A
  | .accept => [⟨h,pos,neg⟩]
  | .reject => []
  | .ask a lo hi => paths h pos (a :: neg) lo ++ paths h (a :: pos) neg hi

theorem path_step (h : A) (pos neg : List A) (d : Decision A) (I N : Set A) (a : A) :
    a ∈ (paths h pos neg d).step I N ↔
      h = a ∧ (Rule.mk h pos neg).Holds I N ∧ holds I N d := by
  induction d generalizing pos neg with
  | accept => simp [Program.step, paths, holds]
  | reject => simp [Program.step, paths, holds]
  | ask q lo hi low high =>
    have split (p r : Program A) :
        a ∈ (p ++ r).step I N ↔ a ∈ p.step I N ∨ a ∈ r.step I N := by
      simp [Program.step, or_and_right, exists_or]
    rw [paths, split, low, high, holds]
    simp only [Rule.Holds, List.forall_mem_cons]
    tauto

def expanded (P : Specification A) : Program A :=
  P.flatMap fun r => paths r.1 [] [] r.2

theorem expanded_step (P : Specification A) (I N : Set A) (a : A) :
    a ∈ (expanded P).step I N ↔ ∃ d, (a,d) ∈ P ∧ holds I N d := by
  constructor
  · rintro ⟨r, hr, head, body⟩
    obtain ⟨⟨h,d⟩, hd, member⟩ := List.mem_flatMap.mp hr
    obtain ⟨rfl, _, proof⟩ := (path_step h [] [] d I N a).mp ⟨r,member,head,body⟩
    exact ⟨d,hd,proof⟩
  · rintro ⟨d,hd,proof⟩
    obtain ⟨r,hr,head,body⟩ :=
      (path_step a [] [] d I N a).mpr ⟨rfl,by simp [Rule.Holds],proof⟩
    exact ⟨r, List.mem_flatMap.mpr ⟨(a,d),hd,hr⟩,head,body⟩

def subtrees : Decision A → List (Decision A)
  | .accept => [.accept]
  | .reject => [.reject]
  | .ask a lo hi => .ask a lo hi :: (subtrees lo ++ subtrees hi)

theorem root_mem (d : Decision A) : d ∈ subtrees d := by cases d <;> simp [subtrees]

def clauses : Decision A → Program (Atom A)
  | .accept => [⟨.inr .accept, [], []⟩]
  | .reject => []
  | .ask a lo hi =>
    [⟨.inr (.ask a lo hi), [.inr lo], [.inl a]⟩,
     ⟨.inr (.ask a lo hi), [.inl a, .inr hi], []⟩]

def names (P : Specification A) := P.flatMap fun r => subtrees r.2

def shared (P : Specification A) : Program (Atom A) :=
  P.map (fun r => ⟨.inl r.1, [.inr r.2], []⟩) ++ (names P).flatMap clauses

def project (I : Set (Atom A)) : Set A := {a | Sum.inl a ∈ I}

def branch (I N : Set (Atom A)) : Decision A → Prop
  | .accept => True
  | .reject => False
  | .ask a lo hi =>
    (Sum.inl a ∉ N ∧ Sum.inr lo ∈ I) ∨ (Sum.inl a ∈ I ∧ Sum.inr hi ∈ I)

theorem local_step (I N : Set (Atom A)) (d : Decision A) (x : Atom A) :
    x ∈ (clauses d).step I N ↔ Sum.inr d = x ∧ branch I N d := by
  cases d <;> simp [clauses, Program.step, Rule.Holds, branch, or_and_right, exists_or] <;> tauto

theorem shared_step (P : Specification A) (I N : Set (Atom A)) (x : Atom A) :
    x ∈ (shared P).step I N ↔
      (∃ h d, (h,d) ∈ P ∧ Sum.inl h = x ∧ Sum.inr d ∈ I) ∨
      (∃ d ∈ names P, Sum.inr d = x ∧ branch I N d) := by
  constructor
  · rintro ⟨r,hr,head,body⟩
    rcases List.mem_append.mp hr with original | aux
    · obtain ⟨⟨h,d⟩,hd,rfl⟩ := List.mem_map.mp original
      exact .inl ⟨h,d,hd,head,body.1 _ (by simp)⟩
    · obtain ⟨d,hd,member⟩ := List.mem_flatMap.mp aux
      exact .inr ⟨d,hd,(local_step I N d x).mp ⟨r,member,head,body⟩⟩
  · rintro (⟨h,d,hd,head,body⟩ | ⟨d,hd,localRule⟩)
    · exact ⟨⟨.inl h,[.inr d],[]⟩,
        List.mem_append.mpr (.inl (List.mem_map.mpr ⟨(h,d),hd,rfl⟩)),head,
        by simpa [Rule.Holds] using body⟩
    · obtain ⟨r,hr,head,body⟩ := (local_step I N d x).mpr localRule
      exact ⟨r,List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨d,hd,hr⟩)),head,body⟩

theorem head_step (P : Specification A) (I N : Set (Atom A)) (a : A) :
    Sum.inl a ∈ (shared P).step I N ↔ ∃ d, (a,d) ∈ P ∧ Sum.inr d ∈ I := by
  rw [shared_step]
  simp

theorem name_step (P : Specification A) (I N : Set (Atom A)) (d : Decision A) :
    Sum.inr d ∈ (shared P).step I N ↔ d ∈ names P ∧ branch I N d := by
  rw [shared_step]
  simp

/-- The value of each named decision is determined at any positive
fixed point, including in the presence of recursive heads. -/
theorem name_fixed (P : Specification A) (I N : Set (Atom A))
    (fixed : (shared P).step I N = I) (d : Decision A)
    (used : ∀ e ∈ subtrees d, e ∈ names P) :
    Sum.inr d ∈ I ↔ holds (project I) (project N) d := by
  have eq (e : Decision A) (he : e ∈ names P) :
      Sum.inr e ∈ I ↔ branch I N e := by
    have h := name_step P I N e
    rwa [fixed, and_iff_right he] at h
  induction d with
  | accept => exact eq _ (used _ (root_mem _))
  | reject => exact eq _ (used _ (root_mem _))
  | ask a lo hi low high =>
    have l := low fun t ht => used t (List.mem_cons_of_mem _ (List.mem_append_left _ ht))
    have h := high fun t ht => used t (List.mem_cons_of_mem _ (List.mem_append_right _ ht))
    rw [eq _ (used _ (root_mem _)), branch, holds]
    exact or_congr (and_congr_right (fun _ => l)) (and_congr_right (fun _ => h))

theorem project_fixed (P : Specification A) (I N : Set (Atom A))
    (fixed : (shared P).step I N = I) :
    (expanded P).step (project I) (project N) = project I := by
  ext a
  have eq := head_step P I N a
  rw [fixed] at eq
  change a ∈ (expanded P).step (project I) (project N) ↔ Sum.inl a ∈ I
  rw [eq, expanded_step]
  apply exists_congr
  intro d
  exact and_congr_right fun hd =>
    (name_fixed P I N fixed d (fun t ht => List.mem_flatMap.mpr ⟨(a,d),hd,ht⟩)).symm

def interpret (I N : Set A) : Set (Atom A) :=
  {x | match x with
        | .inl a => a ∈ I
        | .inr d => holds I N d}

theorem interpret_pre (P : Specification A) (I : Set A) (N : Set (Atom A))
    (closed : (expanded P).step I (project N) ⊆ I) :
    (shared P).step (interpret I (project N)) N ⊆ interpret I (project N) := by
  intro x hx
  cases x with
  | inl a =>
    obtain ⟨d,hd,proof⟩ := (head_step P _ _ _).mp hx
    exact closed ((expanded_step P _ _ a).mpr ⟨d,hd,proof⟩)
  | inr d =>
    have proof := ((name_step P _ _ _).mp hx).2
    cases d <;> exact proof

/-- Inconsistent guesses for the auxiliary atoms are allowed. The
least positive closure for each reduct recovers the original heads. -/
theorem project_reduct (P : Specification A) (N : Set (Atom A)) :
    project ((shared P).glOp N) = (expanded P).glOp (project N) := by
  apply Set.Subset.antisymm
  · have upper := interpret_pre P _ N ((expanded P).glOp_fixed (project N)).subset
    have least : (shared P).glOp N ⊆ interpret ((expanded P).glOp (project N)) (project N) :=
      OrderHom.lfp_le ((shared P).reductOp N) upper
    exact fun a ha => least (a := Sum.inl a) ha
  · exact OrderHom.lfp_le_fixed ((expanded P).reductOp (project N))
      (project_fixed P _ N ((shared P).glOp_fixed N))

theorem reduct_congr (P : Specification A) {N M : Set (Atom A)}
    (same : project N = project M) :
    (shared P).glOp N = (shared P).glOp M := by
  have step : (shared P).reductOp N = (shared P).reductOp M := by
    ext I x
    rw [Program.reductOp_apply, Program.reductOp_apply, shared_step, shared_step]
    have eq (d : Decision A) : branch I N d ↔ branch I M d := by
      cases d with
      | accept | reject => rfl
      | ask a lo hi =>
        have h : Sum.inl a ∈ N ↔ Sum.inl a ∈ M :=
          Set.ext_iff.mp same a
        simp only [branch,h]
    simp only [eq]
  exact congrArg OrderHom.lfp step

def liftAnswers (I : Set A) : Set (Atom A) := Sum.inl '' I

@[simp] theorem project_lift (I : Set A) : project (liftAnswers I) = I := by
  ext a
  simp [project, liftAnswers]

theorem project_mono {I J : Set (Atom A)} (sub : I ⊆ J) : project I ⊆ project J :=
  fun _ h => sub h

/-- Each model gives a fixed pair for the other stable revision.
Leastness in the precision order gives both inclusions at once. -/
theorem wellFounded_shared (P : Specification A) :
    project (shared P).wellFoundedModel.lower = (expanded P).wellFoundedModel.lower ∧
    project (shared P).wellFoundedModel.upper = (expanded P).wellFoundedModel.upper := by
  let Q := shared P
  let R := expanded P
  have lower (N : Set (Atom A)) : project (Q.glOp N) = R.glOp (project N) :=
    project_reduct P N
  have small : R.wellFoundedModel ≤ mk (project Q.wellFoundedModel.lower)
      (project Q.wellFoundedModel.upper) := by
    apply OrderHom.lfp_le_fixed
    rw [Program.stableOp_fitting, lower_mk, upper_mk, ← lower, ← lower,
      Q.wellFoundedModel_lower, Q.wellFoundedModel_upper]
  let L := Q.glOp (liftAnswers R.wellFoundedModel.upper)
  let U := Q.glOp (liftAnswers R.wellFoundedModel.lower)
  have low : project L = R.wellFoundedModel.lower := by
    unfold L
    rw [lower, project_lift, R.wellFoundedModel_lower]
  have high : project U = R.wellFoundedModel.upper := by
    unfold U
    rw [lower, project_lift, R.wellFoundedModel_upper]
  have lu : Q.glOp U = L := reduct_congr P (by rw [high, project_lift])
  have ul : Q.glOp L = U := reduct_congr P (by rw [low, project_lift])
  have large : Q.wellFoundedModel ≤ mk L U := by
    apply OrderHom.lfp_le_fixed
    rw [Program.stableOp_fitting, lower_mk, upper_mk, lu, ul]
  rw [Approx.le_iff, lower_mk, upper_mk] at small large
  exact ⟨Set.Subset.antisymm ((project_mono large.1).trans low.subset) small.1,
         Set.Subset.antisymm small.2 (high.symm.subset.trans (project_mono large.2))⟩

namespace Threshold

inductive Label where
  | test
  | base
  | extra
  deriving DecidableEq

open Label OrderDual

/-- The first value wins when the test succeeds. The extra contributions
are present exactly when the test fails. -/
def family (observe : Decision Label) : Specification Label :=
  [(test,observe), (base,.ask test .reject .accept), (extra,.ask test .accept .reject)]

/-- Eliminate an observation that cannot distinguish the two outcomes. -/
def select (low high : Bool) : Decision Label :=
  match low, high with
  | true, true => .accept
  | false, false => .reject
  | true, false => .ask base .reject .accept
  | false, true => .ask extra .reject .accept

def world (b : Bool) : Label → Bool
  | test | base => b
  | extra => !b

theorem selected_test {V : Type*} (q : V → Bool) (x y : V) (b : Bool) :
    decideAt (world b) (select (q x) (q y)) = q (if b then x else y) := by
  cases b <;> cases low : q x <;> cases high : q y <;>
    simp [select, decideAt, world, low, high]

def program (lo hi cutoff : Nat) : Specification Label :=
  family (select (decide (cutoff ≤ lo)) (decide (cutoff ≤ hi)))

def bounds (spec : Specification Label) : Approx (Set Label) :=
  mk (project (shared spec).wellFoundedModel.lower)
    (project (shared spec).wellFoundedModel.upper)

theorem bounds_of (spec : Specification Label) (L U : Finset Label)
    (low : (expanded spec).wellFoundedFin.1 = L)
    (high : ofDual (expanded spec).wellFoundedFin.2 = U) : bounds spec = mk ↑L ↑U := by
  rw [bounds, (wellFounded_shared spec).1, (wellFounded_shared spec).2,
      ← Program.coe_wellFoundedFin, Program.FinApprox.toApprox, low, high]
  rfl

set_option maxRecDepth 4096 in
theorem all_pass {lo hi cutoff : Nat} (ordered : lo ≤ hi) (accepted : cutoff ≤ lo) :
    bounds (program lo hi cutoff) = exact ↑({test,base} : Finset Label) := by
  simp only [program, decide_eq_true accepted, decide_eq_true (accepted.trans ordered), exact]
  apply bounds_of <;> decide

theorem all_fail {lo hi cutoff : Nat} (ordered : lo ≤ hi) (rejected : hi < cutoff) :
    bounds (program lo hi cutoff) = exact ↑({extra} : Finset Label) := by
  simp only [program, decide_eq_false (not_le.mpr rejected),
    decide_eq_false (not_le.mpr (lt_of_le_of_lt ordered rejected)), exact]
  apply bounds_of <;> decide

theorem straddles {lo hi cutoff : Nat} (below : lo < cutoff) (above : cutoff ≤ hi) :
    bounds (program lo hi cutoff) = mk ↑(∅ : Finset Label) ↑({test,base,extra} : Finset Label) := by
  simp only [program, decide_eq_false (not_le.mpr below), decide_eq_true above]
  apply bounds_of <;> decide

/-- Even when every outcome passes, treating the two alternatives as
independent proofs can leave the very same observation undecided. -/
theorem uncombined_is_weaker :
    let raw := family (.ask base (.ask extra .reject .accept) .accept)
    (∀ b, decideAt (world b) (.ask base (.ask extra .reject .accept) .accept) = true) ∧
      test ∉ (bounds raw).lower ∧ test ∈ (bounds raw).upper := by
  intro raw
  have b : bounds raw = mk ↑(∅ : Finset Label) ↑({test,base,extra} : Finset Label) := by
    unfold raw
    apply bounds_of <;> decide
  rw [b]
  constructor
  · intro v
    cases v <;> rfl
  · simp

end Threshold

end Mettapedia.Machines.ConstraintPropagation.RecursiveObservations
