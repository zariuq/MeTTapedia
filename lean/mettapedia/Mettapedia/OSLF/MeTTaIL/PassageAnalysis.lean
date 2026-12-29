module

public import Mettapedia.OSLF.MeTTaIL.PassageSubstitution

/-!
# Computing the domain of a passage

A binding occurrence determines a partial substitution plus the minimum
ambient range needed by the supplied arguments. The minimum disappears
when the caller supplies the extra scope of the actual arguments.
The more general case matters for comparing arbitrary passages.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.OccurrenceDependencies

open Syntax RuleBinding ReferenceStep

/-- The suffix of the assignment table has affine index action.
The minimum range is either zero or reaches a genuine ambient slot. -/
structure Analysis where
  source : ℕ
  target : ℕ
  threshold : ℕ
  action : PartialAssignment
  enough : threshold = 0 ∨ source < threshold
  ambient : ∀ i, source ≤ i → action.act (.bvar i) = some (.bvar (target + (i - source)))

namespace Analysis

def act (a : Analysis) (p : Pattern) : Option Pattern :=
  if a.threshold ≤ p.looseBVarRange then a.action.act p else none

def moving (d e : ℕ) : Analysis where
  source := d
  target := e
  threshold := 0
  action := PartialAssignment.movement d e
  enough := Or.inl rfl
  ambient _ h := PartialAssignment.movement_ambient e h

@[simp] theorem moving_act (d e : ℕ) (p : Pattern) :
    (moving d e).act p = moveBVars d e p := by
  simp [act, moving, PartialAssignment.movement_exact]

def minimum (d e : ℕ) (ys : List Pattern) (outer : ℕ) : ℕ :=
  if extraScope e ys ≤ outer then 0 else d + extraScope e ys

def applying (d e : ℕ) (indices : List ℕ) (ys : List Pattern) (outer : ℕ) : Analysis where
  source := d
  target := e
  threshold := minimum d e ys outer
  action := application d e indices ys
  enough := by unfold minimum; split <;> omega
  ambient _ h := application_ambient indices ys h

theorem extraScope_le (e : ℕ) (ys : List Pattern) (ambient : ℕ) :
    extraScope e ys ≤ ambient ↔ ∀ y ∈ ys, y.isWellScopedAt (e + ambient) = true := by
  induction ys with
  | nil => simp [extraScope]
  | cons y ys ih =>
    change max (y.looseBVarRange - e) (extraScope e ys) ≤ ambient ↔ _
    rw [max_le_iff, ih, List.forall_mem_cons, Pattern.isWellScopedAt_iff_looseBVarRange_le]
    exact and_congr_left' (by omega)

theorem minimum_le (d e : ℕ) (ys : List Pattern) (outer : ℕ) (p : Pattern) :
    minimum d e ys outer ≤ p.looseBVarRange ↔
      ∀ y ∈ ys, y.isWellScopedAt (e + max outer (p.looseBVarRange - d)) = true := by
  rw [← extraScope_le, minimum]
  split <;> omega

end Analysis

/-- A malformed binding spine or a missing output argument fails at
every input. Such a passage has no analysis. -/
def analyse : Passage → Option Analysis
  | .blocked => none
  | .keep => some (.moving 0 0)
  | .move d e => some (.moving d e)
  | .apply ds d xs e ys outer => do
    let indices ← variableSpine? d xs
    if indices.length = ds.length ∧ ys.length = ds.length then
      some (.applying d e indices ys outer)
    else none

def run (plan : Option Analysis) (p : Pattern) : Option Pattern := plan.bind (·.act p)

private theorem instance_requirements {v : ContextualValue} {a d : ℕ} {ys : List Pattern}
    {t : Pattern} (yes : instantiateValue? v a d ys = some t) :
    ys.length = v.dependencies.length ∧ ∀ y ∈ ys, y.isWellScopedAt (d + a) = true := by
  unfold instantiateValue? at yes
  split at yes
  · contradiction
  split at yes
  · contradiction
  rename_i length
  split at yes
  · contradiction
  split at yes
  · contradiction
  rename_i all
  exact ⟨by simpa using length, by simpa [List.all_eq_true] using all⟩

private theorem requires {ds : List TypeExpr} {xs ys : List Pattern} {d e outer : ℕ}
    {p q : Pattern} (yes : (Passage.apply ds d xs e ys outer).act p = some q) :
    ∃ indices, variableSpine? d xs = some indices ∧ indices.length = ds.length ∧
      ys.length = ds.length ∧ Analysis.minimum d e ys outer ≤ p.looseBVarRange := by
  obtain ⟨v,read,done⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨eq,_,⟨indices,spine,arity⟩,_⟩ := recoverValue?_instance read
  obtain ⟨width,fields⟩ := instance_requirements done
  have deps := congrArg ContextualValue.dependencies eq
  have context := congrArg ContextualValue.ambient eq
  refine ⟨indices,spine,arity,?_,(Analysis.minimum_le d e ys outer p).mpr ?_⟩
  · rw [width, deps]
  · rw [← show v.ambient = max outer (p.looseBVarRange - d) from context]
    exact fields

theorem analyse_exact (op : Passage) (p : Pattern) : run (analyse op) p = op.act p := by
  cases op with
  | blocked => rfl
  | keep => simp [run, analyse, moveBVars, Substitution.liftBVars_zero, Passage.act]
  | move d e => simp [run, analyse, Passage.act]
  | apply ds d xs e ys outer =>
    by_cases valid : ∃ indices, variableSpine? d xs = some indices ∧ indices.length = ds.length ∧
        ys.length = ds.length ∧ Analysis.minimum d e ys outer ≤ p.looseBVarRange
    · obtain ⟨indices,spine,arity,width,scope⟩ := valid
      simp only [analyse, spine, Option.bind_eq_bind, Option.bind_some, arity, width, and_self,
        ↓reduceIte, run, Analysis.act, Analysis.applying, scope]
      exact (passage_at spine arity width p ((Analysis.minimum_le _ _ _ _ _).mp scope)).symm
    · have failed : (Passage.apply ds d xs e ys outer).act p = none := by
        cases result : (Passage.apply ds d xs e ys outer).act p with
        | none => rfl
        | some _ => exact False.elim (valid (requires result))
      rw [failed]
      cases spine : variableSpine? d xs with
      | none => simp [analyse, spine, run]
      | some indices =>
        by_cases ok : indices.length = ds.length ∧ ys.length = ds.length
        · have no : ¬ Analysis.minimum d e ys outer ≤ p.looseBVarRange :=
            fun le => valid ⟨indices,spine,ok.1,ok.2,le⟩
          simp [analyse, run, spine, ok, Analysis.act, Analysis.applying, no]
        · simp [analyse, run, spine, ok]

/-- At these parameters the side condition on the range disappears. -/
theorem supplied_exact (d e : ℕ) (indices : List ℕ) (ys : List Pattern) (p : Pattern) :
    (Analysis.applying d e indices ys (extraScope e ys)).act p = (application d e indices ys).act p := by
  simp [Analysis.act, Analysis.applying, Analysis.minimum]

end Mettapedia.OSLF.MeTTaIL.OccurrenceDependencies
