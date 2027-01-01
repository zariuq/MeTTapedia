module

public import Mettapedia.Languages.Lean.Spec.ProjectionInstances
public import Mettapedia.Languages.Lean.Spec.LevelEquality
import all Lean.Level

/-!
# Deciding projection permissions by zero support

All that matters for this question is where a level can vanish. If a
receiver can live in Prop, set the parameters needed for that to zero
and every other parameter in the field telescope to one. This single
assignment witnesses every possible violation in the telescope.

The executable criterion uses a sparse list of parameter positions.
It need not allocate an entry for every index below the greatest one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ProjectionSupport

open Lean4Lean (VLevel)
open FieldGuard (Pointwise)

variable {s f : VLevel} {ρ : List Nat} {n i : Nat}

/-- A successor is positive without inspecting its argument.
An imax vanishes exactly when its second operand vanishes. -/
def keys : VLevel → List Nat
  | .zero | .succ _ => []
  | .param i => [i]
  | .max a b => keys a ++ keys b
  | .imax _ b => keys b

theorem vanishes (u : VLevel) (ρ : List Nat) :
    u.eval ρ = 0 ↔ levelNeverZero u = false ∧ ∀ i ∈ keys u, ρ.getD i 0 = 0 := by
  induction u with
  | zero | param | succ => simp [keys,levelNeverZero,VLevel.eval]
  | max a b ha hb =>
    simp only [keys,levelNeverZero,VLevel.eval,Nat.max_eq_zero_iff,ha,hb,
      Bool.or_eq_false_iff,List.forall_mem_append]
    exact and_and_and_comm
  | imax a b _ hb =>
    rw [keys,levelNeverZero,← hb,VLevel.eval]
    by_cases zero : b.eval ρ = 0 <;> simp [Lean.Nat.imax,zero]

theorem bound (u : VLevel) (hit : i ∈ keys u) : i < u.bound := by
  induction u with
  | zero | succ => simp [keys] at hit
  | param j =>
    simp [keys] at hit
    subst i
    exact Nat.lt_succ_self _
  | max a b ha hb =>
    rw [keys,List.mem_append] at hit
    rcases hit with h | h
    · exact Nat.lt_of_lt_of_le (ha h) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (hb h) (Nat.le_max_right _ _)
  | imax a b _ hb =>
    exact Nat.lt_of_lt_of_le (hb hit) (Nat.le_max_right _ _)

def challenge (s : VLevel) (n : Nat) :=
  (List.range n).map (fun i => if i ∈ keys s then 0 else 1)

theorem at_challenge (s : VLevel) (n i : Nat) :
    (challenge s n).getD i 0 = 0 ↔ i ∈ keys s ∨ n ≤ i := by
  by_cases lt : i < n <;> by_cases hit : i ∈ keys s <;>
    simp [challenge,List.getD_eq_getElem?_getD,hit,lt,Nat.le_of_not_gt,Nat.not_le_of_lt]

theorem receiver (s : VLevel) (n : Nat) (openLevel : levelNeverZero s = false) :
    s.eval (challenge s n) = 0 :=
  (vanishes _ _).mpr ⟨openLevel,fun j hit => (at_challenge s n j).mpr (.inl hit)⟩

theorem single (wide : f.bound ≤ n) :
    Pointwise s f ↔ (s.eval (challenge s n) = 0 → f.eval (challenge s n) = 0) := by
  refine ⟨fun h => h _,fun h ρ atZero => ?_⟩
  obtain ⟨openLevel,all⟩ := (vanishes _ _).mp atZero
  obtain ⟨small,zeros⟩ := (vanishes _ _).mp (h (receiver s n openLevel))
  apply (vanishes _ _).mpr
  refine ⟨small,?_⟩
  intro i hit
  have inside := Nat.lt_of_lt_of_le (bound f hit) wide
  exact all i (((at_challenge _ _ _).mp (zeros i hit)).resolve_right (Nat.not_le_of_lt inside))

def allowed (s f : VLevel) :=
  levelNeverZero s || (!levelNeverZero f && (keys f).all (fun i => (keys s).contains i))

theorem allowed_iff (s f : VLevel) : allowed s f = true ↔ Pointwise s f := by
  simp only [allowed,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
    List.contains_iff_mem]
  constructor
  · rintro (positive|⟨small,included⟩) ρ atZero
    · exact (isNeverZero_of_levelNeverZero positive ρ atZero).elim
    · exact (vanishes _ _).mpr ⟨small, fun i h => ((vanishes _ _).mp atZero).2 i (included i h)⟩
  · intro ok
    cases may : levelNeverZero s with
    | true => exact .inl rfl
    | false =>
      obtain ⟨small,all⟩ := (vanishes _ _).mp (ok _ (receiver s f.bound may))
      refine .inr ⟨small,fun i h => ?_⟩
      exact ((at_challenge _ _ _).mp (all i h)).resolve_right (Nat.not_le_of_lt (bound f h))

theorem comparison (s f : VLevel) :
    allowed s f = true ↔ VLevel.imax f s ≈ VLevel.max f s :=
  (allowed_iff s f).trans FieldGuard.pointwise_iff

theorem instances (s f : VLevel) :
    allowed s f = true ↔
      ∀ us, projFieldAllowed .semEqZero (s.inst us) (f.inst us) :=
  (allowed_iff s f).trans FieldGuard.pointwise_iff_instances

theorem together (s : VLevel) (fields : List VLevel) (wide : ∀ f ∈ fields, f.bound ≤ n) :
    fields.all (allowed s) = true ↔
      (s.eval (challenge s n) = 0 → ∀ f ∈ fields, f.eval (challenge s n) = 0) := by
  rw [List.all_eq_true]
  constructor
  · intro each zero f mem
    exact (allowed_iff s f).mp (each f mem) _ zero
  · intro seen f mem
    exact (allowed_iff s f).mpr ((single (wide f mem)).mpr (fun eq => seen eq _ mem))

theorem separates :
    allowed (.param 0) (.imax (.succ (.succ .zero)) (.param 0)) = true ∧
    allowed (.param 0) (.param 1) = false ∧
    allowed (.param 0) (.succ .zero) = false ∧
    allowed (.imax (.param 1) (.param 0)) (.param 1) = false ∧
    allowed (.max (.param 1000000) (.param 0)) (.param 1000000) = true := by
  decide +kernel


/-- The guarded-maxima comparison and the direct support test have
independent recursions. They return the same answer for all inputs. -/
theorem reference (s f : VLevel) :
    let a := VLevel.imax f s
    let b := VLevel.max f s
    LevelEquality.same (max a.bound b.bound + 1) [] a b = allowed s f := by
  dsimp only
  apply Bool.eq_iff_iff.mpr
  rw [LevelEquality.same_iff,comparison]

theorem specializes (ok : allowed s f = true) (us : List VLevel) :
    allowed (s.inst us) (f.inst us) = true :=
  (allowed_iff _ _).mpr (((allowed_iff _ _).mp ok).inst us)

theorem maximal {P : VLevel → VLevel → Prop}
    (admissible : ∀ {s f}, P s f → projFieldAllowed .semEqZero s f)
    (stable : ∀ {s f}, P s f → ∀ us, P (s.inst us) (f.inst us))
    (ok : P s f) : allowed s f = true :=
  (allowed_iff _ _).mpr (FieldGuard.maximal admissible stable ok)

theorem declared {J JT : Block.Judgment} {old : InductDecl → Prop}
    {d : InductDecl} {marked : Bool} (well : Block.WF J old JT d marked)
    {t : InductiveType} {dc : Nat × Constructor} {x : Field}
    (atType : t ∈ d.types) (atCtor : dc ∈ d.ctors) (atField : x ∈ dc.2.fields)
    (us : List VLevel) :
    allowed (t.level.inst us) (x.level.inst us) = true ↔
      projFieldAllowed .semEqZero (t.level.inst us) (x.level.inst us) :=
  (allowed_iff _ _).trans (well.projection_stable atType atCtor atField us).symm

/-- A negative result has a common counterexample at every
sufficient width. Each parameter is zero or one in this witness. -/
theorem counterexample (failed : allowed s f = false) (wide : f.bound ≤ n) :
    let ρ := challenge s n
    s.eval ρ = 0 ∧ f.eval ρ ≠ 0 ∧ ∀ x ∈ ρ, x = 0 ∨ x = 1 := by
  have bad : ¬ Pointwise s f := by rw [← allowed_iff,failed]; decide
  rw [single wide] at bad
  dsimp only
  refine ⟨Classical.byContradiction (fun h => bad fun a => (h a).elim),fun eq => bad (fun _ => eq),?_⟩
  intro x mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  split <;> simp

end Mettapedia.Languages.Lean.Spec.ProjectionSupport
