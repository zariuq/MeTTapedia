module

public import Mettapedia.OSLF.MeTTaIL.PartialOccurrenceSubstitution

/-!
# An addressed use is a partial simultaneous substitution

Recovering a variable at its binding occurrence can discard precisely
the binders not named by its arguments. The resulting use has one
partial substitution for every input, regardless of the size of the
ambient context needed by that input. The output arguments can be
arbitrary scoped terms. Only the arguments being inverted must be
distinct local variables.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.OccurrenceDependencies

open Syntax ContextSubstitution RuleBinding
open ReferenceStep (Passage)

variable {ds : List TypeExpr} {xs ys : List Pattern} {is : List ℕ}
    {d e m outer : ℕ}

/-- An index is either ambient or among the explicitly supplied locals. -/
def accessible (d : ℕ) (is : List ℕ) (i : ℕ) : Bool := decide (d ≤ i ∨ i ∈ is)

/-- The failed lookup in the inverse map uses an out-of-scope index.
It can never be confused with the omitted local in the forward map. -/
theorem inverse_at (spine : variableSpine? d xs = some is)
    (arity : is.length = ds.length) (m i : ℕ) :
    substitute (occurrenceAssignment ds.length d xs)
        (recoveryAssignment d ds.length m is i) = .bvar i ↔ accessible d is i := by
  obtain ⟨rfl, _, _⟩ := variableSpine?_arguments spine
  by_cases inside : i < d
  · by_cases used : i ∈ is
    · have h := List.idxOf_lt_length_of_mem used
      simp only [recoveryAssignment, inside, used, ↓reduceIte, substitute, occurrenceAssignment,
        ite_eq_left (show is.idxOf i < ds.length by omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
      simp [List.getElem_idxOf h, accessible, used]
    · simp [recoveryAssignment, inside, used, substitute, occurrenceAssignment, accessible]
      omega
  · simp [recoveryAssignment, inside, substitute, occurrenceAssignment, accessible, Nat.le_of_not_gt inside]

def recoverBody (d n m : ℕ) (is : List ℕ) (p : Pattern) : Pattern :=
  substitute (recoveryAssignment d n m is) p

theorem reconstructed_iff (spine : variableSpine? d xs = some is)
    (arity : is.length = ds.length) (m : ℕ) (p : Pattern) :
    substitute (occurrenceAssignment ds.length d xs) (recoverBody d ds.length m is p) = p ↔
      (reads p).all (accessible d is) := by
  rw [recoverBody, substitute_comp, List.all_eq_true]
  have h := substitute_eq_iff
    (fun i => substitute (occurrenceAssignment ds.length d xs) (recoveryAssignment d ds.length m is i))
    Pattern.bvar p
  rw [substitute_id] at h
  rw [h]
  exact forall₂_congr fun i _ => inverse_at spine arity m i

theorem recover_exact (spine : variableSpine? d xs = some is)
    (arity : is.length = ds.length) (p : Pattern)
    (fits : p.isWellScopedAt (d + m) = true) :
    recoverValue? ds m d xs p =
      if (reads p).all (accessible d is) then some ⟨ds,m,recoverBody d ds.length m is p⟩
      else none := by
  split
  · rename_i ok
    have produced := (reconstructed_iff spine arity m p).mpr ok
    have bounded := isWellScopedAt_of_substitute_occurrenceAssignment (dependencies := ds.length)
      (depth := d) (ambient := m) (arguments := xs) (binders := 0)
      (body := recoverBody d ds.length m is p) (by simpa only [lift_zero, produced, Nat.add_zero] using fits)
    have back := recoverValue?_substitute spine arity bounded
    rwa [produced] at back
  · rename_i failed
    cases h : recoverValue? ds m d xs p with
    | none => rfl
    | some v =>
      obtain ⟨_, _, _, forward⟩ := recoverValue?_instance h
      have body : v.body = recoverBody d ds.length m is p := by
        simp only [recoverValue?, fits, Bool.not_true, Bool.false_eq_true, ↓reduceIte, spine,
          Option.bind_eq_bind, Option.bind_some, arity, bne_self_eq_false] at h
        split at h
        · cases h
          rfl
        · contradiction
      exact False.elim (failed ((reconstructed_iff spine arity m p).mp (body ▸ forward)))

/-- The target uses the actual terms at its ports. They can identify
two arguments or introduce an arbitrary constructor. -/
theorem instantiate_exact {body : Pattern}
    (bounded : body.isWellScopedAt (ds.length + m) = true)
    (width : ys.length = ds.length)
    (ysScoped : ∀ y ∈ ys, y.isWellScopedAt (e + m) = true) :
    instantiateValue? ⟨ds,m,body⟩ m e ys =
      some (substitute (occurrenceAssignment ds.length e ys) body) := by
  have output : (substitute (occurrenceAssignment ds.length e ys) body).isWellScopedAt (e + m) = true := by
    refine substitute_wellScoped (source := ds.length + m) ?_ bounded
    intro i hi
    rw [occurrenceAssignment]
    split
    · rename_i h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < ys.length by omega), Option.getD_some]
      exact ysScoped _ (List.getElem_mem _)
    · simp only [Pattern.isWellScopedAt, decide_eq_true_eq]
      omega
  have actual := List.all_eq_true.mpr ysScoped
  simp only [instantiateValue?, width, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    bounded, Bool.not_true, actual, output]

/-- At every selected index the sentinel of the recovery map is
irrelevant. Use zero outside the domain to make a single table. -/
def application (d e : ℕ) (is : List ℕ) (ys : List Pattern) : PartialAssignment where
  allowed := accessible d is
  image i := substitute (occurrenceAssignment is.length e ys)
    (recoveryAssignment d is.length 0 is i)

theorem application_ambient (is : List ℕ) (ys : List Pattern) {i : ℕ} (ambient : d ≤ i) :
    (application d e is ys).act (.bvar i) = some (.bvar (e + (i - d))) := by
  rw [PartialAssignment.act_bvar]
  simp [application, accessible, ambient, recoveryAssignment, Nat.not_lt_of_ge ambient,
    substitute, occurrenceAssignment]

theorem passage_at (spine : variableSpine? d xs = some is)
    (arity : is.length = ds.length) (width : ys.length = ds.length)
    (p : Pattern)
    (ysScoped : ∀ y ∈ ys, y.isWellScopedAt (e + max outer (p.looseBVarRange - d)) = true) :
    (Passage.apply ds d xs e ys outer).act p = (application d e is ys).act p := by
  let m := max outer (p.looseBVarRange - d)
  have fits : p.isWellScopedAt (d + m) = true :=
    (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by unfold m; omega)
  rw [Passage.act, recover_exact spine arity p fits, PartialAssignment.act]
  by_cases h : (reads p).all (accessible d is) = true
  · have produced := (reconstructed_iff spine arity m p).mpr h
    have bounded := isWellScopedAt_of_substitute_occurrenceAssignment (dependencies := ds.length)
      (depth := d) (ambient := m) (arguments := xs) (binders := 0)
      (body := recoverBody d ds.length m is p) (by simpa only [lift_zero, produced, Nat.add_zero] using fits)
    simp only [application, h, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
    rw [instantiate_exact bounded width ysScoped, recoverBody, substitute_comp]
    apply congrArg some
    apply (substitute_eq_iff _ _ p).mpr
    intro i hi
    have ok : d ≤ i ∨ i ∈ is := of_decide_eq_true (List.all_eq_true.mp h i hi)
    rw [arity]
    rcases ok with right | selected
    · simp [recoveryAssignment, Nat.not_lt_of_ge right]
    · simp [recoveryAssignment, selected]
  · simp only [application, h, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_none]

theorem passage_application (spine : variableSpine? d xs = some is)
    (arity : is.length = ds.length) (width : ys.length = ds.length)
    (ysScoped : ∀ y ∈ ys, y.isWellScopedAt (e + outer) = true) (p : Pattern) :
    (Passage.apply ds d xs e ys outer).act p = (application d e is ys).act p :=
  passage_at spine arity width p
    (fun y mem => ScopedPattern.isWellScopedAt_mono (ysScoped y mem) (Nat.add_le_add_left (le_max_left _ _) _))

end Mettapedia.OSLF.MeTTaIL.OccurrenceDependencies
