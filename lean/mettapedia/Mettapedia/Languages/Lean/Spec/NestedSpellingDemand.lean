module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecordReadback

/-!
# When the computational term supplies the public spelling

The public record does not observe the name or kind of a binder.
It does observe every metadata wrapper and the nondependency of a let.
The summary below can either count all lets conservatively or distinguish
just the ones that change the public term. Neither policy is a license to
use the computational term as the key for discovering a nested family.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Term

open Lean4Lean (VLevel)

/-- Restore the canonical spelling of an expression that was used for typing. -/
def ordinary : Expr → Term
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const n ls => .const n ls
  | .lit v => .lit v
  | .app f a => .app (ordinary f) (ordinary a)
  | .lam a b => .lam none (ordinary a) (ordinary b)
  | .forallE a b => .forallE none (ordinary a) (ordinary b)
  | .letE a v b => .letE none false (ordinary a) (ordinary v) (ordinary b)
  | .proj n i t => .proj n i (ordinary t)

theorem erase_ordinary (e : Expr) : (ordinary e).erase = e := by
  induction e <;> simp [ordinary, erase, *]

/-- At each constructor only the summaries of its own children matter.
A stored spelling may have different edges from the erased term. -/
def noted (allLets : Bool) : Term → Bool
  | .mdata .. => true
  | .letE _ flag a v b => allLets || flag || noted allLets a || noted allLets v || noted allLets b
  | .app a b | .lam _ a b | .forallE _ a b => noted allLets a || noted allLets b
  | .proj _ _ t => noted allLets t
  | _ => false

theorem noted_compare (t : Term) (v : Revision) (allLets : Bool) :
    (t.compareAs v).noted allLets = t.noted allLets := by
  induction t <;> simp [compareAs, noted, *]

theorem ordinary_clear (e : Expr) : (ordinary e).noted false = false := by
  induction e <;> simp [ordinary, noted, *]

/-- Counting every let can add work but cannot lose a mark. -/
theorem clear_of_clear {t : Term} {allLets : Bool} (clean : t.noted allLets = false) :
    t.noted false = false := by
  induction t <;> simp only [noted, Bool.or_eq_false_iff] at * <;> grind

private theorem restore_clear {t : Term} (clean : t.noted false = false) :
    t.alpha = ordinary t.erase := by
  unfold alpha
  induction t <;> simp only [noted, Bool.or_eq_false_iff, erase, compareAs, ordinary,
    retainLabel] at * <;> grind

/-- This bit is necessary and sufficient for rewriting a term to the
ordinary spelling without changing the observation at its root. -/
theorem ordinary_iff (t : Term) :
    t.alpha = ordinary t.erase ↔ t.noted false = false := by
  refine ⟨fun eq => ?_, restore_clear⟩
  rw [← noted_compare t .v436, ← show t.alpha = t.compareAs .v436 from rfl, eq,
    ordinary_clear]

/-- Any conservative summary is admissible, including one all to itself
for a whole block. A bit from an unrelated earlier block is unnecessary. -/
def readAs (need : Bool) (t : Term) :=
  if need then t.alpha else ordinary t.erase

theorem readAs_iff (need : Bool) (t : Term) :
    t.readAs need = t.alpha ↔ (t.noted false = true → need = true) := by
  cases need
  · simp [readAs, eq_comm (a := ordinary _), ordinary_iff]
  · simp [readAs]

theorem by_summary (allLets : Bool) (t : Term) :
    t.readAs (t.noted allLets) = t.alpha := by
  rw [readAs_iff]
  intro seen
  cases h : t.noted allLets with
  | true => rfl
  | false => rw [clear_of_clear h] at seen; contradiction

/-- Substitution can introduce an observed edge. Every inserted term
must contribute to a negative summary. Lifting and universe substitution
are the special cases where the inserted terms are plain variables. -/
theorem map_clear (a : Bool) (ls : VLevel → VLevel) (f : Nat → Nat → Term)
    (fresh : ∀ k i, (f k i).noted a = false) (k : Nat) (t : Term) :
    (map ls f k t).noted a = t.noted a := by
  induction t generalizing k <;> simp [map, noted, *]

theorem lift_clear (a : Bool) (t : Term) (n k : Nat) :
    (t.liftN n k).noted a = t.noted a :=
  map_clear _ _ _ (by intros; rfl) _ _

theorem inst_clear (allLets : Bool) {x : Term} (plain : x.noted allLets = false)
    (t : Term) (k : Nat) :
    (t.inst x k).noted allLets = t.noted allLets := by
  apply map_clear
  intro d i
  split
  · rfl
  · split
    · exact (lift_clear ..).trans plain
    · rfl

theorem mismatch_of_mark {x y : Term} (mark : x.noted false ≠ y.noted false) :
    x.alpha ≠ y.alpha := by
  intro same
  apply mark
  exact (noted_compare x .v436 false).symm.trans
    ((congrArg (noted false) same).trans (noted_compare y .v436 false))

end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Term
