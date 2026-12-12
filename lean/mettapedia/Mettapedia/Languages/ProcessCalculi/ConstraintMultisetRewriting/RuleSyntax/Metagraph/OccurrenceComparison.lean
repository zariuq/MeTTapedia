module

public import Mathlib.Data.List.Basic

/-! # Index and identity shortcuts for an occurrence comparison
A dialect's observable comparison need not be reflexive. Logical conversion
in a frame, physical identity of a stored value, and the identity of a
consumable occurrence are separate. Candidate order and multiplicity matter. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OccurrenceComparison
variable {Q A I K : Type} [DecidableEq K]

/-- An unkeyed query scans; an unkeyed candidate cannot be discarded merely
because the query is keyed. A collision still needs the actual comparison. -/
def candidate (qk : Q → Option K) (ak : A → Option K) (q : Q) (v : A) : Bool :=
  match qk q, ak v with
  | some i,some j => decide (i = j)
  | _,_ => true

def scan (test : Q → A → Bool) (q : Q) (label : I → A) (occs : List I) :=
  occs.filter fun i => test q (label i)

def indexed (test : Q → A → Bool) (qk : Q → Option K) (ak : A → Option K)
    (q : Q) (label : I → A) (occs : List I) :=
  (occs.filter fun i => candidate qk ak q (label i)).filter fun i => test q (label i)

/-- Necessary by a single stored occurrence, sufficient on every ordered
bag. Mixed representations, partial keys and non-reflexive values need no
special axiom. -/
theorem index_exact (test : Q → A → Bool) (qk : Q → Option K) (ak : A → Option K) :
    (∀ q (xs : List A), indexed test qk ak q id xs = scan test q id xs) ↔
      ∀ q v i j, test q v = true → qk q = some i → ak v = some j → i = j := by
  constructor
  · intro all q v i j hit qi vj
    by_contra diff
    have := all q [v]
    simp [indexed,scan,candidate,qi,vj,diff,hit] at this
  · intro law q xs
    induction xs with
    | nil => rfl
    | cons v xs ih =>
      cases hit : test q v
      · cases possible : candidate qk ak q v <;> simp [indexed,scan,possible,hit] at ih ⊢ <;> exact ih
      · have take : candidate qk ak q v = true := by
          cases qi : qk q <;> cases vj : ak v <;> simp [candidate,qi,vj]
          exact law q v _ _ hit qi vj
        simpa [indexed,scan,take,hit] using ih

theorem exact_at_handles (test : Q → A → Bool) (qk : Q → Option K) (ak : A → Option K)
    (law : ∀ q v i j, test q v = true → qk q = some i → ak v = some j → i = j)
    (q : Q) (label : I → A) (xs : List I) :
    indexed test qk ak q label xs = scan test q label xs := by
  exact (index_exact (fun x i => test x (label i)) qk (fun i => ak (label i))).mpr
    (fun q i => law q (label i)) q xs

/-- Two-sided identity dispatch: inequality of handles is used for rejection
as well as equality for success. A one-way hash law is insufficient. -/
def byId {N : Type} [DecidableEq N] (test : A → A → Bool) (idOf : A → N) (fast : A → Bool) (v w : A) :=
  if fast v then decide (idOf v = idOf w) else test v w

theorem identity_exact {N : Type} [DecidableEq N] (test : A → A → Bool)
    (idOf : A → N) (fast : A → Bool) :
    (∀ v w, byId test idOf fast v w = test v w) ↔
    ∀ v, fast v = true → ∀ w, (test v w = true ↔ idOf v = idOf w) := by
  constructor
  · intro ok v allowed w
    rw [← ok,byId,allowed]; simp
  · intro ok v w
    cases allowed : fast v with
    | false => simp [byId,allowed]
    | true =>
      have law := ok v allowed w
      cases h : test v w <;> simp_all [byId]

theorem irreflexive_refuses_identity {N : Type} [DecidableEq N] (test : A → A → Bool)
    (idOf : A → N) (fast : A → Bool) (ok : ∀ v w, byId test idOf fast v w = test v w)
    (v : A) (irreflexive : test v v = false) : fast v = false := by
  cases h : fast v with
  | false => rfl
  | true => have bad := ((identity_exact test idOf fast).mp ok v h v).mpr rfl; simp [irreflexive] at bad

/-- Two equal-by-value representations can share a bucket but are still
two occurrences, not three. -/
theorem collision_keeps_occurrences :
    let qk : Unit → Option Nat := fun _ => some 0
    let ak : Nat → Option Nat := fun _ => some 0
    indexed (fun _ x => x != 9) qk ak () id [1,9,2,1] = [1,2,1] ∧
    indexed (fun _ _ => true) qk ak () id [1,2] ≠ [1,2,1] := by decide +kernel

theorem refusal_keeps_match :
    indexed (fun (_ : Unit) (_ : Bool) => true) (fun _ => some 0) (fun _ => none) () id [false,true] =
      [false,true] := by decide +kernel

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OccurrenceComparison
