module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Calls
public import Mathlib.Order.FixedPoints

/-!
# Local stratification of moded clauses

A level belongs to a whole question, including its inputs and lexical
context. A positive call may stay at the same level. An absence test
must descend strictly. Freezing the negative interpretation leaves a
monotone operator on answers. Its least fixed point handles all the
positive recursion at once.

Only the strata whose negative dependencies have settled are read from
an approximation. Higher strata may gain or lose answers in the next
approximation. The final interpretation is the unique stable model
and is least at each stratum with the lower strata fixed.

These laws concern support. First success and collection have their
own observations and are excluded by the inductive premise check.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Stratified

open Hosting.Premises.CallReturn (Answers)

universe u
variable {Q V : Type u}

/-- The two predicates specify the permitted positive and negative
dependencies, respectively. All branches of a dependent call are checked. -/
inductive Reads (pos neg : Q → Prop) : Clause Q V → Prop where
  | fail : Reads pos neg .fail
  | give {v} : Reads pos neg (.give v)
  | alt {a b} : Reads pos neg a → Reads pos neg b → Reads pos neg (.alt a b)
  | use {q k} : pos q → (∀ v, Reads pos neg (k v)) → Reads pos neg (.use q k)
  | absent {q a} : neg q → Reads pos neg a → Reads pos neg (.absent q a)

def Ranked (D : Definition Q V) (level : Q → Nat) :=
  ∀ q, Reads (fun i => level i ≤ level q) (fun i => level i < level q) (D q)

def ClosedOn (D : Definition Q V) (region : Q → Prop) :=
  ∀ q, region q → Reads region region (D q)

theorem Reads.weaken {p n p' n' : Q → Prop} {c : Clause Q V}
    (h : Reads p n c) (hp : ∀ i, p i → p' i) (hn : ∀ i, n i → n' i) :
    Reads p' n' c := by
  induction h with
  | fail => exact .fail
  | give => exact .give
  | alt _ _ a b => exact .alt a b
  | use allowed _ k => exact .use (hp _ allowed) k
  | absent allowed _ a => exact .absent (hn _ allowed) a

/-- Positive answers are supplied by A and negative tests by N. An
absence test quantifies over all possible outputs of its question. -/
def fires (A N : Answers Q V) : Clause Q V → V → Prop
  | .fail, _ => False
  | .give x, y => x = y
  | .alt a b, y => fires A N a y ∨ fires A N b y
  | .use q k, y => ∃ x, A q x ∧ fires A N (k x) y
  | .absent q a, y => (¬ ∃ x, N q x) ∧ fires A N a y
  | .one .., _ | .collect .., _ => False

theorem fires_mono {A B N : Answers Q V} (h : A ≤ B) (c : Clause Q V) (y : V) :
    fires A N c y → fires B N c y := by
  induction c with
  | fail | give | one | collect => exact id
  | alt _ _ a b => exact Or.imp a b
  | use q k ih =>
    rintro ⟨x,yes,next⟩
    exact ⟨x,h q x yes,ih x next⟩
  | absent q a ih => exact fun g => ⟨g.1,ih g.2⟩

/-- Only dependencies in the corresponding footprint need to agree. -/
theorem Reads.transfer {p n : Q → Prop} {c : Clause Q V} (h : Reads p n c)
    {A B N M : Answers Q V} (pos : ∀ i, p i → A i ≤ B i)
    (neg : ∀ i, n i → N i = M i) (v : V) :
    fires A N c v → fires B M c v := by
  induction h with
  | fail | give => exact id
  | alt _ _ a b => exact Or.imp a b
  | use allowed _ k =>
    rintro ⟨x,yes,next⟩
    exact ⟨x,pos _ allowed x yes,k x next⟩
  | @absent q a allowed _ ih =>
    rw [fires,fires,neg q allowed]
    exact fun g => ⟨g.1,ih g.2⟩

def step (D : Definition Q V) (N : Answers Q V) : Answers Q V →o Answers Q V where
  toFun A q v := fires A N (D q) v
  monotone' := fun _ _ h q v => fires_mono h (D q) v

def reduct (D : Definition Q V) (N : Answers Q V) : Answers Q V := (step D N).lfp

def Stable (D : Definition Q V) (M : Answers Q V) := M = reduct D M

variable {D E : Definition Q V} {N M : Answers Q V} {level : Q → Nat}

theorem reduct_iff (D : Definition Q V) (N : Answers Q V) (q : Q) (v : V) :
    reduct D N q v ↔ fires (reduct D N) N (D q) v :=
  iff_of_eq (congrFun (congrFun (OrderHom.map_lfp (step D N)) q) v).symm

theorem reduct_le (closed : ∀ q v, fires M N (D q) v → M q v) : reduct D N ≤ M :=
  OrderHom.lfp_le (f := step D N) closed

/-- The guarded semantics agrees with ordinary positive derivability
on programs without tests, for every frozen interpretation. -/
theorem positive_reduct (positive : ∀ q, Positive (D q)) (N : Answers Q V) :
    reduct D N = supported D := by
  have law (A : Answers Q V) (q : Q) (v : V) :
      fires A N (D q) v ↔ holds A (D q) v := by
    have pos := positive q
    generalize D q = c at pos ⊢
    induction pos with
    | fail | give => exact Iff.rfl
    | alt _ _ a b => exact or_congr a b
    | use _ ih => exact exists_congr fun x => and_congr_right fun _ => ih x
  apply le_antisymm
  · exact reduct_le fun q v h => realizes D _ _ ((law _ q v).mp h)
  · exact supported_le fun q v h => (reduct_iff ..).mpr ((law _ q v).mpr h)

private theorem reduct_transfer {inside lower : Q → Prop}
    (calls : ∀ q, inside q → Reads inside lower (D q))
    (same : ∀ q, inside q → D q = E q)
    (frozen : ∀ q, lower q → N q = M q) (q : Q) (ok : inside q) :
    reduct D N q ≤ reduct E M q := by
  let A : Answers Q V := fun x v => inside x → reduct E M x v
  have below : reduct D N ≤ A := by
    apply reduct_le
    intro x v h visible
    apply (reduct_iff ..).mpr
    rw [← same _ visible]
    exact (calls _ visible).transfer (A := A) (N := N)
      (fun i hi y answer => answer hi) frozen v h
  exact fun v h => below _ _ h ok

theorem reduct_congr {inside lower : Q → Prop}
    (calls : ∀ q, inside q → Reads inside lower (D q))
    (same : ∀ q, inside q → D q = E q)
    (frozen : ∀ q, lower q → N q = M q) (q : Q) (ok : inside q) :
    reduct D N q = reduct E M q := by
  apply le_antisymm (reduct_transfer calls same frozen q ok)
  exact reduct_transfer (fun i hi => (same i hi) ▸ calls i hi)
    (fun i hi => (same i hi).symm) (fun i hi => (frozen i hi).symm) q ok

theorem Ranked.locality (ranked : Ranked D level) (k : Nat)
    (same : ∀ i, level i < k → N i = M i) (q : Q) (h : level q ≤ k) :
    reduct D N q = reduct D M q := by
  apply reduct_congr (inside := fun i => level i ≤ k) (lower := fun i => level i < k)
    _ (fun _ _ => rfl) same q h
  exact fun i hi => (ranked i).weaken (fun _ p => le_trans p hi) (fun _ p => lt_of_lt_of_le p hi)

/-- Depth here counts applications of the reduct, never positive
proof height. Each round already closes its positive recursion. -/
def stage (D : Definition Q V) : Nat → Answers Q V
  | 0 => fun _ _ => False
  | n+1 => reduct D (stage D n)

def model (D : Definition Q V) (level : Q → Nat) : Answers Q V :=
  fun q => stage D (level q + 1) q

theorem Ranked.settled (ranked : Ranked D level) (k : Nat) :
    ∀ m n, k < m → k < n → ∀ q, level q ≤ k → stage D m q = stage D n q := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rintro (_|m) (_|n) hm hn q hq
    · omega
    · omega
    · omega
    rw [stage,stage]
    refine ranked.locality k ?_ q hq
    exact fun i hi => ih _ hi m n (by omega) (by omega) i le_rfl

theorem Ranked.stable (ranked : Ranked D level) : Stable D (model D level) := by
  funext q
  change reduct D (stage D (level q)) q = _
  apply ranked.locality (level q) _ q le_rfl
  exact fun i hi => ranked.settled (level i) _ _ hi (by omega) i le_rfl

theorem Stable.fires_iff (stable : Stable D M) (q : Q) (v : V) :
    M q v ↔ fires M M (D q) v := by
  have step := reduct_iff D M q v
  rw [← show M = reduct D M from stable] at step
  exact step

/-- On each stratum the model is least among closed interpretations
that agree on the strictly lower inputs. -/
theorem Ranked.least_at (ranked : Ranked D level)
    (closed : ∀ i v, fires M M (D i) v → M i v) (q : Q)
    (lower : ∀ i, level i < level q → M i = model D level i) :
    model D level q ≤ M q := by
  rw [show model D level = reduct D (model D level) from ranked.stable]
  rw [← ranked.locality (level q) lower q le_rfl]
  exact reduct_le closed q

/-- The model does not depend on which valid local ranking was used. -/
theorem Ranked.unique (ranked : Ranked D level) (stable : Stable D M) :
    M = model D level := by
  funext q
  suffices all : ∀ k, ∀ i, level i = k → M i = model D level i from all _ _ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hi
    calc
      M i = reduct D M i := congrFun stable i
      _ = reduct D (model D level) i := ranked.locality k
        (fun j hj => ih _ hj j rfl) i hi.le
      _ = model D level i := (congrFun ranked.stable i).symm

theorem Ranked.independent (left : Ranked D level) {other : Q → Nat}
    (right : Ranked D other) : model D level = model D other :=
  left.unique right.stable |>.symm

end Mettapedia.GSLT.Compilation.AnswerSearch.Stratified
