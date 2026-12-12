module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionVisitCost
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundProviderBoundary

/-! # A successful physical count is not evidence that an add committed
Reuse the checked projection. A refused single-operation callback may leave
even the projection's physical contents unusable. Its observer must fall
back to the independently authoritative state. This is not a transaction
implementation for writes to the authoritative space. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckedProjectionVisit
open NativeProviderContracts.ProjectionMove
open ProjectionMoveCost (Op run step tariff)
variable {A : Type} [DecidableEq A]
abbrev Writer (A : Type) := List A → Op A → Bool × List A

/-- Only acknowledged operations have a publication law. There is no
assumption that a failed callback restored the old physical representation. -/
def Honest (write : Writer A) := ∀ xs e, (write xs e).1 = true →
  step (xs : Multiset A) e = some ((write xs e).2 : Multiset A)

def applyOne (weight : A → Nat) (write : Writer A) (p : Projection A) (e : Op A) : Projection A :=
  if !p.valid then p else
    let response := write p.published e
    let ledger := match e with | .add a => p.ledgerHash + weight a | .remove a => p.ledgerHash - weight a
    ⟨response.2,if response.1 then ledger else p.ledgerHash,response.1⟩

def applyMany (weight : A → Nat) (write : Writer A) (p : Projection A) (ops : List (Op A)) :=
  ops.foldl (applyOne weight write) p

def Represents (h : A → Nat) (p : Projection A) (s : Multiset A) : Prop :=
  p.valid = true → (p.published : Multiset A) = s ∧ p.ledgerHash = tariff h s

omit [DecidableEq A] in
theorem represents_iff (h : A → Nat) (p : Projection A) (xs : List A) :
    Represents h p (xs : Multiset A) ↔ Synced h p xs := by
  apply imp_congr_right; intro _
  exact and_congr Multiset.coe_eq_coe Iff.rfl

theorem one {s t : Multiset A} (h : A → Nat) {write : Writer A} (ack : Honest write)
    {p : Projection A} (start : Represents h p s) {e : Op A} (transition : step s e = some t) :
    Represents h (applyOne h write p e) t := by
  intro valid
  cases was : p.valid with
  | false => simp [applyOne,was] at valid
  | true =>
    obtain ⟨physical,ledger⟩ := start was
    have committed : (write p.published e).1 = true := by simpa [applyOne,was] using valid
    have recorded := ack p.published e committed
    rw [physical,transition] at recorded
    refine ⟨by simpa [applyOne,was] using (Option.some.inj recorded).symm,?_⟩
    cases e with
    | add a =>
      cases transition
      simp [applyOne,was,committed,ledger,tariff,Nat.add_comm]
    | remove a =>
      change (if a ∈ s then some (s.erase a) else none) = some t at transition
      split at transition
      · cases transition
        have balance : tariff h s = h a + tariff h (s.erase a) := by
          conv_lhs => rw [← Multiset.cons_erase ‹a ∈ s›]
          simp [tariff]
        simp only [applyOne,was,Bool.not_true,Bool.false_eq_true,ite_false,committed,ite_true,ledger]; omega
      · contradiction

theorem many (h : A → Nat) {write : Writer A} (ack : Honest write) {s t : Multiset A} {p : Projection A}
    (start : Represents h p s) {es : List (Op A)} (ok : run s es = some t) :
    Represents h (applyMany h write p es) t := by
  induction es generalizing p s with
  | nil => cases ok; exact start
  | cons e es ih =>
    obtain ⟨mid,change,tail⟩ := Option.bind_eq_some_iff.mp ok
    exact ih (one h ack start change) tail

omit [DecidableEq A] in
theorem invalid_stays (h : A → Nat) (w : Writer A) {p : Projection A} (bad : p.valid = false) (ops : List (Op A)) :
    applyMany h w p ops = p := by
  induction ops with
  | nil => rfl
  | cons e es ih => simpa [applyMany,applyOne,bad] using ih

omit [DecidableEq A] in
theorem refusal (h : A → Nat) (w : Writer A) (p : Projection A) (pre post_ : List (Op A)) (e : Op A)
    (no : (w (applyMany h w p pre).published e).1 = false) :
    (applyMany h w p (pre++e::post_)).valid = false := by
  let mid := applyMany h w p pre
  change (w mid.published e).1 = false at no
  have bad : (applyOne h w mid e).valid = false := by cases b : mid.valid <;> simp [applyOne,b,no]
  unfold applyMany; rw [List.foldl_append,List.foldl_cons]
  change (applyMany h w (applyOne h w mid e) post_).valid = false
  rw [invalid_stays h w bad]; exact bad

theorem read_after_move [LinearOrder B] (h : B → Nat) {w : Writer B} (ack : Honest w)
    (p : Projection B) (xs ys : ProjectionMerge.Form B) (live : Represents h p (ProjectionMerge.contents xs))
    (authoritative : List B) (target : (authoritative : Multiset B) = ProjectionMerge.contents ys) :
    let next := applyMany h w p (ProjectionMergeOptimal.expand (ProjectionMerge.align xs ys))
    (readSyncedRows next authoritative).Perm authoritative := by
  intro next
  apply readSyncedRows_perm h
  apply (represents_iff ..).mp
  rw [target]
  exact many h ack live (ProjectionMergeOptimal.run_merge xs ys)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckedProjectionVisit
