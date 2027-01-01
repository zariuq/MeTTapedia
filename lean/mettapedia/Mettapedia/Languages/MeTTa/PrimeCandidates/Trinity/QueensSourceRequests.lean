module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.QueensSource
public import Mettapedia.Languages.MeTTa.Relay.ClauseRequests

/-!
# Guard requests in the scoped source

The probe intercepts the call at distance one only when there are enough
unfoldings to justify its answer from the two guard clauses. The lowered
computation can be inspected with an arbitrary partial reply table.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens.Source

open Mettapedia.OSLF.Binding TypeModel
open Mettapedia.Algorithms NQueensSummary
open Mettapedia.Languages.MeTTa.Relay Handler RequestPaths AllResults ScopedSearch
open Kind

def test (q : Int) (xs : Board) : Search Bool :=
  .ask (q,xs) fun
    | .isFalse _ => .ret false
    | .isTrue _ => .ret true

def query : Probe Reply := fun d name q i xs =>
  if name = "safe" ∧ i = 1 ∧ xs.length < d then some (test q xs) else none

def replies (serve : ∀ u, Reply u) : Menu Reply := fun u => [serve u]

theorem test_result (serve : ∀ u, Reply u) (q : Int) (xs : Board) :
    execute (replies serve) (test q xs) = [clear q xs 1] := by
  have law := (clear_iff q xs 1).trans (Masks.clear_iff_safe _ _ _)
  simp only [test, execute, replies, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  by_cases yes : ScanSafe q xs 1
  · rw [Subsingleton.elim (serve (q,xs)) (isTrue yes), law.mpr yes]
    rfl
  · have neg : clear q xs 1 = false := Bool.eq_false_iff.mpr (mt law.mp yes)
    rw [Subsingleton.elim (serve (q,xs)) (isFalse yes), neg]
    rfl

variable (base : ScopedSearch.Source) (ops : List Offer) (order : Order) (cut : Methods List)

theorem justified (serve : ∀ u, Reply u) :
    Agrees (install base ops) order cut query (replies serve) := by
  intro d name q i xs p someTest
  unfold query at someTest
  split at someTest
  · rename_i h
    obtain ⟨rfl,rfl,enough⟩ := h
    cases someTest
    exact (test_result serve q xs).trans (scan_eq base ops order cut q xs 1 d enough).symm
  · contradiction

/-- Run the request interpretation on the same linked equations as
direct evaluation. No geometric solver is involved in this definition. -/
def compiled (d n k : Nat) (xs : Board) : Search Board :=
  invoke₃ (stage (install base ops) order cut query d) solver k n xs

theorem erases (serve : ∀ u, Reply u) (d n k : Nat) (xs : Board) :
    values serve (compiled base ops order cut d n k xs) =
      direct base ops order cut d n k xs := by
  change (table (replies serve) _).map Prod.snd = _
  rw [← execute_table]
  exact stage_order _ _ _ _ _ (justified base ops order cut serve) d solver
    ((k : Int),(n : Int),xs,.unit)

theorem compiled_loop (d n k : Nat) (xs : Board) :
    compiled base ops order cut (d+1) n k xs =
      eval (requests Reply)
        (link (requests Reply) (stage (install base ops) order cut query d)) placement
        (localEnv (requests Reply) xs n k) := by
  change alternatives (emit (stage (install base ops) order cut query d) order
    [loopArg placement] ((k : Int),(n : Int),xs,.unit)) = _
  rw [emit_loop, alternatives]

theorem pick_spine (cols : List Int) : choices (R := Reply) cols = pick cols := by
  induction cols with
  | nil => rfl
  | cons c cs ih => rw [choices, pick, ih]

theorem staged_pick (n d : Nat) (enough : n < d) :
    invoke (stage (install base ops) order cut query d) picker n =
      pick (offers ops order n) := by
  cases d with
  | zero => omega
  | succ d =>
    exact (congrArg choices (pick_eq base ops order cut n (d+1) enough)).trans (pick_spine _)

private theorem asked (d : Nat) (port : Probe Reply) (name : String) (q i : Int)
    (xs : Board) (p : Search Bool) (hit : port (d+1) name q i xs = some p) :
    stage (install base ops) order cut port (d+1) (.scan name) (q,i,xs,.unit) = p := by
  erw [stage.eq_def]
  simp only [hit]

theorem staged_scan (q : Int) (xs : Board) (d : Nat) (enough : xs.length < d) :
    invoke₃ (stage (install base ops) order cut query d) guardName q 1 xs = test q xs := by
  cases d with
  | zero => omega
  | succ d =>
    have atQuery : query (d+1) "safe" q 1 xs = some (test q xs) := by simp [query, enough]
    exact asked base ops order cut d query "safe" q 1 xs (test q xs) atQuery

/-- Equality of request trees also preserves failed branches and every
continuation under the reply binder, before any answers are available. -/
theorem compiled_place (d n k : Nat) (xs : Board) (enough : 2*k + n + xs.length < d) :
    compiled base ops order cut d n k xs = place (offers ops order n) k xs := by
  induction k generalizing d xs with
  | zero =>
    cases d with
    | zero => omega
    | succ d => rw [compiled_loop]; rfl
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [compiled_loop]
      have pos : (((k+1 : Nat) : Int) == 0) = false := by simp; omega
      simp only [placement, number, eval_branch, eval_binary, eval_unary, eval_ternary, eval_get,
        eval_let, eval_empty, eval_const, link, ScopedSearch.requests, localEnv, Valuation.cons,
        continueWith, pos, Bool.false_eq_true, ↓reduceIte]
      let δ : Methods (Program Query Reply) := stage (install base ops) order cut query d
      change continueWith _ (invoke δ picker n) = _
      rw [staged_pick base ops order cut n d (by omega), place]
      apply congrArg (fun f => continueWith f (pick (offers ops order n)))
      funext q
      change continueWith _ (invoke₃ δ guardName q 1 xs) = _
      rw [staged_scan base ops order cut q xs d (by omega),
          show ((k+1 : Nat) : Int)-1 = k by omega]
      unfold test
      rw [continueWith]
      apply congrArg (Program.ask (q,xs))
      funext response
      change Decidable (ScanSafe q xs 1) at response
      cases response with
      | isTrue => exact ih d (q :: xs) (by simp only [List.length_cons]; omega)
      | isFalse => rfl

/-- A bound computed from the question. It is independent of which
branches will be accepted and of all unrelated definitions. -/
def depth (n k : Nat) (xs : Board) := 2*k + n + xs.length + 1

def answersAt (n k : Nat) (xs : Board) :=
  direct base ops order cut (depth n k xs) n k xs

def suspended (n k : Nat) (xs : Board) :=
  compiled base ops order cut (depth n k xs) n k xs

theorem suspended_eq (n k : Nat) (xs : Board) :
    suspended base ops order cut n k xs = place (offers ops order n) k xs :=
  compiled_place base ops order cut _ n k xs (Nat.lt_succ_self _)

theorem answers_eq (n k : Nat) (xs : Board) :
    answersAt base ops order cut n k xs = stream (offers ops order n) k xs :=
  direct_order base ops order cut _ n k xs (Nat.lt_succ_self _)

theorem ordered_evidence (n k : Nat) (xs : Board) :
    (typed (offers ops order n) k xs).map Sigma.fst = answersAt base ops order cut n k xs := by
  rw [answers_eq, erasure]

/-- A bijection on positions, respecting the answer at each index.
The set of boards is deliberately absent from this first comparison. -/
theorem occurrence (n k : Nat) (xs : Board) :
    ∃ f : Fin (answersAt base ops order cut n k xs).length →
        Sigma (Route (offers ops order n) k xs),
      Function.Bijective f ∧
        ∀ i, (f i).1 = (answersAt base ops order cut n k xs).get i := by
  rw [answers_eq]
  exact ⟨routeAt _ _ _, routeAt_bijective _ _ _, routeAt_board _ _ _⟩

/-- The two traversal conventions give the exact opposite order, even
if the source repeats an equation. This is a list equality. -/
theorem order_exchange (n k : Nat) (xs : Board) :
    answersAt base ops .newest cut n k xs = (answersAt base ops .written cut n k xs).reverse := by
  rw [answers_eq, answers_eq]
  simp only [offers, Order.arrange, Offer.newest_reverse, stream, reverse_offers]

theorem square (n : Nat) :
    (answersAt base written order cut n n []).Nodup ∧
      ∀ b, b ∈ answersAt base written order cut n n [] ↔ b ∈ solutions n := by
  rw [answers_eq]
  cases order with
  | written =>
    rw [offers, Order.arrange, menu_written]
    exact ⟨standard_once n, fun b => (membership (xs := []) (by simp [NQueensSummary.Separated])).trans
      (show b ∈ geometry (start n) ↔ _ by rw [standard])⟩
  | newest =>
    rw [offers, menu_newest]
    exact ⟨(reverse_standard n).2.2, fun b => (membership (xs := []) (by simp [NQueensSummary.Separated])).trans
      (show b ∈ geometry (reverseStart n) ↔ _ by rw [(reverse_standard n).2.1])⟩

theorem duplicated :
    let twice := [Offer.current, Offer.current, Offer.earlier]
    answersAt base twice .written cut 1 1 [] = [[1], [1]] ∧
      (typed (offers twice .written 1) 1 []).map (fun r => (r.1, r.2.choices)) =
        [([1],[0]), ([1],[1])] := by
  dsimp only
  rw [answers_eq]
  exact ⟨by decide +kernel, duplicate⟩

open RequestFrontier DemandRevision RetainedAnswers

theorem staged_revision {w v : Known Reply} {n i k : Nat} {xs : Board}
    {first saved next : Tree Query Reply Board}
    (initial : NQueensSummary.Separated xs)
    (started : Runs w [] (suspended base ops order cut n i xs) first)
    (delivery : Deliver w (suspended base ops order cut n k) first saved) :
    Resumes v saved next ↔
      Partial.Covered w v (offers ops order n) (i+k) xs ∧
      Runs v [] (suspended base ops order cut n (i+k) xs) next ∧
      Frontier.available saved <+: Frontier.available next := by
  rw [suspended_eq] at started ⊢
  rw [show suspended base ops order cut n k = place (offers ops order n) k from
    funext (suspended_eq base ops order cut n k)] at delivery
  exact Partial.ordered initial started delivery

/-- If an edit preserves the multiset of offers, it also preserves the
bag of results *and unresolved questions*. An ordered observer that has
already delivered some boards requires precisely the prefix condition. -/
theorem edit {nextBase : ScopedSearch.Source} {nextOps : List Offer} {nextOrder : Order}
    {nextCut : Methods List} {n k : Nat} {xs : Board} {shown left : List Board}
    (same : (offers ops order n).Perm (offers nextOps nextOrder n))
    (published : answersAt base ops order cut n k xs = shown ++ left) :
    (∀ w, observe w (suspended base ops order cut n k xs) =
      observe w (suspended nextBase nextOps nextOrder nextCut n k xs)) ∧
    ((∃ rest, answersAt nextBase nextOps nextOrder nextCut n k xs = shown ++ rest ∧ rest.Perm left) ↔
      (answersAt nextBase nextOps nextOrder nextCut n k xs).take shown.length = shown) := by
  simp only [suspended_eq, answers_eq] at published ⊢
  exact ⟨fun w => open_perm same w k xs, continue_iff same published⟩

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens.Source

