module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.NamedSearches

/-!
# Exact comparison at a written program and its interrupted executions

The first face consists of answer positions in direct evaluation with
names. The second keeps the selected offer and the evidence at every
row. The third is the geometric set of boards. The triangle sends the
i-th position to its actual board in either traversal. For repeated
clauses only the first comparison is always invertible.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.NamedSearches.Board

open Mettapedia.Languages.MeTTa.Relay ScopedSearch
open Mettapedia.Algorithms.NQueensSummary
open Mettapedia.Computability.ComputationalTrinity
open _root_.CategoryTheory

variable (order : Order) (cut : Methods List)

def statement (n : Nat) : Queens.Call :=
  ⟨Queens.Source.offers Queens.Source.written order n, n, [], by simp [Separated]⟩

def result (n : Nat) : List Queens.Board :=
  answers Queens.Source.written .letForm "q" order cut n n []

theorem result_eq (n : Nat) :
    result order cut n = Queens.answers (statement order n) := by
  unfold result
  rw [execute _ _ _ (by decide) (by decide) (by decide), Queens.Source.answers_eq]
  rfl

theorem space_eq (n : Nat) : Queens.geometry (statement order n) = solutions n := by
  cases order with
  | written =>
    unfold statement
    rw [Queens.Source.offers, Order.arrange, Queens.Source.menu_written]
    exact Queens.standard n
  | newest =>
    unfold statement
    rw [Queens.Source.offers, Queens.Source.menu_newest]
    exact (Queens.reverse_standard n).2.1

theorem no_duplicates (n : Nat) : (Queens.answers (statement order n)).Nodup := by
  cases order with
  | written =>
    unfold statement
    rw [Queens.Source.offers, Order.arrange, Queens.Source.menu_written]
    exact Queens.standard_once n
  | newest =>
    unfold statement
    rw [Queens.Source.offers, Queens.Source.menu_newest]
    exact (Queens.reverse_standard n).2.2

noncomputable def certify (n : Nat) :
    Fin (result order cut n).length ≃ Queens.Derivation (statement order n) :=
  (finCongr (congrArg List.length (result_eq order cut n))).trans
    (Equiv.ofBijective _ (Queens.routeAt_bijective _ _ _))

noncomputable def forget (n : Nat) :
    Queens.Derivation (statement order n) ≃ ↥(solutions n) :=
  (Equiv.ofBijective (Queens.forgetRoute (statement order n))
    ((Queens.forgetRoute_iff _).mpr (no_duplicates order n))).trans
      (Equiv.subtypeEquivRight fun b => (show b ∈ Queens.geometry (statement order n) ↔ b ∈ solutions n by rw [space_eq]))

noncomputable def comparison (n : Nat) : Exact.{0, 0, 0} Closed where
  program := closedFace (Fin (result order cut n).length)
  logic := closedFace (Queens.Derivation (statement order n))
  space := closedFace ↥(solutions n)
  programLogic := (Functor.const Closedᵒᵖ).mapIso (certify order cut n).toIso
  logicSpace := (Functor.const Closedᵒᵖ).mapIso (forget order n).toIso

private theorem get_cast {A : Type} {xs ys : List A} (e : xs = ys) (i : Fin xs.length) :
    ys.get (Fin.cast (congrArg List.length e) i) = xs.get i := by
  subst ys
  rfl

theorem answer_at (n : Nat) (i : Fin (result order cut n).length) :
    ((comparison order cut n).programSpace.hom.app
      (Opposite.op (Discrete.mk PUnit.unit)) i : ↥(solutions n)).val =
        (result order cut n).get i := by
  let c := statement order n
  let idx := Fin.cast (congrArg List.length (result_eq order cut n)) i
  exact (Queens.routeAt_board c.columns c.remaining c.board idx).trans
    (get_cast (result_eq order cut n) i)

variable (ops : List Offer)

/-- Both spellings and any capture-free replacement of the local name
give the very same request tree. -/
theorem alpha_work (form : Spelling) (name : String)
    (hk : "k" ≠ name) (hn : "n" ≠ name) (hq : "qs" ≠ name)
    (n k : Nat) (xs : Queens.Board) :
    work ops form name (readable ops form name hk hn hq) order cut n k xs =
      work ops .letForm "q" (readable _ _ _ (by decide) (by decide) (by decide)) order cut n k xs := by
  rw [tree ops form name hk hn hq, tree ops .letForm "q" (by decide) (by decide) (by decide)]

def service := work ops .letForm "q" (readable _ _ _ (by decide) (by decide) (by decide)) order cut

theorem run_eq (n k : Nat) (xs : Queens.Board) :
    service order cut ops n k xs = Queens.place (Queens.Source.offers ops order n) k xs :=
  tree _ _ _ (by decide) (by decide) (by decide) _ _ _ _ _ _

open Handler AllResults RetainedAnswers RequestFrontier DemandRevision Queens

theorem finish {n k : Nat} {xs : Queens.Board} {known : Known Queens.Reply}
    {saved : Tree Queens.Query Queens.Reply Queens.Board}
    (started : Runs known [] (service order cut ops n k xs) saved) :
    (∃ next, Resumes Queens.full saved next) ∧
      ∀ next, Resumes Queens.full saved next →
        Queens.finished next = some (answers ops .letForm "q" order cut n k xs) := by
  rw [run_eq] at started
  rw [← answers_with_evidence ops .letForm "q" (by decide) (by decide) (by decide)]
  exact Queens.resume started

theorem resume_iff {n i k : Nat} {xs : Queens.Board} {w v : Known Queens.Reply}
    {first saved next : Tree Queens.Query Queens.Reply Queens.Board}
    (initial : Separated xs)
    (start : Runs w [] (service order cut ops n i xs) first)
    (stages : Deliver w (service order cut ops n k) first saved) :
    Resumes v saved next ↔
      Queens.Partial.Covered w v (Queens.Source.offers ops order n) (i+k) xs ∧
      Runs v [] (service order cut ops n (i+k) xs) next ∧
      Frontier.available saved <+: Frontier.available next := by
  rw [run_eq] at start ⊢
  rw [show service order cut ops n k = _ from funext (run_eq order cut ops n k)] at stages
  exact Queens.Partial.ordered initial start stages

/-- Permuting the *clauses* can move entire recursive sublists. It
preserves the bag even when the recursive clause occurs several times. -/
theorem menu_perm {old new : List Offer} (perm : old.Perm new) (n : Nat) :
    (Offer.menu old n).Perm (Offer.menu new n) := by
  have layer (k : Int) {xs ys : List Int} (h : xs.Perm ys) :
      (Offer.layer old k xs).Perm (Offer.layer new k ys) := by
    apply perm.flatMap
    intro op _
    cases op with
    | current | increment => exact List.Perm.refl _
    | earlier => exact h
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact layer 0 (List.Perm.refl [])
    | 1 => exact layer 1 (List.Perm.refl [])
    | k+2 => exact layer (k+2 : Nat) (ih (k+1) (by omega))

theorem same_bag (before after : Order) {old new : List Offer} (perm : old.Perm new)
    (n : Nat) :
    (Queens.Source.offers old before n).Perm (Queens.Source.offers new after n) := by
  apply menu_perm
  have orientation (o : Order) (actions : List Offer) : (o.arrange actions).Perm actions := by
    cases o with
    | written => exact List.Perm.refl _
    | newest => exact List.reverse_perm _
  exact (orientation before old).trans (perm.trans (orientation after new).symm)

/-- A reordering visible at the source, tested before the jobs finish.
The first assertion counts all outstanding questions as well as answers.
Keeping a delivered prefix is an additional obligation. -/
theorem reorder {ops' : List Offer} {after : Order} {nextCut : Methods List}
    {shown remaining : List Queens.Board} {n k : Nat} {xs : Queens.Board}
    (permutation : ops.Perm ops')
    (issued : answers ops .letForm "q" order cut n k xs = shown ++ remaining) :
    (∀ w, Queens.observe w (service order cut ops n k xs) =
      Queens.observe w (service after nextCut ops' n k xs)) ∧
    ((∃ rest, answers ops' .letForm "q" after nextCut n k xs = shown ++ rest ∧ rest.Perm remaining) ↔
      (answers ops' .letForm "q" after nextCut n k xs).take shown.length = shown) := by
  have h := same_bag order after permutation n
  rw [execute _ _ _ (by decide) (by decide) (by decide), Queens.Source.answers_eq] at issued
  simp only [run_eq, execute ops' .letForm "q" (by decide) (by decide) (by decide),
    Queens.Source.answers_eq]
  exact ⟨fun w => Queens.open_perm h w k xs, Queens.continue_iff h issued⟩

/-- Two source orders only. In both cases each position has the same
status before a reply. The first delivered board is nevertheless different. -/
theorem changed_first :
    let old := [Offer.current, Offer.earlier]
    let new := [Offer.earlier, Offer.current]
    (∀ w, Queens.observe w (service .newest cut old 2 1 []) =
          Queens.observe w (service .newest cut new 2 1 [])) ∧
    (answers old .letForm "q" .newest cut 2 1 []).take 1 ≠
      (answers new .letForm "q" .newest cut 2 1 []).take 1 := by
  intro old new
  constructor
  · intro w
    rw [run_eq, run_eq]
    exact Queens.open_perm (same_bag _ _ (List.Perm.swap _ _ _) _) w 1 []
  · rw [execute _ _ _ (by decide) (by decide) (by decide),
        execute new _ _ (by decide) (by decide) (by decide),
        Queens.Source.answers_eq, Queens.Source.answers_eq]
    unfold old new
    decide +kernel

/-- The extra equation creates two derivations, not a second board
in the set of geometric extensions. -/
theorem same_board_two_routes :
    let twice := [Offer.current, Offer.current, Offer.earlier]
    answers twice .letForm "q" .written cut 1 1 [] = [[1], [1]] ∧
      ¬ Function.Bijective (Queens.forgetRoute (Queens.oneRow (Queens.Source.offers twice .written 1))) := by
  intro twice
  rw [execute _ _ _ (by decide) (by decide) (by decide)]
  exact ⟨(Queens.Source.duplicated (fun _ => []) cut).1, Queens.duplicate_not_exact⟩

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.NamedSearches.Board

