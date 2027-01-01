module

public import Mettapedia.GSLT.Compilation.AnswerSearch.PacketScope

/-!
# Moving a caller observation across a PeTTa answer boundary

While a producer is running, its value and the caller's variables are
read together. After a collection, they can be read independently. For a
particular observation, the exact condition for moving a test is closure
under this product. For an optimization valid for *all* producers, there
is a decidable necessary and sufficient condition: the incoming bindings
must already determine the observed term.

These are laws of observations. They neither move side effects nor grant a
producer permission to diverge when its final answer is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.PacketScope

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst isGroundAtom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.ScopedString (Before)
open EagerDFS OpenAnswers
open Unifying (Answer Idempotent resolve copies Supported SupportedBindings BindingRefines)
open UnifyingConstraintPresentation (solves_iff_absorbs read_environment environment
  environment_models_presentation absorbs_of_solves)

variable {a x y : Atom} {b c : Subst} {n : Nat} {p : Answer}
  {ps : List Answer} {xs : List Atom} {σ : Env}

theorem prior_model (refined : Unifying.Refines b c) (model : Satisfies σ c) :
    Satisfies σ b := by
  apply (solves_iff_absorbs _ _).mpr
  intro term
  rw [← absorbs_of_solves σ c model (resolve b term), refined, absorbs_of_solves σ c model]

/-- Every refinement reads a known incoming term identically. -/
theorem known_in (valid : Idempotent b) (refined : Unifying.Refines b c)
    (fixed : Determined b a) : resolve c a = resolve b a := by
  have inherited : Satisfies (environment c) b :=
    UnifyingConstraintPresentation.later_environment_models_earlier refined
  simpa only [read_environment] using
    fixed _ _ inherited (environment_models_presentation b valid)

/-- One caller term and one producer value, sharing all variables. -/
def Together (p : Answer) (a x y : Atom) : Prop :=
  ∃ σ, Satisfies σ p.bindings ∧ Destination.read σ a = x ∧ Destination.read σ p.value = y

/-- The caller and copied values under one valuation of the returned list. -/
def Collected (n : Nat) (b : Subst) (a : Atom) (ps : List Answer)
    (x : Atom) (xs : List Atom) : Prop :=
  ∃ σ, Satisfies σ b ∧ Destination.read σ a = x ∧
    (copies n ps).map (Destination.read σ) = xs

theorem collected_product (scope : SupportedBindings (Before n) b)
    (known : Supported (Before n) a) (valid : ∀ p ∈ ps, Idempotent p.bindings) :
    Collected n b a ps x xs ↔ Reads ⟨a, b⟩ x ∧ List.Forall₂ Reads ps xs := by
  constructor
  · rintro ⟨σ, solved, read, list⟩
    exact ⟨⟨σ, solved, read⟩, reads_copies _ _ valid list⟩
  · rintro ⟨⟨σ, solved, rfl⟩, list⟩
    obtain ⟨τ, same, visible⟩ := extend_copies n σ list
    exact ⟨τ, same.satisfies scope solved, same.read _ known, visible⟩

theorem singleton_product (scope : SupportedBindings (Before n) b)
    (known : Supported (Before n) a) (valid : Idempotent p.bindings) :
    Collected n b a [p] x [y] ↔ Reads ⟨a, b⟩ x ∧ Reads p y := by
  rw [collected_product scope known (by simpa)]
  simp

/-- Delimiting one packet always preserves a previous joint observation. -/
theorem together_collected (scope : SupportedBindings (Before n) b)
    (known : Supported (Before n) a) (good : BindingRefines b p.bindings)
    (observed : Together p a x y) : Collected n b a [p] x [y] := by
  obtain ⟨σ, model, left, right⟩ := observed
  exact (singleton_product scope known good.1).mpr
    ⟨⟨σ, prior_model good.2 model, left⟩, ⟨σ, model, right⟩⟩

/-- For a fixed producer this criterion may hold even when the caller
term is open, for example if the producer is independent of it. -/
theorem fixed_packet_iff (scope : SupportedBindings (Before n) b)
    (known : Supported (Before n) a) (good : BindingRefines b p.bindings) :
    (∀ x y, Collected n b a [p] x [y] ↔ Together p a x y) ↔
      ∀ x y, Reads ⟨a, b⟩ x → Reads p y → Together p a x y := by
  simp only [singleton_product scope known good.1]
  constructor
  · exact fun both x y left right => (both x y).mp ⟨left, right⟩
  · intro joint x y
    refine ⟨fun h => joint x y h.1 h.2, ?_⟩
    rintro ⟨σ, model, left, right⟩
    exact ⟨⟨σ, prior_model good.2 model, left⟩, ⟨σ, model, right⟩⟩

/-- An observation may be moved across every packet precisely when the
incoming answer already determines it. Necessity uses a producer returning
that same term. A free name cannot be split into two independent names. -/
theorem motion_iff (scope : SupportedBindings (Before n) b)
    (known : Supported (Before n) a) (valid : Idempotent b) :
    (∀ p : Answer, BindingRefines b p.bindings →
      ∀ x y, Collected n b a [p] x [y] ↔ Together p a x y) ↔ Determined b a := by
  constructor
  · intro canMove σ τ left right
    have test := (fixed_packet_iff scope known
      (p := ⟨a, b⟩) ⟨valid, Unifying.Refines.refl valid⟩).mp
      (canMove _ ⟨valid, Unifying.Refines.refl valid⟩)
    obtain ⟨_, _, l, r⟩ := test _ _ ⟨σ, left, rfl⟩ ⟨τ, right, rfl⟩
    exact l.symm.trans r
  · intro fixed p good
    apply (fixed_packet_iff scope known good).mpr
    rintro x y ⟨σ, old, rfl⟩ ⟨τ, branch, rfl⟩
    exact ⟨τ, branch, fixed _ _ (prior_model good.2 branch) old, rfl⟩

theorem motion_ground_iff (scope : SupportedBindings (Before n) b)
    (known : Supported (Before n) a) (valid : Idempotent b) :
    (∀ p : Answer, BindingRefines b p.bindings →
      ∀ x y, Collected n b a [p] x [y] ↔ Together p a x y) ↔
      isGroundAtom (resolve b a) = true :=
  (motion_iff scope known valid).trans (determined_iff valid a)

/-- Filtering an answer stream by a caller assignment commutes with
committing its first packet exactly when the first substitution covers
every later solution. Packet values stay attached throughout. -/
theorem once_filter_iff (ps : List Answer) :
    (∀ σ, (ps.take 1).filter (fun p => agrees σ p.bindings) =
      (ps.filter (fun p => agrees σ p.bindings)).take 1) ↔
      Dominates (ps.map Answer.bindings) := by
  cases ps with
  | nil => simp [Dominates]
  | cons first rest =>
    constructor
    · intro can σ b member model
      refine ⟨first.bindings, rfl, ?_⟩
      by_contra no
      have empty : ((first :: rest).filter (fun p => agrees σ p.bindings)) = [] := by
        have none := (can σ).symm
        simp only [List.take_succ_cons, List.take_zero, List.filter_cons, agrees_iff,
          no, ite_false, List.filter_nil] at none
        simp only [List.filter_cons, agrees_iff, no, ite_false]
        cases h : rest.filter (fun p => agrees σ p.bindings) with
        | nil => rfl
        | cons p ps => rw [h] at none; cases none
      obtain ⟨p, present, rfl⟩ := List.mem_map.mp member
      have found : p ∈ (first :: rest).filter (fun q => agrees σ q.bindings) :=
        List.mem_filter.mpr ⟨present, (agrees_iff _ _).mpr model⟩
      exact (List.not_mem_nil (a := p)) (empty ▸ found)
    · intro leads σ
      by_cases good : Satisfies σ first.bindings
      · simp [agrees_iff, good]
      · have empty : (first :: rest).filter (fun p => agrees σ p.bindings) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro p present accepted
          obtain ⟨_, head, sat⟩ :=
            leads σ p.bindings (List.mem_map_of_mem present) ((agrees_iff _ _).mp accepted)
          cases head
          exact good sat
        rw [empty]
        simp [agrees_iff, good]

end Mettapedia.GSLT.Compilation.AnswerSearch.PacketScope
