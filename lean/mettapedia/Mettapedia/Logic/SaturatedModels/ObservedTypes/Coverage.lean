module

public import Mettapedia.Logic.NonPerception
public import Mettapedia.Logic.LP.FiniteClauseCover
public import Mettapedia.Logic.SaturatedModels.ObservedTypes.Revision

/-! # What an empty observation establishes

Fix the question (including revision and interpretation) before taking
extensions of the evidence list. A future adds observations of this same
question. A change to the question is not a future in this frame.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.ObservedTypes.Coverage

open Mettapedia.Logic.NonPerception
open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.SaturatedModels.Regular

universe u v w

variable {X : Type*}

def frame (hit : X → Bool) : Frame (List X) where
  Future xs ys := xs ⊆ ys
  future_refl _ := List.Subset.refl _
  Perceived xs := xs.any hit = true

/-- An item-by-item obligation. No flag supplied by the searcher. -/
def Adequate (hit : X → Bool) (xs : List X) : Prop :=
  ∀ x, ∃ y ∈ xs, hit x = hit y

theorem sufficient {hit : X → Bool} {xs : List X} (h : Adequate hit xs) :
    (frame hit).Perceptible xs := by
  intro ys _ found
  obtain ⟨x, _, hx⟩ := List.any_eq_true.mp found
  obtain ⟨y, hy, eq⟩ := h x
  exact List.any_eq_true.mpr ⟨y, hy, eq.symm.trans hx⟩

theorem absence {hit : X → Bool} {xs : List X} (h : Adequate hit xs)
    (miss : xs.any hit = false) : ¬ ∃ x, hit x = true := by
  apply Frame.refutes_of_perceptible (F := frame hit) _ _ (sufficient h)
  · change ¬ xs.any hit = true
    simp [miss]
  · intro ys found
    obtain ⟨x, _, hx⟩ := List.any_eq_true.mp found
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩ ys
    exact ⟨x :: ys, List.subset_cons_of_subset _ (List.Subset.refl _),
      List.any_eq_true.mpr ⟨x, List.mem_cons_self, hx⟩⟩

section Observers

variable {σ : LPSignature.{u,u,v,u}} {Q : Type w} {A : DTA σ Q}
  {rows : List (GroundTerm σ)}

theorem rows_adequate (closed : Closed A rows) (test : Q → Bool) :
    Adequate (test ∘ A.evalGround) rows := by
  intro t
  obtain ⟨r, hr, h⟩ := closed.covers t
  exact ⟨r, hr, congrArg test h.symm⟩

theorem absent_everywhere (closed : Closed A rows) (test : Q → Bool)
    (miss : rows.any (test ∘ A.evalGround) = false) :
    ∀ x, test (A.evalGround x) = false := by
  intro x
  exact Bool.eq_false_iff.mpr fun h => absence (rows_adequate closed test) miss ⟨x, h⟩

open Plans in
theorem unsound_prefix :
    [done,ask].any (fun t => !(Consented (see.evalGround t))) = false ∧
    ¬ Adequate (fun t => !(Consented (see.evalGround t))) [done,ask] := by
  refine ⟨by decide, fun h => ?_⟩
  exact absence h (by decide) ⟨act, by decide⟩

end Observers

namespace Tables

open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.LP.ClauseModels.FiniteCover

variable {k m f : ℕ} (ar : Fin m → ℕ) (far : Fin f → ℕ) (n : ℕ)

/-- Operation columns use base n. Argument addresses use the same
left-to-right convention as predicate columns. -/
def operations : ((s : Fin f) → (Fin (far s) → Fin n) → Fin n) ≃
    Fin (∏ s, n ^ (n ^ far s)) :=
  (Equiv.piCongrRight fun s =>
    (Equiv.arrowCongr (digits (far s) n) (Equiv.refl _)).trans finFunctionFinEquiv).trans
      finPiFinEquiv

abbrev count (k : ℕ) :=
  (∏ r, 2 ^ (n ^ ar r)) * ((∏ s, n ^ (n ^ far s)) * n ^ k)

variable {V : Type}

/-- Include proper operations as well as constants, without assuming
the signature is function-free. The finite bound stays in the conclusion. -/
def index : ClauseModels.Tables (signatureOf k ar V far) n ≃ Fin (count ar far n k) :=
  let split : ClauseModels.Tables (signatureOf k ar V far) n ≃
      ((r : Fin m) → (Fin (ar r) → Fin n) → Bool) ×
      ((s : Fin f) → (Fin (far s) → Fin n) → Fin n) × (Fin k → Fin n) :=
    { toFun T := (T.pred, T.func, T.constant)
      invFun p := ⟨p.2.2, p.2.1, p.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  split.trans ((Equiv.prodCongr (columns n ar)
    ((Equiv.prodCongr (operations far n) finFunctionFinEquiv).trans finProdFinEquiv)).trans
      finProdFinEquiv)

def allTables : List (ClauseModels.Tables (signatureOf k ar V far) n) :=
  (List.finRange _).map (index ar far n).symm

theorem tables_adequate (hit : ClauseModels.Tables (signatureOf k ar V far) n → Bool) :
    Adequate hit (allTables ar far n) := by
  intro T
  refine ⟨T, List.mem_map.mpr ⟨index ar far n T, List.mem_finRange _, ?_⟩, rfl⟩
  exact Equiv.symm_apply_apply _ _

abbrev Falsifiers (cs : Problem (signatureOf k ar V far)) :=
  Fin (count ar far n k) → Fin cs.length × (V → Fin n)

/-- A different falsifying clause and valuation may be submitted at each
address. The receiver selects the interval and reconstructs the table. -/
def replay (cs : Problem (signatureOf k ar V far))
    (p : Falsifiers ar far n cs) : Bool :=
  decide (∀ i, (cs.get (p i).1).any
    (accepts ((index ar far n).symm i) (p i).2) = false)

theorem replay_excludes (cs : Problem (signatureOf k ar V far))
    {p : Falsifiers ar far n cs} (ok : replay ar far n cs p = true)
    (U : ClauseModels.Tables (signatureOf k ar V far) n) :
    ¬ @Models _ cs (Fin n) U.structureOf := by
  intro valid
  let i := index ar far n U
  have bad := of_decide_eq_true ok i
  have eq : (index ar far n).symm i = U := Equiv.symm_apply_apply _ _
  rw [eq] at bad
  obtain ⟨l, hl, yes⟩ := valid _ (cs.get_mem (p i).1) (p i).2
  have yes' := List.any_eq_true.mpr ⟨l, hl, (accepts_iff U _ _).mpr yes⟩
  rw [yes'] at bad
  contradiction

variable [Fintype V] [DecidableEq V]

theorem absent_at_size (cs : Problem (signatureOf k ar V far)) (pos : 0 < n)
    (miss : (allTables ar far n).any (fun T => check T cs) = false) :
    ¬ ∃ U : ClauseModels.Tables (signatureOf k ar V far) n,
        @Models _ cs (Fin n) U.structureOf := by
  rintro ⟨U, ok⟩
  exact absence (tables_adequate ar far n (fun T => check T cs)) miss
    ⟨U, (check_iff U cs).mpr ⟨pos, ok⟩⟩


namespace Involution

abbrev predicates : Fin 0 → ℕ := Fin.elim0
abbrev unary : Fin 1 → ℕ := fun _ => 1
abbrev sign := signatureOf 1 predicates Unit unary
def s (t : Term sign) : Term sign := .app 0 (fun _ => t)
def x : Term sign := .var ()
def z : Term sign := .const 0
def laws : Problem sign := [
    [.pos (.inr (s (s x),x))], [.neg (.inr (s x,x))], [.neg (.inr (s z,z))]]

theorem three_only :
    ¬ ∃ U : ClauseModels.Tables sign 3, @Models sign laws (Fin 3) U.structureOf := by
  apply absent_at_size predicates unary 3 laws (by decide)
  decide +kernel

theorem two_through_three : search laws 3 = true := by
  apply (search_iff laws 3).mpr
  let U : ClauseModels.Tables sign 2 := ⟨fun _ => 0, fun _ q => Fin.rev (q 0), fun r => Fin.elim0 r⟩
  refine ⟨2, by decide, by decide, U, ((check_iff U laws).mp ?_).2⟩
  unfold U
  decide +kernel

end Involution

#print axioms Involution.three_only
#print axioms Involution.two_through_three
end Tables

#print axioms Tables.replay_excludes
#print axioms absence
#print axioms absent_everywhere
#print axioms Tables.absent_at_size

end Mettapedia.Logic.SaturatedModels.ObservedTypes.Coverage
