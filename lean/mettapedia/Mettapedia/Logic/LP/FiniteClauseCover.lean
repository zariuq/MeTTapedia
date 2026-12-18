module

public import Mettapedia.Logic.LP.FiniteClauseModels
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Numbered counterexamples for all finite relational structures

Each entry of a negative certificate points to a clause and supplies an
assignment falsifying it. A rank determines a structure, not an assignment.
The checker needs no search for an assignment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.ClauseModels.FiniteCover

open FirstOrderBridge

abbrev signatureOf (k : ℕ) {m : ℕ} (ar : Fin m → ℕ)
    (V : Type) {F : Type} (far : F → ℕ) : LPSignature where
  constants := Fin k
  vars := V
  functionSymbols := F
  functionArity := far
  relationSymbols := Fin m
  relationArity := ar

abbrev relational (k v : ℕ) {m : ℕ} (ar : Fin m → ℕ) :=
  signatureOf k ar (Fin v) Empty.elim

variable {m : ℕ} (k v n : ℕ) (ar : Fin m → ℕ)

def digits : (Fin v → Fin n) ≃ Fin (n ^ v) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv

def columns : ((r : Fin m) → (Fin (ar r) → Fin n) → Bool) ≃
    Fin (∏ r, 2 ^ (n ^ ar r)) :=
  (Equiv.piCongrRight fun r =>
    (Equiv.arrowCongr (digits (ar r) n) finTwoEquiv.symm).trans finFunctionFinEquiv).trans
      finPiFinEquiv

/-- Ranking does not depend on the variable supply or a choice of
particular empty type for the proper function symbols. -/
def tableRank (V : Type) {F : Type} (far : F → ℕ) (empty : IsEmpty F) :
    Tables (signatureOf k ar V far) n ≃ Fin ((∏ r, 2 ^ (n ^ ar r)) * n ^ k) :=
  let split : Tables (signatureOf k ar V far) n ≃
      ((r : Fin m) → (Fin (ar r) → Fin n) → Bool) × (Fin k → Fin n) := {
    toFun T := (T.pred, T.constant)
    invFun p := ⟨p.2,fun e => (empty.false e).elim,p.1⟩
    left_inv := by
      rintro ⟨c,f,p⟩
      exact congrArg (fun g => Tables.mk c g p) (funext fun e => (empty.false e).elim)
    right_inv _ := rfl }
  split.trans ((Equiv.prodCongr (columns n ar) finFunctionFinEquiv).trans finProdFinEquiv)

def rank : Tables (relational k v ar) n ≃ Fin ((∏ r, 2 ^ (n ^ ar r)) * n ^ k) :=
  tableRank k n ar (Fin v) Empty.elim inferInstance

variable {k v n ar}

abbrev Size (k : ℕ) := Fin (max 1 k)
abbrev Rank (k : ℕ) (ar : Fin m → ℕ) (size : Size k) :=
  Fin ((∏ r, 2 ^ ((size.val + 1) ^ ar r)) * (size.val + 1) ^ k)

abbrev Counter (cs : Problem (relational k v ar)) (j : Size k) :=
  Fin cs.length × (Fin v → Fin (j.val + 1))

abbrev Certificate (cs : Problem (relational k v ar)) :=
  (j : Size k) → Rank k ar j → Counter cs j

def challenge (cs : Problem (relational k v ar)) (j : Size k) (i : Rank k ar j)
    (w : Counter cs j) : Bool :=
  let T := (rank k v (j.val + 1) ar).symm i
  !(cs.get w.1).any (accepts T w.2)

/-- A family with a missing or duplicated address cannot be submitted
as a total function on the finite rank space. -/
def verify (cs : Problem (relational k v ar)) (p : Certificate cs) : Bool :=
  decide (∀ j i, challenge cs j i (p j i) = true)

theorem challenge_iff (cs : Problem (relational k v ar)) (j : Size k) (i : Rank k ar j) :
    (∃ w, challenge cs j i w = true) ↔
    check ((rank k v (j.val+1) ar).symm i) cs = false := by
  let T := (rank k v (j.val+1) ar).symm i
  change _ ↔ check T cs = false
  rw [← Bool.not_eq_true, check_iff]
  simp only [Nat.succ_pos, true_and, Models]
  constructor
  · rintro ⟨⟨idx,ρ⟩, fail⟩ model
    obtain ⟨l,hl,yes⟩ := model _ (cs.get_mem idx) ρ
    have truth := List.any_eq_true.mpr ⟨l, hl, (accepts_iff T ρ l).mpr yes⟩
    change (!(cs.get idx).any (accepts T ρ)) = true at fail
    rw [truth] at fail
    contradiction
  · intro missing
    push Not at missing
    obtain ⟨c,hc,ρ,miss⟩ := missing
    obtain ⟨idx,rfl⟩ := List.mem_iff_get.mp hc
    refine ⟨(idx,ρ), ?_⟩
    change (!(cs.get idx).any (accepts T ρ)) = true
    simpa [accepts_iff] using miss

theorem cover_iff (cs : Problem (relational k v ar)) :
    (∃ p, verify cs p = true) ↔ search cs (max 1 k) = false := by
  simp only [verify, search, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨p,h⟩ ⟨j,T,valid⟩
    have h' := (challenge_iff cs j (rank k v (j.val+1) ar T)).mp
      ⟨_, h j (rank k v (j.val+1) ar T)⟩
    rw [Equiv.symm_apply_apply, valid] at h'
    contradiction
  · intro h
    have all (j : Size k) (i : Rank k ar j) : ∃ w, challenge cs j i w = true := by
      apply (challenge_iff cs j i).mpr
      exact Bool.eq_false_iff.mpr (fun positive => h ⟨j,_,positive⟩)
    choose p yes using all
    exact ⟨p,yes⟩

theorem no_model {cs : Problem (relational k v ar)} {D : Type*}
    [(language (relational k v ar)).Structure D] [Nonempty D]
    {p : Certificate cs} (valid : verify cs p = true) : ¬ Models cs D :=
  excludes (inferInstanceAs (IsEmpty Empty))
    (by simp [bound, relational, signatureOf]) ((cover_iff cs).mp ⟨p, valid⟩)

namespace TwoNames

def arities : Fin 0 → ℕ := Fin.elim0
abbrev signature := relational 2 2 arities

def clauses : Problem signature :=
  [[.neg (.inr (.const 0,.const 1))], [.pos (.inr (.var 0,.var 1))]]

/-- For size two, ranks 1 and 2 denote different constant values.
There the second clause fails at a pair of different objects. -/
def certificate : Certificate clauses :=
  fun j i =>
    if h : 0 < j.val then
      if i.val = 1 ∨ i.val = 2 then
        (⟨1,by decide⟩, fun x => if x = 0 then ⟨1,by omega⟩ else 0)
      else (⟨0,by decide⟩, fun _ => 0)
    else (⟨0,by decide⟩, fun _ => 0)

def wrong : Certificate clauses := fun _ _ => (⟨0,by decide⟩, fun _ => 0)

set_option maxHeartbeats 1500000 in
theorem accepted : verify clauses certificate = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem repeated_claim_refused : verify clauses wrong = false := by decide +kernel

theorem impossible {D : Type*} [(language signature).Structure D] [Nonempty D] :
    ¬ Models clauses D := no_model accepted

end TwoNames

end Mettapedia.Logic.LP.ClauseModels.FiniteCover
