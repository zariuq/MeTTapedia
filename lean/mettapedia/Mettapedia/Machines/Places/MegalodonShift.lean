module

public import Mettapedia.Languages.Megalodon.SourceScopeInvariant
public import Mettapedia.Languages.Megalodon.TermABTRefinement

/-!
# Sharing shifts across Megalodon's surface and kernel

The kernel enters all type regions. The source walk enters a type
application but leaves an abstraction or quantification over types
alone. Agreement for a nonzero upward shift is equivalent to a local
scope condition at precisely those boundaries. That condition also
suffices for downward shifts, including the failed removals.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.MegalodonShift

open Mettapedia.Languages.Megalodon
open SourceScopeInvariant
open TermABTRefinement (encode encode_shift)
open Mettapedia.GSLT.LanguageDef

local notation "Tree" => MathdataKernel.Tm

/-- This condition is relative to the starting cutoff and includes
term binders traversed before the ignored type binder. -/
def Allowed (cut : Nat) : Tree → Prop
  | .db _ | .named _ | .prim _ => True
  | .app a b | .imp a b => Allowed cut a ∧ Allowed cut b
  | .lam _ b | .all _ b => Allowed (cut+1) b
  | .typeApp f _ => Allowed cut f
  | .typeLam b | .typeAll b => Scoped cut b

def move (deep : Bool) (delta : Int) (cut : Nat) : Tree → Option Tree
  | .db i => if i < cut then some (.db i)
      else if i + delta < (cut : Int) then none else some (.db (i+delta).toNat)
  | .named s => some (.named s)
  | .prim p => some (.prim p)
  | .app f x => return .app (← move deep delta cut f) (← move deep delta cut x)
  | .imp a b => return .imp (← move deep delta cut a) (← move deep delta cut b)
  | .lam a b => return .lam a (← move deep delta (cut+1) b)
  | .all a b => return .all a (← move deep delta (cut+1) b)
  | .typeApp f u => return .typeApp (← move deep delta cut f) u
  | .typeLam b => if deep then return .typeLam (← move deep delta cut b) else some (.typeLam b)
  | .typeAll b => if deep then return .typeAll (← move deep delta cut b) else some (.typeAll b)

theorem closed {t : Tree} {cut : Nat} (ok : Scoped cut t) (delta : Int) :
    move true delta cut t = some t := by
  induction t generalizing cut with
  | db i => simp [move,show i < cut from ok]
  | prim | named => rfl
  | app _ _ ih jh | imp _ _ ih jh => simp [move,ih ok.1,jh ok.2]
  | lam _ _ ih | all _ _ ih => simp [move,ih (cut := cut+1) ok]
  | typeApp _ _ ih | typeLam _ ih | typeAll _ ih => simp [move,ih (cut := cut) ok]

theorem signed {cut : Nat} {t : Tree} (guard : Allowed cut t) (delta : Int) :
    move false delta cut t = move true delta cut t := by
  induction t generalizing cut with
  | db | prim | named => rfl
  | app _ _ ih jh | imp _ _ ih jh => simp only [move,ih guard.1,jh guard.2]
  | lam _ _ ih | all _ _ ih => simp only [move,ih (cut := cut+1) guard]
  | typeApp _ _ ih => simp only [move,ih (cut := cut) guard]
  | typeLam b | typeAll b => simp [move,closed (t := b) (cut := cut) guard]

theorem upward (cut amount : Nat) (t : Tree) :
    move true amount cut t = some (MathdataKernel.Tm.shift cut amount t) := by
  induction t generalizing cut with
  | db i =>
    by_cases small : i < cut
    · simp [move, MathdataKernel.Tm.shift,small]
    have safe : ¬ (i : Int) + amount < cut := by omega
    simp [move, MathdataKernel.Tm.shift,small,safe]
    omega
  | prim | named => rfl
  | app _ _ ih jh | imp _ _ ih jh => simp [move,MathdataKernel.Tm.shift,ih,jh]
  | lam _ _ ih | all _ _ ih | typeApp _ _ ih | typeLam _ ih | typeAll _ ih =>
    simp [move,MathdataKernel.Tm.shift,ih]

theorem fixed {amount : Nat} (positive : 0 < amount) (cut : Nat) (t : Tree) :
    MathdataKernel.Tm.shift cut amount t = t ↔ Scoped cut t := by
  induction t generalizing cut with
  | db i => simp [MathdataKernel.Tm.shift,Scoped]; omega
  | prim | named => simp [MathdataKernel.Tm.shift,Scoped]
  | app _ _ ih jh | imp _ _ ih jh => simp [MathdataKernel.Tm.shift,Scoped,ih,jh]
  | lam _ _ ih | all _ _ ih | typeApp _ _ ih | typeLam _ ih | typeAll _ ih =>
    simp [MathdataKernel.Tm.shift,Scoped,ih]

theorem precise {amount : Nat} (positive : 0 < amount) (cut : Nat) (t : Tree) :
    move false amount cut t = some (MathdataKernel.Tm.shift cut amount t) ↔ Allowed cut t := by
  induction t generalizing cut with
  | db i | prim i =>
    exact iff_of_true (by apply Eq.trans (signed (by trivial) _) (upward ..)) (by trivial)
  | named => exact iff_of_true rfl trivial
  | app a b ih jh | imp a b ih jh =>
    simp [move,MathdataKernel.Tm.shift,Allowed,Option.bind_eq_some_iff,ih,jh]
  | lam _ _ ih | all _ _ ih | typeApp _ _ ih =>
    simp [move,MathdataKernel.Tm.shift,Allowed,Option.bind_eq_some_iff,ih]
  | typeLam b | typeAll b =>
    simp [move,MathdataKernel.Tm.shift,Allowed,eq_comm (a := b),fixed positive]

theorem all_moves (cut : Nat) (t : Tree) :
    (∀ delta, move false delta cut t = move true delta cut t) ↔ Allowed cut t := by
  refine ⟨?_,signed⟩
  intro all
  exact (precise (amount := 1) (by decide) cut t).mp ((all _).trans (upward ..))

theorem protected_allowed {t : Tree} (ok : Protected t) (cut : Nat) : Allowed cut t := by
  induction t generalizing cut with
  | prim | named | db => trivial
  | app _ _ l r | imp _ _ l r => exact ⟨l ok.1 _, r ok.2 _⟩
  | lam _ _ ih | all _ _ ih => exact ih ok _
  | typeApp _ _ ih => exact ih ok.2 _
  | typeLam | typeAll => exact scoped_mono ok.1 (Nat.zero_le _)

theorem common_shift {t : Tree} (ok : Protected t) :
    (move false 1 0 t).map encode =
      some (SignatureIndexedABT.Term.lift 0 1 (encode t)) := by
  rw [signed (protected_allowed ok _),← encode_shift]
  exact congrArg (Option.map encode) (upward 0 1 t)

theorem broader :
    let t := MathdataKernel.Tm.lam .prop (.typeAll (.db 0))
    ¬ Protected t ∧ Allowed 0 t ∧ move false (-1) 0 t = some t := by
  exact ⟨by decide,Nat.zero_lt_succ _,rfl⟩

theorem unsafe_skip :
    move false 1 0 (.typeAll (.db 0)) = some (.typeAll (.db 0)) ∧
    move true 1 0 (.typeAll (.db 0)) = some (.typeAll (.db 1)) ∧
    move true (-1) 0 (.typeAll (.db 0)) = none :=
  ⟨rfl,rfl,rfl⟩

end Mettapedia.Machines.Places.MegalodonShift
