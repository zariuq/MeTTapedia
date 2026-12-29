module

public import Mettapedia.OSLF.Syntax.LocatedReactions
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.Tactic.FinCases

/-!
# Processes and linear context classes in the parallel fragment

For the three-channel fragment with associativity, commutativity and
unit, both an agent and a linear context are determined by a multiset
of outputs. The two sorts of arrows are kept separate. The inventory
of a context is read by filling its hole with zero. Every such context
is equivalent to adding its inventory alongside the hole.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ParallelFragment.Inventory

abbrev Proc := Term psig [] PSrt.proc
abbrev OpenProc := Term psig [PSrt.proc] PSrt.proc
abbrev Value := TermQ ac1 [] PSrt.proc
abbrev Frame := LinearClass ac1 [] PSrt.proc PSrt.proc

def join (x y : OpenProc) : OpenProc :=
  .op POp.par (.cons x (.cons y .nil))

def pairSub (a b : OpenProc) : Sub psig [PSrt.proc,PSrt.proc] [PSrt.proc]
  | _, .zero => a
  | _, .succ .zero => b
  | _, .succ (.succ v) => nomatch v

def tripleSub (a b c : OpenProc) : Sub psig [PSrt.proc,PSrt.proc,PSrt.proc] [PSrt.proc]
  | _, .zero => a
  | _, .succ .zero => b
  | _, .succ (.succ .zero) => c
  | _, .succ (.succ (.succ v)) => nomatch v

theorem swap (x y : OpenProc) : EqClosure ac1 (join x y) (join y x) := by
  have h : EqClosure ac1 (bind (pairSub x y) (instantiate emptyBody commAx.lhs))
      (bind (pairSub x y) (instantiate emptyBody commAx.rhs)) :=
    EqClosure.ax_closed ac1 (Γ := [PSrt.proc]) ⟨0, by decide⟩ emptyBody (pairSub x y)
  simpa only [commAx, instantiate, instantiateArgs, bind, bindArgs, liftSub, pairSub, join] using h

theorem associate (x y z : OpenProc) :
    EqClosure ac1 (join (join x y) z) (join x (join y z)) := by
  have h : EqClosure ac1 (bind (tripleSub x y z) (instantiate emptyBody assocAx.lhs))
      (bind (tripleSub x y z) (instantiate emptyBody assocAx.rhs)) :=
    EqClosure.ax_closed ac1 (Γ := [PSrt.proc]) ⟨1, by decide⟩ emptyBody (tripleSub x y z)
  simpa only [assocAx, instantiate, instantiateArgs, bind, bindArgs, liftSub, tripleSub, join] using h

theorem unit : EqClosure ac1 (rightCtxt nulT) (.var .zero) := by
  have h : EqClosure ac1 (instantiate emptyBody unitAx.lhs) (instantiate emptyBody unitAx.rhs) := by
    rw [← bind_id (instantiate emptyBody unitAx.lhs), ← bind_id (instantiate emptyBody unitAx.rhs)]
    exact EqClosure.ax_closed ac1 (Γ := [PSrt.proc]) ⟨2, by decide⟩ emptyBody (fun _ x => .var x)
  simpa only [unitAx, instantiate, instantiateArgs, rightCtxt, nulT, weaken, rename, renameArgs] using h

theorem congruent {x x' y y' : OpenProc} (a : EqClosure ac1 x x') (b : EqClosure ac1 y y') :
    EqClosure ac1 (join x y) (join x' y') :=
  EqClosure.cong (S := psig) (E := ac1) POp.par (.cons a (.cons b .nil))

private theorem with_sibling {K : OpenProc} (p z : Proc) (h : EqClosure ac1 K (rightCtxt p)) :
    EqClosure ac1 (join K (weaken z)) (rightCtxt (parT p z)) :=
  (congruent h (.refl (weaken z))).trans (associate (.var .zero) (weaken p) (weaken z))

/-- The factor beside the hole is recovered from syntax. The argument
with zero uses is first strengthened out of the hole's scope. -/
theorem right_form : ∀ K : OpenProc, holeCount K = 1 → ∃ w : Proc, EqClosure ac1 K (rightCtxt w)
  | .var .zero, _ => ⟨nulT, unit.symm⟩
  | .var (.succ v), _ => nomatch v
  | .op POp.nul .nil, h => by contradiction
  | .op (POp.out n) .nil, h => by contradiction
  | .op POp.par (.cons x (.cons y .nil)), h => by
      change holeCount x + (holeCount y + 0) = 1 at h
      have split : holeCount x = 1 ∧ holeCount y = 0 ∨ holeCount x = 0 ∧ holeCount y = 1 := by omega
      rcases split with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · obtain ⟨w, hw⟩ := right_form x hx
        obtain ⟨v, _, rfl⟩ := exists_unweaken y hy
        exact ⟨_, with_sibling w v hw⟩
      · obtain ⟨w, hw⟩ := right_form y hy
        obtain ⟨v, _, rfl⟩ := exists_unweaken x hx
        exact ⟨_, (swap _ _).trans (with_sibling w v hw)⟩
termination_by K _ => termSize K
decreasing_by all_goals simp only [termSize, argsSize]; omega

def outputs (t : Proc) : Multiset (Fin 3) :=
  Multiset.replicate (countOut 0 t) 0 +
    (Multiset.replicate (countOut 1 t) 1 + Multiset.replicate (countOut 2 t) 2)

theorem count_outputs (t : Proc) (i : Fin 3) : (outputs t).count i = countOut i t := by
  fin_cases i <;> simp [outputs, Multiset.count_replicate]

def read : Value → Multiset (Fin 3) :=
  Quotient.lift outputs fun _ _ h => by
    ext i
    rw [count_outputs, count_outputs, countOut_invariant _ h]

def write (m : Multiset (Fin 3)) : Value :=
  Quotient.mk _ (rep (m.count 0) (m.count 1) (m.count 2))

theorem read_injective : Function.Injective read := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      intro eq
      apply Quotient.sound
      refine eq_of_countOut_eq fun i => ?_
      exact (count_outputs x i).symm.trans
        ((congrArg (Multiset.count i) eq).trans (count_outputs y i))

theorem read_write (m : Multiset (Fin 3)) : read (write m) = m := by
  ext i
  change (outputs _).count i = _
  rw [count_outputs, countOut_rep]
  fin_cases i <;> simp

theorem read_par (x y : Proc) :
    read (Quotient.mk _ (parT x y)) = read (Quotient.mk _ x) + read (Quotient.mk _ y) := by
  change outputs (parT x y) = outputs x + outputs y
  ext i
  rw [Multiset.count_add, count_outputs, count_outputs, count_outputs, countOut_par]

def around (p : Proc) : Frame :=
  ⟨Quotient.mk _ (rightCtxt p), by
    obtain ⟨K, h⟩ := LinCtx.exists_linCtx_of_holeCount (rightCtxt p) (holeCount_rightCtxt p)
    exact ⟨K, congrArg (Quotient.mk _) h⟩⟩

theorem around_surjective : Function.Surjective around := by
  intro K
  obtain ⟨L, rfl⟩ := LinearClass.representative _ K
  obtain ⟨p, hp⟩ := right_form L.toTerm L.holeCount_toTerm
  exact ⟨p, Subtype.ext (Quotient.sound hp.symm)⟩

theorem read_around (p : Proc) (x : Value) :
    read (LinearClass.plug ac1 (around p) x) = read x + read (Quotient.mk _ p) := by
  induction x using Quotient.inductionOn with
  | _ x =>
    change read (Quotient.mk _ (parT x (inst (weaken p) x))) = _
    rw [inst_weaken, read_par]

def outside (K : Frame) : Multiset (Fin 3) :=
  read (LinearClass.plug ac1 K (Quotient.mk _ nulT))

theorem outside_around (p : Proc) : outside (around p) = read (Quotient.mk _ p) := by
  have zero : read (Quotient.mk _ nulT) = 0 := by
    change outputs nulT = _
    simp [outputs, nulT, countOut, countOutArgs, headCount]
  rw [outside, read_around, zero, zero_add]

theorem outside_injective : Function.Injective outside := by
  intro K L
  obtain ⟨p, rfl⟩ := around_surjective K
  obtain ⟨q, rfl⟩ := around_surjective L
  rw [outside_around, outside_around]
  intro eq
  have same : EqClosure ac1 p q := Quotient.exact (read_injective eq)
  apply Subtype.ext
  exact Quotient.sound (congruent (.refl (.var .zero))
    (eqClosure_rename (LinCtx.shift psig PSrt.proc) same))

theorem outside_surjective : Function.Surjective outside := by
  intro m
  exact ⟨around (rep (m.count 0) (m.count 1) (m.count 2)), (outside_around _).trans (read_write m)⟩

theorem read_plug (K : Frame) (x : Value) :
    read (LinearClass.plug ac1 K x) = read x + outside K := by
  obtain ⟨p, rfl⟩ := around_surjective K
  rw [outside_around, read_around]

theorem outside_comp (K L : Frame) :
    outside (LinearClass.comp ac1 K L) = outside L + outside K := by
  change read (LinearClass.plug ac1 (LinearClass.comp ac1 K L) _) = _
  rw [LinearClass.plug_comp, read_plug]
  rfl

theorem outside_empty : outside (LinearClass.emptyFrame ac1 [] PSrt.proc) = 0 := by
  rw [outside, LinearClass.plug_empty]
  change outputs nulT = _
  simp [outputs, nulT, countOut, countOutArgs, headCount]

end Mettapedia.OSLF.Binding.ParallelFragment.Inventory
