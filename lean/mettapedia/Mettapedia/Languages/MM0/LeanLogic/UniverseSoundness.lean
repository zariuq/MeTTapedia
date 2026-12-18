module

import all Lean.Level
public import Mettapedia.Languages.MM0.LeanLogic.Universe

/-!
# Soundness of universe proof synthesis

Success of the actual proof producer entails well-formedness and equality
at every valuation, including valuations shorter than the parameter list.
The branch comparison does not call an external decision procedure.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.Universe

open Lean4Lean

theorem num_injective : Function.Injective num := by
  intro i
  induction i with
  | zero => intro j h; cases j <;> first | rfl | contradiction
  | succ i ih =>
    rintro (_|j) h
    · contradiction
    · exact congrArg Nat.succ (ih (Kernel.Preterm.app.inj h).2)

theorem level_injective : Function.Injective level := by
  intro x
  induction x <;> intro y h <;> cases y <;>
    simp [level,op,Symbol.ctorIdx,num_injective.eq_iff] at h ⊢ <;>
    first | assumption | (apply_assumption; exact h)
          | exact ⟨by apply_assumption; exact h.1, by apply_assumption; exact h.2⟩

theorem bit_sound {m : List Bool} {i : Nat} {b : Bool} {p : Proof}
    (h : bit m i = some (b,p)) : m[i]? = some b := by
  induction m generalizing i p b with
  | nil => simp [bit] at h
  | cons c m ih =>
    cases i with
    | zero => simp [bit] at h; simp [h.1]
    | succ i =>
      cases e : bit m i with
      | none => simp [bit,e] at h
      | some x =>
        obtain ⟨d,r⟩ := x
        simp [bit,e] at h
        rw [List.getElem?_cons_succ,ih e,h.1]

def agrees (ns : List Nat) (k : Nat) (m : List Bool) :=
  ∀ i b, m[i]? = some b → b = decide (0 < ns.getD (i+k) 0)

def correct (ns : List Nat) (m : List Bool) (a : VLevel) (x : Branch) :=
  a.WF m.length ∧ x.result.eval (ns.map Nat.pred) = a.eval ns ∧
  x.pos = decide (0 < a.eval ns)

theorem residual (ns : List Nat) (i : Nat) :
    (ns.map Nat.pred).getD i 0 = (ns.getD i 0).pred := by
  simp only [List.getD,List.getElem?_map]
  cases ns[i]? <;> rfl

theorem raise_eval (a : VLevel) (ns : List Nat) :
    (raiseLevel a).eval ns = a.eval ns + 1 := by
  induction a <;> simp [raiseLevel,VLevel.eval, *]

theorem branch_sound {ns : List Nat} {m : List Bool} (fit : agrees ns 0 m)
    {a : VLevel} {x : Branch} (h : branch m a = some x) : correct ns m a x := by
  induction a generalizing x with
  | zero =>
    simp [branch] at h
    subst x
    simp [correct,VLevel.WF,VLevel.eval]
  | param i =>
    cases e : bit m i with
    | none => simp [branch,e] at h
    | some y =>
      obtain ⟨b,p⟩ := y
      have atBit := bit_sound e
      have hi := fit i b atBit
      have lt : i < m.length := by
        by_contra! h
        simp [List.getElem?_eq_none (by omega : m.length ≤ i)] at atBit
      simp [branch,e] at h
      subst x
      cases b <;> simp [correct,VLevel.WF,VLevel.eval,lt] at hi ⊢ <;>
        have := residual ns i <;> simp at this <;> omega
  | succ a ih =>
    cases e : branch m a with
    | none => simp [branch,e] at h
    | some y =>
      obtain ⟨wf,eq,_⟩ := ih e
      simp [branch,e] at h
      subst x
      simp [correct,VLevel.WF,VLevel.eval,raise_eval,wf,eq]
  | max a b ih ik | imax a b ih ik =>
    cases e : branch m a with
    | none => simp [branch,e] at h
    | some y =>
      cases f : branch m b with
      | none => simp [branch,e,f] at h
      | some z =>
        obtain ⟨wfa,ea,pa⟩ := ih e
        obtain ⟨wfb,eb,pb⟩ := ik f
        simp [branch,e,f] at h
        subst x
        by_cases nz : 0 < b.eval ns <;>
          simp [correct,combine,VLevel.WF,VLevel.eval,Lean.Nat.imax,wfa,wfb,ea,eb,pa,pb,nz] <;> first | omega | grind

private theorem bind_two (x y : Option Proof) (f : Proof → Proof → Proof) :
    (x.bind fun a => y.bind fun b => some (f a b)).isSome = (x.isSome && y.isSome) := by
  cases x <;> cases y <;> rfl

theorem order_sound (steps : Nat) (a b : VLevel) (ns : List Nat)
    (ok : (order steps a b).isSome) : a.eval ns ≤ b.eval ns := by
  fun_induction order steps a b <;>
    simp_all [VLevel.eval,bind_two] <;> first | omega | grind

/-- Follow the unique mask selected by an arbitrary valuation. This
uses both children of every fork as the producer requires. -/
theorem split_sound (a b : VLevel) (ns : List Nat) (k : Nat) (m : List Bool)
    (fit : agrees ns k m) (ok : (split a b k m).isSome) :
    a.WF (k + m.length) ∧ b.WF (k + m.length) ∧ a.eval ns = b.eval ns := by
  induction k generalizing m with
  | zero =>
    simp only [Nat.zero_add]
    rw [split] at ok
    cases ex : branch m a with
    | none => simp [ex] at ok
    | some x =>
      cases ey : branch m b with
      | none => simp [ex,ey] at ok
      | some y =>
        have ⟨wfa,ea,_⟩ := branch_sound fit ex
        have ⟨wfb,eb,_⟩ := branch_sound fit ey
        simp [ex,ey,bind_two] at ok
        refine ⟨wfa,wfb,?_⟩
        rw [← ea,← eb]
        exact Nat.le_antisymm (order_sound _ _ _ _ ok.1) (order_sound _ _ _ _ ok.2)
  | succ k ih =>
    simp [split,bind_two] at ok
    let x := decide (0 < ns.getD k 0)
    have agree : agrees ns k (x::m) := by
      rintro (_|i) c h
      · simpa [x] using (show some c = some x from h.symm)
      · rw [List.getElem?_cons_succ] at h
        rw [Nat.succ_add]
        exact fit i c h
    have selected : (split a b k (x::m)).isSome := by
      cases x
      · exact ok.1
      · exact ok.2
    rw [show k + 1 + m.length = k + (x::m).length by rw [List.length_cons]; omega]
    exact ih _ agree selected

theorem prove_sound (n : Nat) (a b : VLevel) (hit : (prove n a b).isSome) :
    a.WF n ∧ b.WF n ∧ a ≈ b := by
  unfold prove at hit
  split at hit
  · rename_i same
    obtain rfl := level_injective same
    have wf := (reflexive_exists _ _).mp hit
    exact ⟨wf,wf,rfl⟩
  · rw [Option.isSome_map] at hit
    have all (ns : List Nat) := split_sound a b ns n [] (by simp [agrees]) hit
    exact ⟨(all []).1,(all []).2.1,VLevel.equiv_def.mpr fun ns => (all ns).2.2⟩

theorem refuses_wrong_level (n : Nat) : (prove n .zero (.succ .zero)).isSome = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have wrong := VLevel.equiv_def.mp (prove_sound _ _ _ hit).2.2 []
  contradiction

theorem refuses_free_parameter (n : Nat) (b : VLevel) :
    (prove n (.param n) b).isSome = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  exact Nat.lt_irrefl n (prove_sound _ _ _ hit).1

#print axioms prove_sound
#print axioms refuses_wrong_level
#print axioms refuses_free_parameter

end Mettapedia.Languages.MM0.LeanLogic.Universe
