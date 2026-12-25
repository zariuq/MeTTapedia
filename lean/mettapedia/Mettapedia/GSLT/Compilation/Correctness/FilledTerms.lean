module

public import Mettapedia.GSLT.Compilation.Correctness.DisplayCongruence
public import Mettapedia.GSLT.Compilation.Correctness.SettledRenaming

/-!
# The terms that a language can write

Each constructor in such a term has all its arguments. A collection lists all
its members, or it ends in a variable of a given set. This is kept by
computation and by the laws of collections. It is also kept by a
substitution that puts such a term for each variable, and a collection or a
variable of the new set for each variable of the old one. If one of two terms
of the same value has this property, then so has the other. Hence the terms
that take part in an inequality are those that can be written and those that
display them.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConstructorNames (collLit collNil collCons collOf? collNilName collConsName)
open ConversionCoherence (StepStar)

variable {n m : Nat} {need : DeclName → Nat}

private theorem both {x y : Bool} (hx : x) (hy : y) : x && y := Bool.and_eq_true_iff.mpr ⟨hx,hy⟩

private theorem parts {x y : Bool} (h : x && y) : x ∧ y := Bool.and_eq_true_iff.mp h

/-! ### Substitution and computation -/

theorem missing_subst {W : Fin n → Bool} {W' : Fin m → Bool} {s : Assignment n m}
    (ends : ∀ i, W i → missing W' (s i) = some 0) {t : Term n} {k : Nat}
    (h : missing W t = some k) : missing W' (subst s t) = some k := by
  induction t generalizing k with
  | var i =>
    unfold missing at h
    split at h
    · cases h
      exact ends i ‹_›
    · cases h
  | const => exact h
  | app f x hf _ => exact supplied_some.mpr (hf ends (supplied_some.mp h))
  | _ => cases h

theorem missing_step {t u : Term n}
    (step : StepCore Tower.rules.computation Tower.rules.headEq t u) :
    ∀ {W : Fin n → Bool} {k : Nat}, missing W t = some k → missing W u = some k := by
  induction step with
  | congAppFun _ ih => exact fun h => supplied_some.mpr (ih (supplied_some.mp h))
  | congAppArg => exact fun h => h
  | root bad => exact bad.elim
  | betaPi => exact fun h => by cases supplied_some.mp h
  | _ => exact fun h => by cases h

/-- The terms that are put in for the variables of the set have to be
collections or variables of the other set. -/
theorem filled_subst {W : Fin n → Bool} {W' : Fin m → Bool} {s : Assignment n m} {t : Term n}
    {k : List Bool} (h : filled need W k t) (ends : ∀ i, W i → missing W' (s i) = some 0)
    (hs : ∀ i, filled need W' [] (s i)) : filled need W' k (subst s t) := by
  have open_ {n m : Nat} {W : Fin n → Bool} {W' : Fin m → Bool} {s : Assignment n m}
      (ends : ∀ i, W i → missing W' (s i) = some 0) (i : Fin (n+1)) (h : up W i) :
      missing (up W') (liftSub s i) = some 0 := by
    cases i using Fin.cases with
    | zero => cases h
    | succ i => exact (missing_rename wk (up W') (s i)).trans (ends i h)
  have lifted {n m : Nat} {W' : Fin m → Bool} {s : Assignment n m}
      (hs : ∀ i, filled need W' [] (s i)) (i : Fin (n+1)) :
      filled need (up W') [] (liftSub s i) := by
    refine Fin.cases rfl (fun i => ?_) i
    exact (filled_rename need wk (up W') (s i) []).trans (hs i)
  induction t generalizing m k with
  | var i => exact filled_more (j := []) trivial (hs i)
  | const | head => exact h
  | pi a b ha hb | sigma a b ha hb =>
    exact both (ha (parts h).1 ends hs) (hb (parts h).2 (open_ ends) (lifted hs))
  | lam b hb => exact hb h (open_ ends) (lifted hs)
  | app f x hf hx =>
    have front := hf (parts h).1 ends hs
    exact both (filled_argument (missing_subst ends) front) (hx (parts h).2 ends hs)
  | pair f x hf hx => exact both (hf (parts h).1 ends hs) (hx (parts h).2 ends hs)
  | id a x y ha hx hy =>
    exact both (both (ha (parts (parts h).1).1 ends hs) (hx (parts (parts h).1).2 ends hs))
      (hy (parts h).2 ends hs)
  | fst p ih | snd p ih | refl p ih => exact ih h ends hs

theorem filled_step {t u : Term n}
    (step : StepCore Tower.rules.computation Tower.rules.headEq t u) :
    ∀ {W : Fin n → Bool} {k : List Bool}, filled need W k t → filled need W k u := by
  induction step with
  | betaPi b a =>
    intro W k h
    refine filled_subst (W := up W) (filled_more (j := []) trivial (parts h).1) (fun i h => ?_)
      fun i => ?_
    · cases i using Fin.cases with
      | zero => cases h
      | succ i => exact ite_eq_left h
    · exact Fin.cases (parts h).2 (fun _ => rfl) i
  | betaSigmaFst => exact fun h => filled_more (j := []) trivial (parts h).1
  | betaSigmaSnd => exact fun h => filled_more (j := []) trivial (parts h).2
  | head => exact fun h => h
  | root bad => exact bad.elim
  | congPiDom _ ih | congSigmaDom _ ih | congAppFun _ ih | congPairFst _ ih =>
    exact fun h => both (ih (parts h).1) (parts h).2
  | congAppArg step ih =>
    exact fun h => both (filled_argument (missing_step step) (parts h).1) (ih (parts h).2)
  | congPiCod _ ih | congSigmaCod _ ih | congPairSnd _ ih =>
    exact fun h => both (parts h).1 (ih (parts h).2)
  | congIdTy _ ih =>
    exact fun h => both (both (ih (parts (parts h).1).1) (parts (parts h).1).2) (parts h).2
  | congIdLeft _ ih =>
    exact fun h => both (both (parts (parts h).1).1 (ih (parts (parts h).1).2)) (parts h).2
  | congIdRight _ ih => exact fun h => both (parts h).1 (ih (parts h).2)
  | congLam _ ih | congFst _ ih | congSnd _ ih | congRefl _ ih => exact fun h => ih h

theorem filled_steps {t u : Term n} (steps : StepStar Tower.rules t u) {W : Fin n → Bool}
    {k : List Bool} (h : filled need W k t) : filled need W k u := by
  induction steps with
  | refl => exact h
  | tail _ step ih => exact filled_step step ih

/-! ### Collections -/

variable {W : Fin n → Bool}

theorem missing_literal (i : CollType) (a : Term n) (xs : List (Term n)) :
    missing W (collLit i a xs) = some 0 := by
  cases xs <;> simp [collLit,collNil,collCons,missing,supplied]

theorem missing_const {c : DeclName} {k : Nat} (h : missing W (.const c) = some k) :
    isCell c := by
  unfold missing at h
  unfold isCell
  split at h
  · simp [*]
  · split at h
    · simp [*]
    · cases h

section Laws

variable {L : List CollectionLaw}

/-- The constants of literal collections need no more arguments than a
literal gives them. No operator with a law and no unit is one of them, and a
unit needs no argument. -/
structure Suits (need : DeclName → Nat) (L : List CollectionLaw) : Prop where
  nil : ∀ k, need (collNilName k) ≤ 1
  cons : ∀ k, need (collConsName k) ≤ 3
  carrier : ∀ o ∈ L, isCell o.carrier = false
  unit : ∀ o ∈ L, ∀ u, o.unit = some u → need u = 0 ∧ isCell u = false

theorem missing_laws (plain : ∀ o ∈ L, isCell o.carrier = false) {t : Term n} {k : Nat}
    (h : missing W t = some k) : missing W (applyLaws L t) = some k := by
  induction t generalizing k with
  | var | const => exact h
  | app g x hg _ =>
    have front := hg (supplied_some.mp h)
    change missing W (useLaw L (applyLaws L g) (applyLaws L x)) = some k
    rcases useLaw_cases (L := L) (applyLaws L g) (applyLaws L x) with
      ⟨same,_⟩ | ⟨o,_,found,first,_,_⟩
    · rw [same]
      exact supplied_some.mpr front
    · rw [first] at front
      exact absurd (missing_const front) (by simp [plain o (lawAt_some found).1])
  | _ => cases h

variable (suits : Suits need L)
include suits

theorem filled_literal (i : CollType) (a : Term n) (xs : List (Term n)) (k : List Bool) :
    filled need W k (collLit i a xs) = (filled need W [] a && xs.all (filled need W [])) := by
  induction xs generalizing k with
  | nil =>
    have enough : need (collNilName i) ≤ k.length+1 := by have := suits.nil i; omega
    have other : (collOf? collConsName (collNilName i)).isNone := by simp
    change (decide (need (collNilName i) ≤ k.length+1) &&
      ((collOf? collConsName (collNilName i)).isNone || _) && filled need W [] a) = _
    rw [decide_eq_true enough,other,Bool.true_or,Bool.true_and,Bool.true_and,List.all_nil,
      Bool.and_true]
  | cons x xs ih =>
    have enough : need (collConsName i) ≤ k.length+1+1+1 := by have := suits.cons i; omega
    change (decide (need (collConsName i) ≤ k.length+1+1+1) &&
      (_ || decide (missing W (collLit i a xs) = some 0)) && filled need W [] a &&
      filled need W [] x && filled need W [] (collLit i a xs)) = _
    rw [decide_eq_true enough,decide_eq_true (missing_literal i a xs),Bool.or_true,ih,List.all_cons]
    cases filled need W [] a <;> cases filled need W [] x <;> rfl

theorem filled_reduct {o : CollectionLaw} (mem : o ∈ L) {xs : List (Term n)} {k : List Bool}
    (h : filled need W k (o.collection xs)) : filled need W k (o.reduct xs) := by
  obtain ⟨carrier,literal⟩ := parts h
  rw [filled_literal suits] at literal
  obtain ⟨element,each⟩ := parts literal
  have members : ∀ y ∈ o.core xs, filled need W [] y := by
    intro y mem
    obtain ⟨x,inside,here⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
    have hx := List.all_eq_true.mp each x inside
    unfold CollectionLaw.expose at here
    split at here
    · cases found : o.members? x with
      | none =>
        rw [found] at here
        obtain rfl := List.mem_singleton.mp here
        exact hx
      | some zs =>
        rw [found] at here
        obtain rfl := CollectionLaw.members_iff.mp found
        have inner := (parts hx).2
        rw [filled_literal suits] at inner
        exact List.all_eq_true.mp (parts inner).2 y here
    · obtain rfl := List.mem_singleton.mp here
      exact hx
  have collected {ys : List (Term n)} (hys : ∀ y ∈ ys, filled need W [] y) :
      filled need W k (o.collection ys) :=
    both (filled_argument (fun _ => missing_literal ..) carrier)
      ((filled_literal suits ..).trans (both element (List.all_eq_true.mpr hys)))
  unfold CollectionLaw.reduct
  split
  · cases named : o.unit with
    | none =>
      simp only [CollectionLaw.neutral,named,Option.map_none,Option.getD_none]
      exact collected fun _ mem => nomatch mem
    | some u =>
      obtain ⟨none,other⟩ := suits.unit o mem u named
      simp only [CollectionLaw.neutral,named,Option.map_some,Option.getD_some]
      refine both (decide_eq_true (none.trans_le (Nat.zero_le _))) (Bool.or_eq_true_iff.mpr (.inl ?_))
      exact Option.isNone_iff_eq_none.mpr (Option.not_isSome_iff_eq_none.mp fun cell =>
        Bool.false_ne_true (other.symm.trans (Bool.or_eq_true_iff.mpr (.inr cell))))
  · rename_i x ys form
    rw [form] at members
    split
    · exact filled_more (j := []) trivial (members x List.mem_cons_self)
    · exact collected members

/-- Applying the laws drops no argument of a constant and no member. -/
theorem filled_laws {t : Term n} {k : List Bool} (h : filled need W k t) :
    filled need W k (applyLaws L t) := by
  induction t generalizing k with
  | var | const | head => exact h
  | pi a b ha hb | sigma a b ha hb | pair a b ha hb => exact both (ha (parts h).1) (hb (parts h).2)
  | id a x y ha hx hy =>
    exact both (both (ha (parts (parts h).1).1) (hx (parts (parts h).1).2)) (hy (parts h).2)
  | lam b ih | fst b ih | snd b ih | refl b ih => exact ih h
  | app g x hg hx =>
    have whole := both (filled_argument (missing_laws suits.carrier) (hg (parts h).1))
      (hx (parts h).2)
    change filled need W k (useLaw L (applyLaws L g) (applyLaws L x)) = true
    rcases useLaw_cases (L := L) (applyLaws L g) (applyLaws L x) with
      ⟨same,_⟩ | ⟨o,xs,found,first,second,same⟩
    · rw [same]
      exact whole
    · rw [same]
      rw [first,second] at whole
      exact filled_reduct suits (lawAt_some found).1 whole

/-- Of two terms of the same value both are complete or neither is. -/
theorem filled_same {x y : Term n} (h : same x y) (k : List Bool) :
    filled need W k x = filled need W k y := by
  refine ((sameAt_least (R := fun n x y => ∀ W, missing W x = missing W y ∧
    ∀ k, filled need W k x = filled need W k y) ?_ ?_ ?_ h) W).2 k
  · intro n x y layer W
    cases layer with
    | var | const | head => exact ⟨rfl,fun _ => rfl⟩
    | pi ha hb | sigma ha hb =>
      exact ⟨rfl,fun _ => by simp only [filled,(ha W).2,(hb (up W)).2]⟩
    | pair ha hb => exact ⟨rfl,fun _ => by simp only [filled,(ha W).2,(hb W).2]⟩
    | id ha hx hy => exact ⟨rfl,fun _ => by simp only [filled,(ha W).2,(hx W).2,(hy W).2]⟩
    | lam hb => exact ⟨rfl,fun _ => (hb (up W)).2 []⟩
    | fst hb | snd hb | refl hb => exact ⟨rfl,fun _ => (hb W).2 []⟩
    | app hf hx =>
      exact ⟨congrArg supplied (hf W).1,fun _ => by simp only [filled,(hf W).2,(hx W).1,(hx W).2]⟩
  · exact fun _ _ => ⟨rfl,fun _ => rfl⟩
  · intro n i a b eq xs ys ha sound all W
    refine ⟨(missing_literal ..).trans (missing_literal ..).symm,fun k => ?_⟩
    rw [filled_literal suits,filled_literal suits,(ha W).2]
    refine congrArg _ (Bool.eq_iff_iff.mpr ?_)
    rw [List.all_eq_true,List.all_eq_true]
    obtain ⟨left,right⟩ := sameMembers_partners all
    exact ⟨fun each y mem => (right y mem).elim fun x one =>
        ((sound x y one.2 W).2 []).symm.trans (each x one.1),
      fun each x mem => (left x mem).elim fun y one =>
        ((sound x y one.2 W).2 []).trans (each y one.1)⟩

end Laws

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
