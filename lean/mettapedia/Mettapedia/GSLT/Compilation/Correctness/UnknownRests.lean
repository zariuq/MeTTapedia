module

public import Mettapedia.GSLT.Compilation.Correctness.ApartTerms
public import Mettapedia.GSLT.Compilation.Correctness.FilledTerms
public import Mettapedia.GSLT.Compilation.Correctness.RelatedValues

/-!
# At which variables a term has an unknown rest

A variable stands for an unknown rest if it occurs behind a listed member of
a collection. These variables belong to the value of a term: terms of the
same value have them in common, and no law drops one. For a term that can be
written they are exactly the variables at which a collection ends. A
complete term has none.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display.Unknown

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConstructorNames (collLit collOf? collOf?_eq_some collNilName collConsName)
open Values (coherent_at)

variable {n : Nat} {L : List CollectionLaw} {need : DeclName → Nat}

private theorem both {x y : Bool} (hx : x) (hy : y) : x && y := Bool.and_eq_true_iff.mpr ⟨hx,hy⟩

private theorem parts {x y : Bool} (h : x && y) : x ∧ y := Bool.and_eq_true_iff.mp h

/-! ### Values and laws -/

theorem occurs_literal (rest : Bool) (W : Fin n → Bool) (k : CollType) (a : Term n)
    (xs : List (Term n)) :
    occurs rest W (collLit k a xs) = (occurs rest W a || xs.any (occurs rest W)) := by
  induction xs with
  | nil =>
    change (rest && false && _ || (false || occurs rest W a)) = _
    simp
  | cons x xs ih =>
    have none : among W (collLit k a xs) = false := by cases xs <;> rfl
    change (rest && _ && among W (collLit k a xs) || ((rest && false && _ ||
      ((rest && false && _ || (false || occurs rest W a)) || occurs rest W x)) ||
        occurs rest W (collLit k a xs))) = _
    rw [none,ih]
    simp only [Bool.and_false,Bool.false_and,Bool.false_or,List.any_cons]
    cases occurs rest W a <;> cases occurs rest W x <;> simp

/-- The constant that builds a member, with this many arguments. -/
private def opens : Nat → Term n → Bool
  | 0, .const c => (collOf? collConsName c).isSome
  | k+1, .app f _ => opens k f
  | _, _ => false

private theorem waits_opens (t : Term n) : waits t = opens 2 t := by
  cases t with
  | app f x =>
    cases f with
    | app g y => cases g <;> rfl
    | _ => rfl
  | _ => rfl

private theorem opens_literal (k : CollType) (a : Term n) (xs : List (Term n)) {j : Nat}
    (small : j ≤ 2) : opens j (collLit k a xs) = false := by
  cases xs with
  | nil =>
    match j with
    | 0 => rfl
    | 1 => simp [collLit,ConstructorNames.collNil,opens]
    | 2 => rfl
  | cons x xs =>
    match j with
    | 0 | 1 | 2 => rfl

theorem occurs_same {x y : Term n} (h : same x y) (rest : Bool) (W : Fin n → Bool) :
    occurs rest W x = occurs rest W y := by
  refine ((sameAt_least (R := fun _ x y => (∀ j, j ≤ 2 → opens j x = opens j y) ∧ ∀ W,
    among W x = among W y ∧ occurs rest W x = occurs rest W y) ?_
      (fun _ => ⟨fun j _ => by cases j <;> rfl,fun _ => ⟨rfl,rfl⟩⟩) ?_ h).2 W).2
  · intro n x y one
    cases one with
    | var i => exact ⟨fun _ _ => rfl,fun _ => ⟨rfl,rfl⟩⟩
    | const c => exact ⟨fun _ _ => rfl,fun _ => ⟨rfl,rfl⟩⟩
    | head u => exact ⟨fun _ _ => rfl,fun _ => ⟨rfl,rfl⟩⟩
    | app hf hx =>
      refine ⟨fun j small => ?_,fun W => ⟨rfl,?_⟩⟩
      · cases j with
        | zero => rfl
        | succ j => exact hf.1 j (by omega)
      · simp only [occurs,waits_opens,hf.1 2 le_rfl,(hx.2 W).1,(hf.2 W).2,(hx.2 W).2]
    | pi ha hb | sigma ha hb =>
      exact ⟨fun j _ => by cases j <;> rfl,fun W => ⟨rfl,by
        simp only [occurs,(ha.2 W).2,(hb.2 (up W)).2]⟩⟩
    | id ha hx hy =>
      exact ⟨fun j _ => by cases j <;> rfl,fun W => ⟨rfl,by
        simp only [occurs,(ha.2 W).2,(hx.2 W).2,(hy.2 W).2]⟩⟩
    | lam hb => exact ⟨fun j _ => by cases j <;> rfl,fun W => ⟨rfl,(hb.2 (up W)).2⟩⟩
    | pair hx hy =>
      exact ⟨fun j _ => by cases j <;> rfl,fun W => ⟨rfl,by
        simp only [occurs,(hx.2 W).2,(hy.2 W).2]⟩⟩
    | fst hp | snd hp | refl hp =>
      exact ⟨fun j _ => by cases j <;> rfl,fun W => ⟨rfl,(hp.2 W).2⟩⟩
  · intro n k a b eq xs ys ha each all
    refine ⟨fun j small => (opens_literal _ _ _ small).trans (opens_literal _ _ _ small).symm,
      fun W => ⟨?_,?_⟩⟩
    · cases xs <;> cases ys <;> rfl
    · rw [occurs_literal,occurs_literal,(ha.2 W).2]
      refine congrArg _ (Bool.eq_iff_iff.mpr ?_)
      rw [List.any_eq_true,List.any_eq_true]
      exact sameMembers_any all fun x y one => by rw [((each x y one).2 W).2]

/-- No law drops the last occurrence of a variable, nor the last place at
which it is the rest behind a member. -/
theorem occurs_laws (coh : coherent L) (rest : Bool) {W : Fin n → Bool} {t : Term n}
    (used : occurs rest W t) : occurs rest W (applyLaws L t) := by
  have either {x y x' y' : Bool} (one : x → x') (two : y → y') (h : x || y) : x' || y' :=
    Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp h).imp one two)
  induction t with
  | var => exact used
  | const | head => cases used
  | pi a b ha hb | sigma a b ha hb | pair a b ha hb => exact either ha hb used
  | id a x y ha hx hy => exact either ha (either hx hy) used
  | lam b ih | fst b ih | snd b ih | refl b ih => exact ih used
  | app f x hf hx =>
    change occurs rest W (useLaw L (applyLaws L f) (applyLaws L x)) = true
    have open_ (h : waits f) : waits (applyLaws L f) := by
      unfold waits at h
      split at h
      · rename_i c a u
        obtain ⟨k,cell⟩ := Option.isSome_iff_exists.mp h
        obtain rfl := collOf?_eq_some cell
        have free := (Values.cell_free coh (isCell_cons k)).1
        change waits (useLaw L (useLaw L (.const (collConsName k)) (applyLaws L a)) _) = true
        have one : useLaw L (.const (collConsName k)) (applyLaws L a) =
            .app (.const (collConsName k)) (applyLaws L a) := by simp only [useLaw,free]
        rw [one]
        exact h
      · cases h
    rcases useLaw_cases (L := L) (applyLaws L f) (applyLaws L x) with
      ⟨same,_⟩ | ⟨o,xs,found,first,second,same⟩
    · rw [same]
      refine either (fun h => ?_) (either hf hx) used
      obtain ⟨h,here⟩ := parts h
      obtain ⟨mark,h⟩ := parts h
      refine both (both mark (open_ h)) ?_
      cases x <;> first | exact here | cases here
    · rw [same]
      rcases Bool.or_eq_true_iff.mp used with h | h
      · have := open_ (parts (parts h).1).2
        rw [first] at this
        cases this
      rcases Bool.or_eq_true_iff.mp h with h | h
      · have := hf h
        rw [first] at this
        cases this
      · have there := hx h
        obtain ⟨_,_,_,_,a,form,_⟩ := coherent_at coh (lawAt_some found).1
        have element : occurs rest W (liftClosed o.element) = false := by rw [form]; rfl
        rw [second,occurs_literal,element,Bool.false_or,List.any_eq_true] at there
        obtain ⟨x,mem,here⟩ := there
        by_contra gone
        have literal (xs) :
            (occurs rest W (o.collection xs) = false) ↔ ∀ x ∈ xs, occurs rest W x = false := by
          change (rest && false && _ || (false || occurs rest W (collLit _ _ xs))) = false ↔ _
          rw [occurs_literal,element]
          simp [List.any_eq_false]
        exact absurd here (by
          rw [members_of_reduct (P := fun t => occurs rest W t = false) (fun _ _ => rfl)
            (fun x y one => by rw [occurs_same one]) literal (Bool.eq_false_iff.mpr gone) x mem]
          decide)

/-! ### Terms that can be written -/

/-- What is said of an argument matters only for the rest behind a member. -/
private theorem filled_mark {W : Fin n → Bool} {b c : Bool} {k : List Bool} {t : Term n} : ∀ {j : List Bool},
    (∀ p, j.length + p = 2 → opens p t → b → c) → filled need W (j ++ b :: k) t →
      filled need W (j ++ c :: k) t := by
  induction t with
  | const d =>
    intro j le h
    obtain ⟨one,two⟩ := parts h
    refine both (by simpa using one) ?_
    rcases Bool.or_eq_true_iff.mp two with two | two
    · exact Bool.or_eq_true_iff.mpr (.inl two)
    cases cell : (collOf? collConsName d).isNone with
    | true => rfl
    | false =>
      have open_ : (collOf? collConsName d).isSome := by
        cases seen : collOf? collConsName d with
        | none => rw [seen] at cell; cases cell
        | some => rfl
      match j, k with
      | [], [] | [], [_] | [_], [] => cases two
      | [], _ :: _ :: _ | [_], _ :: _ => exact two
      | [_,_], _ => exact le 0 rfl open_ two
      | _ :: _ :: _ :: _, _ => exact two
  | app g y hg _ =>
    intro j le h
    obtain ⟨one,two⟩ := parts h
    exact both (hg (j := _ :: j) (fun p size open_ => le (p+1)
      (by simp only [List.length_cons] at size; omega) open_) one) two
  | _ => exact fun _ h => h

/-- An application is no variable. -/
private theorem missing_applied (W W' : Fin n → Bool) (g x : Term n) :
    missing W (.app g x) = missing W' (.app g x) := by
  induction g with
  | var i =>
    have none (W : Fin _ → Bool) : missing W (.app (.var i) x) = Option.none := by
      unfold missing
      cases here : W i <;> simp [missing,here,supplied]
    rw [none,none]
  | app g y hg _ => exact congrArg supplied (hg W W' y)
  | _ => rfl

/-- Only the variables that stand for a rest have to be in the set. -/
theorem filled_among {t : Term n} : ∀ {W W' : Fin n → Bool} {k : List Bool}, filled need W k t →
    (∀ i, occurs true (fun j => decide (j = i)) t → W i → W' i) → filled need W' k t := by
  have under {n : Nat} {W W' : Fin n → Bool} {b : Term (n+1)}
      (le : ∀ i, occurs true (up fun j => decide (j = i)) b → W i → W' i)
      (i : Fin (n+1)) (used : occurs true (fun j => decide (j = i)) b) (h : up W i) :
      up W' i := by
    cases i using Fin.cases with
    | zero => cases h
    | succ i =>
      refine le i ?_ h
      have same : (up fun j => decide (j = i)) = fun j => decide (j = i.succ) := by
        funext j
        cases j using Fin.cases with
        | zero => exact (decide_eq_false (Fin.succ_ne_zero i).symm).symm
        | succ j => exact decide_eq_decide.mpr (Fin.succ_inj).symm
      rw [same]
      exact used
  have left {x y : Bool} (h : x) : x || y := by rw [h]; rfl
  have right {x y : Bool} (h : y) : x || y := by rw [h,Bool.or_true]
  induction t with
  | var | const | head => exact fun h _ => h
  | pi a b ha hb | sigma a b ha hb =>
    exact fun h le => both (ha (parts h).1 fun i used => le i (left used))
      (hb (parts h).2 (under fun i used => le i (right used)))
  | pair a b ha hb =>
    exact fun h le => both (ha (parts h).1 fun i used => le i (left used))
      (hb (parts h).2 fun i used => le i (right used))
  | id a x y ha hx hy =>
    exact fun h le => both (both (ha (parts (parts h).1).1 fun i used => le i (left used))
      (hx (parts (parts h).1).2 fun i used => le i (right (left used))))
        (hy (parts h).2 fun i used => le i (right (right used)))
  | lam b hb => exact fun h le => hb h (under le)
  | fst b hb | snd b hb | refl b hb => exact fun h le => hb h le
  | app g x hg hx =>
    intro W W' k h le
    obtain ⟨front,last⟩ := parts h
    refine both ?_ (hx last fun i used => le i (right (right used)))
    refine filled_mark (j := []) (fun p size open_ here => ?_)
      (hg front fun i used => le i (right (left used)))
    obtain rfl : p = 2 := by simpa using size
    have here := of_decide_eq_true here
    refine decide_eq_true ?_
    cases x with
    | var i =>
      unfold missing at here ⊢
      split at here
      · rename_i inside
        refine ite_eq_left (le i (left ?_) inside)
        exact both (both rfl ((waits_opens g).trans open_)) (decide_eq_true rfl)
      · cases here
    | const => exact here
    | app f y =>
      exact (missing_applied W' W f y).trans here
    | _ => cases here

/-- A larger set of variables does no harm. -/
theorem filled_open {W W' : Fin n → Bool} {k : List Bool} {t : Term n} (h : filled need W k t)
    (le : ∀ i, W i → W' i) : filled need W' k t := filled_among h fun i _ => le i

/-- A complete term can be written. -/
theorem complete_written {T : Theory} {x : Term n} (h : complete T x) : written T x :=
  filled_open h fun _ _ => rfl

private theorem filled_less {need' : DeclName → Nat} (less : ∀ c, need' c ≤ need c) {t : Term n} :
    ∀ {W : Fin n → Bool} {k : List Bool}, filled need W k t → filled need' W k t := by
  induction t with
  | var | head => exact fun h => h
  | const c =>
    exact fun h => both (decide_eq_true ((less c).trans (of_decide_eq_true (parts h).1))) (parts h).2
  | pi a b ha hb | sigma a b ha hb | pair a b ha hb =>
    exact fun h => both (ha (parts h).1) (hb (parts h).2)
  | app f x hf hx => exact fun h => both (hf (parts h).1) (hx (parts h).2)
  | id a x y ha hx hy =>
    exact fun h => both (both (ha (parts (parts h).1).1) (hx (parts (parts h).1).2)) (hy (parts h).2)
  | lam b ih | fst b ih | snd b ih | refl b ih => exact fun h => ih h

private theorem suits_none (coh : coherent L) : Suits (fun _ => 0) L where
  nil _ := Nat.zero_le _
  cons _ := Nat.zero_le _
  carrier o mem := by
    obtain ⟨_,_,cell,_⟩ := coherent_at coh mem
    exact cell
  unit o mem u named := by
    obtain ⟨_,_,_,plain,_⟩ := coherent_at coh mem
    exact ⟨rfl,plain u named⟩

/-- In a term whose collections end in variables of one set, no variable of a
disjoint set stands for a rest. -/
theorem occurs_filled {W W' : Fin n → Bool} {t : Term n} {k : List Bool} (h : filled need W k t)
    (other : ∀ i, W i → W' i = false) : occurs true W' t = false := by
  have lifted {n : Nat} {W W' : Fin n → Bool} (other : ∀ i, W i → W' i = false) (i : Fin (n+1)) :
      up W i → up W' i = false := by
    refine Fin.cases (fun h => by cases h) (fun i => ?_) i
    exact other i
  induction t generalizing k with
  | var | const | head => rfl
  | pi a b ha hb | sigma a b ha hb =>
    obtain ⟨one,two⟩ := parts h
    simp only [occurs,ha one other,hb two (lifted other),Bool.or_false]
  | id a x y ha hx hy =>
    obtain ⟨front,three⟩ := parts h
    obtain ⟨one,two⟩ := parts front
    simp only [occurs,ha one other,hx two other,hy three other,Bool.or_false]
  | lam b hb => exact hb h (lifted other)
  | app f x hf hx =>
    obtain ⟨one,two⟩ := parts h
    have here : (waits f && among W' x) = false := by
      refine Bool.eq_false_iff.mpr fun both => ?_
      obtain ⟨open_,named⟩ := parts both
      cases x with
      | var i =>
        unfold waits at open_
        split at open_
        · rename_i c a y
          simp only [filled,third,Bool.and_eq_true] at one
          rcases Bool.or_eq_true_iff.mp one.1.1.2 with none | inside
          · rw [Option.isNone_iff_eq_none.mp none] at open_
            cases open_
          · have inside := of_decide_eq_true inside
            have known : W i := by
              by_contra unknown
              simp [missing,unknown] at inside
            exact absurd (named.symm.trans (other i known)) (by decide)
        · cases open_
      | _ => cases named
    simp only [occurs,here,hf one other,hx two other,Bool.or_false,Bool.true_and]
  | pair x y hx hy =>
    obtain ⟨one,two⟩ := parts h
    simp only [occurs,hx one other,hy two other,Bool.or_false]
  | fst p ih | snd p ih | refl p ih => exact ih h other

/-- Two complete terms have no unknown rest, also when the laws are applied. -/
theorem rests_complete (coh : coherent L) {x y : Term n} (hx : filled need (fun _ => false) [] x)
    (hy : filled need (fun _ => false) [] y) (i : Fin n) :
    rests (applyLaws L x) (applyLaws L y) i = false := by
  have none {x : Term n} (h : filled need (fun _ => false) [] x) :
      occurs true (fun j => decide (j = i)) (applyLaws L x) = false :=
    occurs_filled (filled_laws (suits_none coh) (filled_less (fun _ => Nat.zero_le _) h))
      fun _ h => by cases h
  exact Bool.or_eq_false_iff.mpr ⟨none hx,none hy⟩

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display.Unknown
