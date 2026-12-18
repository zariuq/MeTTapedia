module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.TowerVectorsLookup
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.TowerVectorsConversion

/-!
# Closed numerals and vectors in the cumulative tower

We work in the package with natural numbers, dependent pairs, the
index-recursive vector type, its eliminator, and identity elimination.
Canonicity here is typed equality to an externally indexed constructor
term, not equality of the source syntax.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.TowerVectorsCanonicity

open Mettapedia.TypeTheory.UniverseLevel
open TowerVectorsModel TowerVectorsPrograms TowerVectorsLookup
open TowerNumbersModel (num zero succ numRec ctors u mem_zero mem_succ)

abbrev Term := Tm Tower.Head 0

def numeral : ℕ → Term
  | 0 => zeroC
  | n + 1 => succC (numeral n)

variable (lv : LevelExpr Nat)

theorem numeral_typed (n : ℕ) : Typed (rules lv) .nil (numeral n) numC := by
  induction n with
  | zero => exact (vecDeclared_rules lv).zero_typed
  | succ _ ih => exact (vecDeclared_rules lv).succ_typed ih

private theorem succ_congr {a b : Term} (same : Equal (rules lv) .nil a b numC) :
    Equal (rules lv) .nil (succC a) (succC b) numC := by
  have D := vecDeclared_rules lv
  have ctor : Typed (rules lv) .nil (.const succ) (.pi numC numC) :=
    .const D.dSucc (D.tower.pi_small D.num_typed D.num_typed) (D.tower.isUniverse _)
  exact .appCong (.refl ctor) same

def NumeralFor (t : Term) := ∃ k, Equal (rules lv) .nil t (numeral k) numC

/-- Follow the recursive fields of the logical relation all the way
to zero; weak-head normalization by itself would not suffice. -/
theorem numeral_exists {t : Term} (ht : Typed (rules lv) .nil t numC) :
    NumeralFor lv t := by
  let S := settingAt lv (fun _ => 0) (declarative (rules lv))
  have laws' := laws lv fun _ => 0
  have red := (Typed.reducible (S := S) laws' (constants lv _) ht .nil).2
  rw [(declaresNum lv (fun _ => 0) (E := declarative (rules lv))).packOf_type laws' .nil] at red
  change IndRedTm S .nil num ctors _ t at red
  refine IndRedTm.rec (motive_1 := fun v _ => NumeralFor lv v)
    (motive_2 := fun v _ => Typed (rules lv) .nil v numC → NumeralFor lv v)
    (motive_3 := fun fs args _ => fs = [.recursive] →
      ∃ a, args = [a] ∧ NumeralFor lv a) ?_ ?_ ?_ ?_ ?_ ?_ red
  · intro _ _ reduction _ _ ih
    obtain ⟨k, eq⟩ := ih reduction.target
    exact ⟨k, .trans reduction.equal eq⟩
  · intro k fields args mem arguments ih typed
    simp only [ctors, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · cases arguments
      exact ⟨0, .refl typed⟩
    · obtain ⟨a, rfl, j, eq⟩ := ih rfl
      exact ⟨j + 1, succ_congr lv eq⟩
  · intro _ neutral _ typed
    exact (no_closed_neutral lv neutral rfl .nil _ typed).elim
  · intro impossible; cases impossible
  · intro _ _ a _ tail ih _ eq
    cases eq
    cases tail
    exact ⟨a, rfl, ih⟩
  · intro _ _ _ _ _ _ _ impossible; cases impossible

private theorem disjoint {a : Term} :
    ¬ Equal (rules lv) .nil zeroC (succC a) numC :=
  Equal.ctor_discrimination (S := setting lv fun _ => 0) (laws lv _) (constants lv _) .nil
    roles_num mem_zero mem_succ TowerNumbersModel.zero_ne_succ (as := []) (bs := [a])

theorem numeral_injective {m n : ℕ}
    (h : Equal (rules lv) .nil (numeral m) (numeral n) numC) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact (disjoint lv h).elim
  | succ m ih =>
    cases n with
    | zero => exact (disjoint lv h.symm).elim
    | succ n =>
      obtain ⟨_,_,parts⟩ := Equal.ctor_injective (S := setting lv fun _ => 0)
        (laws lv _) (constants lv _) .nil roles_num mem_succ mem_succ
        (as := [numeral m]) (bs := [numeral n]) h
      cases parts with
      | cons head _ => exact congrArg Nat.succ (ih head)

theorem numeral_unique {t : Term} (ht : Typed (rules lv) .nil t numC) :
    ∃! k, Equal (rules lv) .nil t (numeral k) numC := by
  obtain ⟨n, e⟩ := numeral_exists lv ht
  exact ⟨n, e, fun _ e' => numeral_injective lv (.trans e'.symm e)⟩

theorem unit_unique {t : Term} (ht : Typed (rules lv) .nil t unitC) :
    Equal (rules lv) .nil t ttC unitC := by
  let S := settingAt lv (fun _ => 0) (declarative (rules lv))
  have laws' := laws lv fun _ => 0
  have red := (Typed.reducible (S := S) laws' (constants lv _) ht .nil).2
  rw [(declaresUnit lv (fun _ => 0) (E := declarative (rules lv))).packOf_type laws' .nil] at red
  change IndRedTm S .nil unit unitCtors _ t at red
  cases red with
  | mk reduction _ shape =>
    cases shape with
    | ctor mem args =>
      simp only [unitCtors, List.mem_singleton, Prod.mk.injEq] at mem
      obtain ⟨rfl, rfl⟩ := mem
      cases args
      exact reduction.equal
    | neutral neu _ => exact (no_closed_neutral lv neu rfl .nil _ reduction.target).elim

/-- External data with typed constructor terms that represent every
closed element, and represent different elements differently. -/
structure PresentationOf (X : Type) (A : Term) where
  write : X → Term
  small : Typed (rules lv) .nil A U0
  typed (x : X) : Typed (rules lv) .nil (write x) A
  covers {t : Term} : Typed (rules lv) .nil t A → ∃ x, Equal (rules lv) .nil t (write x) A
  reflects {x y : X} : Equal (rules lv) .nil (write x) (write y) A → x = y

def naturals : PresentationOf lv ℕ numC where
  write := numeral
  small := (vecDeclared_rules lv).num_typed
  typed := numeral_typed lv
  covers := numeral_exists lv
  reflects := numeral_injective lv

variable {lv} {X : Type} {A : Term} (P : PresentationOf lv X A)

def row : List X → Term
  | [] => ttC
  | x :: xs => .pair (P.write x) (row xs)

theorem row_typed (xs : List X) :
    Typed (rules lv) .nil (row P xs) (vecC A (numeral xs.length)) := by
  induction xs with
  | nil => exact (vecDeclared_rules lv).nil_typed P.small
  | cons x xs ih =>
    exact (vecDeclared_rules lv).cons_typed P.small (numeral_typed lv xs.length) (P.typed x) ih

theorem row_exists (n : ℕ) {v : Term} (hv : Typed (rules lv) .nil v (vecC A (numeral n))) :
    ∃ xs : List X, xs.length = n ∧ Equal (rules lv) .nil v (row P xs) (vecC A (numeral n)) := by
  have D := vecDeclared_rules lv
  induction n generalizing v with
  | zero =>
    have eq := D.vec_zero_eq P.small
    exact ⟨[], rfl, Equal.convType (unit_unique lv (Typed.convType hv eq)) eq.symm⟩
  | succ n ih =>
    have tn := numeral_typed lv n
    obtain ⟨x, ex⟩ := P.covers (D.fst_typed P.small tn hv)
    obtain ⟨xs, length, et⟩ := ih (D.snd_typed P.small tn hv)
    refine ⟨x :: xs, congrArg Nat.succ length, .trans (D.vec_eta P.small tn hv) ?_⟩
    have formed : Typed (rules lv) .nil
        (.sigma A (Presentation.rename wk (vecC A (numeral n)))) U0 :=
      D.tower.sigma_small P.small (D.vec_typed P.small.weaken tn.weaken)
    apply Equal.convType _ (D.vec_succ_eq P.small tn).symm
    apply Derivable.pairCong formed (D.tower.isUniverse _) ex
    rw [inst0_rename_wk]
    exact et

private theorem row_projections (x : X) (xs : List X) :
    Equal (rules lv) .nil (.fst (row P (x :: xs))) (P.write x) A ∧
    Equal (rules lv) .nil (.snd (row P (x :: xs))) (row P xs)
      (vecC A (numeral xs.length)) := by
  have D := vecDeclared_rules lv
  have formed : Typed (rules lv) .nil
      (.sigma A (Presentation.rename wk (vecC A (numeral xs.length)))) U0 :=
    D.tower.sigma_small P.small
      (D.vec_typed P.small.weaken (numeral_typed lv xs.length).weaken)
  have tail : Typed (rules lv) .nil (row P xs)
      (inst0 (P.write x) (Presentation.rename wk (vecC A (numeral xs.length)))) := by
    rw [inst0_rename_wk]
    exact row_typed P xs
  refine ⟨.betaFst formed (D.tower.isUniverse _) (P.typed x) tail, ?_⟩
  have e := Derivable.betaSnd formed (D.tower.isUniverse _) (P.typed x) tail
  rwa [inst0_rename_wk] at e

theorem row_injective {xs ys : List X} (len : xs.length = ys.length)
    (same : Equal (rules lv) .nil (row P xs) (row P ys) (vecC A (numeral xs.length))) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => cases len
  | cons x xs ih =>
    cases ys with
    | nil => cases len
    | cons y ys =>
      have e := Equal.convType same
        ((vecDeclared_rules lv).vec_succ_eq P.small (numeral_typed lv xs.length))
      have one := Derivable.fstCong e
      have rest := Derivable.sndCong e
      rw [inst0_rename_wk] at rest
      obtain ⟨lx, lxs⟩ := row_projections P x xs
      obtain ⟨ry, rys⟩ := row_projections P y ys
      have tails : xs.length = ys.length := Nat.succ.inj len
      rw [← tails] at rys
      have head := P.reflects (lx.symm.trans (one.trans ry))
      have tail := ih tails (lxs.symm.trans (rest.trans rys))
      rw [head, tail]

/-- Constructor presentations are closed under taking the vector
family. In particular this works for nested vectors. -/
def vectors (n : ℕ) :
    PresentationOf lv {xs : List X // xs.length = n} (vecC A (numeral n)) where
  write xs := row P xs.val
  small := (vecDeclared_rules lv).vec_typed P.small (numeral_typed lv n)
  typed xs := by
    have h := row_typed P xs.val
    rwa [xs.property] at h
  covers h := by
    obtain ⟨xs, length, e⟩ := row_exists P n h
    exact ⟨⟨xs, length⟩, e⟩
  reflects {xs ys} h := by
    apply Subtype.ext
    apply row_injective P (xs.property.trans ys.property.symm)
    rw [xs.property]
    exact h

theorem index_change (small : Typed (rules lv) .nil A U0) {i j : Term} (same : Equal (rules lv) .nil i j numC) :
    TypeEq (rules lv) .nil (vecC A i) (vecC A j) := by
  have D := vecDeclared_rules lv
  have typed : Typed (rules lv) .nil (.app (.const vec) A) (.pi numC U0) :=
    .appElim D.vec_const_typed small
  exact ⟨u, D.tower.isUniverse _, .appCong (.refl typed) same⟩

/-- Neither the length nor the vector has to be presented in normal
form. The recovered length and every entry are determined. -/
theorem vector_canonicity {k v : Term} (index : Typed (rules lv) .nil k numC)
    (value : Typed (rules lv) .nil v (vecC A k)) :
    ∃! xs : List X, Equal (rules lv) .nil k (numeral xs.length) numC ∧
      Equal (rules lv) .nil v (row P xs) (vecC A k) := by
  obtain ⟨n, ek⟩ := numeral_exists lv index
  have ev := index_change P.small ek
  obtain ⟨xs, len, same⟩ := row_exists P n (Typed.convType value ev)
  refine ⟨xs, ⟨len.symm ▸ ek, Equal.convType same ev.symm⟩, ?_⟩
  rintro ys ⟨ey, eq⟩
  have eyn : ys.length = n := numeral_injective lv (.trans ey.symm ek)
  apply row_injective P (eyn.trans len.symm)
  rw [eyn]
  exact .trans (Equal.convType eq.symm ev) same

/-- A computed component has the same numeral as its result. -/
theorem zero_plus (n : ℕ) :
    Equal (rules lv) .nil (addC zeroC (numeral n)) (numeral n) numC :=
  TowerVectors.add_zero (numeral_typed lv n)

/-- Equal lengths and a common first element do not suffice. -/
theorem tail_matters (lv : LevelExpr Nat) :
    ¬ Equal (rules lv) .nil (row (naturals lv) [0, 1]) (row (naturals lv) [0, 2])
      (vecC numC (numeral 2)) := by
  intro same
  have wrong := row_injective (naturals lv) (xs := [0, 1]) (ys := [0, 2]) rfl same
  contradiction

theorem nested_inhabited (lv : LevelExpr Nat) :
    ∃ t, Typed (rules lv) .nil t (vecC (vecC numC (numeral 2)) (numeral 2)) := by
  let P := vectors (vectors (naturals lv) 2) 2
  exact ⟨_, P.typed ⟨[⟨[0, 1], rfl⟩, ⟨[1, 0], rfl⟩], rfl⟩⟩

/-- Closed identity evidence reduces to reflexivity. It reflects typed
equality of its endpoints here because this particular signature has
no typed closed neutral. This is not a new equality rule under a binder. -/
theorem closed_path {a b p : Term}
    (proof : Typed (rules lv) .nil p (.id A a b)) :
    Equal (rules lv) .nil a b A ∧
    Equal (rules lv) .nil p (.refl a) (.id A a b) := by
  let S := setting lv fun _ => 0
  have E := laws lv fun _ => 0
  obtain ⟨r, red⟩ := Typed.reducible (S := S) E (constants lv _) proof .nil
  obtain ⟨carrier, same, _, rA, _, _⟩ := r.id_view
  rw [same] at red
  obtain ⟨nf, step, _, (⟨z, rfl, tz, az, bz⟩ | ⟨neu, _⟩)⟩ := red
  · have l : Equal (rules lv) .nil a z A := E.convTm_sound ((rA.escape E).eqTm az)
    have r' : Equal (rules lv) .nil b z A := E.convTm_sound ((rA.escape E).eqTm bz)
    obtain ⟨level, univ, formed⟩ := Typed.isType (S := S) tz .nil
    have endpoints : TypeEq (rules lv) .nil (.id A z z) (.id A a b) :=
      ⟨level, univ, .idCong (.refl formed) univ l.symm r'.symm⟩
    exact ⟨l.trans r'.symm,
      step.equal.trans (Equal.convType (.reflCong l.symm) endpoints)⟩
  · exact (no_closed_neutral lv neu rfl .nil _ step.target).elim

theorem closed_proofs_agree {a b p q : Term}
    (hp : Typed (rules lv) .nil p (.id A a b)) (hq : Typed (rules lv) .nil q (.id A a b)) :
    Equal (rules lv) .nil p q (.id A a b) :=
  .trans (closed_path hp).2 (closed_path hq).2.symm

/-- Two closed list representations with an identity witness have the
same external entries. No elimination of the witness into an effect
or change to the intensional kernel is required. -/
theorem path_reflects_entries {xs ys : List X} {p : Term} (len : xs.length = ys.length)
    (witness : Typed (rules lv) .nil p
      (.id (vecC A (numeral xs.length)) (row P xs) (row P ys))) : xs = ys :=
  row_injective P len (closed_path witness).1

def loop {n : ℕ} : Tm Tower.Head n := .id numC zeroC zeroC

def twoLoops : Ctx Tower.Head 2 := .snoc (.snoc .nil loop) loop

/-- Two variables of the very same inhabited loop type remain distinct
in conversion. One cannot apply the closed theorem under the binders. -/
theorem open_proofs_apart (lv : LevelExpr Nat) :
    Typed (rules lv) twoLoops (.var 0) loop ∧
    Typed (rules lv) twoLoops (.var 1) loop ∧
    ¬ Equal (rules lv) twoLoops (.var 0) (.var 1) loop := by
  have D := vecDeclared_rules lv
  have well {n} (Γ : Ctx Tower.Head n) : IsType (rules lv) Γ loop :=
    ⟨u, D.tower.isUniverse _, .idForm D.num_typed (D.tower.isUniverse _) D.zero_typed D.zero_typed⟩
  have formed : CtxFormed (rules lv) twoLoops := .snoc (.snoc .nil (well _)) (well _)
  exact ⟨.var 0, .var 1, not_equal_of_neutral_heads (S := setting lv fun _ => 0)
    (TowerVectorsConversion.complete lv) formed (.var 0) (.var 1) (by decide)⟩

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.TowerVectorsCanonicity
