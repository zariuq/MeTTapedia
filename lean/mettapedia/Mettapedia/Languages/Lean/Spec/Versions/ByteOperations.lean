module

public import Mettapedia.Languages.Lean.Spec.Versions.Bytes

/-!
# Admitting size and indexed reads by their recursion equations

The equations range over arbitrary list tails and natural indices. A
head byte is a closed value, so only the concrete bytes used in the
array need their step equations checked. One can reuse the same checks
for other arrays over that alphabet. Out-of-bounds reads return zero.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Bytes

open NatLitArith (litE natE succC succE OpClaim)
open Check (constJ_sound)

variable {k : Constructors} {E : Env} {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    {xs alphabet : List UInt8} {eqL : List Equation} {fuel : Nat}

def wrap (k : Constructors) (l : Expr) : Expr :=
  .app (.const k.pack []) (.app (withByte `Array.mk) l)

def prepend (x : UInt8) (l : Expr) : Expr := .app (.app (withByte listConsName) (byteOf x)) l

def sizeOfList (k : Constructors) (l : Expr) := Expr.app (.const `ByteArray.size []) (wrap k l)
def lookupFn (k : Constructors) (l : Expr) := Expr.app (.const `ByteArray.getAsNat! []) (wrap k l)
def lookup (k : Constructors) (l i : Expr) := Expr.app (lookupFn k l) i

def sizeBase (k : Constructors) : OpClaim :=
  ⟨[],sizeOfList k (elements []),litE 0,natE⟩

def sizeStep (k : Constructors) (x : UInt8) : OpClaim :=
  ⟨[list],sizeOfList k (prepend x (.bvar 0)),succE (sizeOfList k (.bvar 0)),natE⟩

def lookupBase (k : Constructors) : OpClaim :=
  ⟨[natE],lookup k (elements []) (.bvar 0),litE 0,natE⟩

def lookupZero (k : Constructors) (x : UInt8) : OpClaim :=
  ⟨[list],lookup k (prepend x (.bvar 0)) (litE 0),litE x.toNat,natE⟩

def lookupSucc (k : Constructors) (x : UInt8) : OpClaim :=
  ⟨[list,natE],lookup k (prepend x (.bvar 0)) (succE (.bvar 1)),lookup k (.bvar 0) (.bvar 1),natE⟩

def result (xs : List UInt8) (i : Nat) := (xs[i]?.map UInt8.toNat).getD 0

def test (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation) (fuel : Nat) (c : OpClaim) : Bool :=
  Check.check true pg E eqL [] 0 .safe fuel (c.ctx.map .cdecl) c.lhs c.rhs c.ty

def checkSize (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation) (fuel : Nat)
    (k : Constructors) (alphabet : List UInt8) : Bool :=
  test pg E eqL fuel (sizeBase k) &&
    alphabet.all fun x => test pg E eqL fuel (sizeStep k x)

def lookupTy := Expr.forallE bytes (.forallE natE natE)

def checkLookup (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation) (fuel : Nat)
    (k : Constructors) (alphabet : List UInt8) : Bool :=
  decide (mono E `ByteArray.getAsNat! = some lookupTy) &&
    test pg E eqL fuel (lookupBase k) &&
    alphabet.all fun x =>
      test pg E eqL fuel (lookupZero k x) && test pg E eqL fuel (lookupSucc k x)

local notation "J" => TypedDefEq true pg E eqs 0 _root_.Lean.DefinitionSafety.safe

theorem test_sound (law : ∀ df ∈ eqL, eqs df) {c : OpClaim} (yes : test pg E eqL fuel c = true) :
    c.Holds true pg E eqs 0 .safe :=
  Check.check_sound (arithL := []) law (fun _ m => nomatch m) yes

theorem Ready.successor (ok : Ready E k) (n : Nat) :
    J [] (litE (n+1)) (succE (litE n)) natE :=
  NatLitArith.lit_ctor rfl ok.nat (constJ_sound ok.zero) (constJ_sound ok.succ) (n+1)

theorem Ready.numeral (ok : Ready E k) (n : Nat) :
    J [] (litE n) (litE n) natE :=
  NatLitArith.lit_refl rfl ok.nat (constJ_sound ok.zero) (constJ_sound ok.succ) n

theorem size_sound (closed : EnvClosed E eqs) (law : ∀ df ∈ eqL, eqs df) (ok : Ready E k)
    (license : checkSize pg E eqL fuel k alphabet = true) (cover : xs ⊆ alphabet) :
    J [] (sizeOfList k (elements xs)) (litE xs.length) natE := by
  obtain ⟨base,steps⟩ := Bool.and_eq_true_iff.mp license
  induction xs with
  | nil => exact test_sound law base
  | cons x xs ih =>
    have step := test_sound law (List.all_eq_true.mp steps x (cover List.mem_cons_self))
    have inst := TypedDefEq.inst_cdecl closed (A₀ := list)
      (e₁ := sizeOfList k (prepend x (.bvar 0))) (e₂ := succE (sizeOfList k (.bvar 0)))
      (B := natE) step (ok.list xs)
    simp only [sizeOfList,wrap,prepend,withByte,byteOf,succE,Expr.inst,Expr.instVar,
      Nat.lt_irrefl,ite_false,ite_true,Expr.liftN_zero] at inst
    have rest := ih (fun _ h => cover (List.mem_cons_of_mem _ h))
    have cong : J [] (succE (sizeOfList k (elements xs))) (succE (litE xs.length)) natE :=
      .appDF (constJ_sound ok.succ) rest
    exact .trans inst (.trans cong (.symm (ok.successor xs.length)))

private theorem elements_closed (xs : List UInt8) : (elements xs).ClosedN 0 := by
  induction xs with
  | nil => exact ⟨trivial,trivial⟩
  | cons _ _ ih => exact ⟨⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩,ih⟩

theorem lookup_sound (closed : EnvClosed E eqs) (law : ∀ df ∈ eqL, eqs df) (ok : Ready E k)
    (license : checkLookup pg E eqL fuel k alphabet = true) (cover : xs ⊆ alphabet)
    (i : Nat) : J [] (lookup k (elements xs) (litE i)) (litE (result xs i)) natE := by
  obtain ⟨pair,steps⟩ := Bool.and_eq_true_iff.mp license
  obtain ⟨ty,base⟩ := Bool.and_eq_true_iff.mp pair
  have decl := of_decide_eq_true ty
  induction xs generalizing i with
  | nil =>
    have h := TypedDefEq.inst_cdecl closed (A₀ := natE)
      (e₁ := lookup k (elements []) (.bvar 0)) (e₂ := litE 0) (B := natE)
      (test_sound law base) (ok.numeral i)
    simpa [result] using (show J [] (lookup k (elements []) (litE i)) (litE 0) natE from h)
  | cons x xs ih =>
    obtain ⟨first,later⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp steps x (cover List.mem_cons_self))
    cases i with
    | zero =>
      have firstEq := TypedDefEq.inst_cdecl closed (A₀ := list)
        (e₁ := lookup k (prepend x (.bvar 0)) (litE 0)) (e₂ := litE x.toNat) (B := natE)
        (test_sound law first) (ok.list xs)
      simp only [lookup,lookupFn,wrap,prepend,withByte,byteOf,Expr.inst,Expr.instVar,
        Nat.lt_irrefl,ite_false,ite_true,Expr.liftN_zero] at firstEq
      exact firstEq
    | succ i =>
      have tailEq := TypedDefEq.inst_cdecl closed (A₀ := list)
          (e₁ := lookup k (prepend x (.bvar 0)) (succE (.bvar 1)))
          (e₂ := lookup k (.bvar 0) (.bvar 1)) (B := natE)
          (test_sound law later) (ok.list xs)
      simp only [lookup,lookupFn,wrap,prepend,withByte,byteOf,succE,Expr.inst,Expr.instVar,
        Nat.lt_irrefl,ite_false,ite_true,Expr.liftN_zero] at tailEq
      have one : J [.cdecl natE] (lookup k (elements (x::xs)) (succE (.bvar 0)))
          (lookup k (elements xs) (.bvar 0)) natE := tailEq
      have two := TypedDefEq.inst_cdecl closed one (ok.numeral i)
      have kept := (elements_closed xs).inst_eq' (litE i) 0
      have keptAll := (elements_closed (x::xs)).inst_eq' (litE i) 0
      simp only [lookup,lookupFn,wrap,withByte,succE,Expr.inst,kept,keptAll] at two
      have fn : J [] (lookupFn k (elements (x::xs))) (lookupFn k (elements (x::xs)))
          (.forallE natE natE) :=
        .appDF (constJ_sound decl) (ok.typed _)
      have congr := TypedDefEq.appDF fn (ok.successor i)
      have rest := ih (fun _ h => cover (List.mem_cons_of_mem _ h)) i
      exact .trans congr (.trans two rest)

end Mettapedia.Languages.Lean.Spec.Revision.Bytes
