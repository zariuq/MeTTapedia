module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PageLevels
public import Mettapedia.Languages.Lean.Spec.TelescopeBeta
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Supplying a polymorphic family with universes and open arguments

A parameter receives a term of the calling context. A family
binder records a name without consuming a parameter. A field binder
remains a binder in both contexts.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace ArgumentSupply

open Lean4Lean (VLevel)
open Spec.Expr (substAll instL liftN_zero)
open RecursorSubstitution (Map apply inserted under_apply)
open ScopeSubstitution (Carries)
open FamilyIndices (outside)
open ScopedConstructors (arguments)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ Δ : List (Ty H V)} {src : Scope B Γ} {dst : Scope B Δ}
    {σ : Map B Γ Δ} {k : Nat} {xs : List Spec.Expr}
    {hidden : List Lean.Name} {ls : List VLevel}

/-- Entering a binder preserves the innermost variable and raises
the result for every other variable, even beyond the supplied prefix. -/
theorem shift (xs : List Spec.Expr) (k i : Nat) :
    (Spec.Expr.bvar (i+1)).substAll xs 0 (k+1) =
      ((Spec.Expr.bvar i).substAll xs 0 k).liftN 1 := by
  rw [Spec.Expr.substAll_bvar,Spec.Expr.substAll_bvar]
  simp only [Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]
  by_cases lt : i < k
  · rw [ite_eq_left lt,ite_eq_left lt,Spec.Expr.lift_bvar]
  · rw [ite_eq_right lt,ite_eq_right lt]
    cases hit : xs[i-k]? with
    | some a =>
      simp only [Option.map_some,Option.getD_some]
      rw [Spec.Expr.liftN_liftN_merge _ k 1 0 0 (by decide) (Nat.zero_le _)]
    | none =>
      have len := List.getElem?_eq_none_iff.mp hit
      simp only [Option.map_none,Option.getD_none,Spec.Expr.lift_bvar]
      congr 1
      omega

theorem prepend (xs : List Spec.Expr) (v : Spec.Expr) (i : Nat) :
    (Spec.Expr.bvar (i+1)).substAll (v :: xs) 0 = (Spec.Expr.bvar i).substAll xs 0 := by
  simp [Spec.Expr.substAll_bvar]

/-- Variables are supplied from the inside out. A successful read
of the source must have a target. The target can contain additional
variables which were never available in the declaration. -/
structure Supplies (σ : Map B Γ Δ) (src : Scope B Γ) (dst : Scope B Δ)
    (hidden : List Lean.Name) (ls : List VLevel) (xs : List Spec.Expr) (k : Nat) : Prop where
  localAt : ∀ i w, src.localAt i = some w →
    dst.write ((Spec.Expr.bvar i).substAll xs 0 k) = some (apply σ w)
  universeAt : ∀ l, apply σ (src.universeAt l) = dst.universeAt (l.inst ls)
  constantAt : ∀ c us, hidden.any (Spec.nameEqB · c) = false →
    apply σ (src.constantAt c us) = dst.constantAt c (us.map (VLevel.inst ls))
  recordAt : ∀ c, (apply σ (src.recordAt c).1,apply σ (src.recordAt c).2) = dst.recordAt c
  literalAt : ∀ l, apply σ (src.literalAt l) = dst.literalAt l

theorem Supplies.push (given : Supplies σ src dst hidden ls xs k) :
    Supplies (RecursorSubstitution.push σ) src.push dst.push hidden ls xs (k+1) where
  localAt := by
    intro i w found
    cases i with
    | zero =>
      cases found
      rw [Spec.Expr.substAll_bvar,ite_eq_left (Nat.zero_lt_succ k)]
      rfl
    | succ i =>
      change (src.localAt i).map under = some w at found
      obtain ⟨x,hit,rfl⟩ := Option.map_eq_some_iff.mp found
      rw [shift,ScopeShift.push_write,given.localAt i _ hit,under_apply]
      rfl
  universeAt := by intro l; simp only [Scope.push,under_apply,given.universeAt]
  constantAt := by intro c us ok; simp only [Scope.push,under_apply,given.constantAt c us ok]
  recordAt := by intro c; simp only [Scope.push,under_apply,← given.recordAt c]
  literalAt := by intro l; simp only [Scope.push,under_apply,given.literalAt]

theorem Supplies.argument (given : Supplies σ src dst hidden ls xs 0)
    {v : Spec.Expr} {a : T B Δ expr} (written : dst.write v = some a) :
    Supplies (RecursorSubstitution.insert σ a) src.push dst hidden ls (v :: xs) 0 where
  localAt := by
    intro i w found
    cases i with
    | zero =>
      cases found
      exact written
    | succ i =>
      change (src.localAt i).map under = some w at found
      obtain ⟨y,hit,rfl⟩ := Option.map_eq_some_iff.mp found
      rw [prepend,inserted]
      exact given.localAt _ _ hit
  universeAt := fun l => (inserted σ a _).trans (given.universeAt l)
  constantAt := fun c us ok => (inserted σ a _).trans (given.constantAt c us ok)
  recordAt := fun c => (congrArg₂ Prod.mk (inserted σ a _) (inserted σ a _)).trans (given.recordAt c)
  literalAt := fun l => (inserted σ a _).trans (given.literalAt l)

theorem Supplies.family (given : Supplies σ src dst hidden ls xs k) (v : T B Δ expr) :
    Supplies (RecursorSubstitution.insert σ v) (outside src) dst hidden ls xs k where
  localAt := by
    intro i w found
    change (src.localAt i).map under = some w at found
    obtain ⟨y,hit,rfl⟩ := Option.map_eq_some_iff.mp found
    rw [inserted]
    exact given.localAt _ _ hit
  universeAt := fun l => (inserted σ v _).trans (given.universeAt l)
  constantAt := fun c us ok => (inserted σ v _).trans (given.constantAt c us ok)
  recordAt := fun c => (congrArg₂ Prod.mk (inserted σ v _) (inserted σ v _)).trans (given.recordAt c)
  literalAt := fun l => (inserted σ v _).trans (given.literalAt l)


/-- Specialize universe levels before inserting the caller's terms.
Their universes belong to the caller. -/
def specialize (ls : List VLevel) (xs : List Spec.Expr) (k : Nat) (e : Spec.Expr) :=
  (e.instL ls).substAll xs 0 k

theorem Supplies.carries (given : Supplies σ src dst hidden ls xs k) {e : Spec.Expr}
    (free : e.mentions hidden = false) {w : T B Γ expr} (written : src.write e = some w) :
    Carries σ src dst e (specialize ls xs k e) := by
  induction e generalizing Γ Δ k with
  | bvar i =>
    change (src.localAt i).map _ = _
    change src.localAt i = _ at written
    rw [written]
    exact (given.localAt i w written).symm
  | lit l =>
    change some (Scope.literal (apply σ (src.literalAt l))) = _
    rw [given.literalAt]; rfl
  | const c us =>
    change some (UnseenValues.const (apply σ (src.constantAt c us))) = _
    rw [given.constantAt c us free]; rfl
  | sort u =>
    change some (UnseenValues.sortAt noSorts (apply σ (src.universeAt u))) = _
    rw [given.universeAt]; rfl
  | app _ _ f a =>
    simp only [Spec.Expr.mentions,Bool.or_eq_false_iff] at free
    rw [Scope.write] at written
    obtain ⟨_,r,more⟩ := Option.bind_eq_some_iff.mp written
    obtain ⟨_,s,_⟩ := Option.bind_eq_some_iff.mp more
    exact (f given free.1 r).app (a given free.2 s)
  | lam _ _ a b =>
    simp only [Spec.Expr.mentions,Bool.or_eq_false_iff] at free
    rw [Scope.write] at written
    obtain ⟨_,r,more⟩ := Option.bind_eq_some_iff.mp written
    obtain ⟨_,s,_⟩ := Option.bind_eq_some_iff.mp more
    exact (a given free.1 r).lam (b given.push free.2 s)
  | forallE _ _ a b =>
    simp only [Spec.Expr.mentions,Bool.or_eq_false_iff] at free
    rw [Scope.write] at written
    obtain ⟨_,r,more⟩ := Option.bind_eq_some_iff.mp written
    obtain ⟨_,s,_⟩ := Option.bind_eq_some_iff.mp more
    exact (a given free.1 r).prod (b given.push free.2 s)
  | letE _ _ _ a v b =>
    simp only [Spec.Expr.mentions,Bool.or_eq_false_iff] at free
    rw [Scope.write] at written
    obtain ⟨_,r,more⟩ := Option.bind_eq_some_iff.mp written
    obtain ⟨_,s,rest⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,t,_⟩ := Option.bind_eq_some_iff.mp rest
    exact (a given free.1.1 r).letE (v given free.1.2 s) (b given.push free.2 t)
  | proj c i _ x =>
    rw [Scope.write] at written
    obtain ⟨_,r,_⟩ := Option.bind_eq_some_iff.mp written
    exact (x given free r).proj i (given.recordAt c)

theorem Supplies.write (given : Supplies σ src dst hidden ls xs k) {e : Spec.Expr}
    (free : e.mentions hidden = false) {w : T B Γ expr} (written : src.write e = some w) :
    dst.write (specialize ls xs k e) = some (apply σ w) := by
  have move := given.carries free written
  unfold Carries at move
  rw [← move,written]
  rfl

theorem Supplies.many (given : Supplies σ src dst hidden ls xs k)
    {es : List Spec.Expr} {ws : List (T B Γ expr)}
    (free : ∀ e ∈ es, e.mentions hidden = false) (written : arguments src es = some ws) :
    arguments dst (es.map (specialize ls xs k)) = some (ws.map (fun x => apply σ x)) := by
  induction es generalizing ws with
  | nil => cases written; rfl
  | cons e es ih =>
    rw [arguments] at written
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at written
    obtain ⟨a,ok,bs,rest,rfl⟩ := written
    rw [List.map_cons,arguments,given.write (free e List.mem_cons_self) ok,
      ih (fun x h => free x (List.mem_cons_of_mem _ h)) rest]
    rfl


set_option smartUnfolding true in
theorem lift_subst (xs : List Spec.Expr) (e : Spec.Expr) (j k : Nat) (le : j ≤ k) :
    (e.liftN 1 j).substAll xs 0 (k+1) = (e.substAll xs 0 k).liftN 1 j := by
  induction e generalizing j k with
  | bvar i =>
    rw [Spec.Expr.liftN_bvar,Spec.Expr.substAll_bvar,Spec.Expr.substAll_bvar]
    by_cases low : i < j
    · simp [low,Nat.lt_of_lt_of_le low le,show i < k+1 by omega,Spec.Expr.liftN_bvar]
    simp only [ite_eq_right low,Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]
    by_cases mid : i < k
    · simp [mid,Spec.Expr.liftN_bvar,low]
    rw [ite_eq_right mid,ite_eq_right mid]
    cases hit : xs[i-k]? with
    | some a =>
      simp only [Option.map_some,Option.getD_some]
      rw [Spec.Expr.liftN_liftN_merge _ k 1 0 j (Nat.zero_le _) (by omega)]
    | none =>
      have len := List.getElem?_eq_none_iff.mp hit
      simp only [Option.map_none,Option.getD_none,Spec.Expr.liftN_bvar]
      rw [ite_eq_right (by omega)]
      congr 1
      omega
  | sort | lit | const => rfl
  | app _ _ f a =>
    simp only [Spec.Expr.liftN,substAll,f _ _ le,a _ _ le]
  | lam _ _ a b | forallE _ _ a b =>
    simp only [Spec.Expr.liftN,substAll,a _ _ le,b _ _ (Nat.succ_le_succ le)]
  | letE _ _ _ a v b =>
    simp only [Spec.Expr.liftN,substAll,a _ _ le,v _ _ le,b _ _ (Nat.succ_le_succ le)]
  | proj _ _ _ x => simp only [Spec.Expr.liftN,substAll,x _ _ le]

theorem beneath (e : Spec.Expr) :
    specialize ls xs (k+1) (e.liftN (k+1)) =
      (specialize ls xs k (e.liftN k)).liftN 1 := by
  unfold specialize
  rw [← Spec.Expr.liftN_liftN_merge e k 1 0 0 (by decide) (Nat.zero_le _),
    Spec.Expr.instL_liftN,lift_subst _ _ _ _ (Nat.zero_le _)]

theorem spine (ls : List VLevel) (xs : List Spec.Expr) (k : Nat)
    (e : Spec.Expr) (es : List Spec.Expr) :
    specialize ls xs k (e.appN es) =
      (specialize ls xs k e).appN (es.map (specialize ls xs k)) := by
  induction es generalizing e with
  | nil => rfl
  | cons a rest ih =>
    rw [Spec.Expr.appN_cons,ih,List.map_cons,Spec.Expr.appN_cons]
    rfl

theorem earlier (ls : List VLevel) (xs : List Spec.Expr) :
    (Spec.Expr.bvarsFrom 0 xs.length).map (specialize ls xs 0) = xs.reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,List.length_cons,Spec.FieldPrefix.newest_last,List.map_append]
    have raise : ∀ n, (Spec.Expr.bvarsFrom 1 n).map (specialize ls (x :: xs) 0) =
        (Spec.Expr.bvarsFrom 0 n).map (specialize ls xs 0) := by
      intro n
      induction n with
      | zero => rfl
      | succ n more =>
        rw [Spec.Expr.bvarsFrom_succ,Spec.Expr.bvarsFrom_succ,List.map_cons,List.map_cons,
          Nat.add_comm 1,Nat.zero_add,more]
        exact congrArg (fun a => a :: _) (prepend xs x n)
    rw [raise,ih]
    rfl

end ArgumentSupply
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
