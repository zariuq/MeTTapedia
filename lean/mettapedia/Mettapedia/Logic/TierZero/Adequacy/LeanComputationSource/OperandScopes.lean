module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueSubstitution
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientMembers
import all Init.Data.Repr
import all Lean.Level

/-!
# Opening a term below a telescope of local operands

A family of proof arguments can be displayed under another variable
that it does not use. Insert and remove such a variable at its actual
depth. The argument itself can contain noncanonical digits.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding true

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.Lean
open FamilyFormation
open FamilyFormation.WrittenOut (noSorts)
open Articles (Terms)
open UnseenValues (expr sortAt)
open CodedDerivations (Places)
open Files (Names)
open RecursorSubstitution (Map)
open ParametricSource (ParameterTerms)
open SelectedSpine (TermAt)
open FamilyIndices (R move)
open FieldIndices (Scope)
open Spec (Expr)
open Elimination (under)
open QuotientMembers (pushN)
open _root_.Lean (Name)

namespace ValueWords

noncomputable section

variable {N : Type} {Γ Δ : List (Ty H Empty)} {M : Places N} {U other : Nat}
    {P : Name → Prop} {src : Scope (Names N) Γ} {a : TermAt N Γ}
    {x y : Expr} {σ : Map (Names N) Γ Δ} {target : Scope (Names N) Δ} {k : Nat}
    {op : Action}

abbrev newer (n : Nat) (Γ : List (Ty H Empty)) := List.replicate n expr ++ Γ

theorem Fits.under_many (ok : Fits M other U P op k σ src target)
    (beneath : Beneath M other U P op) (n : Nat) :
    Fits M other U P op (k+n) (liftSub σ (List.replicate n expr))
      (pushN n src) (pushN n target) := by
  induction n with
  | zero => exact ok
  | succ n ih =>
    have same : liftSub σ (List.replicate (n+1) expr) =
        RecursorSubstitution.push (liftSub σ (List.replicate n expr)) := by
      funext a v
      cases v <;> rfl
    rw [same]
    exact ih.push beneath

theorem Word.supply (n : Nat) {w : TermAt N (newer n (expr :: Γ))}
    (body : Word M other U P (pushN n src.push) w x) (arg : Word M other U P src a y) :
    Word M other U P (pushN n src)
      (Mettapedia.OSLF.Binding.bind (liftSub (extend a) (List.replicate n expr)) w) (x.inst y n) := by
  have move := (Fits.supply arg).under_many (opening M other U P y) n
  rw [Nat.zero_add] at move
  exact body.carry move (opening M other U P y)

abbrev shift (B : Type) (Γ : List (Ty H Empty)) (n : Nat) : R (Names B) Γ (newer n Γ) :=
  fun _ v => weakenVar (S := ParameterTerms Terms (Names B)) (List.replicate n expr) v

theorem first_gap (env : Scope (Names N) Γ) (n : Nat) :
    ScopeShift.Gap (move (shift N Γ n) env) (pushN n env) n 0 := by
  induction n with
  | zero =>
    have same : move (shift N Γ 0) env = env := by
      change move (fun _ x => x) env = _
      have unchanged (o : Option (TermAt N Γ)) : o.map (fun t => t) = o := by cases o <;> rfl
      simp only [move,rename_id,unchanged]
    rw [same]
    exact ⟨fun i => by rw [ite_eq_right (Nat.not_lt_zero i)]; rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    have more : move (shift N Γ (n+1)) env = FamilyIndices.outside (move (shift N Γ n) env) := by
      simp only [move,FamilyIndices.outside,Option.map_map,Function.comp_def,rename_comp]
      rfl
    rw [more]
    constructor
    · intro i
      have prior := ih.position i
      rw [ite_eq_right (Nat.not_lt_zero i)] at prior ⊢
      exact congrArg (Option.map under) prior
    · exact congrArg (fun l => fun u => under (l u)) ih.universes
    · exact congrArg (fun c => fun name us => under (c name us)) ih.constants
    · exact congrArg (fun c => fun name => (under (c name).1,under (c name).2)) ih.records
    · exact congrArg (fun c => fun lit => under (c lit)) ih.literals

theorem further_gap (env : Scope (Names N) Γ) (n m : Nat) :
    ScopeShift.Gap (move (liftRen (shift N Γ n) (List.replicate m expr)) (pushN m env))
      (pushN m (pushN n env)) n m := by
  induction m with
  | zero => exact first_gap env n
  | succ m ih =>
    have same : liftRen (shift N Γ n) (List.replicate (m+1) expr) =
        liftRen (liftRen (shift N Γ n) (List.replicate m expr)) [expr] := by
      funext a v
      cases v <;> rfl
    rw [same]
    change ScopeShift.Gap (move (liftRen (liftRen (shift N Γ n) (List.replicate m expr)) [expr])
      (pushN m env).push) (pushN m (pushN n env)).push n (m+1)
    rw [FamilyIndices.push]
    exact ih.push

theorem Word.insert (n m : Nat) {b : TermAt N (newer m Γ)}
    (body : Word M other U P (pushN m src) b x) :
    Word M other U P (pushN m (pushN n src))
      (rename (liftRen (shift N Γ n) (List.replicate m expr)) b) (x.liftN n m) :=
  body.raise _ (further_gap src n m)

theorem Word.remove (n : Nat) {b : TermAt N (newer n Γ)}
    (body : Word M other U P (pushN n src.push)
      (rename (liftRen (fun _ v => .succ v) (List.replicate n expr)) b) x) :
    ∃ y, Word M other U P (pushN n src) b y := by
  have anchor : Word M other U P src (sortAt noSorts (src.universeAt .zero)) (.sort .zero) :=
    .sortLevel trivial rfl
  have result := Word.supply n body anchor
  rw [bind_rename,liftSub_liftRen] at result
  change Word M other U P (pushN n src)
    (Mettapedia.OSLF.Binding.bind (liftSub (S := ParameterTerms Terms (Names N)) (Γ := Γ) (fun _ v => .var v)
      (List.replicate n expr)) b) _ at result
  rw [liftSub_var,bind_id] at result
  exact ⟨_,result⟩

end
end ValueWords
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
