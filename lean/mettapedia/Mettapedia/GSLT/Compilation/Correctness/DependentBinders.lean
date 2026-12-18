module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures
public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef

/-!
# Grouped binders in a finite dependent telescope

Each name extends the argument context by one slot. A repeated name
shadows its earlier binding, which remains accessible by index. Anonymous
slots shift the surrounding variables in the same way. The argument
reader below carries the remaining number of implicit function fields
through a group, so an enclosing argument is expanded in its own scope.

These are finite products. A variadic parameter in an ordinary signature
retains its own type and interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentBinders

open Mettapedia.GSLT.LanguageDef.DependentSignatures (Scope)
open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

variable {H : Type} {n : Nat}

def push (env : Scope H n) : Option String → Scope H (n+1)
  | some name => Mettapedia.GSLT.LanguageDef.DependentSignatures.bind env name
  | none => fun x => (env x).map (rename wk)

theorem bound (env : Scope H n) (x : String) :
    push env (some x) x = some (.var 0) := by simp [push,Mettapedia.GSLT.LanguageDef.DependentSignatures.bind]

theorem outside (env : Scope H n) (h : Option String) (x : String) (apart : h ≠ some x) :
    push env h x = (env x).map (rename wk) := by
  cases h with
  | none => rfl
  | some y =>
    have diff : x ≠ y := by rintro rfl; contradiction
    simp [push,Mettapedia.GSLT.LanguageDef.DependentSignatures.bind,diff]

abbrev Body (H : Type) := ∀ {m : Nat}, Scope H m → Option (Tm H m)

def under (body : Body H) : {m : Nat} → Scope H m → List (Option String) → Option (Tm H m)
  | _,env,[] => body env
  | _,env,h :: hs => return .lam (← under body (push env h) hs)

def group (body : Body H) (env : Scope H n) (arity : Nat) (names : List String) : Option (Tm H n) :=
  if arity = 0 then none
  else if names.isEmpty then under body env (List.replicate arity none)
  else if names.length = arity then under body env (names.map some)
  else none

theorem size {body : Body H} {env : Scope H n} {k labels out}
    (seen : group body env k labels = some out) :
    0 < k ∧ (labels = [] ∨ labels.length = k) := by
  simp only [group] at seen
  split at seen
  · contradiction
  · rename_i positive
    refine ⟨Nat.pos_of_ne_zero positive,?_⟩
    split at seen
    · exact .inl (List.isEmpty_iff.mp ‹_›)
    · split at seen
      · exact .inr ‹_›
      · contradiction

abbrev Read (H : Type) := ∀ {m : Nat}, Scope H m → Nat → Pattern → Option (Tm H m)

def Abstracts (read : Read H) : Prop :=
  ∀ {n : Nat} (env : Scope H n) (k : Nat) (hint : Option String) (p : Pattern),
    read env k (.lambda hint p) =
      (do return .lam (← read (push env hint) (k-1) p))

theorem nest (read : Read H) (single : Abstracts read)
    (env : Scope H n) (k : Nat) (hs : List (Option String)) (p : Pattern) :
    under (fun e => read e (k - hs.length) p) env hs =
      read env k (hs.foldr Pattern.lambda p) := by
  induction hs generalizing n k with
  | nil => simp [under]
  | cons h hs ih =>
    rw [List.foldr_cons,under]
    refine Eq.trans ?_ (single env k h (hs.foldr Pattern.lambda p)).symm
    have count : k - (h :: hs).length = k - 1 - hs.length := by simp; omega
    simp only [count,ih]

theorem named (read : Read H) (single : Abstracts read)
    (env : Scope H n) (k : Nat) (xs : List String) (nonempty : xs ≠ []) (p : Pattern) :
    group (fun e => read e (k - xs.length) p) env xs.length xs =
      read env k (CoreReduction.nestBinders xs p) := by
  have empty : xs.isEmpty = false := by simp [nonempty]
  have count : xs.length ≠ 0 := by simpa using nonempty
  have same := nest read single env k (xs.map some) p
  simpa [group,count,empty,CoreReduction.nestBinders,List.foldr_map,Function.comp_def] using same

theorem anonymous (read : Read H) (single : Abstracts read)
    (env : Scope H n) (k s : Nat) (pos : 0 < s) (p : Pattern) :
    group (fun e => read e (k - s) p) env s [] =
      read env k (CoreReduction.wrapBinders s p) := by
  have fold : (List.replicate s none).foldr Pattern.lambda p = CoreReduction.wrapBinders s p := by
    clear pos
    induction s with
    | zero => rfl
    | succ s ih => simp [List.replicate_succ,CoreReduction.wrapBinders,ih]
  have same := nest read single env k (List.replicate s none) p
  simpa [group,Nat.ne_of_gt pos,fold] using same

end Mettapedia.GSLT.Compilation.Correctness.DependentBinders

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentBinders.nest
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentBinders.named
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentBinders.anonymous
