module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldSupply
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Collecting recursive hypotheses and calls in order

The type of a method contains products over previously identified
hypotheses. The equation applies a method to previously identified
calls. In either case the continuation remembers the ordered inputs,
with the final argument still open.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace MethodContinuation

open Elimination (under)
open ContainerInstance (shift substitute applyArgs)
open UnseenValues (head)
open AppliedFamily (field appAt)
open ParametricSource (ParameterTerms)
open AtMotive (along)
open ScopedConstructors (arguments)
open FieldIndices (Scope)
open MotiveTable (ArgsIn later)
open FamilyIndices (R)
open Mettapedia.Languages.Lean
open Spec.FieldPrefix (close)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ Δ : List (Ty H V)} {env : Scope B Γ}

noncomputable section

/-- All the bindings in the list are known before the hypotheses
start. The final body is also expressed in that earlier scope. -/
def bindAll : ArgsIn B Γ → T B Γ expr → T B Γ expr
  | [], g => g
  | t :: ts, g => field t (under (bindAll ts g))

def insert (ts : ArgsIn B Γ) : T B (expr :: Γ) expr :=
  bindAll (later ts) (.var .zero)

def invoke (ts : ArgsIn B Γ) : T B (expr :: Γ) expr :=
  along (.var .zero) ts

end

theorem append (ts : ArgsIn B Γ) (a g : T B Γ expr) :
    bindAll (ts ++ [a]) g = bindAll ts (field a (under g)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.cons_append,bindAll,bindAll,ih]

theorem natural (ρ : R B Γ Δ) (ts : ArgsIn B Γ) (g : T B Γ expr) :
    rename ρ (bindAll ts g) = bindAll (ts.map (rename ρ)) (rename ρ g) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change field (rename ρ t) (rename (liftRen ρ [expr]) (under (bindAll ts g))) = _
    rw [List.map_cons,bindAll,← ih]
    simp only [under,weaken,rename_comp]
    rfl

theorem apply_all (ts : ArgsIn B Γ) (g : T B Γ expr) :
    substitute (insert ts) g = bindAll ts g := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    have lifted (t : T B (expr :: Γ) expr) :
        Mettapedia.OSLF.Binding.bind (liftSub (extend (S := ParameterTerms Terms B) g) [expr])
          (weaken t) = under (substitute t g) := by
      unfold under substitute inst weaken
      rw [bind_rename,rename_bind]
      rfl
    change field (inst (S := ParameterTerms Terms B) (weaken a) g)
      (Mettapedia.OSLF.Binding.bind (liftSub (extend (S := ParameterTerms Terms B) g) [expr])
        (weaken (insert ts))) = _
    rw [inst_weaken,lifted,ih]
    rfl

theorem apply_after (ts : ArgsIn B Γ) :
    reopenUnder expr (insert ts) = insert (later ts) := by
  rw [insert,reopenUnder,natural,insert]
  simp only [later,List.map_map,Function.comp_def,under,weaken,rename_comp]
  rfl

theorem add (ts : ArgsIn B Γ) (a : T B Γ expr) :
    MinorInputs.add (insert ts) a = insert (ts ++ [a]) := by
  rw [MinorInputs.add,apply_after,apply_all,insert]
  have more : later (ts ++ [a]) = later ts ++ [under a] := by simp [later]
  rw [more,append]
  rfl

theorem invoke_after (ts : ArgsIn B Γ) :
    reopenUnder expr (invoke ts) = invoke (later ts) := by
  induction ts using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys a ih =>
    have more : later (ys ++ [a]) = later ys ++ [under a] := by simp [later]
    rw [invoke,AtMotive.last,more,invoke,AtMotive.last]
    change appAt noSorts (reopenUnder expr (invoke ys)) (reopenUnder expr (under a)) = _
    rw [ih]
    simp only [reopenUnder,under,shift,weaken,rename_comp]
    rfl

theorem invoke_last (ts : ArgsIn B Γ) (a : T B Γ expr) :
    invoke (ts ++ [a]) = appAt noSorts (invoke ts) (under a) :=
  AtMotive.last _ _ _

theorem lift {xs : List Spec.Expr} {ts : ArgsIn B Γ}
    (rendering : arguments env xs = some ts) :
    arguments env.push (xs.map fun x => x.liftN 1) = some (later ts) := by
  have indexed := ScopedConstructors.aligned rendering
  clear rendering
  induction indexed with
  | nil => rfl
  | cons x _ ih =>
    rw [List.map_cons,arguments,ScopeShift.push_write,x,ih]
    rfl

theorem single {xs : List Spec.Expr} {ts : ArgsIn B Γ} {a : Spec.Expr} {b : T B Γ expr}
    (rendering : arguments env xs = some ts) (arg : env.write a = some b) :
    arguments env (xs ++ [a]) = some (ts ++ [b]) := by
  have indexed := ScopedConstructors.aligned rendering
  clear rendering
  induction indexed with
  | nil => rw [List.nil_append,arguments,arg]; rfl
  | cons x _ ih =>
    rw [List.cons_append,arguments,x,ih]
    rfl

theorem hypotheses {xs : List Spec.Expr} {ts : ArgsIn B Γ} {x : Spec.Expr} {g : T B Γ expr}
    (rendering : arguments env xs = some ts) (target : env.write x = some g) :
    env.write (close xs x) = some (substitute (insert ts) g) := by
  rw [apply_all]
  have indexed := ScopedConstructors.aligned rendering
  clear rendering
  induction indexed with
  | nil => exact target
  | cons first _ ih =>
    rw [close,Scope.write,ScopeShift.push_write,first,ih]
    rfl

theorem calls {xs : List Spec.Expr} {ts : ArgsIn B Γ} {x : Spec.Expr} {g : T B Γ expr}
    (rendering : arguments env xs = some ts) (target : env.write x = some g) :
    env.write (x.appN xs) = some (substitute (invoke ts) g) := by
  rw [invoke,substitute,RecursiveArguments.supply_args]
  exact RecursiveArguments.applies rendering target

end MethodContinuation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
