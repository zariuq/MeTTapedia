module

public import Mettapedia.OSLF.Syntax.BindingSignature
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.SubstitutionCaptureCanary

/-!
# The executable reflective model, presented as a binding signature

The receiver binding in the named model translates to an intrinsically
scoped continuation. Open substitution must put a free occurrence under that
continuation without letting the new binder capture it. The comparison below
tests the repaired operation against both the binding-signature translation
and the shadowing-only replacement used without its freshness condition.
-/

@[expose] public section


namespace Mettapedia.OSLF.Binding
namespace ProcMigration

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic

set_option autoImplicit false

/-! ## Presenting the executable model as a binding signature -/

/-- Its three sorts: names, data, processes. -/
inductive PSrt where
  | nm
  | dat
  | pr
  deriving DecidableEq, Repr

/-- Keep the named model's six input forms distinct, including the
two fixed-width forms selected by its one-step evaluator. -/
inductive InputKind where
  | recv | contract | join | pjoin | join2 | pjoin2
  deriving DecidableEq, Repr

/-- In the translated patterns a binding position carries the number
of its first occurrence in this group. A repeated position therefore
retains the equality constraint of the source pattern. -/
structure Tests (channels binders : Nat) where
  patterns : List Pat
  count : patterns.length = channels
  width : (patterns.flatMap patVars).length = binders

def Tests.single : Tests 1 1 := ⟨[.bind 0], rfl, by simp [patVars]⟩

/-- The binders of a join open simultaneously in its continuation.
All the channels are read outside the new scope. -/
inductive POp : PSrt → Type where
  | nil : POp .pr
  | parallel (n : Nat) : POp .pr
  | send : POp .pr
  | listen (kind : InputKind) {n m : Nat} (tests : Tests n m) : POp .pr
  | quote : POp .pr
  | drop : POp .pr
  | fresh : POp .pr
  | freeN (s : String) : POp .nm
  | freshN (i : Nat) : POp .nm
  | nameOf : POp .nm
  | atomD (s : String) : POp .dat
  | tuple (n : Nat) : POp .dat
  | nameD : POp .dat

/-- Each pattern variable and each fresh scope binds one datum.
Reading one as a channel additionally requires a name. -/
abbrev psig : Signature where
  Srt := PSrt
  Op := POp
  arity := fun {_} o => match o with
    | .nil => []
    | .parallel n => List.replicate n ([], PSrt.pr)
    | .send => [([], PSrt.nm), ([], PSrt.dat)]
    | @POp.listen _ n m _ =>
        List.replicate n ([],PSrt.nm) ++ [(List.replicate m PSrt.dat,PSrt.pr)]
    | .quote | .drop => [([], PSrt.pr)]
    | .fresh => [([PSrt.dat], PSrt.pr)]
    | .freeN _ | .freshN _ => []
    | .nameOf => [([], PSrt.dat)]
    | .atomD _ => []
    | .tuple n => List.replicate n ([],PSrt.dat)
    | .nameD => [([], PSrt.nm)]

/-- A naming environment, innermost binder first. -/
abbrev ctxOf (env : List Nat) : Ctx psig := env.map (fun _ => PSrt.dat)

/-- Where a named variable sits in the environment. -/
def lookupEnv : (env : List Nat) → Nat → Option (Var (ctxOf env) PSrt.dat)
  | [], _ => none
  | e :: rest, x =>
      if e = x then some .zero else (lookupEnv rest x).map .succ

mutual
/-- Translate a name. -/
def toName (env : List Nat) : Name → Option (Term psig (ctxOf env) PSrt.nm)
  | .free s => some (Term.op (S := psig) (POp.freeN s) .nil)
  | .fresh _ => none
  | .var x => (toData env (.var x)).map (fun d =>
      Term.op (S := psig) POp.nameOf (.cons d .nil))

/-- Translate a datum. -/
def toData (env : List Nat) : Data → Option (Term psig (ctxOf env) PSrt.dat)
  | .atom a => some (Term.op (S := psig) (POp.atomD a) .nil)
  | .var x => (lookupEnv env x).map Term.var
  | .tuple _ => none
  | .name n => match n with
      | .free s => some (Term.op (S := psig) POp.nameD
          (.cons (Term.op (S := psig) (POp.freeN s) .nil) .nil))
      | _ => none
end

/-- The original binary fragment. ProcInterpretation extends the
translation to every process and ProcCompatibility proves agreement. -/
def toProc : (env : List Nat) → Proc → Option (Term psig (ctxOf env) PSrt.pr)
  | _, .nil => some (Term.op (S := psig) POp.nil .nil)
  | env, .par [a, b] =>
      match toProc env a, toProc env b with
      | some ta, some tb => some (Term.op (S := psig) (POp.parallel 2) (.cons ta (.cons tb .nil)))
      | _, _ => none
  | env, .send ch d =>
      match toName env ch, toData env d with
      | some tc, some td => some (Term.op (S := psig) POp.send (.cons tc (.cons td .nil)))
      | _, _ => none
  | env, .recv ch (.bind x) body =>
      match toName env ch, toProc (x :: env) body with
      | some tc, some tb => some (Term.op (S := psig)
          (POp.listen .recv Tests.single) (by
            change Args psig [([],PSrt.nm),([PSrt.dat],PSrt.pr)] (ctxOf env)
            exact .cons tc (.cons tb .nil)))
      | _, _ => none
  | _, _ => none

/-- The two alpha-variants have the same translation. -/
theorem alpha_variants_translate_equal :
    toProc [0] receiverBindingOne = toProc [0] receiverBindingTwo := rfl

/-- Both substitutions still have equal translations, and the introduced
variable occurs free exactly once. -/
theorem substProc_respects_alpha :
    toProc [1, 0] (substProc capturingSubst receiverBindingOne) =
      toProc [1, 0] (substProc capturingSubst receiverBindingTwo) ∧
    (toProc [1, 0] (substProc capturingSubst receiverBindingOne)).map
      (countVar (Var.zero : Var (ctxOf [1, 0]) PSrt.dat)) = some 1 := by
  rw [substProc_freshens, substProc_alpha_variant]
  exact ⟨rfl,rfl⟩

/-- Without freshening, the image of the same example loses its free variable. -/
theorem unprepared_loses_occurrence :
    (toProc [1, 0] (Hygiene.applyPrepared capturingSubst receiverBindingOne)).map
      (countVar (Var.zero : Var (ctxOf [1, 0]) PSrt.dat)) = some 0 := by
  rw [unprepared_capture.1]
  rfl

end ProcMigration
end Mettapedia.OSLF.Binding
