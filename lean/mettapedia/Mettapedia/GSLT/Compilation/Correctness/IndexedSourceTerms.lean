module

public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceProfiles
public import Mettapedia.GSLT.Compilation.Correctness.DependentArguments
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.SupportPacking
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveBeta

/-!
# Inferring the telescope of an indexed clause

Read each argument with the dependent domain of the operation applied to
the preceding arguments. At the first missing name, propose that domain
as its type. A proposal made under a binder closes over that binder.
The next pass starts with the extended telescope. All successful readings
are subsequently checked by the independent dependent typing rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern Premise RewriteRule TypeExpr)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

abbrev Expr (n : Nat) := Tower.Tm n

/-- External notation may give a name to simultaneous application of a
function to a fixed number of arguments. It cannot replace a declaration. -/
structure Notation where
  applications : List (String × Nat) := []
  abstractions : List (String × Nat) := []
  deriving DecidableEq, Repr

def Notation.permitted (forms : Notation) (e : Entry) :=
  let macros := forms.applications ++ forms.abstractions
  decide (macros.map Prod.fst).Nodup && macros.all fun p =>
    p.2 > 0 && (e.read (.name p.1)).isNone && p.1 != Pattern.evalHead

structure Frame where
  slots : List (String × Nat)
  context : Tower.Ctx slots.length

variable {n : Nat}

def Frame.empty : Frame := ⟨[],.nil⟩

def Frame.push (f : Frame) (name : String) (capture : Nat) (type : Expr f.slots.length) : Frame :=
  ⟨(name,capture) :: f.slots, .snoc f.context type⟩

structure Scope (n : Nat) where
  find : String → Option (Expr n × Nat)
  bound : List (Fin n)

def Frame.scope (f : Frame) : Scope f.slots.length where
  find x :=
    let i := f.slots.findIdx (·.1 == x)
    if h : i < f.slots.length then some (.var ⟨i,h⟩,f.slots[i].2) else none
  bound := []

def Scope.bind (s : Scope n) (x : Option String) : Scope (n+1) where
  find y :=
    if x = some y then some (.var 0,0)
    else (s.find y).map fun (t,k) => (rename wk t,k)
  bound := 0 :: s.bound.map Fin.succ

theorem Scope.inside (s : Scope n) (x : String) :
    (s.bind (some x)).find x = some (.var 0,0) := by simp [Scope.bind]

theorem Scope.outside (s : Scope n) {x : Option String} {y : String} (fresh : x ≠ some y)
    {t : Expr n} {k : Nat} (found : s.find y = some (t,k)) :
    (s.bind x).find y = some (rename wk t,k) := by simp [Scope.bind,fresh,found]

inductive Request (n : Nat) where
  | invalid (why : String)
  | missing (name : String) (capture : Nat) (type : Expr n)

abbrev Attempt (n : Nat) (α : Type) := Except (Request n) α

def close (expected : Option (Expr n)) (read : Option (Expr (n+1)) → Attempt (n+1) (Expr (n+1))) :
    Attempt n (Expr n) :=
  let codomain := match expected with | some (.pi _ b) => some b | _ => none
  match read codomain with
  | .ok t => .ok (.lam t)
  | .error (.invalid msg) => .error (.invalid msg)
  | .error (.missing x k type) =>
    match expected with
    | some (.pi a _) => .error (.missing x (k+1) (.pi a type))
    | _ => .error (.invalid s!"no domain for a binder of {x}")

theorem close_missing (a : Expr n) (b t : Expr (n+1)) (x : String) (k : Nat)
    (read : Option (Expr (n+1)) → Attempt (n+1) (Expr (n+1)))
    (body : read (some b) = .error (.missing x k t)) :
    close (some (.pi a b)) read = .error (.missing x (k+1) (.pi a t)) := by
  simp [close,body]

abbrev Reader := ∀ {n : Nat}, Scope n → Option (Expr n) → Attempt n (Expr n)

def group (read : Reader) :
    {n : Nat} → Scope n → Option (Expr n) → List (Option String) → Attempt n (Expr n)
  | _,s,a,[] => read s a
  | _,s,a,x::xs => close a (fun b => group read (s.bind x) b xs)

def abstract (depth : Nat) (t : Expr n) : Expr n :=
  Nat.rec (motive := fun _ => Expr n) t (fun _ x => .lam (rename wk x)) depth

/-- An explicitly supplied spine already contains its arguments. A
field opens only the places declared by its operation. Width zero
passes an ordinary function value intact. -/
inductive Use
  | function
  | field (width : Nat)

def variableAt (e : Entry) (s : Scope n) (expected : Option (Expr n)) (name : String)
    (use : Use) : Attempt n (Expr n) := do
  match s.find name with
  | some (t,k) =>
    let .field width := use | return t
    if k > s.bound.length then throw (.invalid s!"missing local arguments for {name}")
    let args := (s.bound.take k).reverse
    return DependentArguments.expand width (args.foldl (fun u i => Tm.app u (.var i)) t)
  | none =>
    if let some v := e.read (.name name) then return liftClosed v
    let some type := expected | throw (.invalid s!"no declared domain for {name}")
    throw (.missing name 0 type)

def applyTerms (f : Expr n) (xs : List (Expr n)) := xs.foldl Tm.app f

theorem apply_substitute {m : Nat} (σ : Sub Tower.Head n m) (f : Expr n) (xs : List (Expr n)) :
    subst σ (applyTerms f xs) = applyTerms (subst σ f) (xs.map (subst σ)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

/-- Open a used index before checking the next dependent argument.
When the binder is unused, retain the redex for the typing checker.
Otherwise a malformed operand could disappear before it was checked. -/
def invoke (f : Expr n) (xs : List (Expr n)) :=
  match f, xs with
  | .lam b, [x] => if 0 ∈ b.support then inst0 x b else .app (.lam b) x
  | _, _ => applyTerms f xs

theorem invoke_converts (R : Rules Tower.Head) (f : Expr n) (xs : List (Expr n)) :
    Conv R.headEq (applyTerms f xs) (invoke f xs) R.computation := by
  unfold invoke
  split
  · split
    · exact .rel _ _ (.betaPi _ _)
    · exact .refl _
  · exact .refl _

/-- Every replacement remains observable in the term sent to the
typing checker, including under further binders. -/
theorem invoke_injective (b : Expr (n+1)) :
    Function.Injective (fun x => invoke (.lam b) [x]) := by
  intro x y h
  by_cases used : (0 : Fin (n+1)) ∈ b.support
  · change invoke (.lam b) [x] = invoke (.lam b) [y] at h
    rw [invoke,invoke,ite_eq_left used,ite_eq_left used] at h
    exact (subst_eq_iff_agree_freeVariables b (subst0 x) (subst0 y)).mp h 0
      ((Tm.mem_support _ _).mp used)
  · change invoke (.lam b) [x] = invoke (.lam b) [y] at h
    rw [invoke,invoke,ite_eq_right used,ite_eq_right used] at h
    exact (Tm.app.inj h).2

theorem unused_typed {e : Entry} {Γ : Tower.Ctx n} {b : Expr (n+1)} {x a : Expr n}
    (unused : (0 : Fin (n+1)) ∉ b.support)
    (ok : FormationSensitive.Judgment e.rules Γ (invoke (.lam b) [x]) a) :
    ∃ t, FormationSensitive.Judgment e.rules Γ x t := by
  rw [invoke,ite_eq_right unused] at ok
  obtain ⟨t,_,_,typed,_,_⟩ := ok.typing.appGeneration
  exact ⟨t,ok.context,typed⟩

theorem invoke_substitute (R : Rules Tower.Head) {m : Nat} (σ : Sub Tower.Head n m)
    (f : Expr n) (xs : List (Expr n)) :
    Conv R.headEq (subst σ (invoke f xs)) (invoke (subst σ f) (xs.map (subst σ))) R.computation := by
  have first := (invoke_converts R f xs).substitute σ
  rw [apply_substitute] at first
  exact .trans _ _ _ (.symm _ _ first) (invoke_converts R _ _)

variable (e : Entry) (forms : Notation)

mutual
def read : {n : Nat} → Scope n → Option (Expr n) → Pattern → Attempt n (Expr n)
  | _,s,a,.fvar x => variableAt e s a x (.field 0)
  | n,s,_,.bvar i =>
    if h : i < n ∧ i < s.bound.length then .ok (.var ⟨i,h.1⟩)
    else .error (.invalid "bound index outside the lexical scope")
  | _,s,a,.lambda x t => close a fun b => read (s.bind x) b t
  | _,s,a,.multiLambda k xs t => do
    if k = 0 || (!xs.isEmpty && xs.length != k) then throw (.invalid "binder count mismatch")
    let names := if xs.isEmpty then List.replicate k none else xs.map some
    group (fun inner b => read inner b t) s a names
  | _,s,_,.subst t v => do
    let x ← read s none v
    match ← close none (fun _ => read (s.bind none) none t) with
    | .lam body => return invoke (.lam body) [x]
    | _ => throw (.invalid "expected a scoped substitution body")
  | _,_,_,.collection .. => .error (.invalid "collection occurrence needs its family interpretation")
  | _,s,_,.apply op args => do
    if op = Pattern.evalHead || forms.applications.contains (op,args.length-1) then
      let fn :: rest ← fields s none args [.function] | throw (.invalid "empty application")
      if rest.isEmpty then throw (.invalid "application has no operands")
      return invoke fn rest
    if let some k := forms.abstractions.lookup op then
      let [body] ← fields s none args [] | throw (.invalid "abstraction notation needs one operand")
      return abstract k body
    let some p := e.registration.profiles.lookup (Lean.Name.mkSimple op)
      | throw (.invalid s!"unknown operation {op}")
    if args.length != p.arity then throw (.invalid s!"wrong argument count at {op}")
    let widths := DependentArguments.widths (e.toSource.inventory e.ordinary) op p
    let inputs ← fields s (some (liftClosed p.type)) args (widths.map Use.field)
    return applyTerms (.const (Lean.Name.mkSimple op)) inputs
termination_by structural _ _ _ p => p

def fields : {n : Nat} → Scope n → Option (Expr n) → List Pattern → List Use → Attempt n (List (Expr n))
  | _,_,_,[],_ => .ok []
  | _,s,expected,x::xs,uses => do
    let domain := match expected with | some (.pi a _) => some a | _ => none
    let value ← match x with
      | .fvar name => variableAt e s domain name (uses.headD (.field 0))
      | _ => read s domain x
    let rest := match expected with | some (.pi _ b) => some (inst0 value b) | _ => none
    return value :: (← fields s rest xs uses.tail)
termination_by structural _ _ _ ps _ => ps
end

def seed (f : Frame) (param : String × TypeExpr) : Except String Frame := do
  if (f.slots.map Prod.fst).contains param.1 then throw s!"repeated variable {param.1}"
  let type ← ModuleSource.JudgmentTelescopes.simple param.2
  let scope := fun x => (f.scope.find x).map Prod.fst <|> (e.read (.name x)).map liftClosed
  let some a := DependentSignatures.read e.environment.projections scope type
    | throw s!"unknown type at {param.1}"
  return f.push param.1 0 a

structure Pair (n : Nat) where
  left : Expr n
  right : Expr n

structure Body (n : Nat) where
  result : Pair n
  premises : List (Pair n)

def premise (s : Scope n) : Premise → Attempt n (Pair n)
  | .congruence x y => return ⟨← read e forms s none x, ← read e forms s none y⟩
  | _ => .error (.invalid "premise needs the corresponding judgment interpreter")

def body (f : Frame) (r : RewriteRule) : Attempt f.slots.length (Body f.slots.length) := do
  if r.bindings.isSome then throw (.invalid "explicit binding specification needs occurrence replay")
  let x ← read e forms f.scope none r.left
  let y ← read e forms f.scope none r.right
  return ⟨⟨x,y⟩,← r.premises.mapM (premise e forms f.scope)⟩

structure Clause where
  frame : Frame
  terms : Body frame.slots.length

def discover (r : RewriteRule) : Nat → Frame → Except String Clause
  | 0,_ => .error "unfinished telescope inference"
  | fuel+1,f =>
    match body e forms f r with
    | .ok terms => .ok ⟨f,terms⟩
    | .error (.invalid why) => .error why
    | .error (.missing x k a) => discover r fuel (f.push x k a)

def elaborate (r : RewriteRule) (fuel : Nat) : Except String Clause := do
  let initial ← r.typeContext.foldlM (seed e) Frame.empty
  discover e forms r fuel initial

theorem discovered {r : RewriteRule} {fuel : Nat} {f : Frame} {c : Clause}
    (ok : discover e forms r fuel f = .ok c) :
    body e forms c.frame r = .ok c.terms := by
  induction fuel generalizing f with
  | zero => cases ok
  | succ fuel ih =>
    rw [discover] at ok
    split at ok
    · cases ok
      assumption
    · cases ok
    · exact ih ok

theorem elaborated {r : RewriteRule} {fuel : Nat} {c : Clause}
    (ok : elaborate e forms r fuel = .ok c) :
    body e forms c.frame r = .ok c.terms := by
  obtain ⟨_,_,seen⟩ := Except.bind_eq_ok (step := r.typeContext.foldlM (seed e) Frame.empty)
    (next := discover e forms r fuel) ok
  exact discovered e forms seen

#print axioms close_missing
#print axioms apply_substitute
#print axioms invoke_injective
#print axioms unused_typed
#print axioms elaborated

end Mettapedia.GSLT.Compilation.Correctness.IndexedSource
