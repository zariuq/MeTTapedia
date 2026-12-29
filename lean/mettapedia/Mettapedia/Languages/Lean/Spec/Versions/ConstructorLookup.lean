module

public import Mettapedia.Languages.Lean.Spec.Versions.LiteralFunctions
public import Mettapedia.Languages.Lean.Spec.Versions.DependentSpine
public import Mettapedia.Machines.Places.ConstructorPrefix

/-!
# Checked lookup in an observed constructor prefix

The recognition test is two equations over a fresh head, tail and
index. An optional trailing parameter is checked as a fourth fresh
variable, including on the recursive call. Operator and constructor
expressions may already have parameters from the caller. Their names
play no role.

An ordinary call can have any fixed sequence of trailing operands.
All proofs keep the revision permissions through the last argument.
The observer only uses a successfully read constructor. Neither a
named empty constructor nor a rule for a miss is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ConstructorLookup

open NatLitArith Revision
open Mettapedia.Machines.Places
open ConstructorPrefix
open _root_.Lean (DefinitionSafety)

variable {theory : Theory} {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}

local notation "J" => Derives theory U safety

/-- All four expressions are relative to the same ambient context.
The constructor is already specialized to the element type. -/
structure Family where
  elem : Expr
  sequence : Expr
  cons : Expr
  get : Expr

def triple (e : Expr) := e.lift.lift.lift

def scope (F : Family) (Γ : List LocalDecl) :=
  LocalDecl.cdecl natE :: .cdecl F.sequence.lift :: .cdecl F.elem :: Γ

def node (F : Family) (x xs : Expr) := Expr.app (.app F.cons x) xs

def call (F : Family) (args : List Expr) (xs i : Expr) :=
  (Expr.app (.app F.get xs) i).appN args

def under (F : Family) : Family :=
  ⟨triple F.elem,triple F.sequence,triple F.cons,triple F.get⟩

def row (F : Family) := node (under F) (.bvar 2) (.bvar 1)

def atZero (F : Family) := call (under F) [] (row F) zeroE
def atSucc (F : Family) := call (under F) [] (row F) (succE (.bvar 0))
def recur (F : Family) := call (under F) [] (.bvar 1) (.bvar 0)

structure Equations (theory : Theory) (U : Nat) (safety : DefinitionSafety)
    (Γ : List LocalDecl) (F : Family) (args : List Expr) : Prop where
  zero : Derives theory U safety (scope F Γ) ((atZero F).appN (args.map triple)) (.bvar 2) (triple F.elem)
  succ : Derives theory U safety (scope F Γ) ((atSucc F).appN (args.map triple))
    ((recur F).appN (args.map triple)) (triple F.elem)

structure WithLast (theory : Theory) (U : Nat) (safety : DefinitionSafety)
    (Γ : List LocalDecl) (F : Family) (D : Expr) : Prop where
  zero : Derives theory U safety (.cdecl (triple D) :: scope F Γ)
    (.app (atZero F).lift (.bvar 0)) (.bvar 3) (triple F.elem).lift
  succ : Derives theory U safety (.cdecl (triple D) :: scope F Γ)
    (.app (atSucc F).lift (.bvar 0)) (.app (recur F).lift (.bvar 0)) (triple F.elem).lift

variable {F : Family} {args : List Expr} {D x xs i arg left right : Expr}

@[simp] theorem cancel (e value : Expr) : e.lift.inst value = e :=
  Expr.inst_lift_self e value 0

@[simp] theorem app_subst (f a v : Expr) :
    (Expr.app f a).inst v = .app (f.inst v) (a.inst v) := rfl

@[simp] theorem var_zero (v : Expr) : (Expr.bvar 0).inst v = v := by
  rw [Expr.inst_bvar_self,Expr.liftN_zero]

/-- Supply the same trailing operand on both sides. A proof that uses
a different default at a smaller index does not have this form. -/
theorem WithLast.apply (closed : EnvClosed theory.visible theory.equations)
    (verified : WithLast theory U safety Γ F D) (given : J Γ arg arg D) :
    Equations theory U safety Γ F [arg] := by
  have raised : J (scope F Γ) (triple arg) (triple arg) (triple D) :=
    ((given.weak closed (.cdecl F.elem)).weak closed (.cdecl F.sequence.lift)).weak closed (.cdecl natE)
  have z := Derives.inst_cdecl closed verified.zero raised
  have s := Derives.inst_cdecl closed verified.succ raised
  constructor
  · simpa only [Expr.appN,List.map_cons,List.map_nil,app_subst,cancel,var_zero,
        Expr.inst_bvar_succ] using z
  · simpa only [Expr.appN,List.map_cons,List.map_nil,app_subst,cancel,var_zero] using s

def supply (x xs i : Expr) (e : Expr) := ((e.inst i.lift.lift).inst xs.lift).inst x

theorem supply_open (closed : EnvClosed theory.visible theory.equations)
    (hx : J Γ x x F.elem) (hxs : J Γ xs xs F.sequence) (hi : J Γ i i natE)
    (openLaw : J (scope F Γ) left right (triple F.elem)) :
    J Γ (supply x xs i left) (supply x xs i right) F.elem := by
  have stepI := Derives.inst_cdecl closed openLaw
    ((hi.weak closed (.cdecl F.elem)).weak closed (.cdecl F.sequence.lift))
  rw [triple,cancel] at stepI
  have stepXs := Derives.inst_cdecl closed stepI (hxs.weak closed (.cdecl F.elem))
  rw [cancel] at stepXs
  have stepX := Derives.inst_cdecl closed stepXs hx
  rw [cancel] at stepX
  exact stepX

@[simp] theorem supply_triple (e : Expr) : supply x xs i (triple e) = e := by
  simp only [supply,triple,cancel]

@[simp] theorem supply_app (f a : Expr) :
    supply x xs i (.app f a) = .app (supply x xs i f) (supply x xs i a) := rfl

@[simp] theorem supply_more (fn : Expr) (as : List Expr) :
    supply x xs i (fn.appN (as.map triple)) = (supply x xs i fn).appN as := by
  have eq := Expr.appN_hom (supply x xs i) (fun _ _ => rfl) fn (as.map triple)
  simpa [List.map_map,Function.comp_def] using eq

@[simp] theorem supply_x : supply x xs i (.bvar 2) = x := by
  simp only [supply,Expr.inst_bvar_succ,var_zero]

@[simp] theorem supply_xs : supply x xs i (.bvar 1) = xs := by
  simp only [supply,Expr.inst_bvar_succ,var_zero,cancel]

@[simp] theorem supply_i : supply x xs i (.bvar 0) = i := by
  simp only [supply,var_zero,cancel]

@[simp] theorem supply_const (c : _root_.Lean.Name) (us : List Lean4Lean.VLevel) :
    supply x xs i (.const c us) = .const c us := rfl

theorem first (closed : EnvClosed theory.visible theory.equations)
    (law : Equations theory U safety Γ F args)
    (hx : J Γ x x F.elem) (hxs : J Γ xs xs F.sequence) (zero : J Γ zeroE zeroE natE) :
    J Γ (call F args (node F x xs) zeroE) x F.elem := by
  have ground := supply_open closed hx hxs zero law.zero
  rw [supply_more] at ground
  simpa only [atZero,row,call,node,under,Expr.appN,zeroE,supply_app,
    supply_triple,supply_x,supply_xs,supply_const] using ground

theorem next (closed : EnvClosed theory.visible theory.equations)
    (law : Equations theory U safety Γ F args)
    (hx : J Γ x x F.elem) (hxs : J Γ xs xs F.sequence) (hi : J Γ i i natE) :
    J Γ (call F args (node F x xs) (succE i)) (call F args xs i) F.elem := by
  have ground := supply_open closed hx hxs hi law.succ
  rw [supply_more,supply_more] at ground
  simpa only [atSucc,row,recur,call,node,under,Expr.appN,succE,succC,supply_app,
    supply_triple,supply_x,supply_xs,supply_i,supply_const] using ground

/-- Result independent of this argument, with all earlier variables
shifted to their new positions in the body. -/
def arrow (A B : Expr) := Expr.forallE A B.lift

variable {B a b f g ys : Expr}

theorem apply_arrow (op : J Γ f g (arrow D B)) (argEq : J Γ a b D) :
    J Γ (.app f a) (.app g b) B := by
  have raw := Derives.appDF op argEq
  rwa [cancel] at raw

/-- The suffix can itself be dependent and contain intervening changes
of type. It only has to be the same at each visited node. -/
theorem call_congr
    (op : J Γ F.get F.get (arrow F.sequence (arrow natE B)))
    (more : ApplicationSpine (J Γ) B args args F.elem)
    (changed : J Γ xs ys F.sequence) (index : J Γ a b natE) :
    J Γ (call F args xs a) (call F args ys b) F.elem :=
  (apply_arrow (apply_arrow op changed) index).spine more

variable {S : Type*} {view : View S Expr} {denote : S → Expr} {s : S}

/-- Each observation made by the evaluator comes with the constructor
equation and types of the selected fields. No equation is needed at a
point where the observer declines. -/
def Observed (R : Expr → Expr → Expr → Prop) (F : Family) (view : View S Expr)
    (denote : S → Expr) : Prop :=
  ∀ {s x t}, view s = some (x,t) →
    R (denote s) (node F x (denote t)) F.sequence ∧
    R x x F.elem ∧ R (denote t) (denote t) F.sequence

/-- Each inspected successor uses the recursive equation once. The
final zero uses the first equation. There is no induction on the stored
value and the tail may still be unknown at the end. -/
theorem lookup (setting : LiteralFunctions.Basis theory U safety Γ)
    (law : Equations theory U safety Γ F args)
    (op : J Γ F.get F.get (arrow F.sequence (arrow natE B)))
    (more : ApplicationSpine (J Γ) B args args F.elem)
    (heads : Observed (J Γ) F view denote) {n : Nat}
    (number : J Γ i (litE n) natE) (found : ConstructorPrefix.read view n s = some x) :
    J Γ (call F args (denote s) i) x F.elem := by
  induction n generalizing s i with
  | zero =>
    cases seen : view s with
    | none => simp [ConstructorPrefix.read,seen] at found
    | some pair =>
      obtain ⟨y,t⟩ := pair
      simp only [ConstructorPrefix.read,seen,Option.map_some,Option.some.injEq] at found
      subst y
      obtain ⟨expose,hx,ht⟩ := heads seen
      have atZ : J Γ i zeroE natE := .trans number (setting.constructor 0)
      exact .trans (call_congr op more expose atZ) (first setting.closed law hx ht setting.zero)
  | succ n ih =>
    cases seen : view s with
    | none => simp [ConstructorPrefix.read,seen] at found
    | some pair =>
      obtain ⟨y,t⟩ := pair
      simp only [ConstructorPrefix.read,seen,Option.bind_some] at found
      obtain ⟨expose,hy,ht⟩ := heads seen
      have atS : J Γ i (succE (litE n)) natE :=
        .trans number (setting.constructor (n+1))
      have index := setting.numeral n
      exact .trans (call_congr op more expose atS)
        (.trans (next setting.closed law hy ht index) (ih index found))

/-- The same result is licensed after any number of earlier queries
on the same cursor. The cursor must still describe the current view. -/
theorem cached (setting : LiteralFunctions.Basis theory U safety Γ)
    (law : Equations theory U safety Γ F args)
    (op : J Γ F.get F.get (arrow F.sequence (arrow natE B)))
    (more : ApplicationSpine (J Γ) B args args F.elem)
    (heads : Observed (J Γ) F view denote) {n : Nat} {p : Cursor S Expr}
    (stored : Chain view s p.items p.tail) (number : J Γ i (litE n) natE)
    (found : (extend view (n+1) p).items[n]? = some x) :
    J Γ (call F args (denote s) i) x F.elem :=
  lookup setting law op more heads number ((exact_answer stored n).symm.trans found)

/-- An unforced default. No rule need say that the default is returned
at a missing index. Only the two positive cases are used. -/
theorem cached_with_last (setting : LiteralFunctions.Basis theory U safety Γ)
    (law : WithLast theory U safety Γ F D)
    (op : J Γ F.get F.get (arrow F.sequence (arrow natE (arrow D F.elem))))
    (given : J Γ arg arg D)
    (heads : Observed (J Γ) F view denote) {n : Nat} {p : Cursor S Expr}
    (stored : Chain view s p.items p.tail) (number : J Γ i (litE n) natE)
    (found : (extend view (n+1) p).items[n]? = some x) :
    J Γ (call F [arg] (denote s) i) x F.elem := by
  have more : ApplicationSpine (J Γ) (arrow D F.elem) [arg] [arg] F.elem := by
    refine .arg given ?_
    rw [cancel]
    exact .nil
  exact cached setting (law.apply setting.closed given) op more heads stored number found

/-- A delayed representation can share its constructor spine across
calls with different local environments. The interpretation of the
selected syntax belongs to this caller. -/
theorem cached_syntax {Code Raw : Type*} {syntaxView : View Code Raw}
    {env : Code → S} {field : Raw → Expr}
    (carries : Carries syntaxView view env field)
    (setting : LiteralFunctions.Basis theory U safety Γ)
    (law : Equations theory U safety Γ F args)
    (op : J Γ F.get F.get (arrow F.sequence (arrow natE B)))
    (more : ApplicationSpine (J Γ) B args args F.elem)
    (heads : Observed (J Γ) F view denote) {n : Nat} {p : Cursor Code Raw} {root : Code} {item : Raw}
    (stored : Chain syntaxView root p.items p.tail) (number : J Γ i (litE n) natE)
    (found : (extend syntaxView (n+1) p).items[n]? = some item) :
    J Γ (call F args (denote (env root)) i) (field item) F.elem :=
  lookup setting law op more heads number (read_map carries ((exact_answer stored n).symm.trans found))

/-- If the indexed field is a function, keep its remaining telescope
and instantiate its dependent arguments in the caller's context. -/
theorem applied {us vs : List Expr} {T : Expr}
    (setting : LiteralFunctions.Basis theory U safety Γ)
    (law : Equations theory U safety Γ F args)
    (op : J Γ F.get F.get (arrow F.sequence (arrow natE B)))
    (more : ApplicationSpine (J Γ) B args args F.elem)
    (heads : Observed (J Γ) F view denote) {n : Nat} {p : Cursor S Expr}
    (stored : Chain view s p.items p.tail) (number : J Γ i (litE n) natE)
    (found : (extend view (n+1) p).items[n]? = some x)
    (rest : ApplicationSpine (J Γ) F.elem us vs T) :
    J Γ ((call F args (denote s) i).appN us) (x.appN vs) T :=
  (cached setting law op more heads stored number found).spine rest

/-- Erase the permissions only after the application has been
constructed using the authorized equations of the selected theory. -/
theorem typed (setting : LiteralFunctions.Basis theory U safety Γ)
    (law : Equations theory U safety Γ F args)
    (op : J Γ F.get F.get (arrow F.sequence (arrow natE B)))
    (more : ApplicationSpine (J Γ) B args args F.elem)
    (heads : Observed (J Γ) F view denote) {n : Nat} {p : Cursor S Expr}
    (stored : Chain view s p.items p.tail) (number : J Γ i (litE n) natE)
    (found : (extend view (n+1) p).items[n]? = some x) :
    TypedDefEq true theory.guard theory.visible theory.equations U safety Γ
      (call F args (denote s) i) x F.elem :=
  (cached setting law op more heads stored number found).forget (fun _ => setting.closed)

end Mettapedia.Languages.Lean.Spec.ConstructorLookup
