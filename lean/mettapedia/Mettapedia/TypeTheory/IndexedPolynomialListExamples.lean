module

public import Mettapedia.TypeTheory.IndexedPolynomialListExpansion
public import Mettapedia.CategoryTheory.BekicControls
meta import Lean.Elab.Command

/-!
# List nesting at constant, alternating and varying indices

The first two comparisons use the recursors Lean generates for actual
nested declarations, including their auxiliary list motives. In the last
example the scope of a lambda changes from n to n+1 while a list of
arguments stays at n. The same container construction gives a family
where the direct nested declaration is rejected.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.IndexedPolynomial.ListExpansion.Examples

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open scoped _root_.CategoryTheory.Prod

section Branching

variable {K : Type} (child : K → K)

def branching : IndexedPolynomial Unit (fun _ => K) where
  Shape _ _ := Unit
  Position _ := Unit
  next {_ i} _ _ := child i

abbrev children : Fields (branching child) := fun _ _ _ _ => true

noncomputable section

abbrev Trees := nested (branching child) (children child)

def layer {X : Family Unit (fun _ => K)} (i : K) (xs : List (X () (child i))) :
    (Trees child).obj X () i := ⟨(),fun _ => xs⟩

theorem layer_map {X Y : Family Unit (fun _ => K)} (f : X ⟶ Y)
    (i : K) (xs : List (X () (child i))) :
    (Trees child).map f () i (layer child (X := X) i xs) =
    layer child (X := Y) i (xs.map (f () (child i))) := by
  change (F (branching child) (children child)).map (f ×ₘ
    (Mettapedia.CategoryTheory.Bekic.helper _ (listAlgebra (branching child) (children child))
      (listInitial (branching child) (children child))).map f) () i (layer child (X := X) i xs) = _
  rw [helper_map]
  rfl

variable (T : K → Type) (node : ∀ i, List (T (child i)) → T i)

def presented : Endofunctor.Algebra (Trees child) where
  a := fun _ => T
  str := fun _ _ => ↾(fun z => node _ (z.2 ()))

/-- The familiar fold equation implies the full universal property for
this polynomial, including the helper family. -/
def initialOfFolds
    (unique : ∀ (Y : K → Type) (act : ∀ i, List (Y (child i)) → Y i),
      ∃! f : ∀ i, T i → Y i, ∀ i xs, f i (node i xs) = act i (xs.map (f (child i)))) :
    IsInitial (presented child T node) := by
  have solves (B : Endofunctor.Algebra (Trees child)) :=
    unique (B.a ()) (fun i xs => B.str () i (layer child (X := B.a) i xs))
  refine IsInitial.ofUniqueHom (fun B => {
    f := fun _ i => ↾((solves B).choose i)
    h := ?_ }) ?_
  · funext b i
    cases b
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨⟨⟩,k⟩ := z
    let f : (presented child T node).a ⟶ B.a := fun _ i => ↾((solves B).choose i)
    have h := layer_map child f i (k ())
    exact (congrArg (fun u => B.str () i u) h).trans ((solves B).choose_spec.1 i (k ())).symm
  · intro B f
    have same : (fun i => (f.f () i : T i → B.a () i)) = (solves B).choose := by
      apply (solves B).choose_spec.2
      intro i xs
      have h := congrArg (fun m => m () i (layer child (X := (presented child T node).a) i xs)) f.h
      exact h.symm.trans (congrArg (fun u => B.str () i u) (layer_map child f.f i xs))
    apply Endofunctor.Algebra.ext
    funext b i
    cases b
    apply ConcreteCategory.hom_ext
    intro x
    exact congrFun (congrFun same i) x

end

end Branching

inductive Rose where
  | node (xs : List Rose)

namespace Rose

noncomputable section

def fold {Y : Type} (act : List Y → Y) : Rose → Y :=
  Rose.rec (motive_1 := fun _ => Y) (motive_2 := fun _ => List Y)
    (fun _ ys => act ys) [] (fun _ _ y ys => y :: ys)

def foldChildren {Y : Type} (act : List Y → Y) : List Rose → List Y :=
  Rose.rec_1 (motive_1 := fun _ => Y) (motive_2 := fun _ => List Y)
    (fun _ ys => act ys) [] (fun _ _ y ys => y :: ys)

theorem children_map {Y : Type} (act : List Y → Y) (xs : List Rose) :
    foldChildren act xs = xs.map (fold act) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons (fold act x)) ih

theorem fold_node {Y : Type} (act : List Y → Y) (xs : List Rose) :
    fold act (.node xs) = act (xs.map (fold act)) :=
  congrArg act (children_map act xs)

theorem fold_unique {Y : Type} (act : List Y → Y) (f : Rose → Y)
    (law : ∀ xs, f (.node xs) = act (xs.map f)) (x : Rose) : f x = fold act x :=
  Rose.rec (motive_1 := fun t => f t = fold act t)
    (motive_2 := fun xs => xs.map f = foldChildren act xs)
    (fun xs ih => (law xs).trans (congrArg act ih))
    rfl (fun _ _ h t => congrArg₂ List.cons h t) x

def algebra := presented (id : Unit → Unit) (fun _ => Rose) (fun _ => Rose.node)

def initial : IsInitial algebra :=
  initialOfFolds id (fun _ : Unit => Rose) (fun _ => Rose.node) (by
    intro Y act
    refine ⟨fun _ => fold (act ()), fun _ => fold_node _, ?_⟩
    intro f h
    funext i x
    exact fold_unique (act ()) (f ()) (h ()) x)

/-- A constructor-preserving isomorphism between the actual Lean nested
declaration and the public part of the computed mutual polynomial. -/
def comparison : algebra ≅ nestedAlgebra (branching id) (children (id : Unit → Unit)) :=
  initial.uniqueUpToIso (initialNested _ _)

end

end Rose


mutual
  inductive EvenT where
    | node (xs : List OddT)
  inductive OddT where
    | node (xs : List EvenT)
end

namespace Alternating

def T : Bool → Type
  | false => EvenT
  | true => OddT

def node : ∀ i, List (T (!i)) → T i
  | false => EvenT.node
  | true => OddT.node

noncomputable section

variable {Y : Bool → Type} (act : ∀ i, List (Y (!i)) → Y i)

def fold : ∀ i, T i → Y i
  | false => EvenT.rec (motive_1 := fun _ => Y false) (motive_2 := fun _ => Y true)
      (motive_3 := fun _ => List (Y true)) (motive_4 := fun _ => List (Y false))
      (fun _ => act false) (fun _ => act true) []
      (fun _ _ y ys => y :: ys) [] (fun _ _ y ys => y :: ys)
  | true => OddT.rec (motive_1 := fun _ => Y false) (motive_2 := fun _ => Y true)
      (motive_3 := fun _ => List (Y true)) (motive_4 := fun _ => List (Y false))
      (fun _ => act false) (fun _ => act true) []
      (fun _ _ y ys => y :: ys) [] (fun _ _ y ys => y :: ys)

def foldChildren : ∀ i, List (T i) → List (Y i)
  | true => EvenT.rec_1 (motive_1 := fun _ => Y false) (motive_2 := fun _ => Y true)
      (motive_3 := fun _ => List (Y true)) (motive_4 := fun _ => List (Y false))
      (fun _ => act false) (fun _ => act true) []
      (fun _ _ y ys => y :: ys) [] (fun _ _ y ys => y :: ys)
  | false => EvenT.rec_2 (motive_1 := fun _ => Y false) (motive_2 := fun _ => Y true)
      (motive_3 := fun _ => List (Y true)) (motive_4 := fun _ => List (Y false))
      (fun _ => act false) (fun _ => act true) []
      (fun _ _ y ys => y :: ys) [] (fun _ _ y ys => y :: ys)

theorem children_map (i : Bool) (xs : List (T i)) :
    foldChildren act i xs = xs.map (fold act i) := by
  induction xs with
  | nil => cases i <;> rfl
  | cons x xs ih => cases i <;> exact congrArg (List.cons (fold act _ x)) ih

theorem fold_node (i : Bool) (xs : List (T (!i))) :
    fold act i (node i xs) = act i (xs.map (fold act (!i))) := by
  rw [← children_map]
  cases i <;> rfl

theorem fold_unique (f : ∀ i, T i → Y i)
    (law : ∀ i xs, f i (node i xs) = act i (xs.map (f (!i)))) :
    f = fold act := by
  have branch (i : Bool) (xs : List (T (!i))) (ih : xs.map (f (!i)) = foldChildren act (!i) xs) :
      f i (node i xs) = fold act i (node i xs) := by
    rw [law,fold_node,ih,children_map]
  funext i
  cases i
  · exact funext (EvenT.rec
      (motive_1 := fun t => f false t = fold act false t)
      (motive_2 := fun t => f true t = fold act true t)
      (motive_3 := fun xs => xs.map (f true) = foldChildren act true xs)
      (motive_4 := fun xs => xs.map (f false) = foldChildren act false xs)
      (branch false) (branch true) rfl (fun _ _ h t => congrArg₂ List.cons h t)
      rfl (fun _ _ h t => congrArg₂ List.cons h t))
  · exact funext (OddT.rec
      (motive_1 := fun t => f false t = fold act false t)
      (motive_2 := fun t => f true t = fold act true t)
      (motive_3 := fun xs => xs.map (f true) = foldChildren act true xs)
      (motive_4 := fun xs => xs.map (f false) = foldChildren act false xs)
      (branch false) (branch true) rfl (fun _ _ h t => congrArg₂ List.cons h t)
      rfl (fun _ _ h t => congrArg₂ List.cons h t))

def algebra := presented Bool.not T node

def initial : IsInitial algebra :=
  initialOfFolds Bool.not T node (fun _ a => ⟨fold a,fold_node a,fold_unique a⟩)

def comparison : algebra ≅ nestedAlgebra (branching Bool.not) (children Bool.not) :=
  initial.uniqueUpToIso (initialNested _ _)

end

end Alternating

namespace Scoped

-- Isolate the negative test so that its rejected type cannot be imported.
local elab "check_in_isolation " d:command : command =>
  Lean.withoutModifyingEnv (Lean.Elab.Command.elabCommand d)

/-- error: (kernel) invalid nested inductive datatype 'List', nested inductive datatypes parameters cannot contain local variables. -/
#guard_msgs in
check_in_isolation inductive Direct : Nat → Type where
  | var {n : Nat} : Fin n → Direct n
  | lam {n : Nat} : Direct (n + 1) → Direct n
  | app {n : Nat} : List (Direct n) → Direct n

inductive Constructor (n : Nat) where
  | var (i : Fin n)
  | lam
  | app

/-- One direct child under a lambda, one list-valued field at an
application, and no children at a variable. -/
def signature : IndexedPolynomial Unit (fun _ => Nat) where
  Shape _ n := Constructor n
  Position
    | .var _ => Empty
    | .lam | .app => Unit
  next {_ n}
    | .var _, p => nomatch p
    | .lam, _ => n+1
    | .app, _ => n

def arguments : Fields signature
  | _,_,.var _,p => nomatch p
  | _,_,.lam,_ => false
  | _,_,.app,_ => true

abbrev Tm (n : Nat) := Public signature arguments () n

def var {n : Nat} (i : Fin n) : Tm n :=
  .roll (.var i) (fun p => nomatch (p : Empty))

def lam {n : Nat} (body : Tm (n+1)) : Tm n := .roll .lam (fun _ => body)

def app {n : Nat} (xs : List (Tm n)) : Tm n :=
  .roll .app (fun _ => encodeList signature arguments xs)

/-- Application readback stops at the child terms. -/
def children? {n : Nat} (t : Tm n) : Option (List (Tm n)) :=
  match t with
  | .roll .app k => some (decodeList signature arguments (b := ()) (i := n) (k ()))
  | _ => none

@[simp] theorem children_app {n : Nat} (xs : List (Tm n)) : children? (app xs) = some xs :=
  congrArg some (decode_encode signature arguments xs)

theorem app_injective {n : Nat} : Function.Injective (@app n) :=
  fun xs ys h => Option.some.inj ((children_app xs).symm.trans
    ((congrArg children? h).trans (children_app ys)))

/-- Returned child lists remain ordered even at a changing scope. -/
theorem order_visible : app [var (0 : Fin 2),var 1] ≠ app [var 1,var 0] := by
  intro same
  have head := (List.cons.inj (app_injective same)).1
  have bad := congrArg (fun t : Tm 2 => (Fix.out _ t).1) head
  exact (by decide : (0 : Fin 2) ≠ 1) (Constructor.var.inj bad)

/-- The layer remembers the two lambda-bound variables, including
the order and repetition of their occurrences under the application. -/
def exampleTerm : Tm 0 :=
  lam (lam (app [var 1,var 0,var 1]))

theorem distinct_scopes : ¬ Nonempty (Fin 0) ∧ Nonempty (Fin 1) :=
  ⟨fun ⟨i⟩ => Fin.elim0 i,⟨0⟩⟩

noncomputable def initial :
    IsInitial (nestedAlgebra signature arguments) :=
  initialNested signature arguments

end Scoped

end Mettapedia.TypeTheory.IndexedPolynomial.ListExpansion.Examples
