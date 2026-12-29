module

public import Mettapedia.Languages.Lean.Spec.NatShapeLattice
public import Mathlib.Data.List.Forall2

/-!
# Finite graphs that return an argument

A declaration may have a dependent result type and reduce to a selected
argument on a restricted set of calls. On a given typed call one can
build a graph that returns the supplied value and cannot exceed its
selected input on any other call. In particular this does not type an
unconditional projection at a type whose result depends on other inputs.

The construction uses a singleton at each argument, choosing a common
finite rank locally. The graph at an earlier stage is transported across
the rank change by both order inequalities. This works for telescopes
of arbitrary finite length.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ProjectionShapes

open NatShapeLattice
open Lean4Lean (VLevel)
open _root_.Lean (Name)

abbrev Constant := TShape → Name → List VLevel → Prop

def Lower (C : Constant) : Prop :=
  ∀ ⦃m n c ls⦄, m ≤ n → C n c ls → C m c ls

def Directed (C : Constant) : Prop :=
  ∀ ⦃m n c ls⦄, C m c ls → C n c ls →
    ∃ h : m.Compat n, TShape.join m n h ≤ TShape.bot ∨ C (TShape.join m n h) c ls

variable {C D : Constant} {ρ : Valuation} {m n t : TShape}
  {a x f g : TShape} {A B e : Expr}

/-- A clause only depends on the interpretation of constants that it
actually mentions. -/
theorem restrict {c : Name}
    (agree : ∀ ⦃x k us⦄, k ≠ c → C x k us → D x k us)
    (miss : e.mentions [c] = false) (seen : LE_InterpWith C ρ m e) :
    LE_InterpWith D ρ m e := by
  induction seen with
  | bot h => exact .bot h
  | bvar h => exact .bvar h
  | sort h => exact .sort h
  | const h =>
    simp [Expr.mentions] at miss
    exact .const (agree (fun eq => by rw [eq,nameEqB_iff.mpr rfl] at miss; contradiction) h)
  | app _ _ le ih₁ ih₂ =>
    simp only [Expr.mentions,Bool.or_eq_false_iff] at miss
    exact .app (ih₁ miss.1) (ih₂ miss.2) le
  | lam _ dom _ le ih body =>
    simp only [Expr.mentions,Bool.or_eq_false_iff] at miss
    exact .lam (ih miss.1) dom (fun y hy => body y hy miss.2) le
  | forallE _ _ dom _ le ih ih' body =>
    simp only [Expr.mentions,Bool.or_eq_false_iff] at miss
    exact .forallE (ih miss.1) (ih' miss.1) dom (fun y hy => body y hy miss.2) le

def feed (f : TShape) (xs : List TShape) := xs.foldl TShape.app f

@[simp] theorem feed_nil (f : TShape) : feed f [] = f := rfl
@[simp] theorem feed_cons (f x : TShape) (xs : List TShape) :
    feed f (x :: xs) = feed (TShape.app f x) xs := rfl

theorem feed_mono (le : f ≤ g) (xs : List TShape) : feed f xs ≤ feed g xs := by
  induction xs generalizing f g with
  | nil => exact le
  | cons x _ ih => exact ih (TShape.app_mono le (TShape.le_refl x))

@[simp] theorem feed_bot (xs : List TShape) : feed TShape.bot xs = TShape.bot := by
  induction xs <;> simp [TShape.app_bot_l, *]

theorem feed_join (hc : f.Compat g) (xs : List TShape)
    (hf : feed f xs ≤ t) (hg : feed g xs ≤ t) :
    feed (TShape.join f g hc) xs ≤ t := by
  induction xs generalizing f g with
  | nil => exact TShape.join_lub hc hf hg
  | cons x xs ih =>
    exact TShape.le_trans (feed_mono (TShape.app_join_le (a := x) hc) xs)
      (ih (TShape.app_compat hc) hf hg)

variable {arity : Nat} {slot : Fin arity}

/-- An upper bound, not a reduction rule for all argument lists. -/
def Returns (slot : Fin arity) (f : TShape) : Prop :=
  ∀ xs : List TShape, ∀ h : xs.length = arity, feed f xs ≤ xs[slot.val]'(h.symm ▸ slot.isLt)

theorem Returns.lower (bound : Returns slot f) (le : g ≤ f) : Returns slot g :=
  fun xs h => TShape.le_trans (feed_mono le xs) (bound xs h)

theorem Returns.bottom (slot : Fin arity) : Returns slot TShape.bot := by
  intro xs h
  rw [feed_bot]
  exact TShape.bot_le _

theorem Returns.compat (hf : Returns slot f) (hg : Returns slot g)
    (piA : TShape.IsPiAt arity a) (piB : TShape.IsPiAt arity t)
    (ft : f.HasType a) (gt : g.HasType t) : f.Compat g :=
  TShape.compat_of_isPiAt piA piB ft gt fun xs h =>
    (TShape.compat_refl _).mono (hf xs h) (hg xs h)

theorem Returns.join (hf : Returns slot f) (hg : Returns slot g) (hc : f.Compat g) :
    Returns slot (TShape.join f g hc) :=
  fun xs h => feed_join hc xs (hf xs h) (hg xs h)

/-- The input shape and result witness may have unrelated native ranks. -/
theorem curry (lower : Lower C)
    (domain : LE_InterpWith C ρ a A) (arg : x.HasType a)
    (body : LE_InterpWith C (ρ.push x) t B) (typed : f.HasType t) :
    ∃ F U, LE_InterpWith C ρ U (.forallE A B) ∧ F.HasType U ∧
      f ≤ TShape.app F x ∧
      ∀ y, TShape.app F y ≤ TShape.bot ∨ (x ≤ y ∧ TShape.app F y ≤ f) := by
  let k := max (max a.1 x.1) (max f.1 t.1)
  have ha : a.1 ≤ k := by unfold k; omega
  have hx : x.1 ≤ k := by unfold k; omega
  have hf : f.1 ≤ k := by unfold k; omega
  have ht : t.1 ≤ k := by unfold k; omega
  let ak := a.2.lift k ha
  let xk := x.2.lift k hx
  let fk := f.2.lift k hf
  let tk := t.2.lift k ht
  have ax : xk.HasType ak := (TShape.HasType.def hx ha).mp arg
  have ft : fk.HasType tk := (TShape.HasType.def hf ht).mp typed
  have up : x ≤ xk.T := (TShape.lift_eqv hx).1
  have down : xk.T ≤ x := (TShape.lift_eqv hx).2
  have d : LE_InterpWith C ρ ak.T A :=
    domain.mono lower (TShape.lift_eqv ha).2
  have cod : LE_InterpWith C (ρ.push xk.T) tk.T B :=
    (body.mono lower (TShape.lift_eqv ht).2).mono_l ((Valuation.LE.refl ρ).push up)
  let F := (WShape.lam' (WShapeFun.single xk fk)).T
  refine ⟨F,_,LE_InterpWith.forallE_single d ax cod,
    TShape.HasType.T_iff.mpr (WShape.HasType.lam'_single ax ft),?_,?_⟩
  · have middle : fk.T ≤ TShape.app F xk.T := TShape.le_app_lam'_single
    exact TShape.le_trans (TShape.lift_eqv hf).1
      (TShape.le_trans middle (TShape.app_mono (TShape.le_refl _) down))
  · intro y
    have guard := TShape.app_lam'_single_le (x := xk) (v := fk) y
    by_cases ok : xk.T ≤ y
    · exact Or.inr ⟨TShape.le_trans up ok,TShape.le_trans (guard.1 ok) (TShape.lift_eqv hf).2⟩
    · exact Or.inl (guard.2 ok)

/-- A typed point on a dependent telescope. Each domain sees only
the earlier argument values. -/
inductive Point (C : Constant) : Valuation → Expr → List TShape → TShape → Prop where
  | answer {ρ : Valuation} {a x : TShape} {A : Expr} :
      LE_InterpWith C ρ a A → TShape.HasType x a → Point C ρ A [] x
  | arg {ρ : Valuation} {a x : TShape} {A B : Expr} {xs : List TShape} {v : TShape} :
      LE_InterpWith C ρ a A → TShape.HasType x a → Point C (ρ.push x) B xs v →
      Point C ρ (.forallE A B) (x :: xs) v

variable {xs : List TShape} {v : TShape}

/-- Construct a packet of composable singleton graphs. It tests all
the inputs and only supplies information on refinements of this point. -/
theorem Point.realize (lower : Lower C) (point : Point C ρ A xs v) :
    ∃ F U, LE_InterpWith C ρ U A ∧ F.HasType U ∧ v ≤ feed F xs ∧
      ∀ ys, ys.length = xs.length → feed F ys ≤ TShape.bot ∨
        (List.Forall₂ (· ≤ ·) xs ys ∧ feed F ys ≤ v) := by
  induction point with
  | @answer ρ a x A obs typed =>
    refine ⟨x,a,obs,typed,TShape.le_refl _,?_⟩
    rintro (_|⟨_,_⟩) eq
    · exact Or.inr ⟨.nil,TShape.le_refl _⟩
    · contradiction
  | @arg ρ a x A B xs v obs typed _ ih =>
    obtain ⟨f,t,body,ok,seen,relevant⟩ := ih
    obtain ⟨F,U,typeF,typedF,covers,bound⟩ := curry lower obs typed body ok
    refine ⟨F,U,typeF,typedF,TShape.le_trans seen (feed_mono covers xs),?_⟩
    rintro (_|⟨y,ys⟩) length
    · contradiction
    rw [feed_cons]
    rcases bound y with exhausted|⟨le,small⟩
    · exact Or.inl (by simpa only [feed_bot] using feed_mono exhausted ys)
    · rcases relevant ys (Nat.succ.inj length) with empty|⟨args,little⟩
      · exact Or.inl (TShape.le_trans (feed_mono small ys) empty)
      · exact Or.inr ⟨.cons le args,TShape.le_trans (feed_mono small ys) little⟩

/-- A clause bound can be justified by a larger well-typed observation. -/
def Graph (C : Constant) (A : Expr) (slot : Fin arity) (m : TShape) : Prop :=
  ∃ f t, m ≤ f ∧ f.HasType t ∧ LE_InterpWith C Valuation.nil t A ∧ Returns slot f

theorem Point.select (lower : Lower C) (point : Point C Valuation.nil A xs v)
    (len : xs.length = arity) (selected : v ≤ xs[slot.val]'(len.symm ▸ slot.isLt)) :
    ∃ f, Graph C A slot f ∧ v ≤ feed f xs := by
  obtain ⟨f,t,domain,typed,observed,upper⟩ := point.realize lower
  refine ⟨f,⟨f,t,TShape.le_refl _,typed,domain,?_⟩,observed⟩
  intro ys size
  rcases upper ys (size.trans len.symm) with no|⟨args,small⟩
  · exact TShape.le_trans no (TShape.bot_le _)
  · exact TShape.le_trans small (TShape.le_trans selected
      (args.get (i := slot.val) (by omega) (by omega)))

theorem Graph.lower (h : Graph C A slot m) (le : n ≤ m) : Graph C A slot n := by
  obtain ⟨f,t,small,rest⟩ := h
  exact ⟨f,t,TShape.le_trans le small,rest⟩

theorem Graph.bound (h : Graph C A slot m) : Returns slot m := by
  obtain ⟨f,t,small,_,_,bound⟩ := h
  exact bound.lower small

theorem Graph.directed (lower : Lower C) (directed : Directed C)
    (rank : ∀ t, LE_InterpWith C Valuation.nil t A → TShape.IsPiAt arity t)
    (left : Graph C A slot m) (right : Graph C A slot n) :
    ∃ h : m.Compat n, Graph C A slot (TShape.join m n h) := by
  obtain ⟨f,a,le,tf,obsF,rf⟩ := left
  obtain ⟨g,b,ge,tg,obsG,rg⟩ := right
  have hc := rf.compat rg (rank _ obsF) (rank _ obsG) tf tg
  obtain ⟨dom,typeObs⟩ := LE_InterpWith.compat_join lower directed
    (Valuation.LE.refl _) obsF obsG
  exact ⟨hc.mono le ge,_,_,TShape.join_lub _
      (TShape.le_trans le (TShape.join_le_l hc)) (TShape.le_trans ge (TShape.join_le_r hc)),
    TShape.HasType.join hc dom tf tg,typeObs,rf.join rg hc⟩

theorem app_inv {F X : Expr} (seen : LE_InterpWith C ρ m (.app F X)) :
    ∃ g x, LE_InterpWith C ρ g F ∧ LE_InterpWith C ρ x X ∧ m ≤ TShape.app g x := by
  cases seen with
  | bot low =>
    exact ⟨TShape.bot,TShape.bot,.bot (TShape.le_refl _),.bot (TShape.le_refl _),
      TShape.le_trans low (TShape.bot_le _)⟩
  | app funObs argObs le => exact ⟨_,_,funObs,argObs,le⟩

theorem spine_inv {F : Expr} {args : List Expr} (seen : LE_InterpWith C ρ m (F.appN args)) :
    ∃ g xs, LE_InterpWith C ρ g F ∧ List.Forall₂ (LE_InterpWith C ρ) xs args ∧ m ≤ feed g xs := by
  induction args generalizing F with
  | nil => exact ⟨_,[],seen,.nil,TShape.le_refl _⟩
  | cons a rest ih =>
    obtain ⟨h,ys,app,argObs,le⟩ := ih (F := .app F a) seen
    obtain ⟨g,x,funObs,arg,upper⟩ := app_inv app
    exact ⟨g,x :: ys,funObs,.cons arg argObs,TShape.le_trans le (feed_mono upper ys)⟩

theorem spine (lower : Lower C) {F : Expr} {args : List Expr} (fn : LE_InterpWith C ρ f F)
    (obs : List.Forall₂ (LE_InterpWith C ρ) xs args) (le : m ≤ feed f xs) :
    LE_InterpWith C ρ m (F.appN args) := by
  induction obs generalizing f F with
  | nil =>
    -- The empty spine needs downward closure at the head.
    exact fn.mono lower le
  | cons head _ ih => exact ih (.app fn head (TShape.le_refl _)) le

theorem read_bound {F : Expr} {args : List Expr} (lower : Lower C)
    (len : args.length = arity)
    (returns : ∀ g, LE_InterpWith C ρ g F → Returns slot g)
    (seen : LE_InterpWith C ρ m (F.appN args)) :
    LE_InterpWith C ρ m (args[slot.val]'(len.symm ▸ slot.isLt)) := by
  obtain ⟨g,ys,fn,inputs,le⟩ := spine_inv seen
  have length := inputs.length_eq.trans len
  exact (inputs.get (i := slot.val) (by omega) (by omega)).mono lower
    (TShape.le_trans le (returns _ fn ys length))

/-- A semantic equation records both inclusions and the formation
witness at the declared type, for every observed lower bound. -/
def EquationAt (C : Constant) (ρ : Valuation) (left right ty : Expr) : Prop :=
  ∀ m : TShape, (LE_InterpWith C ρ m left ↔ LE_InterpWith C ρ m right) ∧
    (LE_InterpWith C ρ m left → LE_InterpWith.InterpTypedWith C ρ m left ty)

theorem EquationAt.abstractOne {lhs rhs : Expr}
    (lower : Lower C) (directed : Directed C)
    (body : ∀ {a x : TShape}, LE_InterpWith C ρ a A → x.HasType a →
      EquationAt C (ρ.push x) lhs rhs B) :
    EquationAt C ρ (.lam A lhs) (.lam A rhs) (.forallE A B) := by
  intro m
  constructor
  · constructor
    · intro seen
      cases seen with
      | bot h => exact .bot h
      | lam dom valid point le =>
        exact .lam dom valid (fun x hx =>
          ((body dom (TShape.HasType.T_iff.mpr hx) _).1).mp (point x hx)) le
    · intro seen
      cases seen with
      | bot h => exact .bot h
      | lam dom valid point le =>
        exact .lam dom valid (fun x hx =>
          ((body dom (TShape.HasType.T_iff.mpr hx) _).1).mpr (point x hx)) le
  · exact LE_InterpWith.sound_lam lower directed fun dom hx => (body dom hx _).2

/-- Count leading binders directly in the declared type. -/
def arityOf : Expr → Nat
  | .forallE _ B => arityOf B + 1
  | _ => 0

theorem leading (lower : Lower C) (seen : LE_InterpWith C ρ m A) :
    TShape.IsPiAt (arityOf A) m := by
  induction A generalizing ρ m with
  | forallE _ _ _ ih => exact LE_InterpWith.isPiAt_forallE lower (fun h => ih h) seen
  | _ => exact True.intro

namespace Controls

def first : Fin 2 := ⟨0,by decide⟩
def second : Fin 2 := ⟨1,by decide⟩

theorem distinguish {f : TShape} {m n : TShape} (answer : m ≤ feed f [m,n])
    (diff : ¬ m ≤ n) : ¬ Returns second f :=
  fun wrong => diff (TShape.le_trans answer (wrong [m,n] rfl))

theorem apart {f : TShape} (answer : TShape.zero ≤ feed f [TShape.zero,TShape.succ TShape.bot]) :
    ¬ Returns second f :=
  distinguish answer (TShape.zero_le_succ_false _)

/-- A real graph at Type → Type → Type distinguishes the two
positions even when the second input reveals nothing. -/
theorem first_only (lower : Lower C) :
    let U := Expr.sort (.succ .zero)
    let T := Expr.forallE U (.forallE U U)
    ∃ f, Graph C T first f ∧ ¬ Returns second f := by
  let U := Expr.sort (.succ .zero)
  have read (ρ : Valuation) : LE_InterpWith C ρ TShape.type U :=
    .sort (by rw [vlevelNonZero_succ]; exact TShape.le_refl _)
  have typed : (TShape.sort false).HasType TShape.type := TShape.HasType.sort_type
  have point : Point C Valuation.nil (.forallE U (.forallE U U))
      [TShape.sort false,TShape.bot] (TShape.sort false) :=
    .arg (read _) typed (.arg (read _) (TShape.HasType.bot_iff.mpr TShape.HasType.sort_type)
      (.answer (read _) typed))
  obtain ⟨f,graph,ans⟩ := point.select (slot := first) lower rfl (TShape.le_refl _)
  exact ⟨f,graph,distinguish ans (TShape.sort_not_le_bot _)⟩

end Controls

end Mettapedia.Languages.Lean.Spec.ProjectionShapes
