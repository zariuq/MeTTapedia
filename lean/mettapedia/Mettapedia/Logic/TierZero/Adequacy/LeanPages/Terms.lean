module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPages.Inferences
public import Lean4Lean.Theory.VExpr

/-!
# Expressions of Lean's core page as terms, levels and names

Every sort of the page has its values (`Value`): lean4lean's terms (`VExpr`) for `Expr`, its levels (`VLevel`) for
`Level`, names, texts, numbers, and lists for the collections. An expression of the page is read as a value of its sort
(`read`), given values for its variables. The texts and numbers that the page needs are names of the frame (`names`),
and stand for themselves.

Reading respects binders: below a binder the new variable stands for itself and the other terms are lifted
(`Env.push`), a weakened expression is read as the lifted term (`read_weaken`), and an instance is read as lean4lean's
instantiation (`read_inst`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core

open Lean4Lean (VExpr VLevel)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)

variable {V : Type} {Γ Δ : List (Ty H V)}

/-! ## Values -/

/-- What the sorts of the page stand for. -/
inductive Kind where
  | term | level | name | text | number | nothing

/-- The kind of a declared sort. -/
def Kind.of (sort : String) : Kind :=
  if sort = "Expr" then .term else if sort = "Level" then .level else if sort = "Name" then .name
  else if sort = "Text" then .text else if sort = "Index" then .number else .nothing

/-- The values of a kind. -/
def Kind.Carrier : Kind → Type
  | .term => VExpr
  | .level => VLevel
  | .name => Lean.Name
  | .text => String
  | .number => Int
  | .nothing => Unit

/-- The values of a sort. A collection has lists as its values. The page has no expression of the other sorts. -/
def Carrier : SortExpr V → Type
  | .con c _ => (Kind.of c).Carrier
  | .collection _ a => List (Carrier a)
  | .param _ | .arrow _ _ | .multiBinder _ => Unit

/-- What the expressions of a sort stand for. -/
abbrev Value (s : Ty H V) : Type := Carrier s.expr

/-- An operation on terms, carried out on the values of a kind. Only terms change. -/
def Kind.act (φ : VExpr → VExpr) : (k : Kind) → k.Carrier → k.Carrier
  | .term => φ
  | .level | .name | .text | .number | .nothing => id

/-- An operation on terms, carried out on the values of a sort. -/
def act (φ : VExpr → VExpr) : (s : SortExpr V) → Carrier s → Carrier s
  | .con c _ => (Kind.of c).act φ
  | .collection _ a => List.map (act φ a)
  | .param _ | .arrow _ _ | .multiBinder _ => id

/-- The term `e` for the kind of terms, and a fixed value for every other kind. -/
def Kind.standIn (e : VExpr) : (k : Kind) → k.Carrier
  | .term => e
  | .level => .zero
  | .name => .anonymous
  | .text => ""
  | .number => (0 : Int)
  | .nothing => ()

/-- The term `e` for the sort of expressions, and a fixed value for every other sort. -/
def standIn (e : VExpr) : (s : SortExpr V) → Carrier s
  | .con c _ => (Kind.of c).standIn e
  | .collection _ _ => []
  | .param _ | .arrow _ _ | .multiBinder _ => ()

theorem act_standIn (φ : VExpr → VExpr) (e : VExpr) : ∀ s : SortExpr V, act φ s (standIn e s) = standIn (φ e) s
  | .con c _ => by
    show (Kind.of c).act φ ((Kind.of c).standIn e) = (Kind.of c).standIn (φ e)
    cases Kind.of c <;> rfl
  | .collection _ _ => rfl
  | .param _ => rfl
  | .arrow _ _ => rfl
  | .multiBinder _ => rfl

theorem act_act {φ ψ χ ω : VExpr → VExpr} (same : ∀ e, φ (ψ e) = χ (ω e)) :
    ∀ (s : SortExpr V) (v : Carrier s), act φ s (act ψ s v) = act χ s (act ω s v)
  | .con c _, v => by
    show (Kind.of c).act φ ((Kind.of c).act ψ v) = (Kind.of c).act χ ((Kind.of c).act ω v)
    have all : ∀ (k : Kind) (v : k.Carrier), k.act φ (k.act ψ v) = k.act χ (k.act ω v) := by
      intro k v
      cases k with
      | term => exact same v
      | _ => rfl
    exact all _ v
  | .collection _ a, v => (List.map_map (l := v)).trans
      ((List.map_congr_left fun w _ => act_act same a w).trans (List.map_map (l := v)).symm)
  | .param _, _ => rfl
  | .arrow _ _, _ => rfl
  | .multiBinder _, _ => rfl

theorem act_id : ∀ (s : SortExpr V) (v : Carrier s), act (fun e => e) s v = v
  | .con c _, v => by
    show (Kind.of c).act (fun e => e) v = v
    have all : ∀ (k : Kind) (v : k.Carrier), k.act (fun e => e) v = v := by
      intro k v
      cases k <;> rfl
    exact all _ v
  | .collection _ a, v => (List.map_congr_left fun w _ => act_id a w).trans (List.map_id' v)
  | .param _, _ => rfl
  | .arrow _ _, _ => rfl
  | .multiBinder _, _ => rfl

/-- Values for the arguments of an operation. -/
def Values : List (List (Ty H V) × Ty H V) → Type
  | [] => Unit
  | (_, s) :: places => Value s × Values places

/-- Arguments of one sort, as a list. -/
def Values.toList {a : Ty H V} : (n : Nat) → Values (List.replicate n (([] : List (Ty H V)), a)) → List (Value a)
  | 0, _ => []
  | n + 1, (v, vs) => v :: Values.toList n vs

/-! ## Reading -/

/-- **The names of the frame**: the texts of the sort `Text = String` and the numbers of the sort `Index = Int`. -/
abbrev names : Frame (Constructor.signature Terms V) :=
  ⟨String ⊕ Int, Sum.elim (fun _ => ([], text)) fun _ => ([], index)⟩

/-- A text and a number stand for themselves. -/
def nameValue : (i : String ⊕ Int) → Value ((names (V := V)).arity i).2
  | .inl s => s
  | .inr k => k

/-- Values for the variables of a context. -/
abbrev Env (Γ : List (Ty H V)) := ∀ s, Var Γ s → Value s

/-- Below binders the new variables stand for themselves, and the earlier terms are lifted. -/
def Env.push : (bs : List (Ty H V)) → Env Γ → Env (bs ++ Γ)
  | [], ν => ν
  | _ :: bs, ν => fun
    | _, .zero => standIn (.bvar 0) _
    | _, .succ x => act VExpr.lift _ (Env.push bs ν _ x)

/-- The operations of the page as operations on terms, levels and names. In a level parameter and in a name a negative
number is read as `0`. No level or name of Lean has one. -/
def former : (i : Fin 13) → (τ : Parameter (constructors.get i).names → Ty H V) →
    Values (Occurrence.arity Constructor.fields (ds := Terms) ⟨.inl i, τ⟩) →
      Value (Constructor.resultAt (cs := Terms) ⟨.inl i, τ⟩)
  | 0, _ => kernel! fun (_ : Unit) => VLevel.zero
  | 1, _ => kernel! fun (v : VLevel × Unit) => VLevel.succ v.1
  | 2, _ => kernel! fun (v : VLevel × VLevel × Unit) => VLevel.max v.1 v.2.1
  | 3, _ => kernel! fun (v : VLevel × VLevel × Unit) => VLevel.imax v.1 v.2.1
  | 4, _ => kernel! fun (v : Int × Unit) => VLevel.param v.1.toNat
  | 5, _ => kernel! fun (_ : Unit) => Lean.Name.anonymous
  | 6, _ => kernel! fun (v : Lean.Name × String × Unit) => Lean.Name.str v.1 v.2.1
  | 7, _ => kernel! fun (v : Lean.Name × Int × Unit) => Lean.Name.num v.1 v.2.1.toNat
  | 8, _ => kernel! fun (v : VLevel × Unit) => VExpr.sort v.1
  | 9, _ => kernel! fun (v : Lean.Name × List VLevel × Unit) => VExpr.const v.1 v.2.1
  | 10, _ => kernel! fun (v : VExpr × VExpr × Unit) => VExpr.app v.1 v.2.1
  | 11, _ => kernel! fun (v : VExpr × VExpr × Unit) => VExpr.lam v.1 v.2.1
  | 12, _ => kernel! fun (v : VExpr × VExpr × Unit) => VExpr.forallE v.1 v.2.1

mutual
/-- **The value that an expression stands for.** Operations of the framework, on which no inference depends, are read as
a fixed value. -/
def read : {Γ : List (Ty H V)} → {s : Ty H V} → Env Γ → T names Γ s → Value s
  | _, _, ν, .var x => ν _ x
  | _, _, _, .op (.inr (.mk i)) _ => nameValue i
  | _, _, ν, .op (.inl ⟨.declared ⟨.inl i, τ⟩, rfl⟩) xs => former i τ (readArgs ν xs)
  | _, _, _, .op (.inl ⟨.declared ⟨.inr _, _⟩, rfl⟩) _ => standIn (.sort .zero) _
  | _, _, ν, .op (.inl ⟨.collection _ _ n, rfl⟩) xs => Values.toList n (readArgs ν xs)
  | _, _, _, .op (.inl ⟨.lambda _ _, rfl⟩) _ => standIn (.sort .zero) _
  | _, _, _, .op (.inl ⟨.multiLambda _ _ _, rfl⟩) _ => standIn (.sort .zero) _
  | _, _, _, .op (.inl ⟨.substitute _ _, rfl⟩) _ => standIn (.sort .zero) _

def readArgs : {places : List (List (Ty H V) × Ty H V)} → {Γ : List (Ty H V)} → Env Γ →
    Args (ParametricSource.ParameterTerms Terms names) places Γ → Values places
  | _, _, _, .nil => ()
  | _, _, ν, .cons (bs := bs) x xs => (read (ν.push bs) x, readArgs ν xs)
end

/-! ### Renaming -/

theorem Env.push_ren (r : Ren (ParametricSource.ParameterTerms Terms names) Γ Δ) (ν : Env Δ) :
    ∀ bs : List (Ty H V),
      (fun s x => Env.push bs ν s (liftRen r bs s x)) = Env.push bs fun s x => ν s (r s x)
  | [] => rfl
  | b :: bs => by
    funext s x
    cases x with
    | zero => rfl
    | succ x => exact congrArg (act VExpr.lift _) (congrFun (congrFun (Env.push_ren r ν bs) s) x)

mutual
theorem read_rename {Γ Δ : List (Ty H V)} {s : Ty H V}
    (r : Ren (ParametricSource.ParameterTerms Terms names) Γ Δ) (ν : Env Δ) :
    (t : T names Γ s) → read ν (rename r t) = read (fun s x => ν s (r s x)) t
  | .var _ => rfl
  | .op (.inr (.mk _)) _ => rfl
  | .op (.inl ⟨.declared ⟨.inl i, τ⟩, rfl⟩) xs => congrArg (former i τ) (readArgs_rename r ν xs)
  | .op (.inl ⟨.declared ⟨.inr _, _⟩, rfl⟩) _ => rfl
  | .op (.inl ⟨.collection _ _ n, rfl⟩) xs => congrArg (Values.toList n) (readArgs_rename r ν xs)
  | .op (.inl ⟨.lambda _ _, rfl⟩) _ => rfl
  | .op (.inl ⟨.multiLambda _ _ _, rfl⟩) _ => rfl
  | .op (.inl ⟨.substitute _ _, rfl⟩) _ => rfl

theorem readArgs_rename {places : List (List (Ty H V) × Ty H V)} {Γ Δ : List (Ty H V)}
    (r : Ren (ParametricSource.ParameterTerms Terms names) Γ Δ) (ν : Env Δ) :
    (xs : Args (ParametricSource.ParameterTerms Terms names) places Γ) →
      readArgs ν (renameArgs r xs) = readArgs (fun s x => ν s (r s x)) xs
  | .nil => rfl
  | .cons (bs := bs) x xs => congrArg₂ Prod.mk
      ((read_rename (liftRen r bs) (ν.push bs) x).trans (congrArg (read · x) (Env.push_ren r ν bs)))
      (readArgs_rename r ν xs)
end

/-! ### Operations on terms that respect binders -/

/-- A family of operations on terms, one for each number of binders, that keeps bound variables and goes through every
term former. -/
structure Uniform (φ : Nat → VExpr → VExpr) : Prop where
  sort : ∀ n l, φ n (.sort l) = .sort l
  const : ∀ n c ls, φ n (.const c ls) = .const c ls
  app : ∀ n f a, φ n (.app f a) = .app (φ n f) (φ n a)
  lam : ∀ n A b, φ n (.lam A b) = .lam (φ n A) (φ (n + 1) b)
  pi : ∀ n A B, φ n (.forallE A B) = .forallE (φ n A) (φ (n + 1) B)
  bound : ∀ n, φ (n + 1) (.bvar 0) = .bvar 0
  lift : ∀ n e, φ (n + 1) e.lift = (φ n e).lift

theorem uniform_lift (d : Nat) : Uniform fun n e => e.liftN d n where
  sort _ _ := rfl
  const _ _ _ := rfl
  app _ _ _ := rfl
  lam _ _ _ := rfl
  pi _ _ _ := rfl
  bound _ := congrArg VExpr.bvar Lean4Lean.liftVar_zero
  lift n e := (VExpr.lift_liftN' e n).symm

theorem uniform_inst (a : VExpr) : Uniform fun n e => e.inst a n where
  sort _ _ := rfl
  const _ _ _ := rfl
  app _ _ _ := rfl
  lam _ _ _ := rfl
  pi _ _ _ := rfl
  bound _ := VExpr.instVar_lower
  lift _ e := (VExpr.lift_instN_lo e a).symm

section
variable {φ : Nat → VExpr → VExpr}

theorem push_uniform (uniform : Uniform φ) (n : Nat) (ν : Env Γ) :
    ∀ bs : List (Ty H V), Env.push bs (fun s x => act (φ n) s.expr (ν s x)) =
      fun s x => act (φ (n + bs.length)) s.expr (Env.push bs ν s x)
  | [] => rfl
  | b :: bs => by
    funext s x
    cases x with
    | zero => exact ((act_standIn _ _ _).trans (congrArg (standIn · _) (uniform.bound _))).symm
    | succ x =>
      exact (congrArg (act VExpr.lift _) (congrFun (congrFun (push_uniform uniform n ν bs) s) x)).trans
        (act_act (fun e => (uniform.lift _ e).symm) _ _)

/-- The arguments of an operation, each acted on below the binders of its place. -/
def atPlaces (φ : Nat → VExpr → VExpr) (n : Nat) :
    (places : List (List (Ty H V) × Ty H V)) → Values places → Values places
  | [], _ => ()
  | (bs, s) :: places, (v, vs) => (act (φ (n + bs.length)) s.expr v, atPlaces φ n places vs)

theorem toList_atPlaces (n : Nat) {a : Ty H V} : (m : Nat) →
    (vs : Values (List.replicate m (([] : List (Ty H V)), a))) →
      Values.toList m (atPlaces φ n _ vs) = (Values.toList m vs).map (act (φ n) a.expr)
  | 0, _ => rfl
  | m + 1, (_, vs) => congrArg (List.cons _) (toList_atPlaces n m vs)

theorem former_uniform (uniform : Uniform φ) (n : Nat) :
    (i : Fin 13) → (τ : Parameter (constructors.get i).names → Ty H V) →
      (vs : Values (Occurrence.arity Constructor.fields (ds := Terms) ⟨.inl i, τ⟩)) →
        former i τ (atPlaces φ n _ vs) = act (φ n) _ (former i τ vs)
  | 0, _ => fun _ => by kernel_rfl
  | 1, _ => fun _ => by kernel_rfl
  | 2, _ => fun _ => by kernel_rfl
  | 3, _ => fun _ => by kernel_rfl
  | 4, _ => fun _ => by kernel_rfl
  | 5, _ => fun _ => by kernel_rfl
  | 6, _ => fun _ => by kernel_rfl
  | 7, _ => fun _ => by kernel_rfl
  | 8, _ => kernel! fun (v : VLevel × Unit) => (uniform.sort n v.1).symm
  | 9, _ => kernel! fun (v : Lean.Name × List VLevel × Unit) =>
      (congrArg (VExpr.const v.1) (List.map_id v.2.1)).trans (uniform.const n v.1 v.2.1).symm
  | 10, _ => kernel! fun (v : VExpr × VExpr × Unit) => (uniform.app n v.1 v.2.1).symm
  | 11, _ => kernel! fun (v : VExpr × VExpr × Unit) => (uniform.lam n v.1 v.2.1).symm
  | 12, _ => kernel! fun (v : VExpr × VExpr × Unit) => (uniform.pi n v.1 v.2.1).symm

theorem nameValue_act (ψ : VExpr → VExpr) : (i : String ⊕ Int) →
    nameValue (V := V) i = act ψ ((names (V := V)).arity i).2.expr (nameValue i)
  | .inl _ => by kernel_rfl
  | .inr _ => by kernel_rfl

theorem standIn_uniform (uniform : Uniform φ) (n : Nat) (s : SortExpr V) :
    standIn (.sort .zero) s = act (φ n) s (standIn (.sort .zero) s) :=
  ((act_standIn (φ n) (.sort .zero) s).trans (congrArg (standIn · s) (uniform.sort n .zero))).symm

mutual
/-- **Acting on the values of the variables is acting on what was read.** -/
theorem read_uniform (uniform : Uniform φ) (n : Nat) {Γ : List (Ty H V)} {s : Ty H V} (ν : Env Γ) :
    (t : T names Γ s) → read (fun s x => act (φ n) s.expr (ν s x)) t = act (φ n) s.expr (read ν t)
  | .var _ => rfl
  | .op (.inr (.mk i)) _ => nameValue_act (φ n) i
  | .op (.inl ⟨.declared ⟨.inl i, τ⟩, rfl⟩) xs =>
      (congrArg (former i τ) (readArgs_uniform uniform n ν xs)).trans (former_uniform uniform n i τ _)
  | .op (.inl ⟨.declared ⟨.inr i, τ⟩, rfl⟩) _ =>
      standIn_uniform uniform n (Constructor.Operator.declared (cs := Terms) ⟨.inr i, τ⟩).result.expr
  | .op (.inl ⟨.collection _ _ m, rfl⟩) xs =>
      (congrArg (Values.toList m) (readArgs_uniform uniform n ν xs)).trans (toList_atPlaces n m _)
  | .op (.inl ⟨.lambda a b, rfl⟩) _ =>
      standIn_uniform uniform n (Constructor.Operator.lambda (cs := Terms) a b).result.expr
  | .op (.inl ⟨.multiLambda a b m, rfl⟩) _ =>
      standIn_uniform uniform n (Constructor.Operator.multiLambda (cs := Terms) a b m).result.expr
  | .op (.inl ⟨.substitute _ _, rfl⟩) _ => standIn_uniform uniform n _

theorem readArgs_uniform (uniform : Uniform φ) (n : Nat) {places : List (List (Ty H V) × Ty H V)}
    {Γ : List (Ty H V)} (ν : Env Γ) :
    (xs : Args (ParametricSource.ParameterTerms Terms names) places Γ) →
      readArgs (fun s x => act (φ n) s.expr (ν s x)) xs = atPlaces φ n places (readArgs ν xs)
  | .nil => rfl
  | .cons (bs := bs) x xs => congrArg₂ Prod.mk
      ((congrArg (read · x) (push_uniform uniform n ν bs)).trans
        (read_uniform uniform (n + bs.length) (ν.push bs) x))
      (readArgs_uniform uniform n ν xs)
end

end

/-- What was read under one more variable that does not occur. -/
theorem read_weaken (ν : Env Γ) (c : Ty H V) {s : Ty H V} (t : T names Γ s) :
    read (ν.push [c]) (weaken (S := ParametricSource.ParameterTerms Terms names) t) =
      act VExpr.lift s.expr (read ν t) :=
  (read_rename _ _ t).trans (read_uniform (uniform_lift 1) 0 ν t)

/-! ### Substitution -/

theorem push_sub (σ : Sub (ParametricSource.ParameterTerms Terms names) Γ Δ) (ν : Env Δ) :
    ∀ bs : List (Ty H V),
      (fun s x => read (Env.push bs ν) (liftSub σ bs s x)) = Env.push bs fun s x => read ν (σ s x)
  | [] => rfl
  | b :: bs => by
    funext s x
    cases x with
    | zero => rfl
    | succ x =>
      exact (read_rename (fun _ v => .succ v) (Env.push (b :: bs) ν) (liftSub σ bs s x)).trans
        ((read_uniform (uniform_lift 1) 0 (Env.push bs ν) (liftSub σ bs s x)).trans
          (congrArg (act VExpr.lift _) (congrFun (congrFun (push_sub σ ν bs) s) x)))

mutual
theorem read_bind {Γ Δ : List (Ty H V)} {s : Ty H V}
    (σ : Sub (ParametricSource.ParameterTerms Terms names) Γ Δ) (ν : Env Δ) :
    (t : T names Γ s) → read ν (bind σ t) = read (fun s x => read ν (σ s x)) t
  | .var _ => rfl
  | .op (.inr (.mk _)) _ => rfl
  | .op (.inl ⟨.declared ⟨.inl i, τ⟩, rfl⟩) xs => congrArg (former i τ) (readArgs_bind σ ν xs)
  | .op (.inl ⟨.declared ⟨.inr _, _⟩, rfl⟩) _ => rfl
  | .op (.inl ⟨.collection _ _ n, rfl⟩) xs => congrArg (Values.toList n) (readArgs_bind σ ν xs)
  | .op (.inl ⟨.lambda _ _, rfl⟩) _ => rfl
  | .op (.inl ⟨.multiLambda _ _ _, rfl⟩) _ => rfl
  | .op (.inl ⟨.substitute _ _, rfl⟩) _ => rfl

theorem readArgs_bind {places : List (List (Ty H V) × Ty H V)} {Γ Δ : List (Ty H V)}
    (σ : Sub (ParametricSource.ParameterTerms Terms names) Γ Δ) (ν : Env Δ) :
    (xs : Args (ParametricSource.ParameterTerms Terms names) places Γ) →
      readArgs ν (bindArgs σ xs) = readArgs (fun s x => read ν (σ s x)) xs
  | .nil => rfl
  | .cons (bs := bs) x xs => congrArg₂ Prod.mk
      ((read_bind (liftSub σ bs) (ν.push bs) x).trans (congrArg (read · x) (push_sub σ ν bs)))
      (readArgs_bind σ ν xs)
end

/-! ## Terms, levels and names -/

/-- The term that an expression stands for. -/
def term (ν : Env Γ) (t : T names Γ expr) : VExpr := read ν t
/-- The level that an expression stands for. -/
def levelOf (ν : Env Γ) (l : T names Γ level) : VLevel := read ν l
/-- The name that an expression stands for. -/
def nameOf (ν : Env Γ) (c : T names Γ name) : Lean.Name := read ν c
/-- The list of levels that an expression stands for. -/
def levelsOf (ν : Env Γ) (ls : T names Γ levels) : List VLevel := read ν ls

section
variable (ν : Env Γ)

theorem levelOf_zero : levelOf ν levelZero = .zero := by kernel_rfl
theorem levelOf_succ (l : T names Γ level) : levelOf ν (levelSucc l) = .succ (levelOf ν l) := by kernel_rfl
theorem levelOf_max (l m : T names Γ level) : levelOf ν (levelMax l m) = .max (levelOf ν l) (levelOf ν m) := by
  kernel_rfl
theorem levelOf_imax (l m : T names Γ level) : levelOf ν (levelIMax l m) = .imax (levelOf ν l) (levelOf ν m) := by
  kernel_rfl
theorem nameOf_anonymous : nameOf ν nameAnonymous = .anonymous := by kernel_rfl

theorem term_sort (l : T names Γ level) : term ν (sort l) = .sort (levelOf ν l) := by kernel_rfl
theorem term_const (c : T names Γ name) (ls : T names Γ levels) :
    term ν (const c ls) = .const (nameOf ν c) (levelsOf ν ls) := by kernel_rfl
theorem term_app (f a : T names Γ expr) : term ν (app f a) = .app (term ν f) (term ν a) := by kernel_rfl
theorem term_lam (A : T names Γ expr) (b : T names (expr :: Γ) expr) :
    term ν (lam A b) = .lam (term ν A) (term (ν.push [expr]) b) := by kernel_rfl
theorem term_pi (A : T names Γ expr) (P : T names (expr :: Γ) expr) :
    term ν (pi A P) = .forallE (term ν A) (term (ν.push [expr]) P) := by kernel_rfl

/-- **A weakened expression is read as the lifted term.** -/
theorem term_weaken (t : T names Γ expr) :
    term (ν.push [expr]) (weaken (S := ParametricSource.ParameterTerms Terms names) t) = (term ν t).lift :=
  read_weaken ν expr t

/-- Levels have no variables. -/
theorem levelOf_weaken (l : T names Γ level) :
    levelOf (ν.push [expr]) (weaken (S := ParametricSource.ParameterTerms Terms names) l) = levelOf ν l :=
  read_weaken ν expr l

theorem levelsOf_list {X : Type} (f : X → T names Γ level) :
    (xs : List X) → levelsOf ν (levelList f xs) = xs.map fun x => levelOf ν (f x)
  | [] => rfl
  | x :: xs => congrArg (List.cons (levelOf ν (f x))) (levelsOf_list f xs)
end

/-- **An instance on the page is read as lean4lean's instantiation.** -/
theorem read_inst (ν : Env Γ) {s : Ty H V} (t : T names (expr :: Γ) s) (a : T names Γ expr) :
    read ν (inst (S := ParametricSource.ParameterTerms Terms names) t a) =
      act (fun e => e.inst (term ν a)) s.expr (read (ν.push [expr]) t) := by
  have env : (fun s x => read ν (extend (S := ParametricSource.ParameterTerms Terms names) a s x)) =
      fun s x => act (fun e => e.inst (term ν a)) s.expr (ν.push [expr] s x) := by
    funext s x
    cases x with
    | zero => exact (VExpr.instVar_zero (e := term ν a)).symm
    | succ x => exact ((act_act (χ := fun e => e) (ω := fun e => e) (fun e => VExpr.inst_lift e _) _ _).trans
        ((act_id _ _).trans (act_id _ _))).symm
  exact (read_bind _ ν t).trans ((congrArg (read · t) env).trans
    (read_uniform (uniform_inst (term ν a)) 0 (ν.push [expr]) t))

theorem term_inst (ν : Env Γ) (t : T names (expr :: Γ) expr) (a : T names Γ expr) :
    term ν (inst (S := ParametricSource.ParameterTerms Terms names) t a) =
      (term (ν.push [expr]) t).inst (term ν a) := read_inst ν t a

end Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core
