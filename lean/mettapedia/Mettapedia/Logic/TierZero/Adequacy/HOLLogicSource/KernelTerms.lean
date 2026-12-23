module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Inferences
public import Mettapedia.Languages.OpenTheory.DerivedRulesEquality

/-!
# The page's terms as terms of HOL Light's kernel

The kernel numbers bound variables from the inside. A page term is therefore read as a kernel term for
each number of enclosing binders, and a variable introduced below `n` binders is `level n`. With this
reading renaming and substitution on the page are renaming and substitution of meanings (`read_rename`,
`read_bind`).

A theory that extends the core says which types and terms of HOL Light its own sort formers and operations
stand for (`Types`, `Operations`).

`read_related` proves what is needed about readings at once: relations respected by constants, application
and abstraction hold between the readings of a term in related environments. Its instances say that the
kernel term is well typed (`inferType_value`), that BETA's right side is the kernel's instantiation
(`value_inst`) and that ABS's body arises by closing a free variable (`body_close`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (SortExpr Sorts Constructor Occurrence Parameter)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.OpenTheory (Const SourceVar AtomicTy DBTerm Name)
open Mettapedia.Languages.OpenTheory.CanonicalTerm (equalityDB)

/-- HOL Light's types, and the page's sorts whose parameters are HOL Light's atomic types. -/
abbrev Kind := Mettapedia.Languages.OpenTheory.Ty
abbrev Srt (E : Extension) := Mettapedia.GSLT.LanguageDef.Parametric.Ty E.H AtomicTy

variable {E : Extension}

/-! ## Sorts -/

/-- The types of HOL Light that the further sort formers of a theory stand for. -/
class Types (E : Extension) where
  base : String → Option AtomicTy

mutual
/-- The simple type of a sort. The sorts of the framework itself are read as function types, or as
the sort they are built on. -/
def simple (base : String → Option AtomicTy) : SortExpr AtomicTy → Mettapedia.Logic.HOL.Ty AtomicTy
  | .param x => .base x
  | .con c args => match c == "Bool", c == "Fun", simpleArgs base args with
    | true, _, _ => .prop
    | false, true, [a, b] => .arr a b
    | false, _, _ => match base c with
      | some x => .base x
      | none => .prop
  | .arrow a b => .arr (simple base a) (simple base b)
  | .multiBinder a | .collection _ a => simple base a
termination_by structural t => t
def simpleArgs (base : String → Option AtomicTy) :
    List (SortExpr AtomicTy) → List (Mettapedia.Logic.HOL.Ty AtomicTy)
  | [] => []
  | t :: ts => simple base t :: simpleArgs base ts
termination_by structural ts => ts
end

/-- The type of a sort. -/
def kind [Types E] (a : Srt E) : Kind := .fromHOL (simple (Types.base E) a.expr)

section
variable [Types E]
@[simp] theorem kind_bool : kind (E := E) bool = .bool := rfl
@[simp] theorem kind_fn (a b : Srt E) : kind (fn a b) = .function (kind a) (kind b) := by kernel_rfl
@[simp] theorem kind_param (x : AtomicTy) : kind (E := E) (.param x) = x.1 := rfl
end

/-! ## Terms

The meaning of a term is a kernel term for each number of enclosing binders, so that a bound variable
needs no renumbering when it is used below further binders. -/

abbrev Meaning := Nat → DBTerm

/-- The variable introduced below `n` binders. -/
def level (n : Nat) : Meaning := fun m => .bound (m - (n + 1))

/-- The constant that stands for operations of the framework, on which no inference depends. -/
def blankConst : Const := .mk (Name.global "") .undefined

def blank (ty : Kind) : Meaning := fun _ => .const blankConst ty

section
variable [Types E]

abbrev Env (Γ : List (Srt E)) := ∀ s, Var Γ s → Meaning

/-- Values for the variables of a binder in front of those already there. -/
def Env.push {Γ : List (Srt E)} : (bs : List (Srt E)) → List Meaning → Env Γ → Env (bs ++ Γ)
  | [], _, ρ => ρ
  | b :: bs, vs, ρ => fun
    | _, .zero => vs.headD (blank (kind b))
    | _, .succ x => Env.push bs vs.tail ρ _ x

/-! ### Relations between meanings

A family of relations that the page's constructors respect holds of the two readings of any term in
related environments. The types of meanings, and the effect of substituting for a variable of the
kernel, are instances. -/

/-- A family of relations, indexed by situations and sorts, that the constructors respect. -/
structure Respected (W : Type) (later : W → W → Prop)
    (R : W → Srt E → Meaning → Meaning → Prop) : Prop where
  mono : ∀ {w w' a m m'}, later w w' → R w a m m' → R w' a m m'
  const : ∀ w a c, R w a (fun _ => .const c (kind a)) (fun _ => .const c (kind a))
  comb : ∀ {w a b f f' x x'}, R w (fn a b) f f' → R w a x x' →
    R w b (fun n => .app (f n) (x n)) (fun n => .app (f' n) (x' n))
  abs : ∀ {w a b} {t t' : Meaning → Meaning},
    (∀ w' v v', later w w' → R w' a v v' → R w' b (t v) (t' v')) →
      R w (fn a b) (fun n => .abs (kind a) (t (level n) (n + 1)))
        (fun n => .abs (kind a) (t' (level n) (n + 1)))

section
variable {W : Type} {later : W → W → Prop} {R : W → Srt E → Meaning → Meaning → Prop}

def Values (R : W → Srt E → Meaning → Meaning → Prop) (w : W) : List (Srt E) → List Meaning → List Meaning → Prop
  | [], _, _ => True
  | b :: bs, v :: vs, v' :: vs' => R w b v v' ∧ Values R w bs vs vs'
  | _ :: _, _, _ => False

def Arguments (later : W → W → Prop) (R : W → Srt E → Meaning → Meaning → Prop) (w : W) :
    List (List (Srt E) × Srt E) → List (List Meaning → Meaning) → List (List Meaning → Meaning) → Prop
  | [], [], [] => True
  | (bs, b) :: as, m :: ms, m' :: ms' =>
      (∀ w' vs vs', later w w' → Values R w' bs vs vs' → R w' b (m vs) (m' vs')) ∧
        Arguments later R w as ms ms'
  | _, _, _ => False

theorem Env.push_related {w : W} {Γ : List (Srt E)} {ρ ρ' : Env Γ}
    (related : ∀ s x, R w s (ρ s x) (ρ' s x)) :
    ∀ (bs : List (Srt E)) (vs vs' : List Meaning), Values R w bs vs vs' →
      ∀ s x, R w s (Env.push bs vs ρ s x) (Env.push bs vs' ρ' s x)
  | [], _, _, _, _, x => related _ x
  | _ :: _, _ :: _, _ :: _, values, _, .zero => values.1
  | _ :: bs, _ :: vs, _ :: vs', values, _, .succ x => push_related related bs vs vs' values.2 _ x

omit [Types E] in
theorem Arguments.one {w : W} {bs : List (Srt E)} {b : Srt E} {ms ms' : List (List Meaning → Meaning)}
    (related : Arguments later R w [(bs, b)] ms ms') :
    ∃ m m', ms = [m] ∧ ms' = [m'] ∧
      ∀ w' vs vs', later w w' → Values R w' bs vs vs' → R w' b (m vs) (m' vs') := by
  rcases ms with _ | ⟨m, _ | ⟨_, _⟩⟩ <;> rcases ms' with _ | ⟨m', _ | ⟨_, _⟩⟩ <;>
    first
    | exact ⟨_, _, rfl, rfl, related.1⟩
    | exact related.elim
    | exact related.2.elim

omit [Types E] in
theorem Arguments.two {w : W} {bs cs : List (Srt E)} {b c : Srt E} {ms ms' : List (List Meaning → Meaning)}
    (related : Arguments later R w [(bs, b), (cs, c)] ms ms') :
    ∃ m k m' k', ms = [m, k] ∧ ms' = [m', k'] ∧
      (∀ w' vs vs', later w w' → Values R w' bs vs vs' → R w' b (m vs) (m' vs')) ∧
        ∀ w' vs vs', later w w' → Values R w' cs vs vs' → R w' c (k vs) (k' vs') := by
  rcases ms with _ | ⟨m, _ | ⟨k, _ | ⟨_, _⟩⟩⟩ <;> rcases ms' with _ | ⟨m', _ | ⟨k', _ | ⟨_, _⟩⟩⟩ <;>
    first
    | exact ⟨_, _, _, _, rfl, rfl, related.1, related.2.1⟩
    | exact related.elim
    | exact related.2.elim
    | exact related.2.2.elim
end
end

/-- The terms of HOL Light that the further operations of a theory stand for. Like the core's operations
they respect every such family of relations. -/
class Operations (E : Extension) extends Types E where
  former : (i : Fin E.operations.length) → (Parameter (E.operations.get i).names → Srt E) →
    List (List Meaning → Meaning) → Meaning
  respects : ∀ {W : Type} {later : W → W → Prop} {R : W → Srt E → Meaning → Meaning → Prop},
    Respected W later R → (∀ w, later w w) → ∀ {w : W} (i : Fin E.operations.length)
      (τ : Parameter (E.operations.get i).names → Srt E) (ms ms' : List (List Meaning → Meaning)),
      Arguments later R w (Occurrence.arity Constructor.fields (ds := .ofList E.operations) ⟨i, τ⟩) ms ms' →
        R w (Constructor.resultAt (cs := .ofList E.operations) ⟨i, τ⟩) (former i τ ms) (former i τ ms')

variable [Operations E]

/-- The core's three operations and the further ones. -/
def former : (i : Fin (constructors E).length) → (Parameter ((constructors E).get i).names → Srt E) →
    List (List Meaning → Meaning) → Meaning
  | ⟨0, _⟩, τ, _ => fun _ => .const Const.equality (.equality (kind (τ A₁)))
  | ⟨1, _⟩, _, [f, x] => fun n => .app (f [] n) (x [] n)
  | ⟨1, _⟩, τ, _ => blank (kind (τ B₂))
  | ⟨2, _⟩, τ, [t] => fun n => .abs (kind (τ A₂)) (t [level n] (n + 1))
  | ⟨2, _⟩, τ, _ => blank (.function (kind (τ A₂)) (kind (τ B₂)))
  | ⟨n + 3, inside⟩, τ, ms => Operations.former ⟨n, Nat.lt_of_add_lt_add_right inside⟩ τ ms

variable {B : Frame (Constructor.signature (Terms E) AtomicTy)} (nm : B.Names → Const)

mutual
/-- The meaning of a term, for given meanings of its variables and of the page's constants. -/
def read : {Γ : List (Srt E)} → {a : Srt E} → Env Γ → T B Γ a → Meaning
  | _, _, ρ, .var x => ρ _ x
  | _, _, _, .op (.inr (.mk i)) _ => fun _ => .const (nm i) (kind (B.arity i).2)
  | _, _, ρ, .op (.inl ⟨.declared ⟨.inl i, τ⟩, _⟩) args => former i τ (readArgs ρ args)
  | _, a, _, .op (.inl _) _ => blank (kind a)

def readArgs : {as : List (List (Srt E) × Srt E)} → {Γ : List (Srt E)} → Env Γ →
    Args (ParametricSource.ParameterTerms (Terms E) B) as Γ → List (List Meaning → Meaning)
  | _, _, _, .nil => []
  | _, _, ρ, .cons (bs := bs) t ts => (fun vs => read (Env.push bs vs ρ) t) :: readArgs ρ ts
end

/-! ### Renaming and substitution -/

theorem Env.push_ren {Γ Δ : List (Srt E)} (r : Ren (ParametricSource.ParameterTerms (Terms E) B) Γ Δ) (ρ : Env Δ) :
    ∀ (bs : List (Srt E)) (vs : List Meaning),
      (fun s x => Env.push bs vs ρ s (liftRen r bs s x)) = Env.push bs vs (fun s x => ρ s (r s x))
  | [], _ => rfl
  | b :: bs, vs => by
      funext s x
      cases x with
      | zero => rfl
      | succ x => exact congrFun (congrFun (Env.push_ren r ρ bs vs.tail) s) x

mutual
theorem read_rename {Γ Δ : List (Srt E)} {a : Srt E} (r : Ren (ParametricSource.ParameterTerms (Terms E) B) Γ Δ)
    (ρ : Env Δ) : (t : T B Γ a) → read nm ρ (rename r t) = read nm (fun s x => ρ s (r s x)) t
  | .var _ => rfl
  | .op (.inr (.mk _)) _ => rfl
  | .op (.inl ⟨.declared ⟨.inl i, τ⟩, _⟩) args => congrArg (former i τ) (readArgs_rename r ρ args)
  | .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _ => rfl
  | .op (.inl ⟨.lambda _ _, _⟩) _ => rfl
  | .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => rfl
  | .op (.inl ⟨.substitute _ _, _⟩) _ => rfl
  | .op (.inl ⟨.collection _ _ _, _⟩) _ => rfl

theorem readArgs_rename {as : List (List (Srt E) × Srt E)} {Γ Δ : List (Srt E)}
    (r : Ren (ParametricSource.ParameterTerms (Terms E) B) Γ Δ) (ρ : Env Δ) :
    (ts : Args (ParametricSource.ParameterTerms (Terms E) B) as Γ) →
      readArgs nm ρ (renameArgs r ts) = readArgs nm (fun s x => ρ s (r s x)) ts
  | .nil => rfl
  | .cons (bs := bs) t ts => by
      refine congrArg₂ List.cons (funext fun vs => ?_) (readArgs_rename r ρ ts)
      exact (read_rename (liftRen r bs) (Env.push bs vs ρ) t).trans
        (congrArg (fun ρ => read nm ρ t) (Env.push_ren r ρ bs vs))
end

theorem Env.push_sub {Γ Δ : List (Srt E)} (σ : Sub (ParametricSource.ParameterTerms (Terms E) B) Γ Δ) (ρ : Env Δ) :
    ∀ (bs : List (Srt E)) (vs : List Meaning),
      (fun s x => read nm (Env.push bs vs ρ) (liftSub σ bs s x)) =
        Env.push bs vs (fun s x => read nm ρ (σ s x))
  | [], _ => rfl
  | b :: bs, vs => by
      funext s x
      cases x with
      | zero => rfl
      | succ x =>
          exact (read_rename nm (fun _ v => .succ v) (Env.push (b :: bs) vs ρ) (liftSub σ bs s x)).trans
            (congrFun (congrFun (Env.push_sub σ ρ bs vs.tail) s) x)

mutual
/-- **Substitution on the page is substitution of meanings.** -/
theorem read_bind {Γ Δ : List (Srt E)} {a : Srt E} (σ : Sub (ParametricSource.ParameterTerms (Terms E) B) Γ Δ)
    (ρ : Env Δ) : (t : T B Γ a) → read nm ρ (bind σ t) = read nm (fun s x => read nm ρ (σ s x)) t
  | .var _ => rfl
  | .op (.inr (.mk _)) _ => rfl
  | .op (.inl ⟨.declared ⟨.inl i, τ⟩, _⟩) args => congrArg (former i τ) (readArgs_bind σ ρ args)
  | .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _ => rfl
  | .op (.inl ⟨.lambda _ _, _⟩) _ => rfl
  | .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => rfl
  | .op (.inl ⟨.substitute _ _, _⟩) _ => rfl
  | .op (.inl ⟨.collection _ _ _, _⟩) _ => rfl

theorem readArgs_bind {as : List (List (Srt E) × Srt E)} {Γ Δ : List (Srt E)}
    (σ : Sub (ParametricSource.ParameterTerms (Terms E) B) Γ Δ) (ρ : Env Δ) :
    (ts : Args (ParametricSource.ParameterTerms (Terms E) B) as Γ) →
      readArgs nm ρ (bindArgs σ ts) = readArgs nm (fun s x => read nm ρ (σ s x)) ts
  | .nil => rfl
  | .cons (bs := bs) t ts => by
      refine congrArg₂ List.cons (funext fun vs => ?_) (readArgs_bind σ ρ ts)
      exact (read_bind (liftSub σ bs) (Env.push bs vs ρ) t).trans
        (congrArg (fun ρ => read nm ρ t) (Env.push_sub nm σ ρ bs vs))
end

/-! ### Readings of a term in related environments -/

section
variable {W : Type} {later : W → W → Prop} {R : W → Srt E → Meaning → Meaning → Prop} {nm}

theorem former_related (respected : Respected W later R) (refl : ∀ w, later w w) {w : W} :
    (i : Fin (constructors E).length) → (τ : Parameter ((constructors E).get i).names → Srt E) →
      (ms ms' : List (List Meaning → Meaning)) →
      Arguments later R w (Occurrence.arity Constructor.fields (ds := Terms E) ⟨.inl i, τ⟩) ms ms' →
        R w (Constructor.resultAt (cs := Terms E) ⟨.inl i, τ⟩) (former i τ ms) (former i τ ms')
  | ⟨0, _⟩, τ, _, _, _ => kernel! (respected.const w (fn (τ A₁) (fn (τ A₁) bool)) Const.equality)
  | ⟨1, _⟩, τ, ms, ms', related => by
      obtain ⟨f, x, f', x', rfl, rfl, hf, hx⟩ :=
        Arguments.two (later := later) (R := R) (w := w) (ms := ms) (ms' := ms')
          (bs := []) (b := fn (τ A₂) (τ B₂)) (cs := []) (c := τ A₂) (kernel! related)
      exact kernel! (respected.comb (hf w [] [] (refl w) trivial) (hx w [] [] (refl w) trivial))
  | ⟨2, _⟩, τ, ms, ms', related => by
      obtain ⟨t, t', rfl, rfl, ht⟩ := Arguments.one (later := later) (R := R) (w := w)
        (ms := ms) (ms' := ms') (bs := [τ A₂]) (b := τ B₂) (kernel! related)
      exact kernel! (respected.abs (t := fun v => t [v]) (t' := fun v => t' [v])
        fun w' v v' le r => ht w' [v] [v'] le ⟨r, trivial⟩)
  | ⟨n + 3, inside⟩, τ, ms, ms', related =>
      kernel! (Operations.respects respected refl (w := w) ⟨n, Nat.lt_of_add_lt_add_right inside⟩ τ ms ms'
        (kernel! related))

mutual
/-- **Readings of a term in related environments are related.** -/
theorem read_related (respected : Respected W later R) (refl : ∀ w, later w w)
    (trans : ∀ {w w' w''}, later w w' → later w' w'' → later w w'') {w : W} {Γ : List (Srt E)} {a : Srt E}
    {ρ ρ' : Env Γ} (related : ∀ s x, R w s (ρ s x) (ρ' s x)) :
    (t : T B Γ a) → R w a (read nm ρ t) (read nm ρ' t)
  | .var x => related _ x
  | .op (.inr (.mk i)) _ => respected.const w _ (nm i)
  | .op (.inl ⟨.declared ⟨.inl i, τ⟩, rfl⟩) args =>
      former_related respected refl i τ _ _ (readArgs_related respected refl trans related args)
  | .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _ => respected.const w a blankConst
  | .op (.inl ⟨.lambda _ _, _⟩) _ => respected.const w a blankConst
  | .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => respected.const w a blankConst
  | .op (.inl ⟨.substitute _ _, _⟩) _ => respected.const w a blankConst
  | .op (.inl ⟨.collection _ _ _, _⟩) _ => respected.const w a blankConst

theorem readArgs_related (respected : Respected W later R) (refl : ∀ w, later w w)
    (trans : ∀ {w w' w''}, later w w' → later w' w'' → later w w'') {w : W}
    {as : List (List (Srt E) × Srt E)} {Γ : List (Srt E)} {ρ ρ' : Env Γ}
    (related : ∀ s x, R w s (ρ s x) (ρ' s x)) :
    (ts : Args (ParametricSource.ParameterTerms (Terms E) B) as Γ) →
      Arguments later R w as (readArgs nm ρ ts) (readArgs nm ρ' ts)
  | .nil => trivial
  | .cons (bs := bs) t ts =>
      ⟨fun _ vs vs' le values => read_related respected refl trans
        (Env.push_related (fun s x => respected.mono le (related s x)) bs vs vs' values) t,
        readArgs_related respected refl trans related ts⟩
end
end

/-! ## Terms over closed values

The variables of a sequent are read as closed kernel terms. -/

section
variable {Γ : List (Srt E)}

/-- Closed, well-typed kernel terms for the variables of a context. -/
structure Point (Γ : List (Srt E)) where
  term : ∀ s, Var Γ s → DBTerm
  typed : ∀ s x, (term s x).inferType [] = some (kind s)

def Point.env (θ : Point Γ) : Env Γ := fun s x _ => θ.term s x

/-- A point with one more value in front. -/
def Point.cons (θ : Point Γ) {a : Srt E} (u : DBTerm) (typed : u.inferType [] = some (kind a)) :
    Point (a :: Γ) where
  term
    | _, .zero => u
    | _, .succ x => θ.term _ x
  typed
    | _, .zero => typed
    | _, .succ x => θ.typed _ x

/-- The kernel term of a page term at a point. -/
def value (θ : Point Γ) {a : Srt E} (t : T B Γ a) : DBTerm := read nm θ.env t 0

/-- The body of an abstraction at a point, its variable being the kernel's bound variable. -/
def body (θ : Point Γ) {a b : Srt E} (t : T B (a :: Γ) b) : DBTerm :=
  read nm (Env.push [a] [level 0] θ.env) t 1

@[simp] theorem value_Equal (θ : Point Γ) (a : Srt E) :
    value nm θ (Equal (F := B) a) = .const Const.equality (.equality (kind a)) := by kernel_rfl

@[simp] theorem value_Comb (θ : Point Γ) {a b : Srt E} (f : T B Γ (fn a b)) (x : T B Γ a) :
    value nm θ (Comb f x) = .app (value nm θ f) (value nm θ x) := by kernel_rfl

@[simp] theorem value_Abs (θ : Point Γ) {a b : Srt E} (t : T B (a :: Γ) b) :
    value nm θ (Abs t) = .abs (kind a) (body nm θ t) := by kernel_rfl

theorem value_weaken (θ : Point Γ) {a b : Srt E} (u : DBTerm) (typed : u.inferType [] = some (kind a))
    (t : T B Γ b) :
    value nm (θ.cons u typed) (weaken (S := ParametricSource.ParameterTerms (Terms E) B) t) = value nm θ t :=
  congrFun (read_rename nm _ _ t) 0

/-! ### Its type -/

def Typed (Δ : List Kind) (a : Srt E) (m _m' : Meaning) : Prop :=
  ∀ Θ : List Kind, (m (Θ ++ Δ).length).inferType (Θ ++ Δ) = some (kind a)

theorem typed_respected :
    Respected (E := E) (List Kind) (fun Δ Δ' => ∃ Θ, Δ' = Θ ++ Δ) Typed where
  mono := by
    rintro Δ _ a m m' ⟨Θ, rfl⟩ typed Θ'
    simpa only [List.append_assoc] using typed (Θ' ++ Θ)
  const _ _ _ _ := by simp [DBTerm.inferType]
  comb hf hx Θ := by
    have hf := hf Θ
    rw [kind_fn] at hf
    exact DBTerm.inferType_app_of hf (hx Θ)
  abs {Δ a b t t'} h Θ := by
    rw [kind_fn]
    refine DBTerm.inferType_abs_of (h (kind a :: (Θ ++ Δ)) (level (Θ ++ Δ).length) (level 0)
      ⟨kind a :: Θ, rfl⟩ ?_ [])
    intro Ψ
    have position : (Ψ ++ kind a :: (Θ ++ Δ)).length - ((Θ ++ Δ).length + 1) = Ψ.length := by
      simp only [List.length_append, List.length_cons]
      omega
    simp only [level, position, DBTerm.inferType.eq_3]
    exact (List.getElem?_append_right (Nat.le_refl _)).trans (by simp)

theorem later_trans {Δ Δ' Δ'' : List Kind} : (∃ Θ, Δ' = Θ ++ Δ) → (∃ Θ, Δ'' = Θ ++ Δ') → ∃ Θ, Δ'' = Θ ++ Δ
  | ⟨Θ, h⟩, ⟨Ψ, h'⟩ => ⟨Ψ ++ Θ, by rw [h', h, List.append_assoc]⟩

/-- **The kernel term of a page term is well typed.** -/
theorem inferType_value (θ : Point Γ) {a : Srt E} (t : T B Γ a) :
    (value nm θ t).inferType [] = some (kind a) := by
  refine read_related (nm := nm) (ρ := θ.env) (ρ' := θ.env) typed_respected (fun _ => ⟨[], rfl⟩)
    later_trans (w := [])
    (fun s x Θ => ?_) t []
  have typed := θ.typed s x
  exact (DBTerm.inferType_of_looseBelow_zero (DBTerm.looseBelow_of_inferType typed) _).trans typed

/-! ### Operations of the kernel on it -/

/-- An operation on kernel terms, given for each number of binders passed, that changes only variables
of the surroundings. -/
structure Passes (Φ : Nat → DBTerm → DBTerm) : Prop where
  const : ∀ j c ty, Φ j (.const c ty) = .const c ty
  app : ∀ j f x, Φ j (.app f x) = .app (Φ j f) (Φ j x)
  abs : ∀ j ty t, Φ j (.abs ty t) = .abs ty (Φ (j + 1) t)
  bound : ∀ j i, i < j → Φ j (.bound i) = .bound i

theorem passes_id : Passes fun _ t => t := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem passes_instantiate (u : DBTerm) : Passes fun j => DBTerm.instantiateAt u j where
  const _ _ _ := by simp [DBTerm.instantiateAt]
  app _ _ _ := by simp [DBTerm.instantiateAt]
  abs _ _ _ := by simp [DBTerm.instantiateAt]
  bound j i lt := by simp [DBTerm.instantiateAt, Nat.ne_of_lt lt]

theorem passes_close (v : SourceVar) : Passes fun j => DBTerm.closeFreeAt v j where
  const _ _ _ := by simp [DBTerm.closeFreeAt]
  app _ _ _ := by simp [DBTerm.closeFreeAt]
  abs _ _ _ := by simp [DBTerm.closeFreeAt]
  bound j i lt := by simp [DBTerm.closeFreeAt]

/-- From `k` binders on, `Φ` takes the first meaning, at `d` further binders, to the second, at `e`. -/
def Moved (Φ : Nat → DBTerm → DBTerm) (d e : Nat) (k : Nat) (_ : Srt E) (m m' : Meaning) : Prop :=
  ∀ j, k ≤ j → Φ j (m (j + d)) = m' (j + e)

theorem moved_respected {Φ : Nat → DBTerm → DBTerm} (passes : Passes Φ) (d e : Nat) :
    Respected (E := E) Nat (· ≤ ·) (Moved Φ d e) where
  mono le h j le' := h j (le.trans le')
  const _ _ _ _ _ := passes.const _ _ _
  comb hf hx j le := by
    simp only [passes.app, hf j le, hx j le]
  abs {k a b t t'} h j le := by
    have inner := h (j + 1) (level (j + d)) (level (j + e)) (le.trans (Nat.le_succ j)) (fun i le' => by
      simp only [level]
      rw [show i + d - (j + d + 1) = i - (j + 1) by omega, show i + e - (j + e + 1) = i - (j + 1) by omega]
      exact passes.bound _ _ (by omega)) (j + 1) (Nat.le_refl _)
    rw [show j + 1 + d = j + d + 1 by omega, show j + 1 + e = j + e + 1 by omega] at inner
    exact (passes.abs _ _ _).trans (congrArg (DBTerm.abs (kind a)) inner)

theorem read_moved {Φ : Nat → DBTerm → DBTerm} (passes : Passes Φ) (d e : Nat) {a : Srt E} {ρ ρ' : Env Γ}
    (related : ∀ s x j, Φ j (ρ s x (j + d)) = ρ' s x (j + e)) (t : T B Γ a) :
    Φ 0 (read nm ρ t (0 + d)) = read nm ρ' t (0 + e) :=
  read_related (nm := nm) (moved_respected passes d e) Nat.le_refl Nat.le_trans (w := 0)
    (fun s x j _ => related s x j) t 0 (Nat.le_refl 0)

/-- At closed values a meaning does not depend on the number of binders. -/
theorem read_env (θ : Point Γ) {a : Srt E} (t : T B Γ a) : read nm θ.env t = fun _ => value nm θ t := by
  funext n
  have h := read_moved nm (Φ := fun _ t => t) passes_id n 0 (ρ := θ.env) (ρ' := θ.env) (fun _ _ _ => rfl) t
  rwa [Nat.zero_add] at h

theorem push_env (θ : Point Γ) {a : Srt E} (u : DBTerm) (typed : u.inferType [] = some (kind a)) :
    (θ.cons u typed).env = Env.push [a] [fun _ => u] θ.env := by
  funext s x
  cases x <;> rfl

/-- **BETA's right side.** -/
theorem value_inst (θ : Point Γ) {a b : Srt E} (t : T B (a :: Γ) b) (x : T B Γ a) :
    value nm θ (inst (S := ParametricSource.ParameterTerms (Terms E) B) t x) =
      DBTerm.instantiateAt (value nm θ x) 0 (body nm θ t) := by
  have typed := inferType_value nm θ x
  have env : (fun s y => read nm θ.env (extend (S := ParametricSource.ParameterTerms (Terms E) B) x s y)) =
      Env.push [a] [fun _ => value nm θ x] θ.env := by
    funext s y
    cases y with
    | zero => exact read_env nm θ x
    | succ y => rfl
  refine (congrFun (read_bind nm (extend x) θ.env t) 0).trans ?_
  rw [env]
  refine (read_moved nm (passes_instantiate (value nm θ x)) 1 0 (ρ := Env.push [a] [level 0] θ.env)
    (ρ' := Env.push [a] [fun _ => value nm θ x] θ.env) (fun s y j => ?_) t).symm
  cases y with
  | zero => exact DBTerm.instantiateAt_target _ _
  | succ y => exact DBTerm.instantiateAt_closed (θ.typed _ y) _ _

/-- **ABS's body**: closing the free variable that stood for the binder's. -/
theorem body_close (θ : Point Γ) {a b : Srt E} (t : T B (a :: Γ) b) (v : SourceVar) (same : v.ty = kind a)
    (fresh : ∀ s x, ¬ DBTerm.FreeOccurrence v (θ.term s x)) :
    DBTerm.closeFreeAt v 0 (value nm (θ.cons (.free v) (by simp [same])) t) = body nm θ t := by
  unfold value
  rw [push_env]
  refine read_moved nm (passes_close v) 0 1 (fun s y j => ?_) t
  cases y with
  | zero => exact DBTerm.closeFreeAt_exact _ _
  | succ y => exact DBTerm.closeFreeAt_of_not_freeOccurrence (fresh _ y) _

end

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
