module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Soundness
public import Mettapedia.Languages.OpenTheory.ExtensionalHOLInterpretation

/-!
# The kernel's terms as terms of the page

Given page terms for constants, free variables and bound variables, a kernel term becomes a page term with
its sort. A theory over the core fixes some of these: it has sorts for some of HOL Light's types, and
operations for some of its constants (`Names`). A substitution of the kernel, for type variables and free
variables together, becomes a change of these choices (`term_subst`). The same holds for closing a variable
and for instantiating one (`term_close`, `term_instantiate`). A well-typed term gets the sort of its type
(`term_sort`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor Parameter SortExpr)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.OpenTheory.CanonicalTerm (equalityDB)

variable {E : Extension}

/-! ## Types -/

theorem fn_injective {a b a' b' : Srt E} (h : fn a b = fn a' b') : a = a' ∧ b = b' := by
  have h : SortExpr.con "Fun" [a.expr, b.expr] = .con "Fun" [a'.expr, b'.expr] := congrArg (·.expr) h
  injection h with _ h
  injection h with ha h
  injection h with hb _
  exact ⟨Mettapedia.GSLT.LanguageDef.Parametric.Ty.ext ha, Mettapedia.GSLT.LanguageDef.Parametric.Ty.ext hb⟩

section
variable (α : AtomicTy → Srt E)

/-- The sort of a simple type, for given sorts of the atomic types. -/
def sortOf : Mettapedia.Logic.HOL.Ty AtomicTy → Srt E
  | .prop => bool
  | .base b => α b
  | .arr a b => fn (sortOf a) (sortOf b)

/-- The sort of a type. -/
def srt (ty : Kind) : Srt E := sortOf α ty.toHOL

theorem srt_atomic (x : AtomicTy) : srt α x.1 = α x := by
  rw [srt, Mettapedia.Languages.OpenTheory.Ty.toHOL_of_isAtomic x.2]
  rfl

@[simp] theorem srt_bool : srt α .bool = bool := by rw [srt, Mettapedia.Languages.OpenTheory.Ty.toHOL_bool, sortOf]

@[simp] theorem srt_function (a b : Kind) : srt α (.function a b) = fn (srt α a) (srt α b) := by
  rw [srt, Mettapedia.Languages.OpenTheory.Ty.toHOL_function, sortOf]; rfl

@[simp] theorem srt_equality (a : Kind) : srt α (.equality a) = fn (srt α a) (fn (srt α a) bool) := by
  rw [Mettapedia.Languages.OpenTheory.Ty.equality, srt_function, srt_function, srt_bool]

theorem sortOf_substitute (σ : AtomicTy → Mettapedia.Logic.HOL.Ty AtomicTy) :
    ∀ t, sortOf α (t.substitute σ) = sortOf (fun b => sortOf α (σ b)) t
  | .prop => rfl
  | .base _ => rfl
  | .arr a b => congrArg₂ fn (sortOf_substitute σ a) (sortOf_substitute σ b)

/-- Changing the type variables of a type changes the sorts of the atomic types. -/
theorem srt_apply (S : TypeSubst) (ty : Kind) :
    srt α (S.apply ty) = srt (fun b => srt α (S.apply b.1)) ty := by
  rw [srt, ← TypeSubst.substitute_toHOL, sortOf_substitute]
  rfl
end

/-! ## Terms of any sort -/

variable {B : Frame (Constructor.signature (Terms E) AtomicTy)} {Γ Δ : List (Srt E)}

/-- A page term with its sort. -/
abbrev Any (B : Frame (Constructor.signature (Terms E) AtomicTy)) (Γ : List (Srt E)) := Σ a, T B Γ a

namespace Any

def bind (σ : Sub (ParametricSource.ParameterTerms (Terms E) B) Γ Δ) (t : Any B Γ) : Any B Δ :=
  ⟨t.1, Mettapedia.OSLF.Binding.bind σ t.2⟩

def weaken (a : Srt E) (t : Any B Γ) : Any B (a :: Γ) := ⟨t.1, Mettapedia.OSLF.Binding.weaken t.2⟩

/-- Application, where the sorts fit. -/
noncomputable def app (f x : Any B Γ) : Any B Γ :=
  open Classical in
  if h : ∃ c, f.1 = fn x.1 c then ⟨h.choose, Comb (h.choose_spec ▸ f.2) x.2⟩ else ⟨_, Equal bool⟩

def abs (a : Srt E) (t : Any B (a :: Γ)) : Any B Γ := ⟨fn a t.1, Abs t.2⟩

theorem app_mk {a b : Srt E} (f : T B Γ (fn a b)) (x : T B Γ a) :
    app ⟨_, f⟩ ⟨_, x⟩ = ⟨b, Comb f x⟩ := by
  have h : ∃ c, fn a b = fn a c := ⟨b, rfl⟩
  rw [app, dite_eq_left h]
  have key : ∀ (c : Srt E) (e : fn a b = fn a c), (⟨c, Comb (e ▸ f) x⟩ : Any B Γ) = ⟨b, Comb f x⟩ := by
    intro c e
    obtain ⟨_, rfl⟩ := fn_injective e
    rfl
  exact key _ h.choose_spec

theorem app_unfit {f x : Any B Γ} (h : ¬ ∃ c, f.1 = fn x.1 c) : app f x = ⟨_, Equal bool⟩ := by
  rw [app]
  exact dite_eq_right h

theorem app_sort {f x : Any B Γ} {a b : Srt E} (hf : f.1 = fn a b) (hx : x.1 = a) : (app f x).1 = b := by
  obtain ⟨_, f⟩ := f
  obtain ⟨_, x⟩ := x
  obtain rfl : _ = a := hx
  obtain rfl : _ = fn _ b := hf
  rw [app_mk]

theorem bind_app (σ : Sub (ParametricSource.ParameterTerms (Terms E) B) Γ Δ) (f x : Any B Γ) :
    (app f x).bind σ = app (f.bind σ) (x.bind σ) := by
  obtain ⟨s, f⟩ := f
  obtain ⟨a, x⟩ := x
  by_cases h : ∃ c, s = fn a c
  · obtain ⟨c, rfl⟩ := h
    rw [app_mk]
    exact (app_mk (Mettapedia.OSLF.Binding.bind σ f) (Mettapedia.OSLF.Binding.bind σ x)).symm
  · rw [app_unfit h]
    exact (app_unfit (f := bind σ ⟨s, f⟩) (x := bind σ ⟨a, x⟩) h).symm

theorem bind_abs (σ : Sub (ParametricSource.ParameterTerms (Terms E) B) Γ Δ) (a : Srt E) (t : Any B (a :: Γ)) :
    (abs a t).bind σ = abs a (t.bind (liftSub σ [a])) := rfl

theorem weaken_eq (a : Srt E) (t : Any B Γ) : t.weaken a = t.bind fun _ x => .var (.succ x) :=
  congrArg (Sigma.mk t.1) (bind_var_eq_rename _ t.2).symm

theorem weaken_bind (σ : Sub (ParametricSource.ParameterTerms (Terms E) B) Γ Δ) (a : Srt E) (t : Any B Γ) :
    (t.bind σ).weaken a = (t.weaken a).bind (liftSub σ [a]) := by
  let lifted : Sub (ParametricSource.ParameterTerms (Terms E) B) (a :: Γ) (a :: Δ) := liftSub σ [a]
  have h : Mettapedia.OSLF.Binding.bind lifted (Mettapedia.OSLF.Binding.weaken t.2) =
      Mettapedia.OSLF.Binding.bind (fun s x => lifted s (.succ x)) t.2 := bind_rename _ lifted t.2
  exact congrArg (Sigma.mk t.1) ((rename_bind σ (fun _ x => .succ x) t.2).trans h.symm)

/-- A term does not use the variable it was weakened by. -/
theorem weaken_extend {a : Srt E} (x : T B Γ a) (t : Any B Γ) :
    (t.weaken a).bind (extend (S := ParametricSource.ParameterTerms (Terms E) B) x) = t :=
  congrArg (Sigma.mk t.1) (inst_weaken t.2 x)

end Any

/-! ## Valuations and the translation -/

/-- HOL Light's own names on the page of a theory: the types for which the theory has a sort, and the
constants for which it has operations, each with its page term. -/
class Names (E : Extension) extends Operations E where
  own : AtomicTy → Option (Srt E)
  own_kind : ∀ {x a}, own x = some a → kind a = x.1
  own_fixed : ∀ {x a}, own x = some a → ∀ S : TypeSubst, S.apply x.1 = x.1
  Known : Type
  constant : Known → Const
  sort : Known → Srt E
  value : (c : Known) → {B : Frame (Constructor.signature (Terms E) AtomicTy)} → {Γ : List (Srt E)} → T B Γ (sort c)
  value_bind : ∀ (c : Known) {B : Frame (Constructor.signature (Terms E) AtomicTy)} {Γ Δ : List (Srt E)}
    (σ : Sub (ParametricSource.ParameterTerms (Terms E) B) Γ Δ), Mettapedia.OSLF.Binding.bind σ (value c) = value c
  determined : ∀ {c d}, constant c = constant d → sort c = sort d → c = d
  apart : ∀ c, constant c ≠ .equality

variable [Names E]

/-- Sorts for the atomic types that agree with the theory's own. -/
def Own (α : AtomicTy → Srt E) : Prop := ∀ x a, Names.own x = some a → α x = a

theorem Own.apply {α : AtomicTy → Srt E} (own : Own α) (S : TypeSubst) : Own fun b => srt α (S.apply b.1) := by
  intro x a same
  change srt α (S.apply x.1) = a
  rw [Names.own_fixed same S, srt_atomic]
  exact own x a same

/-- Page terms for the constants, the free variables and the bound variables of kernel terms. The
kernel's equality is the page's, and so are the constants for which the theory has operations. -/
@[ext] structure Valuation (B : Frame (Constructor.signature (Terms E) AtomicTy)) (Γ : List (Srt E)) where
  const : Const → Srt E → Any B Γ
  free : SourceVar → Any B Γ
  bound : Nat → Any B Γ
  equality : ∀ a, const .equality (fn a (fn a bool)) = ⟨_, Equal a⟩
  known : ∀ c : Names.Known E, const (Names.constant c) (Names.sort c) = ⟨_, Names.value c⟩

namespace Valuation

def bind (σ : Sub (ParametricSource.ParameterTerms (Terms E) B) Γ Δ) (ν : Valuation B Γ) : Valuation B Δ where
  const c a := (ν.const c a).bind σ
  free v := (ν.free v).bind σ
  bound n := (ν.bound n).bind σ
  equality a := by rw [ν.equality]; rfl
  known c := by rw [ν.known]; exact congrArg (Sigma.mk _) (Names.value_bind c σ)

/-- Below a binder: its variable is the nearest bound one. -/
def under (a : Srt E) (ν : Valuation B Γ) : Valuation B (a :: Γ) where
  const c b := (ν.const c b).weaken a
  free v := (ν.free v).weaken a
  bound | 0 => ⟨a, .var .zero⟩
        | n + 1 => (ν.bound n).weaken a
  equality b := by rw [ν.equality]; rfl
  known c := by rw [ν.known, Any.weaken_eq]; exact congrArg (Sigma.mk _) (Names.value_bind c _)

open Classical in
noncomputable def setFree (ν : Valuation B Γ) (v : SourceVar) (t : Any B Γ) : Valuation B Γ :=
  { ν with free := fun w => if v = w then t else ν.free w }

def setBound (ν : Valuation B Γ) (k : Nat) (t : Any B Γ) : Valuation B Γ :=
  { ν with bound := fun n => if n = k then t else ν.bound n }

@[simp] theorem setBound_same (ν : Valuation B Γ) (k : Nat) (t : Any B Γ) : (ν.setBound k t).bound k = t := by
  simp [setBound]

theorem setBound_other (ν : Valuation B Γ) {k n : Nat} (t : Any B Γ) (h : n ≠ k) :
    (ν.setBound k t).bound n = ν.bound n := by
  simp [setBound, h]

theorem under_bind (σ : Sub (ParametricSource.ParameterTerms (Terms E) B) Γ Δ) (a : Srt E) (ν : Valuation B Γ) :
    (ν.bind σ).under a = (ν.under a).bind (liftSub σ [a]) := by
  refine Valuation.ext (funext fun c => funext fun b => ?_) (funext fun v => ?_) (funext fun n => ?_)
  · exact Any.weaken_bind σ a _
  · exact Any.weaken_bind σ a _
  · cases n with
    | zero => rfl
    | succ n => exact Any.weaken_bind σ a _

end Valuation

/-- The page term of a kernel term. -/
noncomputable def term (α : AtomicTy → Srt E) : {Γ : List (Srt E)} → Valuation B Γ → DBTerm → Any B Γ
  | _, ν, .const c ty => ν.const c (srt α ty)
  | _, ν, .free v => ν.free v
  | _, ν, .bound n => ν.bound n
  | _, ν, .app f x => .app (term α ν f) (term α ν x)
  | _, ν, .abs ty t => .abs (srt α ty) (term α (ν.under (srt α ty)) t)

variable (α : AtomicTy → Srt E)

theorem term_bind (σ : Sub (ParametricSource.ParameterTerms (Terms E) B) Γ Δ) (ν : Valuation B Γ) (t : DBTerm) :
    term α (ν.bind σ) t = (term α ν t).bind σ := by
  induction t generalizing Γ Δ with
  | const | free | bound => rfl
  | app f x hf hx => rw [term, term, hf, hx, Any.bind_app]
  | abs ty t ih => rw [term, term, Valuation.under_bind, ih, Any.bind_abs]

/-! ### The names of a kernel term -/

/-- A constant at a type, or a free variable. -/
abbrev Atom := (Const × Kind) ⊕ SourceVar

def Atom.ty : Atom → Kind
  | .inl (_, ty) => ty
  | .inr v => v.ty

def atoms : DBTerm → List Atom
  | .const c ty => [.inl (c, ty)]
  | .free v => [.inr v]
  | .bound _ => []
  | .app f x => atoms f ++ atoms x
  | .abs _ t => atoms t

theorem free_mem_atoms {v : SourceVar} : ∀ {t : DBTerm}, .inr v ∈ atoms t → DBTerm.FreeOccurrence v t
  | .const _ _, h => by simp [atoms] at h
  | .free w, h => by
      obtain rfl : v = w := by simpa [atoms] using h
      exact .here
  | .bound _, h => by simp [atoms] at h
  | .app f x, h => by
      rcases List.mem_append.mp h with h | h
      · exact .appFunction (free_mem_atoms h)
      · exact .appArgument (free_mem_atoms h)
  | .abs _ t, h => .absBody (free_mem_atoms (t := t) h)

/-- The page term of a name. -/
def Valuation.atom (ν : Valuation B Γ) : Atom → Any B Γ
  | .inl (c, ty) => ν.const c (srt α ty)
  | .inr v => ν.free v

/-- The page term depends only on the names that occur. -/
theorem term_congr {ν ν' : Valuation B Γ} {t : DBTerm} {k : Nat} (loose : t.LooseBelow k)
    (same : ∀ x ∈ atoms t, ν.atom α x = ν'.atom α x) (bound : ∀ n < k, ν.bound n = ν'.bound n) :
    term α ν t = term α ν' t := by
  induction t generalizing Γ k with
  | const c ty => exact same (.inl (c, ty)) (List.mem_singleton_self _)
  | free v => exact same (.inr v) (List.mem_singleton_self _)
  | bound n => exact bound n loose
  | app f x hf hx =>
      rw [term, term, hf loose.1 (fun y mem => same y (List.mem_append_left _ mem)) bound,
        hx loose.2 (fun y mem => same y (List.mem_append_right _ mem)) bound]
  | abs ty t ih =>
      refine congrArg (Any.abs (srt α ty)) (ih (k := k + 1) loose (fun y mem => ?_) fun n lt => ?_)
      · cases y with
        | inl y => exact congrArg (Any.weaken _) (same (.inl y) mem)
        | inr y => exact congrArg (Any.weaken _) (same (.inr y) mem)
      · cases n with
        | zero => rfl
        | succ n => exact congrArg (Any.weaken _) (bound n (Nat.lt_of_succ_lt_succ lt))

theorem term_under (ν : Valuation B Γ) (a : Srt E) {t : DBTerm} (closed : t.LooseBelow 0) :
    term α (ν.under a) t = (term α ν t).weaken a := by
  rw [Any.weaken_eq, ← term_bind]
  refine term_congr α closed (fun x _ => ?_) fun n lt => absurd lt (Nat.not_lt_zero n)
  cases x with
  | inl x => exact Any.weaken_eq a _
  | inr x => exact Any.weaken_eq a _

/-! ### Operations of the kernel -/

/-- Closing a free variable: the variable stands for the bound one. -/
theorem term_close (v : SourceVar) (ν : Valuation B Γ) (k : Nat) (t : DBTerm) :
    term α ν (DBTerm.closeFreeAt v k t) = term α (ν.setFree v (ν.bound k)) t := by
  induction t generalizing Γ k with
  | const c ty => simp [DBTerm.closeFreeAt, term, Valuation.setFree]
  | free w =>
      by_cases h : v = w
      · subst h
        simp [term, Valuation.setFree]
      · simp [DBTerm.closeFreeAt_other v w k h, term, Valuation.setFree, h]
  | bound n => simp [DBTerm.closeFreeAt, term, Valuation.setFree]
  | app f x hf hx => simp only [DBTerm.closeFreeAt, term, hf, hx]
  | abs ty t ih =>
      simp only [DBTerm.closeFreeAt, term, ih]
      refine congrArg (fun ν => Any.abs (srt α ty) (term α ν t)) (Valuation.ext rfl (funext fun w => ?_) rfl)
      simp only [Valuation.setFree, Valuation.under]
      split <;> rfl

/-- Putting a closed term for a bound variable: the variable stands for that term. -/
theorem term_instantiate {u : DBTerm} (closed : u.LooseBelow 0) (ν : Valuation B Γ) (k : Nat) (t : DBTerm) :
    term α ν (DBTerm.instantiateAt u k t) = term α (ν.setBound k (term α ν u)) t := by
  induction t generalizing Γ k with
  | const c ty => simp [DBTerm.instantiateAt, term, Valuation.setBound]
  | free w => simp [DBTerm.instantiateAt, term, Valuation.setBound]
  | bound n =>
      by_cases h : n = k
      · subst h
        simp [term, Valuation.setBound]
      · simp [DBTerm.instantiateAt, term, Valuation.setBound, h]
  | app f x hf hx => simp only [DBTerm.instantiateAt, term, hf, hx]
  | abs ty t ih =>
      simp only [DBTerm.instantiateAt, term, ih]
      refine congrArg (fun ν => Any.abs (srt α ty) (term α ν t)) (Valuation.ext rfl rfl (funext fun n => ?_))
      cases n with
      | zero => exact Valuation.setBound_other _ _ (Nat.succ_ne_zero k).symm
      | succ n =>
          by_cases h : n = k
          · subst h
            exact (Valuation.setBound_same _ _ _).trans ((term_under α ν _ closed).trans
              (congrArg (Any.weaken _) (Valuation.setBound_same _ _ _).symm))
          · exact (Valuation.setBound_other _ _ (fun e => h (Nat.succ_injective e))).trans
              (congrArg (Any.weaken _) (Valuation.setBound_other _ _ h).symm)

/-- A valuation for the terms before a substitution. -/
noncomputable def Valuation.before (ν : Valuation B Γ) (S : TermSubst) : Valuation B Γ :=
  { ν with free := fun v => term α ν (S.applyDB (.free v)) }

/-- **Substitution of the kernel is change of valuation.** -/
theorem term_subst (S : TypeCorrectTermSubstitution) (ν : Valuation B Γ) (t : DBTerm) :
    term α ν (S.raw.applyDB t) = term (fun b => srt α (S.raw.types.apply b.1)) (ν.before α S.raw) t := by
  induction t generalizing Γ with
  | const c ty =>
      rw [TermSubst.applyDB_const]
      exact congrArg (ν.const c) (srt_apply α S.raw.types ty)
  | free v => rfl
  | bound n => rw [TermSubst.applyDB_bound]; rfl
  | app f x hf hx => rw [TermSubst.applyDB_app, term, term, hf, hx]
  | abs ty t ih =>
      rw [TermSubst.applyDB_abs, term, term, ih, ← srt_apply α S.raw.types ty]
      refine congrArg (fun ν => Any.abs (srt α (S.raw.types.apply ty)) (term _ ν t))
        (Valuation.ext rfl (funext fun v => ?_) rfl)
      refine term_under α ν _ ?_
      have checked : (DBTerm.free v).inferType [] = some v.ty := by simp
      exact DBTerm.looseBelow_of_inferType (TermSubst.inferType_applyDB S.typeCorrect checked)

/-! ### Its sort -/

/-- A name has the sort of its type. -/
def Valuation.Fits (ν : Valuation B Γ) (x : Atom) : Prop := (ν.atom α x).1 = srt α x.ty

/-- **The page term of a well-typed kernel term has the sort of its type.** -/
theorem term_sort {ν : Valuation B Γ} {t : DBTerm} {Θ : List Kind} {ty : Kind}
    (typed : t.inferType Θ = some ty) (fits : ∀ x ∈ atoms t, ν.Fits α x)
    (bound : ∀ n b, Θ[n]? = some b → (ν.bound n).1 = srt α b) : (term α ν t).1 = srt α ty := by
  induction t generalizing Γ Θ ty with
  | const c a =>
      obtain rfl : a = ty := by simpa [DBTerm.inferType] using typed
      exact fits (.inl (c, a)) (List.mem_singleton_self _)
  | free v =>
      obtain rfl : v.ty = ty := by simpa [DBTerm.inferType] using typed
      exact fits (.inr v) (List.mem_singleton_self _)
  | bound n => exact bound n ty (by simpa [DBTerm.inferType] using typed)
  | app f x hf hx =>
      obtain ⟨a, typedF, typedX⟩ := DBTerm.inferType_app_eq_some_iff.mp typed
      have hf := hf typedF (fun y mem => fits y (List.mem_append_left _ mem)) bound
      have hx := hx typedX (fun y mem => fits y (List.mem_append_right _ mem)) bound
      exact Any.app_sort (hf.trans (srt_function α a ty)) hx
  | abs a t ih =>
      obtain ⟨b, typedT, rfl⟩ := DBTerm.inferType_abs_eq_some_iff.mp typed
      rw [srt_function]
      refine congrArg (fn (srt α a)) (ih typedT (fun y mem => ?_) fun n b look => ?_)
      · cases y with
        | inl y => exact fits (.inl y) mem
        | inr y => exact fits (.inr y) mem
      · cases n with
        | zero =>
            obtain rfl : a = b := by simpa using look
            rfl
        | succ n => exact bound n b (by simpa using look)

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
