module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Symbols
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Sorts
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Erasure
public import Mettapedia.OSLF.Syntax.BindingCloneFoldSubstitution

/-!
# Terms of the page as simply typed terms

A term of the page is read as a simply typed term over the constants of an environment. The four operations of the core
are application, abstraction, implication and universal quantification. A symbol is a given closed term of the sort of
functions of its arguments, applied to them (`apps`), each abstracted over the variables that the symbol binds.

The reading is an algebra of the page's signature, so it respects renaming and substitution (`mean_weaken`,
`mean_inst`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.FreeBindingTerms (FamilyArgs)
open Mettapedia.OSLF.Binding.BindingCloneFoldSubstitution (interpret interpretArgs interpret_bind interpret_weaken)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL (Subst)

variable {ks : List (Parametric.Scheme H Constructor)} {d : Nat} {environment : Environment} {Γ Δ : List (Srt d)}
  {a b s : Srt d} {B : Frame (Constructor.signature (Terms ks) (Params d))}

/-! ## Variables and substitutions -/

/-- The simply typed terms for the terms of a sort in a context. -/
abbrev Val (environment : Environment) (Γ : List (Srt d)) (s : Srt d) := STerm environment (Γ.map kind) (kind s)

/-- A variable of the page as a variable of the simply typed terms. -/
def variable' : {Γ : List (Srt d)} → {s : Srt d} → Var Γ s → HOL.Var (Γ.map kind) (kind s)
  | _, _, .zero => .vz
  | _, _, .succ v => .vs (variable' v)

/-- Values for the variables of a context as a substitution. -/
def values : {Γ : List (Srt d)} → (∀ s, Var Γ s → Val environment Δ s) →
    Subst (Constant environment) (Γ.map kind) (Δ.map kind)
  | [], _ => fun v => nomatch v
  | _ :: _, θ => fun v => match v with
    | .vz => θ _ .zero
    | .vs v => values (fun s x => θ s (.succ x)) v

theorem values_variable : ∀ {Γ : List (Srt d)} (θ : ∀ s, Var Γ s → Val environment Δ s) {s : Srt d} (x : Var Γ s),
    values θ (variable' x) = θ s x
  | _ :: _, _, _, .zero => rfl
  | _ :: _, θ, _, .succ x => values_variable (fun s x => θ s (.succ x)) x

/-- Substitutions that agree on the variables of the page are equal. -/
theorem subst_eq : ∀ {Γ : List (Srt d)} {Ξ : HOL.Ctx (Fin d ⊕ Nat)}
    (σ τ : Subst (Constant environment) (Γ.map kind) Ξ),
      (∀ (s : Srt d) (x : Var Γ s), σ (variable' x) = τ (variable' x)) → ∀ {a : Simple d} (v : HOL.Var (Γ.map kind) a),
        σ v = τ v
  | _ :: _, _, _, _, same, _, .vz => same _ .zero
  | _ :: _, _, σ, τ, same, _, .vs v => subst_eq (fun v => σ (.vs v)) (fun v => τ (.vs v))
      (fun s x => same s (.succ x)) v

/-- Simply typed terms with simultaneous substitution. -/
def typedTerms : BindingSubstitutionAlgebra.Algebra (Ops B) where
  Carrier := Val environment
  injectVar x := .var (variable' x)
  substitute θ t := HOL.subst (values θ) t
  substitute_var θ _ x := values_variable θ x
  substitute_identity t :=
    (HOL.subst_ext (subst_eq _ _ fun _ x => values_variable _ x) t).trans (HOL.subst_id t)
  substitute_comp θ η t := (HOL.subst_comp _ _ t).trans (HOL.subst_ext (subst_eq _ _ fun _ x =>
    (congrArg (HOL.subst (values η)) (values_variable θ x)).trans
      (values_variable (fun s x => HOL.subst (values η) (θ s x)) x).symm) t)

/-! ## Application to arguments with binders -/

/-- A value below binders, abstracted over them. -/
def lamB : (bs : List (Srt d)) → {Γ : List (Srt d)} → {s : Srt d} → Val environment (bs ++ Γ) s →
    Val environment Γ (fnB bs s)
  | [], _, _, t => t
  | b :: bs, _, s, t => lamB bs (s := fn b s) (.lam t)

/-- Values for the arguments of a symbol. -/
abbrev Vals (B : Frame (Constructor.signature (Terms ks) (Params d))) (environment : Environment)
    (places : List (List (Srt d) × Srt d)) (Γ : List (Srt d)) :=
  FamilyArgs (Ops B) (Val environment) places Γ

/-- A function applied to the values of its arguments, each abstracted over the variables that are bound in it. -/
def apps : {places : List (List (Srt d) × Srt d)} → {Γ : List (Srt d)} → {b : Srt d} →
    Val environment Γ (funs id places b) → Vals B environment places Γ → Val environment Γ b
  | [], _, _, f, .nil => f
  | (bs, _) :: places, _, b, f, .cons x xs =>
    apps (places := places) (show Val environment _ (funs id places b) from .app f (lamB bs x)) xs

/-- A value with one more variable that does not occur in it. -/
theorem weaken_value (c : Srt d) (t : Val environment Γ s) :
    (typedTerms (B := B)).weaken (fresh := c) t = HOL.weaken t :=
  (HOL.subst_ext (subst_eq _ (HOL.Subst.ofRename HOL.Rename.weaken) fun _ x =>
    values_variable (fun _ v => .var (variable' (.succ v))) x) t).trans (HOL.subst_ofRename _ t)

theorem values_lift (θ : ∀ s, Var Γ s → Val environment Δ s) (θ' : ∀ s, Var (b :: Γ) s → Val environment (b :: Δ) s)
    (first : θ' b .zero = .var .vz) (rest : ∀ s x, θ' s (.succ x) = HOL.weaken (θ s x)) {a : Simple d}
    (v : HOL.Var ((b :: Γ).map kind) a) : values θ' v = Subst.lift (values θ) v := by
  refine subst_eq (Γ := b :: Γ) (values θ') (Subst.lift (values θ)) (fun s x => ?_) v
  cases x with
  | zero => exact first
  | succ x =>
    exact (values_variable (fun s x => θ' s (.succ x)) x).trans
      ((rest s x).trans (congrArg HOL.weaken (values_variable θ x)).symm)

section
variable (θ : ∀ s, Var Γ s → Val environment Δ s)

theorem subst_lamB : ∀ (bs : List (Srt d)) {s : Srt d} (t : Val environment (bs ++ Γ) s),
    HOL.subst (values θ) (lamB bs t) = lamB bs (HOL.subst (values ((typedTerms (B := B)).liftEnvironment θ bs)) t)
  | [], _, _ => rfl
  | b :: bs, s, t => (subst_lamB bs (s := fn b s) (.lam t)).trans (congrArg (lamB bs (s := fn b s))
      (congrArg HOL.Term.lam (HOL.subst_ext (fun v => (values_lift ((typedTerms (B := B)).liftEnvironment θ bs)
        ((typedTerms (B := B)).liftEnvironment θ (b :: bs)) rfl (fun _ _ => weaken_value b _) v).symm) t)))

theorem subst_apps : ∀ {places : List (List (Srt d) × Srt d)} {b : Srt d} (f : Val environment Γ (funs id places b))
    (xs : Vals B environment places Γ), HOL.subst (values θ) (apps f xs) =
      apps (HOL.subst (values θ) f) ((typedTerms (B := B)).substituteArgs θ xs)
  | [], _, _, .nil => rfl
  | (bs, _) :: places, _, f, .cons x xs => (subst_apps (places := places) (.app f (lamB bs x)) xs).trans
      (congrArg (fun f => apps (places := places) f ((typedTerms (B := B)).substituteArgs θ xs))
        (congrArg (HOL.Term.app _) (subst_lamB θ bs x)))
end

/-! ## The operations -/

namespace Vals
variable {a b : Srt d}

/-- `f x`. -/
def ap : Vals B environment [([], fn a b), ([], a)] Γ → Val environment Γ b
  | .cons f (.cons x .nil) => .app f x

/-- `fun x => t`. -/
def lam : Vals B environment [([a], b)] Γ → Val environment Γ (fn a b)
  | .cons t .nil => .lam t

/-- `p -> q`. -/
def imp : Vals B environment [([], prop), ([], prop)] Γ → Val environment Γ prop
  | .cons p (.cons q .nil) => .imp p q

/-- `forall x, p`. -/
def all : Vals B environment [([a], prop)] Γ → Val environment Γ prop
  | .cons p .nil => .all p

/-- The framework's operation of substitution, with an abstraction. -/
def substituted : Vals B environment [([a], b), ([], a)] Γ → Val environment Γ b
  | .cons t (.cons x .nil) => .app (.lam t) x

variable (θ : ∀ s, Var Γ s → Val environment Δ s)

theorem subst_under (t : Val environment (a :: Γ) b) :
    HOL.subst (Subst.lift (values θ)) t = HOL.subst (values ((typedTerms (B := B)).liftEnvironment θ [a])) t :=
  HOL.subst_ext (fun v => (values_lift θ ((typedTerms (B := B)).liftEnvironment θ [a]) rfl
    (fun _ _ => weaken_value a _) v).symm) t

theorem subst_ap (xs : Vals B environment [([], fn a b), ([], a)] Γ) :
    HOL.subst (values θ) (ap xs) = ap ((typedTerms (B := B)).substituteArgs θ xs) := by
  obtain _ | ⟨f, _ | ⟨x, _ | _⟩⟩ := xs
  rfl

theorem subst_lam (xs : Vals B environment [([a], b)] Γ) :
    HOL.subst (values θ) (lam xs) = lam ((typedTerms (B := B)).substituteArgs θ xs) := by
  obtain _ | ⟨t, _ | _⟩ := xs
  exact congrArg HOL.Term.lam (subst_under θ t)

theorem subst_imp (xs : Vals B environment [([], prop), ([], prop)] Γ) :
    HOL.subst (values θ) (imp xs) = imp ((typedTerms (B := B)).substituteArgs θ xs) := by
  obtain _ | ⟨p, _ | ⟨q, _ | _⟩⟩ := xs
  rfl

theorem subst_all (xs : Vals B environment [([a], prop)] Γ) :
    HOL.subst (values θ) (all xs) = all ((typedTerms (B := B)).substituteArgs θ xs) := by
  obtain _ | ⟨p, _ | _⟩ := xs
  exact congrArg HOL.Term.all (subst_under θ p)

theorem subst_substituted (xs : Vals B environment [([a], b), ([], a)] Γ) :
    HOL.subst (values θ) (substituted xs) = substituted ((typedTerms (B := B)).substituteArgs θ xs) := by
  obtain _ | ⟨t, _ | ⟨x, _ | _⟩⟩ := xs
  exact congrArg (fun t => HOL.Term.app (HOL.Term.lam t) (HOL.subst (values θ) x)) (subst_under θ t)
end Vals

/-- The proposition for the operations of the framework. -/
def blankVal : STerm environment (Γ.map kind) .prop := .all (.var .vz)

/-- A closed simply typed term for each symbol. -/
abbrev Meanings (B : Frame (Constructor.signature (Terms ks) (Params d))) (environment : Environment) :=
  (y : Symbol B) → Val environment [] (funs id y.arguments y.value)

/-- What an operation does with the values of its arguments. -/
def operate (g : Meanings B environment) : {Γ : List (Srt d)} → {s : Srt d} →
    (o : (Ops B).Op s) → Vals B environment ((Ops B).arity o) Γ → Val environment Γ s
  | Γ, _, .inr (.mk n), xs => apps (places := (Symbol.name n).arguments) (HOL.weakenCtx (Γ.map kind) (g (.name n))) xs
  | Γ, _, .inl ⟨.declared ⟨.inl ⟨0, _⟩, τ⟩, rfl⟩, xs =>
    kernel! Vals.ap (B := B) (environment := environment) (Γ := Γ) (a := τ A₂) (b := τ B₂) (kernel! xs)
  | Γ, _, .inl ⟨.declared ⟨.inl ⟨1, _⟩, τ⟩, rfl⟩, xs =>
    kernel! Vals.lam (B := B) (environment := environment) (Γ := Γ) (a := τ A₂) (b := τ B₂) (kernel! xs)
  | Γ, _, .inl ⟨.declared ⟨.inl ⟨2, _⟩, _⟩, rfl⟩, xs =>
    kernel! Vals.imp (B := B) (environment := environment) (Γ := Γ) (kernel! xs)
  | Γ, _, .inl ⟨.declared ⟨.inl ⟨3, _⟩, τ⟩, rfl⟩, xs =>
    kernel! Vals.all (B := B) (environment := environment) (Γ := Γ) (a := τ A₁) (kernel! xs)
  | Γ, _, .inl ⟨.declared ⟨.inl ⟨k + 4, h⟩, τ⟩, rfl⟩, xs =>
    let k : Fin ks.length := ⟨k, lt_of_further h⟩
    kernel! apps (B := B) (places := places k (kernel! τ)) (b := sortOf k (kernel! τ))
      (HOL.weakenCtx (Γ.map kind) (g (.operation k (kernel! τ)))) (kernel! xs)
  | Γ, _, .inl ⟨.declared ⟨.inr _, _⟩, rfl⟩, _ => kernel! blankVal (environment := environment) (Γ := Γ)
  | Γ, _, .inl ⟨.lambda _ _, rfl⟩, _ => kernel! blankVal (environment := environment) (Γ := Γ)
  | Γ, _, .inl ⟨.multiLambda _ _ _, rfl⟩, _ => kernel! blankVal (environment := environment) (Γ := Γ)
  | _, _, .inl ⟨.substitute a b, rfl⟩, xs => Vals.substituted (B := B) (a := a) (b := b) xs
  | Γ, _, .inl ⟨.collection _ _ _, rfl⟩, _ => kernel! blankVal (environment := environment) (Γ := Γ)

theorem operate_substitute (g : Meanings B environment) (θ : ∀ s, Var Γ s → Val environment Δ s) :
    {s : Srt d} → (o : (Ops B).Op s) → (xs : Vals B environment ((Ops B).arity o) Γ) →
      HOL.subst (values θ) (operate g o xs) = operate g o ((typedTerms (B := B)).substituteArgs θ xs)
  | _, .inr (.mk n), xs => (subst_apps (places := (Symbol.name n).arguments) θ _ xs).trans
      (congrArg (fun f => apps (places := (Symbol.name n).arguments) f ((typedTerms (B := B)).substituteArgs θ xs))
        (HOL.subst_weakenCtx _ _))
  | _, .inl ⟨.declared ⟨.inl ⟨0, _⟩, τ⟩, rfl⟩, xs =>
    kernel! Vals.subst_ap (B := B) (a := τ A₂) (b := τ B₂) θ (kernel! xs)
  | _, .inl ⟨.declared ⟨.inl ⟨1, _⟩, τ⟩, rfl⟩, xs =>
    kernel! Vals.subst_lam (B := B) (a := τ A₂) (b := τ B₂) θ (kernel! xs)
  | _, .inl ⟨.declared ⟨.inl ⟨2, _⟩, _⟩, rfl⟩, xs => kernel! Vals.subst_imp (B := B) θ (kernel! xs)
  | _, .inl ⟨.declared ⟨.inl ⟨3, _⟩, τ⟩, rfl⟩, xs => kernel! Vals.subst_all (B := B) (a := τ A₁) θ (kernel! xs)
  | _, .inl ⟨.declared ⟨.inl ⟨k + 4, h⟩, τ⟩, rfl⟩, xs => by
    let y : Symbol B := .operation ⟨k, lt_of_further h⟩ (kernel! τ)
    let xs : Vals B environment y.arguments Γ := kernel! xs
    have h := (subst_apps (B := B) θ (HOL.weakenCtx (Γ.map kind) (g y)) xs).trans
      (congrArg (fun f => apps f ((typedTerms (B := B)).substituteArgs θ xs)) (HOL.subst_weakenCtx _ _))
    exact kernel! h
  | _, .inl ⟨.declared ⟨.inr _, _⟩, rfl⟩, _ => by kernel_rfl
  | _, .inl ⟨.lambda _ _, rfl⟩, _ => by kernel_rfl
  | _, .inl ⟨.multiLambda _ _ _, rfl⟩, _ => by kernel_rfl
  | _, .inl ⟨.substitute a b, rfl⟩, xs => kernel! Vals.subst_substituted (B := B) (a := a) (b := b) θ xs
  | _, .inl ⟨.collection _ _ _, rfl⟩, _ => by kernel_rfl

/-- The simply typed terms with the operations of the page. -/
def algebra (g : Meanings B environment) : BindingCloneAlgebra.Algebra (Ops B) where
  substitution := typedTerms
  operation := operate g
  operation_substitute θ o xs := operate_substitute g θ o xs

/-- **The simply typed term for a term of the page.** -/
def mean (g : Meanings B environment) (t : T B Γ s) : Val environment Γ s := interpret (algebra g) t

/-- The values of the arguments of an operation. -/
def meanArgs (g : Meanings B environment) {places : List (List (Srt d) × Srt d)} (xs : Args (Ops B) places Γ) :
    Vals B environment places Γ := interpretArgs (algebra g) xs

section
variable (g : Meanings B environment)

theorem mean_var (x : Var Γ s) : mean g (.var x : T B Γ s) = .var (variable' x) := rfl

theorem mean_Ap (f : T B Γ (fn a b)) (x : T B Γ a) : mean g (Ap f x) = .app (mean g f) (mean g x) := by kernel_rfl

theorem mean_Lam (t : T B (a :: Γ) b) : mean g (Lam t) = .lam (mean g t) := by kernel_rfl

theorem mean_Imp (p q : T B Γ prop) : mean g (Imp p q) = .imp (mean g p) (mean g q) := by kernel_rfl

theorem mean_All (p : T B (a :: Γ) prop) : mean g (All p) = .all (mean g p) := by kernel_rfl

/-- **A substitution on the page is a substitution of the values.** -/
theorem mean_bind (σ : Sub (Ops B) Γ Δ) (t : T B Γ s) :
    mean g (bind σ t) = HOL.subst (values fun s x => mean g (σ s x)) (mean g t) := interpret_bind (algebra g) σ t

theorem mean_weaken (c : Srt d) (t : T B Γ s) :
    mean g (weaken (S := Ops B) (t := c) t) = HOL.weaken (mean g t) :=
  (interpret_weaken (algebra g) t).trans (weaken_value c _)

theorem mean_inst (t : T B (a :: Γ) s) (x : T B Γ a) :
    mean g (inst (S := Ops B) t x) = HOL.instantiate (mean g x) (mean g t) := by
  refine (mean_bind g _ t).trans (HOL.subst_ext (fun v => ?_) _)
  refine subst_eq (Γ := a :: Γ) (values fun s v => mean g (extend (S := Ops B) x s v))
    (Subst.single (mean g x)) (fun s v => ?_) v
  cases v with
  | zero => rfl
  | succ v => exact values_variable (fun s v => mean g (.var v)) v

/-- A closed term means the same in every context. -/
theorem mean_inContext (Γ : List (Srt d)) (t : T B [] s) :
    mean g (inContext Γ t) = HOL.weakenCtx (Γ.map kind) (mean g t) :=
  (mean_bind g _ t).trans (HOL.subst_weakenCtx (Γ' := []) _ (mean g t))
end

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
