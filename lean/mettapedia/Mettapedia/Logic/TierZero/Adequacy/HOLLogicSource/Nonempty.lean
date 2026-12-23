module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Primitive
public import Mettapedia.OSLF.Syntax.BindingTypeModel

/-!
# NONEMPTY is needed

The page's theory `HOL` has ten inferences. Nine of them hold also if a type has no element. From
`(λx:A. p) = (λx:A. q)` HOL Light's kernel proves `p = q`: it applies both sides to a variable of type `A`, and does
not record that it used one. The page derives this with NONEMPTY (`constant_functions`), and without NONEMPTY it does
not (`nonempty_needed`): if `A` has no element, any two functions on `A` are equal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)

namespace Primitive

/-- The page's theory `HOL` without the inference NONEMPTY. -/
def withoutNonempty : Extension :=
  { primitive with rules := primitive.rules.filter fun r => r.body.label != "NONEMPTY" }

/-- It has the other nine inferences. -/
theorem withoutNonempty_read :
    FamilyFormation.readings (signature withoutNonempty) = .ok ((core withoutNonempty).eraseIdx 2) := by
  kernel_reflexivity

/-- From `(λx:a. p) = (λx:a. q)` follows `p ≡ q`, for any propositions `p` and `q`. -/
def constantFunctions {E : Extension} {V : Type} (B : Frame (Constructor.signature (Terms E) V)) (a : Ty E.H V) :
    Query (Judged E) B :=
  ⟨[bool, bool], [«theorem» (Comb (Comb (Equal (fn a bool)) (Abs (.var (.succ .zero)))) (Abs (.var (.succ (.succ .zero)))))],
    equal (.var .zero) (.var (.succ .zero))⟩

/-! ## The nine inferences with an empty type -/

namespace EmptyType
variable {V : Type}

/-- The values of a declared sort: the propositions for `Bool`, the functions for `Fun(A,B)`. -/
def former : List Type → Type
  | [] => Prop
  | [a, b] => a → b
  | _ => Unit

mutual
/-- The values of a sort. A sort variable has none. -/
def values : SortExpr V → Type
  | .param _ => Empty
  | .con _ args => former (valuesList args)
  | .arrow a b => values a → values b
  | .multiBinder _ => Empty
  | .collection _ _ => Unit
termination_by structural a => a
def valuesList : List (SortExpr V) → List Type
  | [] => []
  | a :: rest => values a :: valuesList rest
termination_by structural list => list
end

/-- No constants besides the page's. -/
def noNames (V : Type) : Frame (Constructor.signature (Terms withoutNonempty) V) := ⟨Empty, nofun⟩

/-- The signature of the page's terms, without unknowns. -/
abbrev Sig (V : Type) := ParametricSource.ParameterTerms (Terms withoutNonempty) (noNames V)

/-- `(=)` is equality, `f x` is application and `λx. t` is a function. -/
def operation : {s : Ty withoutNonempty.H V} → (o : (Sig V).Op s) →
    TypeModel.ArgumentValues (fun s : Ty withoutNonempty.H V => values s.expr) ((Sig V).arity o) → values s.expr
  | _, .inl ⟨.declared ⟨.inl ⟨0, _⟩, τ⟩, rfl⟩, _ =>
      (fun x y => x = y : values (τ A₁).expr → values (τ A₁).expr → Prop)
  | _, .inl ⟨.declared ⟨.inl ⟨1, _⟩, _⟩, rfl⟩, args => args.1 TypeModel.Valuation.nil (args.2.1 TypeModel.Valuation.nil)
  | _, .inl ⟨.declared ⟨.inl ⟨2, _⟩, _⟩, rfl⟩, args => fun x => args.1 (TypeModel.Valuation.nil.cons x)
  | _, .inl ⟨.declared ⟨.inl ⟨_ + 3, h⟩, _⟩, _⟩, _ => absurd h (by show ¬ _ + 3 < 3; omega)
  | _, .inl ⟨.declared ⟨.inr _, _⟩, rfl⟩, _ => ()
  | _, .inl ⟨.lambda _ _, rfl⟩, args => fun x => args.1 (TypeModel.Valuation.nil.cons x)
  | _, .inl ⟨.multiLambda _ _ _, rfl⟩, _ => fun e => nomatch e
  | _, .inl ⟨.substitute _ _, rfl⟩, args => args.1 (TypeModel.Valuation.nil.cons (args.2.1 TypeModel.Valuation.nil))
  | _, .inl ⟨.collection _ _ _, rfl⟩, _ => ()
  | _, .inr (.mk i), _ => nomatch i

/-- The model. -/
def model (V : Type) : TypeModel (Sig V) := ⟨fun s => values s.expr, operation⟩

/-- A term of the page in this model. -/
abbrev Tm {V : Type} (Γ : List (Ty withoutNonempty.H V)) (a : Ty withoutNonempty.H V) := T (noNames V) Γ a

/-- Values for the variables of a context. -/
abbrev Point (Γ : List (Ty withoutNonempty.H V)) := TypeModel.Valuation (fun s : Ty withoutNonempty.H V => values s.expr) Γ

variable {Γ : List (Ty withoutNonempty.H V)} {a b : Ty withoutNonempty.H V} (ρ : Point Γ)

theorem eval_comb (f : Tm Γ (fn a b)) (x : Tm Γ a) :
    (model V).eval (Comb f x) ρ = ((model V).eval f ρ : values a.expr → values b.expr) ((model V).eval x ρ) := by
  kernel_rfl

theorem eval_abs (t : Tm (a :: Γ) b) :
    (model V).eval (Abs t) ρ =
      (fun x => (model V).eval t (TypeModel.Valuation.cons x ρ) : values a.expr → values b.expr) := by
  kernel_rfl

theorem eval_equation (s t : Tm Γ a) :
    ((model V).eval (Comb (Comb (Equal a) s) t) ρ : Prop) = ((model V).eval s ρ = (model V).eval t ρ) := by
  kernel_rfl

/-- A judgment is true if its proposition is true, or its two terms have the same value. -/
def Holds : J (noNames V) Γ → Prop
  | ⟨⟨.inl ⟨0, _⟩, _⟩, args⟩ => ((model V).evalArgs args ρ).1 TypeModel.Valuation.nil
  | ⟨⟨.inl ⟨1, _⟩, _⟩, args⟩ => ((model V).evalArgs args ρ).1 TypeModel.Valuation.nil =
      ((model V).evalArgs args ρ).2.1 TypeModel.Valuation.nil
  | _ => True

theorem holds_theorem (p : Tm Γ bool) : Holds ρ («theorem» p) = ((model V).eval p ρ : Prop) := by kernel_rfl

theorem holds_equal (s t : Tm Γ a) : Holds ρ (equal s t) = ((model V).eval s ρ = (model V).eval t ρ) := by kernel_rfl

theorem holds_weaken (x : values a.expr) : (j : J (noNames V) Γ) →
    Holds (TypeModel.Valuation.cons x ρ) (show J (noNames V) ([a] ++ Γ) from HypotheticalJudgments.JudgmentAt.weaken [a] j) =
      Holds ρ j
  | ⟨⟨.inl ⟨0, _⟩, _⟩, args⟩ => kernel! (congrArg (fun values => values.1 TypeModel.Valuation.nil)
      ((model V).evalArgs_rename (Γ := Γ) (Δ := a :: Γ) (fun _ x => .succ x) args (TypeModel.Valuation.cons x ρ)))
  | ⟨⟨.inl ⟨1, _⟩, _⟩, args⟩ => kernel! (congrArg
      (fun values => values.1 TypeModel.Valuation.nil = values.2.1 TypeModel.Valuation.nil)
      ((model V).evalArgs_rename (Γ := Γ) (Δ := a :: Γ) (fun _ x => .succ x) args (TypeModel.Valuation.cons x ρ)))
  | ⟨⟨.inr _, _⟩, _⟩ => rfl

/-- A sequent is true if its conclusion is true at all values of its variables at which its hypotheses are. -/
def Valid (q : Query (Judged withoutNonempty) (noNames V)) : Prop :=
  ∀ ρ : Point q.context, (∀ j ∈ q.hypotheses, Holds ρ j) → Holds ρ q.conclusion

theorem below_holds {hs : Facts (Judged withoutNonempty) (noNames V) Γ} (given : ∀ j ∈ hs, Holds ρ j)
    (x : values a.expr) : ∀ j ∈ FamilyFormation.below a hs, Holds (TypeModel.Valuation.cons x ρ) j := by
  intro j mem
  obtain ⟨i, original, rfl⟩ := List.mem_map.mp mem
  exact (holds_weaken ρ x i).symm ▸ given i original

variable [DecidableEq V] (C : GuardedPremises.Interpretation (noNames V))

/-- **The other nine inferences hold in the model.** -/
theorem nine_hold : ∀ r ∈ (core withoutNonempty).eraseIdx 2, r.Holds (noNames V) C Valid := by
  simp only [core, List.eraseIdx, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨fun Ω σ θ hs => (mkEq_use hs σ θ).mpr ?_, fun Ω σ θ hs => (destEq_use hs σ θ).mpr ?_,
    fun Ω σ θ hs => (refl_use hs σ θ).mpr ?_, fun Ω σ θ hs => (trans_use hs σ θ).mpr ?_,
    fun Ω σ θ hs => (mkComb_use hs σ θ).mpr ?_, fun Ω σ θ hs => (abs_use hs σ θ).mpr ?_,
    fun Ω σ θ hs => (beta_use hs σ θ).mpr ?_, fun Ω σ θ hs => (eqMp_use hs σ θ).mpr ?_,
    fun Ω σ θ hs => (deductAntisym_use hs σ θ).mpr ?_⟩
  · intro h ρ given
    have h := h ρ given
    rw [holds_equal] at h
    rwa [holds_theorem, eval_equation]
  · intro h ρ given
    have h := h ρ given
    rw [holds_theorem, eval_equation] at h
    rwa [holds_equal]
  · intro _ ρ _
    rw [holds_equal]
  · intro h ρ given
    have first := h.1 ρ given
    have second := h.2 ρ given
    rw [holds_equal] at first second ⊢
    exact first.trans second
  · intro h ρ given
    have first := h.1 ρ given
    have second := h.2 ρ given
    rw [holds_equal] at first second ⊢
    rw [eval_comb, eval_comb]
    exact congr first second
  · intro h ρ given
    rw [holds_equal, eval_abs, eval_abs]
    funext x
    have h := h (TypeModel.Valuation.cons x ρ) (below_holds ρ given x)
    rwa [holds_equal] at h
  · intro _ ρ _
    rw [holds_equal, eval_comb, eval_abs]
    exact ((model V).eval_inst _ _ ρ).symm
  · intro h ρ given
    have first := h.1 ρ given
    have second := h.2 ρ given
    rw [holds_equal] at first
    rw [holds_theorem] at second ⊢
    exact cast first second
  · intro h ρ given
    have first := h.1 ρ
    have second := h.2 ρ
    rw [holds_equal]
    refine propext ⟨fun p => ?_, fun q => ?_⟩
    · have := second (List.forall_mem_cons.mpr ⟨(holds_theorem ρ _).mpr p, given⟩)
      rwa [holds_theorem] at this
    · have := first (List.forall_mem_cons.mpr ⟨(holds_theorem ρ _).mpr q, given⟩)
      rwa [holds_theorem] at this

/-- Two propositions, the first true and the second false. -/
def different (V : Type) : Point (V := V) [bool, bool] :=
  TypeModel.Valuation.cons (show Prop from True) (TypeModel.Valuation.cons (show Prop from False) TypeModel.Valuation.nil)

omit [DecidableEq V] in
/-- The sequent is false in the model: two functions on a type without elements are equal. -/
theorem constantFunctions_false (x : V) : ¬ Valid (constantFunctions (noNames V) (.param x)) := by
  intro valid
  have h : Holds (different V) (equal (.var .zero) (.var (.succ .zero))) := by
    refine valid (different V) (List.forall_mem_singleton.mpr ?_)
    refine cast (holds_theorem (different V) _).symm (cast (eval_equation (different V) _ _).symm ?_)
    rw [eval_abs, eval_abs]
    exact funext fun e : Empty => e.elim
  rw [holds_equal] at h
  exact cast (h : True = False) trivial

end EmptyType

/-- With NONEMPTY the page derives it, as HOL Light's kernel does: both functions are applied to a new variable, which
the conclusion does not mention. -/
theorem constant_functions {V : Type} [DecidableEq V] (B : Frame (Constructor.signature (Terms primitive) V))
    (C : GuardedPremises.Interpretation B) (a : Ty primitive.H V) :
    FamilyFormation.Derives (signature primitive) B C (constantFunctions B a) := by
  have closed : Closed (FamilyFormation.Derives (signature primitive) B C) :=
    derives_closed (further := []) (inferences_read.trans (congrArg Except.ok (List.append_nil _).symm))
  let hs : Facts (Judged primitive) B [bool, bool] :=
    [«theorem» (Comb (Comb (Equal (fn a bool)) (Abs (.var (.succ .zero)))) (Abs (.var (.succ (.succ .zero)))))]
  have given : FamilyFormation.Derives (signature primitive) B C ⟨[a, bool, bool], FamilyFormation.below a hs,
      equal (Abs (a := a) (.var (.succ (.succ .zero)))) (Abs (.var (.succ (.succ (.succ .zero)))))⟩ :=
    closed.destEq _ _ _ (kernel! (closed.hypothesis (Ω := [a, bool, bool]) (hs := FamilyFormation.below a hs)
      (List.mem_map_of_mem (List.mem_singleton_self _))))
  have applied := closed.mkComb _ _ _ _ _ given (closed.refl _ (.var .zero))
  have left := closed.beta (FamilyFormation.below a hs) (a := a) (b := bool) (.var (.succ (.succ .zero))) (.var .zero)
  have right := closed.beta (FamilyFormation.below a hs) (a := a) (b := bool) (.var (.succ (.succ (.succ .zero)))) (.var .zero)
  have equal := closed.trans _ _ _ _ (closed.symm left) (closed.trans _ _ _ _ applied right)
  exact closed.destEq _ _ _ (closed.nonempty hs a _ (kernel! (closed.mkEq _ _ _ equal)))

/-- **Without NONEMPTY it does not**, if nothing is known of the type. -/
theorem nonempty_needed {V : Type} [DecidableEq V] (C : GuardedPremises.Interpretation (EmptyType.noNames V)) (x : V) :
    ¬ FamilyFormation.Derives (signature withoutNonempty) (EmptyType.noNames V) C
      (constantFunctions (EmptyType.noNames V) (.param x)) := by
  intro derived
  exact EmptyType.constantFunctions_false x ((FamilyFormation.derives_iff_readings withoutNonempty_read _ C _).mp derived
    EmptyType.Valid (fun mem _ given => given _ mem) (EmptyType.nine_hold C))

end Primitive
end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
