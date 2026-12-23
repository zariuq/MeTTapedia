module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.NamesAsTerms

/-!
# Values with unknowns of their own

The unknowns of an inference can get values that have unknowns themselves, and these get values in turn. Everything can
also be done at once (`act_act`), and `filled` gives the values that result.

Judgments are read in the same way: the conclusion of an inference at values with unknowns, read at values of these
unknowns, is the conclusion at the values that result (`supply_answer`), and so is every judgment of its premises, below
their binders (`supply_read`).
-/

@[expose] public section

set_option autoImplicit false

/-! ## Values with unknowns of their own -/

namespace Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment
open ContextualAssignment (joinSub weakenSub weakenSub_comp joinSub_ambient joinSub_liftSub)

section
variable {S : Signature} {V W X : Type} {d : V → MetaArity S} {e : W → MetaArity S} {f : X → MetaArity S}
  {Γ Δ Ω Θ Λ : Ctx S} (θ : OpenAssignment e f Ω)

/-- **Values with unknowns of their own**, once these have the values `θ`. `κ` and `ρ` say what becomes of the variables
of the two contexts. -/
def filled (ρ : Sub (signature S f) Ω Δ) (κ : Sub (signature S f) Γ Δ) (η : OpenAssignment d e Γ) :
    OpenAssignment d f Δ :=
  fun i => act θ (weakenSub (S := signature S f) (d i).1 ρ) (liftSub κ (d i).1) (η i)

/-- Weakening can be done before or after the unknowns get their values. -/
theorem act_weakenSub (ρ : Sub (signature S f) Ω Λ) (κ : Sub (signature S f) Θ Λ) (bs : Ctx S)
    (δ : Sub (signature S e) Γ Θ) :
    (fun s v => act θ (weakenSub (S := signature S f) bs ρ) (liftSub κ bs)
        (weakenSub (S := signature S e) bs δ s v)) =
      weakenSub (S := signature S f) bs (fun s v => act θ ρ κ (δ s v)) := by
  funext s v
  refine (act_rename θ _ _ _ _).trans (Eq.trans ?_
    (rename_act θ ρ κ (fun _ w => weakenVar (S := signature S f) bs w) (δ s v)).symm)
  refine congrArg (fun κ' => act θ (weakenSub (S := signature S f) bs ρ) κ' (δ s v))
    (funext fun s => funext fun v => ?_)
  refine Eq.trans ?_ (ContextualAssignment.liftSub_weakenVar (S := signature S f) κ bs s v)
  exact congrArg (liftSub κ bs s) ((DerivedSigMor.weakenVar_signature e bs v).trans
    (DerivedSigMor.weakenVar_signature f bs v).symm)

/-- A function of the values of a joined substitution. -/
theorem act_joinSub (ρ : Sub (signature S f) Ω Λ) (κ : Sub (signature S f) Θ Λ) : ∀ {bs : Ctx S}
    (arguments : Sub (signature S e) bs Θ) (δ : Sub (signature S e) Γ Θ),
    (fun s v => act θ ρ κ (joinSub arguments δ s v)) =
      joinSub (fun s v => act θ ρ κ (arguments s v)) (fun s v => act θ ρ κ (δ s v))
  | [], _, _ => rfl
  | _ :: bs, arguments, δ => by
      funext s v
      cases v with
      | zero => rfl
      | succ w => exact congrFun (congrFun (act_joinSub ρ κ (fun r v => arguments r (.succ v)) δ) s) w

/-- A joined substitution, at the variables of the second context. -/
theorem bind_joinSub_weakenSub {bs : Ctx S} (arguments : Sub (signature S f) bs Λ) (μ : Sub (signature S f) Δ Λ)
    (ρ : Sub (signature S f) Ω Δ) :
    (fun s v => bind (joinSub arguments μ) (weakenSub (S := signature S f) bs ρ s v)) = fun s v => bind μ (ρ s v) := by
  funext s v
  refine (bind_rename _ _ (ρ s v)).trans (congrArg (fun κ => bind κ (ρ s v)) ?_)
  exact funext fun s => funext fun v => joinSub_ambient (S := signature S f) bs arguments μ s v

variable (ρ : Sub (signature S f) Ω Δ) (κ : Sub (signature S f) Γ Δ) (η : OpenAssignment d e Γ)

mutual
/-- **An instance of an instance is an instance**: the unknowns of a schema get values with unknowns of their own, and
these get values. Everything can also be done at once. -/
theorem act_act : ∀ {Ξ Θ Λ : Ctx S} {s : S.Srt} {δ : Sub (signature S e) Γ Θ} (ξ : Sub (signature S e) Ξ Θ)
    {ρ' : Sub (signature S f) Ω Λ} {κ' : Sub (signature S f) Θ Λ} {μ : Sub (signature S f) Δ Λ}
    (_ : (fun s v => bind μ (ρ s v)) = ρ') (_ : (fun s v => bind μ (κ s v)) = fun s v => act θ ρ' κ' (δ s v))
    (t : Term (signature S d) Ξ s),
    act θ ρ' κ' (act η δ ξ t) = act (filled θ ρ κ η) μ (fun s v => act θ ρ' κ' (ξ s v)) t
  | _, _, _, _, _, _, _, _, _, _, _, .var _ => rfl
  | _, _, _, _, _, ξ, _, _, _, outer, inner, .op (.inl o) xs =>
      congrArg (Term.op (S := signature S f) (.inl o)) (actArgs_act ξ outer inner xs)
  | _, _, _, _, _, ξ, _, _, μ, outer, inner, .op (.inr (.mk i)) xs => by
      refine (act_bind θ _ _ _ (η i)).trans (Eq.trans ?_ (bind_act θ _ _ _ (η i)).symm)
      refine congrArg₂ (fun ρ κ => act θ ρ κ (η i)) ?_ ?_
      · exact ((bind_joinSub_weakenSub _ μ ρ).trans outer).symm
      · refine (act_joinSub θ _ _ _ _).trans (Eq.trans ?_ (joinSub_liftSub κ (d i).1 _ μ).symm)
        refine congrArg₂ joinSub ?_ inner.symm
        funext s v
        refine (Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.argsToSub_actArgs θ _ _ _ _ s v).symm.trans
          ?_
        exact congrArg (fun ys => argsToSub (S := signature S f) ys s v) (actArgs_act ξ outer inner xs)

theorem actArgs_act : ∀ {as : List (MetaArity S)} {Ξ Θ Λ : Ctx S} {δ : Sub (signature S e) Γ Θ}
    (ξ : Sub (signature S e) Ξ Θ) {ρ' : Sub (signature S f) Ω Λ} {κ' : Sub (signature S f) Θ Λ}
    {μ : Sub (signature S f) Δ Λ} (_ : (fun s v => bind μ (ρ s v)) = ρ')
    (_ : (fun s v => bind μ (κ s v)) = fun s v => act θ ρ' κ' (δ s v)) (xs : Args (signature S d) as Ξ),
    actArgs θ ρ' κ' (actArgs η δ ξ xs) = actArgs (filled θ ρ κ η) μ (fun s v => act θ ρ' κ' (ξ s v)) xs
  | _, _, _, _, _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, δ, ξ, ρ', κ', μ, outer, inner, .cons (bs := bs) x xs => by
      have first := act_act (liftSub ξ bs)
        (δ := weakenSub (S := signature S e) bs δ) (ρ' := weakenSub (S := signature S f) bs ρ') (κ' := liftSub κ' bs)
        (μ := weakenSub (S := signature S f) bs μ)
        ((weakenSub_comp (S := signature S f) ρ μ bs).trans (congrArg _ outer))
        ((weakenSub_comp (S := signature S f) κ μ bs).trans
          ((congrArg _ inner).trans (act_weakenSub θ ρ' κ' bs δ).symm)) x
      refine congrArg₂ Args.cons (first.trans ?_) (actArgs_act ξ outer inner xs)
      exact congrArg (fun ξ' => act (filled θ ρ κ η) (weakenSub (S := signature S f) bs μ) ξ' x)
        (funext fun s => funext fun v => act_lift θ ρ' κ' ξ bs s v)
end
end

end Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub weakenSub weakenSub_comp joinSub_liftSub joinSub_prefix
  joinSub_ambient)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act actArgs filled act_weakenSub actArgs_act
  bindArgs_actArgs actArgs_bindArgs actArgs_renameArgs bind_joinSub_weakenSub)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise)
open SortInstantiation (arities change atContext)
open GuardedPremises (Local Facts Query unit empty liftCaller supply request)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open FamilyFormation (DerivesWith Instances derivesWith_closed)

variable {H : Sorts} {U V : Type}

/-! ## Judgments -/

section Judgments
variable {cs : Schemes H Constructor} {rs : Schemes H Relation} {F G : Frame (Constructor.signature cs V)}
  {Γ Γ' Δ Ω : List (Ty H V)} (η : OpenAssignment F.arity G.arity Ω)

theorem bind_unit (ρ : Local G Ω Δ) : (fun s v => bind (unit G) (ρ s v)) = ρ :=
  funext fun _ => funext fun _ => bind_id _

/-- A substitution in a judgment can be made in the values of its variables. -/
theorem supply_moved (ρ : Local G Ω Δ) (κ : Local G Γ Δ) (δ : Local F Γ' Γ) (j : JudgmentAt (arities cs rs V) F Γ') :
    supply η ρ κ (moved δ j) = supply η ρ (fun s v => act η ρ κ (δ s v)) j :=
  congrArg (JudgmentAt.mk j.head) (actArgs_bindArgs η ρ κ δ j.arguments)

/-- A substitution in a judgment that is read can be made in what is supplied. -/
theorem moved_supply {Δ' : List (Ty H V)} (μ : Local G Δ Δ') (ρ : Local G Ω Δ) (κ : Local G Γ Δ)
    (j : JudgmentAt (arities cs rs V) F Γ) :
    moved μ (supply η ρ κ j) = supply η (fun s v => bind μ (ρ s v)) (fun s v => bind μ (κ s v)) j :=
  congrArg (JudgmentAt.mk j.head) (bindArgs_actArgs η ρ κ μ j.arguments)

/-- A judgment that is weakened and then read is read and then weakened. -/
theorem supply_weaken (ρ : Local G Ω Δ) (κ : Local G Γ Δ) (bs : List (Ty H V)) (j : JudgmentAt (arities cs rs V) F Γ) :
    supply η (weakenSub (S := ParameterTerms cs G) bs ρ) (liftSub κ bs) (j.weaken bs) = (supply η ρ κ j).weaken bs := by
  rw [weaken_eq, weaken_eq, renamed_eq_moved (B := G), moved_supply]
  refine congrArg (JudgmentAt.mk j.head) ((actArgs_renameArgs η _ _ _ _).trans ?_)
  refine congrArg₂ (fun ρ' κ' => actArgs η ρ' κ' j.arguments) ?_ (funext fun s => funext fun v => ?_)
  · exact funext fun s => funext fun v => (bind_var_eq_rename _ (ρ s v)).symm
  · refine Eq.trans ?_ ((ContextualAssignment.liftSub_weakenVar (S := ParameterTerms cs G) κ bs s v).trans
      (bind_var_eq_rename _ (κ s v)).symm)
    exact congrArg (liftSub κ bs s) ((DerivedSigMor.weakenVar_signature (U := Constructor.signature cs V) F.arity
      bs v).trans (DerivedSigMor.weakenVar_signature (U := Constructor.signature cs V) G.arity bs v).symm)

section Inferences
variable {A : Frame (Constructor.signature cs U)} (σ : U → Ty H V)
  (θ : OpenAssignment ((change cs rs σ).frame A).arity F.arity Γ) (ρ : Local G Ω Δ) (κ : Local G Γ Δ)

/-- **The conclusion of an inference, read at values with unknowns, is the conclusion at the values that result.** -/
theorem supply_answer (j : JudgmentAt (arities cs rs U) A []) :
    supply η ρ κ (answer σ θ j) = answer σ (filled η ρ κ θ) j := by
  refine congrArg (JudgmentAt.mk (atContext σ j).head) ?_
  refine (actArgs_act η ρ κ θ (δ := unit F) (empty F) (bind_unit ρ) (bind_unit κ) (atContext σ j).arguments).trans ?_
  exact congrArg (fun κ' => actArgs (filled η ρ κ θ) (unit G) κ' (atContext σ j).arguments)
    (funext fun _ => funext fun v => nomatch v)

/-- **So are the judgments of a premise**, below its binders. -/
theorem supply_read (bs : List (Ty H U)) (j : JudgmentAt (arities cs rs U) A (bs ++ [])) :
    supply η (weakenSub (S := ParameterTerms cs G) (bs.map (Ty.subst σ)) ρ) (liftSub κ (bs.map (Ty.subst σ)))
      (read σ θ bs j) = read σ (filled η ρ κ θ) bs j := by
  have outer : (fun s v => bind (liftCaller (bs.map (Ty.subst σ)) (unit G)) (ρ s v)) =
      weakenSub (S := ParameterTerms cs G) (bs.map (Ty.subst σ)) ρ :=
    (weakenSub_comp (S := ParameterTerms cs G) ρ (unit G) _).trans (congrArg _ (bind_unit ρ))
  have inner : (fun s v => bind (liftCaller (bs.map (Ty.subst σ)) (unit G)) (κ s v)) = fun s v =>
      act η (weakenSub (S := ParameterTerms cs G) (bs.map (Ty.subst σ)) ρ) (liftSub κ (bs.map (Ty.subst σ)))
        (liftCaller (bs.map (Ty.subst σ)) (unit F) s v) :=
    ((weakenSub_comp (S := ParameterTerms cs G) κ (unit G) _).trans (congrArg _ (bind_unit κ))).trans
      (act_weakenSub η ρ κ (bs.map (Ty.subst σ)) (unit F)).symm
  refine (congrArg (JudgmentAt.mk (j.head.subst σ)) (actArgs_act η ρ κ θ (unit F) outer inner
    (mapped σ (image σ bs) j).arguments)).trans ?_
  exact supply_agree σ (filled η ρ κ θ) (liftCaller (bs.map (Ty.subst σ)) (unit G)) (image σ bs) (image σ bs)
    (liftSub κ (bs.map (Ty.subst σ))) (unit G) (image_lift σ κ bs) j
end Inferences

/-! ## Premises -/

/-- Every variable of a context without a rest is one of its variables. -/
theorem joinSub_whole {S : Mettapedia.OSLF.Binding.Signature} {Δ : Ctx S} : ∀ {bs : Ctx S} (f : Sub S (bs ++ []) Δ)
    (e : Sub S [] Δ), joinSub (fun s v => f s (injPrefix bs v)) e = f
  | [], _, _ => funext fun _ => funext fun v => nomatch v
  | _ :: bs, f, e => funext fun s => funext fun v => match v with
    | .zero => rfl
    | .succ w => congrFun (congrFun (joinSub_whole (bs := bs) (fun r v => f r (.succ v)) e) s) w

variable (ρ : Local G Ω Δ) (κ : Local G Γ Δ)

/-- What is supplied to a judgment of a premise, where the premise is used at the values `δ` of its binders. -/
def suppliedAtBinders {bs : List (Ty H V)} (δ : Local F (bs ++ []) Γ) : Local G (bs ++ Ω) Δ :=
  joinSub (S := ParameterTerms cs G) (fun s v => act η ρ κ (δ s (injPrefix (S := ParameterTerms cs G) bs v))) ρ

/-- **A premise at values of its binders is an instance of what the premise asks.** -/
theorem moved_supplied {bs : List (Ty H V)} (δ : Local F (bs ++ []) Γ) (j : JudgmentAt (arities cs rs V) F (bs ++ [])) :
    moved (suppliedAtBinders η ρ κ δ) (supply η (liftCaller bs (unit G)) (liftSub (empty G) bs) j) =
      supply η ρ κ (moved δ j) := by
  rw [moved_supply, supply_moved]
  refine congrArg₂ (fun ρ' κ' => supply η ρ' κ' j) ?_ ?_
  · exact bind_joinSub_weakenSub (f := G.arity) _ ρ (unit G)
  · refine (joinSub_liftSub (S := ParameterTerms cs G) (empty G) bs _ ρ).trans ?_
    exact joinSub_whole (S := ParameterTerms cs G) (fun s v => act η ρ κ (δ s v)) _

/-- Hypotheses of the caller are found among the variables of the caller. -/
theorem moved_supplied_weaken {bs : List (Ty H V)} (δ : Local F (bs ++ []) Γ) (h : JudgmentAt (arities cs rs V) G Ω) :
    moved (suppliedAtBinders η ρ κ δ) (h.weaken bs) = moved ρ h := by
  rw [weaken_eq, moved_renamed]
  exact congrArg (moved · h) (funext fun s => funext fun v => joinSub_ambient (S := ParameterTerms cs G) bs _ ρ s v)
end Judgments
end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
