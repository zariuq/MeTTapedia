module

public import Mettapedia.Logic.HOL.Henkin1950.CanonicalModel

@[expose] public section

namespace Mettapedia.Logic.HOL.Henkin1950

open Mettapedia.Logic.HOL

/-!
Semantic versions of selected p. 85 "quoted results" from Leon Henkin,
"Completeness in the Theory of Types", *The Journal of Symbolic Logic* 15(2),
1950, pp. 81–91 (derived results 13–30, Axiom 10 functional extensionality, and
Axiom 11 description/choice `ι`; see also Peter B. Andrews, *An Introduction to
Mathematical Logic and Type Theory*, 2nd ed., 2002, Ch. 5).

These are kept separate from `DerivedResults.lean`, which records the fragment
already available as actual derivations in the extensional overlay.
-/

/-- Universal closure of a predicate term. -/
def allOf {Γ : Ctx Atom} {α : HTy} (p : Term Γ (Pred α)) : Formula Γ :=
  .all (.app (weaken (Base := Atom) (Const := Primitive) (σ := α) p) (.var .vz))

/-- Predicate complement as a term. -/
def complementPred {Γ : Ctx Atom} {α : HTy} (p : Term Γ (Pred α)) : Term Γ (Pred α) :=
  .lam (.not (.app (weaken (Base := Atom) (Const := Primitive) (σ := α) p) (.var .vz)))

/-- Pointwise equality predicate between two function terms. -/
def pointwiseEqPred {Γ : Ctx Atom} {α β : HTy}
    (f g : Term Γ (β ⇒ α)) : Term Γ (Pred β) :=
  .lam
    (.eq
      (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) f) (.var .vz))
      (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) g) (.var .vz)))

/-- Pointwise disequality predicate between two function terms. -/
def pointwiseNePred {Γ : Ctx Atom} {α β : HTy}
    (f g : Term Γ (β ⇒ α)) : Term Γ (Pred β) :=
  complementPred (pointwiseEqPred f g)

/-- The sole predicate variable in context `[Pred α]`. -/
def topPred {α : HTy} : Term [Pred α] (Pred α) := .var .vz

/-- The older function variable in context `[β ⇒ α, β ⇒ α]`. -/
def firstFun {α β : HTy} : Term [β ⇒ α, β ⇒ α] (β ⇒ α) := .var (.vs .vz)

/-- The newer function variable in context `[β ⇒ α, β ⇒ α]`. -/
def secondFun {α β : HTy} : Term [β ⇒ α, β ⇒ α] (β ⇒ α) := .var .vz

/-- Existential pointwise-disequality for two function terms. -/
def exPointwiseNe {Γ : Ctx Atom} {α β : HTy}
    (f g : Term Γ (β ⇒ α)) : Formula Γ :=
  let q := pointwiseNePred f g
  .ex (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) q) (.var .vz))

/-- Equality at the `ι`-chosen point of the pointwise-disequality predicate
for two function terms. -/
def eqAtIotaPointwiseNe {Γ : Ctx Atom} {α β : HTy}
    (f g : Term Γ (β ⇒ α)) : Formula Γ :=
  let q := pointwiseNePred f g
  .eq
    (.app f (iotaTerm q))
    (.app g (iotaTerm q))

/-- Henkin's quoted result 22 as an open formula. -/
def derived22 {α β : HTy} : Formula [β ⇒ α, β ⇒ α] :=
  imp
    (eqAtIotaPointwiseNe
      (firstFun (α := α) (β := β))
      (secondFun (α := α) (β := β)))
    (eq (firstFun (α := α) (β := β)) (secondFun (α := α) (β := β)))

/-- Henkin's quoted result 28 as an open formula. -/
def derived28 {α : HTy} : Formula [Pred α] :=
  let q := complementPred (topPred (α := α))
  imp
    (.app (topPred (α := α)) (iotaTerm q))
    (allOf (topPred (α := α)))

@[simp] theorem weaken_complementPred
    {Γ : Ctx Atom} {α σ : HTy} (p : Term Γ (Pred α)) :
    weaken (Base := Atom) (Const := Primitive) (σ := σ) (complementPred p) =
      complementPred (weaken (Base := Atom) (Const := Primitive) (σ := σ) p) := by
  unfold complementPred weaken
  apply congrArg Term.lam
  apply congrArg Term.not
  apply congrArg (fun q => Term.app q (.var .vz))
  simpa [weaken] using
    (rename_lift_weaken (Base := Atom) (Const := Primitive) (σ := α)
      (ρ := Rename.weaken (Base := Atom) (Γ := Γ) (σ := σ)) (t := p))

@[simp] theorem weaken_pointwiseEqPred
    {Γ : Ctx Atom} {α β σ : HTy} (f g : Term Γ (β ⇒ α)) :
    weaken (Base := Atom) (Const := Primitive) (σ := σ) (pointwiseEqPred f g) =
      pointwiseEqPred
        (weaken (Base := Atom) (Const := Primitive) (σ := σ) f)
        (weaken (Base := Atom) (Const := Primitive) (σ := σ) g) := by
  unfold pointwiseEqPred weaken
  apply congrArg Term.lam
  apply congrArg₂ (fun a b => Term.eq a b)
  · apply congrArg (fun q => Term.app q (.var .vz))
    simpa [weaken] using
      (rename_lift_weaken (Base := Atom) (Const := Primitive) (σ := β)
        (ρ := Rename.weaken (Base := Atom) (Γ := Γ) (σ := σ)) (t := f))
  · apply congrArg (fun q => Term.app q (.var .vz))
    simpa [weaken] using
      (rename_lift_weaken (Base := Atom) (Const := Primitive) (σ := β)
        (ρ := Rename.weaken (Base := Atom) (Γ := Γ) (σ := σ)) (t := g))

@[simp] theorem weaken_pointwiseNePred
    {Γ : Ctx Atom} {α β σ : HTy} (f g : Term Γ (β ⇒ α)) :
    weaken (Base := Atom) (Const := Primitive) (σ := σ) (pointwiseNePred f g) =
      pointwiseNePred
        (weaken (Base := Atom) (Const := Primitive) (σ := σ) f)
        (weaken (Base := Atom) (Const := Primitive) (σ := σ) g) := by
  simp [pointwiseNePred]

/-! ### Shared β-reduction and canonical-truth combinators -/

private theorem subst_extend_app_weaken
    {Γ : Ctx Atom} {α β : HTy}
    (ρ : RepresentativeAssignment Γ)
    (h : Term Γ (β ⇒ α)) (t : Term Γ β) :
    subst (RepresentativeAssignment.extend ρ (closeTerm ρ t))
        (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) h) (.var .vz)
          : Term (β :: Γ) α) =
      subst ρ (.app h t : Term Γ α) := by
  have hWeaken :
      subst (RepresentativeAssignment.extend ρ (closeTerm ρ t))
          (weaken (Base := Atom) (Const := Primitive) (σ := β) h) =
        subst ρ h := by
    rw [weaken, subst_rename]
    apply subst_ext
    intro τ v
    simp [Rename.weaken, RepresentativeAssignment.extend]
  change Term.app (subst (RepresentativeAssignment.extend ρ (closeTerm ρ t))
      (weaken (Base := Atom) (Const := Primitive) (σ := β) h))
      (RepresentativeAssignment.extend ρ (closeTerm ρ t) .vz) =
    Term.app (subst ρ h) (subst ρ t)
  rw [hWeaken]
  rfl

private theorem closeFormula_lam_app_mem_iff
    {T : ClosedTheorySet} (hT : CompleteConsistentTheory T)
    {Γ : Ctx Atom} {α : HTy}
    (ρ : RepresentativeAssignment Γ)
    (body : Formula (α :: Γ)) (t : Term Γ α) (rhs : Sentence)
    (hBody : closeTerm (RepresentativeAssignment.extend ρ (closeTerm ρ t)) body = rhs) :
    closeFormula ρ (.app (.lam body) t) ∈ T ↔ rhs ∈ T := by
  have hInst :
      instantiate (Base := Atom) (closeTerm ρ t)
          (subst (Subst.lift (Base := Atom) (Const := Primitive) ρ) body) = rhs := by
    rw [instantiate_subst_lift (ρ := ρ) (t := closeTerm ρ t) (u := body), hBody]
  have hEq : TermEquivalent T (closeFormula ρ (.app (.lam body) t)) rhs := by
    refine extSetProvable_of_theorem (T := T) ?_
    have hbeta := ExtDerivation.beta (Const := Primitive)
      (Δ := ([] : List (ClosedFormula Primitive))) (closeTerm ρ t)
      (subst (Subst.lift (Base := Atom) (Const := Primitive) ρ) body)
    rw [hInst] at hbeta
    simpa [closeFormula, closeTerm, subst, eq, Subst.lift] using hbeta
  exact mem_iff_of_provablyEquivalent_prop hT (provablyEquivalent_of_termEquivalent_prop hEq)

private theorem cm_imp_iff (M : CanonicalClassModel) {Γ : Ctx Atom}
    (ν : M.Assignment Γ) (φ ψ : Formula Γ) :
    Holds M.T ν (imp φ ψ) ↔ (Holds M.T ν φ → Holds M.T ν ψ) :=
  holds_imp_iff (T := M.T) M.completeConsistent (ν := ν) (φ := φ) (ψ := ψ)

private theorem cm_imp_mp (M : CanonicalClassModel) {Γ : Ctx Atom}
    {ν : M.Assignment Γ} {φ ψ : Formula Γ}
    (hImp : Holds M.T ν (imp φ ψ)) (hφ : Holds M.T ν φ) :
    Holds M.T ν ψ :=
  holds_imp_mp (T := M.T) M.completeConsistent (ν := ν) (φ := φ) (ψ := ψ) hImp hφ

private theorem cm_not_iff (M : CanonicalClassModel) {Γ : Ctx Atom}
    (ν : M.Assignment Γ) (φ : Formula Γ) :
    Holds M.T ν (not φ) ↔ ¬ Holds M.T ν φ :=
  holds_not_iff_not_holds (T := M.T) M.completeConsistent (ν := ν) φ

private theorem cm_imp_bot_of_not (M : CanonicalClassModel) {Γ : Ctx Atom}
    {ν : M.Assignment Γ} {φ : Formula Γ} (h : ¬ Holds M.T ν φ) :
    Holds M.T ν (imp φ .bot) :=
  (cm_imp_iff M ν φ .bot).2 fun hφ => False.elim (h hφ)

private theorem cm_not_of_imp_bot (M : CanonicalClassModel) {Γ : Ctx Atom}
    {ν : M.Assignment Γ} {φ : Formula Γ} (h : Holds M.T ν (imp φ .bot)) :
    Holds M.T ν (not φ) :=
  (cm_not_iff M ν φ).2 fun hφ =>
    not_holds_bot (T := M.T) (ν := ν) M.completeConsistent (cm_imp_mp M h hφ)

/-- Closing an application of `pointwiseEqPred` is exactly closing the
corresponding equality-at-a-point formula. -/
theorem closeFormula_pointwiseEqPred_mem_iff_eq_mem
    {T : ClosedTheorySet}
    (hT : CompleteConsistentTheory T)
    (ρ : RepresentativeAssignment Γ)
    {α β : HTy}
    (f g : Term Γ (β ⇒ α)) (t : Term Γ β) :
    closeFormula ρ (.app (pointwiseEqPred f g) t) ∈ T ↔
      closeFormula ρ (.eq (.app f t) (.app g t)) ∈ T :=
  closeFormula_lam_app_mem_iff hT ρ _ t _ <|
    congrArg₂ (fun a b => Term.eq a b)
      (subst_extend_app_weaken ρ f t) (subst_extend_app_weaken ρ g t)

/-- Closing an application of the complement predicate amounts to closing the
negation of the original application. -/
theorem closeFormula_complementPred_mem_iff_not_mem
    {T : ClosedTheorySet}
    (hT : CompleteConsistentTheory T)
    (ρ : RepresentativeAssignment Γ)
    {α : HTy}
    (p : Term Γ (Pred α)) (t : Term Γ α) :
    closeFormula ρ (.app (complementPred p) t) ∈ T ↔
      closeFormula ρ (.app p t) ∉ T :=
  (closeFormula_lam_app_mem_iff hT ρ
      (.not (.app (weaken (Base := Atom) (Const := Primitive) (σ := α) p) (.var .vz))) t
      (.not (closeFormula ρ (.app p t)))
      (congrArg Term.not (subst_extend_app_weaken ρ p t))).trans
    (CompleteConsistentTheory.neg_mem_iff_not_mem hT)

/-- In the packaged canonical class model, the complement predicate behaves as
logical negation under any realizing representative substitution. -/
theorem denoteFormula_app_complementPred_iff_not
    (M : CanonicalClassModel)
    {ν : M.Assignment Γ}
    {ρ : RepresentativeAssignment Γ}
    (hρ : RepresentativeAssignment.Realizes M.T ρ ν)
    {α : HTy}
    (p : Term Γ (Pred α)) (t : Term Γ α) :
    M.denoteFormula ν (.app (complementPred p) t) ↔
      ¬ M.denoteFormula ν (.app p t) :=
  ((M.denoteFormula_iff_closeFormula_mem_of_realizes hρ (.app (complementPred p) t)).trans
    (closeFormula_complementPred_mem_iff_not_mem M.completeConsistent ρ p t)).trans
    (not_congr (M.denoteFormula_iff_closeFormula_mem_of_realizes hρ (.app p t)).symm)

/-- Applying `pointwiseEqPred` in the canonical class model is exactly
equality-at-a-point. -/
theorem denoteFormula_app_pointwiseEqPred_iff_eq
    (M : CanonicalClassModel)
    {ν : M.Assignment Γ}
    {ρ : RepresentativeAssignment Γ}
    (hρ : RepresentativeAssignment.Realizes M.T ρ ν)
    {α β : HTy}
    (f g : Term Γ (β ⇒ α)) (t : Term Γ β) :
    M.denoteFormula ν (.app (pointwiseEqPred f g) t) ↔
      M.denoteFormula ν (.eq (.app f t) (.app g t)) :=
  ((M.denoteFormula_iff_closeFormula_mem_of_realizes hρ (.app (pointwiseEqPred f g) t)).trans
    (closeFormula_pointwiseEqPred_mem_iff_eq_mem M.completeConsistent ρ f g t)).trans
    (M.denoteFormula_iff_closeFormula_mem_of_realizes hρ (.eq (.app f t) (.app g t))).symm

/-- Applying `pointwiseNePred` in the canonical class model is exactly
disequality-at-a-point. -/
theorem denoteFormula_app_pointwiseNePred_iff_not_eq
    (M : CanonicalClassModel)
    {ν : M.Assignment Γ}
    {ρ : RepresentativeAssignment Γ}
    (hρ : RepresentativeAssignment.Realizes M.T ρ ν)
    {α β : HTy}
    (f g : Term Γ (β ⇒ α)) (t : Term Γ β) :
    M.denoteFormula ν (.app (pointwiseNePred f g) t) ↔
      ¬ M.denoteFormula ν (.eq (.app f t) (.app g t)) :=
  (denoteFormula_app_complementPred_iff_not M hρ (pointwiseEqPred f g) t).trans
    (not_congr (denoteFormula_app_pointwiseEqPred_iff_eq M hρ f g t))

/-- Quoted result 28 already holds in the packaged canonical description model,
for any predicate term in any context. -/
theorem denoteFormula_derived28_general
    {Γ : Ctx Atom} {α : HTy}
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (p : Term Γ (Pred α)) :
    M.toCanonicalClassModel.denoteFormula ν
      (imp
        (.app p (iotaTerm (complementPred p)))
        (allOf p) : Formula Γ) := by
  rw [M.toCanonicalClassModel.denoteFormula_imp_iff]
  intro hpChoice
  change M.toCanonicalClassModel.denoteFormula ν
      (.all (.app (weaken (Base := Atom) (Const := Primitive) (σ := α) p) (.var .vz)))
  rw [M.toCanonicalClassModel.denoteFormula_all_iff]
  intro x
  by_cases hpx :
      M.toCanonicalClassModel.denoteFormula (ClassAssignment.extend ν x)
        (.app (weaken (Base := Atom) (Const := Primitive) (σ := α) p) (.var .vz))
  · exact hpx
  · have hComplementWitness :
        M.toCanonicalClassModel.denoteFormula (ClassAssignment.extend ν x)
          (.app (weaken (Base := Atom) (Const := Primitive) (σ := α) (complementPred p))
            (.var .vz)) := by
      simpa using
        (denoteFormula_app_complementPred_iff_not M.toCanonicalClassModel
          (hρ := ClassAssignment.chooseRepresentatives_realizes (ClassAssignment.extend ν x))
          (weaken (Base := Atom) (Const := Primitive) (σ := α) p)
          (.var .vz : Term (α :: Γ) α)).2 hpx
    have hEx :=
      (M.toCanonicalClassModel.denoteFormula_ex_iff (ν := ν) _).2 ⟨x, hComplementWitness⟩
    have hComplementChoice :=
      (M.toCanonicalClassModel.denoteFormula_imp_iff (ν := ν) _ _).1
        (M.denoteFormula_description_instance ν (complementPred p)) hEx
    exact False.elim
      ((denoteFormula_app_complementPred_iff_not M.toCanonicalClassModel
        (hρ := ClassAssignment.chooseRepresentatives_realizes ν)
        p (iotaTerm (complementPred p))).1 hComplementChoice hpChoice)

/-- Canonical-description-model instance of quoted result 28. -/
theorem derived28_denoteFormula_inCanonicalDescriptionModel
    {α : HTy}
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    (ν : M.toCanonicalClassModel.Assignment [Pred α]) :
    M.toCanonicalClassModel.denoteFormula ν (derived28 (α := α)) := by
  simpa [derived28] using denoteFormula_derived28_general M ν (topPred (α := α))

/-- Quoted result 28 now also has a representative-free canonical membership
form in the packaged canonical description model. -/
theorem derived28_closeFormula_mem_inCanonicalDescriptionModel
    {α : HTy}
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    (ν : M.toCanonicalClassModel.Assignment [Pred α]) :
    ClassAssignment.closeFormula ν (derived28 (α := α)) ∈ M.T := by
  simpa [CanonicalClassModel.denoteFormula, CanonicalFrame.denoteFormula, Holds] using
    derived28_denoteFormula_inCanonicalDescriptionModel (M := M) ν

/-- Representative-independent closed-theory form of quoted result 28 in the
packaged canonical description model. -/
theorem derived28_closeFormula_mem_of_realizes_inCanonicalDescriptionModel
    {α : HTy}
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {ν : M.toCanonicalClassModel.Assignment [Pred α]}
    {ρ : RepresentativeAssignment [Pred α]}
    (hρ : RepresentativeAssignment.Realizes M.T ρ ν) :
    closeFormula ρ (derived28 (α := α)) ∈ M.T :=
  (M.toCanonicalClassModel.denoteFormula_iff_closeFormula_mem_of_realizes hρ _).mp
    (derived28_denoteFormula_inCanonicalDescriptionModel (M := M) ν)

/-- Canonical-truth form of pointwise equality at a chosen argument. -/
theorem holds_app_pointwiseEqPred_iff_holds_eq
    (M : CanonicalClassModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.Assignment Γ)
    (f g : Term Γ (β ⇒ α)) (t : Term Γ β) :
    Holds M.T ν (.app (pointwiseEqPred f g) t) ↔
      Holds M.T ν (.eq (.app f t) (.app g t) : Formula Γ) := by
  simpa [CanonicalClassModel.denoteFormula, CanonicalFrame.denoteFormula] using
    (denoteFormula_app_pointwiseEqPred_iff_eq M
      (hρ := ClassAssignment.chooseRepresentatives_realizes ν) f g t)

/-- Canonical-truth form of pointwise disequality at a chosen argument. -/
theorem holds_app_pointwiseNePred_iff_not_holds_eq
    (M : CanonicalClassModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.Assignment Γ)
    (f g : Term Γ (β ⇒ α)) (t : Term Γ β) :
    Holds M.T ν (.app (pointwiseNePred f g) t) ↔
      ¬ Holds M.T ν (.eq (.app f t) (.app g t) : Formula Γ) := by
  simpa [CanonicalClassModel.denoteFormula, CanonicalFrame.denoteFormula] using
    (denoteFormula_app_pointwiseNePred_iff_not_eq M
      (hρ := ClassAssignment.chooseRepresentatives_realizes ν) f g t)

private theorem cm_pointwiseEq_atClass_iff
    (M : CanonicalClassModel) {Γ : Ctx Atom} {α β : HTy}
    (ν : M.Assignment Γ) (f g : Term Γ (β ⇒ α)) (c : M.Carrier β) :
    Holds M.T (ClassAssignment.extend ν c)
        (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) (pointwiseEqPred f g))
          (.var .vz) : Formula (β :: Γ)) ↔
      Holds M.T (ClassAssignment.extend ν c)
        (.eq
          (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) f) (.var .vz))
          (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) g) (.var .vz))
          : Formula (β :: Γ)) := by
  rw [weaken_pointwiseEqPred]
  exact holds_app_pointwiseEqPred_iff_holds_eq M (ClassAssignment.extend ν c)
    (weaken f) (weaken g) (.var .vz)

private theorem cm_pointwiseNe_atClass_iff
    (M : CanonicalClassModel) {Γ : Ctx Atom} {α β : HTy}
    (ν : M.Assignment Γ) (f g : Term Γ (β ⇒ α)) (c : M.Carrier β) :
    Holds M.T (ClassAssignment.extend ν c)
        (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) (pointwiseNePred f g))
          (.var .vz) : Formula (β :: Γ)) ↔
      ¬ Holds M.T (ClassAssignment.extend ν c)
          (.eq
            (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) f) (.var .vz))
            (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) g) (.var .vz))
            : Formula (β :: Γ)) := by
  rw [weaken_pointwiseNePred]
  exact holds_app_pointwiseNePred_iff_not_holds_eq M (ClassAssignment.extend ν c)
    (weaken f) (weaken g) (.var .vz)

/-- Canonical-truth form of the arbitrary-context description instance. -/
theorem holds_description_instance
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (p : Term Γ (Pred α)) :
    Holds M.T ν
      (imp
        (.ex (.app (weaken (Base := Atom) (Const := Primitive) (σ := α) p) (.var .vz)))
        (.app p (iotaTerm p)) : Formula Γ) := by
  simpa [CanonicalClassModel.denoteFormula, CanonicalFrame.denoteFormula] using
    M.denoteFormula_description_instance ν p

/-- Direct canonical-truth specialization of quoted result 28 to the pointwise
equality predicate. -/
theorem holds_eqAtIotaPointwiseNe_imp_all_pointwiseEq
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α)) :
    Holds M.T ν
      (imp
        (.eq
          (.app f (iotaTerm (pointwiseNePred f g)))
          (.app g (iotaTerm (pointwiseNePred f g))))
        (allOf (pointwiseEqPred f g)) : Formula Γ) := by
  have h28 :
      Holds M.T ν
        (imp (.app (pointwiseEqPred f g) (iotaTerm (pointwiseNePred f g)))
          (allOf (pointwiseEqPred f g)) : Formula Γ) := by
    simpa [CanonicalClassModel.denoteFormula, CanonicalFrame.denoteFormula, pointwiseNePred] using
      denoteFormula_derived28_general M ν (pointwiseEqPred f g)
  exact (cm_imp_iff M.toCanonicalClassModel ν _ _).2 fun hEqAtChoice =>
    cm_imp_mp M.toCanonicalClassModel h28
      ((holds_app_pointwiseEqPred_iff_holds_eq M.toCanonicalClassModel ν f g _).2 hEqAtChoice)

/-- Direct canonical-truth transport of Henkin's axiom 10 to arbitrary open
function terms. -/
theorem holds_extensionality_instance
    (M : CanonicalClassModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.Assignment Γ)
    (f g : Term Γ (β ⇒ α)) :
    Holds M.T ν
      (imp
        (.all
          (.eq
            (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) f) (.var .vz))
            (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) g) (.var .vz))))
        (.eq f g) : Formula Γ) := by
  let σfg : Subst Primitive [β ⇒ α, β ⇒ α] Γ := fun {_τ} v =>
    match v with
    | .vz => f
    | .vs .vz => g
  have hInst :
      TheoremInContext
        (imp
          (.all
            (.eq
              (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) f) (.var .vz))
              (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) g) (.var .vz))))
          (.eq f g) : Formula Γ) := by
    simpa [σfg, axiom10, weaken, subst, eq, imp, Subst.lift] using
      derivation_subst (Γ := [β ⇒ α, β ⇒ α]) (Δ := Γ) (Θ := [])
        (φ := axiom10 (σ := β) (τ := α)) σfg axiom10_theorem
  exact holds_of_theoremInContext (T := M.T) M.completeConsistent ν hInst

/-- Pointwise equality over all arguments implies extensional equality for
arbitrary open function terms, entirely inside canonical truth. -/
theorem holds_allPointwiseEq_imp_eq
    (M : CanonicalClassModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.Assignment Γ)
    (f g : Term Γ (β ⇒ α)) :
    Holds M.T ν
      (imp
        (allOf (pointwiseEqPred f g))
        (.eq f g) : Formula Γ) :=
  (cm_imp_iff M ν _ _).2 fun hAllPointwise =>
    cm_imp_mp M (holds_extensionality_instance M ν f g) <|
      (holds_all_iff_forall_class_extensions (T := M.T)
        M.completeConsistent M.existsWitness M.allCounterexample ν _).2 fun c =>
          (cm_pointwiseEq_atClass_iff M ν f g c).1 <|
            (holds_all_iff_forall_class_extensions (T := M.T)
              M.completeConsistent M.existsWitness M.allCounterexample ν _).1 hAllPointwise c

/-- Arbitrary-context direct canonical-truth form of quoted result 22: equality
at the `ι`-chosen point of the pointwise-disequality predicate forces
extensional equality. -/
theorem holds_eqAtIotaPointwiseNe_imp_eq
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α)) :
    Holds M.T ν
      (imp
        (eqAtIotaPointwiseNe f g)
        (.eq f g) : Formula Γ) :=
  (cm_imp_iff M.toCanonicalClassModel ν _ _).2 fun hEqAtIota =>
    cm_imp_mp M.toCanonicalClassModel
      (holds_allPointwiseEq_imp_eq M.toCanonicalClassModel ν f g)
      (cm_imp_mp M.toCanonicalClassModel
        (holds_eqAtIotaPointwiseNe_imp_all_pointwiseEq M ν f g) hEqAtIota)

/-- Canonical-description-model instance of quoted result 22. -/
theorem derived22_denoteFormula_inCanonicalDescriptionModel
    {α β : HTy}
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    (ν : M.toCanonicalClassModel.Assignment [β ⇒ α, β ⇒ α]) :
    M.toCanonicalClassModel.denoteFormula ν (derived22 (α := α) (β := β)) := by
  simpa [CanonicalClassModel.denoteFormula, CanonicalFrame.denoteFormula,
    derived22, eqAtIotaPointwiseNe, eq] using
    holds_eqAtIotaPointwiseNe_imp_eq M ν (firstFun (α := α) (β := β)) (secondFun (α := α) (β := β))

/-- Quoted result 22 now has a representative-free canonical membership form in
the packaged canonical description model. -/
theorem derived22_closeFormula_mem_inCanonicalDescriptionModel
    {α β : HTy}
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    (ν : M.toCanonicalClassModel.Assignment [β ⇒ α, β ⇒ α]) :
    ClassAssignment.closeFormula ν (derived22 (α := α) (β := β)) ∈ M.T := by
  simpa [CanonicalClassModel.denoteFormula, CanonicalFrame.denoteFormula, Holds] using
    derived22_denoteFormula_inCanonicalDescriptionModel (M := M) ν

/-- Representative-independent closed-theory form of quoted result 22 in the
packaged canonical description model. -/
theorem derived22_closeFormula_mem_of_realizes_inCanonicalDescriptionModel
    {α β : HTy}
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {ν : M.toCanonicalClassModel.Assignment [β ⇒ α, β ⇒ α]}
    {ρ : RepresentativeAssignment [β ⇒ α, β ⇒ α]}
    (hρ : RepresentativeAssignment.Realizes M.T ρ ν) :
    closeFormula ρ (derived22 (α := α) (β := β)) ∈ M.T :=
  (M.toCanonicalClassModel.denoteFormula_iff_closeFormula_mem_of_realizes hρ _).mp
    (derived22_denoteFormula_inCanonicalDescriptionModel (M := M) ν)

/-- Mixed description-aware truth canary: if two function terms differ at some
argument, then they are not extensionally equal in the packaged canonical
description model. -/
theorem denoteFormula_exists_pointwiseNe_imp_not_eq
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α)) :
    M.toCanonicalClassModel.denoteFormula ν
      (imp
        (.ex
          (.app
            (weaken (Base := Atom) (Const := Primitive) (σ := β)
              (pointwiseNePred f g))
            (.var .vz)))
        (not (.eq f g)) : Formula Γ) := by
  let q := pointwiseNePred f g
  rw [M.toCanonicalClassModel.denoteFormula_imp_iff]
  intro hEx
  rw [M.toCanonicalClassModel.denoteFormula_not_iff]
  intro hEq
  have hChoiceNe :=
    (M.toCanonicalClassModel.denoteFormula_imp_iff (ν := ν) _ _).1
      (M.denoteFormula_description_instance ν q) hEx
  have hNotEqAtChoice :=
    (denoteFormula_app_pointwiseNePred_iff_not_eq M.toCanonicalClassModel
      (hρ := ClassAssignment.chooseRepresentatives_realizes ν) f g (iotaTerm q)).1 hChoiceNe
  have hEqTerms := (M.toCanonicalClassModel.denoteFormula_eq_iff (ν := ν) f g).1 hEq
  refine hNotEqAtChoice ((M.toCanonicalClassModel.denoteFormula_eq_iff (ν := ν) _ _).2 ?_)
  rw [M.toCanonicalClassModel.denoteTerm_app, M.toCanonicalClassModel.denoteTerm_app, hEqTerms]

/-- Representative-free canonical membership form of the mixed pointwise
disequality canary. -/
theorem classAssignment_closeFormula_exists_pointwiseNe_imp_not_eq_mem
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α)) :
    ClassAssignment.closeFormula ν
      (imp
        (.ex
          (.app
            (weaken (Base := Atom) (Const := Primitive) (σ := β)
              (pointwiseNePred f g))
            (.var .vz)))
        (not (.eq f g)) : Formula Γ) ∈ M.T := by
  simpa [CanonicalClassModel.denoteFormula, CanonicalFrame.denoteFormula, Holds] using
    denoteFormula_exists_pointwiseNe_imp_not_eq (M := M) ν f g

/-- Realizing-representative closed-theory form of the mixed pointwise
disequality canary. -/
theorem closeFormula_exists_pointwiseNe_imp_not_eq_mem_of_realizes
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    {ν : M.toCanonicalClassModel.Assignment Γ}
    {ρ : RepresentativeAssignment Γ}
    (hρ : RepresentativeAssignment.Realizes M.T ρ ν)
    (f g : Term Γ (β ⇒ α)) :
    closeFormula ρ
      (imp
        (.ex
          (.app
            (weaken (Base := Atom) (Const := Primitive) (σ := β)
              (pointwiseNePred f g))
            (.var .vz)))
        (not (.eq f g)) : Formula Γ) ∈ M.T :=
  (M.toCanonicalClassModel.denoteFormula_iff_closeFormula_mem_of_realizes hρ _).mp
    (denoteFormula_exists_pointwiseNe_imp_not_eq (M := M) ν f g)

/-- Quotient-class truth form of the mixed pointwise disequality canary. -/
theorem holds_exists_pointwiseNe_imp_not_eq
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α)) :
    Holds M.T ν
      (imp
        (.ex
          (.app
            (weaken (Base := Atom) (Const := Primitive) (σ := β)
              (pointwiseNePred f g))
            (.var .vz)))
        (not (.eq f g)) : Formula Γ) := by
  simpa [CanonicalClassModel.denoteFormula, CanonicalFrame.denoteFormula] using
    denoteFormula_exists_pointwiseNe_imp_not_eq (M := M) ν f g

/-- Direct canonical-truth version of the description witness contradiction:
if there exists a pointwise disequality witness, then the chosen `ι` point
cannot be a point of equality. -/
theorem holds_exists_pointwiseNe_imp_not_eqAtIota
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α)) :
    Holds M.T ν
      (imp
        (.ex
          (.app
            (weaken (Base := Atom) (Const := Primitive) (σ := β)
              (pointwiseNePred f g))
            (.var .vz)))
        (not
          (.eq
            (.app f (iotaTerm (pointwiseNePred f g)))
            (.app g (iotaTerm (pointwiseNePred f g)))) : Formula Γ)) :=
  (cm_imp_iff M.toCanonicalClassModel ν _ _).2 fun hEx =>
    (cm_not_iff M.toCanonicalClassModel ν _).2 <|
      (holds_app_pointwiseNePred_iff_not_holds_eq M.toCanonicalClassModel ν f g _).1 <|
        cm_imp_mp M.toCanonicalClassModel
          (holds_description_instance M ν (pointwiseNePred f g)) hEx

/-- Direct holding form of the existential pointwise-disequality canary:
an existential witness already forces extensional inequality. -/
theorem holds_not_eq_of_exPointwiseNe
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (hEx : Holds M.T ν (exPointwiseNe f g)) :
    Holds M.T ν (not (.eq f g) : Formula Γ) :=
  cm_imp_mp M.toCanonicalClassModel (holds_exists_pointwiseNe_imp_not_eq M ν f g) hEx

/-- Direct non-holding form of the existential pointwise-disequality canary:
an existential witness already rules out extensional equality. -/
theorem not_holds_eq_of_exPointwiseNe
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (hEx : Holds M.T ν (exPointwiseNe f g)) :
    ¬ Holds M.T ν (.eq f g : Formula Γ) :=
  (cm_not_iff M.toCanonicalClassModel ν _).1 (holds_not_eq_of_exPointwiseNe M ν f g hEx)

/-- Direct contradiction form of the existential extensional-disequality canary:
an existential pointwise-disequality witness together with extensional equality
yields canonical falsehood. -/
theorem holds_bot_of_exPointwiseNe_and_eq
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (hEx : Holds M.T ν (exPointwiseNe f g))
    (hEq : Holds M.T ν (.eq f g : Formula Γ)) :
    Holds M.T ν (.bot : Formula Γ) :=
  False.elim (not_holds_eq_of_exPointwiseNe M ν f g hEx hEq)

/-- Implication-form contradiction canary: an existential pointwise-disequality
witness together with extensional equality yields canonical falsehood. -/
theorem holds_exists_pointwiseNe_imp_bot_of_eq
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α)) :
    Holds M.T ν
      (imp
        (exPointwiseNe f g)
        (imp (.eq f g) .bot) : Formula Γ) :=
  (cm_imp_iff M.toCanonicalClassModel ν _ _).2 fun hEx =>
    cm_imp_bot_of_not M.toCanonicalClassModel (not_holds_eq_of_exPointwiseNe M ν f g hEx)

/-- Direct holding form of the existential description-witness contradiction:
an existential pointwise-disequality witness already forces non-equality at the
chosen `ι` point. -/
theorem holds_not_eqAtIotaPointwiseNe_of_exPointwiseNe
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (hEx : Holds M.T ν (exPointwiseNe f g)) :
    Holds M.T ν (not (eqAtIotaPointwiseNe f g) : Formula Γ) :=
  cm_imp_mp M.toCanonicalClassModel (holds_exists_pointwiseNe_imp_not_eqAtIota M ν f g) hEx

/-- Direct non-holding form of the existential description-witness contradiction:
an existential pointwise-disequality witness already rules out equality at the
chosen `ι` point. -/
theorem not_holds_eqAtIotaPointwiseNe_of_exPointwiseNe
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (hEx : Holds M.T ν (exPointwiseNe f g)) :
    ¬ Holds M.T ν (eqAtIotaPointwiseNe f g) :=
  (cm_not_iff M.toCanonicalClassModel ν _).1
    (holds_not_eqAtIotaPointwiseNe_of_exPointwiseNe M ν f g hEx)

/-- Direct contradiction form of the existential description-witness canary:
an existential pointwise-disequality witness together with equality at the
chosen `ι` point yields canonical falsehood. -/
theorem holds_bot_of_exPointwiseNe_and_eqAtIotaPointwiseNe
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (hEx : Holds M.T ν (exPointwiseNe f g))
    (hEqAtIota : Holds M.T ν (eqAtIotaPointwiseNe f g)) :
    Holds M.T ν (.bot : Formula Γ) :=
  False.elim (not_holds_eqAtIotaPointwiseNe_of_exPointwiseNe M ν f g hEx hEqAtIota)

/-- Direct holding form of the quoted-result-28 specialization: equality at the
chosen `ι` point forces universal pointwise equality. -/
theorem holds_allPointwiseEq_of_eqAtIotaPointwiseNe
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (hEqAtIota : Holds M.T ν (eqAtIotaPointwiseNe f g)) :
    Holds M.T ν (allOf (pointwiseEqPred f g)) :=
  cm_imp_mp M.toCanonicalClassModel (holds_eqAtIotaPointwiseNe_imp_all_pointwiseEq M ν f g) hEqAtIota

/-- Direct holding form of quoted result 22: equality at the chosen `ι` point
forces extensional equality. -/
theorem holds_eq_of_eqAtIotaPointwiseNe
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (hEqAtIota : Holds M.T ν (eqAtIotaPointwiseNe f g)) :
    Holds M.T ν (.eq f g : Formula Γ) :=
  cm_imp_mp M.toCanonicalClassModel (holds_eqAtIotaPointwiseNe_imp_eq M ν f g) hEqAtIota

/-- Class-wise positive consequence of equality at the chosen `ι` point:
every quotient-class argument becomes a point of pointwise equality. -/
theorem holds_pointwiseEq_of_eqAtIotaPointwiseNe_class
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hEqAtIota : Holds M.T ν (eqAtIotaPointwiseNe f g)) :
    Holds M.T
      (ClassAssignment.extend ν c)
      (.app
        (weaken (Base := Atom) (Const := Primitive) (σ := β)
          (pointwiseEqPred f g))
        (.var .vz) : Formula (β :: Γ)) :=
  (holds_all_iff_forall_class_extensions (T := M.T)
    M.toCanonicalClassModel.completeConsistent
    M.toCanonicalClassModel.existsWitness
    M.toCanonicalClassModel.allCounterexample ν _).1
    (holds_allPointwiseEq_of_eqAtIotaPointwiseNe M ν f g hEqAtIota) c

/-- At a fixed quotient-class argument, equality at the chosen `ι` point forces
equality of the two weakened applications at that argument. -/
theorem holds_eqAtClass_of_eqAtIotaPointwiseNe_class
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hEqAtIota : Holds M.T ν (eqAtIotaPointwiseNe f g)) :
    Holds M.T
      (ClassAssignment.extend ν c)
      (.eq
        (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) f) (.var .vz))
        (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) g) (.var .vz))
        : Formula (β :: Γ)) :=
  (cm_pointwiseEq_atClass_iff M.toCanonicalClassModel ν f g c).1
    (holds_pointwiseEq_of_eqAtIotaPointwiseNe_class M ν f g c hEqAtIota)

/-- Direct predicate-level consequence of equality at a fixed quotient-class
argument: equality of the weakened applications yields pointwise equality at
that same class point. -/
theorem holds_pointwiseEq_of_eqAtClass
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hEqAtC : Holds M.T
      (ClassAssignment.extend ν c)
      (.eq
        (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) f) (.var .vz))
        (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) g) (.var .vz))
        : Formula (β :: Γ))) :
    Holds M.T
      (ClassAssignment.extend ν c)
      (.app
        (weaken (Base := Atom) (Const := Primitive) (σ := β)
          (pointwiseEqPred f g))
        (.var .vz) : Formula (β :: Γ)) :=
  (cm_pointwiseEq_atClass_iff M.toCanonicalClassModel ν f g c).2 hEqAtC

/-- A concrete pointwise-disequality witness directly yields negated equality of
the weakened applications at that same class point. -/
theorem holds_not_eqAtClass_of_pointwiseNe_class
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hc : Holds M.T
      (ClassAssignment.extend ν c)
      (.app
        (weaken (Base := Atom) (Const := Primitive) (σ := β)
          (pointwiseNePred f g))
        (.var .vz) : Formula (β :: Γ))) :
    Holds M.T
      (ClassAssignment.extend ν c)
      (not
        (.eq
          (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) f) (.var .vz))
          (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) g) (.var .vz))
          : Formula (β :: Γ)) : Formula (β :: Γ)) :=
  (cm_not_iff M.toCanonicalClassModel (ClassAssignment.extend ν c) _).2
    ((cm_pointwiseNe_atClass_iff M.toCanonicalClassModel ν f g c).1 hc)

/-- Direct non-holding form of class-wise extensional disequality: a concrete
pointwise-disequality witness already rules out equality of the weakened
applications at that same class point. -/
theorem not_holds_eqAtClass_of_pointwiseNe_class
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hc : Holds M.T
      (ClassAssignment.extend ν c)
      (.app
        (weaken (Base := Atom) (Const := Primitive) (σ := β)
          (pointwiseNePred f g))
        (.var .vz) : Formula (β :: Γ))) :
    ¬ Holds M.T
        (ClassAssignment.extend ν c)
        (.eq
          (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) f) (.var .vz))
          (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) g) (.var .vz))
          : Formula (β :: Γ)) :=
  (cm_pointwiseNe_atClass_iff M.toCanonicalClassModel ν f g c).1 hc

/-- Direct contradiction form at a fixed quotient-class argument: a concrete
pointwise-disequality witness together with equality of the weakened
applications at that class point yields canonical falsehood in the extended
context. -/
theorem holds_bot_of_pointwiseNe_class_and_eqAtClass
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hc : Holds M.T
      (ClassAssignment.extend ν c)
      (.app
        (weaken (Base := Atom) (Const := Primitive) (σ := β)
          (pointwiseNePred f g))
        (.var .vz) : Formula (β :: Γ)))
    (hEqAtC : Holds M.T
      (ClassAssignment.extend ν c)
      (.eq
        (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) f) (.var .vz))
        (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) g) (.var .vz))
        : Formula (β :: Γ))) :
    Holds M.T (ClassAssignment.extend ν c) (.bot : Formula (β :: Γ)) :=
  False.elim (not_holds_eqAtClass_of_pointwiseNe_class M ν f g c hc hEqAtC)

/-- Fixed-class implication form of the local contradiction rule: equality of
the weakened applications forces any pointwise-disequality claim at that class
point to collapse to canonical falsehood. -/
theorem holds_pointwiseNe_imp_bot_of_eqAtClass
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hEqAtC : Holds M.T
      (ClassAssignment.extend ν c)
      (.eq
        (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) f) (.var .vz))
        (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) g) (.var .vz))
        : Formula (β :: Γ))) :
    Holds M.T
      (ClassAssignment.extend ν c)
      (imp
        (.app
          (weaken (Base := Atom) (Const := Primitive) (σ := β)
            (pointwiseNePred f g))
          (.var .vz))
        .bot : Formula (β :: Γ)) :=
  cm_imp_bot_of_not M.toCanonicalClassModel fun hNe =>
    not_holds_eqAtClass_of_pointwiseNe_class M ν f g c hNe hEqAtC

/-- Fixed-class implication form of extensional disequality: a concrete
pointwise-disequality witness already turns equality of the weakened
applications at that class point into canonical falsehood. -/
theorem holds_eqAtClass_imp_bot_of_pointwiseNe_class
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hc : Holds M.T
      (ClassAssignment.extend ν c)
      (.app
        (weaken (Base := Atom) (Const := Primitive) (σ := β)
          (pointwiseNePred f g))
        (.var .vz) : Formula (β :: Γ))) :
    Holds M.T
      (ClassAssignment.extend ν c)
      (imp
        (.eq
          (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) f) (.var .vz))
          (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) g) (.var .vz)))
        .bot : Formula (β :: Γ)) :=
  cm_imp_bot_of_not M.toCanonicalClassModel
    (not_holds_eqAtClass_of_pointwiseNe_class M ν f g c hc)

/-- Predicate-level direct holding form of class-wise extensional disequality:
a concrete pointwise-disequality witness already forces the negation of
pointwise equality at that same class point. -/
theorem holds_not_pointwiseEq_of_pointwiseNe_class
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hc : Holds M.T
      (ClassAssignment.extend ν c)
      (.app
        (weaken (Base := Atom) (Const := Primitive) (σ := β)
          (pointwiseNePred f g))
        (.var .vz) : Formula (β :: Γ))) :
    Holds M.T
      (ClassAssignment.extend ν c)
      (not
        (.app
          (weaken (Base := Atom) (Const := Primitive) (σ := β)
            (pointwiseEqPred f g))
          (.var .vz) : Formula (β :: Γ)) : Formula (β :: Γ)) :=
  (cm_not_iff M.toCanonicalClassModel (ClassAssignment.extend ν c) _).2 fun hEq =>
    not_holds_eqAtClass_of_pointwiseNe_class M ν f g c hc
      ((cm_pointwiseEq_atClass_iff M.toCanonicalClassModel ν f g c).1 hEq)

/-- Predicate-level direct non-holding form of class-wise extensional
disequality: a concrete pointwise-disequality witness already rules out
pointwise equality at that same class point. -/
theorem not_holds_pointwiseEq_of_pointwiseNe_class
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hc : Holds M.T
      (ClassAssignment.extend ν c)
      (.app
        (weaken (Base := Atom) (Const := Primitive) (σ := β)
          (pointwiseNePred f g))
        (.var .vz) : Formula (β :: Γ))) :
    ¬ Holds M.T
        (ClassAssignment.extend ν c)
        (.app
          (weaken (Base := Atom) (Const := Primitive) (σ := β)
            (pointwiseEqPred f g))
          (.var .vz) : Formula (β :: Γ)) :=
  (cm_not_iff M.toCanonicalClassModel (ClassAssignment.extend ν c) _).1
    (holds_not_pointwiseEq_of_pointwiseNe_class M ν f g c hc)

/-- Predicate-level implication form of class-wise extensional disequality: a
concrete pointwise-disequality witness turns any pointwise-equality claim at
that same class point into canonical falsehood. -/
theorem holds_pointwiseEq_imp_bot_of_pointwiseNe_class
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hc : Holds M.T
      (ClassAssignment.extend ν c)
      (.app
        (weaken (Base := Atom) (Const := Primitive) (σ := β)
          (pointwiseNePred f g))
        (.var .vz) : Formula (β :: Γ))) :
    Holds M.T
      (ClassAssignment.extend ν c)
      (imp
        (.app
          (weaken (Base := Atom) (Const := Primitive) (σ := β)
            (pointwiseEqPred f g))
          (.var .vz))
        .bot : Formula (β :: Γ)) :=
  cm_imp_bot_of_not M.toCanonicalClassModel
    (not_holds_pointwiseEq_of_pointwiseNe_class M ν f g c hc)

/-- Direct holding form at a fixed quotient-class argument: equality of the
weakened applications rules out pointwise disequality at that same class
point. -/
theorem holds_not_pointwiseNe_of_eqAtClass
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hEqAtC : Holds M.T
      (ClassAssignment.extend ν c)
      (.eq
        (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) f) (.var .vz))
        (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) g) (.var .vz))
        : Formula (β :: Γ))) :
    Holds M.T
      (ClassAssignment.extend ν c)
      (not
        (.app
          (weaken (Base := Atom) (Const := Primitive) (σ := β)
            (pointwiseNePred f g))
          (.var .vz) : Formula (β :: Γ)) : Formula (β :: Γ)) :=
  cm_not_of_imp_bot M.toCanonicalClassModel
    (holds_pointwiseNe_imp_bot_of_eqAtClass M ν f g c hEqAtC)

/-- Fixed-class implication form transported from the chosen-`ι` equality rule:
equality at the `ι`-chosen point forces any pointwise-disequality claim at a
concrete class point to collapse to canonical falsehood. -/
theorem holds_pointwiseNe_imp_bot_of_eqAtIotaPointwiseNe_class
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hEqAtIota : Holds M.T ν (eqAtIotaPointwiseNe f g)) :
    Holds M.T
      (ClassAssignment.extend ν c)
      (imp
        (.app
          (weaken (Base := Atom) (Const := Primitive) (σ := β)
            (pointwiseNePred f g))
          (.var .vz))
        .bot : Formula (β :: Γ)) :=
  holds_pointwiseNe_imp_bot_of_eqAtClass M ν f g c
    (holds_eqAtClass_of_eqAtIotaPointwiseNe_class M ν f g c hEqAtIota)

/-- Direct non-holding form at a fixed quotient-class argument: equality of the
weakened applications rules out pointwise disequality at that same class
point. -/
theorem not_holds_pointwiseNe_of_eqAtClass
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hEqAtC : Holds M.T
      (ClassAssignment.extend ν c)
      (.eq
        (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) f) (.var .vz))
        (.app (weaken (Base := Atom) (Const := Primitive) (σ := β) g) (.var .vz))
        : Formula (β :: Γ))) :
    ¬ Holds M.T
        (ClassAssignment.extend ν c)
        (.app
          (weaken (Base := Atom) (Const := Primitive) (σ := β)
            (pointwiseNePred f g))
          (.var .vz) : Formula (β :: Γ)) :=
  (cm_not_iff M.toCanonicalClassModel (ClassAssignment.extend ν c) _).1
    (holds_not_pointwiseNe_of_eqAtClass M ν f g c hEqAtC)

/-- At a fixed quotient-class argument, equality at the chosen `ι` point rules
out pointwise disequality at that same argument. -/
theorem holds_not_pointwiseNe_of_eqAtIotaPointwiseNe_class
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hEqAtIota : Holds M.T ν (eqAtIotaPointwiseNe f g)) :
    Holds M.T
      (ClassAssignment.extend ν c)
      (not
        (.app
          (weaken (Base := Atom) (Const := Primitive) (σ := β)
            (pointwiseNePred f g))
          (.var .vz) : Formula (β :: Γ)) : Formula (β :: Γ)) :=
  cm_not_of_imp_bot M.toCanonicalClassModel
    (holds_pointwiseNe_imp_bot_of_eqAtIotaPointwiseNe_class M ν f g c hEqAtIota)

/-- Class-wise negative consequence of equality at the chosen `ι` point:
no quotient-class argument can remain a point of pointwise disequality. -/
theorem not_holds_pointwiseNe_of_eqAtIotaPointwiseNe_class
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hEqAtIota : Holds M.T ν (eqAtIotaPointwiseNe f g)) :
    ¬ Holds M.T
        (ClassAssignment.extend ν c)
        (.app
          (weaken (Base := Atom) (Const := Primitive) (σ := β)
            (pointwiseNePred f g))
          (.var .vz) : Formula (β :: Γ)) :=
  (cm_not_iff M.toCanonicalClassModel (ClassAssignment.extend ν c) _).1
    (holds_not_pointwiseNe_of_eqAtIotaPointwiseNe_class M ν f g c hEqAtIota)

/-- Arbitrary-context mixed contradiction canary: existential pointwise
disequality together with equality at the `ι`-chosen point yields canonical
falsehood. -/
theorem holds_exists_pointwiseNe_imp_bot_of_eqAtIota
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α)) :
    Holds M.T ν
      (imp
        (exPointwiseNe f g)
        (imp (eqAtIotaPointwiseNe f g) .bot) : Formula Γ) :=
  (cm_imp_iff M.toCanonicalClassModel ν _ _).2 fun hEx =>
    cm_imp_bot_of_not M.toCanonicalClassModel
      (not_holds_eqAtIotaPointwiseNe_of_exPointwiseNe M ν f g hEx)

/-- Arbitrary-context canonical-truth consequence: equality at the `ι`-chosen
point rules out the existence of a pointwise disequality witness. -/
theorem holds_eqAtIotaPointwiseNe_imp_not_exPointwiseNe
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α)) :
    Holds M.T ν
      (imp
        (eqAtIotaPointwiseNe f g)
        (not (exPointwiseNe f g)) : Formula Γ) :=
  (cm_imp_iff M.toCanonicalClassModel ν _ _).2 fun hEqAtIota =>
    (cm_not_iff M.toCanonicalClassModel ν _).2 fun hEx =>
      not_holds_eqAtIotaPointwiseNe_of_exPointwiseNe M ν f g hEx hEqAtIota

/-- Direct holding form of the witness-elimination rule: equality at the chosen
`ι` point rules out existential pointwise disequality. -/
theorem holds_not_exPointwiseNe_of_eqAtIotaPointwiseNe
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (hEqAtIota : Holds M.T ν (eqAtIotaPointwiseNe f g)) :
    Holds M.T ν (not (exPointwiseNe f g) : Formula Γ) :=
  cm_imp_mp M.toCanonicalClassModel
    (holds_eqAtIotaPointwiseNe_imp_not_exPointwiseNe M ν f g) hEqAtIota

/-- Direct non-holding form of the arbitrary-context witness-elimination rule:
equality at the `ι`-chosen point rules out existential pointwise disequality. -/
theorem not_holds_exPointwiseNe_of_eqAtIotaPointwiseNe
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (hEqAtIota : Holds M.T ν (eqAtIotaPointwiseNe f g)) :
    ¬ Holds M.T ν (exPointwiseNe f g) :=
  (cm_not_iff M.toCanonicalClassModel ν _).1
    (holds_not_exPointwiseNe_of_eqAtIotaPointwiseNe M ν f g hEqAtIota)

/-- Arbitrary-context quotient-class witness rule: a class witness of
pointwise disequality rules out equality at the `ι`-chosen point. -/
theorem holds_not_eqAtIota_of_pointwiseNe_class
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hc : Holds M.T
      (ClassAssignment.extend ν c)
      (.app
        (weaken (Base := Atom) (Const := Primitive) (σ := β)
          (pointwiseNePred f g))
        (.var .vz) : Formula (β :: Γ))) :
    Holds M.T ν (not (eqAtIotaPointwiseNe f g) : Formula Γ) :=
  holds_not_eqAtIotaPointwiseNe_of_exPointwiseNe M ν f g
    (holds_ex_of_class_witness (T := M.T) M.toCanonicalClassModel.completeConsistent ν c hc)

/-- Direct non-holding form of the quotient-class witness rule ruling out
equality at the chosen `ι` point. -/
theorem not_holds_eqAtIotaPointwiseNe_of_pointwiseNe_class
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hc : Holds M.T
      (ClassAssignment.extend ν c)
      (.app
        (weaken (Base := Atom) (Const := Primitive) (σ := β)
          (pointwiseNePred f g))
        (.var .vz) : Formula (β :: Γ))) :
    ¬ Holds M.T ν (eqAtIotaPointwiseNe f g) :=
  (cm_not_iff M.toCanonicalClassModel ν _).1
    (holds_not_eqAtIota_of_pointwiseNe_class M ν f g c hc)

/-- Direct contradiction form of the class-witness description canary: a single
class witness of pointwise disequality together with equality at the chosen
`ι` point yields canonical falsehood. -/
theorem holds_bot_of_pointwiseNe_class_and_eqAtIotaPointwiseNe
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hc : Holds M.T
      (ClassAssignment.extend ν c)
      (.app
        (weaken (Base := Atom) (Const := Primitive) (σ := β)
          (pointwiseNePred f g))
        (.var .vz) : Formula (β :: Γ)))
    (hEqAtIota : Holds M.T ν (eqAtIotaPointwiseNe f g)) :
    Holds M.T ν (.bot : Formula Γ) :=
  False.elim (not_holds_eqAtIotaPointwiseNe_of_pointwiseNe_class M ν f g c hc hEqAtIota)

/-- Direct canonical-truth derivation of quoted result 22 from the rebased
quoted result 28 plus axiom 10. This keeps the whole argument at Henkin's
quotient-class truth layer. -/
theorem holds_derived22_via_derived28
    {α β : HTy}
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    (ν : M.toCanonicalClassModel.Assignment [β ⇒ α, β ⇒ α]) :
    Holds M.T ν (derived22 (α := α) (β := β)) := by
  simpa [derived22, eqAtIotaPointwiseNe, eq] using
    holds_eqAtIotaPointwiseNe_imp_eq M ν (firstFun (α := α) (β := β)) (secondFun (α := α) (β := β))

/-- Mixed direct canonical-truth contradiction canary: combining the rebased
quoted-result-22 path with the existential pointwise-disequality path yields a
direct inconsistency from an existential disequality witness together with
equality at the `ι`-chosen point. -/
theorem holds_exists_pointwiseNe_imp_bot_of_eqAtIota_via_derived22
    {α β : HTy}
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    (ν : M.toCanonicalClassModel.Assignment [β ⇒ α, β ⇒ α]) :
    Holds M.T ν
      (imp
        (exPointwiseNe
          (firstFun (α := α) (β := β))
          (secondFun (α := α) (β := β)))
        (imp
          (eqAtIotaPointwiseNe
            (firstFun (α := α) (β := β))
            (secondFun (α := α) (β := β)))
          .bot)) :=
  holds_exists_pointwiseNe_imp_bot_of_eqAtIota M ν
    (firstFun (α := α) (β := β)) (secondFun (α := α) (β := β))

/-- Direct quotient-class witness form of the mixed pointwise disequality
canary. A single quotient-class witness of pointwise disequality already forces
`¬(f = g)` in canonical truth. -/
theorem holds_not_eq_of_pointwiseNe_class
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hc : Holds M.T
      (ClassAssignment.extend ν c)
      (.app
        (weaken (Base := Atom) (Const := Primitive) (σ := β)
          (pointwiseNePred f g))
        (.var .vz) : Formula (β :: Γ))) :
    Holds M.T ν (not (.eq f g) : Formula Γ) :=
  holds_not_eq_of_exPointwiseNe M ν f g
    (holds_ex_of_class_witness (T := M.T) M.toCanonicalClassModel.completeConsistent ν c hc)

/-- Direct non-holding form of the quotient-class witness rule forcing
extensional inequality. -/
theorem not_holds_eq_of_pointwiseNe_class
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hc : Holds M.T
      (ClassAssignment.extend ν c)
      (.app
        (weaken (Base := Atom) (Const := Primitive) (σ := β)
          (pointwiseNePred f g))
        (.var .vz) : Formula (β :: Γ))) :
    ¬ Holds M.T ν (.eq f g : Formula Γ) :=
  (cm_not_iff M.toCanonicalClassModel ν _).1 (holds_not_eq_of_pointwiseNe_class M ν f g c hc)

/-- Direct contradiction form of the class-witness extensional-disequality
canary: a single class witness of pointwise disequality together with
extensional equality yields canonical falsehood. -/
theorem holds_bot_of_pointwiseNe_class_and_eq
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    {Γ : Ctx Atom} {α β : HTy}
    (ν : M.toCanonicalClassModel.Assignment Γ)
    (f g : Term Γ (β ⇒ α))
    (c : M.toCanonicalClassModel.Carrier β)
    (hc : Holds M.T
      (ClassAssignment.extend ν c)
      (.app
        (weaken (Base := Atom) (Const := Primitive) (σ := β)
          (pointwiseNePred f g))
        (.var .vz) : Formula (β :: Γ)))
    (hEq : Holds M.T ν (.eq f g : Formula Γ)) :
    Holds M.T ν (.bot : Formula Γ) :=
  False.elim (not_holds_eq_of_pointwiseNe_class M ν f g c hc hEq)

/-- Quotient-class witness form of the mixed contradiction canary: a concrete
class witness of pointwise disequality rules out equality at the `ι`-chosen
point through the result-22 path. -/
theorem holds_not_eqAtIota_of_pointwiseNe_class_via_derived22
    {α β : HTy}
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    (ν : M.toCanonicalClassModel.Assignment [β ⇒ α, β ⇒ α])
    (c : M.toCanonicalClassModel.Carrier β)
    (hc : Holds M.T
      (ClassAssignment.extend ν c)
      (.app
        (weaken (Base := Atom) (Const := Primitive) (σ := β)
          (pointwiseNePred
            (firstFun (α := α) (β := β))
            (secondFun (α := α) (β := β))))
        (.var .vz) : Formula (β :: [β ⇒ α, β ⇒ α]))) :
    Holds M.T ν
      (not (eqAtIotaPointwiseNe
        (firstFun (α := α) (β := β))
        (secondFun (α := α) (β := β)))) :=
  holds_not_eqAtIota_of_pointwiseNe_class M ν
    (firstFun (α := α) (β := β)) (secondFun (α := α) (β := β)) c hc

/-! ### General- and standard-model validities for Henkin (1950), p. 85 (results 13–30) -/

/-- Quoted result 13 is valid in all paper-general models:
`(A ⊃ B) ⊃ ((¬A ⊃ B) ⊃ B)`. -/
theorem derived13_validInGeneral (A B : Sentence) :
    ValidInGeneral (imp (imp A B) (imp (imp (not A) B) B)) := by
  intro M
  classical
  change M.toHenkinModel.models (.imp (.imp A B) (.imp (.imp (.not A) B) B))
  rw [HenkinModel.models_imp, HenkinModel.models_imp]
  intro hAB hNotAB
  by_cases hA : HenkinModel.models M.toHenkinModel A
  · exact hAB hA
  · exact hNotAB (by simpa [not, HenkinModel.models, PreModel.models] using hA)

/-- Quoted result 14 is valid in all paper-general models: `A = A`. -/
theorem derived14_validInGeneral {α : HTy} (t : ClosedTerm α) :
    ValidInGeneral (eq t t) := fun M =>
  HenkinModel.eqv_refl M.toHenkinModel
    (HenkinModel.denote_admissible M.toHenkinModel (by intro τ v; nomatch v) t)

/-- Quoted result 15 is valid in all paper-general models:
`A = B ⊃ B = A`. -/
theorem derived15_validInGeneral {α : HTy} (t u : ClosedTerm α) :
    ValidInGeneral (imp (eq t u) (eq u t)) := by
  intro M
  change M.toHenkinModel.models (.imp (.eq t u) (.eq u t))
  rw [HenkinModel.models_imp]
  exact HenkinModel.eqv_symm M.toHenkinModel

/-- Quoted result 16 is valid in all paper-general models:
`A = B ⊃ (B = C ⊃ A = C)`. -/
theorem derived16_validInGeneral {α : HTy} (t u v : ClosedTerm α) :
    ValidInGeneral (imp (eq t u) (imp (eq u v) (eq t v))) := by
  intro M
  change M.toHenkinModel.models (.imp (.eq t u) (.imp (.eq u v) (.eq t v)))
  rw [HenkinModel.models_imp, HenkinModel.models_imp]
  exact HenkinModel.eqv_trans M.toHenkinModel

/-- Quoted result 17 is valid in all paper-general models:
`A ⊃ ((A = B) ⊃ B)`. -/
theorem derived17_validInGeneral (A B : Sentence) :
    ValidInGeneral (imp A (imp (eq A B) B)) := by
  intro M
  change M.toHenkinModel.models (.imp A (.imp (.eq A B) B))
  rw [HenkinModel.models_imp, HenkinModel.models_imp]
  intro hA (hAB : M.toHenkinModel.models A ↔ M.toHenkinModel.models B)
  exact hAB.mp hA

/-- Quoted result 18 is valid in all paper-general models:
`¬A ⊃ ((A = B) ⊃ ¬B)`. -/
theorem derived18_validInGeneral (A B : Sentence) :
    ValidInGeneral (imp (not A) (imp (eq A B) (not B))) := by
  intro M
  change M.toHenkinModel.models (.imp (.not A) (.imp (.eq A B) (.not B)))
  rw [HenkinModel.models_imp, HenkinModel.models_imp]
  intro hNotA (hAB : M.toHenkinModel.models A ↔ M.toHenkinModel.models B)
  have hNotA' : ¬ M.toHenkinModel.models A := by simpa [not] using hNotA
  simpa [not] using fun hB => hNotA' (hAB.mpr hB)

/-- Quoted result 19 is valid in all paper-general models:
`A ⊃ (B ⊃ A = B)`. -/
theorem derived19_validInGeneral (A B : Sentence) :
    ValidInGeneral (imp A (imp B (eq A B))) := by
  intro M
  change M.toHenkinModel.models (.imp A (.imp B (.eq A B)))
  rw [HenkinModel.models_imp, HenkinModel.models_imp]
  intro hA hB
  exact ⟨fun _ => hB, fun _ => hA⟩

/-- Quoted result 20 is valid in all paper-general models:
`¬A ⊃ (¬B ⊃ A = B)`. -/
theorem derived20_validInGeneral (A B : Sentence) :
    ValidInGeneral (imp (not A) (imp (not B) (eq A B))) := by
  intro M
  change M.toHenkinModel.models (.imp (.not A) (.imp (.not B) (.eq A B)))
  rw [HenkinModel.models_imp, HenkinModel.models_imp]
  intro hNotA hNotB
  have hNotA' : ¬ M.toHenkinModel.models A := by simpa [not] using hNotA
  have hNotB' : ¬ M.toHenkinModel.models B := by simpa [not] using hNotB
  exact ⟨fun hA => False.elim (hNotA' hA), fun hB => False.elim (hNotB' hB)⟩

/-- Quoted result 21 holds in a single paper-general model once the model class is
strengthened by the explicit higher-order argument-congruence principle
`EqAppArgSound`. -/
theorem derived21_models_of_eqAppArgSound
    {α β : HTy}
    (M : GeneralModel)
    (f g : ClosedTerm (α ⇒ β)) (t u : ClosedTerm α)
    (hSound : EqAppArgSound M) :
    HenkinModel.models M.toHenkinModel
      (imp (eq f g) (imp (eq t u) (eq (.app f t) (.app g u)))) := by
  let HM := M.toHenkinModel
  have hEmpty : ∀ {τ} (v : Var [] τ), HM.adm τ (emptyValuation v) := fun v => nomatch v
  have hg := HenkinModel.denote_admissible HM hEmpty g
  have ht := HenkinModel.denote_admissible HM hEmpty t
  have hu := HenkinModel.denote_admissible HM hEmpty u
  change HM.models (.imp (.eq f g) (.imp (.eq t u) (.eq (.app f t) (.app g u))))
  rw [HenkinModel.models_imp, HenkinModel.models_imp]
  intro hfg htu
  exact HenkinModel.eqv_trans HM
    (HenkinModel.eqv_arr_apply HM hfg ht)
    (hSound _ hg ht hu htu)

/-- Quoted result 21 becomes paper-general valid once the model class is
strengthened by the explicit higher-order argument-congruence principle
`EqAppArgSound`. This isolates the exact semantic seam still blocking an
unconditional extensional soundness theorem for the current `GeneralModel`
interface. -/
theorem derived21_validInGeneral_of_eqAppArgSound
    {α β : HTy}
    (f g : ClosedTerm (α ⇒ β)) (t u : ClosedTerm α)
    (hSound : ∀ M : GeneralModel, EqAppArgSound M) :
    ValidInGeneral (imp (eq f g) (imp (eq t u) (eq (.app f t) (.app g u)))) := fun M =>
  derived21_models_of_eqAppArgSound M f g t u (hSound M)

/-- Quoted result 21 is unconditionally valid in all paper-standard models,
because standard models satisfy `EqAppArgSound`. -/
theorem derived21_validInStandard
    {α β : HTy}
    (f g : ClosedTerm (α ⇒ β)) (t u : ClosedTerm α) :
    ValidInStandard (imp (eq f g) (imp (eq t u) (eq (.app f t) (.app g u)))) := fun M =>
  derived21_models_of_eqAppArgSound (StandardModel.toGeneralModel M) f g t u
    (eqAppArgSound_of_standardModel M)

/-- Quoted result 22 is valid in all paper-general models. -/
theorem derived22_validInGeneral {α β : HTy} :
    ValidInGeneralCtx (derived22 (α := α) (β := β)) := by
  intro M ρ hρ
  classical
  let HM := M.toHenkinModel
  let f := ρ (.vs .vz)
  let g := ρ .vz
  let q := HenkinModel.denote HM
    (pointwiseNePred (firstFun (α := α) (β := β)) (secondFun (α := α) (β := β))) ρ
  have hq : HM.adm (Pred β) q := HenkinModel.denote_admissible HM hρ _
  change HenkinModel.Eqv HM α (f (HM.constDen (.iota β) q)) (g (HM.constDen (.iota β) q)) →
    HenkinModel.Eqv HM (β ⇒ α) f g
  intro hChosen x hx
  by_cases hfgx : HenkinModel.Eqv HM α (f x) (g x)
  · exact hfgx
  · have hqChoice : (q (HM.constDen (.iota β) q)).down :=
      M.iota_sound β q hq ⟨x, hx, by
        simpa [q, f, g, pointwiseNePred, pointwiseEqPred, complementPred, firstFun, secondFun,
          HenkinModel.denote, PreModel.denote, HenkinModel.extend, PreModel.extend] using hfgx⟩
    have hNotChosen :
        ¬ HenkinModel.Eqv HM α (f (HM.constDen (.iota β) q)) (g (HM.constDen (.iota β) q)) := by
      simpa [q, f, g, pointwiseNePred, pointwiseEqPred, complementPred, firstFun, secondFun,
        HenkinModel.denote, PreModel.denote, HenkinModel.extend, PreModel.extend] using hqChoice
    exact False.elim (hNotChosen hChosen)

/-- Quoted result 28 is valid in all paper-general models. -/
theorem derived28_validInGeneral {α : HTy} :
    ValidInGeneralCtx (derived28 (α := α)) := by
  intro M ρ hρ
  classical
  let HM := M.toHenkinModel
  let p := ρ .vz
  let q := HenkinModel.denote HM (complementPred (topPred (α := α))) ρ
  have hq : HM.adm (Pred α) q := HenkinModel.denote_admissible HM hρ _
  change (p (HM.constDen (.iota α) q)).down → ∀ x, HM.adm α x → (p x).down
  intro hpChoice x hx
  by_cases hpx : (p x).down
  · exact hpx
  · exact False.elim (M.iota_sound α q hq ⟨x, hx, hpx⟩ hpChoice)

/-- Quoted result 29 is Henkin's description axiom, already available semantically. -/
theorem derived29_validInGeneral {α : HTy} :
    ValidInGeneralCtx (axiom11 (α := α)) :=
  axiom11_validInGeneral

/-- Partial rebase of quoted result 29 onto the packaged canonical description
model layer: its representative-closed canonical instance belongs to the
theory. -/
theorem derived29_closeFormula_mem_inCanonicalDescriptionModel
    {α : HTy}
    (M : CanonicalClassModel.CanonicalDescriptionModel)
    (ν : M.toCanonicalClassModel.Assignment [α, Pred α]) :
    ClassAssignment.closeFormula ν (axiom11 (α := α)) ∈ M.T :=
  M.classAssignment_closeFormula_axiom11_mem ν

/-- Quoted result 30 is valid in all paper-general models:
`(¬B ⊃ B) ⊃ B`. -/
theorem derived30_validInGeneral (B : Sentence) :
    ValidInGeneral (imp (imp (not B) B) B) := by
  intro M
  classical
  change M.toHenkinModel.models (.imp (.imp (.not B) B) B)
  rw [HenkinModel.models_imp]
  intro h
  by_cases hB : HenkinModel.models M.toHenkinModel B
  · exact hB
  · exact False.elim (hB (h (by simpa [not, HenkinModel.models, PreModel.models] using hB)))

end Mettapedia.Logic.HOL.Henkin1950
