module

public import Mettapedia.OSLF.Syntax.OpenAssignmentChange
public import Mettapedia.GSLT.Compilation.Correctness.FamilyEquality

/-!
# The judgments of an inference, once sorts and values are supplied

`read` is a judgment of a premise after its sorts and unknowns are supplied: `request_read` says that these
are the judgments asked at a firing. `read_push` moves the values along a substitution, `read_lifted` adds
unknowns and variables that the judgment does not use, and `read_unknown` is the value of a new unknown.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SuppliedJudgments

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub weakenSub weakenSub_nil weakenSub_comp bind_weakenSub)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment selfArgs)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (push act actArgs along alongArgs act_push
  actArgs_push actArgs_along alongArgs_cast actArgs_cast act_agree actArgs_agree mapTerm_along mapArgs_along
  argsToSub_variables bindArgs_actArgs rename_act)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise Sequent)
open SortInstantiation (arities change atContext under strictAt strictUnder atContext_strict under_strict)
open GuardedPremises (Local Facts Query supply request unit empty liftCaller)
open ParametricSource (ParameterTerms)

variable {H : Sorts} {U V : Type} {cs : Schemes H Constructor} {rs : Schemes H Relation}

/-! ## Moving a judgment -/

section Moving
variable {B : Frame (Constructor.signature cs V)} {Γ Δ Θ : List (Ty H V)}

/-- A judgment after a substitution of its context. -/
def moved (δ : Local B Γ Δ) (j : JudgmentAt (arities cs rs V) B Γ) : JudgmentAt (arities cs rs V) B Δ :=
  ⟨j.head, bindArgs δ j.arguments⟩

theorem moved_unit (j : JudgmentAt (arities cs rs V) B Γ) : moved (unit B) j = j :=
  congrArg (JudgmentAt.mk j.head) (bindArgs_id j.arguments)

/-- A judgment with its variables renamed. -/
def renamed (r : Ren (ParameterTerms cs B) Γ Δ) (j : JudgmentAt (arities cs rs V) B Γ) :
    JudgmentAt (arities cs rs V) B Δ :=
  ⟨j.head, renameArgs r j.arguments⟩

theorem weaken_eq (bs : List (Ty H V)) (j : JudgmentAt (arities cs rs V) B Γ) :
    j.weaken bs = renamed (cs := cs) (B := B) (Δ := bs ++ Γ)
      (fun _ v => weakenVar (S := ParameterTerms cs B) bs v) j := by
  refine congrArg (fun r => (⟨j.head, renameArgs (S := ParameterTerms cs B) r j.arguments⟩ :
    JudgmentAt (arities cs rs V) B (bs ++ Γ))) ?_
  funext s v
  exact (DerivedSigMor.weakenVar_signature (U := Constructor.signature cs V) B.arity bs v).symm

theorem moved_renamed (r : Ren (ParameterTerms cs B) Γ Δ) (δ : Local B Δ Θ)
    (j : JudgmentAt (arities cs rs V) B Γ) : moved δ (renamed r j) = moved (fun s v => δ s (r s v)) j :=
  congrArg (JudgmentAt.mk j.head) (bindArgs_rename r δ j.arguments)

theorem renamed_moved (δ : Local B Γ Δ) (r : Ren (ParameterTerms cs B) Δ Θ)
    (j : JudgmentAt (arities cs rs V) B Γ) :
    renamed r (moved δ j) = moved (fun s v => rename r (δ s v)) j :=
  congrArg (JudgmentAt.mk j.head) (renameArgs_bind δ r j.arguments)

/-- Weakening and then substituting below the new variables is substituting and then weakening. -/
theorem moved_weaken (δ : Local B Γ Δ) (bs : List (Ty H V)) (j : JudgmentAt (arities cs rs V) B Γ) :
    moved (liftSub δ bs) (j.weaken bs) = (moved δ j).weaken bs := by
  rw [weaken_eq, weaken_eq, moved_renamed, renamed_moved]
  refine congrArg (fun κ => moved κ j) ?_
  funext s v
  exact ContextualAssignment.liftSub_weakenVar δ bs s v

end Moving

/-! ## The judgments of a premise -/

section Reading
variable {A : Frame (Constructor.signature cs U)} {B : Frame (Constructor.signature cs V)}
  {Ω Δ : List (Ty H V)} (σ : U → Ty H V)

/-- A judgment with its sorts changed, and its variables read in a new context. -/
def mapped {Ξ : List (Ty H U)} (ν : VarMap (Ty.subst σ) Ξ Δ) (j : JudgmentAt (arities cs rs U) A Ξ) :
    JudgmentAt (arities cs rs V) ((change cs rs σ).frame A) Δ :=
  ⟨j.head.subst σ, castArgsArity
    (T := ContextualFamily.signature (Constructor.signature cs V)
      ((Constructor.change cs σ).toDerived.mapDeclaration A.arity))
    (Occurrence.arity_subst Relation.fields σ j.head).symm
    (mapArgs ((Constructor.change cs σ).withFamily A.arity) ν j.arguments)⟩

/-- The binders of a premise, after the change of sorts, in front of the caller's context. -/
def image : (bs : List (Ty H U)) → VarMap (Ty.subst σ) (bs ++ []) (bs.map (Ty.subst σ) ++ Δ)
  | [], _, v => nomatch v
  | _ :: _, _, .zero => .zero
  | _ :: bs, s, .succ v => .succ (image bs s v)

variable (θ : OpenAssignment ((change cs rs σ).frame A).arity B.arity Ω)

/-- **A judgment of a premise, once sorts and values are supplied.** -/
def read (bs : List (Ty H U)) (j : JudgmentAt (arities cs rs U) A (bs ++ [])) :
    JudgmentAt (arities cs rs V) B (bs.map (Ty.subst σ) ++ Ω) :=
  supply θ (liftCaller (bs.map (Ty.subst σ)) (unit B)) (unit B) (mapped σ (image σ bs) j)

/-- What is supplied to a judgment depends on its variables only through their values. -/
theorem supply_agree {Ξ : List (Ty H U)} {Ξ₁ Ξ₂ : List (Ty H V)} (ρ : Local B Ω Δ)
    (ν₁ : VarMap (Ty.subst σ) Ξ Ξ₁) (ν₂ : VarMap (Ty.subst σ) Ξ Ξ₂) (κ₁ : Local B Ξ₁ Δ) (κ₂ : Local B Ξ₂ Δ)
    (same : ∀ s v, κ₁ _ (ν₁ s v) = κ₂ _ (ν₂ s v)) (j : JudgmentAt (arities cs rs U) A Ξ) :
    supply θ ρ κ₁ (mapped σ ν₁ j) = supply θ ρ κ₂ (mapped σ ν₂ j) := by
  refine congrArg (JudgmentAt.mk (j.head.subst σ)) ?_
  exact (actArgs_cast θ ρ κ₁ _ _).trans ((congrArg _ (actArgs_agree (Constructor.change cs σ) θ ρ ν₁ ν₂ κ₁ κ₂
    same j.arguments)).trans (actArgs_cast θ ρ κ₂ _ _).symm)

theorem cast_mapped {Ξ : List (Ty H U)} {Ξ₁ Ξ₂ : List (Ty H V)} (h : Ξ₁ = Ξ₂)
    (ν : VarMap (Ty.subst σ) Ξ Ξ₁) (j : JudgmentAt (arities cs rs U) A Ξ) :
    (h ▸ mapped σ ν j : JudgmentAt (arities cs rs V) ((change cs rs σ).frame A) Ξ₂) =
      mapped σ (fun s v => castVarCtx h (ν s v)) j := by
  subst h; rfl

theorem image_cast : ∀ (bs : List (Ty H U)) (h : (bs ++ []).map (Ty.subst σ) = bs.map (Ty.subst σ) ++ [])
    (s : Ty H U) (v : Var (bs ++ []) s),
    liftSub (empty B (Δ := Ω)) (bs.map (Ty.subst σ)) _ (castVarCtx h (mapVar (Ty.subst σ) s v)) =
      .var (image σ bs s v)
  | [], _, _, v => nomatch v
  | b :: bs, h, _, .zero => by
      have rest : (bs ++ []).map (Ty.subst σ) = bs.map (Ty.subst σ) ++ [] := (List.cons.inj h).2
      exact congrArg (liftSub (empty B (Δ := Ω)) ((b :: bs).map (Ty.subst σ)) _)
        (castVarCtx_zero (s := b.subst σ) rest)
  | b :: bs, h, s, .succ v => by
      have rest : (bs ++ []).map (Ty.subst σ) = bs.map (Ty.subst σ) ++ [] := (List.cons.inj h).2
      refine (congrArg (liftSub (empty B (Δ := Ω)) ((b :: bs).map (Ty.subst σ)) _)
        (castVarCtx_succ (t := b.subst σ) rest (mapVar (Ty.subst σ) s v))).trans ?_
      exact congrArg weaken (image_cast bs rest s v)

/-- **The request of a premise** consists of its judgments as they are read. -/
theorem request_read (hs : Facts rs B Ω) (q : HypotheticalPremise (arities cs rs U) A []) :
    request θ (unit B) (empty B) hs (under σ q) =
      ⟨q.binders.map (Ty.subst σ) ++ Ω, q.hypotheses.map (read σ θ q.binders) ++
        hs.map (·.weaken (q.binders.map (Ty.subst σ))), read σ θ q.binders q.judgment⟩ := by
  have each (j : JudgmentAt (arities cs rs U) A (q.binders ++ [])) :
      supply θ (liftCaller (q.binders.map (Ty.subst σ)) (unit B))
        (liftSub (empty B) (q.binders.map (Ty.subst σ)))
        ((List.map_append (f := Ty.subst σ) (l₁ := q.binders) (l₂ := []) ▸ strictAt σ j :
          JudgmentAt (arities cs rs V) ((change cs rs σ).frame A)
            (q.binders.map (Ty.subst σ) ++ [].map (Ty.subst σ)))) = read σ θ q.binders j := by
    refine (congrArg (supply θ _ _) (cast_mapped σ _ (mapVar (Ty.subst σ)) j)).trans ?_
    exact supply_agree σ θ _ _ _ _ _ (image_cast σ q.binders _) j
  rw [under_strict]
  have hypotheses : (q.hypotheses.map fun j => (List.map_append (f := Ty.subst σ) (l₁ := q.binders) (l₂ := []) ▸
      strictAt σ j : JudgmentAt (arities cs rs V) ((change cs rs σ).frame A)
        (q.binders.map (Ty.subst σ) ++ [].map (Ty.subst σ)))).map
      (supply θ (liftCaller (q.binders.map (Ty.subst σ)) (unit B))
        (liftSub (empty B) (q.binders.map (Ty.subst σ)))) = q.hypotheses.map (read σ θ q.binders) := by
    rw [List.map_map]
    exact List.map_congr_left fun j _ => each j
  simp only [request, strictUnder]
  rw [hypotheses, each]
  rfl

/-- The values moved along a substitution. -/
theorem image_lift (δ : Local B Ω Δ) : ∀ (bs : List (Ty H U)) (s : Ty H U) (v : Var (bs ++ []) s),
    liftSub δ (bs.map (Ty.subst σ)) _ (image σ bs s v) = .var (image σ bs s v)
  | [], _, v => nomatch v
  | _ :: _, _, .zero => rfl
  | _ :: bs, s, .succ v => congrArg weaken (image_lift δ bs s v)

theorem read_push (δ : Local B Ω Δ) (bs : List (Ty H U)) (j : JudgmentAt (arities cs rs U) A (bs ++ [])) :
    read σ (push δ θ) bs j = moved (liftSub δ (bs.map (Ty.subst σ))) (read σ θ bs j) := by
  have ambient : (fun s v => bind (liftCaller (bs.map (Ty.subst σ)) (unit B)) (δ s v)) =
      fun s v => bind (liftSub δ (bs.map (Ty.subst σ))) (liftCaller (bs.map (Ty.subst σ)) (unit B) s v) := by
    unfold liftCaller
    rw [weakenSub_comp, bind_weakenSub]
    refine congrArg (weakenSub (S := ParameterTerms cs B) (bs.map (Ty.subst σ))) ?_
    funext s v
    exact bind_id (δ s v)
  have first : read σ (push δ θ) bs j = supply θ
      (fun s v => bind (liftCaller (bs.map (Ty.subst σ)) (unit B)) (δ s v)) (unit B)
      (mapped σ (image σ bs) j) :=
    congrArg (JudgmentAt.mk (j.head.subst σ)) (actArgs_push δ θ _ _ _)
  have second : moved (liftSub δ (bs.map (Ty.subst σ))) (read σ θ bs j) = supply θ
      (fun s v => bind (liftSub δ (bs.map (Ty.subst σ))) (liftCaller (bs.map (Ty.subst σ)) (unit B) s v))
      (liftSub δ (bs.map (Ty.subst σ))) (mapped σ (image σ bs) j) :=
    congrArg (JudgmentAt.mk (j.head.subst σ)) (bindArgs_actArgs θ _ _ _ _)
  rw [first, second, ambient]
  exact supply_agree σ θ _ _ _ _ _ (fun s v => (image_lift σ δ bs s v).symm) j

/-- The conclusion of an inference, once sorts and values are supplied. -/
def answer (j : JudgmentAt (arities cs rs U) A []) : JudgmentAt (arities cs rs V) B Ω :=
  supply θ (unit B) (empty B) (atContext σ j)

theorem answer_push (δ : Local B Ω Δ) (j : JudgmentAt (arities cs rs U) A []) :
    answer σ (push δ θ) j = moved δ (answer σ θ j) := by
  refine congrArg (JudgmentAt.mk (atContext σ j).head) ?_
  refine (actArgs_push δ θ _ _ _).trans (Eq.trans ?_ (bindArgs_actArgs θ _ _ _ _).symm)
  refine congrArg₂ (fun ρ κ => actArgs θ ρ κ (atContext σ j).arguments) ?_ ?_
  · funext s v
    exact bind_id (δ s v)
  · funext s v
    exact nomatch v

end Reading

end Mettapedia.GSLT.Compilation.Correctness.SuppliedJudgments
