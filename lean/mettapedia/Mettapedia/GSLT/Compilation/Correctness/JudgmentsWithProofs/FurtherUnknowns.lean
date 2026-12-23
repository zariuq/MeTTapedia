module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Tables

/-!
# Reading an inference that has further unknowns and variables

The premises of an inference get variables for the proofs of their hypotheses, in front of their own
binders, and the inference gets unknowns for the proofs of its premises. A judgment that uses neither is
read as before (`read_lifted`), and a new unknown at its own variables is read as its value
(`read_unknown`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub weakenSub weakenSub_nil)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment selfArgs)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act actArgs along alongArgs actArgs_along
  actArgs_cast alongArgs_cast mapArgs_along argsToSub_variables rename_act bindArgs_actArgs actArgs_agree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise Sequent)
open SortInstantiation (arities change atContext atContext_strict strictAt)
open GuardedPremises (Local Facts Query supply unit empty liftCaller)
open ParametricSource (ParameterTerms)
open SuppliedJudgments

variable {H : Sorts} {U V : Type} {cs : Schemes H Constructor} {rs : Schemes H Relation}

/-! ## Variables for proofs -/

section Variables
variable (P : ProofSort H)

/-- The binders of a premise behind `m` variables for proofs. -/
def guarded : Nat → List (Ty H U) → List (Ty H U)
  | 0, bs => bs
  | m + 1, bs => P.at U :: guarded m bs

/-- A variable of the premise, read behind the variables for proofs. -/
def pass {Γ : List (Ty H U)} : (m : Nat) → (bs : List (Ty H U)) → (s : Ty H U) → Var (bs ++ Γ) s →
    Var (guarded P m bs ++ Γ) s
  | 0, _, _, v => v
  | m + 1, bs, s, v => .succ (pass m bs s v)

/-- The variables for proofs. -/
def proofVar {Γ : List (Ty H U)} : (m : Nat) → (bs : List (Ty H U)) → Fin m →
    Var (guarded P m bs ++ Γ) (P.at U)
  | _ + 1, _, ⟨0, _⟩ => .zero
  | m + 1, bs, ⟨i + 1, h⟩ => .succ (proofVar m bs ⟨i, Nat.lt_of_succ_lt_succ h⟩)

variable (σ : U → Ty H V) {Δ : List (Ty H V)}

/-- The same after the change of sorts. -/
def across : (m : Nat) → (bs : List (Ty H U)) → (s : Ty H V) → Var (bs.map (Ty.subst σ) ++ Δ) s →
    Var ((guarded P m bs).map (Ty.subst σ) ++ Δ) s
  | 0, _, _, v => v
  | m + 1, bs, s, v => .succ (across m bs s v)

theorem image_pass : ∀ (m : Nat) (bs : List (Ty H U)) (s : Ty H U) (v : Var (bs ++ []) s),
    image (Δ := Δ) σ (guarded P m bs) s (pass P m bs s v) = across P σ m bs _ (image σ bs s v)
  | 0, _, _, _ => rfl
  | m + 1, bs, s, v => congrArg Var.succ (image_pass m bs s v)

theorem across_weaken : ∀ (m : Nat) (bs : List (Ty H U)) (s : Ty H V) (v : Var Δ s),
    across P σ m bs s (weakenVar (S := Constructor.signature cs V) (bs.map (Ty.subst σ)) v) =
      weakenVar (S := Constructor.signature cs V) ((guarded P m bs).map (Ty.subst σ)) v
  | 0, _, _, _ => rfl
  | m + 1, bs, s, v => congrArg Var.succ (across_weaken m bs s v)

/-- A substitution of the variables of a premise extends to the variables for proofs, when there are none
of these or there is a term for them. -/
theorem exists_across {B : Frame (Constructor.signature cs V)} {Θ : List (Ty H V)} :
    ∀ (m : Nat) (bs : List (Ty H U)) (τ : Local B (bs.map (Ty.subst σ) ++ Δ) Θ)
      (_ : m = 0 ∨ Nonempty (Term (ParameterTerms cs B) Θ (P.at V))),
      ∃ τ' : Local B ((guarded P m bs).map (Ty.subst σ) ++ Δ) Θ, ∀ s v, τ' s (across P σ m bs s v) = τ s v
  | 0, _, τ, _ => ⟨τ, fun _ _ => rfl⟩
  | m + 1, bs, τ, available => by
      obtain ⟨p⟩ := available.resolve_left (Nat.succ_ne_zero m)
      obtain ⟨τ', agree⟩ := exists_across m bs τ (.inr ⟨p⟩)
      exact ⟨fun s v => match v with
        | .zero => p
        | .succ v => τ' s v, agree⟩
end Variables

/-! ## An unknown at its own variables -/

section Own
variable (A : Frame (Constructor.signature cs U))

/-- An unknown at the variables that it may depend on. -/
def atOwn (n : A.Names) : Term (ParameterTerms cs A) ((A.arity n).1 ++ []) (A.arity n).2 :=
  .op (S := ParameterTerms cs A) (.inr (.mk (declaration := A.arity) n))
    (renameArgs (S := ParameterTerms cs A)
      (fun _ v => injPrefix (S := ParameterTerms cs A) (A.arity n).1 v)
      (selfArgs (T := ParameterTerms cs A) (A.arity n).1))

theorem argsToSub_actArgs {S : Signature} {X W : Type} {d : W → MetaArity S} {e : X → MetaArity S}
    {Γ Ξ Δ : Ctx S} (a : OpenAssignment d e Γ) (ρ : Sub (ContextualFamily.signature S e) Γ Δ)
    (κ : Sub (ContextualFamily.signature S e) Ξ Δ) :
    ∀ (ps : Ctx S) (xs : Args (ContextualFamily.signature S d) (ps.map fun s => ([], s)) Ξ) (s : S.Srt)
      (v : Var ps s), argsToSub (actArgs a ρ κ xs) s v = act a ρ κ (argsToSub xs s v)
  | [], _, _, v => nomatch v
  | _ :: _, .cons x xs, _, .zero => by
      rw [actArgs_first]; rfl
  | _ :: ps, .cons x xs, s, .succ v => by
      rw [actArgs_first]
      exact argsToSub_actArgs a ρ κ ps xs s v

theorem image_prefix {B : Frame (Constructor.signature cs V)} {Ω : List (Ty H V)} (σ : U → Ty H V) :
    ∀ (bs : List (Ty H U)) (s : Ty H U) (v : Var bs s),
      image (Δ := Ω) σ bs s (injPrefix (S := ParameterTerms cs A) (Γ := []) bs v) =
        injPrefix (S := ParameterTerms cs B) (Γ := Ω) (bs.map (Ty.subst σ)) (mapVar (Ty.subst σ) s v)
  | [], _, v => nomatch v
  | _ :: _, _, .zero => rfl
  | _ :: bs, s, .succ v => congrArg Var.succ (image_prefix (B := B) σ bs s v)

/-- **An unknown at its own variables is read as its value.** -/
theorem read_atOwn {rs : Schemes H Relation} {B : Frame (Constructor.signature cs V)} {Ω : List (Ty H V)}
    (σ : U → Ty H V) (θ : OpenAssignment ((change cs rs σ).frame A).arity B.arity Ω) (n : A.Names) :
    readTerm σ θ (A.arity n).1 (atOwn A n) = θ n := by
  have values : argsToSub (actArgs θ (GuardedPremises.liftCaller ((A.arity n).1.map (Ty.subst σ)) (unit B)) (unit B)
      (castArgsArity (T := ContextualFamily.signature (Constructor.signature cs V)
          ((Constructor.change cs σ).toDerived.mapDeclaration A.arity))
        (mapFlatArity (Ty.subst σ) (A.arity n).1)
        (mapArgs ((Constructor.change cs σ).withFamily A.arity) (image σ (A.arity n).1)
          (renameArgs (S := ParameterTerms cs A)
            (fun _ v => injPrefix (S := ParameterTerms cs A) (A.arity n).1 v)
            (selfArgs (T := ParameterTerms cs A) (A.arity n).1))))) =
      fun _ v => .var (injPrefix (S := ParameterTerms cs B) ((A.arity n).1.map (Ty.subst σ)) v) := by
    funext s v
    refine (argsToSub_actArgs θ _ (unit B) _ _ s v).trans ?_
    have variables' := congrArg (fun xs => argsToSub (castArgsArity (T := ContextualFamily.signature
        (Constructor.signature cs V) ((Constructor.change cs σ).toDerived.mapDeclaration A.arity))
        (mapFlatArity (Ty.subst σ) (A.arity n).1) xs) s v)
      (mapArgs_rename ((Constructor.change cs σ).withFamily A.arity)
        (image (Δ := Ω) σ (A.arity n).1)
        (fun _ v => injPrefix (S := ParameterTerms cs A) (Γ := []) (A.arity n).1 v)
        (selfArgs (T := ParameterTerms cs A) (A.arity n).1))
    exact congrArg (ContextualFamily.OpenAssignment.act θ _ (unit B)) (variables'.trans
      (ContextualFamily.OpenAssignment.argsToSub_variables (Constructor.change cs σ)
        (A.arity n).1 _ (fun _ v => injPrefix (S := ParameterTerms cs B) ((A.arity n).1.map (Ty.subst σ)) v)
        (fun s v => (image_prefix (B := B) A σ (A.arity n).1 s v).symm) s v))
  refine Eq.trans (congrArg (fun κ => bind (ContextualAssignment.joinSub κ
    (GuardedPremises.liftCaller ((A.arity n).1.map (Ty.subst σ)) (unit B))) (θ n)) values) ?_
  refine Eq.trans (congrArg (fun κ => bind κ (θ n))
    (DerivedSigMor.joinSub_injPrefix_weakenVar (V := ParameterTerms cs B) ((A.arity n).1.map (Ty.subst σ))
      (fun _ v => v))) ?_
  exact bind_id _

end Own

/-! ## Further unknowns -/

section Unknowns
variable {A : Frame (Constructor.signature cs U)} {N : Type}
  (new : N → MetaArity (Constructor.signature cs U))

/-- The unknowns of an inference together with new ones. -/
abbrev extended (A : Frame (Constructor.signature cs U)) (new : N → MetaArity (Constructor.signature cs U)) :
    Frame (Constructor.signature cs U) :=
  ⟨A.Names ⊕ N, Sum.elim A.arity new⟩

/-- A judgment of an inference, read with new unknowns and behind variables for proofs. -/
def lifted (P : ProofSort H) (m : Nat) {bs : List (Ty H U)} (j : JudgmentAt (arities cs rs U) A (bs ++ [])) :
    JudgmentAt (arities cs rs U) (extended A new) (guarded P m bs ++ []) :=
  ⟨j.head, renameArgs (S := ParameterTerms cs (extended A new)) (pass P m bs)
    (alongArgs (e := (extended A new).arity) Sum.inl j.arguments)⟩

/-- A new unknown at the variables that it may depend on. -/
abbrev unknown (k : N) : Term (ParameterTerms cs (extended A new)) ((new k).1 ++ []) (new k).2 :=
  atOwn (extended A new) (.inr k)

variable {B : Frame (Constructor.signature cs V)} {Ω : List (Ty H V)} (σ : U → Ty H V)
  (θ : OpenAssignment ((change cs rs σ).frame (extended A new)).arity B.arity Ω)

/-- The values of the old unknowns. -/
def olds : OpenAssignment ((change cs rs σ).frame A).arity B.arity Ω := fun i => θ (.inl i)

/-- **A judgment that uses no new unknown and no variable for a proof is read as before.** -/
theorem read_lifted (P : ProofSort H) (m : Nat) (bs : List (Ty H U))
    (j : JudgmentAt (arities cs rs U) A (bs ++ [])) :
    read σ θ (guarded P m bs) (lifted new P m j) =
      renamed (across P σ m bs) (read σ (olds new σ θ) bs j) := by
  have ambient : (fun s v => rename (S := ParameterTerms cs B) (across P σ m bs)
      (liftCaller (bs.map (Ty.subst σ)) (unit B (Δ := Ω)) s v)) =
      liftCaller ((guarded P m bs).map (Ty.subst σ)) (unit B) := by
    funext s v
    refine congrArg (Term.var (S := ParameterTerms cs B)) ?_
    refine (congrArg (across P σ m bs s) (DerivedSigMor.weakenVar_signature
      (U := Constructor.signature cs V) B.arity (bs.map (Ty.subst σ)) v)).trans ?_
    exact (across_weaken P σ m bs s v).trans (DerivedSigMor.weakenVar_signature
      (U := Constructor.signature cs V) B.arity ((guarded P m bs).map (Ty.subst σ)) v).symm
  have first : read σ θ (guarded P m bs) (lifted new P m j) = supply (rs := rs) (olds new σ θ)
      (liftCaller ((guarded P m bs).map (Ty.subst σ)) (unit B)) (unit B)
      (mapped σ (fun s v => image σ (guarded P m bs) s (pass P m bs s v)) j) := by
    refine congrArg (JudgmentAt.mk (j.head.subst σ)) ?_
    refine (actArgs_cast θ _ _ _ _).trans (Eq.trans ?_ (actArgs_cast (olds new σ θ) _ _ _ _).symm)
    refine congrArg _ ?_
    refine (congrArg (actArgs θ _ _) ((mapArgs_rename ((Constructor.change cs σ).withFamily
      (extended A new).arity) (image σ (guarded P m bs)) (pass P m bs) _).trans
        (mapArgs_along (Constructor.change cs σ) (e := (extended A new).arity) Sum.inl _ j.arguments))).trans ?_
    exact actArgs_along (e := ((change cs rs σ).frame (extended A new)).arity) Sum.inl θ _ _ _
  have second : renamed (across P σ m bs) (read σ (olds new σ θ) bs j) = supply (rs := rs) (olds new σ θ)
      (fun s v => rename (S := ParameterTerms cs B) (across P σ m bs)
        (liftCaller (bs.map (Ty.subst σ)) (unit B) s v))
      (fun s v => .var (across P σ m bs s v)) (mapped σ (image σ bs) j) := by
    refine congrArg (JudgmentAt.mk (j.head.subst σ)) ?_
    refine (bindArgs_var_eq_renameArgs (S := ParameterTerms cs B) (across P σ m bs) _).symm.trans ?_
    refine (bindArgs_actArgs (olds new σ θ) _ _ _ _).trans ?_
    refine congrArg (fun ρ => actArgs (olds new σ θ) ρ _ _) ?_
    funext s v
    exact bind_var_eq_rename (S := ParameterTerms cs B) (across P σ m bs) _
  rw [first, second, ambient]
  exact supply_agree σ (olds new σ θ) _ (fun s v => image σ (guarded P m bs) s (pass P m bs s v))
    (image σ bs) (unit B) (fun s v => .var (across P σ m bs s v))
    (fun s v => congrArg (Term.var (S := ParameterTerms cs B)) (image_pass P σ m bs s v)) j

/-- **A new unknown at its own variables is read as its value.** -/
theorem read_unknown (k : N) :
    readTerm σ θ (new k).1 (unknown (cs := cs) (A := A) new k) = θ (.inr k) :=
  read_atOwn (extended A new) σ θ (.inr k)
end Unknowns

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
