module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypesLongForm
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypesRelation

/-!
# A term of type `Prf φ` gives a proof of `φ`

`SimpleTypesProofs` translates the proofs of simple type theory into terms of `simpleTypes`. This file proves the
converse for every typed term, normal or not: if some term has the type `Prf φ` in the context of the hypotheses `Δ`,
then simple type theory proves `φ` from `Δ` (`proof_of_typing`, `typed_iff_provable`). The formulas are built with `⇒`
and `∀`; the other connectives have definitions with these two.

This is the conservativity of the embedding of simple type theory in the λΠ-calculus modulo rewriting. A. Assaf proved
conservativity for the embeddings of functional pure type systems, by reducibility and without assuming that anything
normalizes (*Conservativity of embeddings in the λΠ calculus modulo rewriting*, TLCA 2015). Here too, nothing is assumed
or proved about normalization of the calculus.

The proof shows that every typed term belongs to its type in the sense of `SimpleTypesRelation`, by induction on the
typing derivation (`belongs_of_typing`). It needs three facts about products: an application of a function to an
argument (`Belongs.apply`), an abstraction (`belongs_lam`) and the product itself (`isType_pi`) belong to the expected
types. The constants `⇒` and `∀` are first replaced by functions that take all their arguments (`SimpleTypesLongForm`).
After this replacement every term of type `El σ` is convertible to the translation of a term of the simple type `σ`
(`term_of_typing`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
open Mettapedia.Logic
open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx lift subst subst0 ctxLookup)
open Mettapedia.GSLT.Dedukti hiding Step
open Mettapedia.GSLT.Dedukti.HOLHub
open Calculus

/-! ## Products -/

theorem termOf_instantiate {Γ : HOL.Ctx Unit} {σ τ : HOL.Ty Unit} {a : HOL.Term NoConstant Γ σ}
    {t : HOL.Term NoConstant (σ :: Γ) τ} (argument : Minimal a) (h : Minimal t) :
    termOf (HOL.instantiate a t) = subst0 (termOf a) (termOf t) := by
  have same := encoding.translate_instantiate t a
  rwa [translate_minimal (argument.instantiate h), translate_minimal argument, translate_minimal h] at same

theorem el_closed (σ : HOL.Ty Unit) : LF.WellScoped 0 (el (codeOf σ)) := .app .con (codeOf_closed σ)

theorem subst0_el (u : LF.Term) (σ : HOL.Ty Unit) : subst0 u (el (codeOf σ)) = el (codeOf σ) :=
  congrArg el (Dedukti.Closed.subst (codeOf_closed σ) 0 u)

theorem proof_of_mem {Γ : HOL.Ctx Unit} {Δ : List (HOL.Formula NoConstant Γ)} {φ : HOL.Formula NoConstant Γ}
    (member : φ ∈ Δ) : Nonempty (HOL.ProofSyntaxModulo [] Δ φ) := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
  exact ⟨.hyp i⟩

/-- Opening a term with the new variable of an extension gives the term back. -/
theorem subst0_variable (W : World) (σ : HOL.Ty Unit) (t : LF.Term) :
    subst0 (.var 0) ((Extension.variable W σ).below t) = t := by
  have same : consAssignment (.var 0) (fun i => .var (i + 1)) = LF.Term.var := funext fun i => by cases i <;> rfl
  exact (subst0_instantiate _ _ _).trans ((congrArg (inst · t) same).trans (instantiate_self t 0))

section
variable {W W' : World} {A B b t u : LF.Term}

/-- What belongs to a type at every further extension belongs to it here. -/
theorem belongs_here {e : Extension W W'}
    (h : ∀ (W'' : World) (e' : Extension W' W''), Belongs W'' (e'.term u) ((e.trans e').term A)) :
    Belongs W' u (e.term A) := by
  have here := h W' (.refl W')
  rw [Extension.term_refl] at here
  exact here

/-- **Application.** The argument has to belong to the domain at every extension. -/
theorem Belongs.apply (function : Belongs W t (.pi A B))
    (argument : ∀ (W' : World) (e : Extension W W'), Belongs W' (e.term u) (e.term A)) :
    Belongs W (.app t u) (subst0 u B) := by
  have here : Belongs W u A := by
    have h := argument W (.refl W)
    rwa [Extension.term_refl, Extension.term_refl] at h
  obtain ⟨P, describes, has⟩ := function
  cases describes with
  | sort _ same => exact absurd (.symm _ _ same) srt_ne_pi
  | basic b same =>
    cases b with
    | set => exact absurd (.symm _ _ same) set_ne_pi
    | el σ =>
      obtain ⟨σ₁, σ₂, rfl, left, right⟩ := pi_el same
      obtain ⟨f, minimalF, convF⟩ := has
      obtain ⟨a, minimalA, convA⟩ := (belongs_basic (.el σ₁) left).mp here
      have type := right.subst closedBodies 0 u
      exact (belongs_basic (.el σ₂) ((congrArg (Conv simpleTypes (subst0 u B)) (subst0_el u σ₂)).mp type)).mpr
        ⟨.app f a, ⟨minimalF, minimalA⟩, Conv.app convF convA⟩
    | prf φ minimal =>
      obtain ⟨proof⟩ := has
      rcases pi_prf minimal same with ⟨p, q, minimalP, minimalQ, convert, left, right⟩ |
        ⟨σ, p, minimalP, convert, left, right⟩
      · obtain ⟨premise⟩ := (belongs_basic (.prf p minimalP) left).mp here
        have type := right.subst closedBodies 0 u
        rw [subst_lift_cancel] at type
        exact (belongs_basic (.prf q minimalQ) type).mpr ⟨.impE (.convert convert proof) premise⟩
      · obtain ⟨a, minimalA, convA⟩ := (belongs_basic (.el σ) left).mp here
        have type : Conv simpleTypes (subst0 u B) (prf (termOf (HOL.instantiate a p))) := by
          rw [termOf_instantiate minimalA minimalP]
          exact .trans _ _ _ (right.subst closedBodies 0 u) (conv_subst_replacement closedBodies _ 0 convA)
        exact (belongs_basic (.prf _ (minimalA.instantiate minimalP)) type).mpr
          ⟨.allE a (.convert convert proof)⟩
  | @pi _ _ D B' R S same none domain body =>
    have parts := Conv.pi_injective confluent headed same
    have persists : Persists R (.refl W) u := fun W'' e' => by
      obtain ⟨Q, describes, has⟩ := argument W'' e'
      exact (describes.unique (e'.term_conv parts.1) (domain W'' ((Extension.refl W).trans e')) _).mp has
    have result := has W (.refl W) u persists
    have type := body W (.refl W) u persists
    rw [Extension.term_refl] at result
    rw [Extension.below_refl] at type
    exact ⟨_, type.conv_type (.symm _ _ (Conv.subst closedBodies parts.2 0 u)), result⟩

/-- A function of a product that is none of the basic types. -/
theorem belongs_of_not_basic (none : ∀ b : Basic W, ¬ Conv simpleTypes (.pi A B) b.type)
    (domain : ∀ (W' : World) (e : Extension W W'), IsType bothSorts W' (e.term A))
    (body : ∀ (W' : World) (e : Extension W W') (u : LF.Term),
      (∀ (W'' : World) (e' : Extension W' W''), Belongs W'' (e'.term u) ((e.trans e').term A)) →
        Belongs W' (.app (e.term t) u) (subst0 u (e.below B))) : Belongs W t (.pi A B) := by
  choose R describes using domain
  have applied : ∀ (W' : World) (e : Extension W W') (u : LF.Term), Persists R e u →
      ∃ P, Describes bothSorts W' (subst0 u (e.below B)) P ∧ P (.app (e.term t) u) :=
    fun W' e u persists => body W' e u fun W'' e' => ⟨_, describes W'' (e.trans e'), persists W'' e'⟩
  choose! S describesBody has using applied
  exact ⟨_, .pi (.refl _) none describes describesBody, has⟩

/-- **Products** of types are types. -/
theorem isType_pi {sorts : Sorts} (le : ∀ s Q, sorts s = some Q → bothSorts s = some Q)
    (domain : ∀ (W' : World) (e : Extension W W'), IsType sorts W' (e.term A))
    (body : ∀ (W' : World) (e : Extension W W') (u : LF.Term),
      (∀ (W'' : World) (e' : Extension W' W''), Belongs W'' (e'.term u) ((e.trans e').term A)) →
        IsType sorts W' (subst0 u (e.below B))) : IsType sorts W (.pi A B) := by
  by_cases basic : ∃ b : Basic W, Conv simpleTypes (.pi A B) b.type
  · obtain ⟨b, same⟩ := basic
    exact ⟨_, .basic b same⟩
  · choose R describes using domain
    have formed : ∀ (W' : World) (e : Extension W W') (u : LF.Term), Persists R e u →
        ∃ P, Describes sorts W' (subst0 u (e.below B)) P :=
      fun W' e u persists => body W' e u fun W'' e' => ⟨_, (describes W'' (e.trans e')).mono le, persists W'' e'⟩
    choose! S describesBody using formed
    exact ⟨_, .pi (.refl _) (fun b same => basic ⟨b, same⟩) describes describesBody⟩

/-- **Abstraction.** -/
theorem belongs_lam (domain : ∀ (W' : World) (e : Extension W W'), IsType bothSorts W' (e.term A))
    (body : ∀ (W' : World) (e : Extension W W') (u : LF.Term),
      (∀ (W'' : World) (e' : Extension W' W''), Belongs W'' (e'.term u) ((e.trans e').term A)) →
        Belongs W' (subst0 u (e.below b)) (subst0 u (e.below B))) : Belongs W (.lam A b) (.pi A B) := by
  by_cases basic : ∃ c : Basic W, Conv simpleTypes (.pi A B) c.type
  · obtain ⟨c, same⟩ := basic
    refine (belongs_basic c same).mpr ?_
    have atVariable {σ : HOL.Ty Unit} (left : Conv simpleTypes A (el (codeOf σ))) : Belongs (W.addVariable σ) b B := by
      have h := body _ (.variable W σ) (.var 0) fun W'' e' => by
        have type := ((Extension.variable W σ).trans e').term_conv left
        rw [((Extension.variable W σ).trans e').term_closed (el_closed σ)] at type
        exact (belongs_basic (.el σ) type).mpr
          ⟨.var (e'.rename .vz), trivial, .of_eq ((inst_var _ _).trans (congrArg LF.Term.var (e'.place_var .vz)))⟩
      rwa [subst0_variable, subst0_variable] at h
    cases c with
    | set => exact absurd (.symm _ _ same) set_ne_pi
    | el σ =>
      obtain ⟨σ₁, σ₂, rfl, left, right⟩ := pi_el same
      obtain ⟨v, minimal, conv⟩ := (belongs_basic (W := W.addVariable σ₁) (.el σ₂) right).mp (atVariable left)
      exact ⟨.lam v, minimal, Conv.lam left conv⟩
    | prf φ minimal =>
      rcases pi_prf minimal same with ⟨p, q, minimalP, minimalQ, convert, left, right⟩ |
        ⟨σ, p, minimalP, convert, left, right⟩
      · have h := body _ (.hypothesis W p) (.srt .type) fun W'' e' => by
          have type := ((Extension.hypothesis W p).trans e').term_conv left
          have renamed : ((Extension.hypothesis W p).trans e').term (prf (termOf p)) =
              prf (termOf (HOL.rename e'.rename p)) :=
            congrArg prf (((Extension.hypothesis W p).trans e').term_termOf minimalP)
          rw [renamed] at type
          exact (belongs_basic (.prf _ ((Minimal.rename_iff _ _).mpr minimalP)) type).mpr
            (proof_of_mem (e'.kept p (List.mem_cons_self ..)))
        have type := ((Extension.hypothesis W p).below_conv right).subst closedBodies 0 (.srt .type)
        have unchanged : (Extension.hypothesis W p).below (lift 1 0 (prf (termOf q))) = lift 1 0 (prf (termOf q)) :=
          instantiate_self _ 1
        rw [unchanged, subst_lift_cancel] at type
        obtain ⟨proof⟩ := (belongs_basic (W := W.addHypothesis p) (.prf q minimalQ) type).mp h
        exact ⟨.convert (.symm _ _ convert) (.impI proof)⟩
      · obtain ⟨proof⟩ := (belongs_basic (W := W.addVariable σ) (.prf p minimalP) right).mp (atVariable left)
        exact ⟨.convert (.symm _ _ convert) (.allI proof)⟩
  · exact belongs_of_not_basic (fun c same => basic ⟨c, same⟩) domain fun W' e u persists =>
      (body W' e u persists).conv (.symm _ _ (Conv.beta (e.term A) (e.below b) u)) (.refl _)

end

/-! ## The nine constants -/

section
variable {W : World}

theorem pi_set_not_basic {B : LF.Term} : ∀ b : Basic W, ¬ Conv simpleTypes (.pi set B) b.type
  | .set, h => set_ne_pi (.symm _ _ h)
  | .el _, h => by
    obtain ⟨_, _, _, left, _⟩ := pi_el h
    exact set_ne_el left
  | .prf _ minimal, h => by
    rcases pi_prf minimal h with ⟨_, _, minimalP, _, _, left, _⟩ | ⟨_, _, _, _, left, _⟩
    · exact set_ne_prf minimalP left
    · exact set_ne_el left

theorem pi_srt_not_basic {A : LF.Term} {s : LF.Srt} : ∀ b : Basic W, ¬ Conv simpleTypes (.pi A (.srt s)) b.type
  | .set, h => set_ne_pi (.symm _ _ h)
  | .el _, h => by
    obtain ⟨_, _, _, _, right⟩ := pi_el h
    exact srt_ne_el right
  | .prf _ minimal, h => by
    rcases pi_prf minimal h with ⟨_, q, _, minimalQ, _, _, right⟩ | ⟨_, _, minimalP, _, _, right⟩
    · have right := right.subst closedBodies 0 (.srt .type)
      rw [subst_lift_cancel] at right
      exact srt_ne_prf minimalQ right
    · exact srt_ne_prf minimalP right

/-- **Each of the nine constants belongs to its type.** -/
theorem constant_belongs {name : String} {type : LF.Term} (found : simpleTypes.constType name = some type) (W : World) :
    Belongs W (longForm name) (long.apply type) := by
  have setType (sorts : Sorts) (W : World) : IsType sorts W set := ⟨_, .basic .set (.refl _)⟩
  have member := declared found
  simp only [declarations, List.mem_cons, LFTyping.Decl.const.injEq, List.not_mem_nil, or_false] at member
  rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact belongs_type.mpr (setType _ W)
  · refine belongs_of_not_basic pi_set_not_basic (fun W' _ => setType _ W') fun W' e u persists => ?_
    obtain ⟨σ, code⟩ := (belongs_basic .set (.refl _)).mp (belongs_here persists)
    exact belongs_type.mpr ⟨_, .basic (.el σ) (Conv.app (.refl _) code)⟩
  · exact belongs_type.mpr ⟨_, .basic (.el .prop) o_prop⟩
  · refine belongs_of_not_basic pi_srt_not_basic (fun W' _ => ⟨_, .basic (.el .prop) o_prop⟩) fun W' e u persists => ?_
    obtain ⟨φ, minimal, formula⟩ := (belongs_basic (.el .prop) o_prop).mp (belongs_here persists)
    exact belongs_type.mpr ⟨_, .basic (.prf φ minimal) (Conv.app (.refl _) formula)⟩
  · refine (belongs_basic (.el (.arr .prop (.arr .prop .prop))) (.symm _ _
      (el_arr_conv (el_o oRule_mem) (el_arr_conv (el_o oRule_mem) (el_o oRule_mem))))).mpr ?_
    exact ⟨.lam (.lam (.imp (.var (.vs .vz)) (.var .vz))), ⟨trivial, trivial⟩,
      Conv.lam o_prop (Conv.lam o_prop (.refl _))⟩
  · refine belongs_of_not_basic pi_set_not_basic (fun W' _ => setType _ W') fun W' e u persists => ?_
    obtain ⟨σ, code⟩ := (belongs_basic .set (.refl _)).mp (belongs_here persists)
    have lifted := code.lift closedBodies 1 0
    rw [Dedukti.Closed.lift (codeOf_closed σ) 1 0] at lifted
    have predicate : Conv simpleTypes (.pi (el u) prop) (el (codeOf (.arr σ .prop))) :=
      .symm _ _ (el_arr_conv (Conv.app (.refl _) (.symm _ _ code)) (el_o oRule_mem))
    refine (belongs_basic (.el (.arr (.arr σ .prop) .prop)) ?_).mpr
      ⟨.lam (.all (.app (.var (.vs .vz)) (.var .vz))), ⟨trivial, trivial⟩, ?_⟩
    · exact .symm _ _ (el_arr_conv (.symm _ _ predicate) (el_o oRule_mem))
    · exact .trans _ _ _ (long_all_one u) (Conv.lam predicate
        (Conv.app (Conv.app (.refl _) lifted) (Conv.lam (Conv.app (.refl _) lifted) (.refl _))))
  · exact (belongs_basic .set (.refl _)).mpr ⟨.base (), .refl _⟩
  · exact (belongs_basic .set (.refl _)).mpr ⟨.prop, .refl _⟩
  · refine belongs_of_not_basic pi_set_not_basic (fun W' _ => setType _ W') fun W' e u persists => ?_
    obtain ⟨σ, codeU⟩ := (belongs_basic .set (.refl _)).mp (belongs_here persists)
    refine belongs_of_not_basic pi_set_not_basic (fun W' _ => setType _ W') fun W'' e' v persists => ?_
    obtain ⟨τ, codeV⟩ := (belongs_basic .set (.refl _)).mp (belongs_here persists)
    have renamed := e'.term_conv codeU
    rw [e'.term_closed (codeOf_closed σ)] at renamed
    exact (belongs_basic .set (.refl _)).mpr ⟨.arr σ τ, Conv.app (Conv.app (.refl _) renamed) codeV⟩

end

/-! ## Every typed term belongs to its type -/

/-- The assignment `γ` gives each variable of a context a term that belongs to its type, at `W` and at every
extension. -/
def Suits (W : World) (Δ : Ctx) (γ : Nat → LF.Term) : Prop :=
  ∀ (i : Nat) (B : LF.Term), ctxLookup Δ i = some B → ∀ (W' : World) (e : Extension W W'),
    Belongs W' (e.term (γ i)) (e.term (inst γ (long.apply B)))

namespace Suits
variable {W W' : World} {Δ : Ctx} {γ : Nat → LF.Term}

theorem extend (h : Suits W Δ γ) (e : Extension W W') : Suits W' Δ fun i => e.term (γ i) := by
  intro i B found W'' e'
  have there := h i B found W'' (e.trans e')
  rwa [← Extension.term_term, ← Extension.term_term, Extension.term_inst e] at there

theorem cons (h : Suits W Δ γ) {u A : LF.Term}
    (first : ∀ (W' : World) (e : Extension W W'), Belongs W' (e.term u) (e.term (inst γ (long.apply A)))) :
    Suits W (A :: Δ) (consAssignment u γ) := by
  intro i B found W' e
  cases i with
  | zero =>
    rw [lookup_cons_zero] at found
    cases found
    rw [long.apply_lift, inst_cons_lift]
    exact first W' e
  | succ i =>
    rw [lookup_cons_succ] at found
    obtain ⟨B, before, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [long.apply_lift, inst_cons_lift]
    exact h i B before W' e

end Suits

/-- **Every typed term belongs to its type**, under every assignment that suits the context. -/
theorem belongs_of_typing {Δ : Ctx} {t A : LF.Term} (typing : LambdaPiModulo simpleTypes Δ t A) :
    ∀ {W : World} {γ : Nat → LF.Term}, Suits W Δ γ →
      Belongs W (inst γ (long.apply t)) (inst γ (long.apply A)) := by
  have opened {W W' : World} (e : Extension W W') (γ : Nat → LF.Term) (u B : LF.Term) :
      subst0 u (e.below (instantiate γ 1 B)) = inst (consAssignment u fun i => e.term (γ i)) B :=
    (congrArg (subst0 u) (e.below_instantiate γ B)).trans (subst0_instantiate _ _ _)
  have suitsOpened {Δ : Ctx} {W W' : World} {γ : Nat → LF.Term} (suits : Suits W Δ γ) (e : Extension W W')
      {u A : LF.Term} (persists : ∀ (W'' : World) (e' : Extension W' W''),
        Belongs W'' (e'.term u) ((e.trans e').term (inst γ (long.apply A)))) :
      Suits W' (A :: Δ) (consAssignment u fun i => e.term (γ i)) :=
    (suits.extend e).cons fun W'' e' => by
      have h := persists W'' e'
      rwa [← Extension.term_term, Extension.term_inst e] at h
  induction typing with
  | @sort _ source target axiomHolds =>
    intro W γ _
    cases source with
    | type =>
      cases axiomHolds
      exact belongs_kind.mpr ⟨_, .sort (s := .type) (Q := IsType noSort) rfl (.refl _)⟩
    | kind => cases axiomHolds
  | var found =>
    intro W γ suits
    have h := suits _ _ found W (.refl W)
    rw [Extension.term_refl, Extension.term_refl] at h
    exact (congrArg (Belongs W · _) (inst_var γ _)).mpr h
  | @con _ name type found =>
    intro W γ _
    have h := constant_belongs found W
    have closedType : LF.WellScoped 0 (long.apply type) := long.apply_wellScoped (closedTypes _ _ found)
    rw [Dedukti.Closed.inst closedType]
    exact (congrArg (Belongs W · _) (Dedukti.Closed.inst (longForm_closed name) γ)).mpr h
  | @pi _ A B s₁ s₂ s₃ _ _ rule domain body =>
    intro W γ suits
    have domainType (W' : World) (e : Extension W W') : Belongs W' (e.term (inst γ (long.apply A))) (.srt s₁) :=
      (congrArg (Belongs W' · _) (e.term_inst γ _)).mpr (domain (suits.extend e))
    have bodyType (W' : World) (e : Extension W W') (u : LF.Term) (persists : ∀ (W'' : World) (e' : Extension W' W''),
        Belongs W'' (e'.term u) ((e.trans e').term (inst γ (long.apply A)))) :
        Belongs W' (subst0 u (e.below (instantiate γ 1 (long.apply B)))) (.srt s₂) :=
      (congrArg (Belongs W' · _) (opened e γ u _)).mpr (body (suitsOpened suits e persists))
    have cases : (s₁ = .type ∧ s₂ = .type ∧ s₃ = .type) ∨ (s₁ = .type ∧ s₂ = .kind ∧ s₃ = .kind) := by
      revert rule
      cases s₁ <;> cases s₂ <;> cases s₃ <;> decide
    rcases cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact belongs_type.mpr (isType_pi noSort_le (fun W' e => belongs_type.mp (domainType W' e))
        fun W' e u persists => belongs_type.mp (bodyType W' e u persists))
    · refine belongs_kind.mpr (isType_pi typeSort_le (fun W' e => ?_)
        fun W' e u persists => belongs_kind.mp (bodyType W' e u persists))
      exact (belongs_type.mp (domainType W' e)).imp fun _ h => h.mono noSort_le
  | @lam _ A B t s₁ s₂ s₃ _ _ rule _ domain _ body =>
    intro W γ suits
    refine belongs_lam (fun W' e => ?_) fun W' e u persists => ?_
    · have h := domain (suits.extend e)
      rw [← Extension.term_inst] at h
      cases s₁ with
      | type => exact (belongs_type.mp h).imp fun _ h => h.mono noSort_le
      | kind => exact (belongs_kind.mp h).imp fun _ h => h.mono typeSort_le
    · rw [opened, opened]
      exact body (suitsOpened suits e persists)
  | @app _ f a A B _ _ function argument =>
    intro W γ suits
    rw [long.apply_subst0, inst, inst, instantiate_subst0]
    refine Belongs.apply (function suits) fun W' e => ?_
    rw [Extension.term_inst, Extension.term_inst]
    exact argument (suits.extend e)
  | conv _ same _ term _ =>
    exact fun suits => (term suits).conv (.refl _) ((long_respects.conv same).instantiate closedBodies _ 0)

/-! ## Conservativity -/

variable {Γ : HOL.Ctx Unit}

theorem lookup_objects : ∀ {Γ : HOL.Ctx Unit} {i : Nat} {B : LF.Term}, ctxLookup (objects Γ) i = some B →
    ∃ (σ : HOL.Ty Unit) (v : HOL.Var Γ σ), i = varIndex v ∧ B = el (codeOf σ)
  | [], i, _, found => by cases i <;> cases found
  | σ :: Γ, 0, _, found => by
    rw [objects, List.map_cons, lookup_cons_zero] at found
    cases found
    exact ⟨σ, .vz, rfl, Dedukti.Closed.lift (el_closed σ) 1 0⟩
  | _ :: Γ, i + 1, _, found => by
    rw [objects, List.map_cons, lookup_cons_succ] at found
    obtain ⟨B, before, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨σ, v, rfl, rfl⟩ := lookup_objects (Γ := Γ) before
    exact ⟨σ, .vs v, rfl, Dedukti.Closed.lift (el_closed σ) 1 0⟩

/-- The variables of simple type theory belong to their types. -/
theorem suits_objects (Δ : List (HOL.Formula NoConstant Γ)) : Suits ⟨Γ, Δ⟩ (objects Γ) LF.Term.var := by
  intro i B found W' e
  obtain ⟨σ, v, rfl, rfl⟩ := lookup_objects found
  have type : e.term (inst LF.Term.var (long.apply (el (codeOf σ)))) = el (codeOf σ) :=
    ((congrArg e.term (instantiate_self _ 0)).trans (congrArg (fun a => e.term (el a)) (long_codeOf σ))).trans
      (e.term_closed (el_closed σ))
  rw [type]
  exact (belongs_basic (.el σ) (.refl _)).mpr
    ⟨.var (e.rename v), trivial, .of_eq ((inst_var _ _).trans (congrArg LF.Term.var (e.place_var v)))⟩

/-- The variables of simple type theory stay, and the variable of a hypothesis is replaced by a term that does not
matter. -/
def withoutProofs : Nat → Nat → LF.Term
  | 0 => LF.Term.var
  | n + 1 => consAssignment (.srt .type) (withoutProofs n)

theorem inst_withoutProofs (t : LF.Term) : ∀ n : Nat, inst (withoutProofs n) (lift n 0 t) = t
  | 0 => (congrArg (inst LF.Term.var) (Mettapedia.GSLT.Dedukti.lift_zero t 0)).trans (instantiate_self t 0)
  | n + 1 => by
    rw [Nat.add_comm n 1, ← lift_lift_same, Nat.add_comm 1 n, withoutProofs, inst_cons_lift]
    exact inst_withoutProofs t n

/-- The type of the proofs of a formula, after the replacement. -/
theorem inst_prf {φ : HOL.Formula NoConstant Γ} (minimal : Minimal φ) (n : Nat) :
    Conv simpleTypes (inst (withoutProofs n) (long.apply (prf (lift n 0 (termOf φ))))) (prf (termOf φ)) := by
  have same : inst (withoutProofs n) (long.apply (lift n 0 (termOf φ))) = long.apply (termOf φ) := by
    rw [long.apply_lift]
    exact inst_withoutProofs _ n
  exact Conv.app (.refl _) ((congrArg (Conv simpleTypes · _) same).mpr (long_termOf minimal))

/-- Every hypothesis of the world is proved there. -/
theorem suits_contextOf {hypotheses : List (HOL.Formula NoConstant Γ)} :
    ∀ {Δ : List (HOL.Formula NoConstant Γ)}, (∀ δ ∈ Δ, δ ∈ hypotheses) → (∀ δ ∈ Δ, Minimal δ) →
      Suits ⟨Γ, hypotheses⟩ (contextOf Δ) (withoutProofs Δ.length)
  | [], _, _ => suits_objects hypotheses
  | δ :: Δ, among, minimal => by
    have ⟨here, before⟩ := List.forall_mem_cons.mp among
    have ⟨minimalHere, minimalBefore⟩ := List.forall_mem_cons.mp minimal
    refine (suits_contextOf before minimalBefore).cons fun W' e => ?_
    have type := e.term_conv (inst_prf minimalHere Δ.length)
    rw [show e.term (prf (termOf δ)) = prf (termOf (HOL.rename e.rename δ)) from
      congrArg prf (e.term_termOf minimalHere)] at type
    exact (belongs_basic (.prf _ ((Minimal.rename_iff _ _).mpr minimalHere)) type).mpr (proof_of_mem (e.kept δ here))

/-- **A term of type `Prf φ` gives a proof of `φ` from the hypotheses.** The term need not be normal, and nothing is
said about its form. -/
theorem proof_of_typing {Δ : List (HOL.Formula NoConstant Γ)} {φ : HOL.Formula NoConstant Γ}
    (hypotheses : ∀ δ ∈ Δ, Minimal δ) (minimal : Minimal φ) {t : LF.Term}
    (typing : LambdaPiModulo simpleTypes (contextOf Δ) t (prf (lift Δ.length 0 (termOf φ)))) :
    Nonempty (HOL.ProofSyntaxModulo [] Δ φ) :=
  (belongs_basic (W := ⟨Γ, Δ⟩) (.prf φ minimal) (inst_prf minimal Δ.length)).mp
    (belongs_of_typing typing (suits_contextOf (fun _ member => member) hypotheses))

/-- **The type `Prf φ` has a term, in the context of the hypotheses, exactly when simple type theory proves `φ` from
them.** -/
theorem typed_iff_provable {Δ : List (HOL.Formula NoConstant Γ)} {φ : HOL.Formula NoConstant Γ}
    (hypotheses : ∀ δ ∈ Δ, Minimal δ) (minimal : Minimal φ) :
    (∃ t, LambdaPiModulo simpleTypes (contextOf Δ) t (prf (lift Δ.length 0 (termOf φ)))) ↔
      Nonempty (HOL.ProofSyntaxModulo [] Δ φ) :=
  ⟨fun ⟨_, typing⟩ => proof_of_typing hypotheses minimal typing, fun ⟨proof⟩ => ⟨_, proof_typed proof⟩⟩

/-- **A term of type `El σ` is a term of the simple type `σ`**, when `⇒` and `∀` are written with all their arguments:
it is convertible to the translation of one. -/
theorem term_of_typing {σ : HOL.Ty Unit} {t : LF.Term}
    (typing : LambdaPiModulo simpleTypes (objects Γ) t (el (codeOf σ))) :
    ∃ u : HOL.Term NoConstant Γ σ, Minimal u ∧ Conv simpleTypes (long.apply t) (termOf u) := by
  have h := belongs_of_typing typing (suits_objects [])
  rw [inst, inst, instantiate_self, instantiate_self] at h
  exact (belongs_basic (W := ⟨Γ, []⟩) (.el σ) (.of_eq (congrArg el (long_codeOf σ)))).mp h

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
