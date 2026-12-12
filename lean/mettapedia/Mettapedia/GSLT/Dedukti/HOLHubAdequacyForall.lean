module

public import Mettapedia.GSLT.Dedukti.HOLHubAdequacy
public import Mettapedia.Logic.HOL.CoreReduction

/-!
# Adequacy of the STTfa hub with universal quantification, modulo the coding of witnesses

`HOLHubAdequacy` proves that every normal inhabitant of `eps (tr φ)` comes from
a HOL proof when `φ` and the hypotheses are closed implicational formulas.
This module adds universal quantification.

**Exactness fails there** (`HOLHubAdequacy.sttfa_not_exactly_adequate`): a
∀-witness of a normal inhabitant can be an object of the hub that is the
translation of no HOL term, such as the bare connective `and`.  So adequacy
holds modulo the coding of witnesses.

**The coding** (`Coded`).  A hypothesis is a variable at a position that holds
no object; an abstraction binds a hypothesis, at a type of the shape of the
types of proofs, or an object, at the computed decoding of its type; an
application applies a proof to a proof, or to a ∀-witness that is the
translation, with computed domains, of a core HOL term placed among the
variables.  The placement is a renaming `ρ` of the HOL context of objects into
the variables of the framework.

**Contexts** (`Scoped`).  Each object sits at its place, at a type converting
with the decoding of its type; every other variable is a hypothesis, at a type
converting with the type of the proofs of a placed hypothesis.  Hypotheses
(`Scoped.extendHyp`) and objects (`Scoped.extendObj`, which weakens the
hypotheses) extend such contexts.

**The types of proofs of all formulas.**  The normal type of the proofs of a
β-normal formula is normal in every context (`epsNF_normal_all`, through the
fact that lifting keeps a term normal, `normal_lift`), distinct formulas have
distinct ones (`epsNF_injective_all`), and the type of the proofs of every
formula converts with it (`conv_eps_epsNF`).  Types of proofs have the shape of
products over `eps` (`ProofShape`), and no such normal type converts with an
object type (`ProofShape.not_conv_objTree`).

**Adequacy** (`adequacy_coded`).  By induction on the coding, with typing
inversion, uniqueness of types (`proofTheory_unique`), and the typing of placed
translations with computed domains (`translateNF_typed_scoped`): a coded
normal term typed in such a context proves every core formula whose placed
type of proofs its type converts with.  A proof is moved between two such
formulas along their common normal form, by the retyping step of the checker,
which converts core formulas (`transfer`, through
`Logic.HOL.CoreConversion.of_normalForm`).

* `sttfa_adequate_coded`: closed core hypotheses and conclusion.
* `sttfa_adequate_coded_open`: a core formula with free objects, in the
  context of their decodings.

**Controls.**  `λ x. λ h. h` gives back `∀ x. pred x ⇒ pred x`
(`predSelf_adequate`), and `λ h. h point` gives back
`(∀ x. pred x) ⇒ pred point` (`predInstance_adequate`).  The bare-`and`
witness of exact adequacy's failure is coded for no placement
(`sttfa_coding_needed`).

**Scope.**  The theorems are about normal terms of the typed STTfa hub of
`HOLHubProofs`; normalization of its typed terms is not proved here.  The
formulas, the hypotheses and the witnesses are core, because the retyping step
of `ProofSyntaxModulo` converts core terms only.

## References

- D. Cousineau and G. Dowek, *Embedding Pure Type Systems in the Lambda-Pi-Calculus Modulo*,
  TLCA 2007, LNCS 4583, 102–117 (adequacy modulo coded witnesses and weak η-longness).
- A. Assaf, G. Burel, R. Cauderlier, D. Delahaye, G. Dowek, C. Dubois, F. Gilbert,
  P. Halmagrand, O. Hermant, and R. Saillard, *Dedukti: a Logical Framework based on
  the λΠ-Calculus Modulo Theory*, 2016.
- F. Thiré, *Sharing a Library between Proof Assistants: Reaching out to the HOL Family*,
  LFMTP 2018.
- R. Harper, F. Honsell, and G. Plotkin, *A Framework for Defining Logics*,
  Journal of the ACM 40(1), 143–184, 1993.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.HOLHub

open Mettapedia.Logic
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LFTyping (lift subst subst0 lookupBody)
open Mettapedia.Logic.Relation (Confluent IsNormal)
open Mettapedia.Logic.HOL (Ty Ctx Var Term Formula)
open TranslationTransport

universe u v

/-! ## Lifting reflects steps -/

/-- **A root step of a lifted term comes from a root step of the term.** -/
theorem rootStep_of_lift {theory : Theory} {cutoff : Nat} {t u : LF.Term}
    (root : RootStep theory (lift 1 cutoff t) u) : ∃ u', RootStep theory t u' := by
  have back : t = LFTyping.subst cutoff (.con "type") (lift 1 cutoff t) := (subst_lift_cancel t cutoff _).symm
  rcases rootStep_cases root with ⟨_, _, _, same, -⟩ | ⟨_, same, defined⟩ | ⟨_, _, member, same, -⟩
  · rw [same] at back; simp only [LFTyping.subst] at back; rw [back]; exact ⟨_, .beta _ _ _⟩
  · rw [lift_eq_con same]; exact ⟨_, .delta defined⟩
  · rw [same, subst_inst] at back; rw [back]; exact ⟨_, .rule _ member⟩

theorem normal_pi_domain {theory : Theory} {domain body : LF.Term}
    (normal : IsNormal (Step theory) (.pi domain body)) : IsNormal (Step theory) domain :=
  fun _ step => normal _ (step.plug (.piDomain .hole body))

theorem normal_pi_body {theory : Theory} {domain body : LF.Term}
    (normal : IsNormal (Step theory) (.pi domain body)) : IsNormal (Step theory) body :=
  fun _ step => normal _ (step.plug (.piBody domain .hole))

/-- **Lifting keeps a term normal.** -/
theorem normal_lift {theory : Theory} :
    ∀ (t : LF.Term) (cutoff : Nat), IsNormal (Step theory) t →
      IsNormal (Step theory) (lift 1 cutoff t) := by
  intro t
  induction t with
  | srt s => intro c n _ step; obtain ⟨_, r⟩ := rootStep_of_lift (t := .srt s) (cutoff := c) step.srt_inv; exact n _ (.root r)
  | con s => intro c n _ step; obtain ⟨_, r⟩ := rootStep_of_lift (t := .con s) (cutoff := c) step.con_inv; exact n _ (.root r)
  | var i => intro c n _ step; obtain ⟨_, r⟩ := rootStep_of_lift (t := .var i) (cutoff := c) step.var_inv; exact n _ (.root r)
  | pi d b ihD ihB =>
      intro c n _ step
      rcases (show Step theory (.pi (lift 1 c d) (lift 1 (c + 1) b)) _ from step).pi_inv with root | ⟨_, i, _⟩ | ⟨_, i, _⟩
      · obtain ⟨_, r⟩ := rootStep_of_lift (t := .pi d b) (cutoff := c) root; exact n _ (.root r)
      · exact ihD c (normal_pi_domain n) _ i
      · exact ihB (c + 1) (normal_pi_body n) _ i
  | lam d b ihD ihB =>
      intro c n _ step
      rcases (show Step theory (.lam (lift 1 c d) (lift 1 (c + 1) b)) _ from step).lam_inv with root | ⟨_, i, _⟩ | ⟨_, i, _⟩
      · obtain ⟨_, r⟩ := rootStep_of_lift (t := .lam d b) (cutoff := c) root; exact n _ (.root r)
      · exact ihD c (normal_lam_domain n) _ i
      · exact ihB (c + 1) (normal_lam_body n) _ i
  | app f a ihF ihA =>
      intro c n _ step
      rcases (show Step theory (.app (lift 1 c f) (lift 1 c a)) _ from step).app_inv with root | ⟨_, i, _⟩ | ⟨_, i, _⟩
      · obtain ⟨_, r⟩ := rootStep_of_lift (t := .app f a) (cutoff := c) root; exact n _ (.root r)
      · exact ihF c (normal_app_function n) _ i
      · exact ihA c (normal_app_argument n) _ i

theorem lift_injective {cutoff : Nat} {s t : LF.Term} (same : lift 1 cutoff s = lift 1 cutoff t) :
    s = t := by
  rw [← subst_lift_cancel s cutoff (.con "type"), same, subst_lift_cancel]

/-! ## The types of proofs of all formulas -/

/-- `eps X` is normal when `X` is, and is no application of `forall`, `impl` or
`forallP`. -/
theorem eps_app_normal {X : LF.Term} (normalX : IsNormal (Step STTfa.theory) X)
    (notForall : ∀ y z, X ≠ .app (.app (.con "forall") y) z)
    (notImpl : ∀ y z, X ≠ .app (.app (.con "impl") y) z)
    (notForallP : ∀ y, X ≠ .app (.con "forallP") y) :
    IsNormal (Step STTfa.theory) (.app (.con "eps") X) := by
  intro _ step
  rcases step.app_inv with root | ⟨_, inner, _⟩ | ⟨_, inner, _⟩
  · obtain ⟨_, _, member, shape, -⟩ := rootStep_app_con_rule root
    rcases sttfa_rules member with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [STTfa.etaDef] at shape
    · simp [STTfa.etapArrow, STTfa.etap] at shape
    · simp [STTfa.etapForall, STTfa.etap] at shape
    · simp only [STTfa.epsForall, STTfa.eps, STTfa.binary, inst_app, inst_con, inst_var,
        LF.Term.app.injEq, true_and] at shape
      exact notForall _ _ shape.symm
    · simp only [STTfa.epsImpl, STTfa.eps, STTfa.binary, inst_app, inst_con, inst_var,
        LF.Term.app.injEq, true_and] at shape
      exact notImpl _ _ shape.symm
    · simp only [STTfa.epsForallP, STTfa.eps, inst_app, inst_con, inst_var,
        LF.Term.app.injEq, true_and] at shape
      exact notForallP _ shape.symm
  · exact sttfa_con_normal (by decide) _ inner
  · exact normalX _ inner

section Shapes

variable {Base : Type u} {Const : Ty Base → Type v}
variable {e : Encoding Base Const} (names : SttfaNames e)
include names

/-- A translation applies no named symbol but a constant of the signature to
an argument. -/
theorem translateNF_app_not_named {Γ : Ctx Base} {σ τ : Ty Base} (f : Term Const Γ (.arr σ τ))
    (a : Term Const Γ σ) {s : Symbol Base Const} (notConst : ∀ (τ' : Ty Base) (c : Const τ'), s ≠ .const c)
    {y z : LF.Term} :
    e.translateNF names.base (.app f a) ≠ .app (.app (.con (e.name s)) y) z := fun same => by
  simp only [Encoding.translateNF, LF.Term.app.injEq] at same
  obtain ⟨_, c, bad⟩ := e.translateNF_arrow_app_con names.base f s y same.1
  exact notConst _ c bad

/-- **The normal type of the proofs of a β-normal formula is normal**, in
every context. -/
theorem epsNF_normal_all : ∀ {Γ : Ctx Base} {τ : Ty Base} (t : Term Const Γ τ),
    HOL.BetaNormalization.Normal t → IsNormal (Step STTfa.theory) (e.epsNF names.base t) := by
  have headed := STTfa.orthogonal.leftAlgebraic.headed
  intro Γ τ t
  induction t with
  | imp p q ihp ihq =>
      intro normal _ step
      rcases step.pi_inv with root | ⟨_, inner, _⟩ | ⟨_, inner, _⟩
      · exact RootStep.not_pi headed root
      · exact ihp (normal_of_congr (fun x => Term.imp x q) (fun one => .impLeft q one) normal) _ inner
      · exact normal_lift _ 0 (ihq (normal_of_congr (fun x => Term.imp p x) (fun one => .impRight p one) normal)) _ inner
  | @all σ _ _ ih =>
      intro normal _ step
      rcases step.pi_inv with root | ⟨_, inner, _⟩ | ⟨_, inner, _⟩
      · exact RootStep.not_pi headed root
      · exact names.hub.elNF_normal σ _ inner
      · exact ih (normal_of_congr Term.all (fun one => .all one) normal) _ inner
  | app f a _ _ =>
      intro normal
      refine eps_app_normal (names.hub.translateNF_normal _ normal)
        (by rw [← names.all]; exact fun _ _ => translateNF_app_not_named names f a fun _ _ h => by cases h)
        (by rw [← names.imp]; exact fun _ _ => translateNF_app_not_named names f a fun _ _ h => by cases h)
        fun _ same => by
          simp only [Encoding.translateNF, LF.Term.app.injEq] at same
          cases f with
          | const _ => simp only [Encoding.translateNF, Encoding.sym, LF.Term.con.injEq] at same; exact names.forallPFresh _ same.1
          | _ => simp [Encoding.translateNF] at same
  | not _ _ =>
      intro normal
      refine eps_app_normal (names.hub.translateNF_normal _ normal)
        (fun _ _ h => by simp [Encoding.translateNF, Encoding.sym] at h)
        (fun _ _ h => by simp [Encoding.translateNF, Encoding.sym] at h)
        fun _ same => by
          simp only [Encoding.translateNF, Encoding.sym, LF.Term.app.injEq, LF.Term.con.injEq] at same
          exact names.forallPFresh _ same.1
  | _ =>
      intro normal
      refine eps_app_normal (names.hub.translateNF_normal _ normal)
        (fun _ _ h => by simp [Encoding.translateNF, Encoding.sym, Encoding.binary, Encoding.equation, Encoding.binder, ← names.all, e.name_eq_iff] at h)
        (fun _ _ h => by simp [Encoding.translateNF, Encoding.sym, Encoding.binary, Encoding.equation, Encoding.binder, ← names.imp, e.name_eq_iff] at h)
        (fun _ h => by simp [Encoding.translateNF, Encoding.sym, Encoding.binary, Encoding.equation, Encoding.binder] at h)

/-- The normal type of the proofs of a formula is never a computed decoding. -/
theorem epsNF_ne_elNF : ∀ {Γ : Ctx Base} {τ : Ty Base} (t : Term Const Γ τ) (σ : Ty Base),
    e.epsNF names.base t ≠ Encoding.elNF names.base σ := by
  intro Γ τ t
  induction t with
  | imp _ _ ihp _ =>
      intro σ same; cases σ with
      | arr σ₁ _ => simp only [Encoding.epsNF, Encoding.elNF, LF.Term.pi.injEq] at same; exact ihp σ₁ same.1
      | _ => simp [Encoding.epsNF, Encoding.elNF, SttfaNames.base, SttfaNames.hub, sttfaHub] at same
  | all _ ih =>
      intro σ same; cases σ with
      | arr _ σ₂ => simp only [Encoding.epsNF, Encoding.elNF, LF.Term.pi.injEq] at same; exact ih σ₂ same.2
      | _ => simp [Encoding.epsNF, Encoding.elNF, SttfaNames.base, SttfaNames.hub, sttfaHub] at same
  | _ => intro σ same; cases σ <;> simp [Encoding.epsNF, Encoding.elNF, SttfaNames.base, SttfaNames.hub, sttfaHub] at same

/-- **Normal types of proofs of distinct formulas differ**, in every context. -/
theorem epsNF_injective_all : ∀ {Γ : Ctx Base} {τ : Ty Base} (s t : Term Const Γ τ),
    e.epsNF names.base s = e.epsNF names.base t → s = t := by
  intro Γ τ s
  induction s with
  | imp p _ ihp ihq =>
      intro t same; cases t with
      | imp _ _ => simp only [Encoding.epsNF, LF.Term.pi.injEq] at same; rw [ihp _ same.1, ihq _ (lift_injective same.2)]
      | all _ => simp only [Encoding.epsNF, LF.Term.pi.injEq] at same; exact absurd same.1 (epsNF_ne_elNF names p _)
      | _ => simp [Encoding.epsNF] at same
  | @all _ _ _ ih =>
      intro t same; cases t with
      | @all _ _ =>
          simp only [Encoding.epsNF, LF.Term.pi.injEq] at same
          obtain rfl := Encoding.elNF_injective names.base names.hub.elAt_injective names.hub.elAt_not_pi same.1
          rw [ih _ same.2]
      | imp p _ => simp only [Encoding.epsNF, LF.Term.pi.injEq] at same; exact absurd same.1.symm (epsNF_ne_elNF names p _)
      | _ => simp [Encoding.epsNF] at same
  | _ =>
      intro t same
      cases t <;> first
        | (simp [Encoding.epsNF] at same; done)
        | exact eq_of_heq (e.translateNF_injective names.base names.hub.elAt_injective
            names.hub.elAt_not_pi _ _ (LF.Term.app.inj same).2).2

/-- **The type of the proofs of a formula converts with its normal type**, in
every context. -/
theorem conv_eps_epsNF : ∀ {Γ : Ctx Base} {τ : Ty Base} (t : Term Const Γ τ),
    Conv STTfa.theory (.app (.con "eps") (e.translate t)) (e.epsNF names.base t) := by
  have proofs := sttfaProofHub e names.el names.arrow names.imp names.all names.fresh names.typeFresh
  intro Γ τ t
  induction t with
  | imp p q ihp ihq =>
      exact .trans _ _ _ (conv_proofTheory (proofs.conv_imp (e.translate p) (e.translate q)))
        (Conv.pi ihp (ihq.lift sttfa_closedBodies 1 0))
  | @all σ _ b ih =>
      exact .trans _ _ _ (conv_proofTheory (proofs.conv_all σ (e.translate b)))
        (Conv.pi (names.hub.reduces_El_code σ).conv ih)
  | _ => exact Conv.app (.refl _) (names.hub.reduces_translateNF _).conv

end Shapes

/-! ## Types of proofs and types of objects -/

/-- The shape of the type of the proofs of a formula: `eps` of a proposition,
under products. -/
inductive ProofShape : LF.Term → Prop where
  | eps (proposition : LF.Term) : ProofShape (.app (.con "eps") proposition)
  | pi {domain body : LF.Term} : ProofShape body → ProofShape (.pi domain body)

theorem ProofShape.lift {t : LF.Term} (shape : ProofShape t) :
    ∀ amount cutoff : Nat, ProofShape (lift amount cutoff t) := by
  induction shape with
  | eps _ => intro _ _; exact .eps _
  | pi _ ih => intro _ _; exact .pi (ih _ _)

theorem ProofShape.not_objTree {t : LF.Term} (shape : ProofShape t) : ¬ ObjTree t := by
  induction shape with
  | eps p => intro tree; generalize same : LF.Term.app (.con "eps") p = u at tree; cases tree <;> simp at same
  | pi _ ih => intro tree; cases tree with | pi _ bT => exact ih bT

/-- A normal type of the shape of proofs converts with no object type. -/
theorem ProofShape.not_conv_objTree {t C : LF.Term} (shape : ProofShape t)
    (normal : IsNormal (Step STTfa.theory) t) (tree : ObjTree C) : ¬ Conv STTfa.theory C t :=
  fun converted => shape.not_objTree (tree.reduces (sttfa_reduces_of_conv converted normal))

section Objects

variable {Base : Type u} {Const : Ty Base → Type v}
variable {e : Encoding Base Const} (names : SttfaNames e)
include names

theorem epsNF_proofShape : ∀ {Γ : Ctx Base} {τ : Ty Base} (t : Term Const Γ τ),
    ProofShape (e.epsNF names.base t) := by
  intro Γ τ t
  induction t with
  | imp _ _ _ ihq => exact .pi (ihq.lift 1 0)
  | all _ ih => exact .pi ih
  | _ => exact .eps _

theorem elNF_objTree : ∀ σ : Ty Base, ObjTree (Encoding.elNF names.base σ)
  | .prop | .base _ => .etap _
  | .arr σ τ => .pi (elNF_objTree σ) (elNF_objTree τ)

theorem El_objTree (code : LF.Term) : ObjTree (e.El code) := by
  simp only [Encoding.El, names.el]; exact .eta _

end Objects

/-! ## Conversion and typing in the hub with proofs -/

theorem conv_toProofTheory {Base : Type u} {Const : Ty Base → Type v} {e : Encoding Base Const}
    {a b : LF.Term} (converted : Conv STTfa.theory a b) : Conv (sttfaProofTheory e) a b := by
  induction converted with
  | rel _ _ step => exact .rel _ _ (Step.of_sameRules (theory := STTfa.theory) (theory' := sttfaProofTheory e) rfl rfl step)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ f s => exact .trans _ _ _ f s

/-- Conversion is a congruence in the replacement of a substitution. -/
theorem conv_subst_replacement {theory : Theory} (closed : theory.ClosedBodies) :
    ∀ (body : LF.Term) (target : Nat) {replacement replacement' : LF.Term},
      Conv theory replacement replacement' →
      Conv theory (LFTyping.subst target replacement body) (LFTyping.subst target replacement' body) := by
  intro body
  induction body with
  | srt _ | con _ => intro _ _ _ _; exact .refl _
  | var _ => intro _ _ _ c; simp only [LFTyping.subst]; split_ifs; exact c; exact .refl _; exact .refl _
  | pi _ _ ihD ihB => intro t _ _ c; exact Conv.pi (ihD t c) (ihB (t + 1) (c.lift closed 1 0))
  | lam _ _ ihD ihB => intro t _ _ c; exact Conv.lam (ihD t c) (ihB (t + 1) (c.lift closed 1 0))
  | app _ _ ihF ihA => intro t _ _ c; exact Conv.app (ihF t c) (ihA t c)

theorem proofTheory_confluent {Base : Type u} {Const : Ty Base → Type v} (e : Encoding Base Const) :
    Confluent (Step (sttfaProofTheory e)) := by
  rw [step_proofTheory]; exact STTfa.confluent

theorem proofTheory_headed {Base : Type u} {Const : Ty Base → Type v} (e : Encoding Base Const) :
    (sttfaProofTheory e).Headed :=
  fun rule member => STTfa.orthogonal.leftAlgebraic.headed rule member

/-- **Types are unique up to conversion** in the hub with proofs. -/
theorem proofTheory_unique {Base : Type u} {Const : Ty Base → Type v} {e : Encoding Base Const}
    {context : LFTyping.Ctx} {M A B : LF.Term}
    (first : LambdaPiModulo (sttfaProofTheory e) context M A)
    (second : LambdaPiModulo (sttfaProofTheory e) context M B) : Conv STTfa.theory A B :=
  conv_proofTheory (HasType.unique Example.standardLF_functional (proofTheory_confluent e)
    (proofTheory_headed e) (sttfaProofTheory_closedBodies e) M first second)

section Typing

variable {Base : Type u} {Const : Ty Base → Type v}
variable {e : Encoding Base Const} (names : SttfaNames e)
include names

/-- The hub with proofs declares the encoding. -/
theorem proofTheory_declares : Declares e (sttfaProofTheory e) "type" :=
  (sttfaProofHub e names.el names.arrow names.imp names.all names.fresh names.typeFresh).toDeclares

theorem constType_etap : (sttfaProofTheory e).constType "etap" = some (.pi (.con "ptype") (.srt .type)) := by
  rw [sttfaProofTheory_constType_extra e (fun s => (names.fresh s).2.1) (by decide) (by rw [names.el]; decide)]
  simp [sttfaProofTypes]

theorem constType_p : (sttfaProofTheory e).constType "p" = some (.pi (.con "type") (.con "ptype")) := by
  rw [sttfaProofTheory_constType_extra e (fun s => (names.pFresh s).1) (by decide) (by rw [names.el]; decide)]
  simp [sttfaProofTypes]

/-- **The computed decoding of a type is a type** of the hub with proofs. -/
theorem elNF_typed : ∀ (σ : Ty Base) {context : LFTyping.Ctx},
    LambdaPiModulo (sttfaProofTheory e) context (Encoding.elNF names.base σ) (.srt .type) := by
  have declares := proofTheory_declares names
  have named : ∀ (s : Symbol Base Const), e.declaredType (.con "type") s = .con "type" →
      ∀ {context : LFTyping.Ctx}, LambdaPiModulo (sttfaProofTheory e) context (names.base s) (.srt .type) := by
    intro s declared context
    have symTyped := declares.sym_typed (Γ := context) s; rw [declared] at symTyped
    simpa [SttfaNames.base, SttfaNames.hub, sttfaHub, subst0, LFTyping.subst, Encoding.sym]
      using HasType.app (.con (constType_etap names)) (HasType.app (.con (constType_p names)) symTyped)
  intro σ
  induction σ with
  | prop => intro _; exact named .bool rfl
  | base b => intro _; exact named (.sort b) rfl
  | arr _ _ ihσ ihτ => intro _; exact .pi ihσ ihτ arrow_rule

theorem El_conv_elNF (σ : Ty Base) :
    Conv STTfa.theory (e.El (e.code σ)) (Encoding.elNF names.base σ) :=
  (names.hub.reduces_El_code σ).conv

/-- An abstraction over the computed decoding of a type has the decoding of the
code of the function type. -/
theorem lamNF_typed {σ τ : Ty Base} {context : LFTyping.Ctx} {body : LF.Term}
    (bodyTyped : LambdaPiModulo (sttfaProofTheory e) (Encoding.elNF names.base σ :: context) body
      (e.El (e.code τ))) :
    LambdaPiModulo (sttfaProofTheory e) context (.lam (Encoding.elNF names.base σ) body)
      (e.El (e.code (.arr σ τ))) := by
  have declares := proofTheory_declares names
  have converted : Conv STTfa.theory (.pi (Encoding.elNF names.base σ) (e.El (e.code τ))) (e.El (e.code (.arr σ τ))) :=
    .symm _ _ (.trans _ _ _ (conv_proofTheory (declares.conv_El_arr σ τ)) (Conv.pi (El_conv_elNF names σ) (.refl _)))
  exact .conv (.lam (elNF_typed names σ) (declares.El_code_typed τ) arrow_rule bodyTyped)
    (conv_toProofTheory converted) (declares.El_code_typed _)

end Typing

/-! ## The coding of proofs and the contexts of hypotheses -/

section Coding

variable {Base : Type u} {Const : Ty Base → Type v}
variable {e : Encoding Base Const} (names : SttfaNames e)

/-- **The coding of proofs.**  A hypothesis is a variable at a position that
holds no object.  An abstraction binds a hypothesis, at a type of the shape of
the types of proofs, or an object, at the computed decoding of its type.  An
application applies a proof to a proof, or to the translation, with computed
domains, of a core HOL term placed among the variables: its ∀-witness.  The
renaming `ρ` places the objects of the HOL context `Γ` among the variables of
the framework, which `Θ` lists, with `prop` for a hypothesis. -/
inductive Coded : {Γ Θ : Ctx Base} → HOL.Rename Base Γ Θ → LF.Term → Prop
  | hyp {Γ Θ : Ctx Base} {ρ : HOL.Rename Base Γ Θ} {index : Nat} :
      (∀ {σ : Ty Base} (v : Var Γ σ), varIndex (ρ v) ≠ index) → Coded ρ (.var index)
  | lamHyp {Γ Θ : Ctx Base} {ρ : HOL.Rename Base Γ Θ} {domain body : LF.Term} :
      ProofShape domain →
      Coded (Θ := .prop :: Θ) (fun v => .vs (ρ v)) body → Coded ρ (.lam domain body)
  | lamObj {Γ Θ : Ctx Base} {ρ : HOL.Rename Base Γ Θ} (σ : Ty Base) {body : LF.Term} :
      Coded (HOL.Rename.lift (σ := σ) ρ) body →
      Coded ρ (.lam (Encoding.elNF names.base σ) body)
  | appProof {Γ Θ : Ctx Base} {ρ : HOL.Rename Base Γ Θ} {function argument : LF.Term} :
      Coded ρ function → Coded ρ argument → Coded ρ (.app function argument)
  | appObj {Γ Θ : Ctx Base} {ρ : HOL.Rename Base Γ Θ} {function : LF.Term} {σ : Ty Base}
      (witness : Term Const Γ σ) : witness.isCore = true → Coded ρ function →
      Coded ρ (.app function (e.translateNF names.base (HOL.rename ρ witness)))

/-- **A context of hypotheses with objects.**  The renaming `ρ` is injective;
each object sits at its place, at a type converting with the decoding of its
type; every other variable is a hypothesis, at a type converting with the type
of the proofs of a placed translation of one of the hypotheses `Δ`, which
are core. -/
structure Scoped (e : Encoding Base Const) {Γ Θ : Ctx Base} (ρ : HOL.Rename Base Γ Θ)
    (Δ : List (Formula Const Γ)) (context : LFTyping.Ctx) : Prop where
  injective : ∀ {σ : Ty Base} (v w : Var Γ σ), ρ v = ρ w → v = w
  objects : ∀ {σ : Ty Base} (v : Var Γ σ), ∃ X, LFTyping.ctxLookup context (varIndex (ρ v)) = some X ∧
    Conv STTfa.theory X (e.El (e.code σ))
  hyps : ∀ (index : Nat) (X : LF.Term), (∀ {σ : Ty Base} (v : Var Γ σ), varIndex (ρ v) ≠ index) →
    LFTyping.ctxLookup context index = some X →
      ∃ j : Fin Δ.length, Conv STTfa.theory X (.app (.con "eps") (e.translate (HOL.rename ρ (Δ.get j))))
  core : ∀ δ ∈ Δ, δ.isCore = true

end Coding

/-! ## Extending contexts of hypotheses -/

theorem translate_rename_vs {Base : Type u} {Const : Ty Base → Type v} (e : Encoding Base Const)
    {Γ Θ : Ctx Base} {σ τ : Ty Base} (ρ : HOL.Rename Base Γ Θ) (t : Term Const Γ τ) :
    e.translate (HOL.rename (Δ := σ :: Θ) (fun v => .vs (ρ v)) t) =
      lift 1 0 (e.translate (HOL.rename ρ t)) := by
  rw [← e.translate_weaken (σ := σ), HOL.rename_comp]; rfl

private theorem lookup_cons_object {Base : Type u} {Const : Ty Base → Type v} {e : Encoding Base Const}
    {context : LFTyping.Ctx} {domain : LF.Term} {i : Nat} {σ : Ty Base}
    (h : ∃ X, LFTyping.ctxLookup context i = some X ∧ Conv STTfa.theory X (e.El (e.code σ))) :
    ∃ X, LFTyping.ctxLookup (domain :: context) (i + 1) = some X ∧ Conv STTfa.theory X (e.El (e.code σ)) := by
  obtain ⟨X, found, convX⟩ := h
  refine ⟨lift 1 0 X, by rw [lookup_cons_succ, found]; rfl, ?_⟩
  have lifted := convX.lift sttfa_closedBodies 1 0
  rwa [(e.El_code_closed σ).lift] at lifted

/-- A hypothesis extends a context of hypotheses. -/
theorem Scoped.extendHyp {Base : Type u} {Const : Ty Base → Type v} {e : Encoding Base Const}
    {Γ Θ : Ctx Base} {ρ : HOL.Rename Base Γ Θ} {Δ : List (Formula Const Γ)}
    {context : LFTyping.Ctx} (placed : Scoped e ρ Δ context) {domain : LF.Term}
    {p : Formula Const Γ} (coreP : p.isCore = true)
    (converted : Conv STTfa.theory domain (.app (.con "eps") (e.translate (HOL.rename ρ p)))) :
    Scoped e (Θ := .prop :: Θ) (fun v => .vs (ρ v)) (p :: Δ) (domain :: context) where
  injective v w same := placed.injective v w (HOL.Var.vs.inj same)
  objects v := lookup_cons_object (placed.objects v)
  hyps index X notObject found := by
    cases index with
    | zero =>
        rw [lookup_cons_zero] at found; cases found
        have lifted := converted.lift sttfa_closedBodies 1 0
        simp only [LFTyping.lift] at lifted
        rw [← translate_rename_vs e (σ := .prop) ρ p] at lifted
        exact ⟨⟨0, by simp⟩, lifted⟩
    | succ index =>
        rw [lookup_cons_succ] at found
        obtain ⟨prior, priorFound, rfl⟩ := Option.map_eq_some_iff.mp found
        obtain ⟨j, convPrior⟩ := placed.hyps index prior (fun v same => notObject v (by simp [varIndex, same])) priorFound
        have lifted := convPrior.lift sttfa_closedBodies 1 0
        simp only [LFTyping.lift] at lifted
        rw [← translate_rename_vs e (σ := .prop) ρ (Δ.get j)] at lifted
        exact ⟨j.succ, by simpa using lifted⟩
  core δ m := (List.mem_cons.mp m).elim (fun h => h ▸ coreP) (placed.core δ)

section Extend

variable {Base : Type u} {Const : Ty Base → Type v}
variable {e : Encoding Base Const} (names : SttfaNames e)
include names

/-- An object extends a context of hypotheses, which weakens the hypotheses. -/
theorem Scoped.extendObj {Γ Θ : Ctx Base} {ρ : HOL.Rename Base Γ Θ} {Δ : List (Formula Const Γ)}
    {context : LFTyping.Ctx} (placed : Scoped e ρ Δ context) (σ : Ty Base) :
    Scoped e (HOL.Rename.lift (σ := σ) ρ) (HOL.weakenHyps (σ := σ) Δ)
      (Encoding.elNF names.base σ :: context) where
  injective v w same := HOL.Rename.lift_injective placed.injective v w same
  objects v := by
    cases v with
    | vz =>
        exact ⟨Encoding.elNF names.base σ,
          by show LFTyping.ctxLookup (_ :: context) 0 = _; rw [lookup_cons_zero, (Encoding.elNF_closed names.base_closed σ).lift],
          .symm _ _ (El_conv_elNF names σ)⟩
    | vs w => exact lookup_cons_object (placed.objects w)
  hyps index X notObject found := by
    cases index with
    | zero => exact absurd rfl (notObject .vz)
    | succ index =>
        rw [lookup_cons_succ] at found
        obtain ⟨prior, priorFound, rfl⟩ := Option.map_eq_some_iff.mp found
        obtain ⟨j, convPrior⟩ := placed.hyps index prior
          (fun v same => notObject (.vs v) (by simp [HOL.Rename.lift, varIndex, same])) priorFound
        refine ⟨j.cast (by simp [HOL.weakenHyps]), ?_⟩
        have member : (HOL.weakenHyps (σ := σ) Δ).get (j.cast (by simp [HOL.weakenHyps])) = HOL.weaken (Δ.get j) := by
          obtain ⟨_, _⟩ := j; simp only [HOL.weakenHyps, List.get_eq_getElem, List.getElem_map]; rfl
        rw [member, HOL.ExtDerivation.rename_weaken, HOL.weaken, e.translate_weaken]
        simpa [LFTyping.lift] using convPrior.lift sttfa_closedBodies 1 0
  core δ m := by
    obtain ⟨δ', m', rfl⟩ := List.mem_map.mp (by simpa [HOL.weakenHyps] using m)
    rw [HOL.weaken, HOL.Term.isCore_rename]; exact placed.core δ' m'

/-- **A placed translation with computed domains has the decoding of the code of
its type.** -/
theorem translateNF_typed_scoped : ∀ {Γ : Ctx Base} {σ : Ty Base} (t : Term Const Γ σ)
    {Θ : Ctx Base} {ρ : HOL.Rename Base Γ Θ} {Δ : List (Formula Const Γ)} {context : LFTyping.Ctx},
    Scoped e ρ Δ context →
      LambdaPiModulo (sttfaProofTheory e) context (e.translateNF names.base (HOL.rename ρ t))
        (e.El (e.code σ)) := by
  have declares := proofTheory_declares names
  intro Γ σ t
  induction t with
  | var v =>
      intro _ _ _ _ placed
      obtain ⟨_, found, convX⟩ := placed.objects v
      exact .conv (.var found) (conv_toProofTheory convX) (declares.El_code_typed _)
  | const c => intro _ _ _ _ _; exact declares.sym_typed (.const c)
  | app _ _ ihf iha => intro _ _ _ _ p; exact declares.apply_typed (ihf p) (iha p)
  | @lam σ _ _ _ ih => intro _ _ _ _ p; exact lamNF_typed names (ih (p.extendObj names σ))
  | top => intro _ _ _ _ _; exact declares.sym_typed .top
  | bot => intro _ _ _ _ _; exact declares.sym_typed .bot
  | and _ _ ih1 ih2 => intro _ _ _ _ p; exact declares.apply_typed (σ := .prop) (declares.apply_typed (σ := .prop) (declares.sym_typed .and) (ih1 p)) (ih2 p)
  | or _ _ ih1 ih2 => intro _ _ _ _ p; exact declares.apply_typed (σ := .prop) (declares.apply_typed (σ := .prop) (declares.sym_typed .or) (ih1 p)) (ih2 p)
  | imp _ _ ih1 ih2 => intro _ _ _ _ p; exact declares.apply_typed (σ := .prop) (declares.apply_typed (σ := .prop) (declares.sym_typed .imp) (ih1 p)) (ih2 p)
  | not _ ih => intro _ _ _ _ p; exact declares.apply_typed (σ := .prop) (declares.sym_typed .not) (ih p)
  | @eq _ τ _ _ ihl ihr => intro _ _ _ _ p; exact declares.apply_typed (declares.apply_typed (declares.eq_typed τ) (ihl p)) (ihr p)
  | @all σ _ _ ih => intro _ _ _ _ p; exact declares.apply_typed (declares.quantifier_typed (s := .all) rfl σ) (lamNF_typed names (ih (p.extendObj names σ)))
  | @ex σ _ _ ih => intro _ _ _ _ p; exact declares.apply_typed (declares.quantifier_typed (s := .ex) rfl σ) (lamNF_typed names (ih (p.extendObj names σ)))

end Extend

/-! ## Adequacy -/

theorem betaConv_of_reducesStar {Base : Type u} {Const : Ty Base → Type v} {Γ : Ctx Base}
    {τ : Ty Base} {s t : Term Const Γ τ} (reduces : HOL.BetaNormalization.ReducesStar s t) :
    BetaConv s t := by
  induction reduces with
  | refl => exact .refl _
  | tail _ step ih => exact .trans _ _ _ ih (.rel _ _ step)

/-- A type that converts with no object type. -/
def NoObject (A : LF.Term) : Prop := ∀ C, ObjTree C → ¬ Conv STTfa.theory A C

section Adequacy

variable {Base : Type u} {Const : Ty Base → Type v}
variable {e : Encoding Base Const} (names : SttfaNames e)
include names

/-- The type of the proofs of a placed formula converts with the normal type of
the proofs of its placed normal form. -/
theorem eps_conv_normalForm {Γ Θ : Ctx Base} (ρ : HOL.Rename Base Γ Θ) (φ : Formula Const Γ)
    {n : Formula Const Γ} (toN : HOL.BetaNormalization.ReducesStar φ n) :
    Conv STTfa.theory (.app (.con "eps") (e.translate (HOL.rename ρ φ)))
      (e.epsNF names.base (HOL.rename ρ n)) :=
  .trans _ _ _
    (Conv.app (.refl _) (Encoding.translate_conv
      (betaConv_of_reducesStar (HOL.BetaNormalization.star_rename ρ toN))))
    (conv_eps_epsNF names (HOL.rename ρ n))

/-- **Proofs move between formulas whose placed proof types convert**: they
have one normal form, and the checker converts core formulas along it. -/
theorem transfer {Γ Θ : Ctx Base} {ρ : HOL.Rename Base Γ Θ}
    (injective : ∀ {σ : Ty Base} (v w : Var Γ σ), ρ v = ρ w → v = w)
    {Δ : List (Formula Const Γ)} {ψ φ : Formula Const Γ} (coreψ : ψ.isCore = true)
    (coreφ : φ.isCore = true) {A : LF.Term}
    (convψ : Conv STTfa.theory A (.app (.con "eps") (e.translate (HOL.rename ρ ψ))))
    (convφ : Conv STTfa.theory A (.app (.con "eps") (e.translate (HOL.rename ρ φ))))
    (proof : Nonempty (HOL.ProofSyntaxModulo [] Δ ψ)) :
    Nonempty (HOL.ProofSyntaxModulo [] Δ φ) := by
  obtain ⟨nψ, toψ, normalψ⟩ := exists_normalForm ψ
  obtain ⟨nφ, toφ, normalφ⟩ := exists_normalForm φ
  have same : e.epsNF names.base (HOL.rename ρ nψ) = e.epsNF names.base (HOL.rename ρ nφ) :=
    sttfa_normal_conv_eq
      (epsNF_normal_all names _ (HOL.BetaNormalization.normal_rename ρ normalψ))
      (epsNF_normal_all names _ (HOL.BetaNormalization.normal_rename ρ normalφ))
      (.trans _ _ _ (.symm _ _ (eps_conv_normalForm names ρ ψ toψ))
        (.trans _ _ _ (.symm _ _ convψ) (.trans _ _ _ convφ (eps_conv_normalForm names ρ φ toφ))))
  obtain rfl : nψ = nφ := HOL.rename_injective ρ injective _ _ (epsNF_injective_all names _ _ same)
  obtain ⟨d⟩ := proof
  exact ⟨.convert (HOL.CoreConversion.of_normalForm toψ toφ coreψ coreφ) d⟩

/-- The type of the proofs of a placed formula converts with no object type. -/
theorem eps_not_conv_objTree {Γ Θ : Ctx Base} (ρ : HOL.Rename Base Γ Θ) (φ : Formula Const Γ)
    {A C : LF.Term} (convφ : Conv STTfa.theory A (.app (.con "eps") (e.translate (HOL.rename ρ φ))))
    (tree : ObjTree C) : ¬ Conv STTfa.theory A C := fun convC => by
  obtain ⟨n, toN, normalN⟩ := exists_normalForm φ
  exact (epsNF_proofShape names (HOL.rename ρ n)).not_conv_objTree
    (epsNF_normal_all names _ (HOL.BetaNormalization.normal_rename ρ normalN)) tree
    (.trans _ _ _ (.symm _ _ convC) (.trans _ _ _ convφ (eps_conv_normalForm names ρ φ toN)))

/-- Every reading of a type as the type of the proofs of a placed core formula
is proved. -/
def ProvesAll (e : Encoding Base Const) {Γ Θ : Ctx Base} (ρ : HOL.Rename Base Γ Θ)
    (Δ : List (Formula Const Γ)) (A : LF.Term) : Prop :=
  ∀ φ : Formula Const Γ, φ.isCore = true →
    Conv STTfa.theory A (.app (.con "eps") (e.translate (HOL.rename ρ φ))) →
      Nonempty (HOL.ProofSyntaxModulo [] Δ φ)

/-- A type is the type of the proofs of a placed core formula that is proved. -/
def NeutralAll (e : Encoding Base Const) {Γ Θ : Ctx Base} (ρ : HOL.Rename Base Γ Θ)
    (Δ : List (Formula Const Γ)) (A : LF.Term) : Prop :=
  ∃ ψ : Formula Const Γ, ψ.isCore = true ∧
    Conv STTfa.theory A (.app (.con "eps") (e.translate (HOL.rename ρ ψ))) ∧
      Nonempty (HOL.ProofSyntaxModulo [] Δ ψ)

theorem of_neutral {Γ Θ : Ctx Base} {ρ : HOL.Rename Base Γ Θ} {Δ : List (Formula Const Γ)}
    {context : LFTyping.Ctx} (placed : Scoped e ρ Δ context) {A : LF.Term}
    (neutral : NeutralAll e ρ Δ A) : ProvesAll e ρ Δ A ∧ NoObject A := by
  obtain ⟨ψ, coreψ, convψ, proof⟩ := neutral
  exact ⟨fun φ coreφ convφ => transfer names placed.injective coreψ coreφ convψ convφ proof,
    fun C tree => eps_not_conv_objTree names ρ ψ convψ tree⟩

/-- Shared π-inversion of a core formula whose proof type converts with `.pi domain bodyType`. -/
private theorem pi_inv_of_eps_conv {Γ Θ : Ctx Base} (ρ : HOL.Rename Base Γ Θ)
    {domain bodyType : LF.Term} {φ : Formula Const Γ} (coreφ : φ.isCore = true)
    (convφ : Conv STTfa.theory (.pi domain bodyType) (.app (.con "eps") (e.translate (HOL.rename ρ φ)))) :
    ∃ n : Formula Const Γ, HOL.BetaNormalization.Normal n ∧ n.isCore = true ∧
      HOL.CoreConversion [] φ n ∧
      ∃ domain' bodyType', e.epsNF names.base (HOL.rename ρ n) = .pi domain' bodyType' ∧
        Reduces STTfa.theory domain domain' ∧ Reduces STTfa.theory bodyType bodyType' := by
  obtain ⟨n, toN, normalN⟩ := exists_normalForm φ
  have toNF := sttfa_reduces_of_conv (.trans _ _ _ convφ (eps_conv_normalForm names ρ φ toN))
    (epsNF_normal_all names _ (HOL.BetaNormalization.normal_rename ρ normalN))
  obtain ⟨d', b', shapeNF, dRed, bRed⟩ := toNF.pi_inv STTfa.orthogonal.leftAlgebraic.headed
  exact ⟨n, normalN, HOL.Term.isCore_of_reducesStar toN coreφ, HOL.CoreConversion.of_reducesStar toN coreφ,
    d', b', shapeNF, dRed, bRed⟩

/-- **The induction of adequacy.**  For a coded normal term typed in a context
of hypotheses with objects: every reading of its type as the type of the proofs
of a placed core formula is proved; when it is not an abstraction, its type is
the type of the proofs of a placed core formula that it proves; and its type
converts with no object type. -/
theorem adequacy_coded : ∀ {Γ Θ : Ctx Base} {ρ : HOL.Rename Base Γ Θ} {M : LF.Term},
    Coded names (@ρ) M → ∀ {Δ : List (Formula Const Γ)} {context : LFTyping.Ctx} {A : LF.Term},
    Scoped e ρ Δ context → IsNormal (Step STTfa.theory) M →
    LambdaPiModulo (sttfaProofTheory e) context M A →
    ProvesAll e ρ Δ A ∧ ((∀ domain body, M ≠ .lam domain body) → NeutralAll e ρ Δ A) ∧
      NoObject A := by
  have headed := STTfa.orthogonal.leftAlgebraic.headed
  intro Γ Θ ρ M coded
  induction coded with
  | @hyp Γ Θ ρ index notObject =>
      intro Δ context A placed _ typed
      have neutral : NeutralAll e ρ Δ A := by
        obtain ⟨X, found, converted⟩ := typed.var_inv
        obtain ⟨j, convX⟩ := placed.hyps index X notObject found
        exact ⟨Δ.get j, placed.core _ (List.get_mem _ _),
          .trans _ _ _ (.symm _ _ (conv_proofTheory converted)) convX, ⟨.hyp j⟩⟩
      obtain ⟨proves, noObject⟩ := of_neutral names placed neutral
      exact ⟨proves, fun _ => neutral, noObject⟩
  | @lamHyp Γ Θ ρ domain body shape _ ih =>
      intro Δ context A placed normal typed
      obtain ⟨bodyType, _, _, _, _, _, _, bodyTyped, typeConv⟩ := typed.lam_inv
      have typeConv' := conv_proofTheory typeConv
      have domainNormal := normal_lam_domain normal
      refine ⟨fun φ coreφ convφ => ?_, fun notLam => absurd rfl (notLam domain body), fun C tree convC => ?_⟩
      · obtain ⟨n, _, coreN, back, _, _, shapeNF, dRed, bRed⟩ :=
          pi_inv_of_eps_conv names ρ coreφ (.trans _ _ _ typeConv' convφ)
        have domainEq := domainNormal.reflTransGen_eq dRed
        cases n with
        | imp p q =>
            simp only [HOL.rename, Encoding.epsNF, LF.Term.pi.injEq] at shapeNF
            obtain ⟨domainIs, bodyIs⟩ := shapeNF
            simp only [HOL.Term.isCore, Bool.and_eq_true] at coreN
            have placed' := placed.extendHyp (domain := domain) coreN.1
              (by rw [← domainIs.trans domainEq]; exact .symm _ _ (conv_eps_epsNF names (HOL.rename ρ p)))
            have bodyConv : Conv STTfa.theory bodyType
                (.app (.con "eps") (e.translate (HOL.rename (Δ := .prop :: Θ) (fun v => .vs (ρ v)) q))) := by
              rw [translate_rename_vs e ρ q]
              have lifted := Conv.lift sttfa_closedBodies (.symm _ _ (conv_eps_epsNF names (HOL.rename ρ q))) 1 0
              simp only [LFTyping.lift] at lifted; rw [bodyIs] at lifted
              exact .trans _ _ _ bRed.conv lifted
            obtain ⟨proof⟩ := (ih placed' (normal_lam_body normal) bodyTyped).1 q coreN.2 bodyConv
            exact ⟨.convert (.symm _ _ back) (.impI proof)⟩
        | @all σ _ _ =>
            simp only [HOL.rename, Encoding.epsNF, LF.Term.pi.injEq] at shapeNF
            have tree := elNF_objTree names σ; rw [shapeNF.1.trans domainEq] at tree
            exact absurd tree shape.not_objTree
        | _ => simp [HOL.rename, Encoding.epsNF] at shapeNF
      · obtain ⟨_, toCommon, fromC⟩ := (conv_iff_joinable STTfa.confluent).mp (.trans _ _ _ typeConv' convC)
        obtain ⟨_, _, rfl, dRed, _⟩ := toCommon.pi_inv headed
        have domainEq := domainNormal.reflTransGen_eq dRed; subst domainEq
        cases tree.reduces fromC with | pi dT _ => exact shape.not_objTree dT
  | @lamObj Γ Θ ρ σ body _ ih =>
      intro Δ context A placed normal typed
      obtain ⟨bodyType, _, _, _, _, _, _, bodyTyped, typeConv⟩ := typed.lam_inv
      have typeConv' := conv_proofTheory typeConv
      have bodyFacts := ih (placed.extendObj names σ) (normal_lam_body normal) bodyTyped
      refine ⟨fun φ coreφ convφ => ?_, fun notLam => absurd rfl (notLam _ body), fun C tree convC => ?_⟩
      · obtain ⟨n, _, coreN, back, _, _, shapeNF, dRed, bRed⟩ :=
          pi_inv_of_eps_conv names ρ coreφ (.trans _ _ _ typeConv' convφ)
        have domainEq := (normal_lam_domain normal).reflTransGen_eq dRed; subst domainEq
        cases n with
        | @all _ _ b =>
            simp only [HOL.rename, Encoding.epsNF, LF.Term.pi.injEq] at shapeNF
            obtain ⟨domainIs, bodyIs⟩ := shapeNF
            obtain rfl := Encoding.elNF_injective names.base names.hub.elAt_injective names.hub.elAt_not_pi domainIs
            simp only [HOL.Term.isCore] at coreN
            have bodyConv : Conv STTfa.theory (e.epsNF names.base (HOL.rename (HOL.Rename.lift ρ) b)) _ :=
              .symm _ _ (conv_eps_epsNF names (HOL.rename (HOL.Rename.lift ρ) b))
            rw [bodyIs] at bodyConv
            obtain ⟨proof⟩ := bodyFacts.1 b coreN (.trans _ _ _ bRed.conv bodyConv)
            exact ⟨.convert (.symm _ _ back) (.allI proof)⟩
        | imp _ _ => simp only [HOL.rename, Encoding.epsNF, LF.Term.pi.injEq] at shapeNF; exact absurd shapeNF.1 (epsNF_ne_elNF names _ σ)
        | _ => simp [HOL.rename, Encoding.epsNF] at shapeNF
      · obtain ⟨_, toCommon, fromC⟩ := (conv_iff_joinable STTfa.confluent).mp (.trans _ _ _ typeConv' convC)
        obtain ⟨_, _, rfl, _, bRed⟩ := toCommon.pi_inv headed
        exact bodyFacts.2.2 _ (tree.reduces fromC).pi_body bRed.conv
  | @appProof Γ Θ ρ function argument _ _ ihFunction ihArgument =>
      intro Δ context A placed normal typed
      have notLam : ∀ d b, function ≠ .lam d b := fun d b h => normal _ (h ▸ Step.root (.beta d b argument))
      obtain ⟨_, _, functionTyped, argumentTyped, typeConv⟩ := typed.app_inv
      have argumentFacts := ihArgument placed (normal_app_argument normal) argumentTyped
      have neutral : NeutralAll e ρ Δ A := by
        obtain ⟨ψ, coreψ, convψ, ⟨proofψ⟩⟩ := (ihFunction placed (normal_app_function normal) functionTyped).2.1 notLam
        obtain ⟨n, _, coreN, forth, _, _, shapeNF, dRed, bRed⟩ := pi_inv_of_eps_conv names ρ coreψ convψ
        cases n with
        | imp p q =>
            simp only [HOL.rename, Encoding.epsNF, LF.Term.pi.injEq] at shapeNF
            obtain ⟨rfl, rfl⟩ := shapeNF
            simp only [HOL.Term.isCore, Bool.and_eq_true] at coreN
            obtain ⟨proofP⟩ := argumentFacts.1 p coreN.1 (.trans _ _ _ dRed.conv (.symm _ _ (conv_eps_epsNF names _)))
            have substituted := Conv.subst sttfa_closedBodies bRed.conv 0 argument
            rw [subst_lift_cancel] at substituted
            exact ⟨q, coreN.2, .trans _ _ _ (.symm _ _ (conv_proofTheory typeConv))
              (.trans _ _ _ substituted (.symm _ _ (conv_eps_epsNF names _))), ⟨.impE (.convert forth proofψ) proofP⟩⟩
        | @all σ _ _ =>
            simp only [HOL.rename, Encoding.epsNF, LF.Term.pi.injEq] at shapeNF; obtain ⟨rfl, _⟩ := shapeNF
            exact absurd dRed.conv (argumentFacts.2.2 _ (elNF_objTree names σ))
        | _ => simp [HOL.rename, Encoding.epsNF] at shapeNF
      obtain ⟨proves, noObject⟩ := of_neutral names placed neutral
      exact ⟨proves, fun _ => neutral, noObject⟩
  | @appObj Γ Θ ρ function σw witness coreW _ ihFunction =>
      intro Δ context A placed normal typed
      have notLam : ∀ d b, function ≠ .lam d b := fun d b h => normal _ (h ▸ Step.root (.beta d b _))
      obtain ⟨domain, _, functionTyped, argumentTyped, typeConv⟩ := typed.app_inv
      have domainConv : Conv STTfa.theory domain (e.El (e.code σw)) :=
        proofTheory_unique argumentTyped (translateNF_typed_scoped names witness placed)
      have neutral : NeutralAll e ρ Δ A := by
        obtain ⟨ψ, coreψ, convψ, ⟨proofψ⟩⟩ := (ihFunction placed (normal_app_function normal) functionTyped).2.1 notLam
        obtain ⟨n, normalN, coreN, forth, _, _, shapeNF, dRed, bRed⟩ := pi_inv_of_eps_conv names ρ coreψ convψ
        cases n with
        | imp p q =>
            simp only [HOL.rename, Encoding.epsNF, LF.Term.pi.injEq] at shapeNF; obtain ⟨rfl, _⟩ := shapeNF
            have pNormal : HOL.BetaNormalization.Normal (HOL.rename ρ p) :=
              normal_of_congr (fun x => HOL.Term.imp x (HOL.rename ρ q)) (fun one => .impLeft _ one)
                (HOL.BetaNormalization.normal_rename ρ normalN)
            exact absurd (.trans _ _ _ (.symm _ _ domainConv) dRed.conv)
              ((epsNF_proofShape names _).not_conv_objTree (epsNF_normal_all names _ pNormal) (El_objTree names _))
        | @all σ _ b =>
            simp only [HOL.rename, Encoding.epsNF, LF.Term.pi.injEq] at shapeNF; obtain ⟨rfl, rfl⟩ := shapeNF
            have sameDecoding : Encoding.elNF names.base σw = Encoding.elNF names.base σ :=
              sttfa_normal_conv_eq (names.hub.elNF_normal σw) (names.hub.elNF_normal σ)
                (.trans _ _ _ (.symm _ _ (El_conv_elNF names σw)) (.trans _ _ _ (.symm _ _ domainConv) dRed.conv))
            obtain rfl := Encoding.elNF_injective names.base names.hub.elAt_injective names.hub.elAt_not_pi sameDecoding
            simp only [HOL.Term.isCore] at coreN
            have substituted := Conv.subst sttfa_closedBodies
              (.trans _ _ _ bRed.conv (.symm _ _ (conv_eps_epsNF names (HOL.rename (HOL.Rename.lift ρ) b)))) 0
              (e.translateNF names.base (HOL.rename ρ witness))
            have replaced := conv_subst_replacement sttfa_closedBodies
              (e.translate (HOL.rename (HOL.Rename.lift ρ) b)) 0
              (.symm _ _ (names.hub.reduces_translateNF (HOL.rename ρ witness)).conv)
            have shape : LFTyping.subst 0 (e.translate (HOL.rename ρ witness))
                (e.translate (HOL.rename (HOL.Rename.lift ρ) b)) =
                e.translate (HOL.rename ρ (HOL.instantiate witness b)) := by
              rw [HOL.ExtDerivation.rename_instantiate, e.translate_instantiate]; rfl
            rw [shape] at replaced
            exact ⟨HOL.instantiate witness b, HOL.Term.isCore_instantiate coreW coreN,
              .trans _ _ _ (.symm _ _ (conv_proofTheory typeConv)) (.trans _ _ _ substituted (Conv.app (.refl _) replaced)),
              ⟨.allE witness (.convert forth proofψ)⟩⟩
        | _ => simp [HOL.rename, Encoding.epsNF] at shapeNF
      obtain ⟨proves, noObject⟩ := of_neutral names placed neutral
      exact ⟨proves, fun _ => neutral, noObject⟩

end Adequacy

/-! ## The theorems -/

theorem exists_var_of_lt {Base : Type u} : ∀ {Γ : Ctx Base} {index : Nat}, index < Γ.length →
    ∃ (σ : Ty Base) (v : Var Γ σ), varIndex v = index
  | [], _, bound => absurd bound (Nat.not_lt_zero _)
  | σ :: _, 0, _ => ⟨σ, .vz, rfl⟩
  | _ :: Γ, index + 1, bound => by
      obtain ⟨σ, v, same⟩ := exists_var_of_lt (Γ := Γ) (Nat.lt_of_succ_lt_succ bound)
      exact ⟨σ, .vs v, by simp [varIndex, same]⟩

/-- The decodings of the types of a HOL context form a context of objects. -/
theorem scoped_objects {Base : Type u} {Const : Ty Base → Type v} (e : Encoding Base Const)
    (Γ : Ctx Base) : Scoped e (HOL.Rename.id (Γ := Γ)) ([] : List (Formula Const Γ)) (e.ctx Γ) where
  injective _ _ same := same
  objects v := ⟨_, e.ctxLookup_var v, .refl _⟩
  hyps index _ notObject found := by
    rw [ctxLookup_eq_getElem?] at found
    have bound : index < Γ.length := by
      cases lookup : (e.ctx Γ)[index]? with
      | none => rw [lookup] at found; cases found
      | some _ => simpa [Encoding.ctx] using (List.getElem?_eq_some_iff.mp lookup).1
    obtain ⟨_, v, same⟩ := exists_var_of_lt bound
    exact absurd same (notObject v)
  core _ m := absurd m List.not_mem_nil

/-- The types of the proofs of closed core hypotheses form a context of
hypotheses. -/
theorem scoped_hypotheses {Base : Type u} {Const : Ty Base → Type v} (e : Encoding Base Const)
    {Δ : List (Formula Const [])} (core : ∀ δ ∈ Δ, δ.isCore = true) :
    Scoped e (HOL.Rename.id (Γ := [])) Δ (Δ.map fun δ => .app (.con "eps") (e.translate δ)) where
  injective v := nomatch v
  objects v := nomatch v
  hyps index _ _ found := by
    rw [ctxLookup_eq_getElem?, List.getElem?_map] at found
    cases lookup : Δ[index]? with
    | none => rw [lookup] at found; cases found
    | some δ =>
        rw [lookup] at found; simp only [Option.map_some, Option.some.injEq] at found
        obtain ⟨bound, same⟩ := List.getElem?_eq_some_iff.mp lookup
        have closedEntry : Closed (LF.Term.app (.con "eps") (e.translate δ)) := .app .con (e.translate_wellScoped δ)
        refine ⟨⟨index, bound⟩, ?_⟩
        rw [← found, closedEntry.lift, HOL.rename_id]; simp [same]; exact .refl _
  core := core

section Theorems

variable {Base : Type u} {Const : Ty Base → Type v}
variable {e : Encoding Base Const} (names : SttfaNames e)
include names

/-- **Adequacy of the STTfa hub with universal quantification, modulo the
coding of witnesses**: a coded normal term of the type of the proofs of a
closed core formula, in the context of the types of the proofs of closed core
hypotheses, gives a proof of the formula from the hypotheses. -/
theorem sttfa_adequate_coded {Δ : List (Formula Const [])} (core : ∀ δ ∈ Δ, δ.isCore = true)
    {φ : Formula Const []} (coreφ : φ.isCore = true) {M : LF.Term}
    (coded : Coded names (HOL.Rename.id (Γ := [])) M)
    (normal : IsNormal (Step (sttfaProofTheory e)) M)
    (typed : LambdaPiModulo (sttfaProofTheory e)
      (Δ.map fun δ => .app (.con "eps") (e.translate δ)) M (.app (.con "eps") (e.translate φ))) :
    Nonempty (HOL.ProofSyntaxModulo [] Δ φ) := by
  rw [step_proofTheory] at normal
  exact (adequacy_coded names coded (scoped_hypotheses e core) normal typed).1 φ coreφ (by rw [HOL.rename_id]; exact .refl _)

/-- **Adequacy for formulas with free objects**: a coded normal term of the
type of the proofs of a core formula, in the context of the decodings of its
objects, gives a proof of the formula. -/
theorem sttfa_adequate_coded_open {Γ : Ctx Base} {φ : Formula Const Γ} (coreφ : φ.isCore = true)
    {M : LF.Term} (coded : Coded names (HOL.Rename.id (Γ := Γ)) M)
    (normal : IsNormal (Step (sttfaProofTheory e)) M)
    (typed : LambdaPiModulo (sttfaProofTheory e) (e.ctx Γ) M (.app (.con "eps") (e.translate φ))) :
    Nonempty (HOL.ProofSyntaxModulo [] [] φ) := by
  rw [step_proofTheory] at normal
  exact (adequacy_coded names coded (scoped_objects e Γ) normal typed).1 φ coreφ (by rw [HOL.rename_id]; exact .refl _)

end Theorems

/-! ## Controls -/

theorem predVar_normal : HOL.BetaNormalization.Normal predVar := fun _ ⟨step⟩ => by
  cases step with | appFun _ i | appArg _ i => cases i

/-- The normal type of the proofs of `pred x`, for the newest object `x`. -/
abbrev predVarProofs : LF.Term := sttfaControl.epsNF sttfaControl_names.base predVar

private theorem sttfa_normal_lam {d b : LF.Term}
    (hd : IsNormal (Step STTfa.theory) d) (hb : IsNormal (Step STTfa.theory) b) :
    IsNormal (Step STTfa.theory) (.lam d b) := fun _ step => by
  rcases step.lam_inv with root | ⟨_, i, _⟩ | ⟨_, i, _⟩
  · exact RootStep.not_lam STTfa.orthogonal.leftAlgebraic.headed root
  · exact hd _ i
  · exact hb _ i

/-- **The normal proof of `∀ x. pred x ⇒ pred x`**: `λ x. λ h. h`. -/
def predSelfTerm : LF.Term :=
  .lam (Encoding.elNF sttfaControl_names.base ι) (.lam predVarProofs (.var 0))

theorem predSelfTerm_coded : Coded sttfaControl_names (HOL.Rename.id (Γ := [])) predSelfTerm :=
  .lamObj ι (.lamHyp (.eps _) (.hyp fun v same => by
    cases v with | vz => simp [HOL.Rename.lift, varIndex] at same | vs w => exact nomatch w))

theorem predSelfTerm_normal : IsNormal (Step (sttfaProofTheory sttfaControl)) predSelfTerm := by
  rw [step_proofTheory]
  exact sttfa_normal_lam (sttfaControl_names.hub.elNF_normal ι)
    (sttfa_normal_lam (epsNF_normal_all sttfaControl_names predVar predVar_normal)
      (var_normal STTfa.orthogonal.leftAlgebraic.headed 0))

theorem predSelfTerm_typed :
    LambdaPiModulo (sttfaProofTheory sttfaControl) [] predSelfTerm
      (.app (.con "eps") (sttfaControl.translate (.all (.imp predVar predVar)))) := by
  have names := sttfaControl_names
  have declares := proofTheory_declares names
  have objects := (scoped_objects sttfaControl []).extendObj names ι
  have hypothesis := objects.extendHyp (domain := predVarProofs) (p := predVar) rfl
    (.symm _ _ (conv_eps_epsNF names (HOL.rename (HOL.Rename.lift HOL.Rename.id) predVar)))
  have firstTyped := translateNF_typed_scoped names predVar objects
  have secondTyped := translateNF_typed_scoped names predVar hypothesis
  have innerTyped : LambdaPiModulo (sttfaProofTheory sttfaControl)
      [Encoding.elNF names.base ι] (.lam predVarProofs (.var 0)) (.pi predVarProofs (lift 1 0 predVarProofs)) :=
    .lam (sttfaControlProofs.proof_typed firstTyped) (sttfaControlProofs.proof_typed secondTyped)
      arrow_rule (.var (lookup_cons_zero _ _))
  have outerTyped := HasType.lam (elNF_typed names ι)
    (.pi (sttfaControlProofs.proof_typed firstTyped) (sttfaControlProofs.proof_typed secondTyped) arrow_rule)
    arrow_rule innerTyped
  exact .conv outerTyped (conv_toProofTheory (.symm _ _ (conv_eps_epsNF names (.all (.imp predVar predVar) : Formula ControlConst []))))
    (sttfaControlProofs.proof_typed (declares.translate_typed (Γ := []) _))

/-- **Adequacy at a universal introduction**: the normal `λ x. λ h. h` gives
back a proof of `∀ x. pred x ⇒ pred x`. -/
theorem predSelf_adequate :
    Nonempty (HOL.ProofSyntaxModulo [] ([] : List (Formula ControlConst []))
      (.all (.imp predVar predVar))) :=
  sttfa_adequate_coded sttfaControl_names (Δ := []) (fun _ m => absurd m List.not_mem_nil)
    rfl predSelfTerm_coded predSelfTerm_normal predSelfTerm_typed

/-- The normal type of the proofs of `∀ x. pred x`. -/
abbrev predAllProofs : LF.Term :=
  sttfaControl.epsNF sttfaControl_names.base (.all predVar : Formula ControlConst [])

/-- **The normal proof of `(∀ x. pred x) ⇒ pred point`**: `λ h. h point`, whose
∀-witness `point` is the translation of a HOL term. -/
def predInstanceTerm : LF.Term := .lam predAllProofs (.app (.var 0) (.con "point"))

theorem predInstanceTerm_coded :
    Coded sttfaControl_names (HOL.Rename.id (Γ := [])) predInstanceTerm :=
  .lamHyp (.pi (.eps _)) (.appObj (.const ControlConst.point) rfl (.hyp fun v => nomatch v))

theorem predInstanceTerm_normal :
    IsNormal (Step (sttfaProofTheory sttfaControl)) predInstanceTerm := by
  rw [step_proofTheory]
  have headed := STTfa.orthogonal.leftAlgebraic.headed
  have allNormal : HOL.BetaNormalization.Normal (.all predVar : Formula ControlConst []) :=
    fun _ ⟨step⟩ => by cases step with | all inner => exact predVar_normal _ ⟨inner⟩
  refine sttfa_normal_lam (epsNF_normal_all sttfaControl_names _ allNormal) fun _ step => ?_
  rcases step.app_inv with root | ⟨_, i, _⟩ | ⟨_, i, _⟩
  · rcases root.headConst_or_beta headed with ⟨_, _, _, same⟩ | ⟨_, head⟩
    · cases same
    · simp [headConst] at head
  · exact var_normal headed _ _ i
  · exact sttfa_con_normal (by decide) _ i

theorem predInstanceTerm_typed :
    LambdaPiModulo (sttfaProofTheory sttfaControl) [] predInstanceTerm
      (.app (.con "eps") (sttfaControl.translate (.imp (.all predVar) predPoint))) := by
  have names := sttfaControl_names
  have declares := proofTheory_declares names
  have firstTyped := translateNF_typed_scoped names predVar ((scoped_objects sttfaControl []).extendObj names ι)
  have allTyped : LambdaPiModulo (sttfaProofTheory sttfaControl) [] predAllProofs (.srt .type) :=
    .pi (elNF_typed names ι) (sttfaControlProofs.proof_typed firstTyped) arrow_rule
  have closedAll : Closed predAllProofs := sttfaControl.epsNF_closed names.base_closed _
  have headTyped : LambdaPiModulo (sttfaProofTheory sttfaControl) [predAllProofs] (.var 0) predAllProofs :=
    .var (by rw [lookup_cons_zero, closedAll.lift])
  have pointTyped : LambdaPiModulo (sttfaProofTheory sttfaControl) [predAllProofs] (.con "point")
      (Encoding.elNF names.base ι) :=
    .conv (declares.sym_typed (.const .point)) (conv_toProofTheory (El_conv_elNF names ι)) (elNF_typed names ι)
  have applied := HasType.app headTyped pointTyped
  change LambdaPiModulo _ _ _ predPointProofs at applied
  have formulaTyped : ∀ {context : LFTyping.Ctx}, LambdaPiModulo (sttfaProofTheory sttfaControl)
      context (sttfaControl.translate predPoint) (sttfaControl.El (sttfaControl.code .prop)) :=
    declares.apply_typed (declares.sym_typed (.const .pred)) (declares.sym_typed (.const .point))
  have converted := conv_eps_epsNF names (.imp (.all predVar) predPoint : Formula ControlConst [])
  rw [sttfaControl.epsNF_imp names.base_closed] at converted
  exact .conv (HasType.lam allTyped (sttfaControlProofs.proof_typed formulaTyped) arrow_rule applied)
    (conv_toProofTheory (.symm _ _ converted)) (sttfaControlProofs.proof_typed (declares.translate_typed (Γ := []) _))

/-- **Adequacy at a universal elimination**: the normal `λ h. h point` gives
back a proof of `(∀ x. pred x) ⇒ pred point`. -/
theorem predInstance_adequate :
    Nonempty (HOL.ProofSyntaxModulo [] ([] : List (Formula ControlConst []))
      (.imp (.all predVar) predPoint)) :=
  sttfa_adequate_coded sttfaControl_names (Δ := []) (fun _ m => absurd m List.not_mem_nil)
    rfl predInstanceTerm_coded predInstanceTerm_normal predInstanceTerm_typed

/-- **The normal proof of `pred x ⇒ pred x`**, with `x` free: `λ h. h`. -/
def predOpenTerm : LF.Term := .lam predVarProofs (.var 0)

theorem predOpenTerm_coded : Coded sttfaControl_names (HOL.Rename.id (Γ := [ι])) predOpenTerm :=
  .lamHyp (.eps _) (.hyp fun v same => by
    cases v with | vz => simp [HOL.Rename.id, varIndex] at same | vs w => exact nomatch w)

theorem predOpenTerm_normal : IsNormal (Step (sttfaProofTheory sttfaControl)) predOpenTerm := by
  rw [step_proofTheory]
  exact sttfa_normal_lam (epsNF_normal_all sttfaControl_names predVar predVar_normal)
    (var_normal STTfa.orthogonal.leftAlgebraic.headed 0)

theorem predOpenTerm_typed :
    LambdaPiModulo (sttfaProofTheory sttfaControl) (sttfaControl.ctx [ι]) predOpenTerm
      (.app (.con "eps") (sttfaControl.translate (.imp predVar predVar))) := by
  have names := sttfaControl_names
  have declares := proofTheory_declares names
  have objects := scoped_objects sttfaControl [ι]
  have hypothesis := objects.extendHyp (domain := predVarProofs) (p := predVar) rfl
    (.symm _ _ (conv_eps_epsNF names (HOL.rename HOL.Rename.id predVar)))
  have lamTyped : LambdaPiModulo (sttfaProofTheory sttfaControl) (sttfaControl.ctx [ι])
      predOpenTerm (.pi predVarProofs (lift 1 0 predVarProofs)) :=
    .lam (sttfaControlProofs.proof_typed (translateNF_typed_scoped names predVar objects))
      (sttfaControlProofs.proof_typed (translateNF_typed_scoped names predVar hypothesis))
      arrow_rule (.var (lookup_cons_zero _ _))
  exact .conv lamTyped (conv_toProofTheory (.symm _ _ (conv_eps_epsNF names (.imp predVar predVar))))
    (sttfaControlProofs.proof_typed (declares.translate_typed _))

/-- **Adequacy with a free object**: the normal `λ h. h` gives back a proof of
`pred x ⇒ pred x` in the context `x : ι`. -/
theorem predOpen_adequate :
    Nonempty (HOL.ProofSyntaxModulo [] ([] : List (Formula ControlConst [ι])) (.imp predVar predVar)) :=
  sttfa_adequate_coded_open sttfaControl_names rfl predOpenTerm_coded predOpenTerm_normal predOpenTerm_typed

/-- A translation with computed domains is a constant only for a constant of
the signature, `⊤` or `⊥`. -/
theorem translateNF_eq_con {Base : Type u} {Const : Ty Base → Type v} (e : Encoding Base Const)
    (base : Symbol Base Const → LF.Term) {Γ : Ctx Base} {τ : Ty Base} (t : Term Const Γ τ)
    {name : String} (same : e.translateNF base t = .con name) :
    (∃ (τ' : Ty Base) (c : Const τ'), name = e.name (.const c)) ∨ name = e.name .top ∨
      name = e.name .bot := by
  cases t with
  | const c => exact .inl ⟨_, c, (LF.Term.con.inj same).symm⟩
  | top => exact .inr (.inl (LF.Term.con.inj same).symm)
  | bot => exact .inr (.inr (LF.Term.con.inj same).symm)
  | _ => simp [Encoding.translateNF, Encoding.sym, Encoding.binary, Encoding.equation, Encoding.binder] at same

/-- A coded term is no constant. -/
theorem not_coded_con {Base : Type u} {Const : Ty Base → Type v} {e : Encoding Base Const}
    (names : SttfaNames e) {Γ Θ : Ctx Base} {ρ : HOL.Rename Base Γ Θ} (name : String) :
    ¬ Coded names (@ρ) (.con name) := fun coded => by
  generalize sameTerm : LF.Term.con name = t at coded
  cases coded <;> simp at sameTerm

/-- **The coding excludes the bare `and`**: the normal inhabitant `h and` of
the type of the proofs of `pred point`, in the context of the proofs of
`∀ f. pred point`, is coded for no placement of objects. -/
theorem andWitnessTerm_not_coded {Γ Θ : Ctx Unit} {ρ : HOL.Rename Unit Γ Θ} :
    ¬ Coded sttfaControl_names (@ρ) andWitnessTerm := fun coded => by
  generalize sameTerm : andWitnessTerm = t at coded
  cases coded with
  | appProof _ codedArg =>
      simp only [andWitnessTerm, LF.Term.app.injEq] at sameTerm
      obtain ⟨-, rfl⟩ := sameTerm; exact not_coded_con sttfaControl_names _ codedArg
  | appObj _ _ _ =>
      simp only [andWitnessTerm, LF.Term.app.injEq] at sameTerm
      rcases translateNF_eq_con sttfaControl _ _ sameTerm.2.symm with ⟨_, c, named⟩ | named | named
      · cases c <;> simp [sttfaControl, controlEncoding, controlName] at named
      · simp [sttfaControl, controlEncoding, controlName] at named
      · simp [sttfaControl, controlEncoding, controlName] at named
  | _ => simp [andWitnessTerm] at sameTerm

/-- **The coding is needed**: the witness of `sttfa_not_exactly_adequate` is a
normal term of the type of the proofs of `pred point`, in the context of the
proofs of `∀ f. pred point`, and it is not coded. -/
theorem sttfa_coding_needed :
    IsNormal (Step (sttfaProofTheory sttfaControl)) andWitnessTerm ∧
      LambdaPiModulo (sttfaProofTheory sttfaControl)
        [.app (.con "eps") (sttfaControl.translate andWitnessFormula)] andWitnessTerm
        predPointProofs ∧
      ¬ Coded sttfaControl_names (HOL.Rename.id (Γ := [])) andWitnessTerm :=
  ⟨andWitnessTerm_normal, andWitnessTerm_typed, andWitnessTerm_not_coded⟩

#print axioms normal_lift
#print axioms epsNF_normal_all
#print axioms epsNF_injective_all
#print axioms translateNF_typed_scoped
#print axioms adequacy_coded
#print axioms sttfa_adequate_coded
#print axioms sttfa_adequate_coded_open
#print axioms predSelf_adequate
#print axioms predInstance_adequate
#print axioms predOpen_adequate
#print axioms sttfa_coding_needed

end Mettapedia.GSLT.Dedukti.HOLHub
