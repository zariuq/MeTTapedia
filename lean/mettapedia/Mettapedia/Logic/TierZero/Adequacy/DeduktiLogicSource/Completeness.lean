module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Soundness

/-!
# What holds in the λΠ-calculus modulo rewriting, the page derives

Take any set of sequents that is closed under the page, the inferences of equality and a signature `Θ`. Two
convertible terms are equal in it, wherever the two are written (`conv_mem`): a step of the calculus rewrites
one place inside a term, and equality goes through every operation of the page. A typed term has its type in
it, under hypotheses that give every variable its declared type (`typed_mem`). Each inference of the
calculus is an inference of the page.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (lift subst subst0 Ctx ctxLookup)
open Mettapedia.GSLT.LanguageDef.LFContextualBetaEta (Context)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dedukti (Theory Conv RootStep Step HasType LambdaPiModulo lift_lift_same ctxLookup_eq_getElem?)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open HypotheticalJudgments (JudgmentAt)
open FamilyFormation (below equation equations Instances Equality writtenHyps_eq forall_two)

variable {V : Type} {Γ : List (Ty H V)}

/-! ## Equality goes through the operations of the page -/

section
variable {B : Frame (Constructor.signature Terms V)} {D : Query Judged B → Prop} {hs : Facts Judged B Γ}

theorem unweakened {j : J B Γ} (h : D ⟨Γ, hs, j⟩) : D ⟨Γ, hs.map (·.weaken []), j⟩ :=
  (congrArg (fun hs => D ⟨Γ, hs, j⟩) (writtenHyps_eq hs)).mpr h

variable (equality : Equality (js := judgments) D)
include equality

theorem Pi_equal {A A' : T B Γ expr} {P P' : T B (expr :: Γ) expr}
    (h : D ⟨Γ, hs, equation (js := judgments) A A'⟩)
    (k : D ⟨expr :: Γ, below expr hs, equation (js := judgments) P P'⟩) :
    D ⟨Γ, hs, equation (js := judgments) (Pi A P) (Pi A' P')⟩ :=
  equality.congr (.inl ⟨.declared ⟨.inl (3 : Fin 6), noSorts⟩, rfl⟩)
    (kernel! forall_two.mpr ⟨unweakened h, k⟩)

theorem Lam_equal {A A' : T B Γ expr} {t t' : T B (expr :: Γ) expr}
    (h : D ⟨Γ, hs, equation (js := judgments) A A'⟩)
    (k : D ⟨expr :: Γ, below expr hs, equation (js := judgments) t t'⟩) :
    D ⟨Γ, hs, equation (js := judgments) (Lam A t) (Lam A' t')⟩ :=
  equality.congr (.inl ⟨.declared ⟨.inl (4 : Fin 6), noSorts⟩, rfl⟩)
    (kernel! forall_two.mpr ⟨unweakened h, k⟩)

theorem App_equal {f f' a a' : T B Γ expr} (h : D ⟨Γ, hs, equation (js := judgments) f f'⟩)
    (k : D ⟨Γ, hs, equation (js := judgments) a a'⟩) :
    D ⟨Γ, hs, equation (js := judgments) (App f a) (App f' a')⟩ :=
  equality.congr (.inl ⟨.declared ⟨.inl (5 : Fin 6), noSorts⟩, rfl⟩)
    (kernel! forall_two.mpr ⟨unweakened h, unweakened k⟩)
end

/-! ## Conversion -/

variable {Θ : Theory} {D : Query Judged (names (V := V)) → Prop} (closed : Closed D)
  (equality : Equality (js := judgments) D) (declared : Instances.Holds (Declared Θ) D)
include closed equality declared

/-- One step of the calculus, at any place inside a term. -/
theorem step_mem (context : Context) {l r : LF.Term} (root : RootStep Θ l r) :
    ∀ {Γ : List (Ty H V)} (hs : Facts Judged names Γ) (κ : Choice Γ),
      D ⟨Γ, hs, equation (js := judgments) (encode κ (context.plug l)) (encode κ (context.plug r))⟩ := by
  induction context with
  | hole =>
    intro Γ hs κ
    cases root with
    | beta A t a =>
      have h := closed.beta hs (encode κ A) (encode κ.bound t) (encode κ a)
      rwa [← encode_subst0] at h
    | delta found => exact declared _ _ (.definition hs κ found) (by simp)
    | rule σ member =>
      have h := declared _ _ (.rule hs (fun i => encode κ (σ i)) member) (by simp)
      rwa [← encode_inst, ← encode_inst] at h
  | piDomain rest P ih => intro Γ hs κ; exact Pi_equal equality (ih hs κ) (equality.refl _ _)
  | piBody A rest ih => intro Γ hs κ; exact Pi_equal equality (equality.refl _ _) (ih _ κ.bound)
  | lamDomain rest t ih => intro Γ hs κ; exact Lam_equal equality (ih hs κ) (equality.refl _ _)
  | lamBody A rest ih => intro Γ hs κ; exact Lam_equal equality (equality.refl _ _) (ih _ κ.bound)
  | appFunction rest a ih => intro Γ hs κ; exact App_equal equality (ih hs κ) (equality.refl _ _)
  | appArgument f rest ih => intro Γ hs κ; exact App_equal equality (equality.refl _ _) (ih hs κ)

/-- **Convertible terms are equal.** -/
theorem conv_mem {l r : LF.Term} (convertible : Conv Θ l r) (hs : Facts Judged names Γ) (κ : Choice Γ) :
    D ⟨Γ, hs, equation (js := judgments) (encode κ l) (encode κ r)⟩ := by
  induction convertible with
  | rel _ _ step =>
    cases step with
    | inContext context root => exact step_mem closed equality declared context root hs κ
  | refl _ => exact equality.refl _ _
  | symm _ _ _ ih => exact equality.symm ih
  | trans _ _ _ _ _ ih ih' => exact equality.trans ih ih'

/-! ## Typing -/

omit closed equality declared in
/-- Hypotheses give the variables of a context their declared types. -/
theorem assuming_mem {Δ : Ctx} {hs : Facts Judged names Γ} {κ : Choice Γ}
    (all : ∀ i C, ctxLookup Δ i = some C → typed (κ i) (encode κ C) ∈ hs) (A : LF.Term) :
    ∀ i C, ctxLookup (A :: Δ) i = some C →
      typed (κ.bound i) (encode κ.bound C) ∈ assuming (encode κ A) hs := by
  intro i C found
  cases i with
  | zero =>
    obtain rfl : lift 1 0 A = C := Option.some.inj found
    rw [encode_lift_bound]
    exact .head _
  | succ i =>
    rw [ctxLookup_eq_getElem?, List.getElem?_cons_succ] at found
    obtain ⟨E, entry, rfl⟩ := Option.map_eq_some_iff.mp found
    have earlier : ctxLookup Δ i = some (lift (i + 1) 0 E) := by rw [ctxLookup_eq_getElem?, entry]; rfl
    have same : lift (i + 1 + 1) 0 E = lift 1 0 (lift (i + 1) 0 E) := by
      rw [lift_lift_same, Nat.add_comm 1 (i + 1)]
    rw [same, encode_lift_bound]
    exact .tail _ (List.mem_map.mpr ⟨_, all i _ earlier, by kernel_rfl⟩)

/-- **A typed term has its type**, under hypotheses that give the variables theirs. -/
theorem typed_mem {Δ : Ctx} {t A : LF.Term} (typing : LambdaPiModulo Θ Δ t A) :
    ∀ {Γ : List (Ty H V)} (hs : Facts Judged names Γ) (κ : Choice Γ),
      (∀ i C, ctxLookup Δ i = some C → typed (κ i) (encode κ C) ∈ hs) →
        D ⟨Γ, hs, typed (encode κ t) (encode κ A)⟩ := by
  have products : ∀ {a b c : LF.Srt}, (⟨a, b, c⟩ : LFProfile.ProductRule) ∈ LFProfile.standardLF.products →
      a = .type ∧ b = c := by
    intro a b c mem
    rcases List.mem_cons.mp mem with same | mem
    · cases same; exact ⟨rfl, rfl⟩
    · cases List.mem_singleton.mp mem; exact ⟨rfl, rfl⟩
  induction typing with
  | @sort _ source target axiomHolds =>
    intro Γ hs κ _
    cases source with
    | type => cases Option.some.inj axiomHolds; exact closed.universe hs
    | kind => cases axiomHolds
  | var found => intro Γ hs κ all; exact closed.hypothesis (all _ _ found)
  | con found => intro Γ hs κ _; exact declared _ _ (.constant hs κ found) (by simp)
  | @pi _ A P _ s _ _ _ rule typeA typeP =>
    intro Γ hs κ all
    obtain ⟨rfl, rfl⟩ := products rule
    refine closed.product hs _ _ (universeOf s) (typeA hs κ all) ?_
    rw [weaken_universeOf]
    exact typeP _ κ.bound (assuming_mem all A)
  | @lam _ A t P _ s _ _ _ rule _ typeA typeP typeT =>
    intro Γ hs κ all
    obtain ⟨rfl, rfl⟩ := products rule
    refine closed.abstraction hs _ _ _ (universeOf s) (typeA hs κ all) ?_ (typeT _ κ.bound (assuming_mem all A))
    rw [weaken_universeOf]
    exact typeP _ κ.bound (assuming_mem all A)
  | app _ _ typeF typeA =>
    intro Γ hs κ all
    have h := closed.application hs _ _ _ _ (typeF hs κ all) (typeA hs κ all)
    rwa [← encode_subst0] at h
  | conv _ convertible _ typeT typeA =>
    intro Γ hs κ all
    exact closed.conversion hs _ _ _ (universeOf _) (typeT hs κ all)
      (conv_mem closed equality declared convertible hs κ) (typeA hs κ all)

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
