module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.KernelTerms
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Lines
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Derivations

/-!
# What a theory of the page derives holds in simply typed logic

A term of the page is read as a simply typed term (`mean`). A theorem of the page says that its proposition is in a
given simply typed logic of the environment (`Theory`), an equation says that its two sides are convertible after all
defined constants are replaced (`Alike`). With this meaning the logic has the equations and the inferences of the core
(`valid_closed`) and those of equality (`valid_equality`). So a theory of the page whose further lines and inferences
hold in this meaning derives only what the logic contains (`sound`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor Parameter)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL.EtaConversion (BetaEtaConv)
open GuardedPremises (Query Facts)
open FamilyFormation (Reading Equality equation equations below Instances DerivesWith)

/-! ## Judgments -/

section
variable {ks : List (Parametric.Scheme H Constructor)} {U : Type} {F : Frame (Constructor.signature (Terms ks) U)}
  {Γ : List (Parametric.Ty H U)}

/-- The proposition of a theorem, or the two sides of an equation. -/
def parts : J F Γ → T F Γ prop ⊕ Option (Σ a b : Parametric.Ty H U, T F Γ a × T F Γ b)
  | ⟨⟨.inl (0 : Fin 1), _⟩, xs⟩ => match (kernel! xs : Args (Ops F) [([], prop)] Γ) with
    | .cons p .nil => .inl p
  | ⟨⟨.inr (.holds .equation), τ⟩, xs⟩ => match (kernel! xs : Args (Ops F) [([], τ A₂), ([], τ B₂)] Γ) with
    | .cons l (.cons r .nil) => .inr (some ⟨_, _, l, r⟩)
  | ⟨⟨.inr _, _⟩, _⟩ => .inr none

theorem parts_theorem (p : T F Γ prop) : parts («theorem» p) = .inl p := by kernel_rfl

theorem parts_equation {a : Parametric.Ty H U} (l r : T F Γ a) :
    parts (equation (js := judgments) l r) = .inr (some ⟨a, a, l, r⟩) := by kernel_rfl

theorem theorem_injective {p q : T F Γ prop} (h : «theorem» p = «theorem» q) : p = q :=
  Sum.inl.inj ((parts_theorem p).symm.trans ((congrArg parts h).trans (parts_theorem q)))

theorem theorem_ne_equation {a : Parametric.Ty H U} (p : T F Γ prop) (l r : T F Γ a) :
    «theorem» p ≠ equation (js := judgments) l r := fun h =>
  nomatch (parts_theorem p).symm.trans ((congrArg parts h).trans (parts_equation l r))

theorem weaken_theorem (bs : List (Parametric.Ty H U)) (p : T F Γ prop) :
    HypotheticalJudgments.JudgmentAt.weaken bs («theorem» p) =
      «theorem» (rename (S := Ops F) (fun _ x => weakenVar bs x) p) := by kernel_rfl

theorem weaken_theorems (bs : List (Parametric.Ty H U)) (ps : List (T F Γ prop)) :
    (ps.map «theorem»).map (HypotheticalJudgments.JudgmentAt.weaken bs) =
      (ps.map (rename (S := Ops F) (fun _ x => weakenVar bs x))).map «theorem» := by
  simp only [List.map_map]
  exact List.map_congr_left fun p _ => weaken_theorem bs p
end

/-! ## The same value -/

section
variable {d : Nat} {environment : Environment} {Δ : HOL.Ctx (Fin d ⊕ Nat)} {a b : Simple d}

/-- Values that are convertible after all defined constants are replaced. -/
def Alike (m m' : STerm environment Δ a) : Prop := BetaEtaConv (expand m) (expand m')

namespace Alike

theorem refl (m : STerm environment Δ a) : Alike m m := Relation.EqvGen.refl _

theorem symm {m m' : STerm environment Δ a} (h : Alike m m') : Alike m' m := Relation.EqvGen.symm _ _ h

theorem trans {m m' m'' : STerm environment Δ a} (h : Alike m m') (k : Alike m' m'') : Alike m m'' :=
  Relation.EqvGen.trans _ _ _ h k

theorem app {f f' : STerm environment Δ (.arr a b)} {x x' : STerm environment Δ a} (h : Alike f f')
    (k : Alike x x') : Alike (.app f x) (.app f' x') := HOL.BetaEtaSubstitution.app_congr h k

theorem lam {t t' : STerm environment (a :: Δ) b} (h : Alike t t') : Alike (.lam t) (.lam t') :=
  HOL.BetaEtaSubstitution.lam_congr h

theorem imp {p p' q q' : STerm environment Δ .prop} (h : Alike p p') (k : Alike q q') :
    Alike (.imp p q) (.imp p' q') := HOL.BetaEtaSubstitution.imp_congr h k

theorem all {p p' : STerm environment (a :: Δ) .prop} (h : Alike p p') : Alike (.all p) (.all p') :=
  HOL.BetaEtaSubstitution.all_congr h
end Alike
end

section
variable {ks : List (Parametric.Scheme H Constructor)} {rs : List (Parametric.Scheme H ParametricDecode.Rule)}
  {d : Nat} {B : Frame (Constructor.signature (Terms ks) (Params d))} {environment : Environment} {Γ : List (Srt d)}
  {a b s : Srt d}

/-- The same values of the arguments of an operation. -/
inductive AlikeArgs : {places : List (List (Srt d) × Srt d)} → Vals B environment places Γ →
    Vals B environment places Γ → Prop
  | nil : AlikeArgs .nil .nil
  | cons {bs : List (Srt d)} {s : Srt d} {places : List (List (Srt d) × Srt d)} {x y : Val environment (bs ++ Γ) s}
      {xs ys : Vals B environment places Γ} : Alike x y → AlikeArgs xs ys → AlikeArgs (.cons x xs) (.cons y ys)

theorem lamB_alike : ∀ (bs : List (Srt d)) {s : Srt d} {t t' : Val environment (bs ++ Γ) s}, Alike t t' →
    Alike (lamB bs t) (lamB bs t')
  | [], _, _, _, h => h
  | b :: bs, s, _, _, h => lamB_alike bs (s := fn b s) h.lam

theorem apps_alike : ∀ {places : List (List (Srt d) × Srt d)} {b : Srt d} {f f' : Val environment Γ (funs id places b)}
    {xs ys : Vals B environment places Γ}, Alike f f' → AlikeArgs xs ys → Alike (apps f xs) (apps f' ys)
  | [], _, _, _, _, _, h, .nil => h
  | (bs, _) :: places, b, _, _, _, _, h, .cons first rest =>
    apps_alike (places := places) (b := b) (h.app (lamB_alike bs first)) rest

namespace AlikeArgs

theorem ap {xs ys : Vals B environment [([], fn a b), ([], a)] Γ} (h : AlikeArgs xs ys) :
    Alike (Vals.ap xs) (Vals.ap ys) := by
  obtain _ | ⟨f, _ | ⟨x, _ | _⟩⟩ := h
  exact f.app x

theorem lam {xs ys : Vals B environment [([a], b)] Γ} (h : AlikeArgs xs ys) :
    Alike (Vals.lam xs) (Vals.lam ys) := by
  obtain _ | ⟨t, _ | _⟩ := h
  exact t.lam

theorem imp {xs ys : Vals B environment [([], prop), ([], prop)] Γ} (h : AlikeArgs xs ys) :
    Alike (Vals.imp xs) (Vals.imp ys) := by
  obtain _ | ⟨p, _ | ⟨q, _ | _⟩⟩ := h
  exact p.imp q

theorem all {xs ys : Vals B environment [([a], prop)] Γ} (h : AlikeArgs xs ys) :
    Alike (Vals.all xs) (Vals.all ys) := by
  obtain _ | ⟨p, _ | _⟩ := h
  exact p.all

theorem substituted {xs ys : Vals B environment [([a], b), ([], a)] Γ} (h : AlikeArgs xs ys) :
    Alike (Vals.substituted xs) (Vals.substituted ys) := by
  obtain _ | ⟨t, _ | ⟨x, _ | _⟩⟩ := h
  exact t.lam.app x
end AlikeArgs

/-- **Every operation respects the same values.** -/
theorem operate_alike (g : Meanings B environment) : {s : Srt d} → (o : (Ops B).Op s) →
    {xs ys : Vals B environment ((Ops B).arity o) Γ} → AlikeArgs xs ys → Alike (operate g o xs) (operate g o ys)
  | _, .inr (.mk n), _, _, h =>
    apps_alike (places := (Symbol.name n).arguments) (Alike.refl (HOL.weakenCtx (Γ.map kind) (g (.name n)))) h
  | _, .inl ⟨.declared ⟨.inl ⟨0, _⟩, τ⟩, rfl⟩, xs, ys, h =>
    kernel! AlikeArgs.ap (a := τ A₂) (b := τ B₂) (xs := xs) (ys := ys) h
  | _, .inl ⟨.declared ⟨.inl ⟨1, _⟩, τ⟩, rfl⟩, xs, ys, h =>
    kernel! AlikeArgs.lam (a := τ A₂) (b := τ B₂) (xs := xs) (ys := ys) h
  | _, .inl ⟨.declared ⟨.inl ⟨2, _⟩, _⟩, rfl⟩, xs, ys, h => kernel! AlikeArgs.imp (xs := xs) (ys := ys) h
  | _, .inl ⟨.declared ⟨.inl ⟨3, _⟩, τ⟩, rfl⟩, xs, ys, h =>
    kernel! AlikeArgs.all (a := τ A₁) (xs := xs) (ys := ys) h
  | _, .inl ⟨.declared ⟨.inl ⟨k + 4, less⟩, τ⟩, rfl⟩, xs, ys, h => by
    let y : Symbol B := .operation ⟨k, lt_of_further less⟩ (kernel! τ)
    have same : AlikeArgs (B := B) (environment := environment) (Γ := Γ) (places := y.arguments)
      (kernel! xs) (kernel! ys) := kernel! h
    exact kernel! apps_alike (Alike.refl (HOL.weakenCtx (Γ.map kind) (g y))) same
  | _, .inl ⟨.declared ⟨.inr _, _⟩, rfl⟩, _, _, _ => .refl _
  | _, .inl ⟨.lambda _ _, rfl⟩, _, _, _ => .refl _
  | _, .inl ⟨.multiLambda _ _ _, rfl⟩, _, _, _ => .refl _
  | _, .inl ⟨.substitute a b, rfl⟩, xs, ys, h =>
    kernel! AlikeArgs.substituted (a := a) (b := b) (xs := xs) (ys := ys) h
  | _, .inl ⟨.collection _ _ _, rfl⟩, _, _, _ => .refl _

/-! ## Sequents -/

/-- **A sequent of the page whose hypotheses are theorems holds in a simply typed logic.** -/
def Valid (E : Sequents environment d) (g : Meanings B environment) (q : Query Judged B) : Prop :=
  ∀ ps : List (T B q.context prop), q.hypotheses = ps.map «theorem» →
    (∀ p, q.conclusion = «theorem» p → E (q.context.map kind) (ps.map (mean g)) (mean g p)) ∧
      ∀ {s : Srt d} (l r : T B q.context s),
        q.conclusion = equation (js := judgments) l r → Alike (mean g l) (mean g r)

variable {E : Sequents environment d} {g : Meanings B environment} {hs : Facts Judged B Γ}

theorem Valid.of_theorem {p : T B Γ prop}
    (h : ∀ ps : List (T B Γ prop), hs = ps.map «theorem» → E (Γ.map kind) (ps.map (mean g)) (mean g p)) :
    Valid E g ⟨Γ, hs, «theorem» p⟩ := fun ps same =>
  ⟨fun _ found => theorem_injective found ▸ h ps same, fun l r found => (theorem_ne_equation p l r found).elim⟩

theorem Valid.of_equation {l r : T B Γ s}
    (h : ∀ ps : List (T B Γ prop), hs = ps.map «theorem» → Alike (mean g l) (mean g r)) :
    Valid E g ⟨Γ, hs, equation (js := judgments) l r⟩ := fun ps same =>
  ⟨fun p found => (theorem_ne_equation p l r found.symm).elim, fun l' r' found => by
    have sides := Option.some.inj (Sum.inr.inj ((parts_equation l r).symm.trans
      ((congrArg parts found).trans (parts_equation l' r'))))
    cases sides
    exact h ps same⟩

variable {ps : List (T B Γ prop)}

theorem Valid.proved {p : T B Γ prop} (h : Valid E g ⟨Γ, hs, «theorem» p⟩) (same : hs = ps.map «theorem») :
    E (Γ.map kind) (ps.map (mean g)) (mean g p) := (h ps same).1 p rfl

theorem Valid.alike {l r : T B Γ s} (h : Valid E g ⟨Γ, hs, equation (js := judgments) l r⟩)
    (same : hs = ps.map «theorem») : Alike (mean g l) (mean g r) := (h ps same).2 l r rfl

/-- **A simply typed logic has the equations and the inferences of the core**, for terms with symbols whose meanings use
the constructors of the page only. -/
theorem valid_closed (theory : Theory environment E) (pure : ∀ y, Pure (g y)) : Closed (Valid E g) where
  hypothesis {Ω hs j} mem := by
    intro ps same
    have same : hs = ps.map «theorem» := same
    obtain ⟨p, member, is⟩ := List.mem_map.mp (show j ∈ ps.map «theorem» from same ▸ mem)
    exact ⟨fun _ found => theorem_injective (is.trans found) ▸ theory.hypothesis (List.mem_map_of_mem member),
      fun l r found => (theorem_ne_equation p l r (is.trans found)).elim⟩
  beta hs _ _ t x := .of_equation fun _ _ => (by
    rw [mean_Ap, mean_Lam, mean_inst, Alike, expand_instantiate]
    exact HOL.BetaEtaSubstitution.beta (expand (mean g t)) (expand (mean g x)))
  eta hs a b f := .of_equation fun _ _ => (by
    have contracted : Alike (.lam (.app (HOL.weaken (mean g f)) (.var .vz))) (mean g f) :=
      (congrArg (fun m => BetaEtaConv (HOL.Term.lam (.app m (.var .vz))) (expand (mean g f)))
        (expand_weaken (a := .arr (kind a) (kind b)) (kind a) (mean g f))).mpr
          (HOL.EtaConversion.eta_betaEtaConv (expand (mean g f)))
    have same : mean g (Lam (Ap (weaken (S := Ops B) (t := a) f) (.var .zero))) =
        .lam (.app (HOL.weaken (mean g f)) (.var .vz)) := by
      rw [mean_Lam, mean_Ap, mean_weaken, mean_var]
      rfl
    exact (congrArg (Alike · (mean g f)) same).mpr contracted)
  proofLam hs p q h := .of_theorem fun ps same => by
    rw [mean_Imp]
    exact theory.proofLam (pure_mean pure p) (h.proved (ps := p :: ps) (congrArg (_ :: ·) same))
  proofApp hs p q h k := .of_theorem fun ps same => by
    have implication := h.proved same
    rw [mean_Imp] at implication
    exact theory.proofApp implication (k.proved same)
  termLam {Ω} hs a p h := .of_theorem fun ps same => by
    have below := h.proved (ps := ps.map (weaken (S := Ops B) (t := a)))
      ((congrArg (below a) same).trans (weaken_theorems [a] ps))
    have hypotheses : (ps.map (weaken (S := Ops B) (t := a))).map (mean g) = (ps.map (mean g)).map HOL.weaken := by
      simp only [List.map_map]
      exact List.map_congr_left fun p _ => mean_weaken g a p
    rw [mean_All]
    exact theory.termLam ((congrArg (fun hs => E (kind a :: Ω.map kind) hs (mean g p)) hypotheses).mp below)
  termApp hs a p x h := .of_theorem fun ps same => by
    have all := h.proved same
    rw [mean_All] at all
    rw [mean_inst]
    exact theory.termApp (pure_mean pure x) all
  conversion hs p q h k := .of_theorem fun ps same =>
    theory.conversion (pure_mean pure q) (h.proved same) (k.alike same)

theorem alike_arguments (same : hs = ps.map «theorem») : ∀ {places : List (List (Srt d) × Srt d)}
    (xs ys : Args (Ops B) places Γ), (∀ q ∈ equations (js := judgments) hs xs ys, Valid E g q) →
      AlikeArgs (meanArgs g xs) (meanArgs g ys)
  | _, .nil, .nil, _ => .nil
  | _, .cons (bs := bs) _ xs, .cons _ ys, all =>
    .cons ((List.forall_mem_cons.mp all).1.alike ((congrArg (List.map _) same).trans (weaken_theorems bs ps)))
      (alike_arguments same xs ys (List.forall_mem_cons.mp all).2)

/-- **Convertibility has the inferences of equality.** -/
theorem valid_equality : Equality (js := judgments) (Valid E g) where
  refl _ _ _ := .of_equation fun _ _ => .refl _
  symm h := .of_equation fun _ same => (h.alike same).symm
  trans h k := .of_equation fun _ same => (h.alike same).trans (k.alike same)
  congr o xs ys all := .of_equation fun _ same => operate_alike g o (alike_arguments same xs ys all)

/-! ## The further lines -/

variable {C : GuardedPremises.Interpretation B} {names : List String}
  (S : ParametricSource.Environment (extension ks rs) (Parameter names)) (theory : Theory environment E)
  (pure : ∀ y, Pure (g y))
include theory pure

/-- A definition holds when its two sides, abstracted over the unknowns, have the same value. -/
theorem equational_valid {a : Parametric.Ty H (Parameter names)} (l r : T (ParametricSource.frame S) [] a)
    (same : ∀ (σ : Parameter names → Srt d) (Ω : List (Srt d)),
      Alike (mean g (closedSide B S σ Ω l)) (mean g (closedSide B S σ Ω r))) :
    (equational S l r).Holds B C (Valid E g) :=
  (equational_iff S (valid_closed theory pure) valid_equality l r).mpr fun σ Ω _ => .of_equation fun _ _ => same σ Ω

/-- An axiom holds when the logic contains it with a quantifier for each unknown. -/
theorem axiomatic_valid (p : T (ParametricSource.frame S) [] prop)
    (all : ∀ (σ : Parameter names → Srt d) (Ω : List (Srt d)) (hs : List (STerm environment (Ω.map kind) .prop)),
      E (Ω.map kind) hs (mean g (closedStatement B S σ Ω p))) : (axiomatic S p).Holds B C (Valid E g) :=
  (axiomatic_iff S (valid_closed theory pure) valid_equality p).mpr fun σ Ω _ => .of_theorem fun _ _ => all σ Ω _

/-- **What a theory of the page derives holds in every simply typed logic in which its further lines and inferences
hold.** -/
theorem sound {lines : List (Reading (extension ks rs))}
    (read : FamilyFormation.readings (extension ks rs) = .ok (inferences ++ lines))
    (holds : ∀ r ∈ lines, r.Holds B C (Valid E g)) {I : Instances Judged B} (further : I.Holds (Valid E g))
    {q : Query Judged B} (derived : DerivesWith (FamilyFormation.reconstructed (extension ks rs)) B C I q) :
    Valid E g q :=
  (derives_iff read I q).mp derived (Valid E g) (valid_closed theory pure) holds further
end

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
