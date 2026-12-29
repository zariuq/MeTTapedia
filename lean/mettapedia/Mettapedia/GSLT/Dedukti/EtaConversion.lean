module

public import Mettapedia.GSLT.Dedukti.TwoRoutes
public import Mettapedia.GSLT.Dedukti.FactsOfPatterns
public import Mettapedia.GSLT.Dedukti.Apartness

/-!
# An explicit function eta option for lambda-Pi modulo rewriting

An extensional comparison may contract a typed neutral function at a
matching domain. The contraction may expose a second redex one binder
further out. This file connects both operations to contextual beta-eta
conversion together with the declared rewrites.

The argument for a pointwise equality uses injectivity of the family
appearing in the constraint. In particular it cannot be applied to an
arbitrary family with a definition which ignores its argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.EtaConversion

open Mettapedia.GSLT.LanguageDef
open LF
open LFTyping (Ctx lift)
open LFContextualBetaEta (Context)
open Mettapedia.Logic.Relation (Confluent)

abbrev Compatible (θ : Theory) := Relation.EqvGen (fun a b =>
  Step θ a b ∨ LFContextualBetaEta.ContextualStep [] a b)

variable {θ : Theory} {Γ : Ctx} {A B D f g x y : Term}

theorem prior (eq : Conv θ x y) : Compatible θ x y := by
  induction eq with
  | rel _ _ step => exact .rel _ _ (.inl step)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk

theorem contextual (c : Context) (eq : Compatible θ x y) :
    Compatible θ (c.plug x) (c.plug y) := by
  induction eq with
  | rel _ _ step =>
    rcases step with beta | ext
    · exact .rel _ _ (.inl (beta.plug c))
    · exact .rel _ _ (.inr (ext.mapContext c))
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk

def applyFresh (f : Term) := Term.app (lift 1 0 f) (.var 0)

def expand (A f : Term) := Term.lam A (applyFresh f)

/-- A declaration or hypothesis may only be contracted as a
function if it has a product type. The type test can be carried
out by the intensional kernel or by a larger typing relation. -/
inductive Equality (types : Ctx → Term → Term → Prop) (θ : Theory) : Ctx → Term → Term → Prop where
  | usual {Γ : Ctx} {x y : Term} : Conv θ x y → Equality types θ Γ x y
  | sym {Γ : Ctx} {x y : Term} : Equality types θ Γ x y → Equality types θ Γ y x
  | trans {Γ : Ctx} {x y z : Term} : Equality types θ Γ x y → Equality types θ Γ y z → Equality types θ Γ x z
  | app {Γ : Ctx} {f g x y : Term} : Equality types θ Γ f g → Equality types θ Γ x y →
      Equality types θ Γ (.app f x) (.app g y)
  | lam {Γ : Ctx} {A D s t : Term} : Equality types θ Γ A D → Equality types θ (A :: Γ) s t →
      Equality types θ Γ (.lam A s) (.lam D t)
  | pi {Γ : Ctx} {A D B E : Term} : Equality types θ Γ A D → Equality types θ (A :: Γ) B E →
      Equality types θ Γ (.pi A B) (.pi D E)
  | eta {Γ : Ctx} {D B f : Term} : types Γ f (.pi D B) → Equality types θ Γ (expand D f) f

variable {types : Ctx → Term → Term → Prop}

theorem Equality.refl (x : Term) : Equality types θ Γ x x := .usual (.refl _)

theorem Equality.contextual (eq : Equality types θ Γ x y) : Compatible θ x y := by
  induction eq with
  | usual same => exact prior same
  | sym _ ih => exact .symm _ _ ih
  | trans _ _ ih jk => exact .trans _ _ _ ih jk
  | @app _ f g x y _ _ ih jk =>
    exact .trans _ _ _ (EtaConversion.contextual (.appFunction .hole x) ih)
      (EtaConversion.contextual (.appArgument g .hole) jk)
  | @lam _ A D s t _ _ ih jk =>
    exact .trans _ _ _ (EtaConversion.contextual (.lamBody A .hole) jk)
      (EtaConversion.contextual (.lamDomain .hole t) ih)
  | @pi _ A D b e _ _ ih jk =>
    exact .trans _ _ _ (EtaConversion.contextual (.piBody A .hole) jk)
      (EtaConversion.contextual (.piDomain .hole e) ih)
  | @eta _ D B f proof =>
    exact .rel _ _ (.inr (.inContext .hole (.eta (TwoRoutes.unbind_lift f 0))))

/-- The neutral forms admitted by the optional comparison.
Constants can be defined. Their types still have to be established. -/
inductive Spine : Term → Prop where
  | variable (i : Nat) : Spine (.var i)
  | name (c : String) : Spine (.con c)
  | applied {h : Term} (x : Term) : Spine h → Spine (.app h x)

/-- A nonempty sequence of contractions, from the inside out. -/
inductive Contract (types : Ctx → Term → Term → Prop) (θ : Theory) :
    Ctx → Term → Term → Prop where
  | direct {Γ : Ctx} {A D B f : Term} : Spine f → types Γ f (.pi D B) → Equality types θ Γ A D →
      Contract types θ Γ (expand A f) f
  | under {Γ : Ctx} {A s t f : Term} : Contract types θ (A :: Γ) s t → Contract types θ Γ (.lam A t) f →
      Contract types θ Γ (.lam A s) f

theorem Contract.sound (step : Contract types θ Γ x y) : Equality types θ Γ x y := by
  induction step with
  | direct _ typed domain =>
    exact .trans (.lam domain (.refl _)) (.eta typed)
  | under _ _ body next => exact .trans (.lam (.refl _) body) next

theorem Contract.result (step : Contract types θ Γ x y) :
    Spine y ∧ ∃ D B, types Γ y (.pi D B) ∧ ∃ A s, x = .lam A s ∧ Equality types θ Γ A D := by
  induction step with
  | direct spine typed domain => exact ⟨spine,_,_,typed,_,_,rfl,domain⟩
  | under _ _ _ next =>
    obtain ⟨spine,D,B,typed,A,s,eq,domain⟩ := next
    cases eq
    exact ⟨spine,D,B,typed,_,_,rfl,domain⟩

theorem meets_left (contract : Contract types θ Γ x f) (next : Equality types θ Γ f g) :
    Compatible θ x g := (contract.sound.trans next).contextual

theorem meets_right (contract : Contract types θ Γ x f) (next : Equality types θ Γ g f) :
    Compatible θ g x := (next.trans contract.sound.sym).contextual

/-- After applying the hypotheses of a pattern, the pointwise
premise is enough to compare the functions in the eta profile. -/
theorem pointwise (left : types Γ f (.pi A B)) (right : types Γ g (.pi A D))
    (same : ConvApplied θ 1 f g) : Equality types θ Γ f g :=
  .trans (.sym (.eta left)) (.trans (.lam (.refl _) (.usual same)) (.eta right))

theorem lifted_argument (left : types Γ f (.pi A B))
    (same : ConvApplied θ 1 f g) : Equality types θ Γ (expand A g) f :=
  .trans (.lam (.refl _) (.sym (.usual same))) (.eta left)

theorem before_eta (confluent : Confluent (Step θ)) (headed : θ.Headed)
    (neutral : Neutral θ f) : ¬ Conv θ (expand A f) f := by
  have mismatch : former (expand A f) ≠ former f := by
    cases neutral <;> simp [expand,former]
  exact (Apart.root (rootStable_lam headed _ _) (neutral.rootStable headed) mismatch).not_conv
    confluent headed

/-- The apparent function in this expression is the bound argument
itself. There is no independent head for a contraction to return. -/
theorem no_capture (A : Term) : ¬ Contract types θ Γ (.lam A (.app (.var 0) (.var 0))) f := by
  intro step
  generalize eq : Term.lam A (.app (.var 0) (.var 0)) = s at step
  cases step with
  | @direct _ _ _ _ f _ _ _ =>
    have wrong : Term.var 0 = lift 1 0 f := (Term.app.inj (Term.lam.inj eq).2).1
    have read := TwoRoutes.unbind_lift f 0
    rw [← wrong] at read
    cases read
  | under first _ =>
    have body := (Term.lam.inj eq).2
    rw [← body] at first
    cases first

theorem wrong_domain (bad : ∀ D B, types Γ f (.pi D B) → ¬ Equality types θ Γ A D) (s : Term) :
    ¬ Contract types θ Γ (.lam A s) f := by
  intro step
  obtain ⟨_,D,B,typed,_,_,eq,dom⟩ := step.result
  cases eq
  exact bad D B typed dom


/-- In a pattern of type T (Y x), a term of type T (X x) imposes a
constraint under the binder. For a neutral T we can cancel the
application. This argument never cancels a reducible family. -/
theorem constraint (confluent : Confluent (Step θ)) (headed : θ.Headed)
    {T P : Term} (rigid : Neutral θ T) (left : types Γ f (.pi A B))
    (same : Conv θ (.app T (applyFresh f)) (.app T (applyFresh (expand A g)))) :
    Equality types θ Γ (.app P (expand A g)) (.app P f) := by
  have observed : Conv θ (applyFresh f) (applyFresh (expand A g)) :=
    ((conv_app_iff confluent ((rigid.app _).rootStable headed)
      ((rigid.app _).rootStable headed)).mp same).2
  have point : Conv θ (applyFresh f) (applyFresh g) :=
    .trans _ _ _ observed (PatternFact.conv_applied θ A (applyFresh g))
  exact .app (.refl _) (lifted_argument left point)

/-- A type followed by a variable of endomorphism type. Under the
second binder the domain of the function lies one place further out. -/
def exampleContext : Ctx := [.pi (.var 0) (.var 1),.srt .type]

theorem exampleType :
    LambdaPiModulo Theory.empty exampleContext (.var 0) (.pi (.var 1) (.var 2)) :=
  .var rfl

theorem two_comparisons :
    let expanded := expand (.var 1) (.var 0)
    Contract (LambdaPiModulo Theory.empty) Theory.empty exampleContext expanded (.var 0) ∧
    Compatible Theory.empty expanded (.var 0) ∧ ¬ Conv Theory.empty expanded (.var 0) := by
  have step : Contract (LambdaPiModulo Theory.empty) Theory.empty exampleContext
      (expand (.var 1) (.var 0)) (.var 0) := .direct (.variable 0) exampleType (.refl _)
  exact ⟨step,step.sound.contextual,before_eta
    (confluent_of_orthogonal Theory.empty_orthogonal) Theory.empty_headed (.var 0)⟩

end Mettapedia.GSLT.Dedukti.EtaConversion
