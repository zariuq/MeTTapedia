module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeRelatorConversionDevelopmentComplete
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveBasedIdentity

/-!
# Eliminators at a neutral target are injective up to conversion

The identity eliminator and the list eliminator of the native signature, applied at a variable
target, are injective up to conversion in their other arguments. So an exact interpretation of either
must retain the submitted motive up to conversion, unless the conversion has η.

## Identity elimination

The native identity eliminator `J A x P d y q` computes only when its path `q` is a reflexivity
proof. At a variable path no root rule of the native rules applies to the spine, and neither does β:
the list and relator eliminators have other heads and arities, and the head of the spine is a
constant, not an abstraction.

* **One parallel step develops only the arguments** (`par_spine`), and so does a finite path of
  them (`parStar_spine`).
* **So convertible spines have convertible arguments** (`spine_injective`), by confluence of the
  native conversion (`NativeRelatorConversionParallel.conversion_join`): their common reduct is a
  spine whose arguments are common reducts of the arguments.
* **The generic eliminator determines its motive** (`genericTerm_injective`): the term
  `J A x P d y p` at the two variables of a based context, which is what an exact interpretation of
  identity elimination must return, determines the motive `P` up to conversion, and likewise the
  carrier, the point and the method.

Counterexample: at a reflexivity path the eliminator computes to its method, so the motive is not
determined there (`refl_forgets_motive`).

**The least interface for exact elimination.** A submission is a carrier, point, motive and method
(`Submission`); its exact output is the generic eliminator (`Submission.exact`). An interface is given
by the submissions it identifies, and supports exact elimination when identified submissions have
convertible outputs (`SupportsExact`).

* **An interface supports exact elimination if and only if it identifies only submissions that agree
  up to conversion** (`supportsExact_iff`, from `exact_conv_iff`). Retaining the submission up to
  conversion is therefore the least interface that works, the coarsest one in the order of
  identifications (`agree_supportsExact`).
* **The family interface does not work** (`family_not_supportsExact`). It keeps the applied motive
  family `P y p` instead of the motive `P`. A motive variable and its double η-expansion
  `λ y p. P y p` have the same family up to conversion (`eta_family_agree`, two β-steps) but are
  not convertible (`eta_not_agree`), since the native conversion has no η.

**With η the family suffices.** βη-conversion adds η for functions to the native conversion and
closes it under abstraction and application (`BetaEta`). A motive is βη-convertible to the
abstraction `λ y p. P y p` of its applied family (`motive_eta`), so family agreement implies
agreement (`FamilyAgreeEta.agree`), and the family interface supports exact elimination up to βη
(`family_supportsExact_eta`). The η-pair is identified there (`eta_pair_exact_eta`).

**In the η-long fragment the family suffices without η.** When both motives are submitted as
functions `λ y p. b` of the endpoint and the path (`Submission.EtaLong`), the family of each is its
body up to two β-steps (`motiveBody_lam_lam`), so family agreement gives agreement of the bodies and
hence of the motives, and the family interface supports exact elimination under the native
conversion (`etaLong_family_supportsExact`). The separating pair leaves the fragment: its motive
variable is not η-long (`etaFirst_not_etaLong`), while its η-expansion is (`etaSecond_etaLong`).
An elaborator that η-expands motives on submission (`Submission.expand`) keeps each family, by two
β-steps (`motiveBody_etaExpand`), and lands in the fragment, so it makes the family interface exact
under the native conversion (`expand_family_supportsExact`); the separating pair is a motive variable
and its own expansion (`etaSecond_eq_expand`).

| conversion | family-only interface | submission retained |
|---|---|---|
| native, β(ι) only | fails (`family_not_supportsExact`); works on η-long motives (`etaLong_family_supportsExact`) | works, and is the least interface (`supportsExact_iff`) |
| with η | works (`family_supportsExact_eta`) | works |

(`exactness_table`.)

## List elimination

The same holds for the list eliminator `List.eliminate A P z s xs` at a variable list: one parallel
step develops only the arguments (`par_listSpine`), convertible spines have convertible arguments
(`listSpine_injective`, `list_exact_conv_iff`), and the family interface, which keeps `P xs` instead
of `P`, fails without η (`list_family_not_supportsExact`, with the η-pair `P` and `λ xs. P xs`) and
works with it (`list_family_supportsExact_eta`).

## Relator elimination, and all three together

The relator eliminator `mapRel.eliminate A B R P z s xs ys e` at a variable evidence `e` is injective
in the same way (`par_relSpine`, `relSpine_injective`). At five and six arguments its spine has the
shape of a list-eliminator and an identity-eliminator redex; only the head constants tell them
apart (`relatorName_ne_list`, `relatorName_ne_identity`).

So **every eliminator of the native signature determines its motive at a variable target**, up to
conversion (`eliminators_determine_motives`). Without η, an exact interpretation of any of them must
retain the submitted motive: the family interface fails for each, on the η-pairs `P` and
`λ x̄. P x̄` (`every_family_interface_fails`; for the relator, `rel_family_not_supportsExact` with the
triple expansion). On η-long motives, the family interface of each is exact under the native
conversion (`every_etaLong_family_supportsExact`).

## One law for every arity

The family of a `k`-ary motive applies it to the `k` newest variables (`familyK`); the families of
identity, list and relator elimination are those of arities 2, 1 and 3 (`families_are_familyK`).
For every arity, the family of an η-long motive `λ x₁ … x_k. b` converts to `b` by `k` β-steps
(`familyK_lamK`, by induction from one binder), and without η no variable converts to a
positive-arity abstraction (`var_not_conv_lamK`, from `var_not_conv_lam`). Every η-pair computation
and separation above is an instance of these two facts.
-/

@[expose] public section

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeEliminatorSpines

open Presentation NativeIndexedFamilies NativeRelatorConversionCompletion NativeRelatorConversionParallel

variable {n : Nat}

theorem eliminateNames_ne : Intrinsic.identityEliminateName ≠ Intrinsic.eliminateName := by
  intro same
  change (`CumulativeTower.Id.eliminate : Lean.Name) = `CumulativeTower.List.eliminate at same
  injection same with prefixes _
  injection prefixes with _ strings
  exact absurd strings (by decide)

/-- The spine of the identity eliminator at four arguments develops argument-wise: no rule has
a redex of that depth, and the head is a constant. -/
private theorem par_four {a x p d t : Tower.Tm n}
    (step : Par (.app (.app (.app (.app (.const Intrinsic.identityEliminateName) a) x) p) d) t) :
    ∃ a' x' p' d', t = .app (.app (.app (.app (.const Intrinsic.identityEliminateName) a') x') p') d' ∧
      Par a a' ∧ Par x x' ∧ Par p p' ∧ Par d d' := by
  cases step with
  | app hf hd =>
      cases hf with
      | app hf hp =>
          cases hf with
          | app hf hx =>
              cases hf with
              | app hc ha =>
                  cases hc
                  exact ⟨_, _, _, _, rfl, ha, hx, hp, hd⟩

/-- At five arguments the spine has the shape of a list-eliminator redex; only the head constant
tells them apart. -/
private theorem par_five {a x p d y t : Tower.Tm n}
    (step : Par (.app (.app (.app (.app (.app (.const Intrinsic.identityEliminateName) a) x) p) d) y) t) :
    ∃ f' y', t = .app f' y' ∧
      Par (.app (.app (.app (.app (.const Intrinsic.identityEliminateName) a) x) p) d) f' ∧ Par y y' := by
  generalize hs : (Tm.app (.app (.app (.app (.app (.const Intrinsic.identityEliminateName) a) x) p) d) y :
    Tower.Tm n) = s at step
  cases step with
  | app hf hy =>
      injection hs with _ hfun harg
      subst hfun harg
      exact ⟨_, _, rfl, hf, hy⟩
  | listNil => simp [Intrinsic.eliminateApp, eliminateNames_ne] at hs
  | listCons => simp [Intrinsic.eliminateApp, eliminateNames_ne] at hs
  | identity => simp [Intrinsic.identityEliminateApp] at hs
  | relNil => simp [IntrinsicRelator.eliminateApp] at hs
  | relCons => simp [IntrinsicRelator.eliminateApp] at hs
  | _ => simp at hs

/-- **One parallel step of a spine at a variable path develops only its arguments.** -/
theorem par_spine {a x p d y t : Tower.Tm n} {i : Fin n}
    (step : Par (Intrinsic.identityEliminateApp a x p d y (.var i)) t) :
    ∃ a' x' p' d' y', t = Intrinsic.identityEliminateApp a' x' p' d' y' (.var i) ∧
      Par a a' ∧ Par x x' ∧ Par p p' ∧ Par d d' ∧ Par y y' := by
  unfold Intrinsic.identityEliminateApp at step
  cases step with
  | app hf hv =>
      cases hv
      obtain ⟨f', y', rfl, hf, hy⟩ := par_five hf
      obtain ⟨a', x', p', d', rfl, ha, hx, hp, hd⟩ := par_four hf
      exact ⟨a', x', p', d', y', rfl, ha, hx, hp, hd, hy⟩

/-- **A finite parallel path from such a spine develops only its arguments.** -/
theorem parStar_spine {a x p d y t : Tower.Tm n} {i : Fin n}
    (steps : ParStar (Intrinsic.identityEliminateApp a x p d y (.var i)) t) :
    ∃ a' x' p' d' y', t = Intrinsic.identityEliminateApp a' x' p' d' y' (.var i) ∧
      ParStar a a' ∧ ParStar x x' ∧ ParStar p p' ∧ ParStar d d' ∧ ParStar y y' := by
  induction steps with
  | refl => exact ⟨a, x, p, d, y, rfl, .refl, .refl, .refl, .refl, .refl⟩
  | tail _ step ih =>
      obtain ⟨a', x', p', d', y', rfl, ha, hx, hp, hd, hy⟩ := ih
      obtain ⟨a'', x'', p'', d'', y'', rfl, ha', hx', hp', hd', hy'⟩ := par_spine step
      exact ⟨a'', x'', p'', d'', y'', rfl, ha.tail ha', hx.tail hx', hp.tail hp', hd.tail hd',
        hy.tail hy'⟩

private theorem joined {left right common : Tower.Tm n} (fromLeft : ParStar left common)
    (fromRight : ParStar right common) : AuthoredConv left right :=
  .trans _ _ _ (ParStar.sound fromLeft) (.symm _ _ (ParStar.sound fromRight))

/-- **Convertible spines at the same variable path have convertible arguments.** -/
theorem spine_injective {a x p d y a₂ x₂ p₂ d₂ y₂ : Tower.Tm n} {i : Fin n}
    (conversion : AuthoredConv (Intrinsic.identityEliminateApp a x p d y (.var i))
      (Intrinsic.identityEliminateApp a₂ x₂ p₂ d₂ y₂ (.var i))) :
    AuthoredConv a a₂ ∧ AuthoredConv x x₂ ∧ AuthoredConv p p₂ ∧ AuthoredConv d d₂ ∧
      AuthoredConv y y₂ := by
  obtain ⟨common, fromLeft, fromRight⟩ := conversion_join conversion
  obtain ⟨a', x', p', d', y', rfl, ha, hx, hp, hd, hy⟩ := parStar_spine fromLeft
  obtain ⟨a'', x'', p'', d'', y'', same, ha₂, hx₂, hp₂, hd₂, hy₂⟩ := parStar_spine fromRight
  simp only [Intrinsic.identityEliminateApp, Tm.app.injEq] at same
  obtain ⟨⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, _⟩ := same
  exact ⟨joined ha ha₂, joined hx hx₂, joined hp hp₂, joined hd hd₂, joined hy hy₂⟩

/-- **The generic eliminator determines its carrier, point, motive and method up to conversion.**
This is the term an exact interpretation of identity elimination returns at the generic endpoint and
path of a based context. -/
theorem genericTerm_injective {type left motive method type₂ left₂ motive₂ method₂ : Tower.Tm n}
    (conversion : AuthoredConv (FormationSensitiveBasedIdentity.genericTerm type left motive method)
      (FormationSensitiveBasedIdentity.genericTerm type₂ left₂ motive₂ method₂)) :
    AuthoredConv (FormationSensitiveBasedIdentity.doubleWeaken type)
        (FormationSensitiveBasedIdentity.doubleWeaken type₂) ∧
      AuthoredConv (FormationSensitiveBasedIdentity.doubleWeaken left)
        (FormationSensitiveBasedIdentity.doubleWeaken left₂) ∧
      AuthoredConv (FormationSensitiveBasedIdentity.doubleWeaken motive)
        (FormationSensitiveBasedIdentity.doubleWeaken motive₂) ∧
      AuthoredConv (FormationSensitiveBasedIdentity.doubleWeaken method)
        (FormationSensitiveBasedIdentity.doubleWeaken method₂) := by
  obtain ⟨ha, hx, hp, hd, _⟩ := spine_injective conversion
  exact ⟨ha, hx, hp, hd⟩

/-- **Counterexample: at a reflexivity path the motive is forgotten.** The eliminator converts to its
method whatever the motive, provided the endpoint and the reflexivity point convert to the point. -/
theorem refl_forgets_motive {a x p p₂ d : Tower.Tm n} :
    AuthoredConv (Intrinsic.identityEliminateApp a x p d x (.refl x))
      (Intrinsic.identityEliminateApp a x p₂ d x (.refl x)) :=
  .trans _ _ _ (Par.sound (.identity (.refl _) (.refl _) (par_refl a) (par_refl x) (par_refl p)
      (par_refl d) (par_refl x) (par_refl x)))
    (.symm _ _ (Par.sound (.identity (.refl _) (.refl _) (par_refl a) (par_refl x) (par_refl p₂)
      (par_refl d) (par_refl x) (par_refl x))))

/-! ## The least interface for exact elimination -/

open FormationSensitiveBasedIdentity (doubleWeaken motiveBody genericTerm)

/-- **A submission to the identity eliminator**: carrier, point, motive and method. -/
structure Submission (n : Nat) where
  type : Tower.Tm n
  left : Tower.Tm n
  motive : Tower.Tm n
  method : Tower.Tm n

/-- The exact output: the eliminator at the generic endpoint and path of the based context. -/
def Submission.exact (s : Submission n) : Tower.Tm (n + 2) :=
  genericTerm s.type s.left s.motive s.method

/-- **Agreement up to conversion**, read in the based context. -/
def Submission.Agree (s t : Submission n) : Prop :=
  AuthoredConv (doubleWeaken s.type) (doubleWeaken t.type) ∧
    AuthoredConv (doubleWeaken s.left) (doubleWeaken t.left) ∧
    AuthoredConv (doubleWeaken s.motive) (doubleWeaken t.motive) ∧
    AuthoredConv (doubleWeaken s.method) (doubleWeaken t.method)

/-- **Exact outputs are convertible exactly when the submissions agree up to conversion.** -/
theorem exact_conv_iff (s t : Submission n) : AuthoredConv s.exact t.exact ↔ s.Agree t := by
  constructor
  · exact genericTerm_injective
  · rintro ⟨ha, hx, hp, hd⟩
    exact Conv.congApp (Conv.congApp (Conv.congApp (Conv.congApp (Conv.congApp
      (Conv.congApp (.refl _) ha) hx) hp) hd) (.refl _)) (.refl _)

/-- **An interface supports exact elimination** when the submissions it identifies have
convertible exact outputs. An interface is given by the submissions it identifies. -/
def SupportsExact (identifies : Submission n → Submission n → Prop) : Prop :=
  ∀ s t, identifies s t → AuthoredConv s.exact t.exact

/-- **The least interface.** An interface supports exact elimination if and only if it identifies
only submissions that agree up to conversion. Retaining the submission up to conversion is
therefore necessary and sufficient. -/
theorem supportsExact_iff (identifies : Submission n → Submission n → Prop) :
    SupportsExact identifies ↔ ∀ s t, identifies s t → s.Agree t :=
  ⟨fun supports s t same => (exact_conv_iff s t).mp (supports s t same),
    fun agree s t same => (exact_conv_iff s t).mpr (agree s t same)⟩

/-- **The family interface** identifies submissions whose carrier, point and method agree and
whose applied motive families agree, up to conversion. -/
def FamilyAgree (s t : Submission n) : Prop :=
  AuthoredConv (doubleWeaken s.type) (doubleWeaken t.type) ∧
    AuthoredConv (doubleWeaken s.left) (doubleWeaken t.left) ∧
    AuthoredConv (motiveBody s.motive) (motiveBody t.motive) ∧
    AuthoredConv (doubleWeaken s.method) (doubleWeaken t.method)

/-- Agreement implies agreement of families. -/
theorem Submission.Agree.family {s t : Submission n} (agree : s.Agree t) : FamilyAgree s t :=
  ⟨agree.1, agree.2.1, Conv.congApp (Conv.congApp agree.2.2.1 (.refl _)) (.refl _), agree.2.2.2⟩

/-- A motive variable. -/
def etaFirst : Submission 4 := ⟨.var 3, .var 2, .var 1, .var 0⟩

/-- The same submission with the motive replaced by its double η-expansion `λ y p. P y p`. -/
def etaSecond : Submission 4 := ⟨.var 3, .var 2, .lam (.lam (motiveBody (.var 1))), .var 0⟩

private theorem parStar_var {i : Fin n} {t : Tower.Tm n} (steps : ParStar (.var i) t) : t = .var i := by
  induction steps with
  | refl => rfl
  | tail _ step ih =>
      subst ih
      cases step
      rfl

private theorem parStar_lam {body : Tower.Tm (n + 1)} {t : Tower.Tm n}
    (steps : ParStar (.lam body) t) : ∃ body', t = .lam body' := by
  induction steps with
  | refl => exact ⟨body, rfl⟩
  | tail _ step ih =>
      obtain ⟨body', rfl⟩ := ih
      cases step
      exact ⟨_, rfl⟩

/-! ### One law for every arity -/

/-- Opening one binder at the fresh variable, after weakening below it, is the identity. -/
private theorem open_fresh_one (b : Tower.Tm (n + 1)) :
    inst0 (.var 0) (rename (liftRen wk) b) = b := by
  unfold inst0
  rw [subst_rename]
  refine (subst_ext (fun k => ?_) b).trans (subst_ids b)
  exact Fin.cases rfl (fun _ => rfl) k

/-- **The family of a `k`-ary motive**: the motive applied to the `k` newest variables, the
outermost first. -/
def familyK : (k : Nat) → Tower.Tm n → Tower.Tm (n + k)
  | 0, motive => motive
  | k + 1, motive => .app (rename wk (familyK k motive)) (.var 0)

/-- **The `k`-fold abstraction** of a body. -/
def lamK : (k : Nat) → Tower.Tm (n + k) → Tower.Tm n
  | 0, body => body
  | k + 1, body => lamK k (.lam body)

/-- **The family of an η-long `k`-ary motive is its body**, for every arity, by `k` β-steps. -/
theorem familyK_lamK : (k : Nat) → (b : Tower.Tm (n + k)) → AuthoredConv (familyK k (lamK k b)) b
  | 0, _ => .refl _
  | k + 1, b => by
      have applied : AuthoredConv (familyK (k + 1) (lamK (k + 1) b))
          (.app (rename wk (.lam b)) (.var 0)) :=
        Conv.congApp (Conv.renameTerms wk (familyK_lamK k (.lam b))) (.refl _)
      have step : Par (.app (rename wk (.lam b)) (.var 0) : Tower.Tm (n + (k + 1)))
          (inst0 (.var 0) (rename (liftRen wk) b)) :=
        .betaPi (par_refl _) (par_refl _)
      rw [open_fresh_one] at step
      exact .trans _ _ _ applied (Par.sound step)

/-- A positive-arity abstraction is an abstraction. -/
theorem lamK_succ : (k : Nat) → (b : Tower.Tm (n + (k + 1))) → ∃ c, lamK (k + 1) b = .lam c
  | 0, b => ⟨b, rfl⟩
  | k + 1, b => lamK_succ k (.lam b)

/-- **Without η, a variable is not convertible to an abstraction.** -/
theorem var_not_conv_lam (i : Fin n) (c : Tower.Tm (n + 1)) : ¬ AuthoredConv (.var i) (.lam c) := by
  intro conversion
  obtain ⟨common, fromVar, fromLam⟩ := conversion_join conversion
  have isVar := parStar_var fromVar
  obtain ⟨_, isLam⟩ := parStar_lam fromLam
  rw [isVar] at isLam
  cases isLam

/-- **Without η, no variable is convertible to a positive-arity abstraction.** -/
theorem var_not_conv_lamK (k : Nat) (i : Fin n) (b : Tower.Tm (n + (k + 1))) :
    ¬ AuthoredConv (.var i) (lamK (k + 1) b) := by
  obtain ⟨c, hc⟩ := lamK_succ k b
  rw [hc]
  exact var_not_conv_lam i c

/-- **The η-pair has the same family**: the applied expansion β-reduces to the applied motive. -/
theorem eta_family_agree : FamilyAgree etaFirst etaSecond := by
  refine ⟨.refl _, .refl _, ?_, .refl _⟩
  show AuthoredConv (familyK 2 (.var 1 : Tower.Tm 4)) (familyK 2 (lamK 2 (familyK 2 (.var 1 : Tower.Tm 4))))
  exact .symm _ _ (familyK_lamK 2 _)

/-- **The η-pair does not agree**: a variable is not convertible to an abstraction. -/
theorem eta_not_agree : ¬ etaFirst.Agree etaSecond := by
  rintro ⟨_, _, motives, _⟩
  exact var_not_conv_lam _ _ motives

/-! ### The η-long fragment -/

/-- **The family of an η-long motive is its body.** -/
theorem motiveBody_lam_lam (b : Tower.Tm (n + 2)) : AuthoredConv (motiveBody (.lam (.lam b))) b :=
  familyK_lamK 2 b

/-- **η-long submissions**: the motive is a function of the endpoint and the path. -/
def Submission.EtaLong (s : Submission n) : Prop := ∃ body, s.motive = .lam (.lam body)

/-- **In the η-long fragment, the family interface supports exact elimination without η**: two
η-long submissions with agreeing families agree, so their exact outputs are convertible. -/
theorem etaLong_family_supportsExact {s t : Submission n} (long : s.EtaLong) (long' : t.EtaLong)
    (agree : FamilyAgree s t) : AuthoredConv s.exact t.exact := by
  obtain ⟨b, hb⟩ := long
  obtain ⟨b', hb'⟩ := long'
  obtain ⟨ha, hx, hp, hd⟩ := agree
  refine (exact_conv_iff s t).mpr ⟨ha, hx, ?_, hd⟩
  rw [hb, hb'] at hp ⊢
  have bodies : AuthoredConv b b' :=
    .trans _ _ _ (.symm _ _ (motiveBody_lam_lam b)) (.trans _ _ _ hp (motiveBody_lam_lam b'))
  exact Conv.renameTerms wk (Conv.renameTerms wk (Conv.congLam (Conv.congLam bodies)))

/-- The η-expanded motive of the separating pair is η-long. -/
theorem etaSecond_etaLong : etaSecond.EtaLong := ⟨_, rfl⟩

/-- The motive variable of the separating pair is not. -/
theorem etaFirst_not_etaLong : ¬ etaFirst.EtaLong := by
  rintro ⟨_, h⟩
  cases h

/-- **η-expansion of a motive**: `λ y p. P y p`, the abstraction of its family. -/
def etaExpand (motive : Tower.Tm n) : Tower.Tm n := .lam (.lam (motiveBody motive))

/-- The submission with its motive η-expanded. -/
def Submission.expand (s : Submission n) : Submission n := { s with motive := etaExpand s.motive }

/-- **η-expansion keeps the family**, by two β-steps. -/
theorem motiveBody_etaExpand (motive : Tower.Tm n) :
    AuthoredConv (motiveBody (etaExpand motive)) (motiveBody motive) :=
  motiveBody_lam_lam _

theorem Submission.expand_etaLong (s : Submission n) : s.expand.EtaLong := ⟨_, rfl⟩

/-- The separating pair is a motive variable and its expansion. -/
theorem etaSecond_eq_expand : etaSecond = etaFirst.expand := rfl

/-- **An elaborator that η-expands motives makes the family interface exact without η**: when two
submissions have agreeing families, their expansions have convertible exact outputs. -/
theorem expand_family_supportsExact {s t : Submission n} (agree : FamilyAgree s t) :
    AuthoredConv s.expand.exact t.expand.exact := by
  obtain ⟨ha, hx, hp, hd⟩ := agree
  refine etaLong_family_supportsExact s.expand_etaLong t.expand_etaLong ⟨ha, hx, ?_, hd⟩
  exact .trans _ _ _ (motiveBody_etaExpand _)
    (.trans _ _ _ hp (.symm _ _ (motiveBody_etaExpand _)))

/-- **The family interface does not support exact elimination**: it identifies a motive with its
double η-expansion, whose exact outputs are not convertible, because the native conversion has no
η. -/
theorem family_not_supportsExact : ¬ SupportsExact (FamilyAgree (n := 4)) := fun supports =>
  eta_not_agree ((supportsExact_iff _).mp supports _ _ eta_family_agree)

/-- **Retaining the submission up to conversion supports exact elimination.** -/
theorem agree_supportsExact : SupportsExact (Submission.Agree (n := n)) :=
  (supportsExact_iff _).mpr fun _ _ agree => agree

/-! ## With η, the family suffices -/

/-- **βη-conversion**: the native conversion together with η for functions, closed under
abstraction, application, symmetry and transitivity. -/
inductive BetaEta : {n : Nat} → Tower.Tm n → Tower.Tm n → Prop
  | conv {n : Nat} {a b : Tower.Tm n} : AuthoredConv a b → BetaEta a b
  | eta {n : Nat} (f : Tower.Tm n) : BetaEta f (.lam (.app (rename wk f) (.var 0)))
  | lam {n : Nat} {body body' : Tower.Tm (n + 1)} : BetaEta body body' → BetaEta (.lam body) (.lam body')
  | app {n : Nat} {f f' a a' : Tower.Tm n} : BetaEta f f' → BetaEta a a' → BetaEta (.app f a) (.app f' a')
  | symm {n : Nat} {a b : Tower.Tm n} : BetaEta a b → BetaEta b a
  | trans {n : Nat} {a b c : Tower.Tm n} : BetaEta a b → BetaEta b c → BetaEta a c

theorem BetaEta.refl (a : Tower.Tm n) : BetaEta a a := .conv (.refl _)

private theorem rename_lift_wk {n m : Nat} (ρ : Ren n m) (t : Tower.Tm n) :
    rename (liftRen ρ) (rename wk t) = rename wk (rename ρ t) := by
  simp only [rename_comp]
  rfl

/-- **βη-conversion is closed under renaming.** -/
theorem BetaEta.rename {n m : Nat} (ρ : Ren n m) {a b : Tower.Tm n} (h : BetaEta a b) :
    BetaEta (Presentation.rename ρ a) (Presentation.rename ρ b) := by
  induction h generalizing m with
  | conv c => exact .conv (Conv.renameTerms ρ c)
  | eta f =>
      have same : (Presentation.rename ρ (.lam (.app (Presentation.rename wk f) (.var 0))) : Tower.Tm m) =
          .lam (.app (Presentation.rename wk (Presentation.rename ρ f)) (.var 0)) := by
        change Tm.lam (.app (Presentation.rename (liftRen ρ) (Presentation.rename wk f)) (.var 0)) = _
        rw [rename_lift_wk]
      rw [same]
      exact .eta _
  | lam _ ih => exact .lam (ih (liftRen ρ))
  | app _ _ ihf iha => exact .app (ihf ρ) (iha ρ)
  | symm _ ih => exact .symm (ih ρ)
  | trans _ _ first second => exact .trans (first ρ) (second ρ)

/-- **η twice**: a motive is βη-convertible to the abstraction `λ y p. P y p` of its applied
family. -/
theorem motive_eta (P : Tower.Tm n) : BetaEta P (.lam (.lam (motiveBody P))) :=
  .trans (.eta P) (.lam (.eta (.app (Presentation.rename wk P) (.var 0))))

/-- Agreement up to βη-conversion. -/
def Submission.AgreeEta (s t : Submission n) : Prop :=
  BetaEta (doubleWeaken s.type) (doubleWeaken t.type) ∧ BetaEta (doubleWeaken s.left) (doubleWeaken t.left) ∧
    BetaEta (doubleWeaken s.motive) (doubleWeaken t.motive) ∧
    BetaEta (doubleWeaken s.method) (doubleWeaken t.method)

/-- The family interface up to βη-conversion. -/
def FamilyAgreeEta (s t : Submission n) : Prop :=
  BetaEta (doubleWeaken s.type) (doubleWeaken t.type) ∧ BetaEta (doubleWeaken s.left) (doubleWeaken t.left) ∧
    BetaEta (motiveBody s.motive) (motiveBody t.motive) ∧
    BetaEta (doubleWeaken s.method) (doubleWeaken t.method)

/-- **With η the family determines the motive.** -/
theorem FamilyAgreeEta.agree {s t : Submission n} (h : FamilyAgreeEta s t) : s.AgreeEta t := by
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  have motives : BetaEta s.motive t.motive :=
    .trans (motive_eta s.motive) (.trans (.lam (.lam h.2.2.1)) (.symm (motive_eta t.motive)))
  exact (motives.rename wk).rename wk

/-- **With η the family interface supports exact elimination**, up to βη-conversion. -/
theorem family_supportsExact_eta (s t : Submission n) (h : FamilyAgreeEta s t) :
    BetaEta s.exact t.exact := by
  obtain ⟨ha, hx, hp, hd⟩ := h.agree
  exact .app (.app (.app (.app (.app (.app (.refl _) ha) hx) hp) hd) (.refl _)) (.refl _)

/-- The η-pair, whose exact outputs are not convertible natively, is identified under βη. -/
theorem eta_pair_exact_eta : BetaEta etaFirst.exact etaSecond.exact :=
  family_supportsExact_eta _ _ ⟨.refl _, .refl _, .conv eta_family_agree.2.2.1, .refl _⟩

/-- **What exact identity elimination needs, by conversion and interface.** Without η the family
interface fails, and retaining the submission up to conversion works and is the least interface;
with η the family interface works. -/
theorem exactness_table :
    ¬ SupportsExact (FamilyAgree (n := 4)) ∧ SupportsExact (Submission.Agree (n := 4)) ∧
      (∀ s t : Submission 4, FamilyAgreeEta s t → BetaEta s.exact t.exact) :=
  ⟨family_not_supportsExact, agree_supportsExact, family_supportsExact_eta⟩

/-! ## The same for list elimination -/

private theorem par_list_four {a p z s t : Tower.Tm n}
    (step : Par (.app (.app (.app (.app (.const Intrinsic.eliminateName) a) p) z) s) t) :
    ∃ a' p' z' s', t = .app (.app (.app (.app (.const Intrinsic.eliminateName) a') p') z') s' ∧
      Par a a' ∧ Par p p' ∧ Par z z' ∧ Par s s' := by
  cases step with
  | app hf hs =>
      cases hf with
      | app hf hz =>
          cases hf with
          | app hf hp =>
              cases hf with
              | app hc ha =>
                  cases hc
                  exact ⟨_, _, _, _, rfl, ha, hp, hz, hs⟩

/-- **One parallel step of a list-eliminator spine at a variable list develops only its
arguments.** -/
theorem par_listSpine {a p z s t : Tower.Tm n} {i : Fin n}
    (step : Par (Intrinsic.eliminateApp a p z s (.var i)) t) :
    ∃ a' p' z' s', t = Intrinsic.eliminateApp a' p' z' s' (.var i) ∧
      Par a a' ∧ Par p p' ∧ Par z z' ∧ Par s s' := by
  unfold Intrinsic.eliminateApp at step
  cases step with
  | app hf hv =>
      cases hv
      obtain ⟨a', p', z', s', rfl, ha, hp, hz, hs⟩ := par_list_four hf
      exact ⟨a', p', z', s', rfl, ha, hp, hz, hs⟩

theorem parStar_listSpine {a p z s t : Tower.Tm n} {i : Fin n}
    (steps : ParStar (Intrinsic.eliminateApp a p z s (.var i)) t) :
    ∃ a' p' z' s', t = Intrinsic.eliminateApp a' p' z' s' (.var i) ∧
      ParStar a a' ∧ ParStar p p' ∧ ParStar z z' ∧ ParStar s s' := by
  induction steps with
  | refl => exact ⟨a, p, z, s, rfl, .refl, .refl, .refl, .refl⟩
  | tail _ step ih =>
      obtain ⟨a', p', z', s', rfl, ha, hp, hz, hs⟩ := ih
      obtain ⟨a'', p'', z'', s'', rfl, ha', hp', hz', hs'⟩ := par_listSpine step
      exact ⟨a'', p'', z'', s'', rfl, ha.tail ha', hp.tail hp', hz.tail hz', hs.tail hs'⟩

/-- **Convertible list-eliminator spines at the same variable list have convertible arguments.** -/
theorem listSpine_injective {a p z s a₂ p₂ z₂ s₂ : Tower.Tm n} {i : Fin n}
    (conversion : AuthoredConv (Intrinsic.eliminateApp a p z s (.var i))
      (Intrinsic.eliminateApp a₂ p₂ z₂ s₂ (.var i))) :
    AuthoredConv a a₂ ∧ AuthoredConv p p₂ ∧ AuthoredConv z z₂ ∧ AuthoredConv s s₂ := by
  obtain ⟨common, fromLeft, fromRight⟩ := conversion_join conversion
  obtain ⟨a', p', z', s', rfl, ha, hp, hz, hs⟩ := parStar_listSpine fromLeft
  obtain ⟨a'', p'', z'', s'', same, ha₂, hp₂, hz₂, hs₂⟩ := parStar_listSpine fromRight
  simp only [Intrinsic.eliminateApp, Tm.app.injEq] at same
  obtain ⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, rfl⟩, _⟩ := same
  exact ⟨joined ha ha₂, joined hp hp₂, joined hz hz₂, joined hs hs₂⟩

/-- A submission to the list eliminator: element type, motive, nil case and cons case. -/
structure ListSubmission (n : Nat) where
  element : Tower.Tm n
  motive : Tower.Tm n
  nilCase : Tower.Tm n
  consCase : Tower.Tm n

/-- The exact output: the eliminator at the generic list. -/
def ListSubmission.exact (s : ListSubmission n) : Tower.Tm (n + 1) :=
  Intrinsic.eliminateApp (Presentation.rename wk s.element) (Presentation.rename wk s.motive)
    (Presentation.rename wk s.nilCase) (Presentation.rename wk s.consCase) (.var 0)

/-- The family of a list motive: the motive applied to the generic list. -/
def listFamily (motive : Tower.Tm n) : Tower.Tm (n + 1) :=
  .app (Presentation.rename wk motive) (.var 0)

/-- **Agreement up to conversion**, read under the generic list. -/
def ListSubmission.Agree (s t : ListSubmission n) : Prop :=
  AuthoredConv (Presentation.rename wk s.element) (Presentation.rename wk t.element) ∧
    AuthoredConv (Presentation.rename wk s.motive) (Presentation.rename wk t.motive) ∧
    AuthoredConv (Presentation.rename wk s.nilCase) (Presentation.rename wk t.nilCase) ∧
    AuthoredConv (Presentation.rename wk s.consCase) (Presentation.rename wk t.consCase)

/-- The family interface for list elimination. -/
def ListFamilyAgree (s t : ListSubmission n) : Prop :=
  AuthoredConv (Presentation.rename wk s.element) (Presentation.rename wk t.element) ∧
    AuthoredConv (listFamily s.motive) (listFamily t.motive) ∧
    AuthoredConv (Presentation.rename wk s.nilCase) (Presentation.rename wk t.nilCase) ∧
    AuthoredConv (Presentation.rename wk s.consCase) (Presentation.rename wk t.consCase)

/-- **Exact list outputs are convertible exactly when the submissions agree up to conversion.** -/
theorem list_exact_conv_iff (s t : ListSubmission n) : AuthoredConv s.exact t.exact ↔ s.Agree t := by
  constructor
  · exact listSpine_injective
  · rintro ⟨ha, hp, hz, hs⟩
    exact Conv.congApp (Conv.congApp (Conv.congApp (Conv.congApp (Conv.congApp (.refl _) ha) hp) hz)
      hs) (.refl _)

/-- A list motive variable. -/
def listFirst : ListSubmission 4 := ⟨.var 3, .var 2, .var 1, .var 0⟩

/-- The same submission with the motive replaced by its η-expansion `λ xs. P xs`. -/
def listSecond : ListSubmission 4 := ⟨.var 3, .lam (.app (.var 3) (.var 0)), .var 1, .var 0⟩

theorem list_eta_family_agree : ListFamilyAgree listFirst listSecond :=
  ⟨.refl _, .symm _ _ (familyK_lamK 1 _), .refl _, .refl _⟩

theorem list_eta_not_agree : ¬ listFirst.Agree listSecond := by
  rintro ⟨_, motives, _, _⟩
  exact var_not_conv_lam _ _ motives

/-- **Without η, the family interface fails for list elimination too.** -/
theorem list_family_not_supportsExact :
    ¬ ∀ s t : ListSubmission 4, ListFamilyAgree s t → AuthoredConv s.exact t.exact := fun supports =>
  list_eta_not_agree ((list_exact_conv_iff _ _).mp (supports _ _ list_eta_family_agree))

/-- **With η, the family determines a list motive, and the family interface works.** -/
theorem list_family_supportsExact_eta (s t : ListSubmission n)
    (element : BetaEta (Presentation.rename wk s.element) (Presentation.rename wk t.element))
    (family : BetaEta (listFamily s.motive) (listFamily t.motive))
    (nilCase : BetaEta (Presentation.rename wk s.nilCase) (Presentation.rename wk t.nilCase))
    (consCase : BetaEta (Presentation.rename wk s.consCase) (Presentation.rename wk t.consCase)) :
    BetaEta s.exact t.exact := by
  have motives : BetaEta s.motive t.motive :=
    .trans (.eta s.motive) (.trans (.lam family) (.symm (.eta t.motive)))
  exact .app (.app (.app (.app (.app (.refl _) element) (motives.rename wk)) nilCase) consCase) (.refl _)

/-! ## The same for the relator eliminator -/

theorem relatorName_ne_list : IntrinsicRelator.eliminateName ≠ Intrinsic.eliminateName := by
  intro same
  change (`CumulativeTower.List.mapRel.eliminate : Lean.Name) = `CumulativeTower.List.eliminate at same
  injection same with prefixes _
  injection prefixes with _ strings
  exact absurd strings (by decide)

theorem relatorName_ne_identity : IntrinsicRelator.eliminateName ≠ Intrinsic.identityEliminateName := by
  intro same
  change (`CumulativeTower.List.mapRel.eliminate : Lean.Name) = `CumulativeTower.Id.eliminate at same
  injection same with prefixes _
  injection prefixes with _ strings
  exact absurd strings (by decide)

private theorem par_rel_four {a b r q t : Tower.Tm n}
    (step : Par (.app (.app (.app (.app (.const IntrinsicRelator.eliminateName) a) b) r) q) t) :
    ∃ a' b' r' q', t = .app (.app (.app (.app (.const IntrinsicRelator.eliminateName) a') b') r') q' ∧
      Par a a' ∧ Par b b' ∧ Par r r' ∧ Par q q' := by
  cases step with
  | app hf hq =>
      cases hf with
      | app hf hr =>
          cases hf with
          | app hf hb =>
              cases hf with
              | app hc ha =>
                  cases hc
                  exact ⟨_, _, _, _, rfl, ha, hb, hr, hq⟩

/-- At five arguments the relator spine has the shape of a list-eliminator redex. -/
private theorem par_rel_five {a b r q z t : Tower.Tm n}
    (step : Par (.app (.app (.app (.app (.app (.const IntrinsicRelator.eliminateName) a) b) r) q) z) t) :
    ∃ f' z', t = .app f' z' ∧
      Par (.app (.app (.app (.app (.const IntrinsicRelator.eliminateName) a) b) r) q) f' ∧ Par z z' := by
  generalize hs : (Tm.app (.app (.app (.app (.app (.const IntrinsicRelator.eliminateName) a) b) r) q) z :
    Tower.Tm n) = s at step
  cases step with
  | app hf hz =>
      injection hs with _ hfun harg
      subst hfun harg
      exact ⟨_, _, rfl, hf, hz⟩
  | listNil => simp [Intrinsic.eliminateApp, relatorName_ne_list] at hs
  | listCons => simp [Intrinsic.eliminateApp, relatorName_ne_list] at hs
  | identity => simp [Intrinsic.identityEliminateApp] at hs
  | relNil => simp [IntrinsicRelator.eliminateApp] at hs
  | relCons => simp [IntrinsicRelator.eliminateApp] at hs
  | _ => simp at hs

/-- At six arguments the relator spine has the shape of an identity-eliminator redex. -/
private theorem par_rel_six {a b r q z c t : Tower.Tm n}
    (step : Par (.app (.app (.app (.app (.app (.app (.const IntrinsicRelator.eliminateName) a) b) r) q) z) c) t) :
    ∃ f' c', t = .app f' c' ∧
      Par (.app (.app (.app (.app (.app (.const IntrinsicRelator.eliminateName) a) b) r) q) z) f' ∧
      Par c c' := by
  generalize hs : (Tm.app (.app (.app (.app (.app (.app (.const IntrinsicRelator.eliminateName) a) b) r) q) z) c :
    Tower.Tm n) = s at step
  cases step with
  | app hf hc =>
      injection hs with _ hfun harg
      subst hfun harg
      exact ⟨_, _, rfl, hf, hc⟩
  | listNil => simp [Intrinsic.eliminateApp] at hs
  | listCons => simp [Intrinsic.eliminateApp] at hs
  | identity => simp [Intrinsic.identityEliminateApp, relatorName_ne_identity] at hs
  | relNil => simp [IntrinsicRelator.eliminateApp] at hs
  | relCons => simp [IntrinsicRelator.eliminateApp] at hs
  | _ => simp at hs

/-- **One parallel step of a relator-eliminator spine at a variable evidence develops only its
arguments.** -/
theorem par_relSpine {a b r q z c xs ys t : Tower.Tm n} {i : Fin n}
    (step : Par (IntrinsicRelator.eliminateApp a b r q z c xs ys (.var i)) t) :
    ∃ a' b' r' q' z' c' xs' ys', t = IntrinsicRelator.eliminateApp a' b' r' q' z' c' xs' ys' (.var i) ∧
      Par a a' ∧ Par b b' ∧ Par r r' ∧ Par q q' ∧ Par z z' ∧ Par c c' ∧ Par xs xs' ∧ Par ys ys' := by
  unfold IntrinsicRelator.eliminateApp at step
  cases step with
  | app hf hv =>
      cases hv
      cases hf with
      | app hf hys =>
          cases hf with
          | app hf hxs =>
              obtain ⟨f', c', rfl, hf, hc⟩ := par_rel_six hf
              obtain ⟨f'', z', rfl, hf, hz⟩ := par_rel_five hf
              obtain ⟨a', b', r', q', rfl, ha, hb, hr, hq⟩ := par_rel_four hf
              exact ⟨a', b', r', q', z', c', _, _, rfl, ha, hb, hr, hq, hz, hc, hxs, hys⟩

theorem parStar_relSpine {a b r q z c xs ys t : Tower.Tm n} {i : Fin n}
    (steps : ParStar (IntrinsicRelator.eliminateApp a b r q z c xs ys (.var i)) t) :
    ∃ a' b' r' q' z' c' xs' ys', t = IntrinsicRelator.eliminateApp a' b' r' q' z' c' xs' ys' (.var i) ∧
      ParStar a a' ∧ ParStar b b' ∧ ParStar r r' ∧ ParStar q q' ∧ ParStar z z' ∧ ParStar c c' ∧
      ParStar xs xs' ∧ ParStar ys ys' := by
  induction steps with
  | refl => exact ⟨a, b, r, q, z, c, xs, ys, rfl, .refl, .refl, .refl, .refl, .refl, .refl, .refl, .refl⟩
  | tail _ step ih =>
      obtain ⟨a', b', r', q', z', c', xs', ys', rfl, ha, hb, hr, hq, hz, hc, hxs, hys⟩ := ih
      obtain ⟨a'', b'', r'', q'', z'', c'', xs'', ys'', rfl, ha', hb', hr', hq', hz', hc', hxs', hys'⟩ :=
        par_relSpine step
      exact ⟨a'', b'', r'', q'', z'', c'', xs'', ys'', rfl, ha.tail ha', hb.tail hb', hr.tail hr', hq.tail hq',
        hz.tail hz', hc.tail hc', hxs.tail hxs', hys.tail hys'⟩

/-- **Convertible relator-eliminator spines at the same variable evidence have convertible
arguments.** -/
theorem relSpine_injective {a b r q z c xs ys a₂ b₂ r₂ q₂ z₂ c₂ xs₂ ys₂ : Tower.Tm n} {i : Fin n}
    (conversion : AuthoredConv (IntrinsicRelator.eliminateApp a b r q z c xs ys (.var i))
      (IntrinsicRelator.eliminateApp a₂ b₂ r₂ q₂ z₂ c₂ xs₂ ys₂ (.var i))) :
    AuthoredConv a a₂ ∧ AuthoredConv b b₂ ∧ AuthoredConv r r₂ ∧ AuthoredConv q q₂ ∧ AuthoredConv z z₂ ∧
      AuthoredConv c c₂ ∧ AuthoredConv xs xs₂ ∧ AuthoredConv ys ys₂ := by
  obtain ⟨common, fromLeft, fromRight⟩ := conversion_join conversion
  obtain ⟨a', b', r', q', z', c', xs', ys', rfl, ha, hb, hr, hq, hz, hc, hxs, hys⟩ := parStar_relSpine fromLeft
  obtain ⟨a'', b'', r'', q'', z'', c'', xs'', ys'', same, ha₂, hb₂, hr₂, hq₂, hz₂, hc₂, hxs₂, hys₂⟩ :=
    parStar_relSpine fromRight
  simp only [IntrinsicRelator.eliminateApp, Tm.app.injEq] at same
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, _⟩ := same
  exact ⟨joined ha ha₂, joined hb hb₂, joined hr hr₂, joined hq hq₂, joined hz hz₂, joined hc hc₂,
    joined hxs hxs₂, joined hys hys₂⟩

/-- **Every eliminator of the native signature determines its motive at a variable target**: the
identity eliminator, the list eliminator and the relator eliminator, up to conversion. -/
theorem eliminators_determine_motives {n : Nat} {i : Fin n} :
    (∀ {a x p d y a₂ x₂ p₂ d₂ y₂ : Tower.Tm n},
      AuthoredConv (Intrinsic.identityEliminateApp a x p d y (.var i))
        (Intrinsic.identityEliminateApp a₂ x₂ p₂ d₂ y₂ (.var i)) → AuthoredConv p p₂) ∧
    (∀ {a p z s a₂ p₂ z₂ s₂ : Tower.Tm n},
      AuthoredConv (Intrinsic.eliminateApp a p z s (.var i)) (Intrinsic.eliminateApp a₂ p₂ z₂ s₂ (.var i)) →
        AuthoredConv p p₂) ∧
    (∀ {a b r q z c xs ys a₂ b₂ r₂ q₂ z₂ c₂ xs₂ ys₂ : Tower.Tm n},
      AuthoredConv (IntrinsicRelator.eliminateApp a b r q z c xs ys (.var i))
        (IntrinsicRelator.eliminateApp a₂ b₂ r₂ q₂ z₂ c₂ xs₂ ys₂ (.var i)) → AuthoredConv q q₂) :=
  ⟨fun conversion => (spine_injective conversion).2.2.1,
    fun conversion => (listSpine_injective conversion).2.1,
    fun conversion => (relSpine_injective conversion).2.2.2.1⟩

/-! ### The relator family interface -/

/-- Weakening past the generic source list, target list and evidence. -/
def weaken3 (t : Tower.Tm n) : Tower.Tm (n + 3) :=
  Presentation.rename wk (Presentation.rename wk (Presentation.rename wk t))

/-- A submission to the relator eliminator. -/
structure RelSubmission (n : Nat) where
  source : Tower.Tm n
  target : Tower.Tm n
  relation : Tower.Tm n
  motive : Tower.Tm n
  nilCase : Tower.Tm n
  consCase : Tower.Tm n

/-- The exact output: the eliminator at the generic lists and evidence. -/
def RelSubmission.exact (s : RelSubmission n) : Tower.Tm (n + 3) :=
  IntrinsicRelator.eliminateApp (weaken3 s.source) (weaken3 s.target) (weaken3 s.relation) (weaken3 s.motive)
    (weaken3 s.nilCase) (weaken3 s.consCase) (.var 2) (.var 1) (.var 0)

/-- The family of a relator motive: the motive applied to the generic lists and evidence. -/
def relFamily (motive : Tower.Tm n) : Tower.Tm (n + 3) :=
  .app (.app (.app (weaken3 motive) (.var 2)) (.var 1)) (.var 0)

def RelSubmission.Agree (s t : RelSubmission n) : Prop :=
  AuthoredConv (weaken3 s.source) (weaken3 t.source) ∧ AuthoredConv (weaken3 s.target) (weaken3 t.target) ∧
    AuthoredConv (weaken3 s.relation) (weaken3 t.relation) ∧ AuthoredConv (weaken3 s.motive) (weaken3 t.motive) ∧
    AuthoredConv (weaken3 s.nilCase) (weaken3 t.nilCase) ∧ AuthoredConv (weaken3 s.consCase) (weaken3 t.consCase)

def RelFamilyAgree (s t : RelSubmission n) : Prop :=
  AuthoredConv (weaken3 s.source) (weaken3 t.source) ∧ AuthoredConv (weaken3 s.target) (weaken3 t.target) ∧
    AuthoredConv (weaken3 s.relation) (weaken3 t.relation) ∧ AuthoredConv (relFamily s.motive) (relFamily t.motive) ∧
    AuthoredConv (weaken3 s.nilCase) (weaken3 t.nilCase) ∧ AuthoredConv (weaken3 s.consCase) (weaken3 t.consCase)

/-- **Exact relator outputs are convertible exactly when the submissions agree up to conversion.** -/
theorem rel_exact_conv_iff (s t : RelSubmission n) : AuthoredConv s.exact t.exact ↔ s.Agree t := by
  constructor
  · intro conversion
    obtain ⟨ha, hb, hr, hq, hz, hc, _, _⟩ := relSpine_injective conversion
    exact ⟨ha, hb, hr, hq, hz, hc⟩
  · rintro ⟨ha, hb, hr, hq, hz, hc⟩
    exact Conv.congApp (Conv.congApp (Conv.congApp (Conv.congApp (Conv.congApp (Conv.congApp
      (Conv.congApp (Conv.congApp (Conv.congApp (.refl _) ha) hb) hr) hq) hz) hc) (.refl _)) (.refl _))
      (.refl _)

/-- A relator motive variable. -/
def relFirst : RelSubmission 6 := ⟨.var 5, .var 4, .var 3, .var 2, .var 1, .var 0⟩

/-- The same submission with the motive replaced by its triple η-expansion `λ xs ys e. P xs ys e`. -/
def relSecond : RelSubmission 6 :=
  ⟨.var 5, .var 4, .var 3, .lam (.lam (.lam (.app (.app (.app (.var 5) (.var 2)) (.var 1)) (.var 0)))),
    .var 1, .var 0⟩

theorem rel_eta_family_agree : RelFamilyAgree relFirst relSecond := by
  refine ⟨.refl _, .refl _, .refl _, ?_, .refl _, .refl _⟩
  show AuthoredConv (familyK 3 (.var 2 : Tower.Tm 6)) (familyK 3 (lamK 3 (familyK 3 (.var 2 : Tower.Tm 6))))
  exact .symm _ _ (familyK_lamK 3 _)

theorem rel_eta_not_agree : ¬ relFirst.Agree relSecond := by
  rintro ⟨_, _, _, motives, _, _⟩
  exact var_not_conv_lam _ _ motives

/-- **Without η, the family interface fails for relator elimination too.** -/
theorem rel_family_not_supportsExact :
    ¬ ∀ s t : RelSubmission 6, RelFamilyAgree s t → AuthoredConv s.exact t.exact := fun supports =>
  rel_eta_not_agree ((rel_exact_conv_iff _ _).mp (supports _ _ rel_eta_family_agree))

/-- **Without η, the family interface fails for every eliminator of the native signature.** -/
theorem every_family_interface_fails :
    ¬ SupportsExact (FamilyAgree (n := 4)) ∧
      (¬ ∀ s t : ListSubmission 4, ListFamilyAgree s t → AuthoredConv s.exact t.exact) ∧
      ¬ ∀ s t : RelSubmission 6, RelFamilyAgree s t → AuthoredConv s.exact t.exact :=
  ⟨family_not_supportsExact, list_family_not_supportsExact, rel_family_not_supportsExact⟩

/-! ### The η-long fragment for list and relator elimination -/

/-- The family of an η-long list motive is its body. -/
theorem listFamily_lam (b : Tower.Tm (n + 1)) : AuthoredConv (listFamily (.lam b)) b :=
  familyK_lamK 1 b

/-- η-long list submissions. -/
def ListSubmission.EtaLong (s : ListSubmission n) : Prop := ∃ body, s.motive = .lam body

/-- **In the η-long fragment, the list family interface supports exact elimination without η.** -/
theorem list_etaLong_family_supportsExact {s t : ListSubmission n} (long : s.EtaLong)
    (long' : t.EtaLong) (agree : ListFamilyAgree s t) : AuthoredConv s.exact t.exact := by
  obtain ⟨b, hb⟩ := long
  obtain ⟨b', hb'⟩ := long'
  obtain ⟨ha, hp, hz, hs⟩ := agree
  refine (list_exact_conv_iff s t).mpr ⟨ha, ?_, hz, hs⟩
  rw [hb, hb'] at hp ⊢
  have bodies : AuthoredConv b b' :=
    .trans _ _ _ (.symm _ _ (listFamily_lam b)) (.trans _ _ _ hp (listFamily_lam b'))
  exact Conv.renameTerms wk (Conv.congLam bodies)

/-- The family of an η-long relator motive is its body. -/
theorem relFamily_lam (b : Tower.Tm (n + 3)) :
    AuthoredConv (relFamily (.lam (.lam (.lam b)))) b :=
  familyK_lamK 3 b

/-- η-long relator submissions. -/
def RelSubmission.EtaLong (s : RelSubmission n) : Prop := ∃ body, s.motive = .lam (.lam (.lam body))

/-- **In the η-long fragment, the relator family interface supports exact elimination without η.** -/
theorem rel_etaLong_family_supportsExact {s t : RelSubmission n} (long : s.EtaLong)
    (long' : t.EtaLong) (agree : RelFamilyAgree s t) : AuthoredConv s.exact t.exact := by
  obtain ⟨b, hb⟩ := long
  obtain ⟨b', hb'⟩ := long'
  obtain ⟨ha, hb₀, hr, hq, hz, hc⟩ := agree
  refine (rel_exact_conv_iff s t).mpr ⟨ha, hb₀, hr, ?_, hz, hc⟩
  rw [hb, hb'] at hq ⊢
  have bodies : AuthoredConv b b' :=
    .trans _ _ _ (.symm _ _ (relFamily_lam b)) (.trans _ _ _ hq (relFamily_lam b'))
  exact Conv.renameTerms wk (Conv.renameTerms wk (Conv.renameTerms wk
    (Conv.congLam (Conv.congLam (Conv.congLam bodies)))))

/-- **Every eliminator of the native signature has an exact family interface on η-long motives.** -/
theorem every_etaLong_family_supportsExact :
    (∀ s t : Submission n, s.EtaLong → t.EtaLong → FamilyAgree s t → AuthoredConv s.exact t.exact) ∧
      (∀ s t : ListSubmission n, s.EtaLong → t.EtaLong → ListFamilyAgree s t →
        AuthoredConv s.exact t.exact) ∧
      ∀ s t : RelSubmission n, s.EtaLong → t.EtaLong → RelFamilyAgree s t →
        AuthoredConv s.exact t.exact :=
  ⟨fun _ _ => etaLong_family_supportsExact, fun _ _ => list_etaLong_family_supportsExact,
    fun _ _ => rel_etaLong_family_supportsExact⟩

/-- The families of the three eliminators are the families of their arities. -/
theorem families_are_familyK (P : Tower.Tm n) :
    motiveBody P = familyK 2 P ∧ listFamily P = familyK 1 P ∧ relFamily P = familyK 3 P :=
  ⟨rfl, rfl, rfl⟩

end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeEliminatorSpines
