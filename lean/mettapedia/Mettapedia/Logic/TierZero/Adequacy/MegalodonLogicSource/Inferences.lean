module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Page

/-!
# What a theory of the page derives

An inference of the page has unknowns for sorts and terms. Supplying them is a change of sorts followed by a
substitution, which must be carried out before the inference says anything about particular terms. This file does it
once for each of the two equations and the five inferences of the core, for terms with any further operations.

`Closed` states them for terms in any context. `derives_iff` says that a theory of the page, whose lines are those of
the core followed by `lines`, derives the least set of sequents that is closed under them, under its further lines and
under any further inferences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Requires supply unit empty)
open SortInstantiation (atContext)
open FamilyFormation (Reading one two forall_nil forall_one forall_two written_eq writtenAt_eq writtenAtVar_eq
  writtenBelow_eq writtenHyps_eq below query conclusion_strict premise_strict equation Instances DerivesWith)

variable {ks : List (Scheme H Constructor)} {rs : List (Scheme H ParametricDecode.Rule)}

/-! ## Term formers at any choice of sort arguments

An operation carries its sort arguments as a function on the parameter names of its declaration. Changing the sorts of a
term gives such a function, which is equal to the one written by a list. -/

section
variable {U : Type} {F : Frame (Constructor.signature (Terms ks) U)} {Γ : List (Ty H U)}

theorem sorts_one (τ : Parameter ["A"] → Ty H U) : ∃ a, τ = sortsAt ["A"] [a] rfl := by
  refine ⟨τ A₁, funext fun ⟨x, mem⟩ => ?_⟩
  obtain rfl := List.mem_singleton.mp mem
  rfl

theorem sorts_two (τ : Parameter ["A", "B"] → Ty H U) : ∃ a b, τ = sortsAt ["A", "B"] [a, b] rfl := by
  refine ⟨τ A₂, τ B₂, funext fun ⟨x, mem⟩ => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · rfl
  · obtain rfl := List.mem_singleton.mp mem
    rfl

theorem sorts_none (τ : Parameter [] → Ty H U) : τ = sortsAt [] [] rfl :=
  funext fun ⟨_, mem⟩ => absurd mem List.not_mem_nil

def ApAt (τ : Parameter ["A", "B"] → Ty H U) (f : T F Γ (fn (τ A₂) (τ B₂))) (x : T F Γ (τ A₂)) :
    T F Γ (τ B₂) :=
  .op (.inl ⟨.declared ⟨.inl ⟨0, core_lt (by decide)⟩, τ⟩, rfl⟩) (.cons f (.cons x .nil))

def LamAt (τ : Parameter ["A", "B"] → Ty H U) (t : T F (τ A₂ :: Γ) (τ B₂)) : T F Γ (fn (τ A₂) (τ B₂)) :=
  .op (.inl ⟨.declared ⟨.inl ⟨1, core_lt (by decide)⟩, τ⟩, rfl⟩)
    (show Args (Ops F) [([τ A₂], τ B₂)] Γ from .cons t .nil)

def ImpAt (τ : Parameter [] → Ty H U) (p q : T F Γ prop) : T F Γ prop :=
  .op (.inl ⟨.declared ⟨.inl ⟨2, core_lt (by decide)⟩, τ⟩, rfl⟩) (.cons p (.cons q .nil))

def AllAt (τ : Parameter ["A"] → Ty H U) (p : T F (τ A₁ :: Γ) prop) : T F Γ prop :=
  .op (.inl ⟨.declared ⟨.inl ⟨3, core_lt (by decide)⟩, τ⟩, rfl⟩)
    (show Args (Ops F) [([τ A₁], prop)] Γ from .cons p .nil)

def theoremAt (τ : Parameter [] → Ty H U) (p : T F Γ prop) : J F Γ :=
  ⟨⟨.inl (0 : Fin 1), τ⟩, .cons p .nil⟩

def equationAt (τ : Parameter ["A", "B"] → Ty H U) (l : T F Γ (τ A₂)) (r : T F Γ (τ B₂)) : J F Γ :=
  ⟨⟨.inr (.holds .equation), τ⟩, .cons l (.cons r .nil)⟩

theorem ApAt_eq (τ : Parameter ["A", "B"] → Ty H U) (f : T F Γ (fn (τ A₂) (τ B₂))) (x : T F Γ (τ A₂)) :
    ApAt τ f x = Ap f x := by
  obtain ⟨a, b, rfl⟩ := sorts_two τ
  kernel_rfl

theorem LamAt_eq (τ : Parameter ["A", "B"] → Ty H U) (t : T F (τ A₂ :: Γ) (τ B₂)) : LamAt τ t = Lam t := by
  obtain ⟨a, b, rfl⟩ := sorts_two τ
  kernel_rfl

theorem ImpAt_eq (τ : Parameter [] → Ty H U) (p q : T F Γ prop) : ImpAt τ p q = Imp p q := by
  obtain rfl := sorts_none τ
  kernel_rfl

theorem AllAt_eq (τ : Parameter ["A"] → Ty H U) (p : T F (τ A₁ :: Γ) prop) : AllAt τ p = All p := by
  obtain ⟨a, rfl⟩ := sorts_one τ
  kernel_rfl

theorem theoremAt_eq (τ : Parameter [] → Ty H U) (p : T F Γ prop) : theoremAt τ p = «theorem» p := by
  obtain rfl := sorts_none τ
  kernel_rfl

/-- Sort arguments written by a list, after a change of sorts. -/
def image {P : Type} (σ : P → Ty H U) (names : List String) (ts : List (Ty H P))
    (h : ts.length = names.length) : Parameter names → Ty H U :=
  fun x => (sortsAt names ts h x).subst σ

/-- The two sorts of an equation, after a change of sorts. -/
abbrev ends {P : Type} (σ : P → Ty H U) (a : Ty H P) : Parameter ["A", "B"] → Ty H U :=
  fun x => (if x.val = "A" then a else a).subst σ

/-! The formers of an inference after a change of sorts, with their parts computed. -/

section
variable {P : Type} (σ : P → Ty H U)

theorem applied (a b : Ty H P) {f f' : T F Γ (fn (a.subst σ) (b.subst σ))} {x x' : T F Γ (a.subst σ)}
    (hf : f = f') (hx : x = x') : ApAt (image σ ["A", "B"] [a, b] rfl) f x = Ap f' x' := by
  subst hf hx
  exact ApAt_eq (image σ ["A", "B"] [a, b] rfl) f x

theorem abstracted (a b : Ty H P) {t t' : T F (a.subst σ :: Γ) (b.subst σ)} (h : t = t') :
    LamAt (image σ ["A", "B"] [a, b] rfl) t = Lam t' := by
  subst h
  exact LamAt_eq (image σ ["A", "B"] [a, b] rfl) t

theorem implied {p p' q q' : T F Γ prop} (hp : p = p') (hq : q = q') :
    ImpAt (image σ [] [] rfl) p q = Imp p' q' := by
  subst hp hq
  exact ImpAt_eq _ p q

theorem quantified (a : Ty H P) {p p' : T F (a.subst σ :: Γ) prop} (h : p = p') :
    AllAt (image σ ["A"] [a] rfl) p = All p' := by
  subst h
  exact AllAt_eq (image σ ["A"] [a] rfl) p

theorem proved {p p' : T F Γ prop} (h : p = p') : theoremAt (image σ [] [] rfl) p = «theorem» p' := by
  subst h
  exact theoremAt_eq _ p

theorem equationAt_same (τ : Parameter ["A", "B"] → Ty H U) {a : Ty H U} (h : τ = fun _ => a) (l r : T F Γ a) :
    equationAt τ (cast (by rw [h]) l) (cast (by rw [h]) r) = equation (js := judgments) l r := by
  subst h; rfl

theorem equated (a : Ty H P) {l l' r r' : T F Γ (a.subst σ)} (hl : l = l') (hr : r = r') :
    equationAt (ends σ a) (kernel! l) (kernel! r) = equation (js := judgments) l' r' := by
  subst hl hr
  have same : ends σ a = fun _ => a.subst σ := funext fun x => congrArg (Ty.subst σ) (ite_self (c := x.val = "A") a)
  exact .trans (by kernel_rfl) (equationAt_same (ends σ a) same l r)
end
end

variable {V : Type} {B : Frame (Constructor.signature (Terms ks) V)} {Ω : List (Ty H V)}

/-- The unknowns of a reading, supplied at sorts. -/
abbrev Supplied (r : Reading (extension ks rs)) (σ : Parameter r.names → Ty H V)
    (B : Frame (Constructor.signature (Terms ks) V)) (Ω : List (Ty H V)) :=
  OpenAssignment ((SortInstantiation.change (Terms ks) Judged σ).frame (ParametricSource.frame r.scope)).arity B.arity Ω

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

section
variable (hs : Facts Judged B Ω)

/-! ## Each equation and inference at chosen sorts and terms -/

theorem beta_use (σ : Parameter ["A", "B"] → Ty H V) (θ : Supplied (beta (rs := rs)) σ B Ω) :
    let t : T B (σ A₂ :: Ω) (σ B₂) := kernel! θ (0 : Fin 2)
    let x : T B Ω (σ A₂) := kernel! θ (1 : Fin 2)
    ((∀ p ∈ (beta (ks := ks) (rs := rs)).body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ (beta (ks := ks) (rs := rs)).body.2)⟩) ↔
    (True → D ⟨Ω, hs, equation (js := judgments) (Ap (Lam t) x) (inst (S := Ops B) t x)⟩) := by
  intro t x
  refine imp_congr forall_nil (conclusion_strict σ θ hs _ ?_)
  exact .trans (by kernel_rfl) (equated σ (.param B₂)
    (applied σ (.param A₂) (.param B₂) (abstracted σ (.param A₂) (.param B₂) (writtenAtVar_eq t)) (written_eq x))
    ((writtenAt_eq (FamilyFormation.written x) t).trans (congrArg (inst (S := Ops B) t) (written_eq x))))

theorem eta_use (σ : Parameter ["A", "B"] → Ty H V) (θ : Supplied (eta (rs := rs)) σ B Ω) :
    let f : T B Ω (fn (σ A₂) (σ B₂)) := kernel! θ (0 : Fin 1)
    ((∀ p ∈ (eta (ks := ks) (rs := rs)).body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ (eta (ks := ks) (rs := rs)).body.2)⟩) ↔
    (True → D ⟨Ω, hs, equation (js := judgments) (Lam (Ap (weaken (S := Ops B) f) (.var .zero))) f⟩) := by
  intro f
  refine imp_congr forall_nil (conclusion_strict σ θ hs _ ?_)
  exact .trans (by kernel_rfl) (equated σ (fn (.param A₂) (.param B₂))
    (abstracted σ (.param A₂) (.param B₂) (applied σ (.param A₂) (.param B₂) (writtenBelow_eq (σ A₂) f)
      (rfl : (.var .zero : T B (σ A₂ :: Ω) (σ A₂)) = _)))
    (written_eq f))

theorem proofLam_use (σ : Parameter [] → Ty H V) (θ : Supplied (proofLam (rs := rs)) σ B Ω) :
    let p : T B Ω prop := kernel! θ (0 : Fin 2)
    let q : T B Ω prop := kernel! θ (1 : Fin 2)
    ((∀ p ∈ (proofLam (ks := ks) (rs := rs)).body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ (proofLam (ks := ks) (rs := rs)).body.2)⟩) ↔
    (D ⟨Ω, «theorem» p :: hs, «theorem» q⟩ → D ⟨Ω, hs, «theorem» (Imp p q)⟩) := by
  intro p q
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl)
      (query (congrArg₂ List.cons (proved σ (written_eq p)) (writtenHyps_eq hs)) (proved σ (written_eq q)))
  · exact .trans (by kernel_rfl) (proved σ (implied σ (written_eq p) (written_eq q)))

theorem proofApp_use (σ : Parameter [] → Ty H V) (θ : Supplied (proofApp (rs := rs)) σ B Ω) :
    let p : T B Ω prop := kernel! θ (0 : Fin 2)
    let q : T B Ω prop := kernel! θ (1 : Fin 2)
    ((∀ p ∈ (proofApp (ks := ks) (rs := rs)).body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ (proofApp (ks := ks) (rs := rs)).body.2)⟩) ↔
    (D ⟨Ω, hs, «theorem» (Imp p q)⟩ ∧ D ⟨Ω, hs, «theorem» p⟩ → D ⟨Ω, hs, «theorem» q⟩) := by
  intro p q
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (proved σ (implied σ (written_eq p) (written_eq q))))
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (proved σ (written_eq p)))
  · exact .trans (by kernel_rfl) (proved σ (written_eq q))

theorem termLam_use (σ : Parameter ["A"] → Ty H V) (θ : Supplied (termLam (rs := rs)) σ B Ω) :
    let p : T B (σ A₁ :: Ω) prop := kernel! θ (0 : Fin 1)
    ((∀ p ∈ (termLam (ks := ks) (rs := rs)).body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ (termLam (ks := ks) (rs := rs)).body.2)⟩) ↔
    (D ⟨σ A₁ :: Ω, below (σ A₁) hs, «theorem» p⟩ → D ⟨Ω, hs, «theorem» (All p)⟩) := by
  intro p
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl) (query rfl (proved σ (writtenAtVar_eq p)))
  · exact .trans (by kernel_rfl) (proved σ (quantified σ (.param A₁) (writtenAtVar_eq p)))

theorem termApp_use (σ : Parameter ["A"] → Ty H V) (θ : Supplied (termApp (rs := rs)) σ B Ω) :
    let p : T B (σ A₁ :: Ω) prop := kernel! θ (0 : Fin 2)
    let x : T B Ω (σ A₁) := kernel! θ (1 : Fin 2)
    ((∀ p ∈ (termApp (ks := ks) (rs := rs)).body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ (termApp (ks := ks) (rs := rs)).body.2)⟩) ↔
    (D ⟨Ω, hs, «theorem» (All p)⟩ → D ⟨Ω, hs, «theorem» (inst (S := Ops B) p x)⟩) := by
  intro p x
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (proved σ (quantified σ (.param A₁) (writtenAtVar_eq p))))
  · exact .trans (by kernel_rfl) (proved σ
      ((writtenAt_eq (FamilyFormation.written x) p).trans (congrArg (inst (S := Ops B) p) (written_eq x))))

theorem conversion_use (σ : Parameter [] → Ty H V) (θ : Supplied (conversion (rs := rs)) σ B Ω) :
    let p : T B Ω prop := kernel! θ (0 : Fin 2)
    let q : T B Ω prop := kernel! θ (1 : Fin 2)
    ((∀ p ∈ (conversion (ks := ks) (rs := rs)).body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ (conversion (ks := ks) (rs := rs)).body.2)⟩) ↔
    (D ⟨Ω, hs, «theorem» p⟩ ∧ D ⟨Ω, hs, equation (js := judgments) p q⟩ → D ⟨Ω, hs, «theorem» q⟩) := by
  intro p q
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (proved σ (written_eq p)))
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (equated σ prop (written_eq p) (written_eq q)))
  · exact .trans (by kernel_rfl) (proved σ (written_eq q))
end

/-! ## The core as closure conditions -/

/-- A set of sequents that contains the hypotheses and is closed under the two equations and the five inferences of the
core. -/
structure Closed (D : Query Judged B → Prop) : Prop where
  hypothesis : ∀ {Ω} {hs : Facts Judged B Ω} {j}, j ∈ hs → D ⟨Ω, hs, j⟩
  beta : ∀ {Ω} (hs : Facts Judged B Ω) {a b} (t : T B (a :: Ω) b) (x : T B Ω a),
    D ⟨Ω, hs, equation (js := judgments) (Ap (Lam t) x) (inst (S := Ops B) t x)⟩
  eta : ∀ {Ω} (hs : Facts Judged B Ω) {a b} (f : T B Ω (fn a b)),
    D ⟨Ω, hs, equation (js := judgments) (Lam (Ap (weaken (S := Ops B) f) (.var .zero))) f⟩
  proofLam : ∀ {Ω} (hs : Facts Judged B Ω) (p q : T B Ω prop),
    D ⟨Ω, «theorem» p :: hs, «theorem» q⟩ → D ⟨Ω, hs, «theorem» (Imp p q)⟩
  proofApp : ∀ {Ω} (hs : Facts Judged B Ω) (p q : T B Ω prop),
    D ⟨Ω, hs, «theorem» (Imp p q)⟩ → D ⟨Ω, hs, «theorem» p⟩ → D ⟨Ω, hs, «theorem» q⟩
  termLam : ∀ {Ω} (hs : Facts Judged B Ω) {a} (p : T B (a :: Ω) prop),
    D ⟨a :: Ω, below a hs, «theorem» p⟩ → D ⟨Ω, hs, «theorem» (All p)⟩
  termApp : ∀ {Ω} (hs : Facts Judged B Ω) {a} (p : T B (a :: Ω) prop) (x : T B Ω a),
    D ⟨Ω, hs, «theorem» (All p)⟩ → D ⟨Ω, hs, «theorem» (inst (S := Ops B) p x)⟩
  conversion : ∀ {Ω} (hs : Facts Judged B Ω) (p q : T B Ω prop),
    D ⟨Ω, hs, «theorem» p⟩ → D ⟨Ω, hs, equation (js := judgments) p q⟩ → D ⟨Ω, hs, «theorem» q⟩

/-- **Being closed under the core is being closed under its equations and inferences**, stated for terms. -/
theorem closed_iff :
    ((∀ {Γ} {hs : Facts Judged B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩) ∧
      ∀ r ∈ inferences (ks := ks) (rs := rs), r.Holds B C D) ↔ Closed D := by
  constructor
  · rintro ⟨hypothesis, holds⟩
    simp only [inferences, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at holds
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := holds
    exact {
      hypothesis
      beta := fun hs a b t x =>
        (beta_use hs (sortsAt ["A", "B"] [a, b] rfl) (two (kernel! t) (kernel! x))).mp (h0 _ _ _ hs) trivial
      eta := fun hs a b f =>
        (eta_use hs (sortsAt ["A", "B"] [a, b] rfl) (one (kernel! f))).mp (h1 _ _ _ hs) trivial
      proofLam := fun hs p q =>
        (proofLam_use hs (sortsAt [] [] rfl) (two (kernel! p) (kernel! q))).mp (h2 _ _ _ hs)
      proofApp := fun hs p q f g =>
        (proofApp_use hs (sortsAt [] [] rfl) (two (kernel! p) (kernel! q))).mp (h3 _ _ _ hs) ⟨f, g⟩
      termLam := fun hs a p =>
        (termLam_use hs (sortsAt ["A"] [a] rfl) (one (kernel! p))).mp (h4 _ _ _ hs)
      termApp := fun hs a p x =>
        (termApp_use hs (sortsAt ["A"] [a] rfl) (two (kernel! p) (kernel! x))).mp (h5 _ _ _ hs)
      conversion := fun hs p q f g =>
        (conversion_use hs (sortsAt [] [] rfl) (two (kernel! p) (kernel! q))).mp (h6 _ _ _ hs) ⟨f, g⟩ }
  · intro closed
    refine ⟨closed.hypothesis, ?_⟩
    simp only [inferences, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ σ θ hs => (beta_use hs σ θ).mpr fun _ => closed.beta hs _ _,
      fun _ σ θ hs => (eta_use hs σ θ).mpr fun _ => closed.eta hs _,
      fun _ σ θ hs => (proofLam_use hs σ θ).mpr (closed.proofLam hs _ _),
      fun _ σ θ hs => (proofApp_use hs σ θ).mpr fun h => closed.proofApp hs _ _ h.1 h.2,
      fun _ σ θ hs => (termLam_use hs σ θ).mpr (closed.termLam hs _),
      fun _ σ θ hs => (termApp_use hs σ θ).mpr (closed.termApp hs _ _),
      fun _ σ θ hs => (conversion_use hs σ θ).mpr fun h => closed.conversion hs _ _ h.1 h.2⟩

/-! ## The derivations of a theory -/

section
variable {lines : List (Reading (extension ks rs))}
  (read : FamilyFormation.readings (extension ks rs) = .ok (inferences ++ lines))
include read

/-- **What a theory of the page derives, together with further inferences**: the least set of sequents that is closed
under the equations and inferences of the core, under the further lines of the theory and under the further
inferences. -/
theorem derives_iff (I : Instances Judged B) (q : Query Judged B) :
    DerivesWith (FamilyFormation.reconstructed (extension ks rs)) B C I q ↔
      ∀ D : Query Judged B → Prop, Closed D → (∀ r ∈ lines, r.Holds B C D) → I.Holds D → D q := by
  refine (FamilyFormation.derivesWith_iff_readings read B C I q).trans ⟨?_, ?_⟩
  · intro least D closed further
    have core := (closed_iff (C := C) (rs := rs)).mpr closed
    exact least D core.1 (List.forall_mem_append.mpr ⟨core.2, further⟩)
  · intro least D hypothesis holds
    obtain ⟨core, further⟩ := List.forall_mem_append.mp holds
    exact least D (closed_iff.mp ⟨hypothesis, core⟩) further

/-- What a theory derives is closed under the core, its further lines and the further inferences. -/
theorem derives_closed (I : Instances Judged B) :
    Closed (DerivesWith (FamilyFormation.reconstructed (extension ks rs)) B C I) ∧
      (∀ r ∈ lines, r.Holds B C (DerivesWith (FamilyFormation.reconstructed (extension ks rs)) B C I)) ∧
        I.Holds (DerivesWith (FamilyFormation.reconstructed (extension ks rs)) B C I) := by
  obtain ⟨closed, further⟩ :=
    FamilyFormation.derivesWith_closed (FamilyFormation.reconstructed (extension ks rs)) B C I
  obtain ⟨hypothesis, holds⟩ := (FamilyFormation.closed_iff_readings read B C _).mp closed
  obtain ⟨core, lines⟩ := List.forall_mem_append.mp holds
  exact ⟨closed_iff (C := C).mp ⟨hypothesis, core⟩, lines, further⟩
end

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
