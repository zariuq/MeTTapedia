module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Page

/-!
# The inferences on Dedukti's page, carried out

An inference of a definition is applied by supplying terms for its unknowns. The general semantics does this
by a change of sorts and a substitution. Here the result is computed for the equation and the five inferences
of the page: which sequents are the premises, and which is the conclusion.

`derives_iff` is the outcome: with any further inferences, the derivable sequents are the least set that
contains the hypotheses and is closed under β, the five inferences and the further ones, written with the
page's own term formers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Requires supply unit empty request)
open SortInstantiation (atContext under)
open FamilyFormation (Reading one two three four forall_nil forall_two forall_three written_eq
  writtenAt_eq writtenAtVar_eq writtenBelow_eq writtenHyps_eq below query conclusion_strict premise_strict
  equation Instances DerivesWith)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

/-- The unknowns of a reading, supplied at sorts. -/
abbrev Supplied (r : Reading signature) (σ : Parameter r.names → Ty H V) (B : Frame (Constructor.signature Terms V))
    (Ω : List (Ty H V)) :=
  OpenAssignment ((SortInstantiation.change Terms Judged σ).frame (ParametricSource.frame r.scope)).arity B.arity Ω

/-! ## Term formers at any choice of sort arguments

An operation carries its sort arguments as a function on the parameter names of its declaration. There are
none here, but after a change of sorts the function is written differently. -/

section
variable {U : Type} {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty H U)}

theorem sorts_none (τ : Parameter [] → Ty H U) : τ = noSorts :=
  funext fun ⟨_, mem⟩ => absurd mem List.not_mem_nil

def typeAt (τ : Parameter [] → Ty H U) : T F Γ univ := .op (.inl ⟨.declared ⟨.inl (0 : Fin 6), τ⟩, rfl⟩) .nil
def kindAt (τ : Parameter [] → Ty H U) : T F Γ univ := .op (.inl ⟨.declared ⟨.inl (1 : Fin 6), τ⟩, rfl⟩) .nil
def sortAt (τ : Parameter [] → Ty H U) (s : T F Γ univ) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (2 : Fin 6), τ⟩, rfl⟩) (.cons s .nil)
def PiAt (τ : Parameter [] → Ty H U) (A : T F Γ expr) (B : T F (expr :: Γ) expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (3 : Fin 6), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], expr), ([expr], expr)] Γ from
      .cons (bs := []) A (.cons B .nil))
def LamAt (τ : Parameter [] → Ty H U) (A : T F Γ expr) (t : T F (expr :: Γ) expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (4 : Fin 6), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], expr), ([expr], expr)] Γ from
      .cons (bs := []) A (.cons t .nil))
def AppAt (τ : Parameter [] → Ty H U) (f a : T F Γ expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (5 : Fin 6), τ⟩, rfl⟩) (.cons f (.cons a .nil))
def typedAt (τ : Parameter [] → Ty H U) (t A : T F Γ expr) : J F Γ :=
  ⟨⟨.inl (0 : Fin 1), τ⟩, .cons t (.cons A .nil)⟩
def equationAt (τ : Parameter ["A", "B"] → Ty H U)
    (l : T F Γ (τ ⟨"A", by decide⟩)) (r : T F Γ (τ ⟨"B", by decide⟩)) : J F Γ :=
  ⟨⟨.inr (.holds .equation), τ⟩, .cons l (.cons r .nil)⟩

/-- The sort arguments of an operation without sort parameters, after a change of sorts. -/
abbrev image {P : Type} (σ : P → Ty H U) : Parameter [] → Ty H U := fun x => (noSorts x).subst σ

/-- The two sorts of an equation between expressions, after a change of sorts. -/
abbrev ends {P : Type} (σ : P → Ty H U) : Parameter ["A", "B"] → Ty H U :=
  fun x => (if x.val = "A" then (expr : Ty H P) else expr).subst σ

/-! The formers of an inference after a change of sorts, with their parts computed. -/

section
variable {P : Type} (σ : P → Ty H U)

theorem type_at : typeAt (F := F) (Γ := Γ) (image σ) = type := by
  rw [sorts_none (image σ)]; kernel_rfl

theorem kind_at : kindAt (F := F) (Γ := Γ) (image σ) = kind := by
  rw [sorts_none (image σ)]; kernel_rfl

theorem sort_at {s s' : T F Γ univ} (h : s = s') : sortAt (image σ) s = sort s' := by
  subst h; rw [sorts_none (image σ)]; kernel_rfl

theorem Pi_at {A A' : T F Γ expr} {C C' : T F (expr :: Γ) expr} (h : A = A') (k : C = C') :
    PiAt (image σ) A C = Pi A' C' := by
  subst h k; rw [sorts_none (image σ)]; kernel_rfl

theorem Lam_at {A A' : T F Γ expr} {t t' : T F (expr :: Γ) expr} (h : A = A') (k : t = t') :
    LamAt (image σ) A t = Lam A' t' := by
  subst h k; rw [sorts_none (image σ)]; kernel_rfl

theorem App_at {f f' a a' : T F Γ expr} (h : f = f') (k : a = a') :
    AppAt (image σ) f a = App f' a' := by
  subst h k; rw [sorts_none (image σ)]; kernel_rfl

theorem typed_at {t t' A A' : T F Γ expr} (h : t = t') (k : A = A') :
    typedAt (image σ) t A = typed t' A' := by
  subst h k; rw [sorts_none (image σ)]; kernel_rfl

theorem equation_at_same (τ : Parameter ["A", "B"] → Ty H U) (h : τ = fun _ => expr) (l r : T F Γ expr) :
    equationAt τ (cast (by rw [h]) l) (cast (by rw [h]) r) = equation (js := judgments) l r := by
  subst h; rfl

theorem equation_at {l l' r r' : T F Γ expr} (h : l = l') (k : r = r') :
    equationAt (ends σ) (kernel! l) (kernel! r) = equation (js := judgments) l' r' := by
  subst h k
  have same : ends σ = fun _ => expr := funext fun x =>
    congrArg (Ty.subst σ) (ite_self (c := x.val = "A") (expr : Ty H P))
  exact .trans (by kernel_rfl) (equation_at_same (ends σ) same l r)
end
end

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

section
variable (hs : Facts Judged B Ω)

/-! ### Each inference at chosen terms -/

theorem beta_use (σ : Parameter [] → Ty H V) (θ : Supplied beta σ B Ω) :
    let A : T B Ω expr := kernel! θ (0 : Fin 3)
    let t : T B (expr :: Ω) expr := kernel! θ (1 : Fin 3)
    let a : T B Ω expr := kernel! θ (2 : Fin 3)
    ((∀ p ∈ beta.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ beta.body.2)⟩) ↔
    (True → D ⟨Ω, hs, equation (js := judgments) (App (Lam A t) a)
      (inst (S := ParametricSource.ParameterTerms Terms B) t a)⟩) := by
  intro A t a
  refine imp_congr forall_nil (conclusion_strict σ θ hs _ ?_)
  exact .trans (by kernel_rfl) (equation_at σ
    (App_at σ (Lam_at σ (written_eq A) (writtenAtVar_eq t)) (written_eq a))
    ((writtenAt_eq (FamilyFormation.written a) t).trans
      (congrArg (inst (S := ParametricSource.ParameterTerms Terms B) t) (written_eq a))))

/-- The hypothesis `x ∈ A` for a new variable `x`, in front of the others. -/
def assuming (A : T B Ω expr) (hs : Facts Judged B Ω) : Facts Judged B (expr :: Ω) :=
  typed (.var .zero) (weaken (S := ParametricSource.ParameterTerms Terms B) A) :: below expr hs

theorem universe_use (σ : Parameter [] → Ty H V) (θ : Supplied «universe» σ B Ω) :
    ((∀ p ∈ «universe».body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ «universe».body.2)⟩) ↔
    (True → D ⟨Ω, hs, typed (sort type) (sort kind)⟩) := by
  refine imp_congr forall_nil (conclusion_strict σ θ hs _ ?_)
  exact .trans (by kernel_rfl) (typed_at σ (sort_at σ (type_at σ)) (sort_at σ (kind_at σ)))

theorem product_use (σ : Parameter [] → Ty H V) (θ : Supplied product σ B Ω) :
    let A : T B Ω expr := kernel! θ (0 : Fin 3)
    let P : T B (expr :: Ω) expr := kernel! θ (1 : Fin 3)
    let s : T B Ω univ := kernel! θ (2 : Fin 3)
    ((∀ p ∈ product.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ product.body.2)⟩) ↔
    (D ⟨Ω, hs, typed A (sort type)⟩ ∧
        D ⟨expr :: Ω, assuming A hs, typed P (sort (weaken (S := ParametricSource.ParameterTerms Terms B) s))⟩ →
      D ⟨Ω, hs, typed (Pi A P) (sort s)⟩) := by
  intro A P s
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (typed_at σ (written_eq A) (sort_at σ (type_at σ))))
  · exact .trans (by kernel_rfl)
      (query (congrArg (· :: below expr hs) (typed_at σ (rfl : (.var .zero : T B (expr :: Ω) expr) = _)
          (writtenBelow_eq expr A)))
        (typed_at σ (writtenAtVar_eq P) (sort_at σ (writtenBelow_eq expr s))))
  · exact .trans (by kernel_rfl)
      (typed_at σ (Pi_at σ (written_eq A) (writtenAtVar_eq P)) (sort_at σ (written_eq s)))

theorem abstraction_use (σ : Parameter [] → Ty H V) (θ : Supplied abstraction σ B Ω) :
    let A : T B Ω expr := kernel! θ (0 : Fin 4)
    let t : T B (expr :: Ω) expr := kernel! θ (1 : Fin 4)
    let P : T B (expr :: Ω) expr := kernel! θ (2 : Fin 4)
    let s : T B Ω univ := kernel! θ (3 : Fin 4)
    ((∀ p ∈ abstraction.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ abstraction.body.2)⟩) ↔
    (D ⟨Ω, hs, typed A (sort type)⟩ ∧
        D ⟨expr :: Ω, assuming A hs, typed P (sort (weaken (S := ParametricSource.ParameterTerms Terms B) s))⟩ ∧
        D ⟨expr :: Ω, assuming A hs, typed t P⟩ →
      D ⟨Ω, hs, typed (Lam A t) (Pi A P)⟩) := by
  intro A t P s
  have new : ∀ {q : T B (expr :: Ω) expr}, q = weaken (S := ParametricSource.ParameterTerms Terms B) A →
      typedAt (image σ) (.var .zero) q :: below expr hs = assuming A hs :=
    fun h => congrArg (· :: below expr hs) (typed_at σ rfl h)
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
      (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (typed_at σ (written_eq A) (sort_at σ (type_at σ))))
  · exact .trans (by kernel_rfl)
      (query (new (writtenBelow_eq expr A)) (typed_at σ (writtenAtVar_eq P) (sort_at σ (writtenBelow_eq expr s))))
  · exact .trans (by kernel_rfl)
      (query (new (writtenBelow_eq expr A)) (typed_at σ (writtenAtVar_eq t) (writtenAtVar_eq P)))
  · exact .trans (by kernel_rfl)
      (typed_at σ (Lam_at σ (written_eq A) (writtenAtVar_eq t)) (Pi_at σ (written_eq A) (writtenAtVar_eq P)))

theorem application_use (σ : Parameter [] → Ty H V) (θ : Supplied application σ B Ω) :
    let f : T B Ω expr := kernel! θ (0 : Fin 4)
    let a : T B Ω expr := kernel! θ (1 : Fin 4)
    let A : T B Ω expr := kernel! θ (2 : Fin 4)
    let P : T B (expr :: Ω) expr := kernel! θ (3 : Fin 4)
    ((∀ p ∈ application.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ application.body.2)⟩) ↔
    (D ⟨Ω, hs, typed f (Pi A P)⟩ ∧ D ⟨Ω, hs, typed a A⟩ →
      D ⟨Ω, hs, typed (App f a) (inst (S := ParametricSource.ParameterTerms Terms B) P a)⟩) := by
  intro f a A P
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs)
      (typed_at σ (written_eq f) (Pi_at σ (written_eq A) (writtenAtVar_eq P))))
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (typed_at σ (written_eq a) (written_eq A)))
  · exact .trans (by kernel_rfl) (typed_at σ (App_at σ (written_eq f) (written_eq a))
      ((writtenAt_eq (FamilyFormation.written a) P).trans
        (congrArg (inst (S := ParametricSource.ParameterTerms Terms B) P) (written_eq a))))

theorem conversion_use (σ : Parameter [] → Ty H V) (θ : Supplied conversion σ B Ω) :
    let t : T B Ω expr := kernel! θ (0 : Fin 4)
    let A : T B Ω expr := kernel! θ (1 : Fin 4)
    let A' : T B Ω expr := kernel! θ (2 : Fin 4)
    let s : T B Ω univ := kernel! θ (3 : Fin 4)
    ((∀ p ∈ conversion.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ conversion.body.2)⟩) ↔
    (D ⟨Ω, hs, typed t A⟩ ∧ D ⟨Ω, hs, equation (js := judgments) A A'⟩ ∧ D ⟨Ω, hs, typed A' (sort s)⟩ →
      D ⟨Ω, hs, typed t A'⟩) := by
  intro t A A' s
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
      (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (typed_at σ (written_eq t) (written_eq A)))
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (equation_at σ (written_eq A) (written_eq A')))
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (typed_at σ (written_eq A') (sort_at σ (written_eq s))))
  · exact .trans (by kernel_rfl) (typed_at σ (written_eq t) (written_eq A'))
end

/-! ### The page as closure conditions -/

/-- A predicate on sequents of the page that contains the hypotheses and is closed under β and the five
inferences, in ordinary terms. -/
structure Closed (D : Query Judged B → Prop) : Prop where
  hypothesis : ∀ {Ω} {hs : Facts Judged B Ω} {j}, j ∈ hs → D ⟨Ω, hs, j⟩
  beta : ∀ {Ω} (hs : Facts Judged B Ω) (A : T B Ω expr) (t : T B (expr :: Ω) expr) (a : T B Ω expr),
    D ⟨Ω, hs, equation (js := judgments) (App (Lam A t) a)
      (inst (S := ParametricSource.ParameterTerms Terms B) t a)⟩
  «universe» : ∀ {Ω} (hs : Facts Judged B Ω), D ⟨Ω, hs, typed (sort type) (sort kind)⟩
  product : ∀ {Ω} (hs : Facts Judged B Ω) (A : T B Ω expr) (P : T B (expr :: Ω) expr) (s : T B Ω univ),
    D ⟨Ω, hs, typed A (sort type)⟩ →
      D ⟨expr :: Ω, assuming A hs, typed P (sort (weaken (S := ParametricSource.ParameterTerms Terms B) s))⟩ →
        D ⟨Ω, hs, typed (Pi A P) (sort s)⟩
  abstraction : ∀ {Ω} (hs : Facts Judged B Ω) (A : T B Ω expr) (t P : T B (expr :: Ω) expr) (s : T B Ω univ),
    D ⟨Ω, hs, typed A (sort type)⟩ →
      D ⟨expr :: Ω, assuming A hs, typed P (sort (weaken (S := ParametricSource.ParameterTerms Terms B) s))⟩ →
        D ⟨expr :: Ω, assuming A hs, typed t P⟩ → D ⟨Ω, hs, typed (Lam A t) (Pi A P)⟩
  application : ∀ {Ω} (hs : Facts Judged B Ω) (f a A : T B Ω expr) (P : T B (expr :: Ω) expr),
    D ⟨Ω, hs, typed f (Pi A P)⟩ → D ⟨Ω, hs, typed a A⟩ →
      D ⟨Ω, hs, typed (App f a) (inst (S := ParametricSource.ParameterTerms Terms B) P a)⟩
  conversion : ∀ {Ω} (hs : Facts Judged B Ω) (t A A' : T B Ω expr) (s : T B Ω univ),
    D ⟨Ω, hs, typed t A⟩ → D ⟨Ω, hs, equation (js := judgments) A A'⟩ → D ⟨Ω, hs, typed A' (sort s)⟩ →
      D ⟨Ω, hs, typed t A'⟩

/-- **Being closed under the page is being closed under β and its five inferences**, stated for terms. -/
theorem closed_iff :
    ((∀ {Γ} {hs : Facts Judged B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩) ∧ ∀ r ∈ inferences, r.Holds B C D) ↔
      Closed D := by
  constructor
  · rintro ⟨hypothesis, holds⟩
    simp only [inferences, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at holds
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := holds
    exact {
      hypothesis
      beta := fun hs A t a =>
        (beta_use hs noSorts (three (kernel! A) (kernel! t) (kernel! a))).mp (h0 _ _ _ hs) trivial
      «universe» := fun hs => (universe_use hs noSorts (fun x => x.elim0)).mp (h1 _ _ _ hs) trivial
      product := fun hs A P s f g =>
        (product_use hs noSorts (three (kernel! A) (kernel! P) (kernel! s))).mp (h2 _ _ _ hs) ⟨f, g⟩
      abstraction := fun hs A t P s f g h =>
        (abstraction_use hs noSorts (four (kernel! A) (kernel! t) (kernel! P) (kernel! s))).mp
          (h3 _ _ _ hs) ⟨f, g, h⟩
      application := fun hs f a A P g h =>
        (application_use hs noSorts (four (kernel! f) (kernel! a) (kernel! A) (kernel! P))).mp
          (h4 _ _ _ hs) ⟨g, h⟩
      conversion := fun hs t A A' s f g h =>
        (conversion_use hs noSorts (four (kernel! t) (kernel! A) (kernel! A') (kernel! s))).mp
          (h5 _ _ _ hs) ⟨f, g, h⟩ }
  · intro closed
    refine ⟨closed.hypothesis, ?_⟩
    simp only [inferences, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ σ θ hs => (beta_use hs σ θ).mpr fun _ => closed.beta hs _ _ _,
      fun _ σ θ hs => (universe_use hs σ θ).mpr fun _ => closed.universe hs,
      fun _ σ θ hs => (product_use hs σ θ).mpr fun h => closed.product hs _ _ _ h.1 h.2,
      fun _ σ θ hs => (abstraction_use hs σ θ).mpr fun h => closed.abstraction hs _ _ _ _ h.1 h.2.1 h.2.2,
      fun _ σ θ hs => (application_use hs σ θ).mpr fun h => closed.application hs _ _ _ _ h.1 h.2,
      fun _ σ θ hs => (conversion_use hs σ θ).mpr fun h => closed.conversion hs _ _ _ _ h.1 h.2.1 h.2.2⟩

/-- **What Dedukti's page derives, together with further inferences**: the least set of sequents that is
closed under β, the five inferences and the further ones. -/
theorem derives_iff (I : Instances Judged B) (q : Query Judged B) :
    DerivesWith (FamilyFormation.reconstructed signature) B C I q ↔
      ∀ D : Query Judged B → Prop, Closed D → I.Holds D → D q := by
  refine (FamilyFormation.derivesWith_iff_readings inferences_read B C I q).trans ⟨?_, ?_⟩
  · intro least D closed
    exact least D (closed_iff (C := C).mpr closed).1 (closed_iff (C := C).mpr closed).2
  · intro least D hypothesis holds
    exact least D (closed_iff.mp ⟨hypothesis, holds⟩)

theorem derives_closed (I : Instances Judged B) :
    Closed (DerivesWith (FamilyFormation.reconstructed signature) B C I) ∧
      I.Holds (DerivesWith (FamilyFormation.reconstructed signature) B C I) := by
  obtain ⟨closed, further⟩ :=
    FamilyFormation.derivesWith_closed (FamilyFormation.reconstructed signature) B C I
  exact ⟨closed_iff (C := C).mp ((FamilyFormation.closed_iff_readings inferences_read B C _).mp closed), further⟩

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
