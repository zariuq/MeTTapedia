module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Core

/-!
# What a theory over HOL Light's core derives

An inference of the page has unknowns for sorts and terms. Supplying them is a change of sorts followed by
a substitution, which must be carried out before the inference says anything about particular terms.
This file does it once for each of the ten inferences. `Closed` states them for terms in any context, and
`derives_iff` says that a theory derives the least set of sequents with these properties and those that
its further inferences express.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Requires supply unit empty request)
open SortInstantiation (atContext under)

variable {E : Extension} {V : Type} {B : Frame (Constructor.signature (Terms E) V)} {Ω : List (Ty E.H V)}

open FamilyFormation (Reading one two three four forall_nil forall_one forall_two written written_eq
  writtenAt_eq writtenAtVar_eq writtenBelow_eq writtenHyps_eq below query conclusion_strict premise_strict)

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Query (Judged E) B → Prop}

/-- The unknowns of a reading, supplied at sorts. -/
abbrev Supplied (r : Reading (signature E)) (σ : Parameter r.names → Ty E.H V) (B : Frame (Constructor.signature (Terms E) V))
    (Ω : List (Ty E.H V)) :=
  OpenAssignment ((SortInstantiation.change (Terms E) (Judged E) σ).frame (ParametricSource.frame r.scope)).arity B.arity Ω

/-! ## Term formers at any choice of sort arguments

An operation carries its sort arguments as a function on the parameter names of its declaration.
Changing the sorts of a term gives such a function, which is equal to the one written by a list. -/

section
variable {U : Type} {F : Frame (Constructor.signature (Terms E) U)} {Γ : List (Ty E.H U)}

theorem sorts_one (τ : Parameter ["A"] → Ty E.H U) : ∃ a, τ = sortsAt ["A"] [a] rfl := by
  refine ⟨τ A₁, funext fun ⟨x, mem⟩ => ?_⟩
  obtain rfl := List.mem_singleton.mp mem
  rfl

theorem sorts_two (τ : Parameter ["A", "B"] → Ty E.H U) : ∃ a b, τ = sortsAt ["A", "B"] [a, b] rfl := by
  refine ⟨τ A₂, τ B₂, funext fun ⟨x, mem⟩ => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · rfl
  · obtain rfl := List.mem_singleton.mp mem
    rfl

theorem sorts_none (τ : Parameter [] → Ty E.H U) : τ = sortsAt [] [] rfl :=
  funext fun ⟨_, mem⟩ => absurd mem List.not_mem_nil

def EqualAt (τ : Parameter ["A"] → Ty E.H U) : T F Γ (fn (τ A₁) (fn (τ A₁) bool)) :=
  .op (.inl ⟨.declared ⟨.inl ⟨0, Nat.succ_pos _⟩, τ⟩, rfl⟩) .nil

def CombAt (τ : Parameter ["A", "B"] → Ty E.H U) (f : T F Γ (fn (τ A₂) (τ B₂))) (x : T F Γ (τ A₂)) :
    T F Γ (τ B₂) :=
  .op (.inl ⟨.declared ⟨.inl ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩, τ⟩, rfl⟩) (.cons f (.cons x .nil))

def AbsAt (τ : Parameter ["A", "B"] → Ty E.H U) (t : T F (τ A₂ :: Γ) (τ B₂)) :
    T F Γ (fn (τ A₂) (τ B₂)) :=
  .op (.inl ⟨.declared ⟨.inl ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _))⟩, τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms (Terms E) F) [([τ A₂], τ B₂)] Γ from .cons t .nil)

def theoremAt (τ : Parameter [] → Ty E.H U) (p : T F Γ bool) : J F Γ :=
  ⟨⟨.inl (0 : Fin 2), τ⟩, .cons p .nil⟩

def equalAt (τ : Parameter ["A"] → Ty E.H U) (s t : T F Γ (τ A₁)) : J F Γ :=
  ⟨⟨.inl (1 : Fin 2), τ⟩, .cons s (.cons t .nil)⟩

theorem EqualAt_eq (τ : Parameter ["A"] → Ty E.H U) :
    EqualAt (F := F) (Γ := Γ) τ = Equal (τ A₁) := by
  obtain ⟨a, rfl⟩ := sorts_one τ
  kernel_rfl

theorem CombAt_eq (τ : Parameter ["A", "B"] → Ty E.H U) (f : T F Γ (fn (τ A₂) (τ B₂))) (x : T F Γ (τ A₂)) :
    CombAt τ f x = Comb f x := by
  obtain ⟨a, b, rfl⟩ := sorts_two τ
  kernel_rfl

theorem AbsAt_eq (τ : Parameter ["A", "B"] → Ty E.H U) (t : T F (τ A₂ :: Γ) (τ B₂)) :
    AbsAt τ t = Abs t := by
  obtain ⟨a, b, rfl⟩ := sorts_two τ
  kernel_rfl

theorem theoremAt_eq (τ : Parameter [] → Ty E.H U) (p : T F Γ bool) : theoremAt τ p = «theorem» p := by
  obtain rfl := sorts_none τ
  kernel_rfl

theorem equalAt_eq (τ : Parameter ["A"] → Ty E.H U) (s t : T F Γ (τ A₁)) : equalAt τ s t = equal s t := by
  obtain ⟨a, rfl⟩ := sorts_one τ
  kernel_rfl

/-- Sort arguments written by a list, after a change of sorts. -/
def image {P : Type} (σ : P → Ty E.H U) (names : List String) (ts : List (Ty E.H P))
    (h : ts.length = names.length) : Parameter names → Ty E.H U :=
  fun x => (sortsAt names ts h x).subst σ

/-! The formers of an inference after a change of sorts, with their parts computed. -/

section
variable {P : Type} (σ : P → Ty E.H U)

theorem equalsConst (a : Ty E.H P) :
    EqualAt (F := F) (Γ := Γ) (image σ ["A"] [a] rfl) = Equal (a.subst σ) := EqualAt_eq _

theorem combined (a b : Ty E.H P) {f f' : T F Γ (fn (a.subst σ) (b.subst σ))} {x x' : T F Γ (a.subst σ)}
    (hf : f = f') (hx : x = x') :
    CombAt (image σ ["A", "B"] [a, b] rfl) f x = Comb f' x' := by
  subst hf hx
  exact CombAt_eq (image σ ["A", "B"] [a, b] rfl) f x

theorem abstracted (a b : Ty E.H P) {t t' : T F (a.subst σ :: Γ) (b.subst σ)} (h : t = t') :
    AbsAt (image σ ["A", "B"] [a, b] rfl) t = Abs t' := by
  subst h
  exact AbsAt_eq (image σ ["A", "B"] [a, b] rfl) t

theorem proved {p p' : T F Γ bool} (h : p = p') :
    theoremAt (image σ [] [] rfl) p = «theorem» p' := by
  subst h
  exact theoremAt_eq _ p

theorem equated (a : Ty E.H P) {s s' t t' : T F Γ (a.subst σ)} (hs : s = s') (ht : t = t') :
    equalAt (image σ ["A"] [a] rfl) s t = equal s' t' := by
  subst hs ht
  exact equalAt_eq (image σ ["A"] [a] rfl) s t
end

end

section
variable (hs : Facts (Judged E) B Ω)

/-! ### Each inference at chosen sorts and terms -/

theorem mkEq_use (σ : Parameter ["A"] → Ty E.H V) (θ : Supplied mkEq σ B Ω) :
    let s : T B Ω (σ A₁) := kernel! θ (0 : Fin 2)
    let t : T B Ω (σ A₁) := kernel! θ (1 : Fin 2)
    ((∀ p ∈ mkEq.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ mkEq.body.2)⟩) ↔
    (D ⟨Ω, hs, equal s t⟩ → D ⟨Ω, hs, «theorem» (Comb (Comb (Equal _) s) t)⟩) := by
  intro s t
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (equated σ (.param A₁) (written_eq s) (written_eq t)))
  · exact .trans (by kernel_rfl) (proved σ (combined σ (.param A₁) bool
      (combined σ (.param A₁) (fn (.param A₁) bool) (equalsConst σ (.param A₁)) (written_eq s)) (written_eq t)))

theorem destEq_use (σ : Parameter ["A"] → Ty E.H V) (θ : Supplied destEq σ B Ω) :
    let s : T B Ω (σ A₁) := kernel! θ (0 : Fin 2)
    let t : T B Ω (σ A₁) := kernel! θ (1 : Fin 2)
    ((∀ p ∈ destEq.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ destEq.body.2)⟩) ↔
    (D ⟨Ω, hs, «theorem» (Comb (Comb (Equal _) s) t)⟩ → D ⟨Ω, hs, equal s t⟩) := by
  intro s t
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (proved σ (combined σ (.param A₁) bool
      (combined σ (.param A₁) (fn (.param A₁) bool) (equalsConst σ (.param A₁)) (written_eq s)) (written_eq t))))
  · exact .trans (by kernel_rfl) (equated σ (.param A₁) (written_eq s) (written_eq t))

theorem nonempty_use (σ : Parameter ["A"] → Ty E.H V) (θ : Supplied nonempty σ B Ω) :
    let p : T B Ω bool := kernel! θ (0 : Fin 1)
    ((∀ p ∈ nonempty.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ nonempty.body.2)⟩) ↔
    (D ⟨σ A₁ :: Ω, below (σ A₁) hs,
      «theorem» (weaken (S := ParametricSource.ParameterTerms (Terms E) B) p)⟩ → D ⟨Ω, hs, «theorem» p⟩) := by
  intro p
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl) (query rfl (proved σ (writtenBelow_eq (σ A₁) p)))
  · exact .trans (by kernel_rfl) (proved σ (written_eq p))

theorem refl_use (σ : Parameter ["A"] → Ty E.H V) (θ : Supplied refl σ B Ω) :
    let t : T B Ω (σ A₁) := kernel! θ (0 : Fin 1)
    ((∀ p ∈ refl.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ refl.body.2)⟩) ↔
    (True → D ⟨Ω, hs, equal t t⟩) := by
  intro t
  refine imp_congr forall_nil (conclusion_strict σ θ hs _ ?_)
  exact .trans (by kernel_rfl) (equated σ (.param A₁) (written_eq t) (written_eq t))

theorem trans_use (σ : Parameter ["A"] → Ty E.H V) (θ : Supplied trans σ B Ω) :
    let s : T B Ω (σ A₁) := kernel! θ (0 : Fin 3)
    let t : T B Ω (σ A₁) := kernel! θ (1 : Fin 3)
    let u : T B Ω (σ A₁) := kernel! θ (2 : Fin 3)
    ((∀ p ∈ trans.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ trans.body.2)⟩) ↔
    (D ⟨Ω, hs, equal s t⟩ ∧ D ⟨Ω, hs, equal t u⟩ → D ⟨Ω, hs, equal s u⟩) := by
  intro s t u
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (equated σ (.param A₁) (written_eq s) (written_eq t)))
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (equated σ (.param A₁) (written_eq t) (written_eq u)))
  · exact .trans (by kernel_rfl) (equated σ (.param A₁) (written_eq s) (written_eq u))

theorem mkComb_use (σ : Parameter ["A", "B"] → Ty E.H V) (θ : Supplied mkComb σ B Ω) :
    let f : T B Ω (fn (σ A₂) (σ B₂)) := kernel! θ (0 : Fin 4)
    let g : T B Ω (fn (σ A₂) (σ B₂)) := kernel! θ (1 : Fin 4)
    let x : T B Ω (σ A₂) := kernel! θ (2 : Fin 4)
    let y : T B Ω (σ A₂) := kernel! θ (3 : Fin 4)
    ((∀ p ∈ mkComb.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ mkComb.body.2)⟩) ↔
    (D ⟨Ω, hs, equal f g⟩ ∧ D ⟨Ω, hs, equal x y⟩ → D ⟨Ω, hs, equal (Comb f x) (Comb g y)⟩) := by
  intro f g x y
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (equated σ (fn (.param A₂) (.param B₂)) (written_eq f) (written_eq g)))
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (equated σ (.param A₂) (written_eq x) (written_eq y)))
  · exact .trans (by kernel_rfl) (equated σ (.param B₂)
      (combined σ (.param A₂) (.param B₂) (written_eq f) (written_eq x))
      (combined σ (.param A₂) (.param B₂) (written_eq g) (written_eq y)))

theorem abs_use (σ : Parameter ["A", "B"] → Ty E.H V) (θ : Supplied abs σ B Ω) :
    let s : T B (σ A₂ :: Ω) (σ B₂) := kernel! θ (0 : Fin 2)
    let t : T B (σ A₂ :: Ω) (σ B₂) := kernel! θ (1 : Fin 2)
    ((∀ p ∈ abs.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ abs.body.2)⟩) ↔
    (D ⟨σ A₂ :: Ω, below (σ A₂) hs, equal s t⟩ → D ⟨Ω, hs, equal (Abs s) (Abs t)⟩) := by
  intro s t
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl) (query rfl (equated σ (.param B₂) (writtenAtVar_eq s) (writtenAtVar_eq t)))
  · exact .trans (by kernel_rfl) (equated σ (fn (.param A₂) (.param B₂))
      (abstracted σ (.param A₂) (.param B₂) (writtenAtVar_eq s)) (abstracted σ (.param A₂) (.param B₂) (writtenAtVar_eq t)))

theorem beta_use (σ : Parameter ["A", "B"] → Ty E.H V) (θ : Supplied beta σ B Ω) :
    let t : T B (σ A₂ :: Ω) (σ B₂) := kernel! θ (0 : Fin 2)
    let x : T B Ω (σ A₂) := kernel! θ (1 : Fin 2)
    ((∀ p ∈ beta.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ beta.body.2)⟩) ↔
    (True → D ⟨Ω, hs, equal (Comb (Abs t) x)
      (inst (S := ParametricSource.ParameterTerms (Terms E) B) t x)⟩) := by
  intro t x
  refine imp_congr forall_nil (conclusion_strict σ θ hs _ ?_)
  refine .trans (by kernel_rfl) (equated σ (.param B₂)
    (combined σ (.param A₂) (.param B₂) (abstracted σ (.param A₂) (.param B₂) (writtenAtVar_eq t)) (written_eq x))
    ((writtenAt_eq (written x) t).trans (congrArg (inst (S := ParametricSource.ParameterTerms (Terms E) B) t) (written_eq x))))

theorem eqMp_use (σ : Parameter [] → Ty E.H V) (θ : Supplied eqMp σ B Ω) :
    let p : T B Ω bool := kernel! θ (0 : Fin 2)
    let q : T B Ω bool := kernel! θ (1 : Fin 2)
    ((∀ p ∈ eqMp.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ eqMp.body.2)⟩) ↔
    (D ⟨Ω, hs, equal p q⟩ ∧ D ⟨Ω, hs, «theorem» p⟩ → D ⟨Ω, hs, «theorem» q⟩) := by
  intro p q
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (equated σ bool (written_eq p) (written_eq q)))
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (proved σ (written_eq p)))
  · exact .trans (by kernel_rfl) (proved σ (written_eq q))

theorem deductAntisym_use (σ : Parameter [] → Ty E.H V) (θ : Supplied deductAntisym σ B Ω) :
    let p : T B Ω bool := kernel! θ (0 : Fin 2)
    let q : T B Ω bool := kernel! θ (1 : Fin 2)
    ((∀ p ∈ deductAntisym.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ deductAntisym.body.2)⟩) ↔
    (D ⟨Ω, «theorem» q :: hs, «theorem» p⟩ ∧ D ⟨Ω, «theorem» p :: hs, «theorem» q⟩ →
      D ⟨Ω, hs, equal p q⟩) := by
  intro p q
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl)
      (query (congrArg₂ List.cons (proved σ (written_eq q)) (writtenHyps_eq hs)) (proved σ (written_eq p)))
  · exact .trans (by kernel_rfl)
      (query (congrArg₂ List.cons (proved σ (written_eq p)) (writtenHyps_eq hs)) (proved σ (written_eq q)))
  · exact .trans (by kernel_rfl) (equated σ bool (written_eq p) (written_eq q))
end

/-! ### The ten inferences -/

/-- A predicate on sequents of the page that contains the hypotheses and is closed under the ten
inferences, in ordinary terms. -/
structure Closed (D : Query (Judged E) B → Prop) : Prop where
  hypothesis : ∀ {Ω} {hs : Facts (Judged E) B Ω} {j}, j ∈ hs → D ⟨Ω, hs, j⟩
  mkEq : ∀ {Ω} (hs : Facts (Judged E) B Ω) {a} (s t : T B Ω a),
    D ⟨Ω, hs, equal s t⟩ → D ⟨Ω, hs, «theorem» (Comb (Comb (Equal a) s) t)⟩
  destEq : ∀ {Ω} (hs : Facts (Judged E) B Ω) {a} (s t : T B Ω a),
    D ⟨Ω, hs, «theorem» (Comb (Comb (Equal a) s) t)⟩ → D ⟨Ω, hs, equal s t⟩
  nonempty : ∀ {Ω} (hs : Facts (Judged E) B Ω) (a) (p : T B Ω bool),
    D ⟨a :: Ω, below a hs, «theorem» (weaken (S := ParametricSource.ParameterTerms (Terms E) B) p)⟩ →
      D ⟨Ω, hs, «theorem» p⟩
  refl : ∀ {Ω} (hs : Facts (Judged E) B Ω) {a} (t : T B Ω a), D ⟨Ω, hs, equal t t⟩
  trans : ∀ {Ω} (hs : Facts (Judged E) B Ω) {a} (s t u : T B Ω a),
    D ⟨Ω, hs, equal s t⟩ → D ⟨Ω, hs, equal t u⟩ → D ⟨Ω, hs, equal s u⟩
  mkComb : ∀ {Ω} (hs : Facts (Judged E) B Ω) {a b} (f g : T B Ω (fn a b)) (x y : T B Ω a),
    D ⟨Ω, hs, equal f g⟩ → D ⟨Ω, hs, equal x y⟩ → D ⟨Ω, hs, equal (Comb f x) (Comb g y)⟩
  abs : ∀ {Ω} (hs : Facts (Judged E) B Ω) {a b} (s t : T B (a :: Ω) b),
    D ⟨a :: Ω, below a hs, equal s t⟩ → D ⟨Ω, hs, equal (Abs s) (Abs t)⟩
  beta : ∀ {Ω} (hs : Facts (Judged E) B Ω) {a b} (t : T B (a :: Ω) b) (x : T B Ω a),
    D ⟨Ω, hs, equal (Comb (Abs t) x) (inst (S := ParametricSource.ParameterTerms (Terms E) B) t x)⟩
  eqMp : ∀ {Ω} (hs : Facts (Judged E) B Ω) (p q : T B Ω bool),
    D ⟨Ω, hs, equal p q⟩ → D ⟨Ω, hs, «theorem» p⟩ → D ⟨Ω, hs, «theorem» q⟩
  deductAntisym : ∀ {Ω} (hs : Facts (Judged E) B Ω) (p q : T B Ω bool),
    D ⟨Ω, «theorem» q :: hs, «theorem» p⟩ → D ⟨Ω, «theorem» p :: hs, «theorem» q⟩ →
      D ⟨Ω, hs, equal p q⟩

/-- **Being closed under the core is being closed under its ten inferences**, stated for terms. -/
theorem closed_iff :
    ((∀ {Γ} {hs : Facts (Judged E) B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩) ∧ ∀ r ∈ core E, r.Holds B C D) ↔
      Closed D := by
  constructor
  · rintro ⟨hypothesis, holds⟩
    simp only [core, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at holds
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := holds
    exact {
      hypothesis
      mkEq := fun hs a s t =>
        (mkEq_use hs (sortsAt ["A"] [a] rfl) (two (kernel! s) (kernel! t))).mp (h0 _ _ _ hs)
      destEq := fun hs a s t =>
        (destEq_use hs (sortsAt ["A"] [a] rfl) (two (kernel! s) (kernel! t))).mp (h1 _ _ _ hs)
      nonempty := fun hs a p =>
        (nonempty_use hs (sortsAt ["A"] [a] rfl) (one (kernel! p))).mp (h2 _ _ _ hs)
      refl := fun hs a t =>
        (refl_use hs (sortsAt ["A"] [a] rfl) (one (kernel! t))).mp (h3 _ _ _ hs) trivial
      trans := fun hs a s t u p q =>
        (trans_use hs (sortsAt ["A"] [a] rfl) (three (kernel! s) (kernel! t) (kernel! u))).mp (h4 _ _ _ hs) ⟨p, q⟩
      mkComb := fun hs a b f g x y p q =>
        (mkComb_use hs (sortsAt ["A", "B"] [a, b] rfl)
          (four (kernel! f) (kernel! g) (kernel! x) (kernel! y))).mp (h5 _ _ _ hs) ⟨p, q⟩
      abs := fun hs a b s t =>
        (abs_use hs (sortsAt ["A", "B"] [a, b] rfl) (two (kernel! s) (kernel! t))).mp (h6 _ _ _ hs)
      beta := fun hs a b t x =>
        (beta_use hs (sortsAt ["A", "B"] [a, b] rfl) (two (kernel! t) (kernel! x))).mp (h7 _ _ _ hs) trivial
      eqMp := fun hs p q e h =>
        (eqMp_use hs (sortsAt [] [] rfl) (two (kernel! p) (kernel! q))).mp (h8 _ _ _ hs) ⟨e, h⟩
      deductAntisym := fun hs p q f g =>
        (deductAntisym_use hs (sortsAt [] [] rfl) (two (kernel! p) (kernel! q))).mp (h9 _ _ _ hs) ⟨f, g⟩ }
  · intro closed
    refine ⟨closed.hypothesis, ?_⟩
    simp only [core, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ σ θ hs => (mkEq_use hs σ θ).mpr (closed.mkEq hs _ _),
      fun _ σ θ hs => (destEq_use hs σ θ).mpr (closed.destEq hs _ _),
      fun _ σ θ hs => (nonempty_use hs σ θ).mpr (closed.nonempty hs _ _),
      fun _ σ θ hs => (refl_use hs σ θ).mpr fun _ => closed.refl hs _,
      fun _ σ θ hs => (trans_use hs σ θ).mpr fun h => closed.trans hs _ _ _ h.1 h.2,
      fun _ σ θ hs => (mkComb_use hs σ θ).mpr fun h => closed.mkComb hs _ _ _ _ h.1 h.2,
      fun _ σ θ hs => (abs_use hs σ θ).mpr (closed.abs hs _ _),
      fun _ σ θ hs => (beta_use hs σ θ).mpr fun _ => closed.beta hs _ _,
      fun _ σ θ hs => (eqMp_use hs σ θ).mpr fun h => closed.eqMp hs _ _ h.1 h.2,
      fun _ σ θ hs => (deductAntisym_use hs σ θ).mpr fun h => closed.deductAntisym hs _ _ h.1 h.2⟩

/-- The inferences of a theory, as they are read, are the core's followed by these. -/
abbrev Extension.Reads (E : Extension) (further : List (Reading (signature E))) : Prop :=
  FamilyFormation.readings (signature E) = .ok (core E ++ further)

variable {further : List (Reading (signature E))}

/-- **What a theory derives**: the least set of sequents closed under the ten inferences of the core and
the theory's own. -/
theorem derives_iff (read : E.Reads further) (q : Query (Judged E) B) :
    FamilyFormation.Derives (signature E) B C q ↔
      ∀ D : Query (Judged E) B → Prop, Closed D → (∀ r ∈ further, r.Holds B C D) → D q := by
  rw [FamilyFormation.derives_iff_readings read B C q]
  constructor
  · intro least D closed holds
    have parts := (closed_iff (C := C)).mpr closed
    exact least D parts.1 (List.forall_mem_append.mpr ⟨parts.2, holds⟩)
  · intro least D hypothesis holds
    have parts := List.forall_mem_append.mp holds
    exact least D (closed_iff.mp ⟨hypothesis, parts.1⟩) parts.2

theorem derives_parts (read : E.Reads further) :
    Closed (FamilyFormation.Derives (signature E) B C) ∧
      ∀ r ∈ further, r.Holds B C (FamilyFormation.Derives (signature E) B C) := by
  have parts := (FamilyFormation.closed_iff_readings read B C _).mp (FamilyFormation.closedOf_derives _ B C _)
  have holds := List.forall_mem_append.mp parts.2
  exact ⟨closed_iff.mp ⟨parts.1, holds.1⟩, holds.2⟩

theorem derives_closed (read : E.Reads further) : Closed (FamilyFormation.Derives (signature E) B C) :=
  (derives_parts read).1

/-! ## Derived rules -/

namespace Closed
variable {D : Query (Judged E) B → Prop} (closed : Closed D) {hs : Facts (Judged E) B Ω}
include closed

omit [DecidableEq V] in
/-- SYM: from `s ≡ t` follows `t ≡ s`. -/
theorem symm {a : Ty E.H V} {s t : T B Ω a} (h : D ⟨Ω, hs, equal s t⟩) : D ⟨Ω, hs, equal t s⟩ :=
  closed.destEq hs t s (closed.eqMp hs _ _
    (closed.mkComb hs _ _ _ _ (closed.mkComb hs _ _ _ _ (closed.refl hs (Equal a)) h) (closed.refl hs s))
    (closed.mkEq hs s s (closed.refl hs s)))

omit [DecidableEq V] in
/-- PROVE_HYP: a hypothesis that is a theorem is not needed. -/
theorem proveHyp {p q : T B Ω bool} (h : D ⟨Ω, «theorem» q :: hs, «theorem» p⟩)
    (weaker : D ⟨Ω, «theorem» p :: hs, «theorem» q⟩) (proved : D ⟨Ω, hs, «theorem» q⟩) : D ⟨Ω, hs, «theorem» p⟩ :=
  closed.eqMp hs q p (closed.symm (closed.deductAntisym hs p q h weaker)) proved
end Closed

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
