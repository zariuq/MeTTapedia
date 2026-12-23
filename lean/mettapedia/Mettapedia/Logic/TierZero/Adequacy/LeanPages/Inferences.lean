module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPages.Page

/-!
# What the inferences of Lean's core page say

An inference of a definition is applied by supplying terms for its unknowns. The general semantics does this by a change
of sorts and a substitution. Here the result is computed for the eleven inferences of the page: which sequents are the
premises, and which is the conclusion.

`derives_iff` is the outcome: with any further inferences, the derivable sequents are the least set that contains the
hypotheses and is closed under the eleven inferences (`Closed`) and the further ones, written with the page's own
operations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Requires supply unit empty)
open SortInstantiation (atContext)
open FamilyFormation (Reading two three four forall_one forall_two forall_three written_eq writtenAt_eq
  writtenAtVar_eq writtenBelow_eq writtenHyps_eq below query conclusion_strict premise_strict Instances DerivesWith)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

/-- Values for five or six unknowns. -/
def five {P : Fin 5 → Type} (x : P 0) (y : P 1) (z : P 2) (u : P 3) (v : P 4) : ∀ i, P i :=
  fun | 0 => x | 1 => y | 2 => z | 3 => u | 4 => v
def six {P : Fin 6 → Type} (x : P 0) (y : P 1) (z : P 2) (u : P 3) (v : P 4) (w : P 5) : ∀ i, P i :=
  fun | 0 => x | 1 => y | 2 => z | 3 => u | 4 => v | 5 => w

/-- The unknowns of a reading, supplied at sorts. -/
abbrev Supplied (r : Reading signature) (σ : Parameter r.names → Ty H V) (B : Frame (Constructor.signature Terms V))
    (Ω : List (Ty H V)) :=
  OpenAssignment ((SortInstantiation.change Terms Judged σ).frame (ParametricSource.frame r.scope)).arity B.arity Ω

/-! ## Operations at any choice of sort arguments

An operation carries its sort arguments as a function on the parameter names of its declaration. There are none here,
but after a change of sorts the function is written differently. -/

section
variable {U : Type} {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty H U)}

theorem sorts_none (τ : Parameter [] → Ty H U) : τ = noSorts :=
  funext fun ⟨_, mem⟩ => absurd mem List.not_mem_nil

section
variable (τ : Parameter [] → Ty H U)

def levelZeroAt : T F Γ level := .op (.inl ⟨.declared ⟨.inl (0 : Fin 13), τ⟩, rfl⟩) .nil
def levelSuccAt (l : T F Γ level) : T F Γ level := .op (.inl ⟨.declared ⟨.inl (1 : Fin 13), τ⟩, rfl⟩) (.cons l .nil)
def levelIMaxAt (l m : T F Γ level) : T F Γ level :=
  .op (.inl ⟨.declared ⟨.inl (3 : Fin 13), τ⟩, rfl⟩) (.cons l (.cons m .nil))
def sortAt (l : T F Γ level) : T F Γ expr := .op (.inl ⟨.declared ⟨.inl (8 : Fin 13), τ⟩, rfl⟩) (.cons l .nil)
def appAt (f a : T F Γ expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (10 : Fin 13), τ⟩, rfl⟩) (.cons f (.cons a .nil))
def lamAt (A : T F Γ expr) (b : T F (expr :: Γ) expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (11 : Fin 13), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], expr), ([expr], expr)] Γ from
      .cons (bs := []) A (.cons b .nil))
def piAt (A : T F Γ expr) (P : T F (expr :: Γ) expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (12 : Fin 13), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], expr), ([expr], expr)] Γ from
      .cons (bs := []) A (.cons P .nil))
def equalAt (e f A : T F Γ expr) : J F Γ := ⟨⟨.inl (0 : Fin 3), τ⟩, .cons e (.cons f (.cons A .nil))⟩
def lookupAt (x A : T F Γ expr) : J F Γ := ⟨⟨.inl (1 : Fin 3), τ⟩, .cons x (.cons A .nil)⟩
def sameLevelAt (l m : T F Γ level) : J F Γ := ⟨⟨.inl (2 : Fin 3), τ⟩, .cons l (.cons m .nil)⟩
end

/-- The sort arguments of an operation without sort parameters, after a change of sorts. -/
abbrev image {P : Type} (σ : P → Ty H U) : Parameter [] → Ty H U := fun x => (noSorts x).subst σ

/-! The operations of an inference after a change of sorts, with their parts computed. -/

section
variable {P : Type} (σ : P → Ty H U)

theorem levelZero_at : levelZeroAt (F := F) (Γ := Γ) (image σ) = levelZero := by
  rw [sorts_none (image σ)]; kernel_rfl

theorem levelSucc_at {l l' : T F Γ level} (h : l = l') : levelSuccAt (image σ) l = levelSucc l' := by
  subst h; rw [sorts_none (image σ)]; kernel_rfl

theorem levelIMax_at {l l' m m' : T F Γ level} (h : l = l') (k : m = m') :
    levelIMaxAt (image σ) l m = levelIMax l' m' := by
  subst h k; rw [sorts_none (image σ)]; kernel_rfl

theorem sort_at {l l' : T F Γ level} (h : l = l') : sortAt (image σ) l = sort l' := by
  subst h; rw [sorts_none (image σ)]; kernel_rfl

theorem app_at {f f' a a' : T F Γ expr} (h : f = f') (k : a = a') : appAt (image σ) f a = app f' a' := by
  subst h k; rw [sorts_none (image σ)]; kernel_rfl

theorem lam_at {A A' : T F Γ expr} {b b' : T F (expr :: Γ) expr} (h : A = A') (k : b = b') :
    lamAt (image σ) A b = lam A' b' := by
  subst h k; rw [sorts_none (image σ)]; kernel_rfl

theorem pi_at {A A' : T F Γ expr} {Q Q' : T F (expr :: Γ) expr} (h : A = A') (k : Q = Q') :
    piAt (image σ) A Q = pi A' Q' := by
  subst h k; rw [sorts_none (image σ)]; kernel_rfl

theorem equal_at {e e' f f' A A' : T F Γ expr} (h : e = e') (k : f = f') (m : A = A') :
    equalAt (image σ) e f A = equal e' f' A' := by
  subst h k m; rw [sorts_none (image σ)]; kernel_rfl

theorem lookup_at {x x' A A' : T F Γ expr} (h : x = x') (k : A = A') : lookupAt (image σ) x A = lookup x' A' := by
  subst h k; rw [sorts_none (image σ)]; kernel_rfl

theorem sameLevel_at {l l' m m' : T F Γ level} (h : l = l') (k : m = m') :
    sameLevelAt (image σ) l m = sameLevel l' m' := by
  subst h k; rw [sorts_none (image σ)]; kernel_rfl
end
end

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

section
variable (hs : Facts Judged B Ω)

/-- The hypothesis `x ∈ A` for a new variable `x`, in front of the others. -/
def assuming (A : T B Ω expr) (hs : Facts Judged B Ω) : Facts Judged B (expr :: Ω) :=
  lookup (.var .zero) (weaken (S := ParametricSource.ParameterTerms Terms B) A) :: below expr hs

/-! ## Each inference at chosen terms -/

variable (C D) in
/-- The set `D` passes from the premises of an inference to its conclusion, at the chosen sorts and terms. -/
abbrev Passes (r : Reading signature) (σ : Parameter r.names → Ty H V) (θ : Supplied r σ B Ω) : Prop :=
  (∀ p ∈ r.body.1, Requires C σ θ D p (unit B) (empty B) hs) →
    D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ r.body.2)⟩

theorem variable_use (σ : Parameter [] → Ty H V) (θ : Supplied «variable» σ B Ω) :
    let x : T B Ω expr := kernel! θ (0 : Fin 2)
    let A : T B Ω expr := kernel! θ (1 : Fin 2)
    Passes C D hs «variable» σ θ ↔ (D ⟨Ω, hs, lookup x A⟩ → D ⟨Ω, hs, equal x x A⟩) := by
  intro x A
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (lookup_at σ (written_eq x) (written_eq A)))
  · exact .trans (by kernel_rfl) (equal_at σ (written_eq x) (written_eq x) (written_eq A))

theorem symmetry_use (σ : Parameter [] → Ty H V) (θ : Supplied symmetry σ B Ω) :
    let a : T B Ω expr := kernel! θ (0 : Fin 3)
    let b : T B Ω expr := kernel! θ (1 : Fin 3)
    let A : T B Ω expr := kernel! θ (2 : Fin 3)
    Passes C D hs symmetry σ θ ↔ (D ⟨Ω, hs, equal a b A⟩ → D ⟨Ω, hs, equal b a A⟩) := by
  intro a b A
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (equal_at σ (written_eq a) (written_eq b) (written_eq A)))
  · exact .trans (by kernel_rfl) (equal_at σ (written_eq b) (written_eq a) (written_eq A))

theorem transitivity_use (σ : Parameter [] → Ty H V) (θ : Supplied transitivity σ B Ω) :
    let a : T B Ω expr := kernel! θ (0 : Fin 4)
    let b : T B Ω expr := kernel! θ (1 : Fin 4)
    let c : T B Ω expr := kernel! θ (2 : Fin 4)
    let A : T B Ω expr := kernel! θ (3 : Fin 4)
    Passes C D hs transitivity σ θ ↔
      (D ⟨Ω, hs, equal a b A⟩ ∧ D ⟨Ω, hs, equal b c A⟩ → D ⟨Ω, hs, equal a c A⟩) := by
  intro a b c A
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (equal_at σ (written_eq a) (written_eq b) (written_eq A)))
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (equal_at σ (written_eq b) (written_eq c) (written_eq A)))
  · exact .trans (by kernel_rfl) (equal_at σ (written_eq a) (written_eq c) (written_eq A))

theorem universes_use (σ : Parameter [] → Ty H V) (θ : Supplied universes σ B Ω) :
    let l : T B Ω level := kernel! θ (0 : Fin 2)
    let m : T B Ω level := kernel! θ (1 : Fin 2)
    Passes C D hs universes σ θ ↔
      (D ⟨Ω, hs, sameLevel l m⟩ → D ⟨Ω, hs, equal (sort l) (sort m) (sort (levelSucc l))⟩) := by
  intro l m
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (sameLevel_at σ (written_eq l) (written_eq m)))
  · exact .trans (by kernel_rfl) (equal_at σ (sort_at σ (written_eq l)) (sort_at σ (written_eq m))
      (sort_at σ (levelSucc_at σ (written_eq l))))

theorem application_use (σ : Parameter [] → Ty H V) (θ : Supplied application σ B Ω) :
    let f : T B Ω expr := kernel! θ (0 : Fin 6)
    let g : T B Ω expr := kernel! θ (1 : Fin 6)
    let a : T B Ω expr := kernel! θ (2 : Fin 6)
    let c : T B Ω expr := kernel! θ (3 : Fin 6)
    let A : T B Ω expr := kernel! θ (4 : Fin 6)
    let P : T B (expr :: Ω) expr := kernel! θ (5 : Fin 6)
    Passes C D hs application σ θ ↔
      (D ⟨Ω, hs, equal f g (pi A P)⟩ ∧ D ⟨Ω, hs, equal a c A⟩ →
        D ⟨Ω, hs, equal (app f a) (app g c) (inst (S := ParametricSource.ParameterTerms Terms B) P a)⟩) := by
  intro f g a c A P
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs)
      (equal_at σ (written_eq f) (written_eq g) (pi_at σ (written_eq A) (writtenAtVar_eq P))))
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (equal_at σ (written_eq a) (written_eq c) (written_eq A)))
  · exact .trans (by kernel_rfl) (equal_at σ (app_at σ (written_eq f) (written_eq a))
      (app_at σ (written_eq g) (written_eq c)) ((writtenAt_eq (FamilyFormation.written a) P).trans
        (congrArg (inst (S := ParametricSource.ParameterTerms Terms B) P) (written_eq a))))

omit [DecidableEq V] in
theorem assuming_at (σ : Parameter [] → Ty H V) {A A' : T B (expr :: Ω) expr} {A₀ : T B Ω expr}
    (h : A = A') (k : A' = weaken (S := ParametricSource.ParameterTerms Terms B) A₀) :
    lookupAt (image σ) (.var .zero) A :: below expr hs = assuming A₀ hs :=
  congrArg (· :: below expr hs) (lookup_at σ rfl (h.trans k))

theorem abstraction_use (σ : Parameter [] → Ty H V) (θ : Supplied abstraction σ B Ω) :
    let A : T B Ω expr := kernel! θ (0 : Fin 6)
    let A' : T B Ω expr := kernel! θ (1 : Fin 6)
    let u : T B Ω level := kernel! θ (2 : Fin 6)
    let b : T B (expr :: Ω) expr := kernel! θ (3 : Fin 6)
    let d : T B (expr :: Ω) expr := kernel! θ (4 : Fin 6)
    let P : T B (expr :: Ω) expr := kernel! θ (5 : Fin 6)
    Passes C D hs abstraction σ θ ↔
      (D ⟨Ω, hs, equal A A' (sort u)⟩ ∧ D ⟨expr :: Ω, assuming A hs, equal b d P⟩ →
        D ⟨Ω, hs, equal (lam A b) (lam A' d) (pi A P)⟩) := by
  intro A A' u b d P
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (equal_at σ (written_eq A) (written_eq A') (sort_at σ (written_eq u))))
  · exact .trans (by kernel_rfl) (query (assuming_at hs σ rfl (writtenBelow_eq expr A))
      (equal_at σ (writtenAtVar_eq b) (writtenAtVar_eq d) (writtenAtVar_eq P)))
  · exact .trans (by kernel_rfl) (equal_at σ (lam_at σ (written_eq A) (writtenAtVar_eq b))
      (lam_at σ (written_eq A') (writtenAtVar_eq d)) (pi_at σ (written_eq A) (writtenAtVar_eq P)))

theorem product_use (σ : Parameter [] → Ty H V) (θ : Supplied product σ B Ω) :
    let A : T B Ω expr := kernel! θ (0 : Fin 6)
    let A' : T B Ω expr := kernel! θ (1 : Fin 6)
    let u : T B Ω level := kernel! θ (2 : Fin 6)
    let v : T B Ω level := kernel! θ (3 : Fin 6)
    let b : T B (expr :: Ω) expr := kernel! θ (4 : Fin 6)
    let d : T B (expr :: Ω) expr := kernel! θ (5 : Fin 6)
    Passes C D hs product σ θ ↔
      (D ⟨Ω, hs, equal A A' (sort u)⟩ ∧
          D ⟨expr :: Ω, assuming A hs, equal b d (sort (weaken (S := ParametricSource.ParameterTerms Terms B) v))⟩ →
        D ⟨Ω, hs, equal (pi A b) (pi A' d) (sort (levelIMax u v))⟩) := by
  intro A A' u v b d
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (equal_at σ (written_eq A) (written_eq A') (sort_at σ (written_eq u))))
  · exact .trans (by kernel_rfl) (query (assuming_at hs σ rfl (writtenBelow_eq expr A))
      (equal_at σ (writtenAtVar_eq b) (writtenAtVar_eq d) (sort_at σ (writtenBelow_eq expr v))))
  · exact .trans (by kernel_rfl) (equal_at σ (pi_at σ (written_eq A) (writtenAtVar_eq b))
      (pi_at σ (written_eq A') (writtenAtVar_eq d)) (sort_at σ (levelIMax_at σ (written_eq u) (written_eq v))))

theorem conversion_use (σ : Parameter [] → Ty H V) (θ : Supplied conversion σ B Ω) :
    let A : T B Ω expr := kernel! θ (0 : Fin 5)
    let A' : T B Ω expr := kernel! θ (1 : Fin 5)
    let u : T B Ω level := kernel! θ (2 : Fin 5)
    let e : T B Ω expr := kernel! θ (3 : Fin 5)
    let f : T B Ω expr := kernel! θ (4 : Fin 5)
    Passes C D hs conversion σ θ ↔
      (D ⟨Ω, hs, equal A A' (sort u)⟩ ∧ D ⟨Ω, hs, equal e f A⟩ → D ⟨Ω, hs, equal e f A'⟩) := by
  intro A A' u e f
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (equal_at σ (written_eq A) (written_eq A') (sort_at σ (written_eq u))))
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (equal_at σ (written_eq e) (written_eq f) (written_eq A)))
  · exact .trans (by kernel_rfl) (equal_at σ (written_eq e) (written_eq f) (written_eq A'))

theorem beta_use (σ : Parameter [] → Ty H V) (θ : Supplied beta σ B Ω) :
    let A : T B Ω expr := kernel! θ (0 : Fin 4)
    let e : T B (expr :: Ω) expr := kernel! θ (1 : Fin 4)
    let P : T B (expr :: Ω) expr := kernel! θ (2 : Fin 4)
    let a : T B Ω expr := kernel! θ (3 : Fin 4)
    Passes C D hs beta σ θ ↔
      (D ⟨expr :: Ω, assuming A hs, equal e e P⟩ ∧ D ⟨Ω, hs, equal a a A⟩ →
        D ⟨Ω, hs, equal (app (lam A e) a) (inst (S := ParametricSource.ParameterTerms Terms B) e a)
          (inst (S := ParametricSource.ParameterTerms Terms B) P a)⟩) := by
  intro A e P a
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl) (query (assuming_at hs σ rfl (writtenBelow_eq expr A))
      (equal_at σ (writtenAtVar_eq e) (writtenAtVar_eq e) (writtenAtVar_eq P)))
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (equal_at σ (written_eq a) (written_eq a) (written_eq A)))
  · exact .trans (by kernel_rfl) (equal_at σ
      (app_at σ (lam_at σ (written_eq A) (writtenAtVar_eq e)) (written_eq a))
      ((writtenAt_eq (FamilyFormation.written a) e).trans
        (congrArg (inst (S := ParametricSource.ParameterTerms Terms B) e) (written_eq a)))
      ((writtenAt_eq (FamilyFormation.written a) P).trans
        (congrArg (inst (S := ParametricSource.ParameterTerms Terms B) P) (written_eq a))))

theorem eta_use (σ : Parameter [] → Ty H V) (θ : Supplied eta σ B Ω) :
    let e : T B Ω expr := kernel! θ (0 : Fin 3)
    let A : T B Ω expr := kernel! θ (1 : Fin 3)
    let P : T B (expr :: Ω) expr := kernel! θ (2 : Fin 3)
    Passes C D hs eta σ θ ↔
      (D ⟨Ω, hs, equal e e (pi A P)⟩ → D ⟨Ω, hs, equal
        (lam A (app (weaken (S := ParametricSource.ParameterTerms Terms B) e) (.var .zero))) e (pi A P)⟩) := by
  intro e A P
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs)
      (equal_at σ (written_eq e) (written_eq e) (pi_at σ (written_eq A) (writtenAtVar_eq P))))
  · exact .trans (by kernel_rfl) (equal_at σ
      (lam_at σ (written_eq A) (app_at σ (writtenBelow_eq expr e) (rfl : (.var .zero : T B (expr :: Ω) expr) = _)))
      (written_eq e) (pi_at σ (written_eq A) (writtenAtVar_eq P)))

theorem irrelevance_use (σ : Parameter [] → Ty H V) (θ : Supplied irrelevance σ B Ω) :
    let p : T B Ω expr := kernel! θ (0 : Fin 3)
    let h : T B Ω expr := kernel! θ (1 : Fin 3)
    let k : T B Ω expr := kernel! θ (2 : Fin 3)
    Passes C D hs irrelevance σ θ ↔
      (D ⟨Ω, hs, equal p p (sort levelZero)⟩ ∧ D ⟨Ω, hs, equal h h p⟩ ∧ D ⟨Ω, hs, equal k k p⟩ →
        D ⟨Ω, hs, equal h k p⟩) := by
  intro p h k
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
      (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (equal_at σ (written_eq p) (written_eq p) (sort_at σ (levelZero_at σ))))
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (equal_at σ (written_eq h) (written_eq h) (written_eq p)))
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (equal_at σ (written_eq k) (written_eq k) (written_eq p)))
  · exact .trans (by kernel_rfl) (equal_at σ (written_eq h) (written_eq k) (written_eq p))
end

/-! ## The page as closure conditions -/

/-- A set of sequents that contains the hypotheses and is closed under the eleven inferences of the page, in ordinary
terms. -/
structure Closed (D : Query Judged B → Prop) : Prop where
  hypothesis : ∀ {Ω} {hs : Facts Judged B Ω} {j}, j ∈ hs → D ⟨Ω, hs, j⟩
  «variable» : ∀ {Ω} {hs : Facts Judged B Ω} {x A : T B Ω expr}, D ⟨Ω, hs, lookup x A⟩ → D ⟨Ω, hs, equal x x A⟩
  symmetry : ∀ {Ω} {hs : Facts Judged B Ω} {a b A : T B Ω expr},
    D ⟨Ω, hs, equal a b A⟩ → D ⟨Ω, hs, equal b a A⟩
  transitivity : ∀ {Ω} {hs : Facts Judged B Ω} {a b c A : T B Ω expr},
    D ⟨Ω, hs, equal a b A⟩ → D ⟨Ω, hs, equal b c A⟩ → D ⟨Ω, hs, equal a c A⟩
  universes : ∀ {Ω} {hs : Facts Judged B Ω} {l m : T B Ω level},
    D ⟨Ω, hs, sameLevel l m⟩ → D ⟨Ω, hs, equal (sort l) (sort m) (sort (levelSucc l))⟩
  application : ∀ {Ω} {hs : Facts Judged B Ω} {f g a c A : T B Ω expr} {P : T B (expr :: Ω) expr},
    D ⟨Ω, hs, equal f g (pi A P)⟩ → D ⟨Ω, hs, equal a c A⟩ →
      D ⟨Ω, hs, equal (app f a) (app g c) (inst (S := ParametricSource.ParameterTerms Terms B) P a)⟩
  abstraction : ∀ {Ω} {hs : Facts Judged B Ω} {A A' : T B Ω expr} {u : T B Ω level} {b d P : T B (expr :: Ω) expr},
    D ⟨Ω, hs, equal A A' (sort u)⟩ → D ⟨expr :: Ω, assuming A hs, equal b d P⟩ →
      D ⟨Ω, hs, equal (lam A b) (lam A' d) (pi A P)⟩
  product : ∀ {Ω} {hs : Facts Judged B Ω} {A A' : T B Ω expr} {u v : T B Ω level} {b d : T B (expr :: Ω) expr},
    D ⟨Ω, hs, equal A A' (sort u)⟩ →
      D ⟨expr :: Ω, assuming A hs, equal b d (sort (weaken (S := ParametricSource.ParameterTerms Terms B) v))⟩ →
        D ⟨Ω, hs, equal (pi A b) (pi A' d) (sort (levelIMax u v))⟩
  conversion : ∀ {Ω} {hs : Facts Judged B Ω} {A A' : T B Ω expr} {u : T B Ω level} {e f : T B Ω expr},
    D ⟨Ω, hs, equal A A' (sort u)⟩ → D ⟨Ω, hs, equal e f A⟩ → D ⟨Ω, hs, equal e f A'⟩
  beta : ∀ {Ω} {hs : Facts Judged B Ω} {A : T B Ω expr} {e P : T B (expr :: Ω) expr} {a : T B Ω expr},
    D ⟨expr :: Ω, assuming A hs, equal e e P⟩ → D ⟨Ω, hs, equal a a A⟩ →
      D ⟨Ω, hs, equal (app (lam A e) a) (inst (S := ParametricSource.ParameterTerms Terms B) e a)
        (inst (S := ParametricSource.ParameterTerms Terms B) P a)⟩
  eta : ∀ {Ω} {hs : Facts Judged B Ω} {e A : T B Ω expr} {P : T B (expr :: Ω) expr},
    D ⟨Ω, hs, equal e e (pi A P)⟩ → D ⟨Ω, hs, equal
      (lam A (app (weaken (S := ParametricSource.ParameterTerms Terms B) e) (.var .zero))) e (pi A P)⟩
  irrelevance : ∀ {Ω} {hs : Facts Judged B Ω} {p h k : T B Ω expr},
    D ⟨Ω, hs, equal p p (sort levelZero)⟩ → D ⟨Ω, hs, equal h h p⟩ → D ⟨Ω, hs, equal k k p⟩ →
      D ⟨Ω, hs, equal h k p⟩

/-- **Being closed under the page is being closed under its eleven inferences**, stated for terms. -/
theorem closed_iff :
    ((∀ {Γ} {hs : Facts Judged B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩) ∧ ∀ r ∈ inferences, r.Holds B C D) ↔ Closed D := by
  constructor
  · rintro ⟨hypothesis, holds⟩
    simp only [inferences, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at holds
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := holds
    exact {
      hypothesis
      «variable» := fun {_ hs x A} =>
        (variable_use hs noSorts (two (kernel! x) (kernel! A))).mp (h1 _ _ _ hs)
      symmetry := fun {_ hs a b A} =>
        (symmetry_use hs noSorts (three (kernel! a) (kernel! b) (kernel! A))).mp (h2 _ _ _ hs)
      transitivity := fun {_ hs a b c A} f g =>
        (transitivity_use hs noSorts (four (kernel! a) (kernel! b) (kernel! c) (kernel! A))).mp (h3 _ _ _ hs) ⟨f, g⟩
      universes := fun {_ hs l m} =>
        (universes_use hs noSorts (two (kernel! l) (kernel! m))).mp (h4 _ _ _ hs)
      application := fun {_ hs f g a c A P} k k' =>
        (application_use hs noSorts (six (kernel! f) (kernel! g) (kernel! a) (kernel! c) (kernel! A)
          (kernel! P))).mp (h5 _ _ _ hs) ⟨k, k'⟩
      abstraction := fun {_ hs A A' u b d P} k k' =>
        (abstraction_use hs noSorts (six (kernel! A) (kernel! A') (kernel! u) (kernel! b) (kernel! d)
          (kernel! P))).mp (h6 _ _ _ hs) ⟨k, k'⟩
      product := fun {_ hs A A' u v b d} k k' =>
        (product_use hs noSorts (six (kernel! A) (kernel! A') (kernel! u) (kernel! v) (kernel! b)
          (kernel! d))).mp (h7 _ _ _ hs) ⟨k, k'⟩
      conversion := fun {_ hs A A' u e f} k k' =>
        (conversion_use hs noSorts (five (kernel! A) (kernel! A') (kernel! u) (kernel! e) (kernel! f))).mp
          (h8 _ _ _ hs) ⟨k, k'⟩
      beta := fun {_ hs A e P a} k k' =>
        (beta_use hs noSorts (four (kernel! A) (kernel! e) (kernel! P) (kernel! a))).mp (h9 _ _ _ hs) ⟨k, k'⟩
      eta := fun {_ hs e A P} =>
        (eta_use hs noSorts (three (kernel! e) (kernel! A) (kernel! P))).mp (h10 _ _ _ hs)
      irrelevance := fun {_ hs p h k} f f' f'' =>
        (irrelevance_use hs noSorts (three (kernel! p) (kernel! h) (kernel! k))).mp (h11 _ _ _ hs) ⟨f, f', f''⟩ }
  · intro closed
    refine ⟨closed.hypothesis, ?_⟩
    simp only [inferences, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ σ θ hs => (variable_use hs σ θ).mpr closed.variable,
      fun _ σ θ hs => (symmetry_use hs σ θ).mpr closed.symmetry,
      fun _ σ θ hs => (transitivity_use hs σ θ).mpr fun h => closed.transitivity h.1 h.2,
      fun _ σ θ hs => (universes_use hs σ θ).mpr closed.universes,
      fun _ σ θ hs => (application_use hs σ θ).mpr fun h => closed.application h.1 h.2,
      fun _ σ θ hs => (abstraction_use hs σ θ).mpr fun h => closed.abstraction h.1 h.2,
      fun _ σ θ hs => (product_use hs σ θ).mpr fun h => closed.product h.1 h.2,
      fun _ σ θ hs => (conversion_use hs σ θ).mpr fun h => closed.conversion h.1 h.2,
      fun _ σ θ hs => (beta_use hs σ θ).mpr fun h => closed.beta h.1 h.2,
      fun _ σ θ hs => (eta_use hs σ θ).mpr closed.eta,
      fun _ σ θ hs => (irrelevance_use hs σ θ).mpr fun h => closed.irrelevance h.1 h.2.1 h.2.2⟩

/-- **What Lean's core page derives, together with further inferences**: the least set of sequents that is closed under
the eleven inferences and the further ones. -/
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

end Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core
