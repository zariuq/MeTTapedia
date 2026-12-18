module

public import Mettapedia.CategoryTheory.ObservationCongruence
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveContextualCategory
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputationExtension

/-!
# Operational observations over formed substitutions

Use the actual scoped programs with their native typing derivations.
Observing a program after every typed substitution is natural even if
running an open program now and then substituting into its results is
not. The interpretation retains order, branch, state and intent data.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedComputation

open _root_.CategoryTheory Opposite FormationSensitiveContextual
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers
open Mettapedia.CategoryTheory.ObservationPresheaf

variable {H O P S I : Type} {R : Rules H} {sig : OperationSignature H O}

structure Admitted (sig : OperationSignature H O) (Γ : Context R) where
  code : Code H O Γ.arity
  type : Tm H Γ.arity
  typed : Typing R sig Γ.raw code type

namespace Admitted

variable {Γ Δ Θ : Context R}

@[ext] theorem ext {x y : Admitted sig Γ} (code : x.code = y.code) (type : x.type = y.type) :
    x = y := by
  cases x
  cases y
  congr

def reindex (σ : Δ ⟶ Γ) (p : Admitted sig Γ) : Admitted sig Δ where
  code := p.code.substitute σ.substitution
  type := subst σ.substitution p.type
  typed := p.typed.substitute σ.typed

def programs (R : Rules H) (sig : OperationSignature H O) : (Context R)ᵒᵖ ⥤ Type where
  obj Γ := Admitted sig Γ.unop
  map f := TypeCat.ofHom (reindex f.unop)
  map_id Γ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ext (Code.substitute_ids _) (subst_ids _)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact ext (Code.substitute_comp _ _ _).symm (subst_subComp _ _ _).symm

abbrev Readings (S I : Type) (Γ : Context R) :=
  S → BranchTrace → List (WorldResult S (Tm H Γ.arity) I)

abbrev Handlers (H O S I : Type) :=
  ∀ n : ℕ, O → Tm H n → Program S (Tm H n) I

variable (handle : Handlers H O S I)

def evaluate (R : Rules H) (sig : OperationSignature H O) (handle : Handlers H O S I) :
    (Mettapedia.CategoryTheory.ObservationPresheaf.forget _).obj (programs R sig) ⟶
      Readings (R := R) S I :=
  fun Γ => TypeCat.ofHom (fun p s b => runWorldsAt (p.code.interpret (handle Γ.arity) ids) s b)

def behavior (R : Rules H) (sig : OperationSignature H O) (handle : Handlers H O S I) := represent (evaluate R sig handle)

theorem at_substitution (p : Admitted sig Γ) (σ : Δ ⟶ Γ) (s : S) (b : BranchTrace) :
    ((behavior R sig handle).app (op Γ) p).val Δ σ s b =
      runWorldsAt (Code.interpret (handle Δ.arity) σ.substitution p.code) s b := by
  change runWorldsAt (Code.interpret _ ids (p.code.substitute σ.substitution)) s b = _
  rw [Code.interpret_substitute, subComp_ids_left]

theorem behavior_iff (p q : Admitted sig Γ) :
    (behavior R sig handle).app (op Γ) p = (behavior R sig handle).app (op Γ) q ↔
      ∀ (Δ : Context R) (σ : Δ ⟶ Γ) s b,
        runWorldsAt (p.code.interpret (handle Δ.arity) σ.substitution) s b =
        runWorldsAt (q.code.interpret (handle Δ.arity) σ.substitution) s b := by
  rw [Subtype.ext_iff]
  constructor
  · intro eq Δ σ s b
    rw [← at_substitution, ← at_substitution, eq]
  · intro same
    funext Δ σ s b
    rw [at_substitution, at_substitution]
    exact same Δ σ s b

open Mettapedia.GSLT.Dynamics.ContextualWorldSequencing
variable {n m k : ℕ}

def Commutes (handle : Handlers H O S I) (τ : Sub H m k) : Prop :=
  ∀ op x s b, runWorldsAt (handle k op (subst τ x)) s b =
    (runWorldsAt (handle m op x) s b).map (WorldResult.mapAnswer (subst τ))

theorem run_subst {τ : Sub H m k} (stable : Commutes handle τ)
    (σ : Sub H n m) (p : Code H O n) (s : S) (b : BranchTrace) :
    runWorldsAt (p.interpret (handle k) (subComp τ σ)) s b =
      (runWorldsAt (p.interpret (handle m) σ) s b).map (WorldResult.mapAnswer (subst τ)) := by
  induction p generalizing s b with
  | returnValue x =>
    simp only [Code.interpret, runWorldsAt, List.map_cons, List.map_nil,
      WorldResult.mapAnswer, subst_subComp]
  | call op x =>
    simp only [Code.interpret, ← subst_subComp]
    exact stable ..
  | choose p q ip iq =>
    simp only [Code.interpret, runWorldsAt, ip, iq, List.map_append]
  | sequence p q ip iq | sequenceSigma p q ip iq =>
    simp only [Code.interpret, runWorldsAt_bind, runWorldsAt_map, ip, List.map_flatMap,
      List.flatMap_map, List.map_map, Function.comp_def, WorldResult.prependIntents,
      WorldResult.mapAnswer, ← subComp_consSub, iq, subst]

theorem run_subst_iff (τ : Sub H m k) :
    (∀ (p : Code H O m) s b, runWorldsAt (p.interpret (handle k) τ) s b =
      (runWorldsAt (p.interpret (handle m) ids) s b).map (WorldResult.mapAnswer (subst τ))) ↔
      Commutes handle τ := by
  constructor
  · intro test o x s b
    simpa only [Code.interpret, subst_ids] using test (.call o x) s b
  · intro stable p s b
    simpa only [subComp_ids_right] using run_subst handle stable ids p s b

/-- The measured result alone is sufficient when all allowed
substitutions commute with the external operations. -/
theorem present_suffices (p q : Admitted sig Γ)
    (stable : ∀ (Δ : Context R) (σ : Δ ⟶ Γ), Commutes handle σ.substitution)
    (same : evaluate R sig handle Γ p = evaluate R sig handle Γ q) :
    (behavior R sig handle).app (op Γ) p = (behavior R sig handle).app (op Γ) q := by
  rw [behavior_iff]
  intro Δ σ s b
  have eq := congrFun (congrFun same s) b
  rw [(run_subst_iff handle _).mpr (stable Δ σ), (run_subst_iff handle _).mpr (stable Δ σ)]
  exact congrArg (List.map _) eq

/-- A raw answer observer makes the context action faithful. Each
coordinate of the substitution is returned by a well-typed program;
no external operation needs to expose it. -/
theorem observed_iff_eq (R : Rules H) (sig : OperationSignature H O)
    {Δ Γ : Context R} (f g : Δ ⟶ Γ) (state : S) :
    observed (evaluate R sig handle) f g ↔ f = g := by
  constructor
  · intro h
    apply Hom.ext
    funext i
    let x : Admitted sig Γ := ⟨.returnValue (.var i), Γ.raw.lookup i, .returnValue (.var i)⟩
    have result := (observed_iff _ _ _).mp h x Δ (𝟙 Δ)
    rw [Category.id_comp, Category.id_comp] at result
    have one := congrFun (congrFun result state) []
    change runWorldsAt (Code.interpret (handle Δ.arity) ids (x.code.substitute f.substitution)) state [] =
      runWorldsAt (Code.interpret (handle Δ.arity) ids (x.code.substitute g.substitution)) state [] at one
    simpa only [x, Code.substitute, Code.interpret, subst_ids, subst, runWorldsAt,
      List.cons.injEq, WorldResult.mk.injEq, and_true, true_and] using one
  · rintro rfl
    exact (observed_iff _ _ _).mpr fun _ _ _ => rfl

/-- Even if the target is unrelated to the syntax category, its
context translation cannot identify different substitutions when a
natural implementation must report all raw results. -/
theorem faithful {D : Type*} [Category* D] (F : Context R ⥤ D)
    (Q : Dᵒᵖ ⥤ Type) (sem : programs R sig ⟶ F.op ⋙ Q)
    (decode : ∀ Γ, Q.obj (op (F.obj Γ)) → Readings (R := R) S I Γ)
    (correct : ∀ Γ (p : Admitted sig Γ), decode Γ (sem.app (op Γ) p) = evaluate R sig handle Γ p)
    (state : S) : F.Faithful where
  map_injective h := (observed_iff_eq handle R sig _ _ state).mp
    (necessary _ F Q sem decode correct h)

end Admitted
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedComputation
