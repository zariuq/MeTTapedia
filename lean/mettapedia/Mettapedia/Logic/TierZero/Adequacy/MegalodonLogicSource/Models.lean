module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Environments
public import Mettapedia.Logic.HOL.ConstantSubstitutionSemantics

/-!
# Models of an environment

A Henkin model over the constants of an environment is a model of the environment when every defined constant has the
value of its definition and the known theorems are true, at all types (`Interprets`). The sequents that are true in it
are a logic of the environment (`Interprets.theory`). So what the page derives is true in every model
(`Interprets.of_derives`), and so is every statement for which the kernel accepts a proof (`Interprets.of_proved`). A
model in which a proposition is false shows that they do not prove it.

The types of a model can be empty.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL (Ctx ClosedTerm HenkinModel)

variable {d : Nat} {environment : Environment}

/-- Interpretations of the types and of the constants of an environment. -/
abbrev Interpretation (environment : Environment) (d : Nat) :=
  HenkinModel.{0, 0, 0} (Fin d ⊕ Nat) (Constant (d := d) environment)

/-- **A model of the environment**: definitions and known theorems hold, at all types. -/
structure Interprets (environment : Environment) (M : Interpretation environment d) : Prop where
  definition {a : Simple d} (c : Constant environment a) {b : Tm} {r : ClosedTerm (Constant environment) a} :
    c.head.body? environment = some b → Reads environment [] (c.types.map some) b r →
      M.denote r (fun v => nomatch v) = M.constDen c
  known {h : Name} {q : Tm} {σ : List (Simple d)} {s : ClosedTerm (Constant environment) .prop} :
    environment.lookupKnown? h = some (typeAlls σ.length q) → Reads environment σ [] q s → M.models s

/-- The sequents that are true in a model: the proposition holds for all values of the variables for which the
hypotheses hold. -/
def TrueIn (M : Interpretation environment d) : Sequents environment d := fun Δ hs s =>
  ∀ ρ : M.Valuation Δ, M.ValuationAdmissible ρ → (∀ h ∈ hs, (M.denote h ρ).down) → (M.denote s ρ).down

/-- A closed proposition has the same value whatever is written for its variables. -/
theorem models_of_denote {M : Interpretation environment d} {s : ClosedTerm (Constant environment) .prop}
    {ρ : M.Valuation []} (holds : (M.denote s ρ).down) : M.models s :=
  (congrArg ULift.down (M.denote_closed_valuation_eq s _ ρ)).mpr holds

namespace Interprets

variable {M : Interpretation environment d} (interprets : Interprets environment M) (checked : Checked environment)
include interprets checked

theorem denote_unfold : ∀ (k : Nat) {a : Simple d} (c : Constant environment a),
    M.denote (unfold k c) (fun v => nomatch v) = M.constDen c
  | 0, _, _ => rfl
  | k + 1, _, c => by
    cases body : c.head.body? environment with
    | none => rw [unfold_none (Constant.definition_none body)]; rfl
    | some t =>
      obtain ⟨r, reads⟩ := Constant.exists_definition checked c body
      rw [unfold_some (Constant.definition_eq body reads),
        HenkinModel.denote_substConst_of_constantAgreement (fun c => unfold k c) M
          (fun c => (M.denote_closed_valuation_eq _ _ _).trans (denote_unfold k c))]
      exact interprets.definition c body reads

/-- To replace defined constants does not change the value of a term. -/
theorem denote_expand {Δ : Ctx (Fin d ⊕ Nat)} {a : Simple d} (s : STerm environment Δ a) (ρ : M.Valuation Δ) :
    M.denote (expand s) ρ = M.denote s ρ :=
  HenkinModel.denote_substConst_of_constantAgreement _ M
    (fun c => (M.denote_closed_valuation_eq _ _ _).trans (interprets.denote_unfold checked _ c)) s ρ

/-- **What is true in a model of the environment is a logic of the environment.** -/
theorem theory : Theory environment (TrueIn M) where
  hypothesis mem := fun _ _ all => all _ mem
  conversion _ h conv := fun ρ admissible all => by
    have same := HOL.EtaConversion.denote_of_betaEtaConv M conv ρ
    rw [interprets.denote_expand checked, interprets.denote_expand checked] at same
    exact same ▸ h ρ admissible all
  proofLam _ h := fun ρ admissible all given => h ρ admissible (List.forall_mem_cons.mpr ⟨given, all⟩)
  proofApp h h' := fun ρ admissible all => h ρ admissible all (h' ρ admissible all)
  termLam h := fun ρ admissible all x inside => h (M.extend ρ x) (M.extend_admissible admissible inside) (by
    intro q mem
    obtain ⟨r, member, rfl⟩ := List.mem_map.mp mem
    rw [HOL.Soundness.denote_weaken]
    exact all r member)
  termApp {_ _ _ _ r} _ h := fun ρ admissible all =>
    (HOL.Soundness.denote_instantiate M r _ ρ).mpr (h ρ admissible all _ (M.denote_admissible admissible r))
  known found reads := fun ρ _ _ => by
    rw [HenkinModel.denote_weakenCtx]
    exact interprets.known found reads

/-- **What the page derives is true in every model of the environment.** -/
theorem of_derives {C : GuardedPremises.Interpretation (frame environment d)}
    {s : ClosedTerm (Constant environment) .prop} (pure : Pure s)
    (derived : PageDerives environment C ⟨[], [], «theorem» (onPage constants s)⟩) : M.models s :=
  models_of_denote ((presents checked C).holds returns_constants (interprets.theory checked) pure derived
    (fun v => nomatch v) (fun v => nomatch v) (by simp))

/-- **So is every statement for which the checker accepts a proof**, at all types. -/
theorem of_proved {q : Tm} {s : ClosedTerm (Constant environment) .prop} (reads : Reads environment (generic d) [] q s)
    (proved : HasProof environment (typeAlls d q)) : M.models s := by
  obtain ⟨_, _, arguments, accepted⟩ := proved
  exact models_of_denote ((interprets.theory checked).of_checkProof checked reads arguments accepted
    (fun v => nomatch v) (fun v => nomatch v) (by simp))

end Interprets

/-! ## The empty environment -/

/-- The empty environment has no constants. -/
theorem no_constants {a : Simple d} (c : Constant (d := d) {} a) : False := by
  obtain ⟨head, _, declared, _, _⟩ := c
  cases head with
  | named => cases declared
  | prim => simp [Head.type?] at declared

/-- The standard model over given types: `Prop` for the propositions, and all functions for the function types. -/
def standard (carriers : Fin d ⊕ Nat → Type 1) : Interpretation {} d :=
  .standard carriers fun c => (no_constants c).elim

theorem standard_interprets (carriers : Fin d ⊕ Nat → Type 1) : Interprets {} (standard carriers) where
  definition c := (no_constants c).elim
  known found := by cases found

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
