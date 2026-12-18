module

public import Mettapedia.Languages.MM0.LeanLogic.ArenaStatement
public import Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge
public import Mettapedia.Languages.MM0.LeanLogic.UniverseSoundness
public import Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource

/-!
# Core-fragment derivation reconstructor over `LeanLogicSource` and admission license checker

Relation to `Spec.Check`: `Spec.Check` decides `TypedDefEq` with the extensions;
this reconstructor directly produces proof-relevant derivations in the single
authored Lean logic (`LeanHypothetical.Derives` = `Derivation ((LeanLogicSource.theory env U leanRows).signature weakening.wk)`)
for the core fragment only, and declines everything else with a named reason.

The reconstructor is untrusted: every produced derivation carries its own
`LeanHypothetical.Derives` witness, is provably covered by `ArenaStatement.citedAdmitted`
(`reconstructTheorem_allCited`, replacing any runtime citation check), and is compiled
through the `TMap` transport and independent MM0 verifiers. No dispatch on declaration
names occurs anywhere.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct

open Lean4Lean Kernel
open Mettapedia.TypeTheory.TelescopeJudgment (Sequent Var)
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (actJ)
open Mettapedia.Logic.TierZero.Adequacy
open Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.ApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ArenaStatement
open Mettapedia.Languages.MM0.LeanLogic.AlphaSoundness
open Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge

/-- Human-readable formatting of a `VLevel` for decline diagnostics. -/
def formatLevel : VLevel → String
  | .zero => "0"
  | .succ .zero => "1"
  | .succ (.succ .zero) => "2"
  | .succ l => s!"succ({formatLevel l})"
  | .max l₁ l₂ => s!"max({formatLevel l₁}, {formatLevel l₂})"
  | .imax l₁ l₂ => s!"imax({formatLevel l₁}, {formatLevel l₂})"
  | .param i => s!"u_{i}"

/-- Find a small witness valuation where `u.eval vals ≠ 0` for diagnostic reporting. -/
def findNonZeroValuation (U : Nat) (u : VLevel) : Option (List Nat) :=
  let zeros := List.replicate U 0
  if u.eval zeros != 0 then some zeros
  else
    let ones := List.replicate U 1
    if u.eval ones != 0 then some ones
    else
      (List.range U).findSome? fun i =>
        let v := (List.range U).map fun j => if j == i then 1 else 0
        if u.eval v != 0 then some v else none

/-- Named decline reasons for inputs outside the core fragment or fuel budget. -/
inductive Decline where
  | unsupported (feature : String)
  | fuelExhausted (stage : String)
  | notConvertible (reason : String)
  | unknownConstant (name : Lean.Name)
  | levelArityMismatch (name : Lean.Name) (expected got : Nat)
  | unboundVariable (index depth : Nat)
  | formationNotEstablished (sortDesc : String) (witnessValuation : Option (List Nat))
  | illTyped (reason : String)
  deriving Repr

def Decline.toString : Decline → String
  | .unsupported f => s!"unsupported feature: {f}"
  | .fuelExhausted s => s!"search fuel exhausted in {s}"
  | .notConvertible r => s!"not convertible in core fragment: {r}"
  | .unknownConstant n => s!"undeclared constant '{n}'"
  | .levelArityMismatch n e g => s!"universe level arity mismatch for '{n}': expected {e}, got {g}"
  | .unboundVariable i d => s!"bound variable index {i} out of scope at depth {d}"
  | .formationNotEstablished u (some v) =>
      s!"formation not established: type has sort {u}, u ≉ 0 at valuation {v}"
  | .formationNotEstablished u none =>
      s!"formation not established: type has sort {u}, u ≉ 0"
  | .illTyped r => s!"typing reconstruction failed: {r}"

/-! ## Cited-fact coverage on `LeanHypothetical.Derives` -/

/-- Every constant or definitional equation invoked in a `LeanHypothetical.Derives`
(`LeanLogicSource.theory`) derivation appears in `hs` in binder-apart form. -/
def AllCitedInFacts {env : VEnv} {U : Nat} (hs : List Term) :
    {p : Sequent (Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.judgments model leanDecls)} →
    LeanHypothetical.Derives env U p → Prop
  | _, .node (.inl _) _ => True
  | _, .node (.inr ⟨.inl _, _⟩) prems => ∀ s, AllCitedInFacts hs (prems s)
  | _, .node (.inr ⟨.inr (.const c _), ⟨(ci, _, _), _⟩⟩) _ =>
      declarationApart c ci ∈ hs
  | _, .node (.inr ⟨.inr (.defeq _), ⟨(df, _), _⟩⟩) _ =>
      equationApart df ∈ hs
  | _, .node (.inr ⟨.inr .level, _⟩) _ => True

theorem allCited_cast {env : VEnv} {U : Nat} {hs : List Term}
    {p q : Sequent (Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.judgments model leanDecls)}
    (h : p = q) (d : LeanHypothetical.Derives env U p) :
    AllCitedInFacts hs (cast (congrArg (LeanHypothetical.Derives env U) h) d) ↔
      AllCitedInFacts hs d := by
  subst h
  exact Iff.rfl

theorem allCited_eq_rec_concl {env : VEnv} {U : Nat} {hs : List Term}
    {n : Nat} {H : List LJ} {e₁ e₂ T₁ T₂ : VExpr}
    (h : T₁ = T₂) (d : LeanHypothetical.Derives env U ⟨n, H, eqJ e₁ e₂ T₁⟩) :
    AllCitedInFacts hs (h ▸ d : LeanHypothetical.Derives env U ⟨n, H, eqJ e₁ e₂ T₂⟩) ↔
      AllCitedInFacts hs d := by
  subst h
  exact Iff.rfl

theorem allCited_premiseD {env : VEnv} {U : Nat} {hs : List Term}
    {n : ℕ} {H : List LJ} {j : LJ} (o : Fin leanRows.length)
    (i : Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.Instance model leanDecls leanRows[o] j)
    (s : Fin (Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.slots leanRows[o]).length)
    {n' : ℕ} {H' : List LJ} {j' : LJ}
    (hv : Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.contexts.extAll n
      (((Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.slots leanRows[o])[s].scope.map Prod.snd).reverse) = n')
    (hh : ((leanJudgments env U).hypothesis (judgment := ⟨n, H, j⟩) (.inr ⟨.inl o, i⟩) s).hyps = H')
    (hr : Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.readCall model leanDecls
      (Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.names
        (Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.slots leanRows[o])[s].scope)
      i.assign
      (Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.slots leanRows[o])[s].call = some j')
    (d : LeanHypothetical.Derives env U ⟨n', H', j'⟩) :
    AllCitedInFacts hs (premiseD o i s hv hh hr d) ↔ AllCitedInFacts hs d :=
  allCited_cast (hyp_eq o i s hv hh hr).symm d

theorem allCited_varD {env : VEnv} {U n : Nat} {Γ : List VExpr} {hs : List Term}
    {i : Nat} {A : VExpr} (x : Var (hyps Γ) (lookupJ (.bvar i) A)) :
    AllCitedInFacts hs (varD (env := env) (U := U) (n := n) x) := by
  intro s
  match s with
  | ⟨0, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr trivial
  | ⟨k + 1, h⟩ => exact absurd (show k + 1 < 1 from h) (by omega)

theorem allCited_symmD {env : VEnv} {U n : Nat} {Γ : List VExpr} {hs : List Term}
    {a b T : VExpr} {d : LeanHypothetical.Derives env U ⟨n, hyps Γ, eqJ a b T⟩}
    (hd : AllCitedInFacts hs d) :
    AllCitedInFacts hs (symmD d) := by
  intro s
  match s with
  | ⟨0, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr hd
  | ⟨k + 1, h⟩ => exact absurd (show k + 1 < 1 from h) (by omega)

theorem allCited_transD {env : VEnv} {U n : Nat} {Γ : List VExpr} {hs : List Term}
    {a b c T : VExpr}
    {d0 : LeanHypothetical.Derives env U ⟨n, hyps Γ, eqJ a b T⟩}
    {d1 : LeanHypothetical.Derives env U ⟨n, hyps Γ, eqJ b c T⟩}
    (h0 : AllCitedInFacts hs d0) (h1 : AllCitedInFacts hs d1) :
    AllCitedInFacts hs (transD d0 d1) := by
  intro s
  match s with
  | ⟨0, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr h0
  | ⟨1, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr h1
  | ⟨k + 2, h⟩ => exact absurd (show k + 2 < 2 from h) (by omega)

theorem allCited_levelD {env : VEnv} {U n : Nat} {H : List LJ} {hs : List Term}
    {l l' : VLevel} (w : l.WF U) (w' : l'.WF U) (e : l ≈ l') :
    AllCitedInFacts hs (levelD (env := env) (U := U) (n := n) (H := H) w w' e) :=
  trivial

theorem allCited_sortEqD {env : VEnv} {U n : Nat} {Γ : List VExpr} {hs : List Term}
    {l m : VLevel} {d0 : LeanHypothetical.Derives env U ⟨n, hyps Γ, levelJ l m⟩}
    (h0 : AllCitedInFacts hs d0) :
    AllCitedInFacts hs (sortEqD d0) := by
  intro s
  match s with
  | ⟨0, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr h0
  | ⟨k + 1, h⟩ => exact absurd (show k + 1 < 1 from h) (by omega)

theorem allCited_constD {env : VEnv} {U n : Nat} {H : List LJ} {hs : List Term}
    (closed : LeanCore.EnvClosed env) {c : Lean.Name} {ci : VConstant}
    {ls ls' : List VLevel} (hc : env.constants c = some ci)
    (w : ∀ l ∈ ls, l.WF U) (w' : ∀ l ∈ ls', l.WF U)
    (hl : ls.length = ci.uvars) (e : List.Forall₂ (· ≈ ·) ls ls')
    (hmem : declarationApart c ci ∈ hs) :
    AllCitedInFacts hs (constD (n := n) (H := H) closed hc w w' hl e) :=
  hmem

theorem allCited_appD {env : VEnv} {U n : Nat} {Γ : List VExpr} {hs : List Term}
    {f g a c A B : VExpr}
    {d0 : LeanHypothetical.Derives env U ⟨n, hyps Γ, eqJ f g (.forallE A B)⟩}
    {d1 : LeanHypothetical.Derives env U ⟨n, hyps Γ, eqJ a c A⟩}
    (h0 : AllCitedInFacts hs d0) (h1 : AllCitedInFacts hs d1) :
    AllCitedInFacts hs (appD d0 d1) := by
  intro s
  match s with
  | ⟨0, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr h0
  | ⟨1, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr h1
  | ⟨k + 2, h⟩ => exact absurd (show k + 2 < 2 from h) (by omega)

theorem allCited_lamD {env : VEnv} {U n : Nat} {Γ : List VExpr} {hs : List Term}
    {A C b d B : VExpr} {u : VLevel}
    {d0 : LeanHypothetical.Derives env U ⟨n, hyps Γ, eqJ A C (.sort u)⟩}
    {d1 : LeanHypothetical.Derives env U ⟨n + 1, hyps (A :: Γ), eqJ b d B⟩}
    (h0 : AllCitedInFacts hs d0) (h1 : AllCitedInFacts hs d1) :
    AllCitedInFacts hs (lamD d0 d1) := by
  intro s
  match s with
  | ⟨0, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr h0
  | ⟨1, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr h1
  | ⟨k + 2, h⟩ => exact absurd (show k + 2 < 2 from h) (by omega)

theorem allCited_piD {env : VEnv} {U n : Nat} {Γ : List VExpr} {hs : List Term}
    {A C b d : VExpr} {u v : VLevel}
    {d0 : LeanHypothetical.Derives env U ⟨n, hyps Γ, eqJ A C (.sort u)⟩}
    {d1 : LeanHypothetical.Derives env U ⟨n + 1, hyps (A :: Γ), eqJ b d (.sort v)⟩}
    (h0 : AllCitedInFacts hs d0) (h1 : AllCitedInFacts hs d1) :
    AllCitedInFacts hs (piD d0 d1) := by
  intro s
  match s with
  | ⟨0, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr h0
  | ⟨1, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr h1
  | ⟨k + 2, h⟩ => exact absurd (show k + 2 < 2 from h) (by omega)

theorem allCited_convD {env : VEnv} {U n : Nat} {Γ : List VExpr} {hs : List Term}
    {A B e f : VExpr} {u : VLevel}
    {d0 : LeanHypothetical.Derives env U ⟨n, hyps Γ, eqJ A B (.sort u)⟩}
    {d1 : LeanHypothetical.Derives env U ⟨n, hyps Γ, eqJ e f A⟩}
    (h0 : AllCitedInFacts hs d0) (h1 : AllCitedInFacts hs d1) :
    AllCitedInFacts hs (convD d0 d1) := by
  intro s
  match s with
  | ⟨0, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr h0
  | ⟨1, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr h1
  | ⟨k + 2, h⟩ => exact absurd (show k + 2 < 2 from h) (by omega)

theorem allCited_betaD {env : VEnv} {U n : Nat} {Γ : List VExpr} {hs : List Term}
    {A e B a : VExpr}
    {d0 : LeanHypothetical.Derives env U ⟨n + 1, hyps (A :: Γ), eqJ e e B⟩}
    {d1 : LeanHypothetical.Derives env U ⟨n, hyps Γ, eqJ a a A⟩}
    (h0 : AllCitedInFacts hs d0) (h1 : AllCitedInFacts hs d1) :
    AllCitedInFacts hs (betaD d0 d1) := by
  intro s
  match s with
  | ⟨0, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr h0
  | ⟨1, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr h1
  | ⟨k + 2, h⟩ => exact absurd (show k + 2 < 2 from h) (by omega)

theorem allCited_proofIrrelD {env : VEnv} {U n : Nat} {Γ : List VExpr} {hs : List Term}
    {p h k : VExpr}
    {d0 : LeanHypothetical.Derives env U ⟨n, hyps Γ, eqJ p p (.sort .zero)⟩}
    {d1 : LeanHypothetical.Derives env U ⟨n, hyps Γ, eqJ h h p⟩}
    {d2 : LeanHypothetical.Derives env U ⟨n, hyps Γ, eqJ k k p⟩}
    (h0 : AllCitedInFacts hs d0) (h1 : AllCitedInFacts hs d1) (h2 : AllCitedInFacts hs d2) :
    AllCitedInFacts hs (proofIrrelD d0 d1 d2) := by
  intro s
  match s with
  | ⟨0, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr h0
  | ⟨1, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr h1
  | ⟨2, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr h2
  | ⟨m + 3, hm⟩ => exact absurd (show m + 3 < 3 from hm) (by omega)

/-! ## Admitted history environment and `reflect_constant_apart`-backed license checker -/

/-- The `VEnv` determined by an ordered history of admitted constant signatures. -/
def envOfHistory (hist : List (Lean.Name × VConstant)) : VEnv where
  constants c := (hist.find? fun p => p.1 == c).map Prod.snd
  defeqs _ := False

theorem envClosed_of_history {hist : List (Lean.Name × VConstant)}
    (hcl : ∀ p ∈ hist, p.2.type.ClosedN 0) :
    LeanCore.EnvClosed (envOfHistory hist) where
  constants c ci h := by
    change ((hist.find? fun p => p.1 == c).map Prod.snd) = some ci at h
    cases hfind : hist.find? (fun p => p.1 == c) with
    | none => simp [hfind] at h
    | some p =>
      simp only [hfind, Option.map_some, Option.some.injEq] at h
      subst h
      exact hcl p (List.mem_of_find?_eq_some hfind)
  defeqs _ h := False.elim h

theorem worldHas_eq_declarationApart (c : Lean.Name) (ci : VConstant) :
    worldHas c ci = declarationApart c ci := rfl

/-- Executable admission-license check for a single binder-apart MM0 `has` world hypothesis
against the admitted history `hist`. -/
def checkWorldFact (hist : List (Lean.Name × VConstant)) (fact : Term) : Bool :=
  match hist.find? (fun p => decide (fact = declarationApart p.1 p.2)) with
  | none => false
  | some (c, ci) =>
    match (envOfHistory hist).constants c with
    | some ci' => ci'.uvars == ci.uvars && ci'.type == ci.type
    | none => false

/-- Check that every world hypothesis in `facts` matches an admitted record in `hist`. -/
def checkWorldFacts (hist : List (Lean.Name × VConstant)) (facts : List Term) : Bool :=
  facts.all (checkWorldFact hist)

/-- Soundness of `checkWorldFacts`: passing the check entails `LicensedApart (envOfHistory hist)`. -/
theorem checkWorldFacts_licensed_apart {hist : List (Lean.Name × VConstant)} {facts : List Term}
    (hok : checkWorldFacts hist facts = true) :
    LicensedApart (envOfHistory hist) facts := by
  intro h hmem
  have hf := List.all_eq_true.mp hok h hmem
  unfold checkWorldFact at hf
  cases hfind : hist.find? (fun p => decide (h = declarationApart p.1 p.2)) with
  | none => simp [hfind] at hf
  | some p =>
    obtain ⟨c, ci⟩ := p
    simp only [hfind] at hf
    have hdec := List.find?_some hfind
    have heq : h = declarationApart c ci := of_decide_eq_true hdec
    cases hconst : (envOfHistory hist).constants c with
    | none => simp [hconst] at hf
    | some ci' =>
      simp only [hconst, Bool.and_eq_true, beq_iff_eq] at hf
      have hci : ci' = ci := by
        cases ci'; cases ci
        simp only at hf
        rw [hf.1, hf.2]
      subst hci
      exact .inl ⟨c, ci', hconst, heq⟩

/-- Any MM0 derivation of binder-apart `has E c k (exprApart T)` in `core.mm0` + `alpha.mm0`
from license-checked hypotheses reflects back to `(envOfHistory hist).constants c = some ⟨k, T⟩`. -/
theorem checkWorldFacts_reflect_constant_apart
    {sig : TermSignature} {coreRules : List TheoremDecl} {ctx : Kernel.Context}
    {hist : List (Lean.Name × VConstant)} {facts : List Term}
    (hcore : World.checkTable coreRules = true)
    (hcl : ∀ p ∈ hist, p.2.type.ClosedN 0)
    (hlic : checkWorldFacts hist facts = true)
    {c : Lean.Name} {ci : VConstant} (hscoped : ci.type.ClosedN 0)
    (proof : Kernel.Derives sig (fun _ => none) (fun i => (coreRules ++ alphaRuleDecls)[i]?)
      ctx facts (declarationApart c ci)) :
    (envOfHistory hist).constants c = some ci :=
  reflect_constant_apart (world_checkTable_core_plus_alpha hcore)
    (envClosed_of_history hcl) (checkWorldFacts_licensed_apart hlic) hscoped proof

/-- Negative control theorem for Deliverable 3: altering an admitted constant's type
cannot be licensed against `envOfHistory hist` and is refused by `checkWorldFacts`. -/
theorem altered_constant_type_unlicensed
    {hist : List (Lean.Name × VConstant)}
    (hcl : ∀ p ∈ hist, p.2.type.ClosedN 0)
    {c : Lean.Name} {ci_true ci_bad : VConstant}
    (hconst : (envOfHistory hist).constants c = some ci_true)
    (hbadClosed : ci_bad.type.ClosedN 0)
    (hne : ci_bad ≠ ci_true) :
    ¬ LicensedApart (envOfHistory hist) [declarationApart c ci_bad] ∧
    checkWorldFacts hist [declarationApart c ci_bad] = false := by
  have hnotlic : ¬ LicensedApart (envOfHistory hist) [declarationApart c ci_bad] := by
    intro hlic
    rcases hlic (declarationApart c ci_bad) (List.mem_cons_self ..) with ⟨c', ci', hc', heq⟩ | ⟨df, hdf, _⟩
    · have hclosed' : ci'.type.ClosedN 0 := (envClosed_of_history hcl).constants c' ci' hc'
      have ⟨hname, hci⟩ := declarationApart_injective hbadClosed hclosed' heq
      subst hname hci
      rw [hconst] at hc'
      exact hne (Option.some.inj hc'.symm)
    · exact False.elim hdf
  refine ⟨hnotlic, ?_⟩
  cases hb : checkWorldFacts hist [declarationApart c ci_bad]
  · rfl
  · exact absurd (checkWorldFacts_licensed_apart hb) hnotlic

/-! ## Well-ordered admitted histories and `citedAdmitted` closure -/

/-- A reversed admitted history (newest declaration first) is well-ordered when
every declaration's name is fresh relative to earlier declarations and every constant
referenced in its type was declared strictly earlier. -/
def RevWellOrdered : List (Lean.Name × VConstant) → Prop
  | [] => True
  | (c, ci) :: rest =>
      c ∉ rest.map Prod.fst ∧
      (∀ c' ∈ constRefs ci.type, c' ∈ rest.map Prod.fst) ∧
      RevWellOrdered rest

theorem revWellOrdered_nodup : ∀ {rev : List (Lean.Name × VConstant)},
    RevWellOrdered rev → (rev.map Prod.fst).Nodup
  | [], _ => .nil
  | (_, _) :: _, ⟨hnot, _, hrest⟩ => List.nodup_cons.mpr ⟨hnot, revWellOrdered_nodup hrest⟩

theorem hist_nodup_of_revWellOrdered {hist : List (Lean.Name × VConstant)}
    (hwo : RevWellOrdered hist.reverse) : (hist.map Prod.fst).Nodup := by
  have h := revWellOrdered_nodup hwo
  rw [List.map_reverse] at h
  exact List.nodup_reverse.mp h

theorem find?_eq_some_of_mem_nodup {xs : List (Lean.Name × VConstant)}
    (hnd : (xs.map Prod.fst).Nodup) {c : Lean.Name} {ci : VConstant}
    (hmem : (c, ci) ∈ xs) :
    xs.find? (fun p => p.1 == c) = some (c, ci) := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
      obtain ⟨c₀, ci₀⟩ := hd
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with hEq | htl
      · cases hEq
        simp
      · have hne : c₀ ≠ c := by
          intro hEq; subst hEq
          exact hnd.1 (List.mem_map.mpr ⟨(c₀, ci), htl, rfl⟩)
        have hbeq : (c₀ == c) = false := beq_false_of_ne hne
        simp [List.find?, hbeq, ih hnd.2 htl]

theorem envOfHistory_constants_eq_some_iff {hist : List (Lean.Name × VConstant)}
    (hwo : RevWellOrdered hist.reverse) {c : Lean.Name} {ci : VConstant} :
    (envOfHistory hist).constants c = some ci ↔ (c, ci) ∈ hist := by
  constructor
  · intro h
    change ((hist.find? fun p => p.1 == c).map Prod.snd) = some ci at h
    cases hfind : hist.find? (fun p => p.1 == c) with
    | none => simp [hfind] at h
    | some p =>
        simp only [hfind, Option.map_some, Option.some.injEq] at h
        have hbeq : (p.1 == c) = true := List.find?_some (p := fun (p : Lean.Name × VConstant) => p.1 == c) hfind
        have hpc : p.1 = c := beq_iff_eq.mp hbeq
        have hpEq : p = (c, ci) := Prod.ext hpc h
        subst hpEq
        exact List.mem_of_find?_eq_some hfind
  · intro hmem
    change ((hist.find? fun p => p.1 == c).map Prod.snd) = some ci
    rw [find?_eq_some_of_mem_nodup (hist_nodup_of_revWellOrdered hwo) hmem]
    rfl

theorem collectCitedRev_mem_of_needed {rev : List (Lean.Name × VConstant)}
    {needed : List Lean.Name} {c : Lean.Name} {ci : VConstant}
    (hmem : (c, ci) ∈ rev) (hneed : c ∈ needed) :
    (c, ci) ∈ collectCitedRev needed rev := by
  induction rev generalizing needed with
  | nil => cases hmem
  | cons hd tl ih =>
      obtain ⟨c₀, ci₀⟩ := hd
      unfold collectCitedRev
      rcases List.mem_cons.mp hmem with hEq | htl
      · cases hEq
        simp [hneed]
      · split
        · exact List.mem_cons_of_mem _ (ih htl (List.mem_append_right _ hneed))
        · exact ih htl hneed

theorem collectCitedRev_closed {rev : List (Lean.Name × VConstant)}
    (hwo : RevWellOrdered rev) {needed : List Lean.Name}
    {c c' : Lean.Name} {ci : VConstant}
    (hmem : (c, ci) ∈ collectCitedRev needed rev) (href : c' ∈ constRefs ci.type) :
    ∃ ci', (c', ci') ∈ collectCitedRev needed rev := by
  induction rev generalizing needed with
  | nil => simp [collectCitedRev] at hmem
  | cons hd tl ih =>
      obtain ⟨c₀, ci₀⟩ := hd
      obtain ⟨_, hrefs, hwoRest⟩ := hwo
      unfold collectCitedRev at hmem ⊢
      split at hmem
      · rename_i hcont
        simp only [hcont]
        rcases List.mem_cons.mp hmem with hEq | htl
        · cases hEq
          have hc'Mem : c' ∈ tl.map Prod.fst := hrefs c' href
          obtain ⟨⟨c₁, ci'⟩, hmem', hc1⟩ := List.mem_map.mp hc'Mem
          dsimp only at hc1
          subst hc1
          exact ⟨ci', List.mem_cons_of_mem _
            (collectCitedRev_mem_of_needed hmem' (List.mem_append_left _ href))⟩
        · obtain ⟨ci', hci'⟩ := ih hwoRest htl
          exact ⟨ci', List.mem_cons_of_mem _ hci'⟩
      · rename_i hcont
        simp only [hcont]
        exact ih hwoRest hmem

/-! ## `constRefs` stability under `liftN`, `inst`, and `instL` -/

theorem constRefs_liftN (n : Nat) : ∀ (e : VExpr) (k : Nat), constRefs (e.liftN n k) = constRefs e
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, k => by simp only [VExpr.liftN, constRefs, constRefs_liftN n f k, constRefs_liftN n a k]
  | .lam A b, k => by simp only [VExpr.liftN, constRefs, constRefs_liftN n A k, constRefs_liftN n b (k + 1)]
  | .forallE A b, k => by simp only [VExpr.liftN, constRefs, constRefs_liftN n A k, constRefs_liftN n b (k + 1)]

theorem constRefs_inst (a : VExpr) : ∀ (e : VExpr) (k : Nat) (c : Lean.Name),
    c ∈ constRefs (e.inst a k) → c ∈ constRefs e ∨ c ∈ constRefs a
  | .bvar i, k, c, hc => by
      simp only [VExpr.inst, VExpr.instVar] at hc
      split at hc
      · cases hc
      · split at hc
        · rw [constRefs_liftN] at hc; exact .inr hc
        · cases hc
  | .sort _, _, _, hc => by cases hc
  | .const _ _, _, _, hc => .inl hc
  | .app f u, k, c, hc => by
      simp only [VExpr.inst, constRefs, List.mem_append] at hc ⊢
      rcases hc with hf | hu
      · rcases constRefs_inst a f k c hf with h1 | h2
        · exact .inl (.inl h1)
        · exact .inr h2
      · rcases constRefs_inst a u k c hu with h1 | h2
        · exact .inl (.inr h1)
        · exact .inr h2
  | .lam A b, k, c, hc => by
      simp only [VExpr.inst, constRefs, List.mem_append] at hc ⊢
      rcases hc with hA | hb
      · rcases constRefs_inst a A k c hA with h1 | h2
        · exact .inl (.inl h1)
        · exact .inr h2
      · rcases constRefs_inst a b (k + 1) c hb with h1 | h2
        · exact .inl (.inr h1)
        · exact .inr h2
  | .forallE A b, k, c, hc => by
      simp only [VExpr.inst, constRefs, List.mem_append] at hc ⊢
      rcases hc with hA | hb
      · rcases constRefs_inst a A k c hA with h1 | h2
        · exact .inl (.inl h1)
        · exact .inr h2
      · rcases constRefs_inst a b (k + 1) c hb with h1 | h2
        · exact .inl (.inr h1)
        · exact .inr h2

theorem constRefs_instL (ls : List VLevel) : ∀ (e : VExpr), constRefs (e.instL ls) = constRefs e
  | .bvar _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .app f a => by simp only [VExpr.instL, constRefs, constRefs_instL ls f, constRefs_instL ls a]
  | .lam A b => by simp only [VExpr.instL, constRefs, constRefs_instL ls A, constRefs_instL ls b]
  | .forallE A b => by simp only [VExpr.instL, constRefs, constRefs_instL ls A, constRefs_instL ls b]

/-! ## Helpers for building `LeanHypothetical.Derives` -/

/-- Executable de Bruijn context lookup directly producing a `Var (hyps Γ) (lookupJ (.bvar i) A)`
witness for `LeanHypothetical.varD`. -/
def lookupVar : (Γ : List VExpr) → (i : Nat) →
    Option (Σ A : VExpr, Var (hyps Γ) (lookupJ (.bvar i) A))
  | [], _ => none
  | A :: _, 0 => some ⟨A.lift, .here⟩
  | _ :: Γ, i + 1 =>
    (lookupVar Γ i).map fun ⟨B, x⟩ =>
      ⟨B.lift, .there (Var.transport rfl (by rw [act_lookupJ, lift_eq]; rfl)
        (x.map (actJ model leanDecls (· + 1))))⟩

theorem lookupVar_constRefs : ∀ {Γ : List VExpr} {i : Nat} {A : VExpr}
    {x : Var (hyps Γ) (lookupJ (.bvar i) A)},
    lookupVar Γ i = some ⟨A, x⟩ →
    ∀ c ∈ constRefs A, ∃ B ∈ Γ, c ∈ constRefs B
  | [], _, _, _, h => by simp [lookupVar] at h
  | B :: _, 0, A, _, h => by
      simp only [lookupVar, Option.some.injEq] at h
      obtain ⟨rfl, _⟩ := h
      intro c hc
      rw [VExpr.lift, constRefs_liftN] at hc
      exact ⟨B, List.mem_cons_self .., hc⟩
  | _ :: Γ, i + 1, A, _, h => by
      simp only [lookupVar] at h
      cases hl : lookupVar Γ i with
      | none => simp [hl] at h
      | some p =>
          obtain ⟨B, x'⟩ := p
          simp only [hl, Option.map_some, Option.some.injEq] at h
          obtain ⟨rfl, _⟩ := h
          intro c hc
          rw [VExpr.lift, constRefs_liftN] at hc
          obtain ⟨D, hDmem, hDc⟩ := lookupVar_constRefs hl c hc
          exact ⟨D, List.mem_cons_of_mem _ hDmem, hDc⟩

/-- Decide level equivalence via `Universe.prove` and recover `VLevel.WF` and `≈`. -/
def proveLevelEquiv (U : Nat) (l₁ l₂ : VLevel) :
    Option (PLift (l₁.WF U ∧ l₂.WF U ∧ l₁ ≈ l₂)) :=
  if h : (Universe.prove U l₁ l₂).isSome then
    some ⟨Universe.prove_sound U l₁ l₂ h⟩
  else none

def proveLevelWF (U : Nat) (l : VLevel) : Option (PLift (l.WF U)) :=
  if h : levelWF U l = true then
    some ⟨(levelWF_iff U l).mp h⟩
  else none

def proveLevelsWF (U : Nat) : (ls : List VLevel) → Option (PLift (∀ l ∈ ls, l.WF U))
  | [] => some ⟨fun _ h => nomatch h⟩
  | l :: ls => do
    let ⟨hl⟩ ← proveLevelWF U l
    let ⟨hls⟩ ← proveLevelsWF U ls
    return ⟨fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hl
      · exact hls x hmem⟩

theorem refl_forall2_equiv : ∀ (ls : List VLevel), List.Forall₂ (· ≈ ·) ls ls
  | [] => .nil
  | _ :: ls => .cons rfl (refl_forall2_equiv ls)

/-! ## Core-fragment derivation reconstruction into `LeanHypothetical.Derives` (no name dispatch) -/

/-- Sequent for a lean4lean context `Γ` and judgment `j` in `LeanHypothetical`. -/
def leanSeq (Γ : List VExpr) (j : LJ) :
    Sequent (Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.judgments model leanDecls) :=
  ⟨Γ.length, hyps Γ, j⟩

/-- Typed judgment result of inference: a synthesized type `T` together with
a `LeanHypothetical.Derives` witness for `|Γ| ; hyps Γ ⊢ eq(e, e, T)`. -/
abbrev Inferred (env : VEnv) (U : Nat) (Γ : List VExpr) (e : VExpr) :=
  Σ T : VExpr, LeanHypothetical.Derives env U (leanSeq Γ (eqJ e e T))

/-- Non-dependent constant lookup returning the proof `env.constants c = some ci`. -/
def lookupConst (env : VEnv) (c : Lean.Name) :
    Option (Σ ci : VConstant, PLift (env.constants c = some ci)) :=
  let go : ∀ (opt : Option VConstant), env.constants c = opt →
      Option (Σ ci : VConstant, PLift (env.constants c = some ci))
    | none, _ => none
    | some ci, hc => some ⟨ci, ⟨hc⟩⟩
  go (env.constants c) rfl

mutual
/-- Infer a type and reflexivity derivation `|Γ| ; hyps Γ ⊢ eq(e, e, T)` directly in
`LeanLogicSource`'s `TSignature` (`LeanHypothetical.Derives`). -/
def inferType (env : VEnv) (hClosed : LeanCore.EnvClosed env) (U : Nat) (Γ : List VExpr)
    (fuel : Nat) (e : VExpr) : Except Decline (Inferred env U Γ e) :=
  match fuel with
  | 0 => .error (.fuelExhausted "inferType")
  | fuel + 1 =>
    match e with
    | .bvar i =>
      match lookupVar Γ i with
      | some ⟨A, x⟩ => .ok ⟨A, varD x⟩
      | none => .error (.unboundVariable i Γ.length)
    | .sort l =>
      match proveLevelWF U l with
      | some ⟨hw⟩ => .ok ⟨.sort (.succ l), sortEqD (levelD hw hw rfl)⟩
      | none => .error (.illTyped "universe level out of scope")
    | .const c ls =>
      match lookupConst env c with
      | none => .error (.unknownConstant c)
      | some ⟨ci, ⟨hc⟩⟩ =>
        if hlen : ls.length = ci.uvars then
          match proveLevelsWF U ls with
          | some ⟨hwf⟩ =>
            .ok ⟨ci.type.instL ls,
                 constD hClosed hc hwf hwf hlen (refl_forall2_equiv ls)⟩
          | none => .error (.illTyped s!"universe argument out of scope at constant '{c}'")
        else
          .error (.levelArityMismatch c ci.uvars ls.length)
    | .lam A b => do
      let ⟨TA, dA⟩ ← inferType env hClosed U Γ fuel A
      let ⟨u, dASort⟩ ← ensureSort env hClosed U Γ fuel A TA dA
      let ⟨B, db⟩ ← inferType env hClosed U (A :: Γ) fuel b
      return ⟨.forallE A B, lamD (u := u) dASort db⟩
    | .forallE A B => do
      let ⟨TA, dA⟩ ← inferType env hClosed U Γ fuel A
      let ⟨u, dASort⟩ ← ensureSort env hClosed U Γ fuel A TA dA
      let ⟨TB, dB⟩ ← inferType env hClosed U (A :: Γ) fuel B
      let ⟨v, dBSort⟩ ← ensureSort env hClosed U (A :: Γ) fuel B TB dB
      return ⟨.sort (.imax u v), piD (u := u) (v := v) dASort dBSort⟩
    | .app f a => do
      let ⟨Tf, df⟩ ← inferType env hClosed U Γ fuel f
      let ⟨A, B, dfPi⟩ ← ensurePi env hClosed U Γ fuel f Tf df
      let ⟨Ta, da⟩ ← inferType env hClosed U Γ fuel a
      if hEq : Ta = A then
        return ⟨B.inst a, appD dfPi (hEq ▸ da)⟩
      else
        let ⟨u, dConv⟩ ← defEqType env hClosed U Γ fuel Ta A
        return ⟨B.inst a, appD dfPi (convD (u := u) dConv da)⟩
termination_by (fuel, 4)

/-- Reduce a type `T` of `e` to a sort `Sort u`, emitting `convD` if needed. -/
def ensureSort (env : VEnv) (hClosed : LeanCore.EnvClosed env) (U : Nat) (Γ : List VExpr)
    (fuel : Nat) (e T : VExpr)
    (de : LeanHypothetical.Derives env U (leanSeq Γ (eqJ e e T))) :
    Except Decline (Σ u : VLevel, LeanHypothetical.Derives env U (leanSeq Γ (eqJ e e (.sort u)))) :=
  match fuel with
  | 0 => .error (.fuelExhausted "ensureSort")
  | fuel + 1 =>
    match T, de with
    | .sort u, de => .ok ⟨u, de⟩
    | T, de => do
      let ⟨T', u, dRed⟩ ← whnfStep env hClosed U Γ fuel T
      ensureSort env hClosed U Γ fuel e T' (convD (u := u) dRed de)
termination_by (fuel, 2)

/-- Reduce a type `T` of `e` to a product `∀ (x : A), B`, emitting `convD` if needed. -/
def ensurePi (env : VEnv) (hClosed : LeanCore.EnvClosed env) (U : Nat) (Γ : List VExpr)
    (fuel : Nat) (e T : VExpr)
    (de : LeanHypothetical.Derives env U (leanSeq Γ (eqJ e e T))) :
    Except Decline (Σ (A B : VExpr),
      LeanHypothetical.Derives env U (leanSeq Γ (eqJ e e (.forallE A B)))) :=
  match fuel with
  | 0 => .error (.fuelExhausted "ensurePi")
  | fuel + 1 =>
    match T, de with
    | .forallE A B, de => .ok ⟨A, B, de⟩
    | T, de => do
      let ⟨T', u, dRed⟩ ← whnfStep env hClosed U Γ fuel T
      ensurePi env hClosed U Γ fuel e T' (convD (u := u) dRed de)
termination_by (fuel, 2)

/-- One weak-head beta step on a type expression `T`, returning `eq(T, T', Sort u)`. -/
def whnfStep (env : VEnv) (hClosed : LeanCore.EnvClosed env) (U : Nat) (Γ : List VExpr)
    (fuel : Nat) (T : VExpr) :
    Except Decline (Σ (T' : VExpr) (u : VLevel),
      LeanHypothetical.Derives env U (leanSeq Γ (eqJ T T' (.sort u)))) :=
  match fuel with
  | 0 => .error (.fuelExhausted "whnfStep")
  | fuel + 1 =>
    match T with
    | .app (.lam A body) a => do
      let ⟨Ta, da⟩ ← inferType env hClosed U Γ fuel a
      let da' : LeanHypothetical.Derives env U (leanSeq Γ (eqJ a a A)) ←
        if hEq : Ta = A then pure (hEq ▸ da)
        else do
          let ⟨uA, dConv⟩ ← defEqType env hClosed U Γ fuel Ta A
          pure (convD (u := uA) dConv da)
      let ⟨B, dbody⟩ ← inferType env hClosed U (A :: Γ) fuel body
      let dbeta : LeanHypothetical.Derives env U
          (leanSeq Γ (eqJ (.app (.lam A body) a) (body.inst a) (B.inst a))) :=
        betaD dbody da'
      match hB : B.inst a with
      | .sort u => return ⟨body.inst a, u, hB ▸ dbeta⟩
      | _ =>
        let ⟨uB, dConvSort⟩ ← defEqType env hClosed U Γ fuel (B.inst a) (.sort .zero)
        return ⟨body.inst a, .zero, convD (u := uB) dConvSort dbeta⟩
    | _ => .error (.notConvertible "expression is not a beta-redex in weak head position")
termination_by (fuel, 1)

/-- Derive type definitional equality `eq(A, B, Sort u)` for core expressions. -/
def defEqType (env : VEnv) (hClosed : LeanCore.EnvClosed env) (U : Nat) (Γ : List VExpr)
    (fuel : Nat) (A B : VExpr) :
    Except Decline (Σ u : VLevel,
      LeanHypothetical.Derives env U (leanSeq Γ (eqJ A B (.sort u)))) :=
  match fuel with
  | 0 => .error (.fuelExhausted "defEqType")
  | fuel + 1 =>
    if hEq : A = B then do
      let ⟨TA, dA⟩ ← inferType env hClosed U Γ fuel A
      let ⟨u, dASort⟩ ← ensureSort env hClosed U Γ fuel A TA dA
      return ⟨u, hEq ▸ dASort⟩
    else
      match A, B with
      | .sort l₁, .sort l₂ =>
        match proveLevelEquiv U l₁ l₂ with
        | some ⟨⟨w₁, w₂, heqv⟩⟩ =>
          .ok ⟨.succ l₁, sortEqD (levelD w₁ w₂ heqv)⟩
        | none => .error (.notConvertible "unequal universe levels")
      | .forallE A₁ B₁, .forallE A₂ B₂ => do
        let ⟨u, dA⟩ ← defEqType env hClosed U Γ fuel A₁ A₂
        let ⟨v, dB⟩ ← defEqType env hClosed U (A₁ :: Γ) fuel B₁ B₂
        return ⟨.imax u v, piD (u := u) (v := v) dA dB⟩
      | .app (.lam D body) arg, B => do
        let ⟨A', u₁, dStep⟩ ← whnfStep env hClosed U Γ fuel (.app (.lam D body) arg)
        let ⟨u₂, dRest⟩ ← defEqType env hClosed U Γ fuel A' B
        if hu : u₁ = u₂ then
          return ⟨u₂, transD (hu ▸ dStep) dRest⟩
        else
          match proveLevelEquiv U u₁ u₂ with
          | some ⟨⟨w₁, w₂, heqv⟩⟩ =>
            return ⟨u₂, transD (convD (u := .succ u₁) (sortEqD (levelD w₁ w₂ heqv)) dStep) dRest⟩
          | none => .error (.notConvertible "mismatched sorts across beta step")
      | A, .app (.lam D body) arg => do
        let ⟨B', u₁, dStep⟩ ← whnfStep env hClosed U Γ fuel (.app (.lam D body) arg)
        let ⟨u₂, dRest⟩ ← defEqType env hClosed U Γ fuel A B'
        if hu : u₁ = u₂ then
          return ⟨u₂, transD dRest (symmD (hu ▸ dStep))⟩
        else
          match proveLevelEquiv U u₁ u₂ with
          | some ⟨⟨w₁, w₂, heqv⟩⟩ =>
            return ⟨u₂, transD dRest (symmD (convD (u := .succ u₁) (sortEqD (levelD w₁ w₂ heqv)) dStep))⟩
          | none => .error (.notConvertible "mismatched sorts across beta step")
      | _, _ => .error (.notConvertible "types are not convertible in core fragment")
termination_by (fuel, 3)
end

/-! ## Citation-closure invariant and `reconstructTheorem_allCited` -/

section CitationInvariants

/-- Every constant referenced in `e` satisfies `Allowed`. -/
def AllowedExpr (Allowed : Lean.Name → Prop) (e : VExpr) : Prop :=
  ∀ c ∈ constRefs e, Allowed c

/-- Every domain type in `Γ` satisfies `AllowedExpr Allowed`. -/
def AllowedCtx (Allowed : Lean.Name → Prop) (Γ : List VExpr) : Prop :=
  ∀ A ∈ Γ, AllowedExpr Allowed A

private theorem allowedExpr_inst {Allowed : Lean.Name → Prop} {e a : VExpr}
    (he : AllowedExpr Allowed e) (ha : AllowedExpr Allowed a) :
    AllowedExpr Allowed (e.inst a) := fun c hc => by
  rcases constRefs_inst a e 0 c hc with h1 | h2
  · exact he c h1
  · exact ha c h2

private theorem allowedExpr_instL {Allowed : Lean.Name → Prop} {e : VExpr} {ls : List VLevel}
    (he : AllowedExpr Allowed e) : AllowedExpr Allowed (e.instL ls) := fun c hc => by
  rw [constRefs_instL] at hc
  exact he c hc

private theorem allowedCtx_cons {Allowed : Lean.Name → Prop} {A : VExpr} {Γ : List VExpr}
    (hA : AllowedExpr Allowed A) (hΓ : AllowedCtx Allowed Γ) :
    AllowedCtx Allowed (A :: Γ) := fun B hB => by
  rcases List.mem_cons.mp hB with rfl | htl
  · exact hA
  · exact hΓ B htl

/-- Mutual citation-closure invariant for the 5-function reconstructor:
under any `Allowed` predicate closed under constant types in `env` and covered by `hs`,
every succeeded reconstruction uses only constants in `hs`, preserves `AllowedExpr`,
and ensures every constant occurring in an inferred expression exists in `env`. -/
private theorem reconstruct_invariants
    (env : VEnv) (hClosed : LeanCore.EnvClosed env) (U : Nat) (hs : List Term)
    (Allowed : Lean.Name → Prop)
    (hAlClosed : ∀ c ci, env.constants c = some ci → Allowed c → AllowedExpr Allowed ci.type)
    (hAlFacts : ∀ c ci, env.constants c = some ci → Allowed c → declarationApart c ci ∈ hs) :
    ∀ (fuel : Nat),
      (∀ (Γ : List VExpr) (T T' : VExpr) (u : VLevel)
          (d : LeanHypothetical.Derives env U (leanSeq Γ (eqJ T T' (.sort u)))),
          AllowedCtx Allowed Γ → AllowedExpr Allowed T →
          whnfStep env hClosed U Γ fuel T = .ok ⟨T', u, d⟩ →
          AllowedExpr Allowed T' ∧ AllCitedInFacts hs d) ∧
      (∀ (Γ : List VExpr) (e T : VExpr)
          (de : LeanHypothetical.Derives env U (leanSeq Γ (eqJ e e T)))
          (u : VLevel) (ds : LeanHypothetical.Derives env U (leanSeq Γ (eqJ e e (.sort u)))),
          AllowedCtx Allowed Γ → AllowedExpr Allowed T → AllCitedInFacts hs de →
          ensureSort env hClosed U Γ fuel e T de = .ok ⟨u, ds⟩ →
          AllCitedInFacts hs ds) ∧
      (∀ (Γ : List VExpr) (e T : VExpr)
          (de : LeanHypothetical.Derives env U (leanSeq Γ (eqJ e e T)))
          (A B : VExpr) (dp : LeanHypothetical.Derives env U (leanSeq Γ (eqJ e e (.forallE A B)))),
          AllowedCtx Allowed Γ → AllowedExpr Allowed T → AllCitedInFacts hs de →
          ensurePi env hClosed U Γ fuel e T de = .ok ⟨A, B, dp⟩ →
          AllowedExpr Allowed A ∧ AllowedExpr Allowed B ∧ AllCitedInFacts hs dp) ∧
      (∀ (Γ : List VExpr) (A B : VExpr) (u : VLevel)
          (d : LeanHypothetical.Derives env U (leanSeq Γ (eqJ A B (.sort u)))),
          AllowedCtx Allowed Γ → AllowedExpr Allowed A → AllowedExpr Allowed B →
          defEqType env hClosed U Γ fuel A B = .ok ⟨u, d⟩ →
          AllCitedInFacts hs d) ∧
      (∀ (Γ : List VExpr) (e T : VExpr)
          (d : LeanHypothetical.Derives env U (leanSeq Γ (eqJ e e T))),
          AllowedCtx Allowed Γ → AllowedExpr Allowed e →
          inferType env hClosed U Γ fuel e = .ok ⟨T, d⟩ →
          AllowedExpr Allowed T ∧ AllCitedInFacts hs d ∧
            (∀ c ∈ constRefs e, (env.constants c).isSome = true)) := by
  intro fuel
  induction fuel with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ _ _ _ _ _ h; simp [whnfStep] at h
      · intro _ _ _ _ _ _ _ _ _ h; simp [ensureSort] at h
      · intro _ _ _ _ _ _ _ _ _ _ h; simp [ensurePi] at h
      · intro _ _ _ _ _ _ _ _ h; simp [defEqType] at h
      · intro _ _ _ _ _ _ h; simp [inferType] at h
  | succ fuel ih =>
      obtain ⟨ihWhnf, ihSort, ihPi, ihDefEq, ihInfer⟩ := ih
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- whnfStep
        intro Γ T T' u d hΓ hT hok
        unfold whnfStep at hok
        match T with
        | .app (.lam A body) a =>
            have hA : AllowedExpr Allowed A := fun c hc => hT c (by simp [constRefs, hc])
            have hbody : AllowedExpr Allowed body := fun c hc => hT c (by simp [constRefs, hc])
            have ha : AllowedExpr Allowed a := fun c hc => hT c (by simp [constRefs, hc])
            simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hok
            cases h1 : inferType env hClosed U Γ fuel a with
            | error _ => simp [h1] at hok
            | ok r1 =>
                obtain ⟨Ta, da⟩ := r1
                simp only [h1] at hok
                obtain ⟨hTa, hda, _⟩ := ihInfer Γ a Ta da hΓ ha h1
                have hcont : ∀ (da' : LeanHypothetical.Derives env U (leanSeq Γ (eqJ a a A))),
                    AllCitedInFacts hs da' →
                    ((do
                      let ⟨B, dbody⟩ ← inferType env hClosed U (A :: Γ) fuel body
                      let dbeta : LeanHypothetical.Derives env U
                          (leanSeq Γ (eqJ (.app (.lam A body) a) (body.inst a) (B.inst a))) :=
                        betaD dbody da'
                      match hB : B.inst a with
                      | .sort u => return ⟨body.inst a, u, hB ▸ dbeta⟩
                      | _ =>
                        let ⟨uB, dConvSort⟩ ← defEqType env hClosed U Γ fuel (B.inst a) (.sort .zero)
                        return ⟨body.inst a, .zero, convD (u := uB) dConvSort dbeta⟩) :
                      Except Decline (Σ (T' : VExpr) (u : VLevel),
                        LeanHypothetical.Derives env U (leanSeq Γ (eqJ (.app (.lam A body) a) T' (.sort u)))))
                      = Except.ok ⟨T', u, d⟩ →
                    AllowedExpr Allowed T' ∧ AllCitedInFacts hs d := by
                  intro da' hda'C hrest
                  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hrest
                  cases h3 : inferType env hClosed U (A :: Γ) fuel body with
                  | error _ => simp [h3] at hrest
                  | ok r3 =>
                      obtain ⟨B, dbody⟩ := r3
                      simp only [h3] at hrest
                      obtain ⟨hB, hdbody, _⟩ := ihInfer (A :: Γ) body B dbody (allowedCtx_cons hA hΓ) hbody h3
                      have hbetaC := allCited_betaD hdbody hda'C
                      split at hrest
                      · rename_i u' hBsort
                        simp only [Except.ok.injEq, Sigma.mk.injEq] at hrest
                        obtain ⟨rfl, hrest'⟩ := hrest
                        have ⟨huEq, hdEq⟩ : u' = u ∧ HEq (hBsort ▸ betaD dbody da') d := by
                          cases hrest'; exact ⟨rfl, HEq.rfl⟩
                        subst huEq
                        obtain rfl := eq_of_heq hdEq
                        exact ⟨allowedExpr_inst hbody ha, (allCited_eq_rec_concl hBsort _).mpr hbetaC⟩
                      · cases h4 : defEqType env hClosed U Γ fuel (B.inst a) (.sort .zero) with
                        | error _ => simp [h4] at hrest
                        | ok r4 =>
                            obtain ⟨uB, dConvSort⟩ := r4
                            simp only [h4, Except.ok.injEq, Sigma.mk.injEq] at hrest
                            obtain ⟨rfl, hrest'⟩ := hrest
                            have ⟨huEq, hdEq⟩ : VLevel.zero = u ∧ HEq (convD (u := uB) dConvSort (betaD dbody da')) d := by
                              cases hrest'; exact ⟨rfl, HEq.rfl⟩
                            subst huEq
                            obtain rfl := eq_of_heq hdEq
                            have hBinst : AllowedExpr Allowed (B.inst a) := allowedExpr_inst hB ha
                            have hConvC := ihDefEq Γ (B.inst a) (.sort .zero) uB dConvSort hΓ hBinst
                              (fun _ hc => by simp [constRefs] at hc) h4
                            exact ⟨allowedExpr_inst hbody ha, allCited_convD hConvC hbetaC⟩
                split at hok
                · rename_i hEq
                  exact hcont (hEq ▸ da) ((allCited_eq_rec_concl hEq da).mpr hda) hok
                · cases hconv : defEqType env hClosed U Γ fuel Ta A with
                  | error _ => simp [hconv] at hok
                  | ok rc =>
                      obtain ⟨uA, dConv⟩ := rc
                      simp only [hconv] at hok
                      exact hcont (convD (u := uA) dConv da)
                        (allCited_convD (ihDefEq Γ Ta A uA dConv hΓ hTa hA hconv) hda) hok
        | .bvar _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _
        | .app (.bvar _) _ | .app (.sort _) _ | .app (.const _ _) _
        | .app (.app _ _) _ | .app (.forallE _ _) _ =>
            simp at hok
      · -- ensureSort
        intro Γ e T de u ds hΓ hT hde hok
        unfold ensureSort at hok
        have hstep : ∀ (T₀ : VExpr) (de₀ : LeanHypothetical.Derives env U (leanSeq Γ (eqJ e e T₀))),
            AllowedExpr Allowed T₀ → AllCitedInFacts hs de₀ →
            ((do
              let ⟨T', u', dRed⟩ ← whnfStep env hClosed U Γ fuel T₀
              ensureSort env hClosed U Γ fuel e T' (convD (u := u') dRed de₀)) :
              Except Decline (Σ u : VLevel, LeanHypothetical.Derives env U (leanSeq Γ (eqJ e e (.sort u))))) =
              Except.ok ⟨u, ds⟩ →
            AllCitedInFacts hs ds := by
          intro T₀ de₀ hT₀ hde₀ hdo
          simp only [Bind.bind, Except.bind] at hdo
          cases hw : whnfStep env hClosed U Γ fuel T₀ with
          | error _ => simp [hw] at hdo
          | ok rw =>
              obtain ⟨T', u', dRed⟩ := rw
              simp only [hw] at hdo
              obtain ⟨hT', hdRed⟩ := ihWhnf Γ T₀ T' u' dRed hΓ hT₀ hw
              exact ihSort Γ e T' (convD (u := u') dRed de₀) u ds hΓ hT' (allCited_convD hdRed hde₀) hdo
        match T, de with
        | .sort u', de =>
            cases hok
            exact hde
        | .bvar _, de | .const _ _, de | .app _ _, de | .lam _ _, de | .forallE _ _, de =>
            exact hstep _ de hT hde hok
      · -- ensurePi
        intro Γ e T de A B dp hΓ hT hde hok
        unfold ensurePi at hok
        have hstep : ∀ (T₀ : VExpr) (de₀ : LeanHypothetical.Derives env U (leanSeq Γ (eqJ e e T₀))),
            AllowedExpr Allowed T₀ → AllCitedInFacts hs de₀ →
            ((do
              let ⟨T', u', dRed⟩ ← whnfStep env hClosed U Γ fuel T₀
              ensurePi env hClosed U Γ fuel e T' (convD (u := u') dRed de₀)) :
              Except Decline (Σ (A B : VExpr), LeanHypothetical.Derives env U (leanSeq Γ (eqJ e e (.forallE A B))))) =
              Except.ok ⟨A, B, dp⟩ →
            AllowedExpr Allowed A ∧ AllowedExpr Allowed B ∧ AllCitedInFacts hs dp := by
          intro T₀ de₀ hT₀ hde₀ hdo
          simp only [Bind.bind, Except.bind] at hdo
          cases hw : whnfStep env hClosed U Γ fuel T₀ with
          | error _ => simp [hw] at hdo
          | ok rw =>
              obtain ⟨T', u', dRed⟩ := rw
              simp only [hw] at hdo
              obtain ⟨hT', hdRed⟩ := ihWhnf Γ T₀ T' u' dRed hΓ hT₀ hw
              exact ihPi Γ e T' (convD (u := u') dRed de₀) A B dp hΓ hT' (allCited_convD hdRed hde₀) hdo
        match T, de with
        | .forallE A' B', de =>
            cases hok
            exact ⟨fun c hc => hT c (by simp [constRefs, hc]),
              fun c hc => hT c (by simp [constRefs, hc]), hde⟩
        | .bvar _, de | .sort _, de | .const _ _, de | .app _ _, de | .lam _ _, de =>
            exact hstep _ de hT hde hok
      · -- defEqType
        intro Γ A B u d hΓ hA hB hok
        unfold defEqType at hok
        split at hok
        · rename_i hEq
          subst hEq
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hok
          cases h1 : inferType env hClosed U Γ fuel A with
          | error _ => simp [h1] at hok
          | ok r1 =>
              obtain ⟨TA, dA⟩ := r1
              simp only [h1] at hok
              obtain ⟨hTA, hdA, _⟩ := ihInfer Γ A TA dA hΓ hA h1
              cases h2 : ensureSort env hClosed U Γ fuel A TA dA with
              | error _ => simp [h2] at hok
              | ok r2 =>
                  obtain ⟨u', dASort⟩ := r2
                  simp only [h2, Except.ok.injEq, Sigma.mk.injEq] at hok
                  obtain ⟨rfl, hEqd⟩ := hok
                  obtain rfl := eq_of_heq hEqd
                  exact ihSort Γ A TA dA u' dASort hΓ hTA hdA h2
        · rename_i hneq
          match A, B with
          | .sort l₁, .sort l₂ =>
              cases hp : proveLevelEquiv U l₁ l₂ with
              | none => simp [hp] at hok
              | some p =>
                  obtain ⟨⟨w₁, w₂, heqv⟩⟩ := p
                  simp only [hp] at hok
                  cases hok
                  exact allCited_sortEqD (allCited_levelD w₁ w₂ heqv)
          | .forallE A₁ B₁, .forallE A₂ B₂ =>
              have hA1 : AllowedExpr Allowed A₁ := fun c hc => hA c (by simp [constRefs, hc])
              have hB1 : AllowedExpr Allowed B₁ := fun c hc => hA c (by simp [constRefs, hc])
              have hA2 : AllowedExpr Allowed A₂ := fun c hc => hB c (by simp [constRefs, hc])
              have hB2 : AllowedExpr Allowed B₂ := fun c hc => hB c (by simp [constRefs, hc])
              simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hok
              cases h1 : defEqType env hClosed U Γ fuel A₁ A₂ with
              | error _ => simp [h1] at hok
              | ok r1 =>
                  obtain ⟨u1, dA⟩ := r1
                  simp only [h1] at hok
                  cases h2 : defEqType env hClosed U (A₁ :: Γ) fuel B₁ B₂ with
                  | error _ => simp [h2] at hok
                  | ok r2 =>
                      obtain ⟨v1, dB⟩ := r2
                      simp only [h2] at hok
                      cases hok
                      exact allCited_piD (ihDefEq Γ A₁ A₂ u1 dA hΓ hA1 hA2 h1)
                        (ihDefEq (A₁ :: Γ) B₁ B₂ v1 dB (allowedCtx_cons hA1 hΓ) hB1 hB2 h2)
          | .app (.lam D body) arg, B =>
              simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hok
              cases h1 : whnfStep env hClosed U Γ fuel (.app (.lam D body) arg) with
              | error _ => simp [h1] at hok
              | ok r1 =>
                  obtain ⟨A', u₁, dStep⟩ := r1
                  simp only [h1] at hok
                  obtain ⟨hA', hdStep⟩ := ihWhnf Γ _ A' u₁ dStep hΓ hA h1
                  cases h2 : defEqType env hClosed U Γ fuel A' B with
                  | error _ => simp [h2] at hok
                  | ok r2 =>
                      obtain ⟨u₂, dRest⟩ := r2
                      simp only [h2] at hok
                      have hdRest := ihDefEq Γ A' B u₂ dRest hΓ hA' hB h2
                      split at hok
                      · rename_i hu
                        subst hu
                        cases hok
                        exact allCited_transD hdStep hdRest
                      · cases hp : proveLevelEquiv U u₁ u₂ with
                        | none => simp [hp] at hok
                        | some p =>
                            obtain ⟨⟨w₁, w₂, heqv⟩⟩ := p
                            simp only [hp] at hok
                            cases hok
                            exact allCited_transD (allCited_convD (allCited_sortEqD (allCited_levelD w₁ w₂ heqv)) hdStep) hdRest
          | A, .app (.lam D body) arg =>
              have hRight : ∀ (A₀ : VExpr)
                  (d₀ : LeanHypothetical.Derives env U (leanSeq Γ (eqJ A₀ (.app (.lam D body) arg) (.sort u)))),
                  AllowedExpr Allowed A₀ →
                  ((do
                    let ⟨B', u₁, dStep⟩ ← whnfStep env hClosed U Γ fuel (.app (.lam D body) arg)
                    let ⟨u₂, dRest⟩ ← defEqType env hClosed U Γ fuel A₀ B'
                    if hu : u₁ = u₂ then
                      return ⟨u₂, transD dRest (symmD (hu ▸ dStep))⟩
                    else
                      match proveLevelEquiv U u₁ u₂ with
                      | some ⟨⟨w₁, w₂, heqv⟩⟩ =>
                        return ⟨u₂, transD dRest (symmD (convD (u := .succ u₁) (sortEqD (levelD w₁ w₂ heqv)) dStep))⟩
                      | none => .error (.notConvertible "mismatched sorts across beta step")) :
                    Except Decline (Σ u : VLevel,
                      LeanHypothetical.Derives env U (leanSeq Γ (eqJ A₀ (.app (.lam D body) arg) (.sort u))))) =
                    Except.ok ⟨u, d₀⟩ →
                  AllCitedInFacts hs d₀ := by
                intro A₀ d₀ hA₀ hdo
                simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hdo
                cases h1 : whnfStep env hClosed U Γ fuel (.app (.lam D body) arg) with
                | error _ => simp [h1] at hdo
                | ok r1 =>
                    obtain ⟨B', u₁, dStep⟩ := r1
                    simp only [h1] at hdo
                    obtain ⟨hB', hdStep⟩ := ihWhnf Γ _ B' u₁ dStep hΓ hB h1
                    cases h2 : defEqType env hClosed U Γ fuel A₀ B' with
                    | error _ => simp [h2] at hdo
                    | ok r2 =>
                        obtain ⟨u₂, dRest⟩ := r2
                        simp only [h2] at hdo
                        have hdRest := ihDefEq Γ A₀ B' u₂ dRest hΓ hA₀ hB' h2
                        split at hdo
                        · rename_i hu; subst hu
                          cases hdo
                          exact allCited_transD hdRest (allCited_symmD hdStep)
                        · cases hp : proveLevelEquiv U u₁ u₂ with
                          | none => simp [hp] at hdo
                          | some p =>
                              obtain ⟨⟨w₁, w₂, heqv⟩⟩ := p
                              simp only [hp] at hdo
                              cases hdo
                              exact allCited_transD hdRest (allCited_symmD (allCited_convD (allCited_sortEqD (allCited_levelD w₁ w₂ heqv)) hdStep))
              match A, d, hA, hneq, hok with
              | .app (.lam D₁ body₁) a, d, hA, _, hok =>
                  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hok
                  cases h1 : whnfStep env hClosed U Γ fuel (.app (.lam D₁ body₁) a) with
                  | error _ => simp [h1] at hok
                  | ok r1 =>
                      obtain ⟨A', u₁, dStep⟩ := r1
                      simp only [h1] at hok
                      obtain ⟨hA', hdStep⟩ := ihWhnf Γ _ A' u₁ dStep hΓ hA h1
                      cases h2 : defEqType env hClosed U Γ fuel A' (.app (.lam D body) arg) with
                      | error _ => simp [h2] at hok
                      | ok r2 =>
                          obtain ⟨u₂, dRest⟩ := r2
                          simp only [h2] at hok
                          have hdRest := ihDefEq Γ A' _ u₂ dRest hΓ hA' hB h2
                          split at hok
                          · rename_i hu; subst hu
                            cases hok
                            exact allCited_transD hdStep hdRest
                          · cases hp : proveLevelEquiv U u₁ u₂ with
                            | none => simp [hp] at hok
                            | some p =>
                                obtain ⟨⟨w₁, w₂, heqv⟩⟩ := p
                                simp only [hp] at hok
                                cases hok
                                exact allCited_transD (allCited_convD (allCited_sortEqD (allCited_levelD w₁ w₂ heqv)) hdStep) hdRest
              | .app (.bvar _) _, d, hA, _, hok | .app (.sort _) _, d, hA, _, hok
              | .app (.const _ _) _, d, hA, _, hok | .app (.app _ _) _, d, hA, _, hok
              | .app (.forallE _ _) _, d, hA, _, hok
              | .bvar _, d, hA, _, hok | .sort _, d, hA, _, hok | .const _ _, d, hA, _, hok
              | .lam _ _, d, hA, _, hok | .forallE _ _, d, hA, _, hok =>
                  exact hRight _ d hA hok
          | .bvar _, .bvar _ | .bvar _, .sort _ | .bvar _, .const _ _ | .bvar _, .lam _ _ | .bvar _, .forallE _ _
          | .bvar _, .app (.bvar _) _ | .bvar _, .app (.sort _) _ | .bvar _, .app (.const _ _) _ | .bvar _, .app (.app _ _) _ | .bvar _, .app (.forallE _ _) _
          | .sort _, .bvar _ | .sort _, .const _ _ | .sort _, .lam _ _ | .sort _, .forallE _ _
          | .sort _, .app (.bvar _) _ | .sort _, .app (.sort _) _ | .sort _, .app (.const _ _) _ | .sort _, .app (.app _ _) _ | .sort _, .app (.forallE _ _) _
          | .const _ _, .bvar _ | .const _ _, .sort _ | .const _ _, .const _ _ | .const _ _, .lam _ _ | .const _ _, .forallE _ _
          | .const _ _, .app (.bvar _) _ | .const _ _, .app (.sort _) _ | .const _ _, .app (.const _ _) _ | .const _ _, .app (.app _ _) _ | .const _ _, .app (.forallE _ _) _
          | .lam _ _, .bvar _ | .lam _ _, .sort _ | .lam _ _, .const _ _ | .lam _ _, .lam _ _ | .lam _ _, .forallE _ _
          | .lam _ _, .app (.bvar _) _ | .lam _ _, .app (.sort _) _ | .lam _ _, .app (.const _ _) _ | .lam _ _, .app (.app _ _) _ | .lam _ _, .app (.forallE _ _) _
          | .forallE _ _, .bvar _ | .forallE _ _, .sort _ | .forallE _ _, .const _ _ | .forallE _ _, .lam _ _
          | .forallE _ _, .app (.bvar _) _ | .forallE _ _, .app (.sort _) _ | .forallE _ _, .app (.const _ _) _ | .forallE _ _, .app (.app _ _) _ | .forallE _ _, .app (.forallE _ _) _
          | .app (.bvar _) _, .bvar _ | .app (.bvar _) _, .sort _ | .app (.bvar _) _, .const _ _ | .app (.bvar _) _, .lam _ _ | .app (.bvar _) _, .forallE _ _
          | .app (.bvar _) _, .app (.bvar _) _ | .app (.bvar _) _, .app (.sort _) _ | .app (.bvar _) _, .app (.const _ _) _ | .app (.bvar _) _, .app (.app _ _) _ | .app (.bvar _) _, .app (.forallE _ _) _
          | .app (.sort _) _, .bvar _ | .app (.sort _) _, .sort _ | .app (.sort _) _, .const _ _ | .app (.sort _) _, .lam _ _ | .app (.sort _) _, .forallE _ _
          | .app (.sort _) _, .app (.bvar _) _ | .app (.sort _) _, .app (.sort _) _ | .app (.sort _) _, .app (.const _ _) _ | .app (.sort _) _, .app (.app _ _) _ | .app (.sort _) _, .app (.forallE _ _) _
          | .app (.const _ _) _, .bvar _ | .app (.const _ _) _, .sort _ | .app (.const _ _) _, .const _ _ | .app (.const _ _) _, .lam _ _ | .app (.const _ _) _, .forallE _ _
          | .app (.const _ _) _, .app (.bvar _) _ | .app (.const _ _) _, .app (.sort _) _ | .app (.const _ _) _, .app (.const _ _) _ | .app (.const _ _) _, .app (.app _ _) _ | .app (.const _ _) _, .app (.forallE _ _) _
          | .app (.app _ _) _, .bvar _ | .app (.app _ _) _, .sort _ | .app (.app _ _) _, .const _ _ | .app (.app _ _) _, .lam _ _ | .app (.app _ _) _, .forallE _ _
          | .app (.app _ _) _, .app (.bvar _) _ | .app (.app _ _) _, .app (.sort _) _ | .app (.app _ _) _, .app (.const _ _) _ | .app (.app _ _) _, .app (.app _ _) _ | .app (.app _ _) _, .app (.forallE _ _) _
          | .app (.forallE _ _) _, .bvar _ | .app (.forallE _ _) _, .sort _ | .app (.forallE _ _) _, .const _ _ | .app (.forallE _ _) _, .lam _ _ | .app (.forallE _ _) _, .forallE _ _
          | .app (.forallE _ _) _, .app (.bvar _) _ | .app (.forallE _ _) _, .app (.sort _) _ | .app (.forallE _ _) _, .app (.const _ _) _ | .app (.forallE _ _) _, .app (.app _ _) _ | .app (.forallE _ _) _, .app (.forallE _ _) _ =>
              simp at hok
      · -- inferType
        intro Γ e T d hΓ he hok
        unfold inferType at hok
        match e with
        | .bvar i =>
            cases hl : lookupVar Γ i with
            | none => simp [hl] at hok
            | some p =>
                obtain ⟨A, x⟩ := p
                simp only [hl] at hok
                cases hok
                refine ⟨fun c hc => ?_, allCited_varD x, fun _ hc => by simp [constRefs] at hc⟩
                obtain ⟨B, hBmem, hBc⟩ := lookupVar_constRefs hl c hc
                exact hΓ B hBmem c hBc
        | .sort l =>
            cases hp : proveLevelWF U l with
            | none => simp [hp] at hok
            | some p =>
                obtain ⟨hw⟩ := p
                simp only [hp] at hok
                cases hok
                exact ⟨fun _ hc => by simp [constRefs] at hc,
                  allCited_sortEqD (allCited_levelD hw hw rfl),
                  fun _ hc => by simp [constRefs] at hc⟩
        | .const c ls =>
            cases hlc : lookupConst env c with
            | none => simp [hlc] at hok
            | some p =>
                obtain ⟨ci, ⟨hc⟩⟩ := p
                simp only [hlc] at hok
                split at hok
                · rename_i hlen
                  cases hwf : proveLevelsWF U ls with
                  | none => simp [hwf] at hok
                  | some p =>
                      obtain ⟨hw⟩ := p
                      simp only [hwf] at hok
                      cases hok
                      have hcAl : Allowed c := he c (by simp [constRefs])
                      refine ⟨allowedExpr_instL (hAlClosed c ci hc hcAl),
                        allCited_constD hClosed hc hw hw hlen (refl_forall2_equiv ls) (hAlFacts c ci hc hcAl),
                        fun c' hc' => ?_⟩
                      simp only [constRefs, List.mem_singleton] at hc'
                      subst hc'
                      simp [hc]
                · cases hok
        | .lam A b =>
            have hA : AllowedExpr Allowed A := fun c hc => he c (by simp [constRefs, hc])
            have hb : AllowedExpr Allowed b := fun c hc => he c (by simp [constRefs, hc])
            simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hok
            cases h1 : inferType env hClosed U Γ fuel A with
            | error _ => simp [h1] at hok
            | ok r1 =>
                obtain ⟨TA, dA⟩ := r1
                simp only [h1] at hok
                obtain ⟨hTA, hdA, hEnvA⟩ := ihInfer Γ A TA dA hΓ hA h1
                cases h2 : ensureSort env hClosed U Γ fuel A TA dA with
                | error _ => simp [h2] at hok
                | ok r2 =>
                    obtain ⟨u, dASort⟩ := r2
                    simp only [h2] at hok
                    have hdASort := ihSort Γ A TA dA u dASort hΓ hTA hdA h2
                    cases h3 : inferType env hClosed U (A :: Γ) fuel b with
                    | error _ => simp [h3] at hok
                    | ok r3 =>
                        obtain ⟨B, db⟩ := r3
                        simp only [h3] at hok
                        cases hok
                        obtain ⟨hB, hdb, hEnvb⟩ := ihInfer (A :: Γ) b B db (allowedCtx_cons hA hΓ) hb h3
                        refine ⟨fun c hc => ?_, allCited_lamD hdASort hdb, fun c hc => ?_⟩
                        · simp only [constRefs, List.mem_append] at hc
                          rcases hc with h1' | h2'
                          · exact hA c h1'
                          · exact hB c h2'
                        · simp only [constRefs, List.mem_append] at hc
                          rcases hc with h1' | h2'
                          · exact hEnvA c h1'
                          · exact hEnvb c h2'
        | .forallE A B =>
            have hA : AllowedExpr Allowed A := fun c hc => he c (by simp [constRefs, hc])
            have hB : AllowedExpr Allowed B := fun c hc => he c (by simp [constRefs, hc])
            simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hok
            cases h1 : inferType env hClosed U Γ fuel A with
            | error _ => simp [h1] at hok
            | ok r1 =>
                obtain ⟨TA, dA⟩ := r1
                simp only [h1] at hok
                obtain ⟨hTA, hdA, hEnvA⟩ := ihInfer Γ A TA dA hΓ hA h1
                cases h2 : ensureSort env hClosed U Γ fuel A TA dA with
                | error _ => simp [h2] at hok
                | ok r2 =>
                    obtain ⟨u, dASort⟩ := r2
                    simp only [h2] at hok
                    have hdASort := ihSort Γ A TA dA u dASort hΓ hTA hdA h2
                    cases h3 : inferType env hClosed U (A :: Γ) fuel B with
                    | error _ => simp [h3] at hok
                    | ok r3 =>
                        obtain ⟨TB, dB⟩ := r3
                        simp only [h3] at hok
                        obtain ⟨hTB, hdB, hEnvB⟩ := ihInfer (A :: Γ) B TB dB (allowedCtx_cons hA hΓ) hB h3
                        cases h4 : ensureSort env hClosed U (A :: Γ) fuel B TB dB with
                        | error _ => simp [h4] at hok
                        | ok r4 =>
                            obtain ⟨v, dBSort⟩ := r4
                            simp only [h4] at hok
                            cases hok
                            have hdBSort := ihSort (A :: Γ) B TB dB v dBSort (allowedCtx_cons hA hΓ) hTB hdB h4
                            refine ⟨fun _ hc => by simp [constRefs] at hc,
                              allCited_piD hdASort hdBSort, fun c hc => ?_⟩
                            simp only [constRefs, List.mem_append] at hc
                            rcases hc with h1' | h2'
                            · exact hEnvA c h1'
                            · exact hEnvB c h2'
        | .app f a =>
            have hf : AllowedExpr Allowed f := fun c hc => he c (by simp [constRefs, hc])
            have ha : AllowedExpr Allowed a := fun c hc => he c (by simp [constRefs, hc])
            simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hok
            cases h1 : inferType env hClosed U Γ fuel f with
            | error _ => simp [h1] at hok
            | ok r1 =>
                obtain ⟨Tf, df⟩ := r1
                simp only [h1] at hok
                obtain ⟨hTf, hdf, hEnvf⟩ := ihInfer Γ f Tf df hΓ hf h1
                cases h2 : ensurePi env hClosed U Γ fuel f Tf df with
                | error _ => simp [h2] at hok
                | ok r2 =>
                    obtain ⟨A, B, dfPi⟩ := r2
                    simp only [h2] at hok
                    obtain ⟨hA, hB, hdfPi⟩ := ihPi Γ f Tf df A B dfPi hΓ hTf hdf h2
                    cases h3 : inferType env hClosed U Γ fuel a with
                    | error _ => simp [h3] at hok
                    | ok r3 =>
                        obtain ⟨Ta, da⟩ := r3
                        simp only [h3] at hok
                        obtain ⟨hTa, hda, hEnva⟩ := ihInfer Γ a Ta da hΓ ha h3
                        have hEnvApp : ∀ c ∈ constRefs (.app f a), (env.constants c).isSome = true := by
                          intro c hc
                          simp only [constRefs, List.mem_append] at hc
                          rcases hc with h1' | h2'
                          · exact hEnvf c h1'
                          · exact hEnva c h2'
                        split at hok
                        · rename_i hEq
                          cases hok
                          exact ⟨allowedExpr_inst hB ha,
                            allCited_appD hdfPi ((allCited_eq_rec_concl hEq da).mpr hda), hEnvApp⟩
                        · cases h4 : defEqType env hClosed U Γ fuel Ta A with
                          | error _ => simp [h4] at hok
                          | ok r4 =>
                              obtain ⟨u, dConv⟩ := r4
                              simp only [h4] at hok
                              cases hok
                              exact ⟨allowedExpr_inst hB ha,
                                allCited_appD hdfPi (allCited_convD (ihDefEq Γ Ta A u dConv hΓ hTa hA h4) hda),
                                hEnvApp⟩

end CitationInvariants

/-- Paired formation (`d.type : Prop`) and value (`d.value : d.type`) derivations
in the single authored `LeanLogicSource` system (`LeanHypothetical.Derives`). -/
structure TheoremDerivations (env : VEnv) (d : ArenaTheorem) where
  formation : LeanHypothetical.Derives env d.levelParams.length
    (leanSeq [] (eqJ d.type d.type (.sort .zero)))
  value : LeanHypothetical.Derives env d.levelParams.length
    (leanSeq [] (eqJ d.value d.value d.type))

/-- Reconstruct both the formation derivation (`U ; [] ⊢ eq(type, type, Prop)`) and the
value derivation (`U ; [] ⊢ eq(value, value, type)`) in `LeanHypothetical.Derives`
(`LeanLogicSource.theory`) for a decoded `ArenaTheorem` against the strictly preceding
closed admitted history `hist`. Declines with `Decline.formationNotEstablished` when
the inferred sort `u` of `d.type` cannot be proved equivalent to `0` (`Prop`). -/
def reconstructTheoremWithFormation
    (hist : List (Lean.Name × VConstant))
    (hcl : ∀ p ∈ hist, p.2.type.ClosedN 0)
    (d : ArenaTheorem) (fuel : Nat := 128) :
    Except Decline (TheoremDerivations (envOfHistory hist) d) := do
  let env := envOfHistory hist
  let hClosed := envClosed_of_history hcl
  let U := d.levelParams.length
  -- Verify and certify theorem type formation in Prop (Sort 0)
  let ⟨Tty, dTty⟩ ← inferType env hClosed U [] fuel d.type
  let ⟨u, du⟩ ← ensureSort env hClosed U [] fuel d.type Tty dTty
  let dForm : LeanHypothetical.Derives env U (leanSeq [] (eqJ d.type d.type (.sort .zero))) ←
    match proveLevelEquiv U u .zero with
    | none => throw (.formationNotEstablished (formatLevel u) (findNonZeroValuation U u))
    | some ⟨⟨huWF, h0WF, hu0⟩⟩ =>
      if hEq0 : u = .zero then
        pure (hEq0 ▸ du)
      else
        pure (convD (u := .succ u) (sortEqD (levelD huWF h0WF hu0)) du)
  -- Infer proof value type and convert to declared theorem type
  let ⟨Tv, dv⟩ ← inferType env hClosed U [] fuel d.value
  let dVal : LeanHypothetical.Derives env U (leanSeq [] (eqJ d.value d.value d.type)) ←
    if hEq : Tv = d.type then
      pure (hEq ▸ dv)
    else do
      let ⟨uConv, dConv⟩ ← defEqType env hClosed U [] fuel Tv d.type
      pure (convD (u := uConv) dConv dv)
  return ⟨dForm, dVal⟩

/-- Reconstruct a complete `LeanHypothetical.Derives` (`LeanLogicSource.theory`) derivation
of `U ; [] ⊢ eq(value, value, type)` for a decoded `ArenaTheorem` against the strictly
preceding closed admitted history `hist`. Also verifies that `d.type : Prop` (`Sort 0`). -/
def reconstructTheorem
    (hist : List (Lean.Name × VConstant))
    (hcl : ∀ p ∈ hist, p.2.type.ClosedN 0)
    (d : ArenaTheorem) (fuel : Nat := 128) :
    Except Decline (LeanHypothetical.Derives (envOfHistory hist) d.levelParams.length
      (leanSeq [] (eqJ d.value d.value d.type))) :=
  (reconstructTheoremWithFormation hist hcl d fuel).map (·.value)

/-- Soundness of `reconstructTheoremWithFormation`: both the formation and value
derivations entail `lean4lean`'s `VEnv.IsDefEq`. -/
theorem reconstructTheoremWithFormation_sound
    {hist : List (Lean.Name × VConstant)}
    {hcl : ∀ p ∈ hist, p.2.type.ClosedN 0}
    {d : ArenaTheorem} {fuel : Nat}
    {res : TheoremDerivations (envOfHistory hist) d}
    (_ : reconstructTheoremWithFormation hist hcl d fuel = .ok res) :
    (envOfHistory hist).IsDefEq d.levelParams.length [] d.type d.type (.sort .zero) ∧
    (envOfHistory hist).IsDefEq d.levelParams.length [] d.value d.value d.type :=
  ⟨LeanHypothetical.sound res.formation rfl, LeanHypothetical.sound res.value rfl⟩

/-- Authored `.module` bridge for `reconstructTheoremWithFormation`: both the formation
and value derivations witness `LeanLogicSource.derives`. -/
theorem reconstructTheoremWithFormation_leanLogicSource
    {hist : List (Lean.Name × VConstant)}
    {hcl : ∀ p ∈ hist, p.2.type.ClosedN 0}
    {d : ArenaTheorem} {fuel : Nat}
    {res : TheoremDerivations (envOfHistory hist) d}
    (_ : reconstructTheoremWithFormation hist hcl d fuel = .ok res) :
    LeanLogicSource.derives (envOfHistory hist) d.levelParams.length LeanLogicSource.source
      (leanSeq [] (eqJ d.type d.type (.sort .zero))) ∧
    LeanLogicSource.derives (envOfHistory hist) d.levelParams.length LeanLogicSource.source
      (leanSeq [] (eqJ d.value d.value d.type)) :=
  ⟨⟨leanRows, LeanLogicSource.rules_read, ⟨res.formation⟩⟩,
   ⟨leanRows, LeanLogicSource.rules_read, ⟨res.value⟩⟩⟩

/-- Soundness of `reconstructTheorem`: any returned derivation entails `lean4lean`'s `VEnv.IsDefEq`. -/
theorem reconstructTheorem_sound
    {hist : List (Lean.Name × VConstant)}
    {hcl : ∀ p ∈ hist, p.2.type.ClosedN 0}
    {d : ArenaTheorem} {fuel : Nat}
    {deriv : LeanHypothetical.Derives (envOfHistory hist) d.levelParams.length
      (leanSeq [] (eqJ d.value d.value d.type))}
    (_ : reconstructTheorem hist hcl d fuel = .ok deriv) :
    (envOfHistory hist).IsDefEq d.levelParams.length [] d.value d.value d.type :=
  LeanHypothetical.sound deriv rfl

/-- Authored `.module` bridge: any returned derivation witnesses `LeanLogicSource.derives`
against the exact parsed `LeanLogic.module` source (`LeanLogicSource.rules_read`). -/
theorem reconstructTheorem_leanLogicSource
    {hist : List (Lean.Name × VConstant)}
    {hcl : ∀ p ∈ hist, p.2.type.ClosedN 0}
    {d : ArenaTheorem} {fuel : Nat}
    {deriv : LeanHypothetical.Derives (envOfHistory hist) d.levelParams.length
      (leanSeq [] (eqJ d.value d.value d.type))}
    (_ : reconstructTheorem hist hcl d fuel = .ok deriv) :
    LeanLogicSource.derives (envOfHistory hist) d.levelParams.length LeanLogicSource.source
      (leanSeq [] (eqJ d.value d.value d.type)) :=
  ⟨leanRows, LeanLogicSource.rules_read, ⟨deriv⟩⟩

/-- Every constant appearing in `d.type` is already present in `hist` whenever
`reconstructTheoremWithFormation` succeeds (maintaining `RevWellOrdered` across declarations). -/
theorem reconstructTheoremWithFormation_type_constRefs_in_hist
    {hist : List (Lean.Name × VConstant)}
    {hcl : ∀ p ∈ hist, p.2.type.ClosedN 0}
    {d : ArenaTheorem} {fuel : Nat}
    {res : TheoremDerivations (envOfHistory hist) d}
    (hok : reconstructTheoremWithFormation hist hcl d fuel = .ok res) :
    ∀ c ∈ constRefs d.type, c ∈ hist.reverse.map Prod.fst := by
  unfold reconstructTheoremWithFormation at hok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hok
  cases h1 : inferType (envOfHistory hist) (envClosed_of_history hcl) d.levelParams.length [] fuel d.type with
  | error _ => simp [h1] at hok
  | ok r1 =>
      obtain ⟨Tty, dTty⟩ := r1
      have hinvT := (reconstruct_invariants (envOfHistory hist) (envClosed_of_history hcl)
        d.levelParams.length (hist.map fun p => declarationApart p.1 p.2)
        (fun _ => True)
        (fun _ _ _ _ _ _ => trivial)
        (fun c ci hc _ => by
          change ((hist.find? fun p => p.1 == c).map Prod.snd) = some ci at hc
          cases hf : hist.find? (fun p => p.1 == c) with
          | none => simp [hf] at hc
          | some p =>
              simp only [hf, Option.map_some, Option.some.injEq] at hc
              have hbeq : (p.1 == c) = true := List.find?_some (p := fun (p : Lean.Name × VConstant) => p.1 == c) hf
              have hp1 : p.1 = c := beq_iff_eq.mp hbeq
              have hpeq : p = (c, ci) := Prod.ext hp1 hc
              subst hpeq
              exact List.mem_map.mpr ⟨(c, ci), List.mem_of_find?_eq_some hf, rfl⟩)
        fuel).2.2.2.2
      obtain ⟨_, _, hEnv⟩ := hinvT [] d.type Tty dTty (fun _ h => nomatch h) (fun _ _ => trivial) h1
      intro c hc
      have his := hEnv c hc
      change ((hist.find? fun p => p.1 == c).map Prod.snd).isSome = true at his
      cases hf : hist.find? (fun p => p.1 == c) with
      | none => simp [hf] at his
      | some p =>
          have hbeq : (p.1 == c) = true := List.find?_some (p := fun (p : Lean.Name × VConstant) => p.1 == c) hf
          have hp1 : p.1 = c := beq_iff_eq.mp hbeq
          have hmem : p ∈ hist.reverse := List.mem_reverse.mpr (List.mem_of_find?_eq_some hf)
          exact List.mem_map.mpr ⟨p, hmem, hp1⟩

/-- Every constant appearing in `d.type` is already present in `hist` whenever
`reconstructTheorem` succeeds (maintaining `RevWellOrdered` across declarations). -/
theorem reconstructTheorem_type_constRefs_in_hist
    {hist : List (Lean.Name × VConstant)}
    {hcl : ∀ p ∈ hist, p.2.type.ClosedN 0}
    {d : ArenaTheorem} {fuel : Nat}
    {deriv : LeanHypothetical.Derives (envOfHistory hist) d.levelParams.length
      (leanSeq [] (eqJ d.value d.value d.type))}
    (hok : reconstructTheorem hist hcl d fuel = .ok deriv) :
    ∀ c ∈ constRefs d.type, c ∈ hist.reverse.map Prod.fst := by
  unfold reconstructTheorem at hok
  cases h : reconstructTheoremWithFormation hist hcl d fuel with
  | error _ => simp [h, Except.map] at hok
  | ok res => exact reconstructTheoremWithFormation_type_constRefs_in_hist h

/-- **Theorem replacing runtime citation checks for both formation and value derivations**:
whenever `hist` is well-ordered (`RevWellOrdered hist.reverse`), every constant or equation
invoked in `res.formation` is already present in `ArenaStatement.citedTypeAdmitted hist d`'s
`worldHas` hypotheses, and every constant or equation invoked in `res.value` is already
present in `ArenaStatement.citedAdmitted hist d`'s `worldHas` hypotheses. -/
theorem reconstructTheoremWithFormation_allCited
    {hist : List (Lean.Name × VConstant)}
    (hcl : ∀ p ∈ hist, p.2.type.ClosedN 0)
    (hwo : RevWellOrdered hist.reverse)
    {d : ArenaTheorem} {fuel : Nat}
    {res : TheoremDerivations (envOfHistory hist) d}
    (hok : reconstructTheoremWithFormation hist hcl d fuel = .ok res) :
    AllCitedInFacts ((citedTypeAdmitted hist d).map fun (c, ci) => worldHas c ci) res.formation ∧
    AllCitedInFacts ((citedAdmitted hist d).map fun (c, ci) => worldHas c ci) res.value := by
  -- Formation invariant over `citedTypeAdmitted`
  let factsForm := (citedTypeAdmitted hist d).map fun (c, ci) => worldHas c ci
  let AllowedForm : Lean.Name → Prop :=
    fun c => ∀ ci, (envOfHistory hist).constants c = some ci → (c, ci) ∈ citedTypeAdmitted hist d
  have hAlFormClosed : ∀ c ci, (envOfHistory hist).constants c = some ci → AllowedForm c →
      AllowedExpr AllowedForm ci.type := by
    intro c ci hc hAl c' hc' ci' hc'env
    have hmemCited : (c, ci) ∈ citedTypeAdmitted hist d := hAl ci hc
    have hmemRev : (c, ci) ∈ collectCitedRev (constRefs d.type) hist.reverse :=
      List.mem_reverse.mp hmemCited
    obtain ⟨ci'', hci''⟩ := collectCitedRev_closed hwo hmemRev hc'
    have hmemHist1 : (c', ci'') ∈ hist :=
      List.mem_reverse.mp (collectCitedRev_mem_of_rev hci'')
    have hmemHist2 : (c', ci') ∈ hist :=
      (envOfHistory_constants_eq_some_iff hwo).mp hc'env
    have hfind1 := find?_eq_some_of_mem_nodup (hist_nodup_of_revWellOrdered hwo) hmemHist1
    have hfind2 := find?_eq_some_of_mem_nodup (hist_nodup_of_revWellOrdered hwo) hmemHist2
    have hEq : ci'' = ci' := congrArg Prod.snd (Option.some.inj (hfind1.symm.trans hfind2))
    subst hEq
    exact List.mem_reverse.mpr hci''
  have hAlFormFacts : ∀ c ci, (envOfHistory hist).constants c = some ci → AllowedForm c →
      declarationApart c ci ∈ factsForm := by
    intro c ci hc hAl
    exact List.mem_map.mpr ⟨(c, ci), hAl ci hc, rfl⟩
  have hAlFormType : AllowedExpr AllowedForm d.type := by
    intro c hc ci hconst
    have hmem : (c, ci) ∈ hist.reverse :=
      List.mem_reverse.mpr ((envOfHistory_constants_eq_some_iff hwo).mp hconst)
    exact List.mem_reverse.mpr (collectCitedRev_mem_of_needed hmem hc)
  have hinvForm := reconstruct_invariants (envOfHistory hist) (envClosed_of_history hcl)
    d.levelParams.length factsForm AllowedForm hAlFormClosed hAlFormFacts fuel
  obtain ⟨_, ihSortForm, _, _, ihInferForm⟩ := hinvForm
  -- Value invariant over `citedAdmitted`
  let facts := (citedAdmitted hist d).map fun (c, ci) => worldHas c ci
  let Allowed : Lean.Name → Prop :=
    fun c => ∀ ci, (envOfHistory hist).constants c = some ci → (c, ci) ∈ citedAdmitted hist d
  have hAlClosed : ∀ c ci, (envOfHistory hist).constants c = some ci → Allowed c →
      AllowedExpr Allowed ci.type := by
    intro c ci hc hAl c' hc' ci' hc'env
    have hmemCited : (c, ci) ∈ citedAdmitted hist d := hAl ci hc
    have hmemRev : (c, ci) ∈ collectCitedRev (constRefs d.type ++ constRefs d.value) hist.reverse :=
      List.mem_reverse.mp hmemCited
    obtain ⟨ci'', hci''⟩ := collectCitedRev_closed hwo hmemRev hc'
    have hmemHist1 : (c', ci'') ∈ hist :=
      List.mem_reverse.mp (collectCitedRev_mem_of_rev hci'')
    have hmemHist2 : (c', ci') ∈ hist :=
      (envOfHistory_constants_eq_some_iff hwo).mp hc'env
    have hfind1 := find?_eq_some_of_mem_nodup (hist_nodup_of_revWellOrdered hwo) hmemHist1
    have hfind2 := find?_eq_some_of_mem_nodup (hist_nodup_of_revWellOrdered hwo) hmemHist2
    have hEq : ci'' = ci' := congrArg Prod.snd (Option.some.inj (hfind1.symm.trans hfind2))
    subst hEq
    exact List.mem_reverse.mpr hci''
  have hAlFacts : ∀ c ci, (envOfHistory hist).constants c = some ci → Allowed c →
      declarationApart c ci ∈ facts := by
    intro c ci hc hAl
    exact List.mem_map.mpr ⟨(c, ci), hAl ci hc, rfl⟩
  have hAlType : AllowedExpr Allowed d.type := by
    intro c hc ci hconst
    have hmem : (c, ci) ∈ hist.reverse :=
      List.mem_reverse.mpr ((envOfHistory_constants_eq_some_iff hwo).mp hconst)
    exact List.mem_reverse.mpr
      (collectCitedRev_mem_of_needed hmem (List.mem_append_left _ hc))
  have hAlVal : AllowedExpr Allowed d.value := by
    intro c hc ci hconst
    have hmem : (c, ci) ∈ hist.reverse :=
      List.mem_reverse.mpr ((envOfHistory_constants_eq_some_iff hwo).mp hconst)
    exact List.mem_reverse.mpr
      (collectCitedRev_mem_of_needed hmem (List.mem_append_right _ hc))
  have hinv := reconstruct_invariants (envOfHistory hist) (envClosed_of_history hcl)
    d.levelParams.length facts Allowed hAlClosed hAlFacts fuel
  obtain ⟨_, _, _, ihDefEq, ihInfer⟩ := hinv
  unfold reconstructTheoremWithFormation at hok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hok
  cases h1 : inferType (envOfHistory hist) (envClosed_of_history hcl) d.levelParams.length [] fuel d.type with
  | error _ => simp [h1] at hok
  | ok r1 =>
      obtain ⟨Tty, dTty⟩ := r1
      simp only [h1] at hok
      obtain ⟨hTtyForm, hdTtyForm, _⟩ := ihInferForm [] d.type Tty dTty (fun _ h => nomatch h) hAlFormType h1
      cases h2 : ensureSort (envOfHistory hist) (envClosed_of_history hcl) d.levelParams.length [] fuel d.type Tty dTty with
      | error _ => simp [h2] at hok
      | ok r2 =>
          obtain ⟨u, du⟩ := r2
          simp only [h2] at hok
          have hduForm := ihSortForm [] d.type Tty dTty u du (fun _ h => nomatch h) hTtyForm hdTtyForm h2
          cases h3 : proveLevelEquiv d.levelParams.length u .zero with
          | none => simp [h3] at hok
          | some p3 =>
              obtain ⟨⟨huWF, h0WF, hu0⟩⟩ := p3
              simp only [h3] at hok
              by_cases hEq0 : u = .zero
              all_goals
                simp only [hEq0, ↓reduceDIte] at hok
                cases h4 : inferType (envOfHistory hist) (envClosed_of_history hcl) d.levelParams.length [] fuel d.value with
                | error _ => simp [h4] at hok
                | ok r4 =>
                    obtain ⟨Tv, dv⟩ := r4
                    simp only [h4] at hok
                    obtain ⟨hTv, hdv, _⟩ := ihInfer [] d.value Tv dv (fun _ h => nomatch h) hAlVal h4
                    split at hok
                    · rename_i hEq
                      simp only [Except.ok.injEq] at hok
                      subst hok
                      refine ⟨?_, (allCited_eq_rec_concl hEq dv).mpr hdv⟩
                      first
                        | (subst hEq0; exact hduForm)
                        | exact allCited_convD (allCited_sortEqD (allCited_levelD huWF h0WF hu0)) hduForm
                    · cases h5 : defEqType (envOfHistory hist) (envClosed_of_history hcl) d.levelParams.length [] fuel Tv d.type with
                      | error _ => simp [h5] at hok
                      | ok r5 =>
                          obtain ⟨uConv, dConv⟩ := r5
                          simp only [h5, Except.ok.injEq] at hok
                          subst hok
                          refine ⟨?_, allCited_convD (ihDefEq [] Tv d.type uConv dConv (fun _ h => nomatch h) hTv hAlType h5) hdv⟩
                          first
                            | (subst hEq0; exact hduForm)
                            | exact allCited_convD (allCited_sortEqD (allCited_levelD huWF h0WF hu0)) hduForm
where
  collectCitedRev_mem_of_rev {needed : List Lean.Name}
      {xs : List (Lean.Name × VConstant)} {p : Lean.Name × VConstant}
      (h : p ∈ collectCitedRev needed xs) : p ∈ xs := by
    induction xs generalizing needed with
    | nil => simp [collectCitedRev] at h
    | cons hd tl ih =>
        obtain ⟨c, ci⟩ := hd
        unfold collectCitedRev at h
        split at h
        · rcases List.mem_cons.mp h with rfl | htl
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ih htl)
        · exact List.mem_cons_of_mem _ (ih h)

/-- **Theorem replacing the runtime `checkAllCited` check**:
whenever `hist` is well-ordered (`RevWellOrdered hist.reverse`), every constant or equation
invoked in the derivation returned by `reconstructTheorem hist hcl d fuel` is already
present in `ArenaStatement.citedAdmitted hist d`'s binder-apart `worldHas` hypotheses. -/
theorem reconstructTheorem_allCited
    {hist : List (Lean.Name × VConstant)}
    (hcl : ∀ p ∈ hist, p.2.type.ClosedN 0)
    (hwo : RevWellOrdered hist.reverse)
    {d : ArenaTheorem} {fuel : Nat}
    {deriv : LeanHypothetical.Derives (envOfHistory hist) d.levelParams.length
      (leanSeq [] (eqJ d.value d.value d.type))}
    (hok : reconstructTheorem hist hcl d fuel = .ok deriv) :
    AllCitedInFacts ((citedAdmitted hist d).map fun (c, ci) => worldHas c ci) deriv := by
  unfold reconstructTheorem at hok
  cases h : reconstructTheoremWithFormation hist hcl d fuel with
  | error _ => simp [h, Except.map] at hok
  | ok res =>
      simp only [h, Except.map, Except.ok.injEq] at hok
      subst hok
      exact (reconstructTheoremWithFormation_allCited hcl hwo h).2

#print axioms envClosed_of_history
#print axioms checkWorldFacts_licensed_apart
#print axioms checkWorldFacts_reflect_constant_apart
#print axioms altered_constant_type_unlicensed
#print axioms reconstructTheoremWithFormation_sound
#print axioms reconstructTheoremWithFormation_leanLogicSource
#print axioms reconstructTheoremWithFormation_type_constRefs_in_hist
#print axioms reconstructTheoremWithFormation_allCited
#print axioms reconstructTheorem_sound
#print axioms reconstructTheorem_leanLogicSource
#print axioms reconstructTheorem_type_constRefs_in_hist
#print axioms reconstructTheorem_allCited

/-! ## Mixed declaration (`thm` + safe non-mutual `def`) history, licensing, and β+δ reconstructor -/

theorem allCited_extraD {env : VEnv} {U n : Nat} {H : List LJ} {hs : List Term}
    (closed : LeanCore.EnvClosed env) {df : VDefEq} {ls : List VLevel}
    (hd : env.defeqs df) (w : ∀ l ∈ ls, l.WF U) (hl : ls.length = df.uvars)
    (hmem : equationApart df ∈ hs) :
    AllCitedInFacts hs (extraD (n := n) (H := H) closed hd w hl) :=
  hmem

theorem allCited_eq_rec_lhs {env : VEnv} {U : Nat} {hs : List Term}
    {n : Nat} {H : List LJ} {e₁ e₁' e₂ T : VExpr}
    (h : e₁ = e₁') (d : LeanHypothetical.Derives env U ⟨n, H, eqJ e₁ e₂ T⟩) :
    AllCitedInFacts hs (h ▸ d : LeanHypothetical.Derives env U ⟨n, H, eqJ e₁' e₂ T⟩) ↔
      AllCitedInFacts hs d := by
  subst h
  exact Iff.rfl

theorem allCited_eq_rec_rhs {env : VEnv} {U : Nat} {hs : List Term}
    {n : Nat} {H : List LJ} {e₁ e₂ e₂' T : VExpr}
    (h : e₂ = e₂') (d : LeanHypothetical.Derives env U ⟨n, H, eqJ e₁ e₂ T⟩) :
    AllCitedInFacts hs (h ▸ d : LeanHypothetical.Derives env U ⟨n, H, eqJ e₁ e₂' T⟩) ↔
      AllCitedInFacts hs d := by
  subst h
  exact Iff.rfl

theorem const_params_instL (c : Lean.Name) {n : Nat} (ls : List VLevel)
    (h : ls.length = n) :
    (VExpr.const c (VLevel.params n)).instL ls = .const c ls :=
  congrArg (VExpr.const c) (VLevel.inst_map_id h)

def proveLevelsEquiv (U : Nat) : (ls₁ ls₂ : List VLevel) →
    Option (PLift ((∀ l ∈ ls₁, l.WF U) ∧ (∀ l ∈ ls₂, l.WF U) ∧ List.Forall₂ (· ≈ ·) ls₁ ls₂))
  | [], [] => some (PLift.up ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), List.Forall₂.nil⟩)
  | l₁ :: ls₁, l₂ :: ls₂ => do
    let ⟨⟨w₁, w₂, heqv⟩⟩ ← proveLevelEquiv U l₁ l₂
    let ⟨⟨ws₁, ws₂, heqvs⟩⟩ ← proveLevelsEquiv U ls₁ ls₂
    return ⟨⟨
      fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact w₁
        · exact ws₁ x hmem,
      fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact w₂
        · exact ws₂ x hmem,
      .cons heqv heqvs⟩⟩
  | _, _ => none

/-- Well-formedness of a block-atomic admitted entry: every constant type and every equation
is closed (`AdmittedEntryClosed`). -/
def AdmittedEntryWF (e : AdmittedEntry) : Prop :=
  AdmittedEntryClosed e

theorem admittedEntryWF_ofDecl (d : ArenaDecl) :
    AdmittedEntryWF (AdmittedEntry.ofDecl d) :=
  admittedEntryClosed_ofDecl d

/-- The `VEnv` determined by an ordered history of block-atomic admitted declarations
(`thm`, `def`, `axiom`, `induct`).
Every entry installs all of `e.consts` and all of `e.defEqs`. -/
def envOfDeclHistory (hist : List AdmittedEntry) : VEnv where
  constants c := ((hist.flatMap (·.consts)).find? fun p => p.1 == c).map Prod.snd
  defeqs df := ∃ e ∈ hist, df ∈ e.defEqs

theorem envClosed_of_declHistory {hist : List AdmittedEntry}
    (hcl : ∀ e ∈ hist, AdmittedEntryClosed e) :
    LeanCore.EnvClosed (envOfDeclHistory hist) where
  constants c ci h := by
    change (((hist.flatMap (·.consts)).find? fun p => p.1 == c).map Prod.snd) = some ci at h
    cases hfind : (hist.flatMap (·.consts)).find? (fun p => p.1 == c) with
    | none => simp [hfind] at h
    | some p =>
      simp only [hfind, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨e, heHist, hpMem⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hfind)
      exact (hcl e heHist).1 p hpMem
  defeqs df h := by
    obtain ⟨e, he, hdf⟩ := h
    exact (hcl e he).2 df hdf

/-- Executable admission-license check for a single binder-apart MM0 world hypothesis
(`has` or `equation`) against a block-atomic admitted declaration history `hist`. -/
def checkDeclWorldFact (hist : List AdmittedEntry) (fact : Term) : Bool :=
  match (hist.flatMap (·.consts)).find? (fun p => decide (fact = declarationApart p.1 p.2)) with
  | some p =>
    match (envOfDeclHistory hist).constants p.1 with
    | some ci' => ci'.uvars == p.2.uvars && ci'.type == p.2.type
    | none => false
  | none =>
    hist.any fun e => e.defEqs.any fun df => decide (fact = equationApart df)

/-- Check that every world hypothesis in `facts` matches an admitted constant or
equation (definition δ-rule or inductive ι/η-rule) in `hist`. -/
def checkDeclWorldFacts (hist : List AdmittedEntry) (facts : List Term) : Bool :=
  facts.all (checkDeclWorldFact hist)

/-- Soundness of `checkDeclWorldFacts`: passing the check entails `LicensedApart (envOfDeclHistory hist)`. -/
theorem checkDeclWorldFacts_licensed_apart {hist : List AdmittedEntry} {facts : List Term}
    (hok : checkDeclWorldFacts hist facts = true) :
    LicensedApart (envOfDeclHistory hist) facts := by
  intro h hmem
  have hf := List.all_eq_true.mp hok h hmem
  unfold checkDeclWorldFact at hf
  cases hfind : (hist.flatMap (·.consts)).find? (fun p => decide (h = declarationApart p.1 p.2)) with
  | some p =>
    simp only [hfind] at hf
    have hdec := List.find?_some hfind
    have heq : h = declarationApart p.1 p.2 := of_decide_eq_true hdec
    cases hconst : (envOfDeclHistory hist).constants p.1 with
    | none => simp [hconst] at hf
    | some ci' =>
      simp only [hconst, Bool.and_eq_true, beq_iff_eq] at hf
      have hci : ci' = p.2 := by
        cases ci'; cases hinfo : p.2
        simp only [hinfo] at hf
        rw [hf.1, hf.2]
      subst hci
      exact .inl ⟨p.1, p.2, hconst, heq⟩
  | none =>
    simp only [hfind] at hf
    obtain ⟨e, heMem, hAny⟩ := List.any_eq_true.mp hf
    obtain ⟨df, hdfMem, hMatch⟩ := List.any_eq_true.mp hAny
    have heq : h = equationApart df := of_decide_eq_true hMatch
    exact .inr ⟨df, ⟨e, heMem, hdfMem⟩, heq⟩

/-- Any MM0 derivation of binder-apart `has E c k (exprApart T)` in `core.mm0` + `alpha.mm0`
from declaration-license-checked hypotheses reflects back to `(envOfDeclHistory hist).constants c = some ci`. -/
theorem checkDeclWorldFacts_reflect_constant_apart
    {sig : TermSignature} {coreRules : List TheoremDecl} {ctx : Kernel.Context}
    {hist : List AdmittedEntry} {facts : List Term}
    (hcore : World.checkTable coreRules = true)
    (hcl : ∀ e ∈ hist, AdmittedEntryClosed e)
    (hlic : checkDeclWorldFacts hist facts = true)
    {c : Lean.Name} {ci : VConstant} (hscoped : ci.type.ClosedN 0)
    (proof : Kernel.Derives sig (fun _ => none) (fun i => (coreRules ++ alphaRuleDecls)[i]?)
      ctx facts (declarationApart c ci)) :
    (envOfDeclHistory hist).constants c = some ci :=
  reflect_constant_apart (world_checkTable_core_plus_alpha hcore)
    (envClosed_of_declHistory hcl) (checkDeclWorldFacts_licensed_apart hlic) hscoped proof

/-- Any MM0 derivation of binder-apart `equation E k l r T` in `core.mm0` + `alpha.mm0`
from declaration-license-checked hypotheses reflects back to `(envOfDeclHistory hist).defeqs df`. -/
theorem checkDeclWorldFacts_reflect_equation_apart
    {sig : TermSignature} {coreRules : List TheoremDecl} {ctx : Kernel.Context}
    {hist : List AdmittedEntry} {facts : List Term}
    (hcore : World.checkTable coreRules = true)
    (hcl : ∀ e ∈ hist, AdmittedEntryClosed e)
    (hlic : checkDeclWorldFacts hist facts = true)
    {df : VDefEq} (hl : df.lhs.ClosedN 0) (hr : df.rhs.ClosedN 0) (ht : df.type.ClosedN 0)
    (proof : Kernel.Derives sig (fun _ => none) (fun i => (coreRules ++ alphaRuleDecls)[i]?)
      ctx facts (equationApart df)) :
    (envOfDeclHistory hist).defeqs df :=
  reflect_equation_apart (world_checkTable_core_plus_alpha hcore)
    (envClosed_of_declHistory hcl) (checkDeclWorldFacts_licensed_apart hlic) ⟨hl, hr, ht⟩ proof

/-- Negative control theorem for Item 2: an altered or forged `equation` world fact not
belonging to `envOfDeclHistory hist` is neither licensed nor accepted by `checkDeclWorldFacts`. -/
theorem altered_def_equation_unlicensed
    {hist : List AdmittedEntry}
    (hcl : ∀ e ∈ hist, AdmittedEntryClosed e)
    {df_bad : VDefEq}
    (hl : df_bad.lhs.ClosedN 0) (hr : df_bad.rhs.ClosedN 0) (ht : df_bad.type.ClosedN 0)
    (hnot : ¬ (envOfDeclHistory hist).defeqs df_bad) :
    ¬ LicensedApart (envOfDeclHistory hist) [equationApart df_bad] ∧
    checkDeclWorldFacts hist [equationApart df_bad] = false := by
  have hnotlic : ¬ LicensedApart (envOfDeclHistory hist) [equationApart df_bad] := by
    intro hlic
    rcases hlic (equationApart df_bad) (List.mem_cons_self ..) with ⟨c', ci', _, heq⟩ | ⟨df', hdf', heq⟩
    · simp [equationApart, declarationApart, op] at heq
    · have hcl' := (envClosed_of_declHistory hcl).defeqs df' hdf'
      have hEq : df_bad = df' :=
        equationApart_injective ⟨hl, hr, ht⟩ hcl' heq
      subst hEq
      exact hnot hdf'
  refine ⟨hnotlic, ?_⟩
  cases hb : checkDeclWorldFacts hist [equationApart df_bad]
  · rfl
  · exact absurd (checkDeclWorldFacts_licensed_apart hb) hnotlic

/-- **Negative control theorem for missing/altered axiom citation**: a `worldHas c ci`
hypothesis whose constant is absent from `hist` (or whose signature differs from the admitted
entry) is neither `LicensedApart` nor accepted by `checkDeclWorldFacts`. -/
theorem missing_or_altered_decl_constant_unlicensed
    {hist : List AdmittedEntry}
    (hcl : ∀ e ∈ hist, AdmittedEntryClosed e)
    {c : Lean.Name} {ci : VConstant} (hclCi : ci.type.ClosedN 0)
    (hne : (envOfDeclHistory hist).constants c ≠ some ci) :
    ¬ LicensedApart (envOfDeclHistory hist) [worldHas c ci] ∧
      checkDeclWorldFacts hist [worldHas c ci] = false := by
  have hnotlic : ¬ LicensedApart (envOfDeclHistory hist) [worldHas c ci] := by
    intro hlic
    rcases hlic (worldHas c ci) (List.mem_cons_self ..) with ⟨c', ci', hc', heq⟩ | ⟨df', _, heq⟩
    · have hcl' := (envClosed_of_declHistory hcl).constants c' ci' hc'
      obtain ⟨rfl, rfl⟩ := worldHas_injective hclCi hcl' heq
      exact hne hc'
    · simp [worldHas, declarationApart, equationApart, op] at heq
  refine ⟨hnotlic, ?_⟩
  cases hb : checkDeclWorldFacts hist [worldHas c ci]
  · rfl
  · exact absurd (checkDeclWorldFacts_licensed_apart hb) hnotlic

/-! ## Well-ordered block-atomic declaration histories and `citedDeclAdmitted` closure -/

/-- A reversed block-atomic declaration history (newest first) is well-ordered when:
1. each entry's own constant names are distinct (`e.names.Nodup`);
2. every constant name in `e` is fresh relative to earlier entries;
3. every constant referenced in `e.depRefs` is either declared in `e` itself (intra-block
   references such as constructors/recursors/ι-rules/mutual blocks) or strictly earlier in `rest`. -/
def RevDeclWellOrdered : List AdmittedEntry → Prop
  | [] => True
  | e :: rest =>
      e.names.Nodup ∧
      (∀ c ∈ e.names, c ∉ rest.flatMap AdmittedEntry.names) ∧
      (∀ c' ∈ e.depRefs, c' ∈ e.names ∨ c' ∈ rest.flatMap AdmittedEntry.names) ∧
      RevDeclWellOrdered rest

theorem revDeclWellOrdered_nodup : ∀ {rev : List AdmittedEntry},
    RevDeclWellOrdered rev → (rev.flatMap AdmittedEntry.names).Nodup
  | [], _ => .nil
  | _ :: _, ⟨hndE, hfresh, _, hrest⟩ =>
    List.nodup_append.mpr ⟨hndE, revDeclWellOrdered_nodup hrest,
      fun c hc _ hc' hEq => hfresh c hc (hEq ▸ hc')⟩

theorem nodup_flatMap_names_reverse {xs : List AdmittedEntry}
    (h : (xs.reverse.flatMap AdmittedEntry.names).Nodup) :
    (xs.flatMap AdmittedEntry.names).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons e rest ih =>
    rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.nodup_append] at h
    rw [List.flatMap_cons, List.nodup_append]
    exact ⟨h.2.1, ih h.1, fun a ha b hb hEq => h.2.2 b (by
      obtain ⟨e', he', hbe'⟩ := List.mem_flatMap.mp hb
      exact List.mem_flatMap.mpr ⟨e', List.mem_reverse.mpr he', hbe'⟩) a ha hEq.symm⟩

theorem declHist_nodup_of_revWellOrdered {hist : List AdmittedEntry}
    (hwo : RevDeclWellOrdered hist.reverse) : (hist.flatMap AdmittedEntry.names).Nodup :=
  nodup_flatMap_names_reverse (revDeclWellOrdered_nodup hwo)

theorem find?_pair_eq_some_of_mem_nodup {xs : List (Lean.Name × VConstant)}
    (hnd : (xs.map Prod.fst).Nodup) {c : Lean.Name} {ci : VConstant}
    (hmem : (c, ci) ∈ xs) :
    xs.find? (fun p => p.1 == c) = some (c, ci) := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp
    · have hne : hd.1 ≠ c := fun hEq =>
        hnd.1 (hEq ▸ List.mem_map.mpr ⟨(c, ci), htl, rfl⟩)
      have hbeq : (hd.1 == c) = false := beq_false_of_ne hne
      simp [List.find?, hbeq, ih hnd.2 htl]

theorem entry_eq_of_const_mem_nodup {xs : List AdmittedEntry}
    (hnd : (xs.flatMap AdmittedEntry.names).Nodup) {e₁ e₂ : AdmittedEntry} {c : Lean.Name}
    (h1 : e₁ ∈ xs) (h2 : e₂ ∈ xs) (hc1 : c ∈ e₁.names) (hc2 : c ∈ e₂.names) : e₁ = e₂ := by
  induction xs with
  | nil => cases h1
  | cons hd tl ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1tl
    · rcases List.mem_cons.mp h2 with rfl | h2tl
      · rfl
      · exact absurd rfl (hnd.2.2 c hc1 c (List.mem_flatMap.mpr ⟨e₂, h2tl, hc2⟩))
    · rcases List.mem_cons.mp h2 with rfl | h2tl
      · exact absurd rfl (hnd.2.2 c hc2 c (List.mem_flatMap.mpr ⟨e₁, h1tl, hc1⟩))
      · exact ih hnd.2.1 h1tl h2tl

theorem envOfDeclHistory_constants_eq_some_iff {hist : List AdmittedEntry}
    (hwo : RevDeclWellOrdered hist.reverse) {c : Lean.Name} {ci : VConstant} :
    (envOfDeclHistory hist).constants c = some ci ↔ ∃ e ∈ hist, (c, ci) ∈ e.consts := by
  constructor
  · intro h
    change (((hist.flatMap (·.consts)).find? fun p => p.1 == c).map Prod.snd) = some ci at h
    cases hfind : (hist.flatMap (·.consts)).find? (fun p => p.1 == c) with
    | none => simp [hfind] at h
    | some p =>
      simp only [hfind, Option.map_some, Option.some.injEq] at h
      have hbeq : (p.1 == c) = true :=
        List.find?_some (p := fun (x : Lean.Name × VConstant) => x.1 == c) hfind
      have hpeq : p = (c, ci) := by
        cases p; simp only at h hbeq; rw [beq_iff_eq.mp hbeq, h]
      obtain ⟨e, heHist, hpMem⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hfind)
      exact ⟨e, heHist, hpeq ▸ hpMem⟩
  · rintro ⟨e, hmem, hcMem⟩
    change (((hist.flatMap (·.consts)).find? fun p => p.1 == c).map Prod.snd) = some ci
    have hnd : ((hist.flatMap (·.consts)).map Prod.fst).Nodup := by
      have hm : (hist.flatMap (·.consts)).map Prod.fst = hist.flatMap AdmittedEntry.names := by
        rw [List.map_flatMap]; rfl
      rw [hm]
      exact declHist_nodup_of_revWellOrdered hwo
    rw [find?_pair_eq_some_of_mem_nodup hnd (List.mem_flatMap.mpr ⟨e, hmem, hcMem⟩)]
    rfl

theorem collectCitedDeclRev_mem_of_needed {rev : List AdmittedEntry}
    {needed : List Lean.Name} {e : AdmittedEntry} {c : Lean.Name}
    (hmem : e ∈ rev) (hc : c ∈ e.names) (hneed : c ∈ needed) :
    e ∈ collectCitedDeclRev needed rev := by
  induction rev generalizing needed with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · unfold collectCitedDeclRev
      obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp hc
      have hany : (e.consts.any fun p => needed.contains p.1) = true :=
        List.any_eq_true.mpr ⟨p, hpMem, List.contains_iff_mem.mpr hneed⟩
      rw [ite_eq_left hany]
      exact List.mem_cons_self
    · unfold collectCitedDeclRev
      split
      · exact List.mem_cons_of_mem _ (ih htl (List.mem_append_right _ hneed))
      · exact ih htl hneed

theorem collectCitedDeclRev_closed {rev : List AdmittedEntry}
    (hwo : RevDeclWellOrdered rev) {needed : List Lean.Name}
    {e : AdmittedEntry} {c' : Lean.Name}
    (hmem : e ∈ collectCitedDeclRev needed rev) (href : c' ∈ e.depRefs) :
    ∃ e' ∈ collectCitedDeclRev needed rev, c' ∈ e'.names := by
  induction rev generalizing needed with
  | nil => simp [collectCitedDeclRev] at hmem
  | cons hd tl ih =>
    obtain ⟨_, _, hrefs, hwoRest⟩ := hwo
    unfold collectCitedDeclRev at hmem ⊢
    split at hmem
    · rename_i hcont
      simp only [hcont]
      rcases List.mem_cons.mp hmem with rfl | htl
      · rcases hrefs c' href with hSelf | hEarlier
        · exact ⟨e, List.mem_cons_self .., hSelf⟩
        · obtain ⟨e', hmem', hc'Mem⟩ := List.mem_flatMap.mp hEarlier
          exact ⟨e', List.mem_cons_of_mem _
            (collectCitedDeclRev_mem_of_needed hmem' hc'Mem (List.mem_append_left _ href)), hc'Mem⟩
      · obtain ⟨e', he', hc'Mem⟩ := ih hwoRest htl
        exact ⟨e', List.mem_cons_of_mem _ he', hc'Mem⟩
    · rename_i hcont
      simp only [hcont]
      exact ih hwoRest hmem

/-! ## Shared helpers and declaration derivation structures (used by `BoundedReconstruct`) -/

theorem allCited_etaD {env : VEnv} {U n : Nat} {Γ : List VExpr} {hs : List Term}
    {e A B : VExpr}
    {d0 : LeanHypothetical.Derives env U ⟨n, hyps Γ, eqJ e e (.forallE A B)⟩}
    (h0 : AllCitedInFacts hs d0) :
    AllCitedInFacts hs (etaD d0) := by
  intro s
  match s with
  | ⟨0, _⟩ => exact (allCited_premiseD _ _ _ _ _ _ _).mpr h0
  | ⟨k + 1, h⟩ => exact absurd (show k + 1 < 1 from h) (by omega)

/-- Unwrap nested leading `.lam` binders into `(domains, body)`. -/
def peelLamV : VExpr → List VExpr × VExpr
  | .lam A b => let (As, body) := peelLamV b; (A :: As, body)
  | e => ([], e)

/-- Count trailing consecutive field de Bruijn variables `[..., .bvar 2, .bvar 1, .bvar 0]` in a
constructor application's argument list (used to distinguish constructor parameters from fields
in indexed and non-indexed ι-rules alike). -/
def countTrailingFieldBvars (args : List VExpr) : Nat :=
  let rec go (expected : Nat) : List VExpr → Nat
    | .bvar i :: rest => if i == expected then go (expected + 1) rest else expected
    | _ => expected
  go 0 args.reverse

/-- Count leading `.lam` binders on an expression. -/
def countLeadingLams : VExpr → Nat
  | .lam _ body => 1 + countLeadingLams body
  | _ => 0

/-- Typed derivation witness for a single `LetObligation`:
both type formation `ob.ctx ⊢ ob.type : Sort u` and value typing `ob.ctx ⊢ ob.val : ob.type`. -/
structure LetObligationDeriv (env : VEnv) (U : Nat) (ob : LetObligation) where
  typeSort : VLevel
  typeFormation : LeanHypothetical.Derives env U
    (leanSeq ob.ctx (eqJ ob.type ob.type (.sort typeSort)))
  value : LeanHypothetical.Derives env U
    (leanSeq ob.ctx (eqJ ob.val ob.val ob.type))

/-- Ordered list of reconstructed `LetObligation` derivations matching `obs : List LetObligation`. -/
inductive LetDerivList (env : VEnv) (U : Nat) : List LetObligation → Type where
  | nil : LetDerivList env U []
  | cons {ob : LetObligation} {obs : List LetObligation}
      (head : LetObligationDeriv env U ob)
      (tail : LetDerivList env U obs) :
      LetDerivList env U (ob :: obs)

/-- Soundness predicate (`VEnv.IsDefEq`) across all obligations in a `LetDerivList`. -/
def LetDerivList.Sound {env : VEnv} {U : Nat} :
    {obs : List LetObligation} → LetDerivList env U obs → Prop
  | [], .nil => True
  | ob :: _, .cons hd tl =>
      env.IsDefEq U ob.ctx ob.type ob.type (.sort hd.typeSort) ∧
      env.IsDefEq U ob.ctx ob.val ob.val ob.type ∧
      tl.Sound

/-- Authored `LeanLogicSource.derives` predicate across all obligations in a `LetDerivList`. -/
def LetDerivList.LeanLogicSourceDerives {env : VEnv} {U : Nat} :
    {obs : List LetObligation} → LetDerivList env U obs → Prop
  | [], .nil => True
  | ob :: _, .cons _ tl =>
      LeanLogicSource.derives env U LeanLogicSource.source
        (leanSeq ob.ctx (eqJ ob.val ob.val ob.type)) ∧
      tl.LeanLogicSourceDerives

/-- Citation-closure predicate across all obligations in a `LetDerivList`. -/
def LetDerivList.AllCited (hist : List AdmittedEntry) {U : Nat} :
    {obs : List LetObligation} → LetDerivList (envOfDeclHistory hist) U obs → Prop
  | [], .nil => True
  | ob :: _, .cons hd tl =>
      AllCitedInFacts ((citedLetAdmitted hist ob).flatMap AdmittedEntry.facts) hd.value ∧
      tl.AllCited hist

theorem LetDerivList.sound {env : VEnv} {U : Nat} :
    ∀ {obs : List LetObligation} (ds : LetDerivList env U obs), ds.Sound
  | [], .nil => trivial
  | _ :: _, .cons hd tl =>
      ⟨LeanHypothetical.sound hd.typeFormation rfl,
       LeanHypothetical.sound hd.value rfl,
       tl.sound⟩

theorem LetDerivList.leanLogicSource {env : VEnv} {U : Nat} :
    ∀ {obs : List LetObligation} (ds : LetDerivList env U obs), ds.LeanLogicSourceDerives
  | [], .nil => trivial
  | _ :: _, .cons hd tl =>
      ⟨⟨leanRows, LeanLogicSource.rules_read, ⟨hd.value⟩⟩, tl.leanLogicSource⟩

/-- Derivation(s) produced for a decoded `ArenaDecl`:
- `.thm t`: let-obligation derivations, paired formation (`t.type : Prop`), and value (`t.value : t.type`);
- `.defn d`: let-obligation derivations, verified type formation (`d.type : Sort u`), and value (`d.value : d.type`);
- `.axm a`: let-obligation derivations and certified type formation (`a.type : Sort u`, `u.WF a.levelParams.length`). -/
inductive DeclDerivations (env : VEnv) : ArenaDecl → Type where
  | thm (t : ArenaTheorem)
      (letDerivs : LetDerivList env t.levelParams.length (ArenaDecl.thm t).letObligations)
      (formation : LeanHypothetical.Derives env t.levelParams.length
        (leanSeq [] (eqJ t.type t.type (.sort .zero))))
      (value : LeanHypothetical.Derives env t.levelParams.length
        (leanSeq [] (eqJ t.value t.value t.type))) :
      DeclDerivations env (.thm t)
  | defn (d : ArenaDef)
      (letDerivs : LetDerivList env d.levelParams.length (ArenaDecl.defn d).letObligations)
      (typeSort : VLevel)
      (typeFormation : LeanHypothetical.Derives env d.levelParams.length
        (leanSeq [] (eqJ d.type d.type (.sort typeSort))))
      (value : LeanHypothetical.Derives env d.levelParams.length
        (leanSeq [] (eqJ d.value d.value d.type))) :
      DeclDerivations env (.defn d)
  | axm (a : ArenaAxiom)
      (letDerivs : LetDerivList env a.levelParams.length (ArenaDecl.axm a).letObligations)
      (typeSort : VLevel)
      (typeSortWF : typeSort.WF a.levelParams.length)
      (typeFormation : LeanHypothetical.Derives env a.levelParams.length
        (leanSeq [] (eqJ a.type a.type (.sort typeSort)))) :
      DeclDerivations env (.axm a)
  | induct (b : ArenaInductBlock) :
      DeclDerivations env (.induct b)
  | quot (q : ArenaQuot) :
      DeclDerivations env (.quot q)

#print axioms envClosed_of_declHistory
#print axioms checkDeclWorldFacts_licensed_apart
#print axioms checkDeclWorldFacts_reflect_constant_apart
#print axioms checkDeclWorldFacts_reflect_equation_apart
#print axioms altered_def_equation_unlicensed
#print axioms missing_or_altered_decl_constant_unlicensed

end Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct
