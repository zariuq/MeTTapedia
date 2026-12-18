module

public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarationCertificate
public import Mettapedia.Logic.TierZero.Adequacy.LeanLogicSearch
public import Mettapedia.Languages.Lean.Spec.AdmissionErasure
public import Mettapedia.Logic.TierZero.Certification.Systems.TransformKernel
public import Mettapedia.Logic.TierZero.Certification.Systems.Lean
public import Mettapedia.Logic.TierZero.Adequacy.LeanPresKernel

/-!
# From the executable kernel module to the hypothetical logic module

The shared fragment consists of lean4lean terms checked with extensions
disabled in an environment with an exact ordered erasure. In this fragment,
a successful comparison by the source rules entails a derivation by the
authored hypothetical rules. There is no completeness claim about bounded
search. The two declarative presentations agree in both directions.

`after_admission` obtains a single erasure for all subsequent core queries
after an admission from the source under a policy excluding unsafe records.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanSourceAgreement

open Mettapedia.Logic.TierZero.LogicalFramework (Frame)
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.KernelModule
open Lean4Lean
open LeanHypothetical (hyps eqJ)
open LeanExt.Owner
open NatLitArith (NatOp)
open _root_.Lean (DefinitionSafety)

variable {E : Env} {eqs : Equation → Prop} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
  {v : VEnv} {U : ℕ} {s : DefinitionSafety} {Γ : List VExpr} {a b T : VExpr}
  {facts : Facts} {h : Host} {eqL : List Equation} {ops : List NatOp} {fuel : ℕ}

/-- An encoded positive comparison reflects the specified typed judgment. -/
theorem comparison {k f g x y t : KVal} {K : Setting}
    {ctx : List LocalDecl} {l r ty : Expr}
    (host : HostOK (hostRelations h) facts)
    (setting : Read.kx h k = some K) (budget : Read.num f = some fuel)
    (context : Read.ctx h g = some ctx) (left : Read.expr h x = some l)
    (right : Read.expr h y = some r) (type : Read.expr h t = some ty)
    (answer : Returns facts "chk.check" [k,f,g,x,y,t] (.atom "bool.t"))
    (equations : ∀ df ∈ K.eqL, eqs df)
    (arithmetic : ∀ op ∈ K.arithL, op.Family K.ext K.pg K.E eqs K.U K.safety) :
    TypedDefEq K.ext K.pg K.E eqs K.U K.safety ctx l r ty := by
  have ok := answer.sound host
  rw [Step.Heads.chkCheck (S := specs h) (h := h) (F := formers h)] at ok
  have got := ok K fuel ctx l r ty setting budget context left right type
  exact Check.check_sound equations arithmetic (Option.some.inj got).symm

/-- Two source files, with no premise equating the results of their judgments. -/
theorem checker_to_logic {k f g x y t : KVal}
    (host : HostOK (hostRelations h) facts)
    (setting : Read.kx h k = some ⟨false, pg, E, eqL, ops, U, s⟩)
    (budget : Read.num f = some fuel)
    (context : Read.ctx h g = some (ctxOfV Γ)) (left : Read.expr h x = some (ofV a))
    (right : Read.expr h y = some (ofV b)) (type : Read.expr h t = some (ofV T))
    (answer : Returns facts "chk.check" [k,f,g,x,y,t] (.atom "bool.t"))
    (equations : ∀ df ∈ eqL, eqs df)
    (arithmetic : ∀ op ∈ ops, op.Family false pg E eqs U s)
    (erasure : IsErasure E eqs s v) :
    LeanLogicSource.answers v U LeanLogicSource.source ⟨Γ.length,hyps Γ,eqJ a b T⟩ := by
  apply (LeanLogicSource.transform_iff v U (.of_ordered erasure.1) Γ a b T).mpr
  apply (typedDefEq_core_iff (pg := pg) erasure.1 erasure.2.1 erasure.2.2).mp
  exact comparison host setting budget context left right type answer equations arithmetic

def coreClaim (s : DefinitionSafety) (U : ℕ) (Γ : List VExpr) (a b T : VExpr) : DeclClaim :=
  ⟨U, s, ctxOfV Γ, ofV a, ofV b, ofV T⟩

theorem certificate_iff_logic [DecidablePred eqs] (closed : EnvClosed E eqs)
    (erasure : IsErasure E eqs s v) (fr : Frame) :
    (∃ cert, Certificate.replay false pg E eqs fr (coreClaim s U Γ a b T) cert = true) ↔
      LeanLogicSource.answers v U LeanLogicSource.source ⟨Γ.length,hyps Γ,eqJ a b T⟩ := by
  rw [Certificate.replay_iff_typed closed,
    LeanLogicSource.transform_iff v U (.of_ordered erasure.1)]
  exact typedDefEq_core_iff erasure.1 erasure.2.1 erasure.2.2

/-- The order and closure assumptions for the new environment follow from
the history and the successful source call. The same erasure works for all
universe counts, contexts and terms. -/
theorem after_admission {d : Check.Decl} {r : Request}
    (safe : policy.allowUnsafe = false)
    (history : TypedEnvExt false pg policy (Env.empty, fun _ => False) (E, eqs))
    (host : HostOK (hostRelations h) facts)
    (rd : Request.Reads h r false pg policy E eqL ops fuel d)
    (run : Returns facts "decl.check" r.inputs (.atom "bool.t"))
    (equations : ∀ df ∈ eqL, eqs df)
    (arithmetic : ∀ U s, ∀ op ∈ ops, op.Family false pg E eqs U s)
    [DecidablePred (d.eqs eqs)] :
    ∃ v, IsErasure (d.env E) (d.eqs eqs) .safe v ∧
      ∀ (fr : Frame) (U : ℕ) (Γ : List VExpr) (a b T : VExpr),
        (∃ cert, Certificate.replay false pg (d.env E) (d.eqs eqs) fr
          (coreClaim .safe U Γ a b T) cert = true) ↔
        LeanLogicSource.answers v U LeanLogicSource.source ⟨Γ.length,hyps Γ,eqJ a b T⟩ := by
  have next := history.step (Request.admission_sound host rd run equations arithmetic)
  obtain ⟨v, erasure⟩ := TypedEnvExt.erasure_safe_of_empty safe next
  exact ⟨v, erasure, fun fr _ _ _ _ _ => certificate_iff_logic next.envClosed_of_empty erasure fr⟩

/-- A successful core comparison from the checking rules is eventually
found by the independent search of the authored logic. The two budgets
are unrelated. -/
theorem checker_to_search {k f g x y t : KVal} [DecidablePred v.defeqs]
    (host : HostOK (hostRelations h) facts)
    (setting : Read.kx h k = some ⟨false, pg, E, eqL, ops, U, s⟩)
    (budget : Read.num f = some fuel)
    (context : Read.ctx h g = some (ctxOfV Γ)) (left : Read.expr h x = some (ofV a))
    (right : Read.expr h y = some (ofV b)) (type : Read.expr h t = some (ofV T))
    (answer : Returns facts "chk.check" [k,f,g,x,y,t] (.atom "bool.t"))
    (equations : ∀ df ∈ eqL, eqs df)
    (arithmetic : ∀ op ∈ ops, op.Family false pg E eqs U s)
    (erasure : IsErasure E eqs s v) (hints : LeanLogicSearch.Hints) :
    ∃ n, ∀ b' ≥ n,
      (LeanLogicSearch.compare (.of_ordered erasure.1) U hints Γ a b T).run b' = true :=
  (LeanLogicSearch.eventually_iff _ _ _ _ _ _ _).mpr
    ((LeanLogicSource.transform_iff v U (.of_ordered erasure.1) Γ a b T).mp
      (checker_to_logic host setting budget context left right type answer equations arithmetic erasure))

/-- The finite hits of the search and replayable certificates characterize
the same judgments in the shared fragment. -/
theorem certificate_iff_search [DecidablePred eqs] [DecidablePred v.defeqs]
    (closed : EnvClosed E eqs) (erasure : IsErasure E eqs s v) (fr : Frame)
    (hints : LeanLogicSearch.Hints) :
    (∃ cert, Certificate.replay false pg E eqs fr (coreClaim s U Γ a b T) cert = true) ↔
      ∃ n, (LeanLogicSearch.compare (.of_ordered erasure.1) U hints Γ a b T).run n = true := by
  rw [certificate_iff_logic closed erasure, LeanLogicSearch.found_iff]
  exact LeanLogicSource.transform_iff v U (.of_ordered erasure.1) Γ a b T

section Grounding

open LogicalFramework (Tm IsGiven matcherOf)

/-- The child-only and explicit-argument formats admit the same source
judgments, even with an arbitrary ambient context. The store starts with
exactly the cited terms. -/
theorem core_store_iff_logic [DecidablePred v.defeqs] (closed : LeanCore.EnvClosed v)
    (fr : Frame) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      ∃ store, _root_.Relation.ReflTransGen KStep
        (⟨[],gs⟩ : KStore (LeanCore.leanPres v U fr)) store ∧
        LeanCore.encJ Γ a b T ∈ store.thms) ↔
      LeanLogicSource.answers v U LeanLogicSource.source ⟨Γ.length,hyps Γ,eqJ a b T⟩ := by
  rw [LeanLogicSource.transform_iff v U closed]
  refine Iff.trans ?_ (LeanCore.accepts_iff_isDefEq closed fr
    (LeanCore.levels_nodup Γ.length) (LeanCore.levels_length Γ.length) a b T)
  exact exists_congr fun gs => and_congr_right fun _ =>
    Certification.store_iff_checkImplicit
      (matcherOf (LeanCore.leanTable v U) fr (LeanCore.leanTable_determined v U)) gs _

/-- For MeTTapedia's own extended judgment the same store is exact for
the native rule signature, including the projection policy. -/
theorem extended_store_iff_provable [DecidablePred eqs] (closed : EnvClosed E eqs)
    (ext : Bool) (fr : Frame) (claim : DeclClaim) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      ∃ store, _root_.Relation.ReflTransGen KStep
        (⟨[],gs⟩ : KStore (LeanExt.extPres ext pg E eqs claim.U claim.safety fr)) store ∧
        LeanExt.encJX claim.Γ claim.e claim.e' claim.A ∈ store.thms) ↔
    (Certification.Systems.Lean.signature ext pg E eqs claim.U claim.safety).Provable
        ⟨claim.Γ,claim.e,claim.e',claim.A⟩ := by
  rw [Certification.Systems.Lean.provable_iff]
  refine Iff.trans ?_ (LeanExt.accepts_iff_typedDefEq closed fr
    (LeanCore.levels_nodup claim.Γ.length) (LeanCore.levels_length claim.Γ.length)
    claim.e claim.e' claim.A)
  exact exists_congr fun gs => and_congr_right fun _ =>
    Certification.store_iff_checkImplicit
      (matcherOf (LeanExt.extTable ext pg E eqs claim.U claim.safety) fr
        (LeanExt.extTable_determined ext pg E eqs claim.U claim.safety)) gs _

/-- Existence of a compact certificate agrees with provability for
the rule-by-rule presentation of the specification. -/
theorem replay_iff_provable [DecidablePred eqs] (closed : EnvClosed E eqs)
    (ext : Bool) (fr : Frame) (claim : DeclClaim) :
    (∃ cert, Certificate.replay ext pg E eqs fr claim cert = true) ↔
    (Certification.Systems.Lean.signature ext pg E eqs claim.U claim.safety).Provable
        ⟨claim.Γ,claim.e,claim.e',claim.A⟩ :=
  (Certificate.replay_iff_typed closed).trans Certification.Systems.Lean.provable_iff.symm

#print axioms core_store_iff_logic
#print axioms extended_store_iff_provable
#print axioms replay_iff_provable

end Grounding

#print axioms checker_to_search
#print axioms certificate_iff_search
#print axioms checker_to_logic
#print axioms certificate_iff_logic
#print axioms after_admission

end Mettapedia.Logic.TierZero.Adequacy.LeanSourceAgreement
