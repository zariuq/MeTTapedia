module

public import Mettapedia.Languages.Lean.KernelModule.CheckedCallRules
public import Mettapedia.Languages.Lean.Spec.AdmissionTransport

/-!
# Publishing checked values from several sources

Each value keeps its originating host, derivation and hypotheses. Moving the
result to a common environment uses the typed admission proved for that
source. Raw identifiers are interpreted by their own hosts before transport.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule.CheckedCalls

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

/-- A theorem or a safe definition observed at its original declaration site.
A successful bounded check may come from the original module or its extension.
The extension also accepts a derivation built from typed comparisons. -/
def ObservedValue (x : Bool) (g : ProjGuardPolicy) (E : Env)
    (eqs : Equation → Prop) (ci : ConstInfo) : Prop :=
  constAllowed .safe ci ∧ ci.deltaValue? ≠ none ∧
  ∃ (h : Host) (D : Decl) (old : List Equation) (ar : List NatLitArith.NatOp),
    D.infos = [ci] ∧ (∀ df ∈ old, eqs df) ∧ (∀ U s, ∀ op ∈ ar, op.Family x g E eqs U s) ∧
    ((∃ facts ext pg e eqL ops l p q d u,
      HostOK (hostRelations h) facts ∧
      Observed facts "judge.safe" [ext, pg, e, eqL, ops, l, p, q, d] (.atom "yes") ∧
      Read.bool ext = some x ∧ Read.pg pg = some g ∧ Read.env h e = some E ∧
      Read.eqns h eqL = some old ∧ Read.ops ops = some ar ∧ Read.level l = some u ∧
      Formed h p ∧ Formed h q ∧ Read.decl h d = some D) ∨
     (∃ r policy fuel, Request.Reads h r x g policy E old ar fuel D ∧
      ((∃ facts, HostOK (hostRelations h) facts ∧ Returns facts "decl.check" r.inputs (.atom "bool.t")) ∨
       (∃ facts, HostOK (hostRelations h) facts ∧ Observed facts "decl.check" r.inputs (.atom "bool.t")))))

variable {x : Bool} {g : ProjGuardPolicy} {policy : AxiomPolicy}
  {E F : Env} {eqs later : Equation → Prop} {ci : ConstInfo}

private theorem single {D : Decl} (record : D.infos = [ci]) (value : ci.deltaValue? ≠ none) :
    D.env E = E.extend ci ∧ D.eqs eqs = eqs := by
  cases D with
  | axiomDecl | defnDecl | thmDecl | opaqueDecl =>
    simp only [Decl.infos, List.cons.injEq] at record
    obtain ⟨rfl, _⟩ := record
    exact ⟨rfl, rfl⟩
  | quotDecl => simp [Decl.infos, quotInfos] at record
  | inductDecl b d =>
    change Block.blockInfos d b = [ci] at record
    have mem : ci ∈ Block.blockInfos d b := by rw [record]; exact List.mem_cons_self
    exact absurd (Block.blockInfos_noDelta d b ci mem) value
  | mutualDecl U s ds =>
    change mutualRecords U s ds = [ci] at record
    exact ⟨by rw [Decl.env, record]; rfl, rfl⟩

theorem ObservedValue.admits (proof : ObservedValue x g E eqs ci) :
    TypedDeclStep x g policy (E, eqs) (E.extend ci, eqs) := by
  obtain ⟨safe, value, h, D, old, ar, record, rules, licensed, source⟩ := proof
  obtain ⟨env, laws⟩ := single (E := E) (eqs := eqs) record value
  rcases source with typed | bounded
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, host, answer,
      hx, hg, he, hd, ha, hl, left, right, decl⟩ := typed
    have step := (admission_sound host answer hx hg he hd ha hl left right decl policy
      rules licensed).2
    rwa [env, laws] at step
  obtain ⟨r, sourcePolicy, fuel, rd, accepted⟩ := bounded
  have step : TypedDeclStep x g sourcePolicy (E, eqs) (D.env E, D.eqs eqs) := by
    rcases accepted with ⟨_, host, answer⟩ | ⟨_, host, answer⟩
    · exact Request.admission_sound host rd answer rules licensed
    have result := answer.sound host
    change specs h "decl.check" r.inputs _ at result
    rw [Declarations.Heads.declCheck (S := specs h) (h := h) (F := formers h)] at result
    have checked := result x g sourcePolicy E old ar fuel D rd.extension rd.guardPolicy
      rd.admission rd.environment rd.equations rd.arithmetic rd.budget rd.declaration
    exact checkDecl_sound rules licensed (Option.some.inj checked).symm
  rw [env, laws] at step
  exact (step.transport_iff safe value (fun p => p) (fun _ p => p)).mpr step.fresh

/-- The receiving environment can extend each source differently.
Any order is legal precisely when all names are distinct and fresh there. -/
theorem publication_iff {records : List ConstInfo}
    (sources : ∀ c ∈ records, ∃ E eqs, ObservedValue x g E eqs c ∧
      (∀ {n d}, E.lookup n = some d → F.lookup n = some d) ∧ (∀ df, eqs df → later df)) :
    TypedDeclStep.Sequence x g policy F later records ↔
      (records.map ConstInfo.name).Nodup ∧ ∀ c ∈ records, F.lookup c.name = none := by
  apply TypedDeclStep.sequence_iff
  intro c mem
  obtain ⟨E, eqs, result, keep, grow⟩ := sources c mem
  exact ⟨result.1, result.2.1, E, eqs, policy, result.admits, keep, grow⟩

/-- Reusing the first proof at a later stage still encounters the
declaration rule's freshness premise. -/
theorem ObservedValue.later_iff (proof : ObservedValue x g E eqs ci)
    (growth : TypedEnvExt x g policy (E, eqs) (F, later)) :
    TypedDeclStep x g policy (F, later) (F.extend ci, later) ↔ F.lookup ci.name = none :=
  (proof.admits (policy := policy)).transport_iff proof.1 proof.2.1 growth.le.lookup
    (fun _ => growth.eqs_mono)

/-- Changing the host cannot make an occupied declaration new. -/
theorem no_second_observation {previous : ConstInfo} (same : ci.name = previous.name) :
    ¬ ObservedValue x g (E.extend previous) later ci :=
  fun proof => TypedDeclStep.occupied same (proof.admits (policy := {}))

#print axioms no_second_observation
#print axioms ObservedValue.later_iff
#print axioms ObservedValue.admits
#print axioms publication_iff

end Mettapedia.Languages.Lean.KernelModule.CheckedCalls
