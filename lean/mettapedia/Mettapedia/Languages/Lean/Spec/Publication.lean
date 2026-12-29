module

public import Mettapedia.Languages.Lean.Spec.CheckDecl
public import Mettapedia.Languages.Lean.Spec.AdmissionTransport

/-!
# Publishing checked values from several sources

A checked single-value declaration carries its local equations and
arithmetic licenses. Transport the resulting typed step, checking
freshness again in the receiving environment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Publication

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

def ObservedValue (x : Bool) (g : ProjGuardPolicy) (E : Env)
    (eqs : Equation → Prop) (ci : ConstInfo) : Prop :=
  constAllowed .safe ci ∧ ci.deltaValue? ≠ none ∧
  ∃ (D : Decl) (old : List Equation) (ar : List NatLitArith.NatOp),
    D.infos = [ci] ∧ (∀ df ∈ old, eqs df) ∧ (∀ U s, ∀ op ∈ ar, op.Family x g E eqs U s) ∧
    ∃ policy fuel, checkDecl x g policy E old ar fuel D = true

variable {x : Bool} {g : ProjGuardPolicy} {policy : AxiomPolicy}
  {E F : Env} {eqs later : Equation → Prop} {ci : ConstInfo}

/-- A declaration whose only record has a value adds this record and no equation, and it is not an
inductive block. -/
private theorem single {D : Decl} (record : D.infos = [ci]) (value : ci.deltaValue? ≠ none) :
    D.env E = E.extend ci ∧ D.eqs eqs = eqs ∧ D.parametersB = true := by
  cases D with
  | axiomDecl | defnDecl | thmDecl | opaqueDecl =>
    simp only [Decl.infos, List.cons.injEq] at record
    obtain ⟨rfl, _⟩ := record
    exact ⟨rfl, rfl, rfl⟩
  | quotDecl => simp [Decl.infos, quotInfos] at record
  | inductDecl b d =>
    change Block.blockInfos d b = [ci] at record
    have mem : ci ∈ Block.blockInfos d b := by rw [record]; exact List.mem_cons_self
    exact absurd (Block.blockInfos_noDelta d b ci mem) value
  | mutualDecl U s ds =>
    change mutualRecords U s ds = [ci] at record
    exact ⟨by rw [Decl.env, record]; rfl, rfl, rfl⟩

theorem ObservedValue.admits (proof : ObservedValue x g E eqs ci) :
    TypedDeclStep x g policy (E, eqs) (E.extend ci, eqs) := by
  obtain ⟨safe, value, D, old, ar, record, rules, licensed, sourcePolicy, fuel, accepted⟩ := proof
  obtain ⟨env, laws, written⟩ := single (E := E) (eqs := eqs) record value
  have step := checkDecl_sound rules licensed accepted written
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

end Mettapedia.Languages.Lean.Spec.Publication
