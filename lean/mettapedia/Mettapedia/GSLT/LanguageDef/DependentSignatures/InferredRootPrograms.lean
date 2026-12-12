module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.Matching
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.GroundProgram

/-! # Synthesizing a rule's displayed sort from a matching source

Different schemata may give the same source different displayed types.
Retain each successful reading. Emitted states carry the actual type
alongside the term so that subsequent firings preserve that reading.
-/


@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.InferredRootPrograms

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.Compilation.OSLFReferenceOnTheStep
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions
variable {H : Type} {n : Nat} {R : Rules H} [DecidableEq H]
variable (D : StructuralConversionCode.RootDecoder R.computation) (P : List (Schema H)) {Γ : Ctx H n}

def infer (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat) (source : Tm H n) :
    List (Tm H n × Receipts.Instance D P Γ) :=
  (List.finRange P.length).filterMap fun i => do
    let σ ← Matching.recover P[i].left source
    let type := subst σ P[i].leftType
    let cert ← Hosting.propose D P type choices fuel i σ
    return (type,cert)

/-- Any qualifying instance with covered slots that produces a certificate
at its declaration's own type will be tried with precisely that type. -/
theorem infer_includes (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat)
    (i : Fin P.length) (σ : Sub H P[i].arity n) (covered : Matching.covered P[i].left = true)
    {cert : Receipts.Instance D P Γ}
    (succeeds : Hosting.propose D P (subst σ P[i].leftType) choices fuel i σ = some cert) :
    (subst σ P[i].leftType,cert) ∈ infer D P choices fuel (subst σ P[i].left) := by
  refine List.mem_filterMap.mpr ⟨i,List.mem_finRange i,?_⟩
  change (do
    let guess ← Matching.recover P[i].left (subst σ P[i].left)
    let type := subst guess P[i].leftType
    let r ← Hosting.propose D P type choices fuel i guess
    return (type,r)) = some _
  rw [Matching.recover_instance _ covered σ]
  exact congrArg (fun v : Option (Receipts.Instance D P Γ) => v.bind (fun r => some (subst σ P[i].leftType,r))) succeeds

def typedEncoding {T : Type} (e : Encoding T) : Encoding (T × T) where
  store := fun (sort,term) => .app (e.store sort) (e.store term)
  read := fun
    | .app a x => do return (← e.read a, ← e.read x)
    | _ => none
  read_store := by rintro ⟨sort,term⟩; simp [e.read_store]

variable [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
variable [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] [DecidableRel R.headEq]

def endpoints (proposal : Tm H n × Receipts.Instance D P Γ) :
    Option ((Tm H n × Tm H n) × (Tm H n × Tm H n)) := do
  let (s,t) ← proposal.2.endpoints D proposal.1
  return ((proposal.1,s),(proposal.1,t))

theorem verified_in_fibre (formed : FormationSensitive.ContextFormation R Γ)
    (proposal : Tm H n × Receipts.Instance D P Γ) {x y}
    (accepted : endpoints D P proposal = some (x,y)) :
    x.1 = y.1 ∧ InstanceAt R {rule | rule ∈ P} Γ x.1 x.2 y.2 := by
  cases checked : proposal.2.endpoints D proposal.1 with
  | none => simp [endpoints,checked] at accepted
  | some outcome =>
    rcases outcome with ⟨s,t⟩
    simp only [endpoints,checked] at accepted
    obtain ⟨rfl,rfl⟩ := accepted
    exact ⟨rfl,(Receipts.instance_iff D P formed _ _ _).mpr ⟨proposal.2,checked⟩⟩

def emit (e : Encoding (Tm H n)) (pool : List (Tm H n × Receipts.Instance D P Γ)) : List Executable.Schema :=
  GroundProgram.emit (typedEncoding e) (endpoints D P) pool

theorem moves_iff (e : Encoding (Tm H n)) (pool : List (Tm H n × Receipts.Instance D P Γ))
    (B : Executable.Builtins) (x y : Tm H n × Tm H n) :
    (typedEncoding e).store y ∈ Executable.successors B (emit D P e pool) ((typedEncoding e).store x) ↔
      ∃ cert ∈ pool, endpoints D P cert = some (x,y) := by
  rw [emit,GroundProgram.same_successors,List.mem_map]
  constructor
  · rintro ⟨out,edge,same⟩
    obtain rfl := (typedEncoding e).injective same
    exact (Hosting.mem_frontier _ _ _ _).mp edge
  · intro receipt
    exact ⟨y,(Hosting.mem_frontier _ _ _ _).mpr receipt,rfl⟩

end Mettapedia.GSLT.LanguageDef.DependentSignatures.InferredRootPrograms
