module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.InferredRootPrograms

/-! # Offered values for one-sided dependent rules

Recover occurring slots from their source positions. Only slots absent
from the left side range over offers. A finite caller-supplied list makes
this an executable source of proposals, including for one-sided equations.
Validation of dependent argument types remains the receipt checker's job.
-/


@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.SuppliedSlots

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

def vectors {X : Type*} : (n : Nat) → (Fin n → List X) → List (Fin n → X)
  | 0, _ => [Fin.elim0]
  | n+1, options => (options 0).flatMap fun x =>
    (vectors n (fun i => options i.succ)).map (fun rest => Fin.cases x rest)

private theorem mem_vectors {X : Type*} (n : Nat) (options : Fin n → List X) (f : Fin n → X) :
    f ∈ vectors n options ↔ ∀ i, f i ∈ options i := by
  induction n with
  | zero =>
    constructor
    · exact fun _ i => Fin.elim0 i
    · intro _
      exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    simp only [vectors,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨x,first,rest,tail,rfl⟩
      exact Fin.cases first (fun i => (ih _ rest).mp tail i)
    · intro all
      refine ⟨f 0,all 0,fun i => f i.succ,(ih _ _).mpr (fun i => all i.succ),?_⟩
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

variable {H : Type} [DecidableEq H] {n m : Nat}

def options (p : Tm H n) (source : Tm H m) (offers : Fin n → List (Tm H m)) (i : Fin n) :
    List (Tm H m) :=
  if AlgebraicSchema.variableMultiplicity i p = 0 then offers i else (Matching.values i p source).head?.toList

def assignments (p : Tm H n) (source : Tm H m) (offers : Fin n → List (Tm H m)) : List (Sub H n m) :=
  (vectors n (options p source offers)).filter (fun σ => decide (subst σ p = source))

theorem mem_assignments (p : Tm H n) (source : Tm H m) (offers : Fin n → List (Tm H m)) (σ : Sub H n m) :
    σ ∈ assignments p source offers ↔
      subst σ p = source ∧ ∀ i, AlgebraicSchema.variableMultiplicity i p = 0 → σ i ∈ offers i := by
  rw [assignments,List.mem_filter,mem_vectors,decide_eq_true_eq]
  constructor
  · rintro ⟨fields,same⟩
    exact ⟨same,fun i absent => by simpa [options,absent] using fields i⟩
  · rintro ⟨rfl,allowed⟩
    refine ⟨fun i => ?_,rfl⟩
    simp only [options,Matching.values_subst]
    cases h : AlgebraicSchema.variableMultiplicity i p with
    | zero => simpa using allowed i h
    | succ k => simp [List.replicate_succ]

variable {R : Rules H}
variable (D : StructuralConversionCode.RootDecoder R.computation) (P : List (Schema H)) {Γ : Ctx H n}

def propose (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat)
    (source : Tm H n) (offers : (i : Fin P.length) → Fin P[i].arity → List (Tm H n)) :
    List (Tm H n × Receipts.Instance D P Γ) :=
  (List.finRange P.length).flatMap fun i => (assignments P[i].left source (offers i)).filterMap fun σ => do
    let displayed := subst σ P[i].leftType
    let receipt ← Hosting.propose D P displayed choices fuel i σ
    return (displayed,receipt)

theorem supported (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat) (source : Tm H n)
    (offers : (i : Fin P.length) → Fin P[i].arity → List (Tm H n)) (i : Fin P.length) (σ : Sub H P[i].arity n)
    (matchesSource : subst σ P[i].left = source)
    (extra : ∀ k, AlgebraicSchema.variableMultiplicity k P[i].left = 0 → σ k ∈ offers i k)
    {cert : Receipts.Instance D P Γ}
    (provided : Hosting.propose D P (subst σ P[i].leftType) choices fuel i σ = some cert) :
    (subst σ P[i].leftType,cert) ∈ propose D P choices fuel source offers := by
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange i,List.mem_filterMap.mpr ⟨σ,(mem_assignments ..).mpr ⟨matchesSource,extra⟩,?_⟩⟩
  exact congrArg (fun v : Option (Receipts.Instance D P Γ) =>
    v.bind (fun c => some (subst σ P[i].leftType,c))) provided

/-- Missing slots use the offered order; a slot observed beneath a binder
is recovered even when its offer list is empty. -/
example :
    let lhs : Tm Bool 2 := .lam (.var 1)
    let source : Tm Bool 0 := .lam (.head true)
    let supply : Fin 2 → List (Tm Bool 0) := Fin.cases [] (fun _ => [.head false,.head true])
    (assignments lhs source supply).map (fun σ => (σ 0,σ 1)) =
      [(.head true,.head false),(.head true,.head true)] := by decide

end Mettapedia.GSLT.LanguageDef.DependentSignatures.SuppliedSlots
