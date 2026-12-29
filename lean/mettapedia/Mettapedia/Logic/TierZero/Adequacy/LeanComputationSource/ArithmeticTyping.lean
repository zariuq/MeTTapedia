module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CommonCalls
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingSelectors

/-!
# Typed argument replacement for arithmetic

Data arguments can be replaced at every type at which they are used.
This applies to natural numbers by their actual declaration. For a
bit carrier it leaves one exceptional case. If the carrier is a
proposition, the two selector equations identify all natural terms
in that context.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.BinaryDigits (choose)
open NatLitArith (natE)
open TypeGeneration (Generation ProofRecords ShapeLaws Identifies Proposition)
open ReadbackTerms (Entered)
open _root_.Lean (Name DefinitionSafety)

namespace CommonCalls

structure ShapeSupport (t : Theory) (U : Nat) (s : DefinitionSafety) (P : Name → Prop) : Prop where
  generation : Generation t s
  records : ProofRecords t
  laws : ShapeLaws t U s P

def Agreement (t : Theory) (U : Nat) (s : DefinitionSafety) (P : Name → Prop) :=
  (∀ Γ, Entered .introduced U P t s Γ → TypedSpine.Unique t U s Γ) ∨ ShapeSupport t U s P

structure Operations (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (R op c : Expr) : Prop where
  operator : Worker t U s Γ op [R,R] R
  selector : Worker t U s Γ c [R,natE,natE] natE

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {P : Name → Prop}
    {f R op c yes no : Expr}

theorem Operations.inferred (signature : TypedSpine.Signature t s)
    (ctx : Entered .introduced U P t s Γ) (ok : TypedSpine.Coherence t U s Γ) :
    Operations t U s Γ R op c :=
  ⟨.inferred signature ctx ok,.inferred signature ctx ok⟩

variable (model : ShapeSupport t U s P) (ctx : Entered .introduced U P t s Γ)
include model ctx

theorem ShapeSupport.replaceable (data : ¬ Proposition t U s Γ R) : Replaceable t U s Γ R := by
  intro x y compared A given
  have pair := model.laws.compare model.generation model.records ctx (compared.symm.trans compared) given
  exact (pair.resolve_right (fun proof => data proof.1)).cast compared

variable (nat : t.visible.lookup natName = some natInductInfo)
include nat

theorem ShapeSupport.natural : Replaceable t U s Γ natE :=
  model.replaceable ctx (model.generation.nat_not_proposition model.laws.inversion ctx nat)

theorem ShapeSupport.numerical {As : List Expr} (numbers : ∀ a ∈ As, a = natE) :
    Worker t U s Γ f As R := by
  refine .generated model.generation ctx ?_
  intro a mem
  rw [numbers a mem]
  exact model.natural ctx nat

theorem ShapeSupport.operations (data : ¬ Proposition t U s Γ R) : Operations t U s Γ R op c := by
  have r := model.replaceable ctx data
  have n := model.natural ctx nat
  refine ⟨.generated model.generation ctx ?_,.generated model.generation ctx ?_⟩
  · exact List.forall_mem_cons.mpr ⟨r,List.forall_mem_singleton.mpr r⟩
  · exact List.forall_mem_cons.mpr ⟨r,List.forall_mem_cons.mpr ⟨n,List.forall_mem_singleton.mpr n⟩⟩

theorem ShapeSupport.bit_cases (typed : Revision.Derives t U s Γ no no R)
    (first : ∀ {x y}, Revision.Derives t U s Γ x x natE → Revision.Derives t U s Γ y y natE →
      Revision.Derives t U s Γ (choose c yes x y) x natE)
    (second : ∀ {x y}, Revision.Derives t U s Γ x x natE → Revision.Derives t U s Γ y y natE →
      Revision.Derives t U s Γ (choose c no x y) y natE) :
    Operations t U s Γ R op c ∨ Identifies t U s Γ natE := by
  by_cases small : Proposition t U s Γ R
  · exact .inr (model.laws.selector model.generation ctx model.records small typed first second)
  · exact .inl (model.operations ctx nat small)

end CommonCalls
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
