module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ApplicationReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The typing and application clauses of the authored program

In the computed case the premise active excludes a visible product
and a visible sort. In either case the application remembers the
selected premise from which the argument typing can be recovered.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding true

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace ApplicationSteps

open Mettapedia.GSLT.LanguageDef
open SignatureIndexedABT (Term Fields)
open SignatureIndexedABT.Scheme (supplied fill fillFields children)
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table supplied
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open LocalSyntax (sort sortOp piOp pi app appOp)
open LocalJudgments (known)
open ConstantSchemes (statement)


open ApplicationReading
open RelativeInduction (Keeps)

variable {R : SequentCode → Prop}

local macro "read_premises " h:ident g:ident : tactic => `(tactic| (
  intro sorts vs Ω hs $h $g
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,true_implies,
    PremiseCode.sequent,instanceOf,fill,fillFields,children,HeadCode.subst,SortCode.substAll,
    List.map_nil,List.map_cons,List.nil_append,List.cons_append,List.length_nil,
    List.length_singleton,LocalSteps.no_lift,here,LocalSteps.same,Nat.reduceAdd] at $h ⊢))

theorem input : Keeps R (Read R) (evaluated% (codeOf "AssumedDeclared") : InferenceCode) := by
  read_premises premises scope
  obtain ⟨i,same,mem⟩ := Observation.variableAt (premises.2 scope)
  rw [same] at mem ⊢
  exact .declaration mem

theorem input_value : Keeps R (Read R) (evaluated% (codeOf "AssumedValued") : InferenceCode) := by
  read_premises premises scope
  obtain ⟨i,same,ty⟩ := Observation.variableAt (premises.1.2 scope)
  have val := Observation.valueAt (premises.2.2 scope)
  rw [same] at ty val ⊢
  exact .definition ty val

theorem variable_type : Keeps R (Read R) (evaluated% (codeOf "TypeOfVariable") : InferenceCode) := by
  read_premises premises scope
  exact .synthesis (Observation.variableType (premises.2 scope))

theorem valued_type : Keeps R (Read R) (evaluated% (codeOf "TypeOfValued") : InferenceCode) := by
  read_premises premises scope
  obtain ⟨i,same,ty,_⟩ := Observation.valuedAt (premises.2 scope)
  rw [same] at ty ⊢
  exact .synthesis (.argument ty)

theorem constant_type : Keeps R (Read R) (evaluated% (codeOf "TypeOfConstant") : InferenceCode) := by
  read_premises premises scope
  exact .synthesis (.constant premises.1.1)

theorem application_type : Keeps R (Read R) (evaluated% (codeOf "TypeOfApplication") : InferenceCode) := by
  read_premises premises scope
  obtain ⟨fn,step⟩ := Observation.applied (premises.2 scope)
  exact .synthesis (.apply fn step premises.1)

theorem product : Keeps R (Read R) (evaluated% (codeOf "Applies") : InferenceCode) := by
  read_premises premises scope
  exact .application (Observation.type (premises.1.2 scope)) (.inl rfl)

theorem computed : Keeps R (Read R) (evaluated% (codeOf "AppliesComputed") : InferenceCode) := by
  read_premises premises scope
  exact .application (Observation.type (premises.1.2 scope))
    (.inr (Observation.head (premises.2.1.2 scope)))

theorem active_value : Keeps R (Read R) (evaluated% (codeOf "ActiveValued") : InferenceCode) := by
  read_premises premises scope
  obtain ⟨i,same,_⟩ := Observation.valuedAt (premises.2 scope)
  rw [same]
  exact .computation (fun _ _ => ⟨by nofun,by nofun⟩)

def direct : List InferenceCode := evaluated%
  (["AssumedDeclared","AssumedValued","TypeOfVariable","TypeOfValued","TypeOfConstant",
    "TypeOfApplication","Applies","AppliesComputed","ActiveValued"].map codeOf)

theorem relevant (c : InferenceCode) (mem : c ∈ direct) : Keeps R (Read R) c := by
  simp only [direct,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact input
  · exact input_value
  · exact variable_type
  · exact valued_type
  · exact constant_type
  · exact application_type
  · exact product
  · exact computed
  · exact active_value


def otherTypes : List InferenceCode := evaluated%
  (["TypeOfSort","TypeOfLambda","TypeOfProduct","TypeOfLet","TypeOfNumber",
    "TypeOfEncoding","TypeOfText","TypeOfField"].map codeOf)

def activities : List InferenceCode := evaluated%
  (["ActiveConstant","ActiveApplication","ActiveLet","ActiveField"].map codeOf)

theorem other (c : InferenceCode) (mem : c ∈ otherTypes) : Keeps R (Read R) c := by
  simp only [otherTypes,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro sorts vs Ω hs _ _
    exact .synthesis (.other (by nofun) (by nofun))

theorem active (c : InferenceCode) (mem : c ∈ activities) : Keeps R (Read R) c := by
  simp only [activities,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  all_goals
    intro sorts vs Ω hs _ _
    exact .computation (fun _ _ => ⟨by nofun,by nofun⟩)

def reviewed (c : InferenceCode) : Bool :=
  (judgmentOf c.conclusion).any fun i =>
    !watch i || direct.any (·.same c) || otherTypes.any (·.same c) || activities.any (·.same c)

/-- The inspection is over the program itself. Later declarations of
the meaning of each judgment do not participate in this induction. -/
theorem cover : (codes.take firstFact).all reviewed = true := by kernel_reflexivity

theorem keeps {c : InferenceCode} (present : c ∈ codes.take firstFact) :
    Keeps R (Read R) c := by
  obtain ⟨i,states,selected⟩ := exists_judgment (List.all_eq_true.mp cover _ present)
  simp only [Bool.or_eq_true,Bool.not_eq_true'] at selected
  rcases selected with ((outside | here) | additional) | enabled
  · intro sorts vs Γ hs _ _
    apply Observation.other
    rw [statedBy_instanceOf _ _ _ states,Option.any_some]
    exact outside
  · obtain ⟨r,there,same⟩ := List.any_eq_true.mp here
    exact relevant _ ((InferenceCode.same_iff _ _).mp same ▸ there)
  · obtain ⟨r,there,same⟩ := List.any_eq_true.mp additional
    exact other _ ((InferenceCode.same_iff _ _).mp same ▸ there)
  · obtain ⟨r,there,same⟩ := List.any_eq_true.mp enabled
    exact active _ ((InferenceCode.same_iff _ _).mp same ▸ there)

end ApplicationSteps
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
