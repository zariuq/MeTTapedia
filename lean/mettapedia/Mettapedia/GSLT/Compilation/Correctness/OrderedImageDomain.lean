module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedRuleImages

/-!
# The exact source domain of ordered step transport

For the identity plan there is no restriction on the shape of the
matched left side, on nesting, or on how many ordered premises a rule
uses. The syntactic restriction below can be checked without a language
or provider. A source tree in this fragment admits at least one plan
precisely when it is a valid native step.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep

mutual

def stepTree : Witness → Bool
  | .rule _ _ ws => stepChildren ws
  | _ => false

def stepChildren : List Witness → Bool
  | [] => true
  | .premiseStep d _ _ _ :: ws => stepTree d && stepChildren ws
  | _ => false

end

theorem call_shapes {ws : List Witness} (all : stepChildren ws) :
    ∀ w ∈ ws, IsCall w := by
  induction ws with
  | nil => exact fun _ h => nomatch h
  | cons w ws ih =>
    cases w <;> try contradiction
    case premiseStep =>
      exact List.forall_mem_cons.mpr
        ⟨⟨_,_,_,_,rfl⟩,ih (Bool.and_eq_true_iff.mp all).2⟩

theorem stepTree.conditional {w : Witness} (ok : stepTree w) : Conditional w := by
  cases w <;> try contradiction
  exact call_shapes ok

variable {E : Engine.RelationEnv} {L K : LanguageDef.Source} {a : Call}
  {cs : List Call} {s : Frame} {bs t : Bindings}
  {ps : List Premise} {ws : List Witness}

theorem ordered_shape (read : ordered s bs ps ws = some (cs,t)) :
    stepChildren ws ↔ ∀ c ∈ cs, stepTree c.proof := by
  induction ps generalizing s bs ws cs with
  | nil =>
    cases ws with
    | nil => cases read; simp [stepChildren]
    | cons => cases read
  | cons p ps ih =>
    cases ws with
    | nil => cases read
    | cons w ws =>
      simp only [ordered,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at read
      obtain ⟨⟨first,m⟩,head,⟨rest,z⟩,tail,rfl,rfl⟩ := read
      cases w <;> try contradiction
      case premiseStep d y ms result =>
        simp only [extract,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at head
        obtain ⟨⟨l,r⟩,_,inst,_,_,_,_,_,eq,_⟩ := head
        cases eq
        rw [stepChildren,Bool.and_eq_true,ih tail,List.forall_mem_cons]

theorem children_shape (read : a.read L = some cs) :
    stepTree a.proof ↔ ∀ c ∈ cs, stepTree c.proof := by
  obtain ⟨n,x,w,y⟩ := a
  change children L x w y = some cs at read
  cases w <;> try contradiction
  case rule i bs ws =>
    simp only [children,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at read
    obtain ⟨r,_,_,_,⟨calls,final⟩,seen,_,_,rfl⟩ := read
    exact ordered_shape seen

theorem Linked.fragment {f : Plan} (h : Linked f L K a) : stepTree a.proof := by
  induction h with
  | rule read _ _ ih => exact (children_shape read).mpr ih

theorem identity_of_valid (a : Call) (shape : stepTree a.proof) (valid : a.valid E L) :
    Linked .identity L L a := by
  obtain ⟨cs,read,all⟩ := children_iff.mpr ⟨stepTree.conditional shape,valid⟩
  refine .rule read ?_ ?_
  · rw [Plan.send_id,show Plan.identity.send = id from funext Plan.send_id,List.map_id]
    exact read
  · intro c mem
    exact identity_of_valid c ((children_shape read).mp shape c mem) (all c mem)
termination_by height a.proof
decreasing_by exact smaller read c mem

theorem identity_iff (E : Engine.RelationEnv) (L : LanguageDef.Source) (a : Call) :
    accepts .identity L L a ↔ stepTree a.proof ∧ checkStep E L a.start a.proof = some a.finish := by
  rw [accepts_iff,checkStep_eq_some_iff]
  exact ⟨fun h => ⟨h.fragment,(h.sound E E).1⟩,
    fun h => identity_of_valid a h.1 (E := E) h.2⟩

theorem domain_iff (E : Engine.RelationEnv) (L : LanguageDef.Source) (a : Call) :
    (∃ (f : Plan) (K : LanguageDef.Source), accepts f L K a) ↔
      stepTree a.proof ∧ checkStep E L a.start a.proof = some a.finish := by
  rw [← identity_iff]
  exact ⟨fun ⟨_,_,h⟩ => accepts_iff.mpr (accepts_iff.mp h).source,
    fun h => ⟨.identity,L,h⟩⟩

#print axioms identity_iff
#print axioms domain_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered
