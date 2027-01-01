module

public import Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences

/-!
# Preorder of the declarations visited by a firing

Root first, then the proofs of each premise in order. A guard has
no declaration of its own. Iteration contributes the visits of each
member, with repetitions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Engine
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open TypedOccurrences (Sites)

namespace TypedFirings

variable {l : LanguageDef.Source} {env : RelationEnv} {sites : Sites l} {judge : TypedOccurrences.Typing}

mutual
def visits {Γ a b s w t} (trace : TypedOccurrences.WithTyping.Trace env l sites judge Γ a b s w t) : List sites.Site :=
  match trace with
  | .rule i _ _ _ children _ _ => i :: portVisits children
termination_by structural trace

def childVisits {Γ Ω atSite bs p d w final}
    (port : TypedOccurrences.WithTyping.Port env l sites judge Γ Ω atSite bs p d w final) : List sites.Site :=
  match port with
  | .fresh .. | .relation .. => []
  | .call _ _ _ _ child _ _ => visits child
  | .each _ _ children => memberVisits children
termination_by structural port

def memberVisits {Γ Ω Λ atSite bs x a body d elements ws}
    (members : TypedOccurrences.WithTyping.Members env l sites judge Γ Ω Λ atSite bs x a body d elements ws) :
    List sites.Site :=
  match members with
  | .nil => []
  | .cons _ _ head more => childVisits head ++ memberVisits more
termination_by structural members

def portVisits {Γ atSite locals bs ps ds ws final}
    (ports : TypedOccurrences.WithTyping.Ports env l sites judge Γ atSite locals bs ps ds ws final) :
    List sites.Site :=
  match ports with
  | .nil _ => []
  | .cons _ head _ more => childVisits head ++ portVisits more
termination_by structural ports
end

end TypedFirings

open TypedFirings (visits portVisits memberVisits childVisits)

namespace AuthoredStages.RuleObservations

mutual
def positions : Witness → List Nat
  | .rule i _ ds => i :: sequence ds
  | .base _ => []
  | .premiseStep d .. => positions d
  | .forAll ds => sequence ds
termination_by structural d => d

def sequence : List Witness → List Nat
  | [] => []
  | d :: ds => positions d ++ sequence ds
termination_by structural ds => ds
end

section Typed
variable {env : RelationEnv} {l : LanguageDef.Source} {S : Sites l} {F : TypedOccurrences.Typing}

mutual
theorem ordered {Γ a b x w y} (r : TypedOccurrences.WithTyping.Trace env l S F Γ a b x w y) :
    (visits r).map (fun i => (S.index i).val) = positions w :=
  match r with
  | .rule _ _ _ _ children _ _ => by rw [visits,positions,List.map_cons,port_order children]
termination_by structural r

theorem child_order {Γ Ω f bs p d w out}
    (r : TypedOccurrences.WithTyping.Port env l S F Γ Ω f bs p d w out) :
    (childVisits r).map (fun i => (S.index i).val) = positions w :=
  match r with
  | .fresh .. | .relation .. => rfl
  | .call _ _ _ _ child _ _ => ordered child
  | .each _ _ children => members_order children
termination_by structural r

theorem members_order {Γ Ω Λ f before x a p d elems ws}
    (r : TypedOccurrences.WithTyping.Members env l S F Γ Ω Λ f before x a p d elems ws) :
    (memberVisits r).map (fun i => (S.index i).val) = sequence ws :=
  match r with
  | .nil => rfl
  | .cons _ _ head tail => by rw [memberVisits,List.map_append,child_order head,members_order tail,sequence]
termination_by structural r

theorem port_order {Γ f xs before ps ds ws final}
    (r : TypedOccurrences.WithTyping.Ports env l S F Γ f xs before ps ds ws final) :
    (portVisits r).map (fun i => (S.index i).val) = sequence ws :=
  match r with
  | .nil _ => rfl
  | .cons _ head _ tail => by rw [portVisits,List.map_append,child_order head,port_order tail,sequence]
termination_by structural r
end
end Typed

#print axioms ordered

end AuthoredStages.RuleObservations

namespace TypedOccurrences

open AuthoredStages.RuleObservations (positions sequence)

variable {env : RelationEnv} {l : LanguageDef.Source} {sites : Sites l} {free : FreeTypeContext}

/-- A table encodes each usable site. Reading an index recovers both the
source ordinal and the specified data about the selected formation. -/
def Sites.represented {l : LanguageDef.Source} (S : Sites l) (rows : List RewriteRule) (origin : Nat → Nat)
    {A : Type} (read : Nat → Option A) (record : S.Site → A) :=
  ∀ i, ∃ n, rows[n]? = some (S.rule i) ∧ origin n = (S.index i).val ∧ read n = some (record i)

variable {rows : List RewriteRule} {origin : Nat → Nat} {A : Type} {read : Nat → Option A} {record : sites.Site → A}

namespace WithTyping
variable {judge : Typing}

mutual
/-- Each use chooses its own resolved instruction. Forgetting the sort
evidence produces a schematic witness over the chosen table. Returning
the indices to their source positions recovers the original witness. -/
theorem Trace.projects {Γ a b s w t} (r : Trace env l sites judge Γ a b s w t)
    (table : sites.represented rows origin read record) :
    ∃ v, ReferenceStep.StepValid env {l with rewrites := rows} s v t ∧ v.mapRules origin = w ∧
      (positions v).mapM read = some ((visits r).map record) :=
  match r with
  | .rule i _ matched _ children made _ => by
    obtain ⟨index,lookup,key,stored⟩ := table i
    obtain ⟨_,checked,same,words⟩ := Ports.projects children table
    refine ⟨_,Inputs.StepValid.rule lookup matched checked made,by rw [Witness.mapRules,key,same],?_⟩
    rw [visits,positions,List.mapM_cons,stored,words,List.map_cons]
    rfl
termination_by structural r

theorem Port.projects {Γ Ω atSite before p d w after}
    (r : Port env l sites judge Γ Ω atSite before p d w after) (table : sites.represented rows origin read record) :
    ∃ v, ReferenceStep.PremiseValid env {l with rewrites := rows} atSite before p v after ∧ v.mapRules origin = w ∧
      (positions v).mapM read = some ((childVisits r).map record) :=
  match r with
  | .fresh holds => ⟨_,Inputs.PremiseValid.base rfl holds,rfl,rfl⟩
  | .relation holds _ => ⟨_,Inputs.PremiseValid.base rfl holds,rfl,rfl⟩
  | .call endpoints _ _ sent child received merged => by
    obtain ⟨_,checked,same,words⟩ := Trace.projects child table
    refine ⟨_,Inputs.PremiseValid.step endpoints sent checked received merged,by rw [Witness.mapRules,same],words⟩
  | .each lookup _ children => by
    obtain ⟨_,checked,same,words⟩ := Members.projects children table
    refine ⟨_,Inputs.PremiseValid.forAll lookup checked,by rw [Witness.mapRules,same],words⟩
termination_by structural r

theorem Members.projects {Γ Ω Λ atSite before x a p d elems ws}
    (r : Members env l sites judge Γ Ω Λ atSite before x a p d elems ws)
    (table : sites.represented rows origin read record) :
    ∃ vs, ReferenceStep.ForAllValid env {l with rewrites := rows} atSite before x p elems vs ∧
      Witness.mapRulesList origin vs = ws ∧
      (sequence vs).mapM read = some ((memberVisits r).map record) :=
  match r with
  | .nil => ⟨_,Inputs.ForAllValid.nil,rfl,rfl⟩
  | .cons _ _ child tail => by
    obtain ⟨_,head,first,hwords⟩ := Port.projects child table
    obtain ⟨_,rest,later,twords⟩ := Members.projects tail table
    refine ⟨_,Inputs.ForAllValid.cons head rest,by rw [Witness.mapRulesList,first,later],?_⟩
    rw [memberVisits,sequence,List.map_append,List.mapM_append,hwords,twords]
    rfl
termination_by structural r

theorem Ports.projects {Γ atSite locals before ps ds ws after}
    (r : Ports env l sites judge Γ atSite locals before ps ds ws after)
    (table : sites.represented rows origin read record) :
    ∃ vs, ReferenceStep.PremisesValid env {l with rewrites := rows} atSite before ps vs after ∧
      Witness.mapRulesList origin vs = ws ∧
      (sequence vs).mapM read = some ((portVisits r).map record) :=
  match r with
  | .nil _ => ⟨_,Inputs.PremisesValid.nil _,rfl,rfl⟩
  | .cons _ child _ tail => by
    obtain ⟨_,head,first,hwords⟩ := Port.projects child table
    obtain ⟨_,rest,later,twords⟩ := Ports.projects tail table
    refine ⟨_,Inputs.PremisesValid.cons head rest,by rw [Witness.mapRulesList,first,later],?_⟩
    rw [portVisits,sequence,List.map_append,List.mapM_append,hwords,twords]
    rfl
termination_by structural r
end

end WithTyping

/-- At direct sites the original index itself is the replay address. -/
theorem Trace.valid {Γ a b s w t} (r : Trace env l sites free Γ a b s w t)
    (direct : sites.direct) : ReferenceStep.StepValid env l s w t := by
  have table : sites.represented l.rewrites id some (fun i => (sites.index i).val) := fun i =>
    ⟨_,(List.getElem?_eq_getElem (sites.index i).isLt).trans (congrArg some (direct i).symm),rfl,rfl⟩
  obtain ⟨v,ok,same,_⟩ := r.projects table
  rw [Witness.mapRules_id] at same
  exact same ▸ ok

theorem Step.valid {Γ a b s w t} (step : Step env l sites free Γ a b s w t)
    (direct : sites.direct) :
    ReferenceStep.StepValid env l s w t := by
  obtain ⟨r⟩ := step
  exact r.valid direct

theorem Step.replays {Γ a b s w t} (step : Step env l sites free Γ a b s w t)
    (direct : sites.direct) :
    ReferenceStep.checkStep env l s w = some t :=
  (ReferenceStep.checkStep_eq_some_iff env l w).mpr (step.valid direct)

#print axioms WithTyping.Trace.projects

end TypedOccurrences
end Mettapedia.GSLT.Compilation.Correctness
