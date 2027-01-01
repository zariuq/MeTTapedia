module

public import Mettapedia.GSLT.Compilation.Correctness.DependentRecords
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentConditions

/-!
# Dependent judgments as conditions of ordinary transformations

A read made by the transformation supplies its actual result tuple.
The judgment declaration selects a dependent telescope. Each field is
checked at the earlier arguments of that tuple. The sequent includes
precisely the ambient scope and assumptions of the caller.

Inference applications and local hypotheses keep their original sites,
substitutions and formation evidence. Movement has the usual scoped
premises, so a quantified call iterates the actual collection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open RelationReads (Use Supplied)
open JudgmentConditions (Goal Rules)

structure Caller (L : Language) where
  depth : Nat
  context : Context depth
  assumptions : List (Call L.judgments depth)

variable {L : Language}

def Caller.empty (L : Language) : Caller L := ⟨0,.nil,[]⟩

/-- External results are object terms in this scope. Metavariables
in the question may be instantiated by matching, but a free name in a
returned value is never guessed to be a constructor with that spelling. -/
def request (γ : Caller L) (u : Use) : Option (Request L.judgments) := do
  guard (u.result.all (·.isGroundAt γ.depth))
  let call ← readCall L.entry L.judgments (n := γ.depth) (fun _ => none)
    ⟨u.relation,u.result⟩
  return ⟨γ.depth,γ.context,γ.assumptions,call⟩

theorem request_iff (γ : Caller L) (u : Use) (q : Request L.judgments) :
    request γ u = some q ↔
      (∀ a ∈ u.result, a.isGroundAt γ.depth) ∧ ∃ c : Call L.judgments γ.depth,
        readCall L.entry L.judgments (fun _ => none) ⟨u.relation,u.result⟩ = some c ∧
        ⟨γ.depth,γ.context,γ.assumptions,c⟩ = q := by
  by_cases all : u.result.all (·.isGroundAt γ.depth)
  · have ok := List.all_eq_true.mp all
    simp [request,all,Option.bind_eq_some_iff]
    exact fun _ _ _ => ok
  · have no := mt List.all_eq_true.mpr all
    simp [request,all,no]

structure Site (L : Language) where
  ticket : Ticket L
  checked : replay L.entry (activate L ticket.citation).obligations.checks ticket.evidence

def Site.origin (s : Site L) : Nat ⊕ Index L :=
  match s.ticket.citation with
  | .hypothesis _ _ i => .inl i.val
  | .rule i .. => .inr i

abbrev Site.firing (s : Site L) := activate L s.ticket.citation

theorem Site.valid (s : Site L) : Valid L.entry s.firing.obligations.checks :=
  (replay_iff _ _).mp ⟨_,s.checked⟩

structure Package (L : Language) where
  host : LanguageDef.Source
  formed : Formed L
  equality : Setoid Pattern
  ambient : Engine.RelationEnv

abbrev Query (L : Language) := Goal (Caller L) (Request L.judgments)

variable (P : Package L)

def rules : Rules (Caller L) (Request L.judgments) (Site L) (Nat ⊕ Index L) where
  language _ := P.host
  equality _ := P.equality
  ambient _ := P.ambient
  request γ u j := request γ u = some j
  origin s := s.origin
  head s := s.firing.result
  body s := s.firing.obligations.children.map .prove

def enabled (γ : Caller L) (u : Use) : Prop :=
  ∃ q, request γ u = some q ∧ Derives L q

def meaning : Query L → Prop
  | .prove j => Derives L j
  | .step γ s t => ∃ w, Supplied P.ambient (enabled γ) P.host P.equality s w t

theorem activated (c : Citation L) (checked : Valid L.entry (activate L c).obligations.checks)
    (children : ∀ q ∈ (activate L c).obligations.children, Derives L q) :
    Derives L (activate L c).result := by
  cases c with
  | hypothesis Γ hs i => exact .hypothesis Γ hs _ (List.get_mem hs i) checked
  | rule i Γ hs σ => exact .rule i Γ hs σ checked children

theorem closed : (rules P).Closed (meaning P) := by
  constructor
  · intro s children
    exact activated s.ticket.citation s.valid fun q member =>
      children (.prove q) (List.mem_map_of_mem member)
  · intro γ s t w valid
    exact ⟨w,valid⟩

theorem include_proof {D : Query L → Prop} (hyp : (rules P).Closed D)
    {q : Request L.judgments} (proof : Derives L q) : D (.prove q) := by
  have introduce (c : Citation L)
      (checked : Valid L.entry (activate L c).obligations.checks)
      (children : ∀ j ∈ (activate L c).obligations.children, D (.prove j)) :
      D (.prove (activate L c).result) := by
    obtain ⟨e,good⟩ := (replay_iff _ _).mpr checked
    let s : Site L := ⟨⟨c,e⟩,good⟩
    apply hyp.infer s
    intro j inList
    obtain ⟨j,seen,rfl⟩ := List.mem_map.mp inList
    exact children j seen
  induction proof with
  | premise _ held _ => contradiction
  | hypothesis Γ hs j mem good =>
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact introduce (.hypothesis Γ hs i) good (by simp [activate])
  | rule i Γ hs σ checked _ ih => exact introduce (.rule i Γ hs σ) checked ih

/-- Adding the movement layer is conservative on the declared
dependent sequents. It cannot grant a new proof of a predicate. -/
theorem judgment (q : Request L.judgments) :
    (rules P).Derives (.prove q) ↔ Derives L q := by
  exact ⟨fun h => h _ (closed P),fun h _ closed' => include_proof P closed' h⟩

theorem movement (γ : Caller L) (s t : Pattern) :
    (rules P).Derives (.step γ s t) ↔
      ∃ w, Supplied P.ambient (enabled γ) P.host P.equality s w t := by
  constructor
  · exact fun h => h _ (closed P)
  · rintro ⟨w,support,allowed,step⟩ D closed'
    refine closed'.move γ s t w ⟨support,?_,step⟩
    intro u mem
    obtain ⟨j,read,proof⟩ := allowed u mem
    exact ⟨j,read,include_proof P closed' proof⟩

theorem calls (γ : Caller L) (s t : Pattern) :
    (∃ tree, JudgmentCalls.returns (rules P).layout (.step γ s t) tree) ↔
      ∃ w, Supplied P.ambient (enabled γ) P.host P.equality s w t :=
  ((rules P).answers_iff _).trans (movement P γ s t)

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards.judgment
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards.calls
