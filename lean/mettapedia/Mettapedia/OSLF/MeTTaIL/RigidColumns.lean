module

public import Mettapedia.OSLF.MeTTaIL.StructuredQueries
public import Mettapedia.OSLF.MeTTaIL.DeterminedRequests

/-!
# Transmitting a fixed proof through variable and rigid query columns

A query may mix parameters with fixed syntax such as a distinguished
truth value. Its answers may contain binders. Exact comparison of a
known field implies agreement up to renaming, so a successful fixed
derivation gives a schematic derivation with the same witness.
This direction requires no restriction on the relation provider.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.RigidColumns

open Syntax Match Engine
open RootQueries (frame)

def field : Pattern → Bool
  | .fvar _ => true
  | p => p.freeFvarNames.isEmpty

def query : Premise → Bool
  | .relationQuery _ ps => binderFreeList ps && ps.all field
  | _ => false

def accepts (r : RewriteRule) :=
  r.bindings.isNone && leftByCapture r && decide r.left.freeFvarNames.Nodup &&
    binderFree (captureSites r) && r.premises.all query

variable {sites : Pattern} {seed : Bindings} {env : RelationEnv} {l : LanguageDef.Source}

theorem one (root : binderFree sites) (port : Nat) (p t : Pattern) (ok : field p) :
    matchRelationArgument seed p t ⊆ (frame sites).receive seed port p t := by
  by_cases variableAt : ∃ x, p = .fvar x
  · obtain ⟨x,rfl⟩ := variableAt
    rw [RootQueries.receive root,matchRelationArgument,RootQueries.field]
    cases seed.lookup x with
    | none => exact List.Subset.refl _
    | some held =>
      by_cases same : held = t
      · subst held
        simp [Inputs.equality,Frame.agrees]
      · simp [same]
  · have empty : p.freeFvarNames = [] := by
      cases p <;> try exact List.isEmpty_iff.mp ok
      exact False.elim (variableAt ⟨_,rfl⟩)
    have equal := (DeterminedRequests.closed empty ((frame sites).compareAt seed port) t 0).1
    have same : matchRelationArgument seed p t = (frame sites).receive seed port p t := by
      cases p <;> try exact equal.symm
      exact False.elim (variableAt ⟨_,rfl⟩)
    rw [same]

theorem several (root : binderFree sites) (port : Nat)
    (ps ts : List Pattern) (ok : ps.all field) :
    matchRelationArgs seed ps ts ⊆ (frame sites).readFields seed port ps ts := by
  induction ps generalizing ts port seed with
  | nil => cases ts <;> simp [matchRelationArgs,Frame.readFields]
  | cons p ps ih =>
    cases ts with
    | nil => simp [matchRelationArgs,Frame.readFields]
    | cons t ts =>
      obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
      intro result present
      rw [matchRelationArgs,List.mem_flatMap] at present
      obtain ⟨bs,seen,more⟩ := present
      rw [Frame.readFields,List.mem_flatMap]
      refine ⟨bs,one root port p t first seen,?_⟩
      cases h : mergeBindings seed bs with
      | none => rw [h] at more;cases more
      | some mid =>
        rw [h] at more
        exact List.filterMap_subset (mergeBindings bs) (ih (seed := mid) (port+1) ts tail) more

theorem included {p : Premise} (root : binderFree sites) (ok : query p) :
    Guard.observe none env l seed p ⊆ Guard.observe (some (frame sites)) env l seed p := by
  cases p <;> try contradiction
  rename_i n ps
  obtain ⟨free,fields⟩ := Bool.and_eq_true_iff.mp ok
  have sent := (StructuredQueries.request (seed := seed) 0 root ps free).1
  rw [Guard.read_query,Guard.read_query,Guard.query,Guard.query]
  simp only [Guard.provided,Guard.offer,sent,List.subset_def,List.mem_flatMap]
  rintro out ⟨tuple,mem,selected⟩
  exact ⟨tuple,mem,List.filterMap_subset (mergeBindings seed) (several root 0 ps tuple fields) selected⟩

theorem premises {ps : List Premise} {ws : List Witness} {out : Bindings}
    (root : binderFree sites) (yes : ps.all query)
    (steps : Inputs.literal.PremisesValid env l (frame sites) seed ps ws out) :
    Inputs.schematic.PremisesValid env l (frame sites) seed ps ws out := by
  induction ps generalizing seed ws with
  | nil => cases steps;exact .nil _
  | cons p ps ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp yes
    cases steps with
    | cons h more =>
      have same (i : Inputs) : i.next (frame sites) = frame sites := by cases i <;> rfl
      rw [same] at more
      refine .cons ?_ (by rw [same];exact ih tail more)
      cases h with
      | base kind member => exact .base kind (included root head member)
      | step ends => cases p <;> first | cases head | cases ends
      | forAll => contradiction

theorem transfer {a b : Pattern} {w : Witness} (ok : l.rewrites.all accepts)
    (step : Fixed.StepValid env l a w b) : StepValid env l a w b := by
  cases step with
  | @rule _ _ k r first last ws found hit ps reduce =>
    have good := List.all_eq_true.mp ok r (List.mem_of_getElem? found)
    simp only [accepts,Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq] at good
    obtain ⟨⟨⟨⟨raw,plain⟩,linear⟩,root⟩,all⟩ := good
    have only (p : Premise) (h : query p) : Inputs.inputSites p = [] := by
      cases p <;> first | rfl | cases h
    have beginAt := RootQueries.start_of_inputs only raw all
    have places := RootQueries.sites_of_inputs only raw all
    rw [beginAt] at ps
    refine .rule (initial := first) (final := last) found ?_ ?_ ?_
    · rwa [MatchedOccurrences.identical (.inr plain) (.inr linear)]
    · rw [beginAt]
      exact premises root all ps
    · simpa only [ruleReduct?,raw,places] using reduce

#print axioms transfer

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.RigidColumns
