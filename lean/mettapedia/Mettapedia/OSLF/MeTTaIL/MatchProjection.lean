module

public import Mettapedia.OSLF.MeTTaIL.LinearCongruence

/-!
# Comparing repeated captures modulo binder names

Project the result of a scoped match to representatives of α-classes.
At identity occurrences the projection gives precisely the structural
matches on a representative of the subject. It preserves their order,
including each choice of equal occurrences and the corresponding rest.
The original assignment still carries the author's binder names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.MatchProjection

open Syntax Match

def entry (p : String × Pattern) := (p.1, p.2.eraseBinderMetadata)

def project (bs : Bindings) : Bindings := bs.map entry

theorem find (bs : Bindings) (x : String) :
    (project bs).find? (·.1 == x) = (bs.find? (·.1 == x)).map entry :=
  List.find?_map

theorem merge (a b : Bindings) :
    (mergeBindingsWith Frame.agrees a b).map project = mergeBindings (project a) (project b) := by
  induction b generalizing a with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨x,v⟩ := p
    have cons : project ((x,v) :: tail) = (x,v.eraseBinderMetadata) :: project tail := rfl
    simp only [cons,mergeBindingsWith,mergeBindings,List.foldlM_cons,find]
    cases hit : a.find? (·.1 == x) with
    | none => exact ih ((x,v)::a)
    | some p =>
      obtain ⟨y,u⟩ := p
      simp only [Option.map_some,entry,Frame.agrees]
      change ((if u.eraseBinderMetadata == v.eraseBinderMetadata then some a else none).bind
          (fun b => mergeBindingsWith Frame.agrees b tail)).map project =
        ((if u.eraseBinderMetadata == v.eraseBinderMetadata then some (project a) else none).bind
          (fun b => mergeBindings b (project tail)))
      split
      · exact ih a
      · rfl

theorem join {a b c d : List Bindings} (left : a.map project = b) (right : c.map project = d) :
    (a.flatMap fun x => c.filterMap (mergeBindingsWith Frame.agrees x)).map project =
      b.flatMap fun x => d.filterMap (mergeBindings x) := by
  subst b d
  simp only [List.map_flatMap,List.map_filterMap,List.flatMap_map,List.filterMap_map,
    Function.comp_def,merge]

mutual
theorem term (path : List Nat) (depth : Nat) :
    ∀ p t, (matchPatternReading Frame.agrees identityReading path depth p t).map project =
      matchPattern p t.eraseBinderMetadata
  | .fvar _, _ => by simp [matchPatternReading,matchPattern,project,entry]
  | .bvar _, t => by
    cases t <;> simp [matchPatternReading,matchPattern,Pattern.eraseBinderMetadata,apply_ite,project]
  | .apply _ ps, t => by
    cases t <;> simp only [matchPatternReading,matchPattern,Pattern.eraseBinderMetadata,
      Pattern.eraseBinderMetadataList_eq_map,List.map_nil,List.length_map]
    split
    · exact ordered path depth 0 ps _
    · rfl
  | .lambda _ b, t => by
    cases t <;> simp [matchPatternReading,matchPattern,Pattern.eraseBinderMetadata,term _ _ b]
  | .multiLambda _ _ b, t => by
    cases t <;> simp only [matchPatternReading,matchPattern,Pattern.eraseBinderMetadata,List.map_nil]
    split
    · exact term _ _ b _
    · rfl
  | .subst b v, t => by
    cases t <;> simp only [matchPatternReading,matchPattern,Pattern.eraseBinderMetadata,List.map_nil]
    exact join (term _ _ b _) (term _ _ v _)
  | .collection k ps rest, t => by
    cases t <;> simp only [matchPatternReading,matchPattern,Pattern.eraseBinderMetadata,
      Pattern.eraseBinderMetadataList_eq_map,List.map_nil]
    rename_i actual ts r
    unfold matchPattern
    by_cases same : (k == actual) = true
    · rw [ite_eq_left same,ite_eq_left same]
      by_cases vec : (k == CollType.vec) = true
      · rw [ite_eq_left vec,ite_eq_left vec]
        cases rest with
        | none => exact ordered _ _ _ ps _
        | some x =>
          simp only [identityReading,Option.bind_some,List.map_filterMap,merge]
          rw [← List.map_take,← List.map_drop,← ordered path depth 0 ps, List.filterMap_map]
          simp [project,entry,Pattern.eraseBinderMetadata,Function.comp_def]
      · rw [ite_eq_right vec,ite_eq_right vec]
        exact unordered path depth 0 ps rest k ts
    · simp [same]
termination_by structural p => p

theorem ordered (path : List Nat) (depth i : Nat) :
    ∀ ps ts, (matchArgsReading Frame.agrees identityReading path depth i ps ts).map project =
      matchArgs ps (ts.map Pattern.eraseBinderMetadata)
  | [], [] => by simp [matchArgsReading,matchArgs,project]
  | [], _ :: _ => by simp [matchArgsReading,matchArgs]
  | _ :: _, [] => by simp [matchArgsReading,matchArgs]
  | p :: ps, t :: ts => by
    rw [matchArgsReading,List.map_cons,matchArgs]
    exact join (term _ _ p t) (ordered path depth (i+1) ps ts)
termination_by structural ps => ps

theorem unordered (path : List Nat) (depth i : Nat) :
    ∀ ps rest k ts, (matchBagReading Frame.agrees identityReading path depth i ps rest k ts).map project =
      matchBag ps rest k (ts.map Pattern.eraseBinderMetadata)
  | [], none, k, ts => by cases ts <;> simp [matchBagReading,matchBag,project]
  | [], some x, k, ts => by
    simp [matchBagReading,matchBag,project,entry,Pattern.eraseBinderMetadata]
  | p :: ps, rest, k, ts => by
    rw [matchBagReading,matchBag,List.map_flatMap,List.zipIdx_map,List.flatMap_map]
    apply List.flatMap_congr
    rintro ⟨v,j⟩ _
    dsimp only [Prod.map,id]
    rw [List.eraseIdx_map]
    exact join (term _ _ p v) (unordered path depth (i+1) ps rest k _)
termination_by structural ps => ps
end

#print axioms term

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.MatchProjection
