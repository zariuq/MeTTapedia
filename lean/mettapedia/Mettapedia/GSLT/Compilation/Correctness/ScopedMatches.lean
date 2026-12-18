module

public import Mettapedia.GSLT.Compilation.Correctness.OccurrenceProjection

/-!
# Projecting a list of higher-order matches

Both sides use the same matcher. An occurrence reading can transport
a body to another depth, invert a spine or check a value against a
previous binding. The result is a list equality, retaining repetitions
and the order of alternatives even for unordered collections.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderProjection

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Pattern (eraseBinderMetadata)
open MatchProjection (project entry)

theorem merge (a b : Bindings) :
    mergeBindingsWith Frame.agrees (project a) (project b) =
      (mergeBindingsWith Frame.agrees a b).map project := by
  induction b generalizing a with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨x,v⟩ := p
    have cons : project ((x,v) :: tail) = (x,v.eraseBinderMetadata) :: project tail := rfl
    simp only [cons,mergeBindingsWith,List.foldlM_cons,MatchProjection.find]
    cases a.find? (·.1 == x) with
    | none => exact ih ((x,v)::a)
    | some p =>
      obtain ⟨y,u⟩ := p
      simp only [Option.map_some,entry,Frame.agrees,Pattern.eraseBinderMetadata_idempotent]
      change ((if u.eraseBinderMetadata == v.eraseBinderMetadata then some (project a) else none).bind
          (fun b => mergeBindingsWith Frame.agrees b (project tail))) =
        ((if u.eraseBinderMetadata == v.eraseBinderMetadata then some a else none).bind
          (fun b => mergeBindingsWith Frame.agrees b tail)).map project
      split
      · exact ih a
      · rfl

theorem pair {a b c d : List Bindings}
    (l : b = a.map project) (r : d = c.map project) :
    (b.flatMap fun x => d.filterMap (mergeBindingsWith Frame.agrees x)) =
      (a.flatMap fun x => c.filterMap (mergeBindingsWith Frame.agrees x)).map project := by
  subst b d
  simp only [List.map_flatMap,List.map_filterMap,List.flatMap_map,List.filterMap_map,
    Function.comp_def,merge]

def Reads (r r' : OccurrenceReading) : Prop :=
  ∀ x path d t, r' x path d t.eraseBinderMetadata = (r x path d t).map eraseBinderMetadata

variable {r r' : OccurrenceReading}

theorem Reads.one (h : Reads r r') (x : String) (path : List Nat) (d : Nat) (t : Pattern) :
    readBinding r' x path d t.eraseBinderMetadata = (readBinding r x path d t).map project := by
  rw [readBinding,readBinding,h]
  cases r x path d t <;> rfl

mutual
theorem Reads.matches (h : Reads r r') (path : List Nat) (d : Nat) :
    ∀ p t : Pattern,
      matchPatternReading Frame.agrees r' path d p.eraseBinderMetadata t.eraseBinderMetadata =
        (matchPatternReading Frame.agrees r path d p t).map project
  | .fvar x, t => by
    rw [eraseBinderMetadata,matchPatternReading,matchPatternReading]
    exact h.one ..
  | .bvar _, t => by
    cases t <;> simp [matchPatternReading,eraseBinderMetadata,apply_ite,project]
  | .apply _ ps, t => by
    cases t <;> simp only [eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,
      matchPatternReading,List.map_nil,List.length_map]
    split
    · exact h.ordered path d 0 ps _
    · rfl
  | .lambda _ b, t => by
    cases t <;> simp only [eraseBinderMetadata,matchPatternReading,List.map_nil,h.matches _ _ b]
  | .multiLambda _ _ b, t => by
    cases t <;> simp only [eraseBinderMetadata,matchPatternReading,List.map_nil]
    split
    · exact h.matches _ _ b _
    · rfl
  | .subst b v, t => by
    cases t <;> simp only [eraseBinderMetadata,matchPatternReading,List.map_nil]
    exact pair (h.matches _ _ b _) (h.matches _ _ v _)
  | .collection k ps rest, t => by
    cases t <;> simp only [eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,
      matchPatternReading,List.map_nil]
    rename_i actual ts tail
    split
    · split
      · cases rest with
        | none => exact h.ordered _ _ _ ps _
        | some x =>
          simp only [List.length_map,← List.map_take,← List.map_drop,h.ordered _ _ 0 ps,
            List.filterMap_map,List.map_filterMap]
          have step := h x (path ++ [ps.length]) d (.collection .vec (ts.drop ps.length) none)
          rw [eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map] at step
          simp only [Function.comp_def,step,Option.map_bind,Option.bind_map]
          congr 1
          funext bs
          apply congrArg
          funext v
          exact merge bs [(x,v)]
      · exact h.bag path d 0 ps rest k _
    · rfl
termination_by structural p => p

theorem Reads.ordered (h : Reads r r') (path : List Nat) (d i : Nat) :
    ∀ ps ts : List Pattern,
      matchArgsReading Frame.agrees r' path d i (ps.map eraseBinderMetadata) (ts.map eraseBinderMetadata) =
        (matchArgsReading Frame.agrees r path d i ps ts).map project
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | p :: ps, t :: ts => by
    rw [List.map_cons,List.map_cons,matchArgsReading,matchArgsReading]
    exact pair (h.matches _ _ p t) (h.ordered path d (i+1) ps ts)
termination_by structural ps => ps

theorem Reads.bag (h : Reads r r') (path : List Nat) (d i : Nat) :
    ∀ ps rest k ts,
      matchBagReading Frame.agrees r' path d i (ps.map eraseBinderMetadata) rest k (ts.map eraseBinderMetadata) =
        (matchBagReading Frame.agrees r path d i ps rest k ts).map project
  | [], none, k, ts => by cases ts <;> rfl
  | [], some x, k, ts => by
    rw [List.map_nil,matchBagReading,matchBagReading]
    simpa only [eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map] using
      h.one x (path ++ [i]) d (.collection k ts none)
  | p :: ps, rest, k, ts => by
    rw [List.map_cons,matchBagReading,matchBagReading,List.map_flatMap,List.zipIdx_map,List.flatMap_map]
    apply List.flatMap_congr
    rintro ⟨v,j⟩ _
    dsimp only [Prod.map,id]
    rw [List.eraseIdx_map]
    exact pair (h.matches _ _ p v) (h.bag path d (i+1) ps rest k _)
termination_by structural ps => ps
end

theorem atSite (s : Pattern) : Reads (Inputs.atBinding s) (Inputs.atBinding s.eraseBinderMetadata) := by
  intro x path d t
  simp only [Inputs.atBinding,capture,move]

theorem declaredReading_map (r : RewriteRule) (b : RuleBindingSpec) :
    Reads (declaredReading r b) (declaredReading (rule r) (spec b)) := by
  intro x path d t
  have dep : dependencies? (spec b) x = dependencies? b x := rfl
  have left : (rule r).left = r.left.eraseBinderMetadata := rfl
  simp only [declaredReading,dep,arguments,binding,reach,left,capture,
    Option.bind_eq_bind,Option.bind_map,Option.map_bind,Function.comp_def,recover,instantiate]
  rfl

theorem leftValue (r : RewriteRule) :
    Reads (Inputs.schematic.leftValue r) (Inputs.schematic.leftValue (rule r)) := by
  have left : (rule r).left = r.left.eraseBinderMetadata := rfl
  have decl : (rule r).bindings = r.bindings.map spec := rfl
  cases b : r.bindings with
  | none => simp only [Inputs.leftValue,decl,left,b,Option.map_none]; exact atSite _
  | some value =>
    intro x path d t
    simp only [Inputs.leftValue,decl,left,b,Option.map_some,BinderProjection.implicit,ruleReading]
    split
    · exact atSite _ x path d t
    · exact declaredReading_map r value x path d t

theorem initial (r : RewriteRule) (s : Pattern) :
    Inputs.schematic.matchLeft (rule r) s.eraseBinderMetadata =
      (Inputs.schematic.matchLeft r s).map project :=
  (leftValue r).matches [] 0 r.left s

#print axioms initial

end Mettapedia.GSLT.Compilation.Correctness.BinderProjection
