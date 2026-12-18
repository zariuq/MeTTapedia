module

public import Mettapedia.GSLT.LanguageDef.SchematicDeclarationTransport

/-!
# Simultaneous solution of binding occurrences after a symbol map

A match can read an application whose spine is not invertible before
the occurrence that determines its body. The map preserves this split.
It carries both the order of assignments and the deferred checks on
the selected terms. No inverse of the constructor map is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchematicTransport

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep RuleBinding ScopedRuleMatching ContextualMatching ScopedMatchingMaps
open StructuralRenamingSemantics (mapBindings)

theorem Supports.fold {α β γ δ : Type} {f : α → β} {g : γ → δ} {u : γ → α → Option γ}
    {v : δ → β → Option δ} (step : ∀ a b, Supports g (u a b) (v (g a) (f b)))
    (initial : γ) (items : List α) :
    Supports g (items.foldlM u initial) ((items.map f).foldlM v (g initial)) := by
  induction items generalizing initial with
  | nil => exact Supports.pure rfl
  | cons h t ih =>
    rw [List.foldlM_cons,List.map_cons,List.foldlM_cons]
    exact (step initial h).bind ih

namespace Simultaneous

variable (s : LanguageDefSymbolMap)

def test (p : Test) : Test :=
  (⟨p.1.name,p.1.depth,p.1.domains.map (List.map (mapTypeExpr s)),
    p.1.args.map (List.map (mapPattern s))⟩,mapPattern s p.2)

def Related (a b : Choices) := ∀ xs ∈ a, xs.map (test s) ∈ b

variable {s} {a b : RewriteRule}

theorem Related.both {x y u v} (h : Related s x y) (k : Related s u v) :
    Related s (both x u) (both y v) := by
  intro xs m
  obtain ⟨p,hp,qs⟩ := List.mem_flatMap.mp m
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp qs
  exact List.mem_flatMap.mpr ⟨_,h p hp,List.mem_map.mpr ⟨_,k q hq,(List.map_append).symm⟩⟩

theorem located (m : Image s a b) (spec x path d v) :
    test s (here a spec x path d,v) =
      (here b (mapRuleBindingSpec s spec) x path d,mapPattern s v) := by
  simp only [test,here,locate,dependencies?_map,arguments?_map m.toRuleMaps]

variable (spec : RuleBindingSpec)

local notation "A" => here a spec
local notation "B" => here b (mapRuleBindingSpec s spec)

mutual

theorem term (m : Image s a b) (path : List Nat) (d : Nat) : ∀ x y, Related s (align A path d x y)
    (align B path d (mapPattern s x) (mapPattern s y))
  | .fvar x,y => by
    intro l ok
    obtain rfl := List.mem_singleton.mp ok
    exact List.mem_singleton.mpr (congrArg (fun z => [z]) (located m spec _ _ _ _))
  | .bvar x,y => by
    cases y <;> simp [Related,mapPattern,align]
  | .apply op xs,y => by
    cases y <;> simp only [mapPattern,align,mapPatternList_eq_map] <;> try exact fun _ h => by cases h
    split
    · rename_i eq
      obtain rfl := beq_iff_eq.mp eq
      rw [ite_eq_left (beq_self_eq_true _)]
      exact orderedArgs m path d 0 xs _
    · exact fun _ h => by cases h
  | .lambda _ t,y => by
    cases y <;> simp only [mapPattern,align] <;> try exact fun _ h => by cases h
    exact term m _ _ t _
  | .multiLambda _ _ t,y => by
    cases y <;> simp only [mapPattern,align] <;> try exact fun _ h => by cases h
    split
    · exact term m _ _ t _
    · exact fun _ h => by cases h
  | .subst t u,y => by
    cases y <;> simp only [mapPattern,align] <;> try exact fun _ h => by cases h
    exact (term m _ _ t _).both (term m _ _ u _)
  | .collection k xs rest,y => by
    cases y <;> simp only [mapPattern,align,mapPatternList_eq_map,List.length_map] <;>
      try exact fun _ h => by cases h
    split
    · split
      · cases rest with
        | none => exact orderedArgs m path d 0 xs _
        | some x =>
          rw [← List.map_take,← List.map_drop]
          refine (orderedArgs m path d 0 xs _).both ?_
          intro l ok
          obtain rfl := List.mem_singleton.mp ok
          simp only [List.map_cons,List.map_nil,located m,List.mem_singleton,mapPattern,mapPatternList_eq_map]
      · exact unorderedArgs m path d 0 xs _ _ _
    · exact fun _ h => by cases h
termination_by structural x _ => x

theorem orderedArgs (m : Image s a b) (path : List Nat) (d i : Nat) : ∀ xs ys,
    Related s (ContextualMatching.ordered A path d i xs ys)
      (ContextualMatching.ordered B path d i (xs.map (mapPattern s)) (ys.map (mapPattern s)))
  | [],[] => by simp [Related,ContextualMatching.ordered]
  | [],_::_ | _::_,[] => fun _ h => by cases h
  | x::xs,y::ys => by
    simp only [List.map_cons,ContextualMatching.ordered]
    exact (term m _ d x y).both (orderedArgs m path d (i+1) xs ys)
termination_by structural xs _ => xs

theorem unorderedArgs (m : Image s a b) (path : List Nat) (d i : Nat) : ∀ xs tail k ys,
    Related s (ContextualMatching.unordered A path d i xs tail k ys)
      (ContextualMatching.unordered B path d i (xs.map (mapPattern s)) tail k (ys.map (mapPattern s)))
  | [],none,_,ys => by cases ys <;> simp [Related,ContextualMatching.unordered]
  | [],some _,_,_ => by
    simp only [List.map_nil,ContextualMatching.unordered]
    intro l ok
    obtain rfl := List.mem_singleton.mp ok
    simp only [List.map_cons,List.map_nil,located m,List.mem_singleton,mapPattern,mapPatternList_eq_map]
  | x::xs,tail,k,ys => by
    simp only [List.map_cons,ContextualMatching.unordered,List.zipIdx_map,List.flatMap_map]
    intro l ok
    obtain ⟨⟨y,j⟩,inYs,used⟩ := List.mem_flatMap.mp ok
    refine List.mem_flatMap.mpr ⟨(y,j),inYs,?_⟩
    simp only [Prod.map,id,List.eraseIdx_map]
    exact ((term m _ d x y).both (unorderedArgs m path d (i+1) xs tail k _)) l used
termination_by structural xs _ _ _ => xs

end

theorem invertible_map (s : LanguageDefSymbolMap) (q : Test) :
    invertible (test s q) = invertible q := by
  simp only [invertible,test]
  cases q.1.args <;> simp [variableSpine?_map]

theorem assign {as result : Assignment} (s : LanguageDefSymbolMap) {x : String} {v}
    (ok : assignWith (fun _ => Frame.agrees) as x v = some result) :
    assignWith (fun _ => Frame.agrees) (mapAssignment s as) x (mapValue s v) =
      some (mapAssignment s result) := by
  unfold assignWith at ok ⊢
  rw [lookup_map]
  cases found : lookup as x with
  | none =>
    rw [found] at ok
    cases ok
    rfl
  | some prior =>
    simp only [found,Option.map_some] at ok ⊢
    split at ok
    next same =>
      cases ok
      simp only [Bool.and_eq_true,beq_iff_eq] at same
      simp only [mapValue,same.1.1,same.1.2,beq_self_eq_true,agrees s _ _ same.2,
        Bool.and_self,ite_true]
    next => cases ok

theorem action (s : LanguageDefSymbolMap) (d : Nat) (as : Assignment) (q : Test) :
    Supports (mapAssignment s) (Test.action (fun _ => Frame.agrees) d as q)
      (Test.action (fun _ => Frame.agrees) d (mapAssignment s as) (test s q)) := by
  intro result ok
  simp only [Test.action,test,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨ds,given,args,found,val,read,done⟩ := ok
  rw [given,found]
  exact ⟨_,rfl,_,rfl,_,recoverValue?_map s read,assign s done⟩

theorem solve_map {d : Nat} {xs : List Test} {result : Assignment} (s : LanguageDefSymbolMap)
    (ok : solve (fun _ => Frame.agrees) d [] xs = some result) :
    solve (fun _ => Frame.agrees) d [] (xs.map (test s)) = some (mapAssignment s result) := by
  obtain ⟨filled,checked⟩ := solve_iff.mp ok
  apply solve_iff.mpr
  constructor
  · rw [List.filter_map,show invertible ∘ test s = invertible from funext (invertible_map s)]
    exact Supports.fold (f := test s) (g := mapAssignment s)
      (u := Test.action (fun _ => Frame.agrees) d) (v := Test.action (fun _ => Frame.agrees) d)
      (action s d) [] _ filled
  · intro y mem blocked
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    rw [invertible_map] at blocked
    obtain ⟨v,args,out,hv,hd,ha,valid,same⟩ := checked q hq blocked
    exact ⟨mapValue s v,args.map (mapPattern s),mapPattern s out,
      by simp only [test,lookup_map,hv,Option.map_some],
      by simp only [test,hd,Option.map_some,mapValue],
      by simp only [test,ha,Option.map_some],
      by simp only [test,instantiateValue?_map,valid,Option.map_some],
      agrees s _ _ same⟩

theorem capture (m : Image s a b) {d x as}
    (hit : as ∈ EquationClosure.captures .schematic a spec d x) :
    mapAssignment s as ∈ EquationClosure.captures .schematic b (mapRuleBindingSpec s spec)
      d (mapPattern s x) := by
  simp only [EquationClosure.captures,solutions,List.mem_filterMap] at hit ⊢
  obtain ⟨tests,aligned,done⟩ := hit
  rw [m.left]
  exact ⟨_,term spec m [] 0 _ _ tests aligned,solve_map s done⟩

theorem bodies_map (s : LanguageDefSymbolMap) (as : Assignment) :
    mapBindings s (bodies as) = bodies (mapAssignment s as) := by
  simp only [mapBindings,bodies,mapAssignment,List.map_map,Function.comp_def,mapValue]

theorem body (s : LanguageDefSymbolMap) (d : Nat) (as : Assignment) (q : String × Pattern) :
    Supports (mapAssignment s) (assignBody? spec d as q)
      (assignBody? (mapRuleBindingSpec s spec) d (mapAssignment s as) (q.1,mapPattern s q.2)) := by
  intro result h
  simp only [assignBody?,dependencies?_map] at h ⊢
  cases hd : dependencies? spec q.1 with
  | none => rw [hd] at h; cases h
  | some ds =>
    simp only [hd,Option.map_some,Option.bind_eq_bind,Option.bind_some,List.length_map,
      isWellScopedAt_mapPattern] at h ⊢
    unfold guard at h ⊢
    split at h
    next ok =>
      rw [ite_eq_left ok]
      exact assign_map s (value := ⟨ds,d,q.2⟩) h
    next => cases h

theorem extend (s : LanguageDefSymbolMap) (d : Nat) (as : Assignment) (bs : Bindings) :
    Supports (mapAssignment s) (extendBodies? spec d as bs)
      (extendBodies? (mapRuleBindingSpec s spec) d (mapAssignment s as) (mapBindings s bs)) :=
  Supports.fold (f := fun q : String × Pattern => (q.1,mapPattern s q.2)) (body spec s d) as bs

#print axioms capture
#print axioms extend

end Simultaneous

end Mettapedia.GSLT.LanguageDef.SchematicTransport
