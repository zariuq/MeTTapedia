module

public import Mettapedia.OSLF.MeTTaIL.RemainderProjection
public import Mettapedia.GSLT.LanguageDef.SchematicOperandTransport

/-!
# Transporting open requests, conclusions and collection suffixes

The scoped argument traversal follows the authored address of each
application. Collection remainders keep both their order and the
presence or absence of a tail variable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchematicTransport

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep
open StructuralRenamingSemantics (mapBindings find?_mapBindings)
open CaptureScope (CaptureAlike)
open SymbolMapSimulation (lookup_mapBindings)

variable {s : LanguageDefSymbolMap} {f g : Frame} (m : Frames s f g) (role : Reserved s)

def suffix (s : LanguageDefSymbolMap) (rest : List Pattern × Option String) :=
  (rest.1.map (mapPattern s),rest.2)

include m role in
theorem Frames.rest (i bs k path d tail) :
    Supports (suffix s) (f.rest i bs k path d tail)
      (g.rest i (mapBindings s bs) k path d tail) := by
  cases tail with
  | none => exact Supports.pure rfl
  | some x =>
    simp only [Frame.rest,find?_mapBindings]
    cases bs.find? (·.1 == x) with
    | none => exact Supports.pure rfl
    | some a =>
      obtain ⟨_,v⟩ := a
      have moved : restContribution k x (g.sending (mapBindings s bs) i x path d).act (mapPattern s v) =
          (restContribution k x (f.sending bs i x path d).act v).map (suffix s) := by
        refine restContribution_map (mapPattern s) k x ?_ ?_ (m.sending_map role i bs x path d) v
        · intro p
          cases p <;> rfl
        · intro p
          cases p <;> try rfl
          rename_i actual xs tail
          cases tail <;> try rfl
          simp only [closedElements, mapPattern, mapPatternList_eq_map]
          split <;> rfl
      intro t ok
      simp only [Option.map_some] at ok ⊢
      rw [moved, ok]
      rfl

include m role in
theorem Frames.conclusion (bs x path d) :
    Supports (mapPattern s) (f.conclusion bs x path d)
      (g.conclusion (mapBindings s bs) x path d) := by
  intro v ok
  obtain ⟨a,lookup,used⟩ := Option.bind_eq_some_iff.mp ok
  simp only [Frame.conclusion,lookup_mapBindings,lookup,Option.map_some,
    Option.bind_eq_bind,Option.bind_some,m.production]
  exact m.resolve role bs _ used

include m role in
theorem Frames.finishRest (bs path d k tail) :
    Supports (List.map (mapPattern s)) (f.finishRest bs path d k tail)
      (g.finishRest (mapBindings s bs) path d k tail) := by
  cases tail with
  | none => exact Supports.pure rfl
  | some x => exact spread s k (m.conclusion role bs x path d)

mutual
theorem Frames.instantiate (m : Frames s f g) (role : Reserved s) (port : Nat) (bs : Bindings)
    (path : List Nat) (d : Nat) : ∀ p : Pattern,
      Supports (mapPattern s) (f.instantiate port bs path d p)
        (g.instantiate port (mapBindings s bs) path d (mapPattern s p))
  | .fvar x => by
    simp only [Frame.instantiate,mapPattern,find?_mapBindings]
    cases bs.find? (·.1 == x) with
    | none => exact Supports.pure rfl
    | some a => exact m.sending role port bs x path d a.2
  | .bvar _ => Supports.pure rfl
  | .apply op args => by
    simp only [mapPattern,mapPatternList_eq_map,Frame.instantiate]
    exact (Frames.arguments m role port bs path d 0 args).map fun _ =>
      by simp only [mapPattern,mapPatternList_eq_map]
  | .lambda _ t => (Frames.instantiate m role port bs _ _ t).map fun _ => rfl
  | .multiLambda _ _ t => (Frames.instantiate m role port bs _ _ t).map fun _ => rfl
  | .subst t u => by
    refine (Frames.instantiate m role port bs (path ++ [1]) d u).bind fun a => ?_
    exact (Frames.instantiate m role port bs (path ++ [0]) (d+1) t).bind fun b =>
      Supports.pure (mapPattern_instantiateBVar s a b)
  | .collection k xs tail => by
    simp only [mapPattern,mapPatternList_eq_map,Frame.instantiate,List.length_map]
    refine (Frames.arguments m role port bs path d 0 xs).bind fun fields => ?_
    refine (m.rest role port bs k _ d tail).bind fun extra => Supports.pure ?_
    simp only [mapPattern,suffix,mapPatternList_eq_map,List.map_append]
termination_by structural p => p

theorem Frames.arguments (m : Frames s f g) (role : Reserved s) (port : Nat) (bs : Bindings)
    (path : List Nat) (d i : Nat) : ∀ xs : List Pattern,
      Supports (List.map (mapPattern s)) (f.arguments port bs path d i xs)
        (g.arguments port (mapBindings s bs) path d i (xs.map (mapPattern s)))
  | [] => Supports.pure rfl
  | x :: xs => (Frames.instantiate m role port bs _ _ x).cons
      (Frames.arguments m role port bs _ _ _ xs)
termination_by structural xs => xs
end

mutual
theorem Frames.finish (m : Frames s f g) (role : Reserved s) (bs : Bindings)
    (path : List Nat) (d : Nat) : ∀ p : Pattern,
      Supports (mapPattern s) (f.finish bs path d p)
        (g.finish (mapBindings s bs) path d (mapPattern s p))
  | .fvar x => m.conclusion role bs x path d
  | .bvar _ => Supports.pure rfl
  | .apply op args => by
    simp only [mapPattern,mapPatternList_eq_map,Frame.finish]
    exact (Frames.finished m role bs path d 0 args).map fun _ =>
      by simp only [mapPattern,mapPatternList_eq_map]
  | .lambda _ t => (Frames.finish m role bs _ _ t).map fun _ => rfl
  | .multiLambda _ _ t => (Frames.finish m role bs _ _ t).map fun _ => rfl
  | .subst t u => by
    refine (Frames.finish m role bs (path ++ [1]) d u).bind fun a => ?_
    exact (Frames.finish m role bs (path ++ [0]) (d+1) t).bind fun b =>
      Supports.pure (mapPattern_instantiateBVar s a b)
  | .collection k xs tail => by
    simp only [mapPattern,mapPatternList_eq_map,Frame.finish,List.length_map]
    refine (Frames.finished m role bs path d 0 xs).bind fun fields => ?_
    refine (m.finishRest role bs _ d k tail).bind fun extra => Supports.pure ?_
    simp only [mapPattern,mapPatternList_eq_map,List.map_append]
termination_by structural p => p

theorem Frames.finished (m : Frames s f g) (role : Reserved s) (bs : Bindings)
    (path : List Nat) (d i : Nat) : ∀ xs : List Pattern,
      Supports (List.map (mapPattern s)) (f.finished bs path d i xs)
        (g.finished (mapBindings s bs) path d i (xs.map (mapPattern s)))
  | [] => Supports.pure rfl
  | x :: xs => (Frames.finish m role bs _ _ x).cons (Frames.finished m role bs _ _ _ xs)
termination_by structural xs => xs
end

variable (s) {u v : Pattern} (same : CaptureAlike v u)

include same in
theorem moveRest (bs d k tail) :
    Supports (suffix s) (restSpliceMoved? u bs d k tail)
      (restSpliceMoved? v (mapBindings s bs) d k tail) := by
  cases tail with
  | none => exact Supports.pure rfl
  | some x =>
    simp only [restSpliceMoved?,find?_mapBindings,same x]
    cases bs.find? (·.1 == x) with
    | none => exact Supports.pure rfl
    | some a =>
      obtain ⟨_,p⟩ := a
      cases p <;> try exact Supports.pure rfl
      rename_i kind xs last
      cases last with
      | some => exact Supports.pure rfl
      | none =>
        simp only [Option.map_some,mapPattern,mapPatternList_eq_map]
        split
        · cases captureDepth x 0 u with
          | none => exact Supports.pure rfl
          | some e =>
            exact (Supports.list (f := mapPattern s) (g := mapPattern s)
                (u := moveBVars e d) (v := moveBVars e d) (fun _ _ => move s) xs).map fun _ => rfl
        · exact Supports.pure rfl

mutual
theorem applyMoved (same : CaptureAlike v u) (bs : Bindings) (d : Nat) : ∀ p,
    Supports (mapPattern s) (applyBindingsMoved? u bs d p)
      (applyBindingsMoved? v (mapBindings s bs) d (mapPattern s p))
  | .fvar x => by
    simp only [mapPattern,applyBindingsMoved?,find?_mapBindings,same x]
    cases bs.find? (·.1 == x) with
    | none => exact Supports.pure rfl
    | some a =>
      cases captureDepth x 0 u with
      | none => exact Supports.pure rfl
      | some e => exact fun _ => move s
  | .bvar _ => Supports.pure rfl
  | .apply op args => by
    simp only [mapPattern,mapPatternList_eq_map,applyBindingsMoved?]
    exact (applyMovedList same bs d args).map fun _ =>
      by simp only [mapPattern,mapPatternList_eq_map]
  | .lambda _ t => (applyMoved same bs _ t).map fun _ => rfl
  | .multiLambda _ _ t => (applyMoved same bs _ t).map fun _ => rfl
  | .subst t w =>
    (applyMoved same bs d w).bind fun a =>
      (applyMoved same bs (d+1) t).map fun b => (mapPattern_instantiateBVar s a b).symm
  | .collection k xs tail => by
    simp only [mapPattern,mapPatternList_eq_map,applyBindingsMoved?]
    refine (applyMovedList same bs d xs).bind fun fields => ?_
    refine (moveRest s same bs d k tail).map fun extra => ?_
    simp only [mapPattern,suffix,mapPatternList_eq_map,List.map_append]
termination_by structural p => p

theorem applyMovedList (same : CaptureAlike v u) (bs : Bindings) (d : Nat) : ∀ xs,
    Supports (List.map (mapPattern s)) (applyBindingsMovedList? u bs d xs)
      (applyBindingsMovedList? v (mapBindings s bs) d (xs.map (mapPattern s)))
  | [] => Supports.pure rfl
  | x :: xs => (applyMoved same bs d x).bind fun _ => (applyMovedList same bs d xs).map fun _ => rfl
termination_by structural xs => xs
end

#print axioms Frames.instantiate
#print axioms Frames.finish
#print axioms applyMoved

end Mettapedia.GSLT.LanguageDef.SchematicTransport
