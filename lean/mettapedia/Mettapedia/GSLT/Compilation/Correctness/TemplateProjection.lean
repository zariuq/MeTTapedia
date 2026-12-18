module

public import Mettapedia.GSLT.Compilation.Correctness.PassageProjection
public import Mettapedia.GSLT.Compilation.Correctness.ScopedPatterns

/-!
# Projection of produced terms

The same fold assembles a requested term, a result using the final
assignment and a result with statically supplied arguments. Their
occurrence annotations need not agree literally. It suffices that
each occurrence, including a collection remainder, has the same
projected action.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderProjection

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Pattern (eraseBinderMetadata)
open MatchProjection (project entry find)
open ScopedPatterns (Template Annotate Writer build buildList lowerAt useBindings
  Port Capture moved useValues Application application)
open ScopedRuleMatching (erase_instantiateBVar)

variable {α β : Type}

def pieces (p : List Pattern × Option String) := (p.1.map eraseBinderMetadata,p.2)

structure Writes (s : Annotate α) (w : Writer α) (t : Annotate β) (v : Writer β) : Prop where
  value : ∀ x path d, v.value (t x path d) = (w.value (s x path d)).map eraseBinderMetadata
  rest : ∀ x path d k, v.rest k (t x path d) = (w.rest k (s x path d)).map pieces

variable {s : Annotate α} {w : Writer α} {t : Annotate β} {v : Writer β}

theorem Writes.suffix (h : Writes s w t v) (path : List Nat) (d : Nat) (k : CollType)
    (tail : Option String) :
    v.suffix k (tail.map fun x => t x path d) =
      (w.suffix k (tail.map fun x => s x path d)).map pieces := by
  cases tail with
  | none => rfl
  | some x => exact h.rest ..

mutual
theorem Writes.form (h : Writes s w t v) (path : List Nat) (d : Nat) :
    ∀ p : Pattern, build v (lowerAt t path d p.eraseBinderMetadata) =
       (build w (lowerAt s path d p)).map eraseBinderMetadata
  | .fvar x => h.value x path d
  | .bvar _ => rfl
  | .apply op args => by
    simp only [eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,lowerAt,build,
      h.forms _ _ _ args,Option.map_map,Function.comp_def]
  | .lambda _ p | .multiLambda _ _ p => by
    simp only [eraseBinderMetadata,lowerAt,build,h.form _ _ p,Option.map_map,Function.comp_def]
  | .subst p q => by
    simp only [eraseBinderMetadata,lowerAt,build,h.form _ _ p,h.form _ _ q,Option.bind_eq_bind,Option.bind_map,
      Option.map_bind,Function.comp_def,Option.pure_def,Option.map_some,erase_instantiateBVar]
  | .collection k ts rest => by
    simp only [eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,List.length_map,lowerAt,build,
      h.forms _ _ _ ts,h.suffix,Option.bind_eq_bind,Option.bind_map,Option.map_bind,
      Function.comp_def,Option.pure_def,Option.map_some,pieces,List.map_append]
termination_by structural p => p

theorem Writes.forms (h : Writes s w t v) (path : List Nat) (d i : Nat) :
    ∀ ps, buildList v (ScopedPatterns.lowerList t path d i (ps.map eraseBinderMetadata)) =
      (buildList w (ScopedPatterns.lowerList s path d i ps)).map (List.map eraseBinderMetadata)
  | [] => rfl
  | p :: ps => by
    simp only [List.map_cons,ScopedPatterns.lowerList,buildList,h.form _ _ p,h.forms _ _ _ ps,
      Option.bind_map,Option.map_bind,Function.comp_def,Option.map_map]
termination_by structural ps => ps
end

theorem elements {op op' : Capture}
    (h : ∀ v, op'.read (eraseBinderMetadata v) = (op.read v).map eraseBinderMetadata)
    (ts : List Pattern) :
    (ts.map eraseBinderMetadata).mapM op'.read = (ts.mapM op.read).map (List.map eraseBinderMetadata) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons,List.mapM_cons,List.mapM_cons,ih,h]
    simp only [Option.bind_eq_bind,Option.bind_map,Option.map_bind,
      Function.comp_def,Option.pure_def,Option.map_some,List.map_cons]

theorem stored {op op' : Capture}
    (h : ∀ v, op'.read (eraseBinderMetadata v) = (op.read v).map eraseBinderMetadata)
    (bs : Bindings) (x : String) :
    (useBindings (project bs)).value ⟨x,op'⟩ =
      ((useBindings bs).value ⟨x,op⟩).map eraseBinderMetadata ∧
    ∀ k, (useBindings (project bs)).rest k ⟨x,op'⟩ =
      ((useBindings bs).rest k ⟨x,op⟩).map pieces := by
  simp only [useBindings,find]
  cases bs.find? (·.1 == x) with
  | none => exact ⟨rfl,fun _ => rfl⟩
  | some p =>
    obtain ⟨_,v⟩ := p
    refine ⟨h v,fun k => ?_⟩
    cases v <;> simp only [Option.map_some,entry,eraseBinderMetadata,
      Pattern.eraseBinderMetadataList_eq_map] <;> try rfl
    rename_i xs rest
    cases rest <;> try rfl
    dsimp only
    split
    · simp only [elements h xs,Option.map_map,Function.comp_def,pieces]
    · rfl

theorem writesMoved (u : Pattern) (bs : Bindings) :
    Writes (moved u) (useBindings bs) (moved u.eraseBinderMetadata) (useBindings (project bs)) := by
  have read (x : String) (path : List Nat) (d : Nat) (v : Pattern) :
      (moved u.eraseBinderMetadata x path d).action.read v.eraseBinderMetadata =
        ((moved u x path d).action.read v).map eraseBinderMetadata := by
    simp only [moved,capture]
    cases captureDepth x 0 u with
    | none => rfl
    | some => rw [ScopedPatterns.displacement_act,move]
  exact ⟨fun x path d => (stored (read x path d) bs x).1,
    fun x path d => (stored (read x path d) bs x).2⟩

theorem writesFrame (f : Frame) (port : Nat) (bs : Bindings) :
    Writes (ScopedPatterns.sendAt f port) (ScopedPatterns.supply bs)
      (ScopedPatterns.sendAt (frame f) port) (ScopedPatterns.supply (project bs)) := by
  have read (x : String) (path : List Nat) (d : Nat) (v : Pattern) :
      ((ScopedPatterns.sendAt (frame f) port x path d).2.ready (project bs)).read v.eraseBinderMetadata =
        (((ScopedPatterns.sendAt f port x path d).2.ready bs).read v).map eraseBinderMetadata := by
    simp only [ScopedPatterns.sendAt,ScopedPatterns.ready_exact,ScopedPatterns.action_exact,
      Frame.forward,use,resolveUse,act]
  exact ⟨fun x path d => (stored (read x path d) bs x).1,
    fun x path d => (stored (read x path d) bs x).2⟩

theorem writesResult {u : α → Option Pattern} {u' : β → Option Pattern}
    (a : Annotate α) (b : Annotate β)
    (read : ∀ x path d, u' (b x path d) = (u (a x path d)).map eraseBinderMetadata) :
    Writes a (useValues u) b (useValues u') := by
  refine ⟨read,?_⟩
  intro x path d k
  simp only [useValues,read]
  cases u (a x path d) with
  | none => rfl
  | some z =>
    cases z <;> simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,eraseBinderMetadata,
      Pattern.eraseBinderMetadataList_eq_map] <;> try rfl
    rename_i rest
    cases rest <;> try rfl
    dsimp only
    split <;> rfl

theorem production (f : Frame) (x : String) (path : List Nat) (d : Nat) :
    (frame f).production x path d = passage (f.production x path d) := by
  unfold Frame.production
  simp only [frame,capture]
  cases e : f.address with
  | none => rfl
  | some a =>
    simp only [Option.map_some,bindingAt,show (address a).spec = spec a.spec from rfl,
      show (address a).rule = rule a.rule from rfl,arguments,BinderProjection.implicit]
    split
    · simpa only [frame,e,Option.map_some] using parameter f x d
    · cases a.binding? x ((captureDepth x 0 f.sites).getD 0) <;>
        cases arguments? a.rule a.spec x .right path <;> rfl

theorem writesConclusion (f : Frame) (bs : Bindings) :
    Writes (ScopedPatterns.produceAt f) (useValues (ScopedPatterns.readFinal bs))
      (ScopedPatterns.produceAt (frame f)) (useValues (ScopedPatterns.readFinal (project bs))) := by
  apply writesResult
  intro x p d
  simp only [ScopedPatterns.readFinal_exact,Frame.conclusion,look,Option.bind_eq_bind,
    Option.map_bind,Option.bind_map,Function.comp_def,production,resolveUse,act]

theorem request (f : Frame) (bs : Bindings) (d : Nat) (p : Pattern) :
    Inputs.schematic.send (frame f) (project bs) d p.eraseBinderMetadata =
      (Inputs.schematic.send f bs d p).map eraseBinderMetadata := by
  unfold Inputs.send
  simp only [frame]
  cases e : f.address with
  | none =>
    rw [← ScopedPatterns.build_moved _ _ [] d,← ScopedPatterns.build_moved _ bs [] d]
    exact (writesMoved _ bs).form [] d p
  | some a =>
    have read := (writesFrame f 0 bs).form [] d p
    rw [ScopedPatterns.build_at,ScopedPatterns.build_at,frame,e] at read
    exact read

#print axioms request

end Mettapedia.GSLT.Compilation.Correctness.BinderProjection
