module

public import Mettapedia.GSLT.Compilation.Correctness.FrameProjection

/-!
# Application and inversion across a projected frame

A call reads each argument at its binding position. Its answer either
checks a value already there or abstracts the new value over that
position's spine. Both actions commute with binder projection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderProjection

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Pattern (eraseBinderMetadata)
open MatchProjection (project)
open ScopedRuleMatching (erase_instantiateBVar)

def passage : Passage → Passage
  | .apply ds d xs e ys k => .apply ds d (xs.map eraseBinderMetadata) e (ys.map eraseBinderMetadata) k
  | other => other

theorem act (p : Passage) (t : Pattern) :
    (passage p).act t.eraseBinderMetadata = (p.act t).map eraseBinderMetadata := by
  cases p with
  | move => exact move ..
  | apply =>
    simp only [passage,Passage.act,reach,recover,Option.bind_eq_bind,Option.bind_map,
      Option.map_bind,Function.comp_def,instantiate]
    rfl
  | _ => rfl

theorem extra (d : Nat) (xs : List Pattern) :
    extraScope d (xs.map eraseBinderMetadata) = extraScope d xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    unfold extraScope at *
    rw [List.map_cons,List.foldr_cons,List.foldr_cons,reach,ih]

theorem supply (p : Passage) (xs : List Pattern) :
    (passage p).supply (xs.map eraseBinderMetadata) = passage (p.supply xs) := by
  cases p with
  | apply => simp only [passage,Passage.supply,extra]
  | _ => cases xs <;> rfl

theorem bindingAt (a : Address) (x : String) (d : Nat) :
    (address a).binding? x d =
      (a.binding? x d).map (fun p => (p.1,p.2.1,p.2.2.map eraseBinderMetadata)) := by
  have dep : dependencies? (spec a.spec) x = dependencies? a.spec x := rfl
  simp only [Address.binding?,address,dep,binding,Option.bind_eq_bind,Option.map_bind,
    Option.bind_map,Function.comp_def]
  congr 1
  funext ds
  cases a.place with
  | occurrence => cases DeclaredInstantiation.bindingArguments? a.rule a.spec d x <;> rfl
  | parameters => simp [CaptureBindingSpec.captureSpine,List.map_map,Function.comp_def,eraseBinderMetadata]

theorem use (f : Frame) (port : Nat) (receive : Bool) (x : String) (path : List Nat) (d : Nat) :
    atUse (frame f).sites (frame f).address port receive x path d =
      passage (atUse f.sites f.address port receive x path d) := by
  simp only [atUse,frame,capture]
  have implicitUse : (if receive then Passage.move d ((captureDepth x 0 f.sites).getD 0)
      else match captureDepth x 0 f.sites with | some e => Passage.move e d | none => .keep) =
      passage (if receive then Passage.move d ((captureDepth x 0 f.sites).getD 0)
      else match captureDepth x 0 f.sites with | some e => Passage.move e d | none => .keep) := by
    cases receive <;> cases captureDepth x 0 f.sites <;> rfl
  cases f.address with
  | none => exact implicitUse
  | some a =>
    simp only [Option.map_some,bindingAt,show (address a).locals = a.locals from rfl,
      show (address a).spec = spec a.spec from rfl,hasUse,
      show dependencies? (spec a.spec) x = dependencies? a.spec x from rfl,
      show (address a).rule = rule a.rule from rfl,arguments,
      show (address a).index = a.index from rfl,show (address a).nested = a.nested from rfl]
    split
    · exact implicitUse
    · cases a.binding? x ((captureDepth x 0 f.sites).getD 0) <;>
        cases arguments? a.rule a.spec x (.premise a.index a.nested port) path <;> cases receive <;> rfl

theorem parameter (f : Frame) (x : String) (d : Nat) :
    (frame f).parameter x d = passage (f.parameter x d) := by
  simp only [Frame.parameter,frame,capture]
  cases f.address with
  | none => cases captureDepth x 0 f.sites <;> rfl
  | some a =>
    simp only [Option.map_some,bindingAt,show (address a).locals = a.locals from rfl]
    split
    · cases captureDepth x 0 f.sites <;> rfl
    · cases a.binding? x ((captureDepth x 0 f.sites).getD 0) <;> first | rfl | cases captureDepth x 0 f.sites <;> rfl

theorem call (f : Frame) (bs : Bindings) (d : Nat) (x : String) (args : List Pattern) :
    (frame f).call (project bs) d x (args.map eraseBinderMetadata) =
      (f.call bs d x args).map eraseBinderMetadata := by
  simp only [Frame.call,look,Option.bind_eq_bind,Option.bind_map,Option.map_bind,
    Function.comp_def,parameter,supply,act]

theorem splice (f : Frame) (bs : Bindings) (d : Nat) (k : CollType) (tail : Option String) :
    (frame f).splice (project bs) d k tail = (f.splice bs d k tail).map (List.map eraseBinderMetadata) := by
  cases tail with
  | none => rfl
  | some x =>
    have h := call f bs d x []
    rw [List.map_nil] at h
    simp only [Frame.splice,h]
    cases f.call bs d x [] with
    | none => rfl
    | some t =>
      cases t <;> simp only [Option.bind_eq_bind,Option.map_some,Option.bind_some,eraseBinderMetadata,
        Pattern.eraseBinderMetadataList_eq_map] <;> try rfl
      rename_i rest
      cases rest <;> try rfl
      dsimp only
      split <;> rfl

mutual
theorem argument (f : Frame) (bs : Bindings) (d : Nat) : ∀ t : Pattern,
    (frame f).expression (project bs) d t.eraseBinderMetadata =
      (f.expression bs d t).map eraseBinderMetadata
  | .fvar x => by
    simpa only [Frame.expression,eraseBinderMetadata,List.map_nil] using call f bs d x []
  | .bvar i => rfl
  | .apply op args => by
    have usual := argumentList f bs d args
    cases args with
    | nil => rfl
    | cons t ts =>
      have tail := argumentList f bs d ts
      rw [List.map_cons] at usual
      cases t <;> simp only [Frame.expression,eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,
        List.map_cons,Option.map_map,Function.comp_def] at usual ⊢
      all_goals try exact (congrArg (Option.map (Pattern.apply op)) usual).trans (by
        simp only [Option.map_map,Function.comp_def])
      split
      · simp only [tail,Option.bind_eq_bind,Option.map_bind,Option.bind_map,Function.comp_def,call]
      · simp only [usual,Option.map_map,Function.comp_def,eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map]
  | .lambda _ t | .multiLambda _ _ t => by
    simp only [Frame.expression,argument _ _ _ t,Option.map_map,Function.comp_def,eraseBinderMetadata]
  | .subst b v => by
    simp only [eraseBinderMetadata,Frame.expression,argument _ _ _ b,argument _ _ _ v,Option.bind_eq_bind,
      Option.bind_map,Option.map_bind,Function.comp_def,Option.pure_def,Option.map_some,erase_instantiateBVar]
  | .collection k xs rest => by
    simp only [eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,Frame.expression,
      argumentList f bs d xs,splice,Option.bind_eq_bind,Option.bind_map,
      Option.map_bind,Function.comp_def,Option.pure_def,Option.map_some,List.map_append]
termination_by structural t => t

theorem argumentList (f : Frame) (bs : Bindings) (d : Nat) : ∀ ts,
    (frame f).expressions (project bs) d (ts.map eraseBinderMetadata) =
      (f.expressions bs d ts).map (List.map eraseBinderMetadata)
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons,Frame.expressions,argument _ _ _ t,argumentList _ _ _ ts,Option.bind_eq_bind,
      Option.bind_map,Option.map_bind,Function.comp_def,Option.pure_def,Option.map_some]
termination_by structural ts => ts
end

theorem resolveUse (f : Frame) (bs : Bindings) (op : Passage) :
    (frame f).resolveUse (project bs) (passage op) = passage (f.resolveUse bs op) := by
  cases op with
  | apply ds d xs e ys k =>
    rw [passage,Frame.resolveUse,Frame.resolveUse,argumentList]
    cases f.expressions bs e ys <;> simp only [Option.map_some,Option.map_none,extra,passage]
  | _ => rfl

theorem sent (f : Frame) (bs : Bindings) (i : Nat) (x : String) (p : List Nat) (d : Nat) :
    (frame f).sending (project bs) i x p d = passage (f.sending bs i x p d) := by
  simp only [Frame.sending,Frame.forward,use,resolveUse]

theorem back (f : Frame) (i : Nat) :
    Reads (fun x p d => (f.backward i x p d).act)
      (fun x p d => ((frame f).backward i x p d).act) := by
  intro x p d t
  simp only [Frame.backward,use,act]

theorem agrees (t u : Pattern) :
    Frame.agrees t.eraseBinderMetadata u.eraseBinderMetadata = Frame.agrees t u := by
  simp only [Frame.agrees,Pattern.eraseBinderMetadata_idempotent]

theorem compare (f : Frame) (bs : Bindings) (port : Nat) :
    Reads (f.compareAt bs port) ((frame f).compareAt (project bs) port) := by
  intro x p d v
  simp only [Frame.compareAt,look]
  cases bs.lookup x with
  | none => exact back f port x p d v
  | some val =>
    simp only [Option.map_some,sent,act,Option.bind_eq_bind,Option.map_bind,
      Option.bind_map,Function.comp_def,agrees]
    congr 1
    funext u
    split <;> rfl

#print axioms compare

end Mettapedia.GSLT.Compilation.Correctness.BinderProjection
