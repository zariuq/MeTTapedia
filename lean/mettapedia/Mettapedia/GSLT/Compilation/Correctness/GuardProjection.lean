module

public import Mettapedia.GSLT.Compilation.Correctness.ReplyProjection

/-!
# Conditions that observe a binding class

A relation may act on a literal name. Reading the display of a binder
as that literal name would give a different language. For ordinary
relations it suffices to require equality of the projected answers
to requests differing only in their binder labels.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderProjection

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Pattern (eraseBinderMetadata)
open MatchProjection (project)
open Engine (RelationEnv builtinRelationTuples)
open Guard

theorem instanceAt (f : Frame) (port : Nat) (bs : Bindings) (path : List Nat) (d : Nat) (p : Pattern) :
    (frame f).instantiate port (project bs) path d p.eraseBinderMetadata =
      (f.instantiate port bs path d p).map eraseBinderMetadata := by
  rw [← ScopedPatterns.build_at,← ScopedPatterns.build_at]
  exact (writesFrame f port bs).form path d p

theorem offer (f : Frame) (a : Bindings) (i : Nat) :
    ∀ ps, (frame f).offer (project a) i (ps.map eraseBinderMetadata) =
      (f.offer a i ps).map (List.map eraseBinderMetadata)
  | [] => rfl
  | p :: ps => by
    simp only [Frame.offer,List.map_cons,show (frame f).depth = f.depth from rfl,instanceAt,
      offer f a _ ps,Option.bind_eq_bind,Option.bind_map,Option.map_bind,
      Function.comp_def,Option.pure_def,Option.map_some]

abbrev tuple := List.map eraseBinderMetadata

def Independent (env : RelationEnv) : Prop :=
  ∀ name ps, (env.tuples name (tuple ps)).map tuple = (env.tuples name ps).map tuple

theorem independent_empty : Independent RelationEnv.empty := fun _ _ => rfl

/-- All tables whose addresses do not depend on the input spelling,
including constant fact tables, satisfy the same condition. -/
theorem independent_table (facts : String → List (List Pattern)) :
    Independent ⟨fun n _ => facts n⟩ := fun _ _ => rfl

def service (env : RelationEnv) : RelationEnv :=
  ⟨fun n ps => (env.tuples n ps).map tuple⟩

theorem builtin (l k : LanguageDef.Source) (n : String) (ps : List Pattern) :
    builtinRelationTuples k n (tuple ps) = (builtinRelationTuples l n ps).map tuple := by
  by_cases e : n = "eq"
  · subst n
    match ps with
    | [] | [_] | [_,_] | _ :: _ :: _ :: _ => rfl
  · unfold builtinRelationTuples
    split <;> try contradiction
    split <;> try contradiction
    rfl

theorem provided {env : RelationEnv} (ok : Independent env)
    (l k : LanguageDef.Source) (f : Frame) (a : Bindings) (n : String) (ps : List Pattern) :
    Guard.provided (some (frame f)) (service env) k (project a) n (tuple ps) =
      (Guard.provided (some f) env l a n ps).map tuple := by
  simp only [Guard.provided,Guard.offer,tuple,offer]
  cases f.offer a 0 ps with
  | none => rfl
  | some xs =>
    simp only [Option.map_some,List.map_append,service]
    rw [builtin l k n xs,ok]

theorem query {env : RelationEnv} (ok : Independent env)
    (l k : LanguageDef.Source) (f : Frame) (a : Bindings) (n : String) (ps : List Pattern) :
    Guard.query (some (frame f)) (service env) k (project a) n (tuple ps) =
      (Guard.query (some f) env l a n ps).map project := by
  rw [Guard.query,Guard.query,provided ok l,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro ts _
  simp only [Function.comp_def,Guard.accept,tuple,fields,List.filterMap_map,List.map_filterMap]
  apply List.filterMap_congr
  intro b hit
  exact (Fits.fields f 0 ps ts hit).project_merge

theorem extend (a : Address) (slots : Support.Layout) (ps : List Support.Place) (n : Nat) :
    Support.extend (address a) slots ps n = address (Support.extend a slots ps n) := by
  simp only [Support.extend,address,spec,List.map_map,List.map_append,List.map_filterMap,
    Function.comp_def,Support.supplied,List.any_map,useAt]
  congr 3
  · apply List.map_congr_left
    intro o _
    split <;> simp only [List.map_map,Function.comp_def,eraseBinderMetadata_liftBVars]
  · apply List.filterMap_congr
    rintro ⟨x,path,d⟩ _
    dsimp only
    split <;> rename_i h <;> simp [h,useAt,Support.arguments,List.map_map,Function.comp_def,eraseBinderMetadata]

theorem prepare (f : Frame) (p : Pattern) :
    Support.prepare (frame f) p.eraseBinderMetadata =
      Prod.map id frame (Support.prepare f p) := by
  have cap (xs : List String) : Support.capture f.sites.eraseBinderMetadata xs = Support.capture f.sites xs :=
    Support.capture_congr (fun _ => capture ..) (fun _ => Iff.rfl)
  unfold Support.prepare
  simp only [names,frame,cap]
  cases ha : f.address with
  | none => simp only [Option.map_none,Prod.map,id,frame,ha]
  | some a =>
    simp only [Option.map_some,Support.positions,spines,extend,Prod.map,id]
    rfl

theorem subject (f : Frame) (bs : Bindings) (p : Pattern) :
    Guard.subject (some (frame f)) (project bs) p.eraseBinderMetadata =
      (Guard.subject (some f) bs p).map eraseBinderMetadata := by
  simp only [Guard.subject,prepare]
  obtain ⟨n,g⟩ := Support.prepare f p
  cases n with
  | zero => exact instanceAt g ..
  | succ k =>
    have read := instanceAt g 0 bs [] (g.depth + (k+1)) (Substitution.liftBVars 0 (k+1) p)
    rw [eraseBinderMetadata_liftBVars] at read
    simp only [Prod.map, id, Support.read,show (frame g).depth = g.depth from rfl,read,Option.map_map,
      Function.comp_def,eraseBinderMetadata]

theorem absent (t x : Pattern) : Guard.independent t.eraseBinderMetadata x.eraseBinderMetadata =
    Guard.independent t x := by
  cases x <;> simp [Guard.independent,eraseBinderMetadata,lower,Substitution.checkFreshness,Substitution.isFresh,free]

theorem fresh (c : FreshnessCondition) (bs : Bindings) (f : Frame) :
    Guard.fresh (some (frame f)) (project bs) {c with term := c.term.eraseBinderMetadata} =
      (Guard.fresh (some f) bs c).map project := by
  have read : Guard.nameAt (some (frame f)) (project bs) c.varName =
      (Guard.nameAt (some f) bs c.varName).map eraseBinderMetadata := by
    simp only [Guard.nameAt,look]
    cases bs.lookup c.varName <;> simp only [Option.map_none,Option.map_some,eraseBinderMetadata,
      frame,capture,move]
  simp only [Guard.fresh,subject,read]
  cases Guard.subject (some f) bs c.term <;> cases Guard.nameAt (some f) bs c.varName <;>
    simp only [Option.map_some,Option.map_none,List.map_nil,absent]
  split <;> rfl

#print axioms fresh
#print axioms query

end Mettapedia.GSLT.Compilation.Correctness.BinderProjection
