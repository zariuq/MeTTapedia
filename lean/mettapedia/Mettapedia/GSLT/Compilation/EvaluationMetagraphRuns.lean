module

public import Mettapedia.GSLT.Compilation.SharedPortEvaluation
public import Mettapedia.GSLT.Compilation.EvaluationPreparedMust
public import Mettapedia.GSLT.Compilation.EvaluationSortedQueries
public import Mettapedia.GSLT.Compilation.EvaluationBindingQueries

/-! # The public evaluator and a root of a persistent metagraph

Every permitted evaluation at a live root has a physical path-copy
realization. Every resulting root value reads back to a source term.
Independent firings at other roots can be freely interleaved when only
finite reach of the selected value is observed. Universal progress is
compared at the scheduler that selects this root. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PositionedEvaluation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Control.AuthoredEvaluation
open EvaluationMetagraphValues (tree tree_injective)
open InevitableObservation (Inevitable)
variable {O : Type} [DecidableEq O] (m : Machine) (env : RelationEnv)
def rootStep (o : O) (w v : World O) : Prop :=
  ∃ path, physical m.spec.declaration (Root env m.language m.spec) w o path v
def worldStep (w v : World O) : Prop := ∃ o, rootStep m env o w v
def atRoot (o : O) (P : Pattern → Prop) (w : World O) := ∃ s, w.sees o = some (tree s) ∧ P s

theorem realize {o : O} {w : World O} {s v : Pattern} (read : w.sees o = some (tree s))
    (step : SourceStep env m.language m.spec s v) :
    ∃ out, rootStep m env o w out ∧ out.sees o = some (tree v) := by
  obtain ⟨p,out,took,view⟩ := (authored_step_iff env m.language m.spec m.admitted.strategy.wellFormed w o s v read).mp step
  exact ⟨out,⟨p,took⟩,view⟩

theorem read_step {o : O} {w out : World O} {s : Pattern} (read : w.sees o = some (tree s))
    (move : rootStep m env o w out) :
    ∃ v, SourceStep env m.language m.spec s v ∧ out.sees o = some (tree v) := by
  obtain ⟨p,src,r,u,source,licensed,focus,ready,fire,change⟩ := move
  have eq := tree_injective (Option.some.inj (source.symm.trans read))
  subst src
  obtain ⟨old,dest,atOld,edit,_,views⟩ := reflect_edit change
  obtain rfl := Option.some.inj (atOld.symm.trans read)
  obtain ⟨v,atPath,rfl⟩ := (position_exact m.spec.declaration (Root env m.language m.spec) s p dest).mp
    ⟨licensed,tree r,tree u,focus,⟨r,u,rfl,rfl,ready,fire⟩,edit⟩
  exact ⟨v,(erase_path m.spec.declaration m.admitted.strategy.wellFormed _ _ _).mp ⟨p,atPath⟩,by simpa using views o⟩

theorem world_readback {o : O} {w out : World O} {s : Pattern} (read : w.sees o = some (tree s))
    (trace : Relation.ReflTransGen (worldStep m env) w out) :
    ∃ v, Relation.ReflTransGen (SourceStep env m.language m.spec) s v ∧ out.sees o = some (tree v) := by
  induction trace with
  | refl => exact ⟨s,.refl,read⟩
  | tail _ change ih =>
    obtain ⟨u,walk,here⟩ := ih
    obtain ⟨q,move⟩ := change
    by_cases same : q = o
    · subst q
      obtain ⟨v,sourceStep,view⟩ := read_step m env here move
      exact ⟨v,walk.tail sourceStep,view⟩
    · obtain ⟨_,one⟩ := move
      exact ⟨u,walk,((other_roots m.spec.declaration one).2 o (Ne.symm same)).trans here⟩

theorem world_reach {o : O} {w : World O} {s v : Pattern} (read : w.sees o = some (tree s)) :
    (∃ out, Relation.ReflTransGen (worldStep m env) w out ∧ out.sees o = some (tree v)) ↔
      Relation.ReflTransGen (SourceStep env m.language m.spec) s v := by
  constructor
  · rintro ⟨out,walk,view⟩
    obtain ⟨u,reached,atEnd⟩ := world_readback m env read walk
    exact tree_injective (Option.some.inj (atEnd.symm.trans view)) ▸ reached
  · intro reached
    induction reached with
    | refl => exact ⟨w,.refl,read⟩
    | tail _ step ih =>
      obtain ⟨t,path,view⟩ := ih
      obtain ⟨out,move,last⟩ := realize m env view step
      exact ⟨out,path.tail ⟨o,move⟩,last⟩

theorem root_must {o : O} {w : World O} {s : Pattern} (read : w.sees o = some (tree s)) (P : Pattern → Prop) :
    Inevitable (rootStep m env o) (atRoot o P) w ↔ Inevitable (SourceStep env m.language m.spec) P s := by
  let rel := fun (x : World O) (y : Pattern) => x.sees o = some (tree y)
  have visible (x : World O) (y : Pattern) (h : rel x y) : atRoot o P x ↔ P y := by
    refine ⟨?_,fun p => ⟨y,h,p⟩⟩
    rintro ⟨z,get,p⟩
    exact tree_injective (Option.some.inj (get.symm.trans h)) ▸ p
  constructor
  · intro must
    exact Must.carry (rel := rel) (fun x y h => (visible x y h).mp)
      (fun _ _ h _ step => read_step m env h step) (fun _ _ h _ step => realize m env h step) must s read
  · intro must
    exact Must.carry (rel := fun y x => rel x y) (fun y x h => (visible x y h).mpr)
      (fun _ _ h _ step => realize m env h step) (fun _ _ h _ step => read_step m env h step) must w read

end Mettapedia.GSLT.Compilation.PositionedEvaluation
