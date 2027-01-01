module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyComposition

/-!
# Emitting and composing the paths with copied premises

Receiving programs commit once per phase. Local copies duplicate the
formation visits, never the outer commitments. The composite program
retains the whole target event sequence even when independent
descendants of a copy cannot be merged into one child path.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Interpretation

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Mettapedia.GSLT.Core.InteractionComposition (EventPath)
open CertifiedStages (ModuleAt Request)
open Structural (Event)
open ContextualReduction (segment)
open EvaluationScopedValues (scope)
open Route (observation display)

variable {v : View} {r s : Interpretation} {A B C : Stage} {a : Call}
    {E F : RelationEnv} {L K : LanguageDef.Source}

abbrev Related (v : View) (r : Interpretation) (A B : Stage) :=
  Sends v r A.provider A.definition B.provider B.definition

theorem emitted {files : ModuleGrammar.Files String} {q : Request}
    (Y : ModuleAt files q) (env : RelationEnv) (order : Nat → Bool)
    (mode : ScopedContexts.Reading) (frames : Control.FrameSet)
    (ok : Sends v r A.provider A.definition env Y.definition a) :
    Event.program A a.event ∧ r.steps a ≠ [] ∧
    ContextualReduction.Trace (segment mode order frames (Y.result env).program)
      ((r.steps a).map observation) (scope (r.term a.start)) (scope (r.term a.finish)) :=
  ⟨root_program ok.1.source,ok.fits.1,
    Route.trace Y env order mode frames ok.fits.2 ok.sound⟩

def issue (fit : r.Fits a) (ok : ∀ c ∈ r.steps a, c.valid B.provider B.definition) :
    Block B (r.term a.start) (r.term a.finish) :=
  ⟨gather B _ fit.2 ok,by
    erw [(gathered (A := B) fit.2 ok).2]
    exact List.length_pos_iff.mpr fit.1⟩

theorem issued (fit : r.Fits a) (ok : ∀ c ∈ r.steps a, c.valid B.provider B.definition) :
    display (issue (B := B) fit ok).val = (r.steps a).map Call.event ∧
    (issue (B := B) fit ok).val.pathLength _ = r.phases.length := by
  obtain ⟨terms,count⟩ := gathered (A := B) fit.2 ok
  exact ⟨terms,count.trans (List.length_map ..)⟩

def block (h : Related v r A B a) := issue (B := B) h.fits h.sound

def composed (first : Related v r A B a)
    (next : ∀ c ∈ r.steps a, Related v s B C c) :=
  issue (B := C) (path first next).1 (path first next).2

theorem displayed (first : Related v r A B a)
    (next : ∀ c ∈ r.steps a, Related v s B C c) :
    display (composed first next).val = (r.steps a).flatMap (fun c => (s.steps c).map Call.event) := by
  rw [composed,(issued _ _).1,steps_comp,List.map_flatMap]

def emit (v : View) (r : Interpretation) (A B : Stage) (a : Call) :
    Option (Block B (r.term a.start) (r.term a.finish)) :=
  if hit : accepts v r A.provider A.definition B.provider B.definition a then
    some (block (A := A) (B := B) (accepts_iff.mp hit))
  else none

def action (v : View) (r : Interpretation) (A B : Stage) : Action A B r.term :=
  fun {x y} e _ =>
    let w := e.val.focus.proof
    letI := rootEq e.val x w y
    if e.val = root x w y then emit v r A B ⟨0,x,w,y⟩ else none

theorem action_iff {x y : State A} (e : Firing A) (h : Edge A x y e) :
    (action v r A B e h).isSome ↔
      e.val = root x e.val.focus.proof y ∧ Related v r A B ⟨0,x,e.val.focus.proof,y⟩ := by
  dsimp only [action,emit]
  split
  · rename_i eq
    rw [and_iff_right eq]
    split
    · rename_i h; exact ⟨fun _ => accepts_iff.mp h,fun _ => rfl⟩
    · rename_i h; exact ⟨fun no => by contradiction,fun yes => (h (accepts_iff.mpr yes)).elim⟩
  · rename_i ne; exact ⟨(fun h => nomatch h),fun h => (ne h.1).elim⟩

theorem step {x y : Pattern} {w : Witness} (h : Related v r A B ⟨0,x,w,y⟩)
    (ok : Event.program A (root x w y)) :
    Action.walk (action v r A B) ((Call.mk 0 x w y).block A ok).val = some (block h).val := by
  simp only [Call.block,single]
  erw [Action.walk.eq_2]
  simp only [action,Call.event,root,↓reduceIte,emit,Action.walk,Option.map_some]
  erw [dite_eq_left (accepts_iff.mpr h),Option.bind_some,EventPath.append_nil]

theorem walk {cs : List Call} {x y : State B} (connected : follow x cs = some y)
    (valid : ∀ c ∈ cs, c.valid B.provider B.definition)
    (depth : ∀ c ∈ cs, c.depth = 0)
    (next : ∀ c ∈ cs, Related v s B C c) :
    ∃ path, Action.walk (action v s B C) (gather B cs connected valid) = some path ∧
      display path = cs.flatMap (fun c => (s.steps c).map Call.event) := by
  induction cs generalizing x with
  | nil =>
    cases Option.some.inj connected
    exact ⟨_,rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨rfl,tail⟩ := cons_boundary connected
    obtain ⟨path,walk,seen⟩ := ih tail
      (fun _ m => valid _ (List.mem_cons_of_mem _ m))
      (fun _ m => depth _ (List.mem_cons_of_mem _ m))
      (fun _ m => next _ (List.mem_cons_of_mem _ m))
    have head := next c List.mem_cons_self
    have zero := depth c List.mem_cons_self
    obtain ⟨d,start,w,finish⟩ := c
    change d = 0 at zero
    subst d
    refine ⟨(block head).val.append _ path,?_,?_⟩
    · erw [gather,Action.walk.eq_2]
      simp only [action,Call.event,root,↓reduceIte,emit]
      erw [dite_eq_left (accepts_iff.mpr head),Option.bind_some,walk,Option.map_some]
    · erw [Route.display_append,seen,block,(issued _ _).1,List.flatMap_cons]

theorem routed {x y : Pattern} {w : Witness}
    (first : Related v r A B ⟨0,x,w,y⟩)
    (next : ∀ c ∈ r.steps ⟨0,x,w,y⟩, Related v s B C c)
    (ok : Event.program A (root x w y)) :
    Action.walk (Action.compose (action v r A B) (action v s B C))
      ((Call.mk 0 x w y).block A ok).val = some (composed first next).val := by
  have zero : ∀ c ∈ r.steps ⟨0,x,w,y⟩, c.depth = 0 := by
    intro c m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl
  obtain ⟨p,h,same⟩ := walk first.fits.2 first.sound zero next
  erw [Action.walk_comp,step first ok,Option.bind_some]
  have result : p = (composed first next).val :=
    Route.display_injective _ _ (same.trans (displayed first next).symm)
  exact h.trans (congrArg some result)

#print axioms emitted
#print axioms action_iff
#print axioms routed

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Interpretation
