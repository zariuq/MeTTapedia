module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedTypedSchedules

/-!
# Emitting and composing the selected proof occurrences

Transport is a partial action on the actual emitted events. In
particular the block of a typed application displays the exact
visit events, and composing two typed transports yields the same
path as the composite schedule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Schedule

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap)
open Mettapedia.GSLT.Core.InteractionComposition (EventPath)
open CertifiedStages (ModuleAt Request)
open Structural (Event)
open ContextualReduction (segment)
open EvaluationScopedValues (scope)
open Native.Typed (rootOf)
open Route (display observation)

variable {v : View} {r t : Schedule} {A B C : Stage} {a : Call}
    {f g : LanguageDefSymbolMap} {p : A.Visit} {qs : List B.Visit} {zs : List (List C.Visit)}

def block (h : Related v r A B a) : Block B (r.term a.start) (r.term a.finish) :=
  ⟨gather B _ h.fits.2 h.sound.2,by
    erw [(gathered (A := B) h.fits.2 h.sound.2).2]
    exact List.length_pos_iff.mpr h.fits.1⟩

theorem events (h : Related v r A B a) :
    display (block h).val = (r.steps a).map Call.event ∧
    (block h).val.pathLength _ = r.phases.length := by
  obtain ⟨terms,count⟩ := gathered (A := B) h.fits.2 h.sound.2
  exact ⟨terms,count.trans (List.length_map ..)⟩

def emit (v : View) (r : Schedule) (A B : Stage) (a : Call) :
    Option (Block B (r.term a.start) (r.term a.finish)) :=
  if hit : accepts v r A.provider A.definition B.provider B.definition a then
    some (block (A := A) (B := B) (accepts_iff.mp hit))
  else none

def action (v : View) (r : Schedule) (A B : Stage) : Action A B r.term :=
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

theorem emitted {s t : ModuleGrammar.Files String} {i j : Request}
    (X : ModuleAt s i) (Y : ModuleAt t j) (c : Call) (env next : RelationEnv)
    (ok : accepts v r env X.definition next Y.definition c)
    (u w : Nat → Bool) (m n : ScopedContexts.Reading) (src dst : Control.FrameSet) :
    segment m u src (X.result env).program (observation c) (scope c.start) (scope c.finish) ∧
    r.steps c ≠ [] ∧
    ContextualReduction.Trace (segment n w dst (Y.result next).program)
      ((r.steps c).map observation) (scope (r.term c.start)) (scope (r.term c.finish)) :=
  let sent := accepts_iff.mp ok
  And.intro (Route.commit X env u m src sent.sound.1)
    ⟨sent.fits.1,Route.trace Y next w n dst sent.fits.2 sent.sound.2⟩

namespace Carried

theorem events (h : Carried v r f p qs) :
    display (block h.2.1).val = qs.map Stage.Visit.event := by
  rw [(Schedule.events h.2.1).1,← h.2.2.calls,List.map_map]
  rfl

theorem step (h : Carried v r f p qs) (ok : Event.program A p.event) :
    Action.walk (action v r A B) ((rootOf p).block A ok).val = some (block h.2.1).val := by
  have hit := accepts_iff.mpr h.2.1
  simp only [Call.block,single]
  erw [Action.walk.eq_2]
  simp only [action,Call.event,root,↓reduceIte,emit,Action.walk,Option.map_some]
  erw [dite_eq_left hit,Option.bind_some,EventPath.append_nil]
  rfl

theorem walk {cs : List Call} {x y : State B} (connected : follow x cs = some y)
    (ok : ∀ c ∈ cs, c.valid B.provider B.definition)
    (same : qs.map rootOf = cs) (next : List.Forall₂ (Carried v t g) qs zs) :
    ∃ path, Action.walk (action v t B C) (gather B cs connected ok) = some path ∧
      display path = zs.flatten.map Stage.Visit.event := by
  induction next generalizing x cs with
  | nil =>
    subst cs
    cases Option.some.inj connected
    exact ⟨_,rfl,rfl⟩
  | @cons q us qs zs h more ih =>
    rw [List.map_cons] at same
    subst cs
    obtain ⟨rfl,tail⟩ := cons_boundary connected
    obtain ⟨path,walk,seen⟩ := ih tail (fun d hd => ok d (List.mem_cons_of_mem _ hd)) rfl
    refine ⟨(block h.2.1).val.append _ path,?_,?_⟩
    · erw [gather,Action.walk.eq_2]
      simp only [action,Call.event,root,↓reduceIte,emit]
      erw [dite_eq_left (accepts_iff.mpr h.2.1),Option.bind_some,walk,Option.map_some]
      rfl
    · erw [Route.display_append,seen,h.events,List.flatten_cons,List.map_append]

theorem routed (h : Carried v r f p qs) (next : List.Forall₂ (Carried v t g) qs zs)
    (ok : Event.program A p.event) :
    Action.walk (Action.compose (action v r A B) (action v t B C)) ((rootOf p).block A ok).val =
      Action.walk (action v (r.comp t) A C) ((rootOf p).block A ok).val := by
  have all := h.compose next
  obtain ⟨path,hit,seen⟩ := walk h.2.1.fits.2 h.2.1.sound.2 h.2.2.calls next
  erw [Action.walk_comp,h.step ok,Option.bind_some,all.step ok]
  have result : path = (block all.2.1).val :=
    Route.display_injective _ _ (seen.trans all.events.symm)
  exact hit.trans (congrArg some result)

end Carried

#print axioms emitted
#print axioms action_iff
#print axioms Carried.events
#print axioms Carried.routed

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Schedule
