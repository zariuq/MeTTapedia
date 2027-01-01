module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedNativeBlocks

/-!
# Each phase and the complete generated program

A route works if and only if each phase works and the intermediate
states agree at every boundary of every recursive call. An accepted
route emits the ordered trace with the same rule and premise evidence
at each commitment. Every source and receiving observation reads the
program of its own certified installation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open CertifiedStages (ModuleAt Request)
open ContextualReduction (Observation segment)
open EvaluationScopedValues (scope)
open Engine (RelationEnv)

def localCalls (v : View) (E : RelationEnv) (L : LanguageDef.Source) (c : Call) :=
  (read v E L c).map calls

variable {E F : RelationEnv} {L K : LanguageDef.Source}
    {a : Call} {r : Route} {v : View} {ms : List Mark}

namespace Route

inductive Aligned (v : View) (r : Route) (E : RelationEnv) (L : LanguageDef.Source) : Call → Prop
  | node {c : Call} {cs : List Call} :
      r.Fits c → localCalls v E L c = some cs →
      (∀ d ∈ cs, Aligned v r E L d) → Aligned v r E L c

theorem Aligned.fits (h : Aligned v r E L a) : r.Fits a := by
  cases h with | node fit _ _ => exact fit

theorem Aligned.child (h : Aligned v r E L a) {cs : List Call}
    (seen : localCalls v E L a = some cs) {d : Call} (mem : d ∈ cs) : Aligned v r E L d := by
  cases h with
  | node _ hit children =>
    obtain rfl := Option.some.inj (hit.symm.trans seen)
    exact children d mem

theorem sends_iff :
    Sends v r E L F K a ↔ Aligned v r E L a ∧ ∀ f ∈ r.phases, Linked v f E L F K a := by
  constructor
  · intro h
    refine ⟨?_,fun _ part => h.phase part⟩
    induction h with
    | node seen moved fit _ ih =>
      exact .node fit (by rw [localCalls,seen];rfl) ih
  · rintro ⟨shape,images⟩
    induction shape with
    | @node c cs fits seen _ ih =>
      obtain ⟨ms,read,rfl⟩ := Option.map_eq_some_iff.mp seen
      refine .node read ?_ fits ?_
      · intro f part
        cases images f part with
        | rule hit moved _ =>
          obtain rfl := Option.some.inj (read.symm.trans hit)
          exact moved
      · intro d mem
        refine ih _ mem ?_
        intro f part
        cases images f part with
        | rule hit _ more =>
          obtain rfl := Option.some.inj (read.symm.trans hit)
          exact more d mem

/-- At each input one actual occurrence is fixed, including the
proof tree used at the root of the emitted reduction. -/
def observation (c : Call) : Observation :=
  ⟨[],fun x w y => x = c.start ∧ w = c.proof ∧ y = c.finish⟩

theorem commit {files : ModuleGrammar.Files String} {q : Request}
    (Y : ModuleAt files q) (env : RelationEnv) (order : Nat → Bool)
    (mode : ScopedContexts.Reading) (frames : Control.FrameSet)
    (ok : a.valid env Y.definition) :
    segment mode order frames (Y.result env).program (observation a) (scope a.start) (scope a.finish) := by
  apply (ContextualReduction.segment_iff env Y.definition mode order frames
    (observation a) a.start (scope a.finish)).mpr
  let refl := (equivalentSetoid env Y.definition).iseqv.refl
  refine ⟨_,⟨a.start,a.finish,refl _,.root ⟨a.proof,⟨rfl,rfl,rfl⟩,?_⟩,refl _⟩,rfl⟩
  cases mode with
  | presentation => exact ok
  | equational => exact stepValid_equational_of_presentation _ _ ok

theorem trace {files : ModuleGrammar.Files String} {q : Request}
    (Y : ModuleAt files q) (env : RelationEnv) (order : Nat → Bool)
    (mode : ScopedContexts.Reading) (frames : Control.FrameSet)
    {x y : Pattern} {cs : List Call} (connected : follow x cs = some y)
    (ok : ∀ c ∈ cs, c.valid env Y.definition) :
    ContextualReduction.Trace (segment mode order frames (Y.result env).program)
      (cs.map observation) (scope x) (scope y) := by
  induction cs generalizing x with
  | nil =>
    cases Option.some.inj connected
    exact .nil _
  | cons c cs ih =>
    obtain ⟨rfl,tail⟩ := cons_boundary connected
    exact .cons (commit Y env order mode frames (ok c List.mem_cons_self))
      (ih tail (fun d hd => ok d (List.mem_cons_of_mem _ hd)))

theorem emitted {s t : ModuleGrammar.Files String} {i j : Request}
    (X : ModuleAt s i) (Y : ModuleAt t j) (c : Call) (env next : RelationEnv)
    (ok : accepts v r env X.definition next Y.definition c)
    (u w : Nat → Bool) (m n : ScopedContexts.Reading) (src dst : Control.FrameSet) :
    segment m u src (X.result env).program (observation c) (scope c.start) (scope c.finish) ∧
    r.steps c ≠ [] ∧
    ContextualReduction.Trace (segment n w dst (Y.result next).program)
      ((r.steps c).map observation) (scope (r.term c.start)) (scope (r.term c.finish)) :=
  let sent := accepts_iff.mp ok
  And.intro (commit X env u m src sent.source)
    ⟨sent.fits.1,trace Y next w n dst sent.fits.2 sent.sound⟩

#print axioms sends_iff
#print axioms emitted

end Route
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native
