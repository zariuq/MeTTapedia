module

public import Mettapedia.GSLT.Compilation.EvaluationStrictProfile

/-! # Nested physical continuations and semantic configurations

The continuation is the recursive encoding of the declaration's licensed
frame path. On a descent, the current argument is excluded from storage and
the parent continuation is stored last. Groundness of a plugged constructor
suffices to recover the child and all suspended operands separately.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control (Declaration TermView)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine)
open Mettapedia.Machines.Refocusing (Signature State Context Configuration Decision BranchingStrategy)
open RootExecution (Alphabet Ground alphabet)
open Administration

abbrev Sig (m : Machine) := m.spec.declaration.signature
abbrev Frames (m : Machine) (inner : (Sig m).Kind) := Context (Sig m) () inner

def stack (m : Machine) (n : Layout) (sort : String) : {i : (Sig m).Kind} → Frames m i → Pattern
  | _, .nil => .apply (n.halt sort) []
  | _, .cons tail f => packFrame n f.1.con f.1.index (f.1.before ++ f.1.after) (stack m n sort tail)

def FrameGood (a : Alphabet) (f : Declaration.Slot TermView.ofPattern) : Prop :=
  (f.con,f.before.length + 1 + f.after.length) ∈ a ∧ ∀ x ∈ f.before ++ f.after, Ground a x

def StackGood (m : Machine) (a : Alphabet) : {i : (Sig m).Kind} → Frames m i → Prop
  | _, .nil => True
  | _, .cons tail f => StackGood m a tail ∧ FrameGood a f.1

theorem plug_ground_iff (a : Alphabet) (f : Declaration.Slot TermView.ofPattern) (v : Pattern) :
    Ground a (f.plug v) ↔ Ground a v ∧ FrameGood a f := by
  change Ground a (.apply f.con (f.before ++ v :: f.after)) ↔ _
  have len : (f.before ++ v :: f.after).length = f.before.length + 1 + f.after.length := by
    simp only [List.length_append,List.length_cons]; omega
  constructor
  · intro tree
    have children := RootExecution.ground_children tree
    have head := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp tree).1
    refine ⟨children v (by simp),by simpa only [len] using head,?_⟩
    intro x h
    rcases List.mem_append.mp h with left | right
    · exact children _ (List.mem_append_left _ left)
    · exact children _ (List.mem_append_right _ (List.mem_cons_of_mem _ right))
  · rintro ⟨child,arity,siblings⟩
    apply RootExecution.ground_node
    · simpa only [len] using arity
    · intro x member
      rcases List.mem_append.mp member with left | right
      · exact siblings _ (List.mem_append_left _ left)
      · rcases List.mem_cons.mp right with rfl | later
        · exact child
        · exact siblings _ (List.mem_append_right _ later)

inductive Node (m : Machine)
  | scanning (state : State (Sig m) ())
  | ready {i : (Sig m).Kind} (context : Frames m i) (redex : (Sig m).Redex i)
  | done (value : (Sig m).Value ())

def Node.wire (m : Machine) (n : Layout) (sort : String) : Node m → Pattern
  | .scanning (.eval t ctx) => .apply (n.eval sort) [t,stack m n sort ctx]
  | .scanning (.ret v ctx) => .apply (n.ret sort) [v.1,stack m n sort ctx]
  | .ready ctx r => .apply (n.reduce sort) [r.1,stack m n sort ctx]
  | .done v => value n sort v.1

def Node.readback (m : Machine) : Node m → Pattern
  | .scanning s => s.readback
  | .ready ctx r => ctx.plug r.1
  | .done v => v.1

def Node.Good (m : Machine) (a : Alphabet) : Node m → Prop
  | .scanning (.eval t ctx) => StackGood m a ctx ∧ Ground a t
  | .scanning (.ret v ctx) => StackGood m a ctx ∧ Ground a v.1
  | .ready ctx r => StackGood m a ctx ∧ Ground a r.1
  | .done v => Ground a v.1

def initial (m : Machine) (t : Pattern) : Node m := .scanning (.eval t .nil)

def fromConfig (m : Machine) : Configuration (Sig m) Nat () → Option (Node m)
  | .search s => some (.scanning s)
  | .focus k r => some (.ready k r)
  | .attempt .. | .blocked .. => none

/-- This correspondence is a syntax map on existing refocusing states.
Rejected candidate attempts have no physical object move. -/
def dispatched (m : Machine) {i : (Sig m).Kind} (ctx : Frames m i) (d : Decision (Sig m) i) :=
  fromConfig m (Configuration.dispatch ctx d)

/-- An actual search, contraction or finalization. Search and contraction
use the strategy derived independently from the authored guest rules. -/
inductive Local (m : Machine) (env : RelationEnv) : Node m → Node m → Prop where
  | search {state : State (Sig m) ()} {next : Configuration (Sig m) Nat ()} {q : Node m}
      (tick : (m.strategy env).searchStep state = some next) (viewed : fromConfig m next = some q) :
      Local m env (.scanning state) q
  | contract {i : (Sig m).Kind} {ctx : Frames m i} {r : (Sig m).Redex i} {u : Pattern}
      (takes : u ∈ (m.strategy env).contract r) : Local m env (.ready ctx r) (.scanning (.eval u ctx))
  | halt (v : (Sig m).Value ()) : Local m env (.scanning (.ret v .nil)) (.done v)

/-- A decision admitted by the actual grammar reads as a semantic
configuration. Its reconstruction hands groundness to both the selected
child and the newly suspended frame. -/
theorem dispatch_wire {m : Machine} {n : Layout} {sort : String} {l : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source}
    {g : Mettapedia.OSLF.MeTTaIL.Syntax.GrammarRule} (checked : checksFor m n l g sort = true)
    (category : g.category = sort) {ctx : Frames m ()} (groundCtx : StackGood m (alphabet m.language sort) ctx)
    {d : Decision (Sig m) ()} (full : Ground (alphabet m.language sort) d.reconstruct)
    {w : Pattern} (actual : renderDecision n m.spec g (stack m n sort ctx) d = some w) :
    ∃ node, dispatched m ctx d = some node ∧ Node.wire m n sort node = w ∧ Node.Good m (alphabet m.language sort) node := by
  cases d with
  | value v =>
    exact ⟨.scanning (.ret v ctx),rfl,by simpa [renderDecision,category,Node.wire] using actual,groundCtx,full⟩
  | redex r =>
    exact ⟨.ready ctx r,rfl,by simpa [renderDecision,category,Node.wire] using actual,groundCtx,full⟩
  | blocked t => simp [renderDecision] at actual
  | @descend inner t f =>
    cases inner
    by_cases name : f.1.con = g.label
    · have pick := f.2.1
      change (m.spec.order f.1.con)[f.1.index]? = some f.1.before.length at pick
      rw [name] at pick
      have slot := (slot_spec (at_stage checked pick).1).2
      have well := (plug_ground_iff _ f.1 t).mp full
      refine ⟨.scanning (.eval t (ctx.cons f)),rfl,?_,⟨groundCtx,well.2⟩,well.1⟩
      simpa [renderDecision,name,pick,slot,guard,Except.toOption,Node.wire,stack] using actual
    · simp [renderDecision,name,guard] at actual

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution
