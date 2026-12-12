module

public import Mettapedia.GSLT.Compilation.EvaluationGuardedAuthoredFrames
public import Mettapedia.GSLT.Compilation.EvaluationGuardedRouteCoverage

import all Mettapedia.GSLT.Compilation.EvaluationGuardedAuthoredFrames
import all Mettapedia.GSLT.Compilation.EvaluationGuardedRouteCoverage
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
public import Mettapedia.GSLT.Compilation.EvaluationGuardedFrameTransitions
import all Mettapedia.GSLT.Compilation.EvaluationGuardedFrameCoverage
@[expose] public section

/-! # Field readiness along the authored continuation

A closed miss can return the unchanged parent only after the strategy's
value test is satisfied. Saved frames remember which visits have completed.
Filling a hole with a value preserves the previously settled positions,
including when a strategy visits the same position again.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames
open Mettapedia.OSLF.MeTTaIL Syntax
open EvaluationStructuralValues
open ConstructorEquality (Object)
open ConstructorEquality.Wire (signature)
open Control.LocalStrategy (Item Word Offer inspect)
open ClosedPremises.Reference.Frames (signature_decl)
open private names_unique from Mettapedia.GSLT.Compilation.EvaluationGuardedFrameCoverage

def Settled (p : Program) (mode : String) (indices : List Nat) (args : List Pattern) : Prop :=
  ∀ i ∈ indices, ∃ v, args[i]? = some v ∧ p.interface.accepts mode v = true

theorem Settled.fill {p : Program} {mode : String} {indices : List Nat} {args : List Pattern}
    (ready : Settled p mode indices args) {i : Nat} (inside : i < args.length)
    {v : Pattern} (accepts : p.interface.accepts mode v = true) :
    Settled p mode (indices ++ [i]) (args.set i v) := by
  intro j seen
  by_cases same : j = i
  · subst j
    exact ⟨v,List.getElem?_set_self inside,accepts⟩
  · obtain ⟨x,slot,good⟩ := ready j ((List.mem_append.mp seen).resolve_right (by simpa using same))
    exact ⟨x,by simpa [List.getElem?_set,same,Ne.symm same] using slot,good⟩

def Saved.Ready (p : Program) (mode : String) (f : Saved) : Prop :=
  ∃ g ∈ p.presentation.terms, g.label = f.head ∧ ∃ ports : List (Physical.Port g),
    readPorts p mode g = some ports ∧ ∀ v, p.interface.accepts mode v = true →
      Settled p mode (Physical.portIndices (ports.take (f.visit+1))) (f.left ++ v :: f.right)

def State.Ready (p : Program) (mode : String) : State → Prop
  | .eval _ _ k => ∀ f ∈ k, f.Ready p mode
  | .reduce _ (.apply head xs) _ k => (∀ f ∈ k, f.Ready p mode) ∧
    ∃ g ∈ p.presentation.terms, g.label = head ∧ ∃ ports : List (Physical.Port g),
      readPorts p mode g = some ports ∧ Settled p mode (Physical.portIndices ports) xs
  | .reduce .. => False
  | .ret _ v k => p.interface.accepts mode v = true ∧ ∀ f ∈ k, f.Ready p mode
  | .done_ v => p.interface.accepts mode v = true

private theorem saved_ready {p : Program} {mode : String} (source : LocalVisits p mode)
    {g : GrammarRule} (member : g ∈ p.presentation.terms) {xs : List Pattern}
    (typed : Object (signature p.presentation) g.category (.apply g.label xs))
    (plan : Plan p mode g.label) {j : Nat} {name : String} (visit : plan.visits[j]? = some name)
    {ports : List (Physical.Port g)} (read : readPorts p mode g = some ports)
    (before : Settled p mode (Physical.portIndices (ports.take j)) xs) (k : List Saved) :
    ∃ s, selected p plan j visit g.category xs k = .ok s ∧ s.saved.Ready p mode := by
  obtain ⟨slot,child,available,_,_⟩ := source.operand typed plan visit
  have picked := Option.attach_eq_some xs[slot.index.val]? ⟨child,available⟩
  simp only [selected,slot.read,bind,Except.bind,picked]
  obtain ⟨q,atVisit,atIndex,_⟩ := slot.visit_index member plan read visit
  refine ⟨_,rfl,⟨g,member,rfl,ports,read,?_⟩⟩
  intro v accepted
  have inside := (List.getElem?_eq_some_iff.mp available).1
  have ready := before.fill inside accepted
  have visitIn := (List.getElem?_eq_some_iff.mp atVisit).1
  have take := List.take_succ_eq_append_getElem visitIn
  have equals : ports[j]'visitIn = q := (List.getElem?_eq_some_iff.mp atVisit).2
  have patched : xs.set slot.index.val v = xs.take slot.index.val ++ v :: xs.drop (slot.index.val+1) := by
    conv_lhs => rw [←List.take_append_drop slot.index.val xs,List.drop_eq_getElem_cons inside]
    rw [List.set_append_right _ _ (by simp [Nat.min_eq_left inside.le])]
    simp only [List.length_take,Nat.min_eq_left inside.le,Nat.sub_self,List.set]
  change Settled p mode (Physical.portIndices (ports.take (j+1))) (xs.take slot.index.val ++ v :: xs.drop (slot.index.val+1))
  rw [←patched,take,equals,Physical.portIndices,List.map_append,List.map_singleton,atIndex]
  exact ready

private theorem terminal_accepts {p : Program} {mode : String} {t : Pattern} {word : Word}
    (tail : word = [] ∨ word = [.root]) (seen : inspect p.interface mode t word = .value) :
    p.interface.accepts mode t = true := by
  have from_empty (h : inspect p.interface mode t [] = .value) : p.interface.accepts mode t = true := by
    cases a : p.interface.accepts mode t <;> simp [inspect,a] at h ⊢
  rcases tail with rfl | rfl
  · exact from_empty seen
  · cases menu : p.interface.roots t with
    | nil =>
      have closed : p.interface.closed t = true := rfl
      exact from_empty (by simpa only [inspect,menu,closed,ite_true] using seen)
    | cons h t => simp [inspect,menu] at seen

private theorem finishes_ready {p : Program} {mode sort : String} {t : Pattern} {word : Word} {k : List Saved}
    (stack : ∀ f ∈ k, f.Ready p mode) (tail : word = [] ∨ word = [.root])
    {f : Finishes p mode (decision p mode t word k)} (derived : finishes p mode sort t word k = .ok f)
    {s : State} (next : s ∈ f.exits.nodes) : s.Ready p mode := by
  unfold finishes at derived
  split at derived
  · rename_i ready
    cases derived
    obtain rfl : s = .ret sort t k := List.mem_singleton.mp next
    exact ⟨terminal_accepts tail ready,stack⟩
  · rename_i first more offered
    cases derived
    change s ∈ (first::more).map (fun e => State.eval sort e.2 k) at next
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp next
    exact stack
  · cases derived; cases next
  · contradiction
  · contradiction

private theorem ports_end {p : Program} {mode head : String} {g : GrammarRule} (eq : g.label = head)
    (plan : Plan p mode head) {ports : List (Physical.Port g)} (read : readPorts p mode g = some ports)
    {j : Nat} (done_ : plan.visits[j]? = none) : ports.take j = ports := by
  subst head
  have traversed : plan.visits.mapM (readVisit g) = some ports := by simpa [readPorts,plan.read,Except.toOption] using read
  have lengths := (Mettapedia.Data.List.option_mapM_forall₂ (readVisit g) plan.visits ports traversed).length_eq
  exact List.take_of_length_le (lengths ▸ List.getElem?_eq_none_iff.mp done_)

/-- Source readiness is an invariant from a sorted load. Retaining it at
each typed phase justifies the completed parent test at a guarded root. -/
theorem TypedState.ready_step {p : Program} {mode root : String} {state : State}
    (typed : TypedState p mode root state) (source : LocalVisits p mode) (ready : state.Ready p mode)
    {r : Route p mode state} (derived : Frames.route p mode state = .ok r) {s : State} (next : s ∈ r.exits.nodes) :
    s.Ready p mode := by
  cases typed with
  | @eval sort t k obj stack =>
    cases obj with
    | @app head _ _ xs decl args =>
      obtain ⟨g,member,rfl,rfl,_⟩ := signature_decl decl
      obtain ⟨plan,_⟩ := source.2 g member
      obtain ⟨ports,_,read⟩ := source.ports member plan
      simp only [Frames.route,plan.read,bind,Except.bind] at derived
      split at derived
      · rename_i field visit
        obtain ⟨picked,written,frame⟩ := saved_ready source member (.app decl args) plan visit read
          (fun _ absent => False.elim (List.not_mem_nil absent)) k
        rw [written] at derived
        cases derived
        obtain rfl : s = .eval picked.sort picked.child (picked.saved :: k) := List.mem_singleton.mp next
        intro f inStack
        exact (List.mem_cons.mp inStack).elim (fun eq => eq ▸ frame) (fun h => ready f h)
      · cases done_ : finishes p mode g.category (.apply g.label xs) plan.ending k with
        | error reason => rw [done_] at derived; contradiction
        | ok f => rw [done_] at derived; cases derived; exact finishes_ready ready plan.terminal done_ next
  | @reduce sort head xs k plan obj stack =>
    cases done_ : finishes p mode sort (.apply head xs) plan.ending k with
    | error reason => simp [Frames.route,done_,bind,Except.bind] at derived
    | ok f =>
      simp only [Frames.route,done_,bind,Except.bind] at derived
      cases derived
      exact finishes_ready ready.1 plan.terminal done_ next
  | @ret sort term frames obj stack =>
    cases stack with
    | halt =>
      cases derived
      obtain rfl : s = .done_ _ := List.mem_singleton.mp next
      exact ready.1
    | @push f rest frame outer =>
      have filled := frame.put obj
      cases frame with
      | @suspend g member plan j field visited port left right child position originally =>
        obtain ⟨h,inside,label,ports,read,settled⟩ := ready.2 _ List.mem_cons_self
        have same : h = g := List.inj_on_of_nodup_map (names_unique p) inside member label
        subst h
        let parent := left ++ term :: right
        have done_ : Settled p mode (Physical.portIndices (ports.take (j+1))) parent := settled _ ready.1
        have stay (f : Saved) (seen : f ∈ rest) : f.Ready p mode := ready.2 f (List.mem_cons_of_mem _ seen)
        simp only [Frames.route,plan.read,bind,Except.bind,dite_true] at derived
        split at derived
        · rename_i field visit
          obtain ⟨picked,written,frame⟩ := saved_ready source member filled plan visit read done_ _
          rw [written] at derived
          cases derived
          obtain rfl : s = .eval picked.sort picked.child (picked.saved :: _) := List.mem_singleton.mp next
          intro f inStack
          exact (List.mem_cons.mp inStack).elim (fun eq => eq ▸ frame) (stay f)
        · rename_i ended
          cases derived
          obtain rfl := List.mem_singleton.mp next
          exact ⟨stay,g,member,rfl,ports,read,(ports_end rfl plan read ended) ▸ done_⟩
  | done_ _ => cases derived; cases next

theorem settled_site {p : Program} {mode head : String} (site : NativeRootFallback.Site p mode head)
    {xs : List Pattern} {g : GrammarRule} {ports : List (Physical.Port g)}
    (fields : site.fields = Physical.portIndices ports)
    (ready : Settled p mode (Physical.portIndices ports) xs) :
    p.interface.accepts mode (.apply head xs) = true := by
  apply site.ready
  rw [fields]
  exact ready

theorem ready_at_guarded_root {p : Program} {mode head sort : String} {xs : List Pattern} {word : Word} {k : List Saved}
    (site : NativeRootFallback.Site p mode head) {g : GrammarRule} (member : g ∈ p.presentation.terms)
    (label : g.label = head) {ports : List (Physical.Port g)} (read : readPorts p mode g = some ports)
    (fields : site.fields = Physical.portIndices ports)
    (state : (State.reduce sort (.apply head xs) word k).Ready p mode) :
    p.interface.accepts mode (.apply head xs) = true := by
  obtain ⟨_,h,inside,head_eq,saved,seen,settled⟩ := state
  have same : h = g := List.inj_on_of_nodup_map (names_unique p) inside member (head_eq.trans label.symm)
  subst h
  have slots := Option.some.inj (seen.symm.trans read)
  exact settled_site site fields (slots ▸ settled)

def controllerStep (p : Program) (mode : String) (s t : State) : Prop :=
  ∃ r, route p mode s = .ok r ∧ t ∈ r.exits.nodes

theorem controller_readiness {p : Program} {mode sort : String} {input : Pattern} {state : State}
    (source : LocalVisits p mode) (roots : RootsPreserve p)
    (inputTyped : Object (signature p.presentation) sort input)
    (run : Relation.ReflTransGen (controllerStep p mode) (.eval sort input []) state) :
    TypedState p mode sort state ∧ state.Ready p mode := by
  induction run with
  | refl => exact ⟨.eval inputTyped .halt,fun _ pos => (List.not_mem_nil pos).elim⟩
  | tail _ step ih =>
    obtain ⟨r,derived,offered⟩ := step
    obtain ⟨canonical,read,typed⟩ := ih.1.route source roots
    have same := Except.ok.inj (read.symm.trans derived)
    exact ⟨typed _ (same.symm ▸ offered),ih.1.ready_step source ih.2 derived offered⟩

end Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames

end
