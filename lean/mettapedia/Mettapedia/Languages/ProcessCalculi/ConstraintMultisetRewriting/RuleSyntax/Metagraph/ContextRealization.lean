module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContextHosting

/-! # Realization of new values and strictly local context steps
An arbitrary finite constructor tree can be added as children first, parent
last. This is an existence/reference allocation; matching an already interned
value need not allocate it again. Adding these nodes publishes no space roots.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Algorithms.Compression.CompactDag

private def Available (t : Tree) := ∀ {h vs}, Layout h vs →
  ∃ (more : Heap) (vals : List Tree) (i : Nat), Layout (h++more) (vs++vals) ∧ (vs++vals)[i]? = some t

private theorem allocateChildren (ts : List Tree) (sup : ∀ t ∈ ts, Available t) {h vs} (layout : Layout h vs) :
    ∃ (more : Heap) (vals : List Tree) (ids : List Nat), Layout (h++more) (vs++vals) ∧
      gather (vs++vals) ids = some ts := by
  induction ts generalizing h vs with
  | nil => exact ⟨[],[],[],by simpa using layout,rfl⟩
  | cons t ts ih =>
    obtain ⟨pre,added,i,lay,atI⟩ := sup t List.mem_cons_self layout
    obtain ⟨post,extra,ids,last,tail⟩ := ih (fun x hx => sup x (List.mem_cons_of_mem _ hx)) lay
    refine ⟨pre++post,added++extra,i::ids,by simpa [List.append_assoc] using last,?_⟩
    rw [← List.append_assoc]
    have hr := List.getElem?_append_left (l₂ := extra) (List.getElem?_eq_some_iff.mp atI).choose
    simp only [gather,hr,atI,tail,Option.bind_some,Option.pure_def,Option.bind_eq_bind]

theorem allocate_value (t : Tree) {h vs} (layout : Layout h vs) :
    ∃ (more : Heap) (vals : List Tree) (i : Nat), Layout (h++more) (vs++vals) ∧ (vs++vals)[i]? = some t := by
  suffices ready : Available t from ready layout
  clear layout h vs
  induction n : sizeOf t using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    intro h vs ok
    cases t with
    | leaf bs => exact ⟨[.leaf bs],[.leaf bs],vs.length,ok.push rfl,by simp⟩
    | node tag ts =>
      obtain ⟨more,vals,ids,lay,gs⟩ := allocateChildren ts
        (fun child mem => ih (sizeOf child) (by have := List.sizeOf_lt_of_mem mem; simp_all +arith; omega) child rfl) ok
      refine ⟨more++[.node tag ids],vals++[.node tag ts],(vs++vals).length,?_,?_⟩
      · simpa [List.append_assoc] using lay.push (r := .node tag ids) (by simp [resolve,gs])
      · simp [← List.append_assoc]

/-- Every legal context move, including one producing wholly new syntax,
can be performed on the addressed graph in one root publication. Other live
occurrences retain their values even when they share the focused node. -/
theorem realize_context {O : Type*} [DecidableEq O] (roots : Roots O Nat) (o : O) (ho : o ∈ roots.live)
    {h vs} (layout : Layout h vs) {t v : Tree} (entry : vs[roots.target o]? = some t)
    (live : ∀ q ∈ roots.live, roots.target q < vs.length) (rule : Tree → Tree → Prop) (source : InContext rule t v) :
    ∃ (pre : Heap) (p : Path) (before after : Tree) (dst : Nat) (h' : Heap) (out : Roots O Nat) (vs' : List Tree),
      part? t p = some before ∧ rule before after ∧
      (∃ extra, Layout (h++pre) (vs++extra) ∧ (vs++extra)[dst]? = some after) ∧
      replaceRoot? (h++pre) roots o p dst = some (h',out) ∧ Layout h' vs' ∧ out.live = roots.live ∧
      ∀ q, out.read vs' q = if q = o then some v else roots.read vs q := by
  obtain ⟨p,b,a,focus,rel,edit⟩ := (context_iff_position _ _ _).mp source
  obtain ⟨pre,extra,dst,lay,added⟩ := allocate_value a layout
  have bound := (List.getElem?_eq_some_iff.mp entry).choose
  have original : (vs++extra)[roots.target o]? = some t := by rwa [List.getElem?_append_left bound]
  have keep (q : O) : roots.read (vs++extra) q = roots.read vs q := by
    by_cases mem : q ∈ roots.live <;> simp [Roots.read,mem,List.getElem?_append_left,live]
  obtain ⟨heap,out,vals,committed,valid,obs⟩ := edit_observation lay roots ho original added edit
    (fun q mem => lt_of_lt_of_le (live q mem) (by simp))
  refine ⟨pre,p,b,a,dst,heap,out,vals,focus,rel,⟨extra,lay,added⟩,committed,valid,?_,?_⟩
  · exact no_auxiliary_occurrences _ _ _ _ _ committed
  · intro q; rw [obs,keep]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
