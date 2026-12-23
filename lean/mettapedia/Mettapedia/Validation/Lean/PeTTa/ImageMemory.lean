module

public import Mettapedia.Validation.Lean.PeTTa.TermGraph

/-!
# Maintaining the meaning of cached images

An operation can allocate pairs, terms and images in that order, or
reuse numbers which predate it. Track the growth of the two identifier
tables and the other fields of the state that must be left alone. An
image can be recorded only with its actual rebuild and an independently
established property of the input, depth, operation and result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

namespace Terms

open Serial (rowsAt)
open Intern (Encodes Operation Grows Table)

/-- Facts about the result of a traversal must persist when the graph grows. -/
structure ImageLaw where
  fact : List Node → Atom → Atom → Atom → Atom → Prop
  more : ∀ {ns ms op depth e r}, List.IsPrefix ns ms →
    fact ns op depth e r → fact ms op depth e r

structure Heap where
  pairs : Table
  nodes : List Node

def Heap.initial : Heap := ⟨Intern.initial,[]⟩

structure Certified (p : Program) (law : ImageLaw) (h : Heap) (r : Saved) : Prop
    extends Saved.Justified p h.pairs h.nodes r where
  result : law.fact h.nodes r.operation r.depth (number r.arg.id) r.result

structure Memory (p : Program) (law : ImageLaw) (s : State) (h : Heap) : Prop
    extends Coherent p s h.pairs h.nodes where
  history : ImageRows s (Certified p law h)

/-- The counter is shared by pairs and terms. Lines and licenses have a
separate numbering and cannot be changed by building a term. -/
structure Growth (p : Program) (law : ImageLaw) (s : State) (h : Heap) (t : State) (j : Heap) :
    Prop where
  memory : Memory p law t j
  pairs : Grows h.pairs j.pairs
  nodes : List.IsPrefix h.nodes j.nodes
  rows : ∀ k, k ≠ pairSlot → k ≠ nodeSlot → k ≠ termSlot → k ≠ imageSlot →
    rowsAt t k = rowsAt s k
  cells : ∀ name, name ≠ "&kernel:next" → t.cells name = s.cells name

variable {p : Program} {law : ImageLaw} {s t u : State} {h j z : Heap}
  {m : Table} {r : Saved} {op key depth x a : Atom} {v : Marks} {n : Node}

theorem Memory.start (init : Initial s) : Memory p law s .initial :=
  ⟨Coherent.start init, ImageRows.start init⟩

theorem Certified.more (c : Certified p law h r) (pairs : Grows h.pairs j.pairs)
    (nodes : List.IsPrefix h.nodes j.nodes) : Certified p law j r :=
  ⟨c.toJustified.more pairs nodes,law.more nodes c.result⟩

theorem Memory.retained (before : Memory p law s h) (after : Coherent p t j.pairs j.nodes)
    (pairs : Grows h.pairs j.pairs) (nodes : List.IsPrefix h.nodes j.nodes)
    (same : rowsAt t imageSlot = rowsAt s imageSlot) : Memory p law t j :=
  ⟨after,before.history.map same (fun _ c => c.more pairs nodes)⟩

theorem Growth.refl (mem : Memory p law s h) : Growth p law s h s h :=
  ⟨mem,.refl _,List.prefix_refl _,fun _ _ _ _ _ => rfl,fun _ _ => rfl⟩

theorem Growth.trans (left : Growth p law s h t j) (right : Growth p law t j u z) :
    Growth p law s h u z :=
  ⟨right.memory,left.pairs.trans right.pairs,left.nodes.trans right.nodes,
    fun k a b c d => (right.rows k a b c d).trans (left.rows k a b c d),
    fun k a => (right.cells k a).trans (left.cells k a)⟩

theorem Memory.numbered (mem : Memory p law s h) (ext : Intern.Extension h.pairs s m t) :
    Growth p law s h t ⟨m,h.nodes⟩ where
  memory := mem.retained (mem.toCoherent.same ext) ext.grows
    (List.prefix_refl _) (ext.rows imageSlot (by decide))
  pairs := ext.grows
  nodes := List.prefix_refl _
  rows k a _ _ _ := ext.rows k a
  cells := ext.cells

theorem Memory.fresh (mem : Memory p law s h) (cert : Key h.pairs x key)
    (miss : atKey h.nodes key = []) (input : Ready s x v)
    (made : Invokes p s "kernel:marks-of" [x] s [v.row]) :
    Growth p law s h (save s h.pairs key x v)
      ⟨h.pairs.reserve,h.nodes ++ [⟨h.pairs.next,key,x,v⟩]⟩ where
  memory := mem.retained (mem.toCoherent.add cert miss input made) (.reserve _) ⟨_,rfl⟩ (by
    rw [save,Serial.rows_replace,ite_eq_right (by decide : imageSlot ≠ termSlot),
      register,Serial.rows_replace,ite_eq_right (by decide : imageSlot ≠ nodeSlot)]
    rfl)
  pairs := .reserve _
  nodes := ⟨_,rfl⟩
  rows k _ a b _ := by
    rw [save,Serial.rows_replace,ite_eq_right b,register,Serial.rows_replace,ite_eq_right a]
    rfl
  cells name different := by
    simp [save,register,Serial.replaceRows,Intern.advance,NamedSpaces.Store.putCell,different]

theorem Memory.hit (mem : Memory p law s h)
    (typed : Operation op) (enc : Encodes h.pairs op key) (arg : n ∈ h.nodes)
    (found : images s op key depth (number n.id) n.node n.marks.row = [x]) :
    law.fact h.nodes op depth (number n.id) x := by
  obtain ⟨r,past,eq,_,cut,ref,_,res⟩ := mem.history.lookup mem.toStore
    (fun _ c => c.toJustified) typed enc arg found
  have fact := past.result
  rwa [eq,cut,ref,res] at fact

theorem Memory.recorded (mem : Memory p law u h) (arg : n ∈ h.nodes)
    (typed : Operation op) (enc : Encodes h.pairs op key)
    (built : Invokes p s "kernel:rebuilt" [op,key,depth,number n.id,n.node] u [x])
    (fact : law.fact h.nodes op depth (number n.id) x)
    (put : Effects.insert u (.namedSpace imageSlot) (imageRow key depth (number n.id) x) = some t) :
    Growth p law u h t h := by
  have same : ∀ k, k ≠ imageSlot → rowsAt t k = rowsAt u k :=
    fun k diff => Option.some.inj
      (Effects.insert_read_other (other := .namedSpace k) put (by simpa using diff))
  have keep : t.cells = u.cells := Effects.insert_preserves_cells put
  have old := mem.toStore
  have next : Store p t h.pairs h.nodes := {
    old with
      pairs := ⟨old.pairs.toValid,by rw [keep]; exact old.pairs.cell,
        (same pairSlot (by decide)).trans old.pairs.rows⟩
      forward := (same nodeSlot (by decide)).trans old.forward
      backward := ⟨(same termSlot (by decide)).trans old.backward.listed⟩ }
  exact ⟨⟨⟨next,fun n h => (mem.ready _ h).stays (same termSlot (by decide))⟩,
    mem.history.insert (r := ⟨op,key,depth,n,x⟩) ⟨⟨typed,enc,arg,s,u,built⟩,fact⟩ put⟩,
    .refl _,List.prefix_refl _,fun k _ _ _ d => same k d,fun _ _ => by rw [keep]⟩

/-- Both possible answers to node interning leave a visible row with
the specified marks and preserve every earlier image. -/
theorem Builds.locate (code : Builds p) (memory : Memory p law s h) (input : Ready s x v)
    (call : Invokes p s "kernel:node" [x] t [a]) :
    ∃ (j : Heap) (i : Nat), Growth p law s h t j ∧ a = number i ∧ Located j.nodes i x v := by
  obtain ⟨q,before,k,ext,formed,place⟩ := code.place memory.pairs input call
  have move := memory.numbered ext
  have old := move.memory
  have ready := input.more memory.toStore move.nodes old.toStore
  cases place with
  | hit found =>
    rw [old.toStore.query] at found
    obtain ⟨n,mem,rfl,rfl⟩ := old.toStore.find formed found
    exact ⟨_,_,move,rfl,n,mem,rfl,rfl,(old.ready n mem).unique ready⟩
  | insert miss made =>
    rw [old.toStore.query] at miss
    have grow := old.fresh formed miss ready made
    exact ⟨_,_,move.trans grow,rfl,⟨q.next,k,x,v⟩,by simp,rfl,rfl,rfl⟩

theorem Builds.fork (code : Builds p) (memory : Memory p law s h)
    {i j : Nat} {left right : Tree} {k : Branch}
    (l : Read h.nodes i left) (r : Read h.nodes j right)
    (call : Invokes p s "kernel:node" [k.node (number i) (number j)] t [a]) :
    ∃ (out : Heap) (id : Nat), Growth p law s h t out ∧ a = number id ∧
      Read out.nodes id (.fork k left right) := by
  obtain ⟨_,_,la⟩ := l.located
  obtain ⟨_,_,ra⟩ := r.located
  have ready := Ready.branch k (la.available memory.toStore) (ra.available memory.toStore)
  obtain ⟨out,id,move,rfl,seen⟩ := code.locate memory ready call
  exact ⟨_,_,move,rfl,.fork seen (l.more move.nodes) (r.more move.nodes)⟩

end Terms

end Mettapedia.Validation.Lean.PeTTa
