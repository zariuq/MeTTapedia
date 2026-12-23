module

public import Mettapedia.Validation.Lean.PeTTa.StoreNode

/-!
# Preservation of both indexes under node allocation

Both tables are views of one insertion sequence. Pair allocation can
advance the counter, but it never fills a slot that has already been
reserved for a term. The history includes the summaries actually
computed on insertion.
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

open Serial (rowsAt selected)
open Intern (Table Holds Grows)

structure Node where
  id : Nat
  key : Atom
  node : Atom
  marks : Marks

def Node.indexRow (n : Node) := form "Node" [n.key,number n.id]
def Node.info (n : Node) : TermRow := ⟨number n.id,n.node,n.marks.row⟩
def atKey (ns : List Node) (k : Atom) :=
  ns.filterMap fun n => if n.key = k then some (number n.id) else none

structure Store (p : Program) (s : State) (m : Table) (ns : List Node) : Prop where
  pairs : Holds m s
  forward : rowsAt s nodeSlot = ns.map Node.indexRow
  backward : Stores s (ns.map Node.info)
  before : ∀ n ∈ ns, 0 < n.id ∧ n.id < m.next
  privateId : ∀ n ∈ ns, ∀ l ∈ m.links, n.id ≠ l.id
  keyed : ∀ n ∈ ns, Key m n.node n.key
  byKey : ∀ n ∈ ns, atKey ns n.key = [number n.id]
  byId : ∀ n ∈ ns, entries (ns.map Node.info) (number n.id) = [n.info]
  computed : ∀ n ∈ ns, ∃ u, Invokes p u "kernel:marks-of" [n.node] u [n.marks.row]

variable {p : Program} {s t : State} {m q : Table} {ns : List Node}
  {x a b key : Atom} {v : Marks} {n : Node}

theorem Store.start (h : Initial s) : Store p s Intern.initial [] where
  pairs := Intern.from_start h
  forward := h.empty (by decide +kernel) (by decide +kernel)
  backward := ⟨h.empty (by decide +kernel) (by decide +kernel)⟩
  before := by simp
  privateId := by simp
  keyed := by simp
  byKey := by simp
  byId := by simp
  computed := by simp

theorem Store.same (h : Store p s m ns) (ext : Intern.Extension m s q t) :
    Store p t q ns where
  pairs := ext.view
  forward := (ext.rows nodeSlot (by decide)).trans h.forward
  backward := ⟨(ext.rows termSlot (by decide)).trans h.backward.listed⟩
  before n mem := ⟨(h.before n mem).1,lt_of_lt_of_le (h.before n mem).2 ext.grows.monotone⟩
  privateId n mem l found eq := by
    have old := ext.grows.privateIds l found (by rw [← eq]; exact (h.before n mem).2)
    exact h.privateId n mem l old eq
  keyed n mem := (h.keyed n mem).more ext.grows
  byKey := h.byKey
  byId := h.byId
  computed := h.computed

theorem Store.query (h : Store p s m ns) (x key : Atom) :
    indexed s x key = atKey ns key := by
  unfold indexed
  rw [h.forward]
  apply Serial.selected_map
  intro n
  simp [Syntax.bindings,Syntax.forward,Node.indexRow,form,matchValue,matchValue.matchValues,
    Mettapedia.Languages.ProcessCalculi.MORK.matchAtom,Subst.lookup,applySubst]
  split <;> simp_all

theorem Store.created (h : Store p s m ns) (mem : n ∈ ns) :
    ∃ u, Created p u s (number n.id) n.node := by
  obtain ⟨u,actual⟩ := h.computed n mem
  exact ⟨u,.issue actual ⟨_,h.backward,h.byId n mem⟩⟩

theorem Store.fresh (h : Store p s m ns) :
    entries (ns.map Node.info) (number m.next) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro row mem
  obtain ⟨n,seen,rfl⟩ := List.mem_map.mp mem
  simpa [Node.info,Intern.number_inj] using Nat.ne_of_lt (h.before n seen).2

theorem Store.add (h : Store p s m ns) (cert : Key m x key)
    (miss : atKey ns key = []) (made : Invokes p s "kernel:marks-of" [x] s [v.row]) :
    Store p (save s m key x v) m.reserve (ns ++ [⟨m.next,key,x,v⟩]) where
  pairs := by
    have next := h.pairs.advance
    refine ⟨next.toValid, next.cell, ?_⟩
    rw [save,Serial.rows_replace,ite_eq_right (by decide : pairSlot ≠ termSlot),
      register,Serial.rows_replace,ite_eq_right (by decide : pairSlot ≠ nodeSlot)]
    exact next.rows
  forward := by
    rw [save,Serial.rows_replace,ite_eq_right (by decide : nodeSlot ≠ termSlot),
      register,Serial.rows_replace,ite_eq_left rfl,h.forward,List.map_append]
    rfl
  backward := by
    constructor
    rw [save,Serial.rows_replace,ite_eq_left rfl,h.backward.listed,List.map_append,List.map_append]
    rfl
  before n mem := by
    rcases List.mem_append.mp mem with prior | last
    · exact ⟨(h.before n prior).1,Nat.lt_succ_of_lt (h.before n prior).2⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨h.pairs.positive,Nat.lt_succ_self _⟩
  privateId n mem l found := by
    rcases List.mem_append.mp mem with prior | last
    · exact h.privateId n prior l found
    · obtain rfl := List.mem_singleton.mp last
      exact Nat.ne_of_gt (h.pairs.bounds l found).2
  keyed n mem := by
    rcases List.mem_append.mp mem with prior | last
    · exact (h.keyed n prior).more (.reserve m)
    · obtain rfl := List.mem_singleton.mp last
      exact cert.more (.reserve m)
  byKey n mem := by
    rcases List.mem_append.mp mem with prior | last
    · have diff : key ≠ n.key := by
        intro eq
        rw [eq,h.byKey n prior] at miss
        contradiction
      have old := h.byKey n prior
      unfold atKey at old ⊢
      simp [List.filterMap_append,old,diff]
    · obtain rfl := List.mem_singleton.mp last
      unfold atKey at miss ⊢
      simp [List.filterMap_append,miss]
  byId n mem := by
    rcases List.mem_append.mp mem with prior | last
    · have diff := Nat.ne_of_gt (h.before n prior).2
      have old := h.byId n prior
      unfold entries at old ⊢
      simp [List.filter_append,old,Node.info,Intern.number_inj,diff]
    · obtain rfl := List.mem_singleton.mp last
      have fresh := h.fresh
      unfold entries at fresh ⊢
      simp [List.filter_append,fresh,Node.info]
  computed n mem := by
    rcases List.mem_append.mp mem with prior | last
    · exact h.computed n prior
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨s,made⟩

theorem Store.find (h : Store p s m ns) (code : Key m x key) (known : atKey ns key = [a]) :
    ∃ n ∈ ns, n.node = x ∧ a = number n.id := by
  have hit : a ∈ atKey ns key := known.symm ▸ List.mem_cons_self
  obtain ⟨n,mem,get⟩ := List.mem_filterMap.mp hit
  split at get
  · rename_i same
    exact ⟨n,mem,(Key.comparison h.pairs.toValid (h.keyed n mem) code).mp same,(Option.some.inj get).symm⟩
  · contradiction

/-- All created references, including hits, point to rows that were
computed during an actual call on this exact form. -/
theorem Builds.store (code : Builds p) (memory : Store p s m ns) (ready : Ready s x v)
    (call : Invokes p s "kernel:node" [x] t [a]) :
    ∃ (q : Table) (ms : List Node) (u : State) (i : Nat),
      Grows m q ∧ List.IsPrefix ns ms ∧ Store p t q ms ∧ a = number i ∧
      0 < i ∧ i < q.next ∧ Created p u t a x ∧ ∃ n ∈ ms, n.node = x ∧ i = n.id := by
  obtain ⟨next,before,k,ext,formed,place⟩ := code.place memory.pairs ready call
  have earlier := memory.same ext
  cases place with
  | hit found =>
    rw [earlier.query] at found
    obtain ⟨n,mem,rfl,rfl⟩ := earlier.find formed found
    obtain ⟨u,actual⟩ := earlier.created mem
    exact ⟨next,ns,u,n.id,ext.grows,List.prefix_refl _,earlier,rfl,(earlier.before n mem).1,
      (earlier.before n mem).2,actual,n,mem,rfl,rfl⟩
  | insert miss made =>
    rw [earlier.query] at miss
    have saved := earlier.add formed miss made
    have row : RowAt (save before next k x v) (number next.next) x v.row :=
      ⟨_,saved.backward,saved.byId ⟨next.next,k,x,v⟩ (by simp)⟩
    exact ⟨next.reserve,_,before,next.next,ext.grows.trans (.reserve next),⟨_,rfl⟩,
      saved,rfl,earlier.pairs.positive,Nat.lt_succ_self _,.issue made row,
      ⟨next.next,k,x,v⟩,by simp,rfl,rfl⟩

/-- The second occurrence reuses the first number even across insertions
of unrelated nodes and intervening allocation of pairs. -/
theorem Store.agreement {u : State} {ms : List Node} {r : Node}
    (memory : Store p u q ms) (prefixRows : List.IsPrefix ns ms) (l : n ∈ ns) (new : r ∈ ms) :
    n.id = r.id ↔ n.node = r.node := by
  have old := prefixRows.subset l
  have same := Key.comparison memory.pairs.toValid (memory.keyed n old) (memory.keyed r new)
  constructor
  · intro eq
    have prev := memory.byId n old
    rw [eq,memory.byId r new] at prev
    exact congrArg TermRow.node (List.singleton_inj.mp prev).symm
  · intro eq
    have prev := memory.byKey n old
    rw [same.mpr eq,memory.byKey r new] at prev
    exact Intern.number_inj.mp (List.singleton_inj.mp prev).symm

theorem Builds.reuse {u : State} {y : Atom} {w : Marks}
    (code : Builds p) (memory : Store p s m ns) (left : Ready s x v)
    (first : Invokes p s "kernel:node" [x] t [a]) (right : Ready t y w)
    (second : Invokes p t "kernel:node" [y] u [b]) :
    a = b ↔ x = y := by
  obtain ⟨_,_,_,_,_,_,middle,rfl,_,_,_,n,prior,rfl,rfl⟩ := code.store memory left first
  obtain ⟨_,_,_,_,_,inc,last,rfl,_,_,_,r,now,rfl,rfl⟩ := code.store middle right second
  exact Intern.number_inj.trans (last.agreement inc prior now)

end Terms

end Mettapedia.Validation.Lean.PeTTa
