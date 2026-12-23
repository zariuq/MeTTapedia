module

public import Mettapedia.Validation.Lean.PeTTa.ImageCache

/-!
# What an image hit certifies

The table keeps the operation number, depth and input reference.
Recover the original operation using the sort of operation codes and
the original constructor from the term table. No identity of states is
required between insertion and reuse.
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

structure Saved where
  operation : Atom
  key : Atom
  depth : Atom
  arg : Node
  result : Atom

def Saved.row (r : Saved) :=
  imageRow r.key r.depth (number r.arg.id) r.result

structure Saved.Justified (p : Program) (m : Table) (ns : List Node) (r : Saved) : Prop where
  typed : Operation r.operation
  numbered : Encodes m r.operation r.key
  present : r.arg ∈ ns
  rebuilt : ∃ u v, Invokes p u "kernel:rebuilt"
    [r.operation,r.key,r.depth,number r.arg.id,r.arg.node] v [r.result]

/-- Store the fact established at each write. The physical image row
only contains a key, depth and two references. Different proofs may
enrich the same row with different invariants. -/
structure ImageRows (s : State) (fact : Saved → Prop) : Prop where
  rows : ∃ rs : List Saved, rowsAt s imageSlot = rs.map Saved.row ∧
    ∀ r ∈ rs, fact r

abbrev Cache (p : Program) (s : State) (m : Table) (ns : List Node) :=
  ImageRows s (Saved.Justified p m ns)

variable {p : Program} {s t u : State} {m q : Table} {ns ms : List Node}
  {op key depth x : Atom} {n : Node} {r : Saved}

variable {P Q : Saved → Prop}

theorem ImageRows.start (init : Initial s) : ImageRows s P :=
  ⟨[],init.empty (by decide +kernel) (by decide +kernel),by simp⟩

theorem Cache.start (init : Initial s) : Cache p s Intern.initial [] :=
  ImageRows.start init

theorem Saved.Justified.more (h : r.Justified p m ns)
    (pairs : Grows m q) (prefixRows : List.IsPrefix ns ms) : r.Justified p q ms :=
  ⟨h.typed,h.numbered.more pairs,prefixRows.subset h.present,h.rebuilt⟩

theorem ImageRows.map (h : ImageRows s P) (same : rowsAt t imageSlot = rowsAt s imageSlot)
    (step : ∀ r, P r → Q r) : ImageRows t Q := by
  obtain ⟨rows,old,proofs⟩ := h.rows
  exact ⟨rows,same.trans old,fun r mem => step r (proofs r mem)⟩

theorem Cache.more (h : Cache p s m ns) (pairs : Grows m q) (prefixRows : List.IsPrefix ns ms)
    (same : rowsAt t imageSlot = rowsAt s imageSlot) : Cache p t q ms :=
  h.map same fun _ r => r.more pairs prefixRows

theorem ImageRows.insert (h : ImageRows u P) (hr : P r)
    (put : Effects.insert u (.namedSpace imageSlot) r.row = some t) : ImageRows t P := by
  obtain ⟨rows,previous,proofs⟩ := h.rows
  obtain ⟨before,read,after⟩ := Effects.insert_reads_back put
  have same : rowsAt u imageSlot = before := Option.some.inj read
  refine ⟨rows ++ [r],?_,?_⟩
  · rw [List.map_append,← previous,same]
    exact Option.some.inj after
  · intro a ha
    rcases List.mem_append.mp ha with old | new
    · exact proofs a old
    · obtain rfl := List.mem_singleton.mp new
      exact hr

theorem Cache.insert (h : Cache p u m ns) (arg : n ∈ ns) (typed : Operation op)
    (enc : Encodes m op key)
    (built : Invokes p s "kernel:rebuilt" [op,key,depth,number n.id,n.node] u [x])
    (put : Effects.insert u (.namedSpace imageSlot) (imageRow key depth (number n.id) x) = some t) :
    Cache p t m ns :=
  ImageRows.insert (r := ⟨op,key,depth,n,x⟩) h ⟨typed,enc,arg,s,u,built⟩ put

private theorem matching {f marks e : Atom}
    (mem : x ∈ Serial.selected (Syntax.context op key depth e f marks)
      Syntax.imagePattern (.var "r") [r.row]) :
    r.key = key ∧ r.depth = depth ∧ number r.arg.id = e ∧ r.result = x := by
  simp [Serial.selected,Syntax.context,Syntax.current,Syntax.imagePattern,
    Saved.row,imageRow,form,matchValue,matchValue.matchValues,
    Mettapedia.Languages.ProcessCalculi.MORK.matchAtom,Subst.lookup,applySubst] at mem
  by_cases code : r.key = key <;> simp [code] at mem
  by_cases cut : r.depth = depth <;> simp [cut] at mem
  by_cases input : number r.arg.id = e <;> simp [input] at mem
  exact ⟨code,cut,input,mem.symm⟩

theorem ImageRows.lookup (h : ImageRows s P) (store : Store p s m ns)
    (justified : ∀ r, P r → r.Justified p m ns)
    (typed : Operation op) (enc : Encodes m op key) (arg : n ∈ ns)
    (hit : images s op key depth (number n.id) n.node n.marks.row = [x]) :
    ∃ r, P r ∧ r.operation = op ∧ r.key = key ∧ r.depth = depth ∧
        number r.arg.id = number n.id ∧ r.arg.node = n.node ∧ r.result = x := by
  obtain ⟨rs,rows,proofs⟩ := h.rows
  have hx : x ∈ images s op key depth (number n.id) n.node n.marks.row := by simp [hit]
  unfold images Serial.selected at hx
  rw [rows] at hx
  obtain ⟨row,inRows,value⟩ := List.mem_filterMap.mp hx
  obtain ⟨r,old,rfl⟩ := List.mem_map.mp inRows
  obtain ⟨rkey,rdepth,rarg,rx⟩ := matching (r := r) (op := op) (key := key)
    (depth := depth) (e := number n.id) (f := n.node) (marks := n.marks.row) (x := x)
    (List.mem_filterMap.mpr ⟨_,List.mem_cons_self,value⟩)
  have past := justified r (proofs r old)
  have equal := (Intern.Operation.sorted.codes store.pairs.toValid past.typed typed
    past.numbered enc).mp rkey
  have node := (store.agreement (List.prefix_refl _) past.present arg).mp (Intern.number_inj.mp rarg)
  exact ⟨r,proofs r old,equal,rkey,rdepth,rarg,node,rx⟩

theorem Cache.hit (h : Cache p s m ns) (store : Store p s m ns)
    (typed : Operation op) (enc : Encodes m op key) (arg : n ∈ ns)
    (hit : images s op key depth (number n.id) n.node n.marks.row = [x]) :
    ∃ before after, Invokes p before "kernel:rebuilt"
      [op,key,depth,number n.id,n.node] after [x] := by
  obtain ⟨r,past,equal,rkey,rdepth,rarg,node,rx⟩ :=
    ImageRows.lookup h store (fun _ fact => fact) typed enc arg hit
  obtain ⟨before,after,run⟩ := past.rebuilt
  rw [equal,rkey,rdepth,rarg,node,rx] at run
  exact ⟨_,_,run⟩

/-- Reusing the table even for the same operation on the same input
must distinguish which binders the traversal has crossed. -/
theorem different_depth (r : Saved) (h : r.depth ≠ depth) (f m : Atom) :
    Serial.selected (Syntax.context r.operation r.key depth (number r.arg.id) f m)
      Syntax.imagePattern (.var "r") [r.row] = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x mem
  exact h (matching mem).2.1

theorem Cache.rebuild (cached : Cached p s op key depth (number n.id) n.node n.marks.row t x)
    (h : Cache p s m ns) (store : Store p s m ns)
    (typed : Operation op) (enc : Encodes m op key) (arg : n ∈ ns) :
    ∃ before after, Invokes p before "kernel:rebuilt"
      [op,key,depth,number n.id,n.node] after [x] := by
  cases cached with
  | hit found => exact Cache.hit h store typed enc arg found
  | put _ run _ => exact ⟨_,_,run⟩

end Terms

end Mettapedia.Validation.Lean.PeTTa
