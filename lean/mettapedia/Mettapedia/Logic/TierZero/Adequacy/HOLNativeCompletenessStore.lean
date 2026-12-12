module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphCanonical
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceTransformData

/-! # Constructive allocation in the native HOL term graph

A syntactic key determines cached metadata in a well-formed graph. Thus
interning a correctly typed constructor succeeds both on a miss and on a hit.
The result is a concrete native graph and address. No proof input is issued
by merely allocating syntax.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory
open HOLNativeTermGraph

inductive Annotated (g : Graph) : TermNode → Prop where
  | free (n : Name) (ty : Id) (live : ty < g.types.size) : Annotated g ⟨.free n ty,ty,0⟩
  | const (c ty : Id) (live : ty < g.types.size) : Annotated g ⟨.const c ty,ty,0⟩
  | bound (pos ty : Id) (live : ty < g.types.size) : Annotated g ⟨.bound pos ty,ty,pos+1⟩
  | app (f a : Id) {fr ar : TermNode} (dom cod : Id)
      (childF : g.terms[f]? = some fr) (childA : g.terms[a]? = some ar)
      (fnType : g.types[fr.ty]? = some (.op g.ops.fnOp [dom,cod])) (domain : dom = ar.ty)
      (live : cod < g.types.size) :
      Annotated g ⟨.app f a,cod,max fr.need ar.need⟩
  | lam (dom body ty : Id) {b : TermNode} (child : g.terms[body]? = some b)
      (fnType : g.types[ty]? = some (.op g.ops.fnOp [dom,b.ty])) :
      Annotated g ⟨.lam dom body,ty,b.need-1⟩

theorem Annotated.later {g h : Graph} {n : TermNode} (a : Annotated g n) (e : Extends g h) : Annotated h n := by
  cases a with
  | free n ty live => exact .free n ty (lt_of_lt_of_le live e.types_size_le)
  | const c ty live => exact .const c ty (lt_of_lt_of_le live e.types_size_le)
  | bound pos ty live => exact .bound pos ty (lt_of_lt_of_le live e.types_size_le)
  | app f a d c frow arow fn dt live =>
    exact .app f a d c (e.terms frow) (e.terms arow) (by simpa [e.ops] using e.types fn) dt (lt_of_lt_of_le live e.types_size_le)
  | lam d b ty row fn => exact .lam d b ty (e.terms row) (by simpa [e.ops] using e.types fn)

private theorem unique_position {α : Type} {tbl : Array α} {i j : Nat} {v : α} (distinct : tbl.toList.Nodup)
    (a : tbl[i]? = some v) (b : tbl[j]? = some v) : i = j := by
  have ra : tbl.toList[i]? = some v := by simpa using a
  have rb : tbl.toList[j]? = some v := by simpa using b
  obtain ⟨li,ha⟩ := List.getElem?_eq_some_iff.mp ra
  obtain ⟨lj,hb⟩ := List.getElem?_eq_some_iff.mp rb
  rcases Nat.lt_trichotomy i j with less | eq | more
  · exact False.elim (distinct.rel_getElem_of_lt li lj less (ha.trans hb.symm))
  · exact eq
  · exact False.elim (distinct.rel_getElem_of_lt lj li more (hb.trans ha.symm))

theorem Annotated.determined {g : Graph} (canon : Canonical g) {x y : TermNode}
    (a : Annotated g x) (b : Annotated g y) (key : x.key = y.key) : x = y := by
  cases a <;> cases b <;> simp_all
  apply unique_position canon.types <;> assumption

structure Healthy (g : Graph) : Prop where
  different : g.ops.fnOp ≠ g.ops.boolOp
  canonical : Canonical g
  rows : ∀ (i : Nat) (n : TermNode), g.terms[i]? = some n → Annotated g n
  prior : ∀ i j, j ∈ HOLNativeInference.termChildren g i → j < i

theorem healthy_empty (b : Builtins) (sep : b.fnOp ≠ b.boolOp) : Healthy {ops := b} :=
  ⟨sep,⟨by simp,by simp⟩,by simp,by simp [HOLNativeInference.termChildren]⟩

theorem Healthy.putType {g : Graph} (h : Healthy g) (k : TyKey) : Healthy (putType g k).1 :=
  ⟨h.different,h.canonical.putType k,fun i n read => (h.rows i n read).later (putType_extends g k),h.prior⟩

private theorem intern_rows {α β : Type} [DecidableEq β] (key : α → β) (rows : Array α) (x : α)
    {i : Nat} {r : α} (read : (internBy key rows x).1[i]? = some r) :
    rows[i]? = some r ∨ r = x := by
  unfold internBy at read
  split at read
  · exact Or.inl read
  · by_cases atEnd : i = rows.size
    · subst i; exact Or.inr (by simpa using read.symm)
    · exact Or.inl (by simpa [Array.getElem?_push,atEnd] using read)

theorem Healthy.putNode {g : Graph} (h : Healthy g) (n : TermNode) (good : Annotated g n) :
    Healthy (putNode g n).1 := by
  refine ⟨h.different,h.canonical.putNode n,?_,?_⟩
  · intro i r read
    rcases intern_rows TermNode.key g.terms n read with old | same
    · exact (h.rows i r old).later (putNode_extends g n)
    · subst r
      exact good.later (putNode_extends g n)
  · change ∀ i j, j ∈ HOLNativeInference.termChildren {g with terms := (internBy TermNode.key g.terms n).1} i → j < i
    unfold internBy
    split
    · exact h.prior
    · intro i j child
      by_cases endp : i = g.terms.size
      · subst i
        simp only [HOLNativeInference.termChildren,Array.getElem?_push_size] at child
        cases good with
        | free | const | bound => simp at child
        | app f a d c l r fn eq live =>
          rcases (by simpa using child : j = f ∨ j = a) with rfl | rfl
          · exact (Array.getElem?_eq_some_iff.mp l).1
          · exact (Array.getElem?_eq_some_iff.mp r).1
        | lam d b ty row fn =>
          have eq : j = b := by simpa using child
          exact eq.symm ▸ (Array.getElem?_eq_some_iff.mp row).1
      · apply h.prior i j
        simpa [HOLNativeInference.termChildren,Array.getElem?_push,endp] using child

theorem written_node {g : Graph} (h : Healthy g) (n : TermNode) (good : Annotated g n) :
    (putNode g n).1.terms[(putNode g n).2]? = some n := by
  obtain ⟨r,old,key⟩ := Option.map_eq_some_iff.mp (putNode_key g n)
  have same := Annotated.determined (h.canonical.putNode n) ((h.putNode n good).rows _ _ old)
    (good.later (putNode_extends g n)) key
  simpa [same] using old

/-- Every annotated term refers to an allocated result type. -/
theorem type_live {g : Graph} {r : TermNode} (a : Annotated g r) : r.ty < g.types.size := by
  cases a <;> try assumption
  exact (Array.getElem?_eq_some_iff.mp (by assumption)).1

structure TypeWrite (g : Graph) (k : TyKey) where
  graph : Graph
  id : Id
  grows : Extends g graph
  healthy : Healthy graph
  read : graph.types[id]? = some k

def writeType {g : Graph} (h : Healthy g) (k : TyKey) : TypeWrite g k :=
  ⟨(putType g k).1,(putType g k).2,putType_extends g k,h.putType k,putType_read g k⟩

structure NodeWrite (g : Graph) (n : TermNode) where
  graph : Graph
  id : Id
  grows : Extends g graph
  healthy : Healthy graph
  read : graph.terms[id]? = some n

def writeNode {g : Graph} (h : Healthy g) (n : TermNode) (ok : Annotated g n) : NodeWrite g n :=
  ⟨(putNode g n).1,(putNode g n).2,putNode_extends g n,h.putNode n ok,written_node h n ok⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
