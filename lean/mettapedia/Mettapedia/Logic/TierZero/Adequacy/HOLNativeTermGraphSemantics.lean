module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph

/-! # Interpretation of the address-only HOL term graph

The interpretation is used in proofs. The native constructors neither unfold
terms into trees nor consult an interpretation to compare two handles.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
open Mettapedia.Languages.OpenTheory

structure Extends (g h : Graph) : Prop where
  ops : g.ops = h.ops
  types {i : Id} {row : TyKey} : g.types[i]? = some row → h.types[i]? = some row
  terms {i : Id} {row : TermNode} : g.terms[i]? = some row → h.terms[i]? = some row

theorem Extends.refl (g : Graph) : Extends g g := ⟨rfl,id,id⟩
theorem Extends.trans (h : Extends a b) (k : Extends b c) : Extends a c :=
  ⟨h.ops.trans k.ops,fun x => k.types (h.types x),fun x => k.terms (h.terms x)⟩

theorem Extends.types_size_le (e : Extends g h) : g.types.size ≤ h.types.size := by
  by_contra! less
  have found := e.types (Array.getElem?_eq_getElem less)
  simp at found

def keyAt? (g : Graph) (i : Id) := (g.terms[i]?).map TermNode.key

theorem Extends.key (ext : Extends g h) (r : keyAt? g i = some k) : keyAt? h i = some k := by
  obtain ⟨n,read,eq⟩ := Option.map_eq_some_iff.mp r
  exact Option.map_eq_some_iff.mpr ⟨n,ext.terms read,eq⟩

theorem internBy_retains [DecidableEq β] (key : α → β) (rows : Array α) (x : α)
    {i : Nat} {y : α} (read : rows[i]? = some y) : (internBy key rows x).1[i]? = some y := by
  unfold internBy
  split
  · exact read
  · obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp read
    simpa [eq] using (Array.getElem?_push_lt (x := x) lt)

theorem internBy_key [DecidableEq β] (key : α → β) (rows : Array α) (x : α) :
    let p := internBy key rows x
    p.1[p.2]?.map key = some (key x) := by
  unfold internBy
  split
  · rename_i i h
    obtain ⟨lt,found,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp h
    simp [Array.getElem?_eq_getElem lt,of_decide_eq_true found]
  · simp

theorem putNode_key (g : Graph) (n : TermNode) :
    keyAt? (putNode g n).1 (putNode g n).2 = some n.key := internBy_key .. 

theorem putNode_extends (g : Graph) (n : TermNode) : Extends g (putNode g n).1 :=
  ⟨rfl,id,fun read => internBy_retains TermNode.key g.terms n read⟩

theorem putType_read (g : Graph) (k : TyKey) : (putType g k).1.types[(putType g k).2]? = some k := by
  simpa [putType,intern] using internBy_key id g.types k

theorem putType_extends (g : Graph) (k : TyKey) : Extends g (putType g k).1 :=
  ⟨rfl,fun read => internBy_retains id g.types k read,id⟩

theorem mkType_extends (h : mkType g k = some (out,i)) : Extends g out := by
  unfold mkType at h
  split at h
  · have eq := Option.some.inj h
    simpa [eq] using putType_extends g k
  · contradiction

/-- Raw tree meaning of a canonical template. Type and constant tokens are
interpreted only at this mathematical boundary. -/
inductive TermAt (τ : Id → Ty) (κ : Id → Const) (g : Graph) : Id → DBTerm → Prop where
  | const (node : keyAt? g i = some (.const c ty)) : TermAt τ κ g i (.const (κ c) (τ ty))
  | free (node : keyAt? g i = some (.free n ty)) : TermAt τ κ g i (.free ⟨n,τ ty⟩)
  | bound (node : keyAt? g i = some (.bound k ty)) : TermAt τ κ g i (.bound k)
  | app (node : keyAt? g i = some (.app f a)) (fn : TermAt τ κ g f ft) (arg : TermAt τ κ g a at') :
    TermAt τ κ g i (.app ft at')
  | lam (node : keyAt? g i = some (.lam d b)) (body : TermAt τ κ g b bt) :
    TermAt τ κ g i (.abs (τ d) bt)

theorem TermAt.later (h : TermAt τ κ g i t) (ext : Extends g g') : TermAt τ κ g' i t := by
  induction h with
  | const read => exact .const (ext.key read)
  | free read => exact .free (ext.key read)
  | bound read => exact .bound (ext.key read)
  | app read _ _ f x => exact .app (ext.key read) f x
  | lam read _ b => exact .lam (ext.key read) b

theorem TermAt.unique (h : TermAt τ κ g i a) (h' : TermAt τ κ g i b) : a = b := by
  induction h generalizing b with
  | const r => cases h' <;> simp_all
  | free r => cases h' <;> simp_all
  | bound r => cases h' <;> simp_all
  | app r f x ihf ihx =>
    cases h' <;> simp_all
    solve_by_elim
  | lam r t ih =>
    cases h' <;> simp_all
    solve_by_elim

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
