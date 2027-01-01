module

public import Mettapedia.GSLT.Compilation.BottomUp.ProductPorts
public import Mettapedia.Languages.ProcessCalculi.MORK.OrderedBridgePolling

/-!
# When the MORK product view enumerates the Cartesian product

Suppose the first factor stores nonempty keys at the leaves only,
and has no valueless terminal nodes. The bridge exposes the completed
first key at every join. Consequently its ordered traversal is precisely
concatenation with the **root-valued** version of the second factor.

For either full streams or bags it can replace the nested occurrence
cursor iff the left factor has no entries or the right factor already
contains the empty path. A first consumer can distinguish the same
failure by the length of the very first key. No sortedness assumption
is needed for these order-of-traversal results.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductAdmission

open Mettapedia.OSLF.PathMap.Trie FTrie
open Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling
open Mettapedia.GSLT.Compilation.BottomUp
open Mettapedia.GSLT.Compilation.AnswerSearch.PortUse
open Mettapedia.Machines.Cursor.Polling
open ZipperPolling (Entry)
open ProductCursor (edges graft graftEdges)

inductive Leaves : FTrie Unit → Prop
  | empty : Leaves .empty
  | tip : Leaves (.node (some ()) [])
  | fork {head tail} (children : ∀ c ∈ head::tail, Leaves c.2) :
      Leaves (.node none (head::tail))

def stitched (l r : FTrie Unit) : FTrie Unit :=
  (BridgeProductCursorState.mk l [r] []).snapshotSubspace

def rows (xs ys : List (Entry Unit)) := (xs ×ˢ ys).map ProductPorts.combine

private def lower (b : UInt8) (x : Entry Unit) : Entry Unit := (b::x.1,x.2)

private theorem push_byte (b : UInt8) (xs ys : List (Entry Unit)) :
    rows (xs.map (lower b)) ys = (rows xs ys).map (lower b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [rows,List.map_cons,List.product_cons,List.map_append,List.map_map] at ih ⊢
    rw [ih]
    rfl

private theorem rows_append (xs ys zs : List (Entry Unit)) :
    rows (xs ++ ys) zs = rows xs zs ++ rows ys zs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [rows,List.cons_append,List.product_cons,List.map_append,List.append_assoc] at ih ⊢
    rw [ih]

private theorem branches (cs suffix : ProductCursor.Edges)
    (ih : ∀ c ∈ cs, (graft suffix c.2).entries =
      rows c.2.entries (([],())::entriesChildren suffix)) :
    entriesChildren (graftEdges suffix cs) =
      rows (entriesChildren cs) (([],())::entriesChildren suffix) := by
  induction cs with
  | nil => rfl
  | cons c cs rest =>
    obtain ⟨byte,t⟩ := c
    have top := ih (byte,t) List.mem_cons_self
    have next := rest (fun c h => ih c (List.mem_cons_of_mem _ h))
    change ((graft suffix t).entries.map (lower byte) ++ entriesChildren (graftEdges suffix cs)) =
      rows (t.entries.map (lower byte) ++ entriesChildren cs) _
    rw [top,next,rows_append]
    exact congrArg (· ++ _) (push_byte byte t.entries _).symm

theorem graft_rows {l : FTrie Unit} (coded : Leaves l) (suffix : ProductCursor.Edges) :
    (graft suffix l).entries = rows l.entries (([],())::entriesChildren suffix) := by
  induction coded with
  | empty => rfl
  | tip =>
    have head (ys : List (Entry Unit)) : rows [([],())] ys = ys := by
      simp only [rows,List.product_cons,List.nil_product,List.append_nil,List.map_map]
      exact (List.map_congr_left (g := id) (fun x _ => by rfl)).trans (List.map_id _)
    exact (head _).symm
  | fork _ ih => exact branches _ _ ih

variable {l r : FTrie Unit}

theorem visible (coded : Leaves l) (nonemptyKeys : l.rootVal? = none) (r : FTrie Unit) :
    (stitched l r).entries = rows l.entries (r.withRootValue ()).entries := by
  have e : stitched l r = graft (edges r) l := by
    cases l with
    | empty => rfl
    | node v cs =>
      cases cs with
      | nil =>
        cases coded with
        | tip => cases nonemptyKeys
      | cons => rfl
  rw [e]
  cases r <;> exact graft_rows coded _

def Agrees : Need → List (Entry Unit) → List (Entry Unit) → Prop
  | .bag, xs, ys => xs.Perm ys
  | .first, xs, ys => xs.take 1 = ys.take 1
  | .stream, xs, ys => xs = ys

private theorem tested (view : FTrie Unit) (d : Need) :
    Preserves (ProductPorts.direct l r) (visit view) d ↔
      Agrees d (rows l.entries r.entries) view.entries := by
  rw [ProductPorts.compare,← ProductPorts.flatten,offer,visit]
  cases d
  · rw [Cursor.bag_iff (Snapshot.live _) ZipperPolling.live,List.filter_true]; rfl
  · rw [Cursor.first_iff (Snapshot.live _) ZipperPolling.live,List.filter_true]; rfl
  · rw [Cursor.stream_iff (Snapshot.live _) ZipperPolling.live,List.filter_true]; rfl

private theorem missing_root (empty : r.rootVal? = none) :
    (r.withRootValue ()).entries = ([],()) :: r.entries ∧ ([],()) ∉ r.entries := by
  cases r with
  | empty => exact ⟨rfl,List.not_mem_nil⟩
  | node v cs =>
    obtain rfl : v = none := empty
    exact ⟨rfl,fun hit => entriesChildren_nil_path_absurd cs hit⟩

private theorem extra_root {as bs : List (Entry Unit)} (present : as ≠ [])
    (absent : ([],()) ∉ bs) (d : Need) :
    ¬ Agrees d (rows as bs) (rows as (([],())::bs)) := by
  intro valid
  have longer : (rows as bs).length < (rows as (([],())::bs)).length := by
    simp only [rows,List.length_map,List.length_product,List.length_cons,Nat.mul_succ]
    exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr present)
  cases d with
  | bag => exact (Nat.ne_of_lt longer) (List.Perm.length_eq valid)
  | stream => exact (Nat.ne_of_lt longer) (congrArg List.length valid)
  | first =>
    cases as with
    | nil => exact present rfl
    | cons x xs =>
      cases bs with
      | nil =>
        simp only [Agrees,rows,List.product_nil,List.product_cons,List.map_nil] at valid
        cases valid
      | cons y ys =>
        have same : x.1 ++ y.1 = x.1 ++ [] := congrArg Prod.fst (List.cons.inj valid).1
        have empty := List.append_cancel_left same
        have wrong : y = ([],()) := Prod.ext empty rfl
        exact absent (List.mem_cons.mpr (.inl wrong.symm))

/-- This particular structural view is either correct for every demand
or already wrong at the first key. That dichotomy is special to a
leaf-coded first input. -/
theorem admissible (coded : Leaves l) (nonemptyKeys : l.rootVal? = none)
    (r : FTrie Unit) (d : Need) :
    Preserves (ProductPorts.direct l r) (visit (stitched l r)) d ↔
      l.entries = [] ∨ r.rootVal? = some () := by
  rw [tested,visible coded nonemptyKeys]
  constructor
  · intro ok
    by_cases empty : l.entries = []
    · exact .inl empty
    right
    cases e : r.rootVal? with
    | some u => rfl
    | none =>
      obtain ⟨more,no⟩ := missing_root e
      rw [more] at ok
      exact (extra_root empty no d ok).elim
  · rintro (nil|epsilon)
    · rw [nil]
      cases d <;> exact .refl _
    · have eq : r.withRootValue () = r := by
        cases r with
        | empty => cases epsilon
        | node v cs =>
          obtain rfl : v = some () := epsilon
          rfl
      rw [eq]
      cases d <;> exact .refl _

end Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductAdmission
