module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ValueTransitions
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.SharedRewrite

/-! # A reverse index for containment in the actual finite heap

Materialize direct parents once. Querying the table propagates a set of
identities towards the roots; no paths are enumerated. This is a containment
query, not a way to count paths or choose which occurrence to rewrite. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Containment
open Mettapedia.Algorithms.Compression.CompactDag
open KolmogorovComplexity (BinString)

def children (h : Heap) (i : Nat) : List Nat :=
  match h[i]? with | some (.node _ kids) => kids | _ => []

abbrev Index := Array (Finset Nat)
def build (h : Heap) : Index :=
  Array.ofFn fun child : Fin h.length => (Finset.range h.length).filter fun parent => child.val ∈ children h parent

def parents (tab : Index) (child : Nat) := tab[child]?.getD ∅

theorem parents_exact (h : Heap) (parent child : Nat) (hc : child < h.length) :
    parent ∈ parents (build h) child ↔ ∃ (tag : BinString) (kids : List Nat) (k : Nat), h[parent]? = some (.node tag kids) ∧ kids[k]? = some child := by
  simp only [parents,build,Array.getElem?_ofFn,hc,↓reduceDIte,Option.getD_some,
    Finset.mem_filter,Finset.mem_range]
  cases atP : h[parent]? with
  | none => simp [children,atP]
  | some recd =>
    cases recd with
    | leaf bs => simp [children,atP]
    | node tag kids =>
      have lt := (List.getElem?_eq_some_iff.mp atP).choose
      have hk : children h parent = kids := by simp [children,atP]
      simp [hk,lt,List.mem_iff_getElem?]

def layer (tab : Index) (needle : Nat) : Nat → Finset Nat
  | 0 => if needle < tab.size then {needle} else ∅
  | n+1 => let seen := layer tab needle n
           seen ∪ seen.biUnion (parents tab)

private theorem valid_end {h : Heap} {i j : Nat} {p : Path} (hit : follow? h i p = some j) :
    j < h.length := by
  induction p generalizing i with
  | nil =>
    simp only [follow?] at hit; split at hit
    · cases hit; assumption
    · contradiction
  | cons k p ih =>
    cases recd : h[i]? with
    | none => simp [follow?,recd] at hit
    | some r =>
      cases r with
      | leaf => simp [follow?,recd] at hit
      | node tag kids =>
        cases get : kids[k]? with
        | none => simp [follow?,recd,get] at hit
        | some a => exact ih (by simpa [follow?,recd,get] using hit : follow? h a p = some j)

theorem layer_exact (h : Heap) (n i j : Nat) :
    i ∈ layer (build h) j n ↔ ∃ p : Path, p.length ≤ n ∧ follow? h i p = some j := by
  induction n generalizing i with
  | zero =>
    by_cases ok : j < h.length
    · simp [layer,build,ok,follow?]; grind
    · simp [layer,build,ok,follow?]; grind
  | succ n ih =>
    simp only [layer,Finset.mem_union,Finset.mem_biUnion]
    constructor
    · rintro (old | ⟨child,live,parent⟩)
      · obtain ⟨p,hp,atJ⟩ := (ih _).mp old
        exact ⟨p,by omega,atJ⟩
      · obtain ⟨p,hp,atJ⟩ := (ih _).mp live
        have hc : child < h.length := by
          by_contra! beyond
          have out : child ≥ (build h).size := by simpa [build] using beyond
          simp [parents,Array.getElem?_eq_none out] at parent
        obtain ⟨tag,kids,k,rec_,get⟩ := (parents_exact h i child hc).mp parent
        exact ⟨k::p,by simpa using hp,by simp [follow?,rec_,get,atJ]⟩
    · rintro ⟨p,hp,atJ⟩
      cases p with
      | nil => exact .inl ((ih i).mpr ⟨[],Nat.zero_le _,atJ⟩)
      | cons k p =>
        cases recd : h[i]? with
        | none => simp [follow?,recd] at atJ
        | some r =>
          cases r with
          | leaf => simp [follow?,recd] at atJ
          | node tag kids =>
            cases get : kids[k]? with
            | none => simp [follow?,recd,get] at atJ
            | some child =>
              have tail : follow? h child p = some j := by simpa [follow?,recd,get] using atJ
              have hc : child < h.length := by
                cases p with
                | nil => simpa [follow?] using (show (follow? h child []).isSome from by simp [tail])
                | cons a rest =>
                  by_contra! bad
                  simp [follow?,List.getElem?_eq_none bad] at tail
              exact .inr ⟨child,(ih _).mpr ⟨p,by simpa using hp,tail⟩,
                (parents_exact h i child hc).mpr ⟨tag,kids,k,recd,get⟩⟩

private theorem length_bound {h vs} (layout : Layout h vs) {i j : Nat} {p : Path}
    (hit : follow? h i p = some j) : p.length ≤ i := by
  induction p generalizing i with
  | nil => exact Nat.zero_le _
  | cons k p ih =>
    cases recd : h[i]? with
    | none => simp [follow?,recd] at hit
    | some r =>
      cases r with
      | leaf => simp [follow?,recd] at hit
      | node tag kids =>
        cases get : kids[k]? with
        | none => simp [follow?,recd,get] at hit
        | some child =>
          have shorter := layout.earlier recd (List.mem_of_getElem? get)
          have smaller := ih (i := child) (by simpa [follow?,recd,get] using hit)
          simp only [List.length_cons]; omega

def containing {O : Type*} [DecidableEq O] (tab : Index) (roots : Roots O Nat) (needle : Nat) :=
  roots.live.filter fun o => roots.target o ∈ layer tab needle tab.size

theorem containing_exact {O : Type*} [DecidableEq O] (w : World O) (needle : Nat) (o : O) :
    o ∈ containing (build w.heap) w.roots needle ↔
      o ∈ w.roots.live ∧ ∃ p, follow? w.heap (w.roots.target o) p = some needle := by
  rw [containing,Finset.mem_filter,layer_exact]
  have size : (build w.heap).size = w.heap.length := by simp [build]
  rw [size]
  constructor
  · rintro ⟨live,p,_,hit⟩; exact ⟨live,p,hit⟩
  · rintro ⟨live,p,hit⟩
    have bound := w.valid o live
    rw [← w.layout.length_eq] at bound
    exact ⟨live,p,(length_bound w.layout hit).trans bound.le,hit⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Containment
