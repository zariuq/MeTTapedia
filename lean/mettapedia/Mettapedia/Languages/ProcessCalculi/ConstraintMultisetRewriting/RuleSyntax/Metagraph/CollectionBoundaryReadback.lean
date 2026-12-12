module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OuterCollectionMovement
public import Mathlib.Data.Multiset.MapFold

/-!
# The boundary move on the outer bag

Outside the containing atom, live roots give a multiset of values
with their original multiplicities. Erasure removes one selected
root; insertion adds one new root. Neither observation includes the
rewritten containing atom as a second copy of the moved member.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionBoundaryReadback

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire readWire wire_roundtrip)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Publication

variable {O : Type} [DecidableEq O] {can : Write O → Bool} {s t : Store O}

/-- Observe the other members of the outer space, excluding the
container whose nested collection is being changed. -/
def outside (s : Store O) (container : O) : Multiset Tree :=
  (s.live.erase container).val.map s.label

theorem in_layout {outer host : O} {p : Path} {v : Tree}
    (b : Batch can s [.erase outer,.put (host,p) v] t) :
    outer ∈ s.live ∧ host ∈ s.live.erase outer ∧ t.live = s.live.erase outer ∧
      ∃ rebuilt, Edit (s.label host) p v rebuilt ∧
        t.label = Function.update s.label host rebuilt := by
  cases b with
  | cons _ first more =>
    cases first with
    | erase origin =>
      cases more with
      | cons _ second done =>
        cases second with
        | put hostLive changed =>
          cases done
          exact ⟨origin,hostLive,rfl,_,changed,rfl⟩

theorem out_layout {outer host : O} {p : Path} {v value : Tree}
    (b : Batch can s [.put (host,p) v,.insert outer value] t) :
    host ∈ s.live ∧ outer ∉ s.live ∧ t.live = insert outer s.live ∧
      ∃ rebuilt, Edit (s.label host) p v rebuilt ∧
        t.label = Function.update (Function.update s.label host rebuilt) outer value := by
  cases b with
  | cons _ first more =>
    cases first with
    | put live changed =>
      cases more with
      | cons _ second done =>
        cases second with
        | insert fresh =>
          cases done
          exact ⟨live,fresh,rfl,_,changed,rfl⟩

private theorem written_part {before after value : Tree} {p : Path} (edit : Edit before p value after) :
    part? after p = some value := by
  induction edit with
  | root => rfl
  | child get _ ih =>
    simp [part?,List.getElem?_set_self (List.getElem?_eq_some_iff.mp get).choose,ih]

theorem inward_readback {outer host : O} {p : Path} {v : Tree}
    (b : Batch can s [.erase outer,.put (host,p) v] t) :
    t.read (outer,[]) = none ∧ t.read (host,p) = some v ∧
      outside s host = s.label outer ::ₘ outside t host := by
  obtain ⟨old,live,roots,rebuilt,edit,labels⟩ := in_layout b
  have apart := (Finset.mem_erase.mp live).1
  have nonhost : outer ∈ s.live.erase host := Finset.mem_erase.mpr ⟨Ne.symm apart,old⟩
  have keeps : t.live.erase host = (s.live.erase host).erase outer := by
    rw [roots]
    ext x
    simp only [Finset.mem_erase]
    tauto
  have equal : ((s.live.erase host).erase outer).val.map s.label = outside t host := by
    unfold outside
    rw [keeps,labels]
    apply Multiset.map_congr rfl
    intro x h
    have ne := (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1
    exact (Function.update_of_ne ne rebuilt s.label).symm
  refine ⟨by simp [Store.read,roots],by simp [Store.read,roots,live,labels,written_part edit],?_⟩
  unfold outside at *
  rw [← equal,← Multiset.map_cons]
  exact congrArg (Multiset.map s.label) (Multiset.cons_erase nonhost).symm

theorem outward_readback {outer host : O} {p : Path} {v value : Tree}
    (b : Batch can s [.put (host,p) v,.insert outer value] t) :
    t.read (outer,[]) = some value ∧ t.read (host,p) = some v ∧
      outside t host = value ::ₘ outside s host := by
  obtain ⟨live,fresh,roots,rebuilt,edit,labels⟩ := out_layout b
  have apart : host ≠ outer := fun eq => fresh (eq ▸ live)
  have oldFresh : outer ∉ s.live.erase host := fun h => fresh (Finset.mem_of_mem_erase h)
  have keeps : t.live.erase host = insert outer (s.live.erase host) := by
    rw [roots]
    ext x
    simp only [Finset.mem_erase,Finset.mem_insert]
    by_cases same : x = outer
    · simp [same,Ne.symm apart]
    · simp [same]
  refine ⟨by simp [Store.read,roots,labels,part?],?_,?_⟩
  · have present : host ∈ t.live := by rw [roots]; exact Finset.mem_insert_of_mem live
    simp [Store.read,present,labels,Function.update_of_ne apart,written_part edit]
  · unfold outside
    rw [keeps,Finset.insert_val_of_notMem oldFresh,Multiset.map_cons,labels,Function.update_self]
    congr 1
    apply Multiset.map_congr rfl
    intro x h
    have notRoot : x ≠ outer := fun same => fresh (Finset.mem_of_mem_erase (same ▸ h))
    have notHost := (Finset.mem_erase.mp h).1
    rw [Function.update_of_ne notRoot,Function.update_of_ne notHost]

theorem no_self_insertion {outer : O} {p : Path} {v : Tree} :
    ¬ Batch can s [.erase outer,.put (outer,p) v] t := by
  intro b
  exact (Finset.mem_erase.mp (in_layout b).2.1).1 rfl

theorem no_occupied_export {outer host : O} {p : Path} {v value : Tree}
    (occupied : outer ∈ s.live) :
    ¬ Batch can s [.put (host,p) v,.insert outer value] t :=
  fun b => (out_layout b).2.1 occupied

/-- At bag endpoints an identity transfer conserves the aggregate
bag, without comparing root and inner occurrence IDs or flattening
the enclosing atom. -/
theorem whole_bag_inward {outer host : O} {p : Path} (value : Pattern) (xs : List Pattern)
    (label : s.label outer = wire value)
    (b : Batch can s [.erase outer,.put (host,p) (wire (.collection .hashBag (value::xs) none))] t) :
    outside s host + (xs : Multiset Pattern).map wire =
      outside t host + ((value::xs : List Pattern) : Multiset Pattern).map wire := by
  change outside s host + (xs : Multiset Pattern).map wire =
    outside t host + (value ::ₘ (xs : Multiset Pattern)).map wire
  rw [(inward_readback b).2.2,label,Multiset.map_cons,Multiset.cons_add,Multiset.add_cons]

theorem whole_bag_outward {outer host : O} {p : Path} (key value : Pattern) (xs rest : List Pattern)
    (origin : CollectionMovement.MemberId)
    (picked : ⟨origin,value,Pattern.collection .hashBag rest none⟩ ∈
      CollectionMovement.take (.collection .hashBag xs none) (.member key))
    (b : Batch can s [.put (host,p) (wire (.collection .hashBag rest none)),.insert outer (wire value)] t) :
    outside s host + (xs : Multiset Pattern).map wire =
      outside t host + (rest : Multiset Pattern).map wire := by
  have partition := congrArg (Multiset.map wire) (CollectionMovement.bag_conserves xs key value rest origin picked)
  rw [(outward_readback b).2.2,partition,Multiset.map_cons,Multiset.cons_add,Multiset.add_cons]

/-- Reference observer, not a way to implement a move. Its two bag
pieces are the reached inner members and the other outer members. -/
def combinedBag (s : Store O) (port : Address O) : Option (Multiset Tree) := do
  let node ← s.read port
  let some (.collection .hashBag xs none) := readWire node | none
  return outside s port.1 + (xs : Multiset Pattern).map wire

theorem observed_inward {outer host : O} {p : Path} (value : Pattern) (xs : List Pattern)
    (label : s.label outer = wire value)
    (there : s.read (host,p) = some (wire (.collection .hashBag xs none)))
    (b : Batch can s [.erase outer,.put (host,p) (wire (.collection .hashBag (value::xs) none))] t) :
    combinedBag s (host,p) = some (outside s host + (xs : Multiset Pattern).map wire) ∧
      combinedBag t (host,p) = combinedBag s (host,p) := by
  have reached := (inward_readback b).2.1
  simp only [combinedBag,there,reached,Option.bind_eq_bind,Option.bind_some,wire_roundtrip]
  exact ⟨rfl,congrArg some (whole_bag_inward value xs label b).symm⟩

theorem observed_outward {outer host : O} {p : Path} (key value : Pattern) (xs rest : List Pattern)
    (origin : CollectionMovement.MemberId)
    (picked : ⟨origin,value,Pattern.collection .hashBag rest none⟩ ∈
      CollectionMovement.take (.collection .hashBag xs none) (.member key))
    (there : s.read (host,p) = some (wire (.collection .hashBag xs none)))
    (b : Batch can s [.put (host,p) (wire (.collection .hashBag rest none)),.insert outer (wire value)] t) :
    combinedBag s (host,p) = some (outside s host + (xs : Multiset Pattern).map wire) ∧
      combinedBag t (host,p) = combinedBag s (host,p) := by
  have reached := (outward_readback b).2.1
  simp only [combinedBag,there,reached,Option.bind_eq_bind,Option.bind_some,wire_roundtrip]
  exact ⟨rfl,congrArg some (whole_bag_outward key value xs rest origin picked b).symm⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionBoundaryReadback
