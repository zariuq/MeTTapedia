module

public import Mettapedia.Machines.OccupancyGrowth
public import Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness

/-!
# Occupancy of the HOLR replay tables

A failed output occupies an identifier but contributes no object.
It may subsequently be dropped. A dropped or future reference is
not droppable. The permission to use a cell and the maintained
occupancy bit are proved equivalent for allocated identifiers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.HOLLight.ReplayOccupancy

open Mettapedia.Machines.SparseOccupancy
open RuleModulePrimitives RuleModuleKernelSoundness

def live : Cell → Bool
  | .ok _ => true
  | _ => false

def slots (t : Table) : Flags := fun i => live (tableGet t (enc i))

def objects (t : Table) (i : Nat) : Option Obj :=
  match tableGet t (enc i) with
  | .ok obj => some obj
  | _ => none

def fullScan (t : Table) := (List.range (val t.next)).filterMap (objects t)

/-- Every nonempty trie path denotes an allocated canonical numeral.
A noncanonical digit path with the same numerical value would otherwise
alias the slot without being the same HOLR identifier. -/
structure Tracks (x : Index) (t : Table) : Prop where
  next : Canon t.next
  scope : ∀ i, tableGet t i ≠ .none → Canon i ∧ val i < val t.next
  index : x.Valid (val t.next) (slots t)

namespace Tracks

variable {x : Index} {t : Table} {i : BNat}

theorem init : Tracks (Index.empty 0) emptyTable := by
  refine ⟨.nz,?_,?_⟩
  · intro j
    simp [emptyTable,tableGet,trieGet]
  · have zero : slots emptyTable = fun _ => false := by
      funext j
      simp [slots,emptyTable,tableGet,trieGet,live]
    rw [zero]
    exact Index.start _

theorem mem (h : Tracks x t) (i : Nat) :
    i ∈ x.scan (val t.next) ↔ vUse t (enc i) = .valid := by
  rw [Index.mem h.index.correct]
  have hit : i < val t.next ∧ slots t i = true ↔ slots t i = true :=
    ⟨And.right,fun a => ⟨h.index.clear i a,a⟩⟩
  rw [hit]
  simp only [slots,vUse]
  cases tableGet t (enc i) <;> simp [live]

theorem roots (h : Tracks x t) :
    (x.scan (val t.next)).filterMap (objects t) = fullScan t := by
  rw [Index.exact_scan h.index.correct,reference,fullScan]
  induction List.range (val t.next) with
  | nil => rfl
  | cons i _ ih =>
    rw [List.filter_cons]
    have seen : slots t i = true ↔ (objects t i).isSome := by
      unfold slots objects
      cases tableGet t (enc i) <;> simp [live]
    by_cases active : slots t i
    · simp [active,List.filterMap_cons,ih]
    · have off : objects t i = none :=
        Option.not_isSome_iff_eq_none.mp (mt seen.mpr active)
      simp [active,off,ih]

theorem put (h : Tracks x t) (c : Cell) :
    Tracks (x.push (val t.next) (live c)) (tablePut t c) := by
  refine ⟨canon_natInc h.next,?_,?_⟩
  · intro j nz
    rw [tableGet_tablePut] at nz
    change Canon j ∧ val j < val (natInc t.next)
    rw [val_natInc]
    split at nz
    · rename_i eq
      subst j
      exact ⟨h.next,Nat.lt_succ_self _⟩
    · obtain ⟨canonical,old⟩ := h.scope _ nz
      exact ⟨canonical,Nat.lt_succ_of_lt old⟩
  · have eq : slots (tablePut t c) = Function.update (slots t) (val t.next) (live c) := by
      funext j
      rw [slots,tableGet_tablePut]
      by_cases endAt : j = val t.next
      · simp [endAt,enc_val h.next]
      · have diff : t.next ≠ enc j :=
          fun same => endAt ((val_enc j).symm.trans (congrArg val same.symm))
        rw [ite_eq_right diff,Function.update_of_ne endAt]
        rfl
    change Index.Valid _ (val (natInc t.next)) _
    rw [val_natInc,eq]
    exact h.index.push _

theorem drop (h : Tracks x t) (ok : vDrop t i = .valid) :
    Tracks (x.set (val i) false) (tableSet t i .dropped) := by
  have allocated : tableGet t i ≠ .none := by
    intro future
    rw [vDrop,future] at ok
    contradiction
  obtain ⟨canonical,bound⟩ := h.scope i allocated
  refine ⟨h.next,?_,?_⟩
  · intro j nz
    rw [tableGet_tableSet] at nz
    split at nz
    · rename_i eq
      subst j
      exact ⟨canonical,bound⟩
    · exact h.scope _ nz
  · have eq : slots (tableSet t i .dropped) = Function.update (slots t) (val i) false := by
      funext j
      rw [slots,tableGet_tableSet]
      by_cases same : j = val i
      · simp [same,enc_val canonical,live]
      · have diff : i ≠ enc j :=
          fun hit => same ((val_enc j).symm.trans (congrArg val hit.symm))
        rw [ite_eq_right diff,Function.update_of_ne same]
        rfl
    rw [eq]
    exact h.index.overwrite bound false

end Tracks

end Mettapedia.Languages.HOLLight.ReplayOccupancy
