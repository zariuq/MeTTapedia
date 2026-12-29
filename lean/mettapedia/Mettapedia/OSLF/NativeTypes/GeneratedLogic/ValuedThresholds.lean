module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ValuedTranslation
public import Mathlib.Data.List.Sublists

/-!
# Boolean tables for finite truth lattices

A truth value is represented by its principal lower set. A positive
table is a disjunction of rows of threshold demands. Each row for an
operation selects one input threshold per argument. The separate join
table can combine several possible thresholds into a new one. This
last operation is essential on lattices with incomparable elements.

The two tables are computed using a finite listing of candidate values.
Their Boolean meanings do not invoke the original operations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued

universe u v w z a b

abbrev Bits (V : Type a) := V → Prop
abbrev Gate (V : Type a) [Preorder V] (k : ℕ) := (Fin k → V) →o V
abbrev Table (V : Type a) (k : ℕ) := V → List (Fin k → V)
abbrev Joins (V : Type a) := V → List (List V)

variable {V : Type a} {k : ℕ}

def cut [Preorder V] (v : V) : Bits V := fun t => t ≤ v

theorem cut_le [Preorder V] (a b : V) : cut a ≤ cut b ↔ a ≤ b :=
  ⟨fun h => h a le_rfl,fun h _ p => le_trans p h⟩

theorem cut_injective [PartialOrder V] : Function.Injective (cut : V → Bits V) :=
  fun _ _ h => le_antisymm ((cut_le _ _).mp h.le) ((cut_le _ _).mp h.ge)

def tuples (values : List V) : (k : ℕ) → List (Fin k → V)
  | 0 => [Fin.elim0]
  | k+1 => values.flatMap fun head => (tuples values k).map (Fin.cons head)

theorem mem_tuples {values : List V} (cover : ∀ v, v ∈ values) (t : Fin k → V) :
    t ∈ tuples values k := by
  induction k with
  | zero => exact List.mem_singleton.mpr (funext fun i => i.elim0)
  | succ k ih =>
    rw [tuples]
    exact List.mem_flatMap.mpr ⟨_,cover (t 0),List.mem_map.mpr ⟨_,ih (Fin.tail t),Fin.cons_self_tail t⟩⟩

def table [Preorder V] [DecidableLE V] (values : List V) (k : ℕ) (g : Gate V k) : Table V k :=
  fun t => (tuples values k).filter (fun row => decide (t ≤ g row))

def read (rows : Table V k) : (Fin k → Bits V) →o Bits V where
  toFun bits t := ∃ row ∈ rows t, ∀ i, bits i (row i)
  monotone' := by
    rintro a b le t ⟨r,mem,all⟩
    exact ⟨r,mem,fun i => le i _ (all i)⟩

theorem read_table [Preorder V] [DecidableLE V] {values : List V} (cover : ∀ v, v ∈ values)
    (g : Gate V k) (v : Fin k → V) :
    read (table values k g) (cut ∘ v) = cut (g v) := by
  funext t
  apply propext
  constructor
  · rintro ⟨row,present,below⟩
    exact le_trans (of_decide_eq_true (List.mem_filter.mp present).2) (g.monotone below)
  · intro yes
    exact ⟨v,List.mem_filter.mpr ⟨mem_tuples cover _,decide_eq_true yes⟩,fun _ => le_rfl⟩

def joinList [SemilatticeSup V] [OrderBot V] (vs : List V) : V := vs.foldr (· ⊔ ·) ⊥

theorem joinList_le [SemilatticeSup V] [OrderBot V] (vs : List V) (u : V) :
    joinList vs ≤ u ↔ ∀ v ∈ vs, v ≤ u := by
  induction vs with
  | nil => simp [joinList]
  | cons v vs ih =>
    change v ⊔ joinList vs ≤ u ↔ _
    rw [sup_le_iff,ih,List.forall_mem_cons]

def joins [SemilatticeSup V] [OrderBot V] [DecidableLE V] (values : List V) : Joins V :=
  fun t => values.sublists.filter (fun row => decide (t ≤ joinList row))

def close (J : Joins V) : Bits V →o Bits V where
  toFun bits t := ∃ row ∈ J t, ∀ v ∈ row, bits v
  monotone' := by
    rintro a b le t ⟨row,h,all⟩
    exact ⟨row,h,fun v mem => le _ (all v mem)⟩

variable [CompleteLattice V]

noncomputable def decode (bits : Bits V) : V := sSup {v | bits v}

theorem decode_cut (v : V) : decode (cut v) = v :=
  le_antisymm (sSup_le fun _ h => h) (le_sSup (s := {x | cut v x}) le_rfl)

theorem adjunction : GaloisConnection (decode : Bits V → V) cut := by
  intro b v
  exact ⟨fun h _ known => le_trans (le_sSup (s := {x | b x}) known) h,
    fun h => sSup_le fun x mem => h x mem⟩

variable [DecidableLE V] {values : List V}

/-- Even an arbitrary Boolean register is sent to a coherent cut. -/
theorem close_eq (cover : ∀ v, v ∈ values) (bits : Bits V) :
    close (joins values) bits = cut (decode bits) := by
  classical
  funext t
  apply propext
  constructor
  · rintro ⟨row,mem,all⟩
    have le : t ≤ joinList row := of_decide_eq_true (List.mem_filter.mp mem).2
    exact le_trans le ((joinList_le _ _).mpr fun v h => le_sSup (s := {v | bits v}) (all v h))
  · intro le
    let row := values.filter (fun v => decide (bits v))
    have top : decode bits ≤ joinList row := by
      apply sSup_le
      intro v known
      exact (joinList_le _ _).mp le_rfl v (List.mem_filter.mpr ⟨cover v,decide_eq_true known⟩)
    exact ⟨row,List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist,
      decide_eq_true (le_trans le top)⟩,fun _ h => of_decide_eq_true (List.mem_filter.mp h).2⟩

theorem close_cut (cover : ∀ v, v ∈ values) (v : V) :
    close (joins values) (cut v) = cut v := by rw [close_eq cover,decode_cut]

theorem close_idempotent (cover : ∀ v, v ∈ values) (bits : Bits V) :
    close (joins values) (close (joins values) bits) = close (joins values) bits := by
  rw [close_eq cover bits,close_cut cover]

/-- Boolean union followed by the finite join table represents any
supremum, even when the index type is infinite or empty. -/
theorem close_union (cover : ∀ v, v ∈ values) {I : Type*} (p : I → V) :
    close (joins values) (fun u => ∃ i, u ≤ p i) = cut (⨆ i, p i) := by
  rw [close_eq cover]
  apply congrArg cut
  apply le_antisymm
  · apply sSup_le
    rintro u ⟨i,le⟩
    exact le_trans le (le_iSup p i)
  · apply iSup_le
    intro i
    exact le_sSup (s := {u | ∃ i, u ≤ p i}) ⟨i,le_rfl⟩

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued
