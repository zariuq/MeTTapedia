module

public import Mettapedia.Machines.ConstraintPropagation.OrderedAnswers
public import Mathlib.Data.Finset.Card

/-!
# Private witnesses in ordered conditional joins

A row can require a witness that does not occur in its head. Other
premises of the proof may mention the same witness. This file gives a
separation criterion for turning each premise into an existence question,
then carries that transformation through ordered resolution and folding.
A second result describes the Boolean dependence of a family and its
individual instances, whichever question occurs first.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.QuantifiedPremises

open DomainProjection VisibleProjection OrderedAnswers

variable {Q A S : Type*} {V : Q → Type*}

structure Premise (V : Q → Type*) where
  scope : Set Q
  law : Law V
  reads : Reads law scope

def support (ps : List (Premise V)) : Set Q := {q | ∃ p ∈ ps, q ∈ p.scope}

def together : List (Premise V) → Law V
  | [] => Set.univ
  | p :: ps => p.law ∩ together ps

def separately (shown : Set Q) : List (Premise V) → Law V
  | [] => Set.univ
  | p :: ps => visible shown p.law ∩ separately shown ps

def Independent (shown : Set Q) (ps : List (Premise V)) : Prop :=
  ps.Pairwise fun p r => Separates V shown p.scope r.scope

theorem member {ps : List (Premise V)} {w : ∀ q, V q} :
    w ∈ together ps ↔ ∀ p ∈ ps, w ∈ p.law := by
  induction ps with
  | nil => simp [together]
  | cons p ps ih => simp [together, ih]

theorem reads_support (ps : List (Premise V)) : Reads (together ps) (support ps) := by
  intro u v ok same
  apply member.mpr
  intro p hp
  apply p.reads (member.mp ok p hp)
  funext i
  exact congrFun same ⟨i.val, p, hp, i.property⟩

theorem private_witnesses {shown : Set Q} {ps : List (Premise V)}
    (apart : Independent shown ps) :
    visible shown (together ps) = separately shown ps := by
  induction ps with
  | nil =>
    apply Set.eq_univ_of_forall
    intro w
    exact ⟨w, Set.mem_univ _, rfl⟩
  | cons p ps ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp apart
    have split : Separates V shown p.scope (support ps) := by
      intro q hq
      obtain ⟨first,r,hr,last⟩ := hq
      exact head r hr q ⟨first,last⟩
    rw [together, separately, visible_inter split p.reads (reads_support ps), ih tail]

/-- Every independently satisfiable row contributes once, in its original
position. An arbitrary number of private witnesses gives no extra copies. -/
theorem ordered_projection (shown : Set Q) (rows : List (A × List (Premise V)))
    (apart : ∀ row ∈ rows, Independent shown row.2) (w : ∀ q, V q) :
    resolve w (rows.map fun row => (row.1, separately shown row.2)) =
      reopen shown (rows.map fun row => (row.1, together row.2)) w := by
  rw [← resolve_visible, List.map_map]
  apply congrArg (resolve w)
  apply List.map_congr_left
  intro row h
  simp only [Function.comp_apply, private_witnesses (apart row h)]

theorem ordered_fold (shown : Set Q) (rows : List (A × List (Premise V)))
    (apart : ∀ row ∈ rows, Independent shown row.2) (w : ∀ q, V q)
    (step : S → A → S) (initial : S) :
    resolve w (retain step initial (rows.map fun row => (row.1, separately shown row.2))) =
      [(reopen shown (rows.map fun row => (row.1, together row.2)) w).foldl step initial] := by
  rw [resolve_fold, ordered_projection shown rows apart]

/-- Negating an existential observation excludes every extension,
including the extensions that were not named by a ground instance. -/
theorem absent (shown : Set Q) (law : Law V) (w : ∀ q, V q) :
    w ∈ (visible shown law)ᶜ ↔ ∀ v ∈ law, ∃ i ∈ shown, v i ≠ w i := by
  classical
  rw [Set.mem_compl_iff, mem_visible]
  simp

section Inventory

variable {F : Type*} [DecidableEq Q]

/-- Count a repeated name only once inside each field. In the union
it also counts only once when two fields refer to the same name. -/
def inventory (names : F → Finset Q) : List F → Finset Q
  | [] => ∅
  | f :: fs => names f ∪ inventory names fs

def counts (names : F → Finset Q) : List F → Nat
  | [] => 0
  | f :: fs => (names f).card + counts names fs

theorem inventory_bound (names : F → Finset Q) (fs : List F) :
    (inventory names fs).card ≤ counts names fs := by
  induction fs with
  | nil => simp [inventory, counts]
  | cons f fs ih =>
    rw [inventory, counts]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

theorem inventory_iff (names : F → Finset Q) (fs : List F) :
    (inventory names fs).card = counts names fs ↔
      fs.Pairwise (fun f g => Disjoint (names f) (names g)) := by
  induction fs with
  | nil => simp [inventory, counts]
  | cons f fs ih =>
    have apart : Disjoint (names f) (inventory names fs) ↔
        ∀ g ∈ fs, Disjoint (names f) (names g) := by
      clear ih
      induction fs with
      | nil => simp [inventory]
      | cons g gs sub => simp [inventory, sub]
    rw [List.pairwise_cons, ← apart, ← ih, inventory, counts,
        ← Finset.card_union_eq_card_add_card]
    have := inventory_bound names fs
    have := Finset.card_union_le (names f) (inventory names fs)
    omega

theorem by_count (shown : Set Q) (ps : List (Premise V))
    (names : Premise V → Finset Q)
    (covers : ∀ p ∈ ps, ∀ i ∈ p.scope, i ∉ shown → i ∈ names p)
    (exactCount : (inventory names ps).card = counts names ps) :
    visible shown (together ps) = separately shown ps := by
  apply private_witnesses
  have pairwise := (inventory_iff names ps).mp exactCount
  induction ps with
  | nil => exact List.Pairwise.nil
  | cons p ps ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp pairwise
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih (fun q h => covers q (List.mem_cons_of_mem _ h)) ?_ tail⟩
    · intro q h i hi privateName
      exact False.elim (Finset.disjoint_left.mp (first q h)
        (covers p List.mem_cons_self i hi.1 privateName)
        (covers q (List.mem_cons_of_mem _ h) i hi.2 privateName))
    · exact (inventory_iff names ps).mpr tail

theorem one_shared_name :
    (inventory id ([{0,1},{1,2}] : List (Finset Nat))).card = 3 ∧
    counts id ([{0,1},{1,2}] : List (Finset Nat)) = 4 := by
  decide

end Inventory

section Family

variable {W I : Type*}

/-- First see a set of individual questions. Then expose the whole family.
Any later instance has to respect the answer to the family question. -/
def family (before : I → Set W) (rest : Set W) : Set W :=
  rest ∪ {w | ∃ i, w ∈ before i}

def later (all : Set W) (instanceSet : Set W) : Set W := all ∩ instanceSet

theorem before_included (before : I → Set W) (rest : Set W) (i : I) :
    before i ⊆ family before rest :=
  fun _ h => .inr ⟨i,h⟩

theorem compatible (before : I → Set W) (rest instanceSet : Set W) :
    later (family before rest) instanceSet ∩ (family before rest)ᶜ = ∅ := by
  exact Set.eq_empty_of_forall_notMem fun _ h => h.2 h.1.1

/-- On every admissible interpretation the guard construction leaves
both the complete family and each later instance unchanged. -/
theorem extension_iff (before : I → Set W) (rest instanceSet : Set W) :
    (family before rest = rest ∧ later (family before rest) instanceSet = instanceSet) ↔
      (∀ i, before i ⊆ rest) ∧ instanceSet ⊆ rest := by
  constructor
  · rintro ⟨h, r⟩
    constructor
    · intro i
      exact h ▸ before_included before rest i
    · rw [h] at r
      intro w hw
      have hBoth : w ∈ later rest instanceSet := by rwa [r]
      exact hBoth.1
  · rintro ⟨h,r⟩
    have same : family before rest = rest := by
      apply Set.Subset.antisymm
      · rintro w (hw | ⟨i,hi⟩)
        · exact hw
        · exact h i hi
      · exact fun _ hw => .inl hw
    exact ⟨same, by rw [same, later, Set.inter_eq_self_of_subset_right r]⟩

/-- A family can have a witness even if one particular instance fails. -/
theorem fresh_witness :
    let row : Bool → Set Bool := fun x => {x}
    false ∈ family row ∅ ∧ false ∉ row true := by
  simp [family]

end Family

/-- Two tests of one private variable can have separate witnesses while
their joint proof has no witness. -/
theorem shared_variable :
    let V := fun _ : Unit => Bool
    let atValue : Bool → Premise V := fun b =>
      ⟨Set.univ, {w | w () = b}, by
        intro u v hu h
        have eq : u () = v () := congrFun h ⟨(), Set.mem_univ _⟩
        exact eq.symm.trans hu⟩
    let tests := [atValue false, atValue true]
    visible ∅ (together tests) = ∅ ∧ separately ∅ tests = Set.univ := by
  intro V atValue tests
  constructor
  · apply Set.eq_empty_of_forall_notMem
    intro w h
    obtain ⟨u, ⟨a,b,_⟩, _⟩ := mem_visible.mp h
    exact Bool.false_ne_true (a.symm.trans b)
  · apply Set.eq_univ_of_forall
    intro w
    exact ⟨mem_visible.mpr ⟨fun _ => false, rfl, by simp⟩,
           mem_visible.mpr ⟨fun _ => true, rfl, by simp⟩, Set.mem_univ _⟩

end Mettapedia.Machines.ConstraintPropagation.QuantifiedPremises
