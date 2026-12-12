module

public import Mettapedia.GSLT.Control.FocusCounterexamples
public import Mettapedia.GSLT.Control.SortedEvaluation

/-! # Sequential focus under statically settled operands -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Focus
open Declaration (FieldContext)

/-- Set the pending bit of every known value to false. -/
def clamp (fixed : List Nat) (pending : Nat → Bool) (i : Nat) := !fixed.contains i && pending i

def specialize (fixed : List Nat) (rows : List FieldContext) : List FieldContext :=
  rows.filterMap fun row =>
    if row.hole ∈ fixed then none else some ⟨row.hole,row.prerequisites.filter (fun i => !fixed.contains i)⟩

private theorem guard_eq (fixed guards : List Nat) (p : Nat → Bool) :
    (guards.filter (fun i => !fixed.contains i)).all (fun i => !p i) = guards.all (fun i => !clamp fixed p i) := by
  rw [List.all_filter]
  apply List.all_congr rfl
  intro i
  unfold clamp
  cases fixed.contains i <;> cases p i <;> rfl

theorem specialized_word (fixed : List Nat) (rows : List FieldContext) (pending : Nat → Bool) :
    offers (specialize fixed rows) pending = offers rows (clamp fixed pending) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    by_cases already : r.hole ∈ fixed
    · simpa [specialize,offers,List.filterMap_cons,already,clamp] using ih
    · simp only [specialize,offers] at ih
      rw [specialize,List.filterMap_cons,ite_eq_right already]
      simp only [offers,List.filterMap_cons,guard_eq]
      simp [clamp,already] at ih ⊢
      rw [ih]

private theorem specialize_regular (fixed) {rows} (orig : Regular rows) : Regular (specialize fixed rows) := by
  intro r inside
  obtain ⟨s,mem,found⟩ := List.mem_filterMap.mp inside
  by_cases prior : s.hole ∈ fixed
  · simp [prior] at found
  · simp [prior] at found; subst r
    exact ⟨fun h => (orig s mem).1 (List.mem_filter.mp h).1,(orig s mem).2.filter _⟩

def RelativeMeaning (fixed : List Nat) (rows : List FieldContext) (order : List Nat) : Prop :=
  ∀ p : Nat → Bool, (∀ i ∈ fixed, p i = false) → offers rows p = (order.find? p).toList

/-- This classification is complete on the cube of readiness assignments
satisfying the supplied settlement facts. The returned order may omit all
fields that are already values. -/
theorem relative_iff (fixed : List Nat) (rows : List FieldContext) (regular : Regular rows) :
    (∃ o, classify (specialize fixed rows) = .sequential o) ↔ ∃ o, RelativeMeaning fixed rows o := by
  rw [serializable_iff _ (specialize_regular fixed regular)]
  constructor
  · rintro ⟨o,good⟩
    refine ⟨o,fun p settled => ?_⟩
    have same : clamp fixed p = p := by
      funext i; by_cases h : i ∈ fixed <;> simp [clamp,h,settled]
    simpa [specialized_word,same] using good p
  · rintro ⟨o,good⟩
    refine ⟨o.filter (fun i => !fixed.contains i),fun p => ?_⟩
    rw [specialized_word,good (clamp fixed p) (by intro i h; simp [clamp,h]),List.find?_filter]
    rfl

section Sorts
variable {V : TermView} [DecidableEq V.Con]

/-- An empty carrier list denotes an opaque sort in SortedTerms. The
nonempty test rules it out even if every listed constructor is a value. -/
def valueSort (sig : SortedSignature V) (d : Declaration V) (s : sig.Sorts) :=
  !(sig.constructors s).isEmpty && (sig.constructors s).all (fun h => decide (h ∈ d.values))

theorem conforming_value {sig : SortedSignature V} {d : Declaration V} {s : sig.Sorts} {t : V.Term}
    (proven : valueSort sig d s = true) (sorted : Conforms sig s t) : d.isValue t = true := by
  cases sorted with
  | unshaped empty _ => simp [valueSort,empty] at proven
  | mk view member _ =>
    rw [d.isValue_of_view view,decide_eq_true_eq]
    simp only [valueSort,Bool.and_eq_true] at proven
    exact of_decide_eq_true (List.all_eq_true.mp proven.2 _ member)

def settledSlots (sig : SortedSignature V) (d : Declaration V) (c : V.Con) : List Nat :=
  (List.range (sig.arguments c).length).filter fun i => ((sig.arguments c)[i]?).any (valueSort sig d)

theorem sorted_settled {sig : SortedSignature V} {d : Declaration V} {c : V.Con} {ts : List V.Term}
    (args : ConformsArgs sig (sig.arguments c) ts) :
    ∀ i ∈ settledSlots sig d c, d.pendingAt ts i = false := by
  intro i member
  obtain ⟨index,cert⟩ := List.mem_filter.mp member
  have bound := List.mem_range.mp index
  have exists_ : i < ts.length := args.length ▸ bound
  have sortAt := List.getElem?_eq_getElem bound
  have termAt := List.getElem?_eq_getElem exists_
  rw [sortAt] at cert
  have value := conforming_value (d := d) cert (ConformsArgs.lookup args i sortAt termAt)
  simp [Declaration.pendingAt,termAt,value]

theorem sorted_word {sig : SortedSignature V} {d : Declaration V} {c : V.Con} {ts : List V.Term}
    (args : ConformsArgs sig (sig.arguments c) ts) {rows : List FieldContext} {order : List Nat}
    (compiled : classify (specialize (settledSlots sig d c) rows) = .sequential order)
    (regular : Regular rows) : offers rows (d.pendingAt ts) = (order.find? (d.pendingAt ts)).toList := by
  have sound := decision_sound _ (specialize_regular (settledSlots sig d c) regular)
  rw [compiled] at sound
  have same : clamp (settledSlots sig d c) (d.pendingAt ts) = d.pendingAt ts := by
    funext i; by_cases h : i ∈ settledSlots sig d c <;> simp [clamp,h,sorted_settled args i]
  simpa [specialized_word,same] using sound.2 (d.pendingAt ts)

end Sorts
end Mettapedia.GSLT.Control.AuthoredEvaluation.Focus
