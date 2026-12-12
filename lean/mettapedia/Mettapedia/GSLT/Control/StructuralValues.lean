module

public import Mettapedia.GSLT.Control.PatternTerms

/-! # Recursive values of a constructor signature

A declared constructor may require some of its fields to be values. The
judgment describes finite values independently of the order used to visit
these fields. A wildcard leaves its entire subtree uninspected.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.StructuralValues

variable {V : TermView}

/-- A missing head has no value rule. An empty field list is a head value. -/
abbrev Rules (V : TermView) := V.Con → Option (List Nat)

inductive Value (rules : Rules V) : V.Term → Prop where
  | intro {c : V.Con} {args : List V.Term} {fields : List Nat} (declared : rules c = some fields)
      (inside : ∀ i ∈ fields, i < args.length)
      (children : ∀ i (h : i ∈ fields), Value rules (args.get ⟨i,inside i h⟩)) :
      Value rules (V.build c args)

theorem value_build (r : Rules V) (c : V.Con) (args : List V.Term) :
    Value r (V.build c args) ↔ ∃ fields, r c = some fields ∧
      ∀ i ∈ fields, ∃ t, args[i]? = some t ∧ Value r t := by
  constructor
  · intro h
    generalize eq : V.build c args = t at h
    cases h with
    | intro found inside children =>
      have same := congrArg V.view eq
      rw [V.view_build,V.view_build] at same
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
      exact ⟨_,found,fun i h => ⟨_,List.getElem?_eq_getElem (inside i h),children i h⟩⟩
  · rintro ⟨fields,found,children⟩
    have inside i (h : i ∈ fields) : i < args.length := by
      obtain ⟨child,atSlot,_⟩ := children i h
      exact (List.getElem?_eq_some_iff.mp atSlot).choose
    refine .intro found inside (fun i h => ?_)
    obtain ⟨child,atSlot,val⟩ := children i h
    rw [List.getElem?_eq_getElem (inside i h)] at atSlot
    have hi := inside i h
    change Value r args[i]
    rw [Option.some.inj atSlot]
    exact val

def recognizes (r : Rules V) (t : V.Term) : Bool :=
  match _viewed : V.view t with
  | none => false
  | some (c,args) =>
    (r c).any fun fields => fields.all fun i =>
      match _got : args[i]? with
      | none => false
      | some a => recognizes r a
termination_by V.size t
decreasing_by exact V.size_arg _viewed (List.mem_of_getElem? _got)

theorem recognizes_iff (r : Rules V) (t : V.Term) :
    recognizes r t = true ↔ Value r t := by
  rw [recognizes]
  cases viewed : V.view t with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    intro h
    cases h
    simp [V.view_build] at viewed
  | some pair =>
    obtain ⟨c,args⟩ := pair
    rw [← V.build_view viewed, value_build]
    cases hr : r c with
    | none => simp [hr]
    | some fields =>
      simp only [hr,Option.any_some,List.all_eq_true, Option.some.injEq, exists_eq_left']
      apply forall_congr'
      intro i
      apply imp_congr_right
      intro _
      cases got : args[i]? with
      | none => simp
      | some child =>
        simpa [got] using recognizes_iff r child
termination_by V.size t
decreasing_by exact V.size_arg viewed (List.mem_of_getElem? got)

/-- Reordering required fields changes no membership judgment, at any depth. -/
theorem value_mono {r s : Rules V} (change : ∀ c fields, r c = some fields →
    ∃ other, s c = some other ∧ ∀ i ∈ other, i ∈ fields) {t : V.Term} (h : Value r t) :
    Value s t := by
  induction h with
  | @intro c args fields found inside _ ih =>
    obtain ⟨other,decl,sub⟩ := change c fields found
    exact .intro decl (fun i hi => inside i (sub i hi)) (fun i hi => ih i (sub i hi))

theorem head_values [DecidableEq V.Con] (d : Declaration V) (t : V.Term) :
    recognizes (fun c => if c ∈ d.values then some [] else none) t = d.isValue t := by
  rw [recognizes,Declaration.isValue]
  cases V.view t with
  | none => rfl
  | some pair =>
    obtain ⟨c,args⟩ := pair
    by_cases h : c ∈ d.values <;> simp [h]

end Mettapedia.GSLT.Control.StructuralValues
