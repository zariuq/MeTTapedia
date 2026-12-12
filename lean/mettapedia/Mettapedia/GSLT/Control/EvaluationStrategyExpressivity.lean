module

public import Mettapedia.GSLT.Control.AuthoredEvaluationStrategy

/-! # What value heads and ordered strict slots can express -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.Declaration
variable {V : TermView} [DecidableEq V.Con]

/-- A value predicate has an ordered-slot declaration exactly when it is
false on uninspected leaves, constant on the arguments of every constructor,
and true at finitely many constructor heads. The strict rows may be omitted. -/
theorem value_heads_iff (value : V.Term → Bool) :
    (∃ d : Declaration V, d.WellFormed ∧ ∀ t, d.isValue t = value t) ↔
      (∀ t, V.view t = none → value t = false) ∧
      (∀ c args, value (V.build c args) = value (V.build c [])) ∧
      ∃ heads : List V.Con, ∀ c, value (V.build c []) = decide (c ∈ heads) := by
  constructor
  · rintro ⟨d,_,agrees⟩
    refine ⟨fun t unseen => ?_,fun c args => ?_,d.values,fun c => ?_⟩
    · simp [←agrees,isValue,unseen]
    · simp [←agrees,isValue_build]
    · rw [←agrees,isValue_build]
  · rintro ⟨leaf,head,heads,support⟩
    refine ⟨⟨heads,fun _ => []⟩,⟨fun _ => .nil,fun _ _ => rfl⟩,?_⟩
    intro t
    cases seen : V.view t with
    | none => simp [isValue,seen,leaf t seen]
    | some node =>
      obtain ⟨c,args⟩ := node
      rw [←V.build_view seen,isValue_build,head,support]

/-- Replacing arguments by others with the same value bits preserves the
first outstanding strict slot, for every authored order. -/
theorem same_demand (d : Declaration V) (c : V.Con) (as bs : List V.Term)
    (same : as.map d.isValue = bs.map d.isValue) :
    (d.strict c).findIdx? (d.pendingAt as) = (d.strict c).findIdx? (d.pendingAt bs) := by
  have eq : d.pendingAt as = d.pendingAt bs := by
    funext q
    have bits := congrArg (fun xs : List Bool => xs[q]?) same
    simp only [List.getElem?_map] at bits
    unfold pendingAt
    cases a : as[q]? <;> cases b : bs[q]? <;> simp [a,b] at bits ⊢
    exact bits
  rw [eq]

/-- The same Pair constructor cannot return immediately on one argument
pair and suspend on another by a declaration of value heads alone. -/
theorem pair_value_boundary (d : Declaration V) (pair : V.Con) (v work : V.Term) :
    ¬ (d.isValue (V.build pair [v,v]) = true ∧ d.isValue (V.build pair [v,work]) = false) := by
  simp [isValue_build]

/-- A one-hole clause may focus its field when every prerequisite is a value
and the hole still requires evaluation. Other fields are unrestricted. -/
structure FieldContext where
  hole : Nat
  prerequisites : List Nat
  deriving Repr, DecidableEq

def fieldContexts (before : List Nat) : List Nat → List FieldContext
  | [] => []
  | q :: qs => ⟨q,before⟩ :: fieldContexts (before ++ [q]) qs

def FieldContext.active (pending : Nat → Bool) (row : FieldContext) : Prop :=
  pending row.hole = true ∧ ∀ i ∈ row.prerequisites, pending i = false

private theorem contexts_from (pending : Nat → Bool) (before order : List Nat) (q : Nat) :
    (∃ row ∈ fieldContexts before order, row.hole = q ∧ row.active pending) ↔
      (∀ i ∈ before, pending i = false) ∧ order.find? pending = some q := by
  induction order generalizing before with
  | nil => simp [fieldContexts]
  | cons i rest ih =>
    simp only [fieldContexts,List.mem_cons,exists_eq_or_imp,ih,List.find?_cons]
    cases atI : pending i
    · simp [FieldContext.active,atI]
      intro _
      exact ⟨fun h j mem => h j (Or.inl mem),fun h j mem => mem.elim (h j) (fun eq => eq ▸ atI)⟩
    · simp [FieldContext.active,atI,and_comm]
      intro _ all_
      have impossible := atI.symm.trans (all_ i (Or.inr rfl))
      cases impossible


/-- On well-sorted fixed-arity terms, interpret pending at a field as the
negation of its value bit. The generated one-hole contexts authorize exactly
the first pending field in the source order. -/
theorem contexts_exact (pending : Nat → Bool) (order : List Nat) (q : Nat) :
    (∃ row ∈ fieldContexts [] order, row.hole = q ∧ row.active pending) ↔ order.find? pending = some q := by
  simpa only [List.not_mem_nil,false_implies,implies_true,true_and] using contexts_from pending [] order q

end Mettapedia.GSLT.Control.Declaration
