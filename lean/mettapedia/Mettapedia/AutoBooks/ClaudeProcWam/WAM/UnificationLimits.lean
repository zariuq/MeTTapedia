module

public import Mettapedia.AutoBooks.ClaudeProcWam.WAM.Unification
public import Mathlib.Logic.Relation

/-! Counterexamples separating raw WAM binding from finite-term invariants. -/

namespace Mettapedia.AutoBooks.ClaudeProcWam.WAM.UnificationLimits

/-- One of the child calls made by the depth traversal. The parent is read
through dereferencing, while each child starts at its original heap address. -/
public inductive ImmediateChild (h : Heap) : HeapAddr → HeapAddr → Prop where
  | str (parent slot : HeapAddr) (f : Functor) (i : Nat)
      (root : h.get? (h.deref parent) = some (.str slot))
      (header : h.get? slot = some (.functor f)) (inside : i < f.arity) :
      ImmediateChild h parent (slot + 1 + i)
  | listHead (parent slot : HeapAddr) (root : h.get? (h.deref parent) = some (.lis slot)) :
      ImmediateChild h parent slot
  | listTail (parent slot : HeapAddr) (root : h.get? (h.deref parent) = some (.lis slot)) :
      ImmediateChild h parent (slot + 1)

/-- A finite-term graph forbids nonempty cycles, including one child call
back to the same address. Raw unification need not preserve this property. -/
@[expose] public def StrictChildAcyclic (h : Heap) : Prop :=
  ∀ a, ¬ Relation.TransGen (ImmediateChild h) a a

public theorem termReachable_iff_childPath (h : Heap) (source target : HeapAddr) :
    h.termReachable target source ↔ Relation.ReflTransGen (ImmediateChild h) source target := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl
    | str_subterm b v f i root header inside _ ih =>
      exact .head (.str b v f i root header inside) ih
    | lis_head b v root _ ih => exact .head (.listHead b v root) ih
    | lis_tail b v root _ ih => exact .head (.listTail b v root) ih
  · intro path
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl _
    | head edge _ ih =>
      cases edge with
      | str v f i root header inside => exact .str_subterm _ _ v f i root header inside ih
      | listHead _ root => exact .lis_head _ _ _ root ih
      | listTail v root => exact .lis_tail _ _ v root ih

public theorem StrictChildAcyclic.toLegacy {h : Heap} (safe : StrictChildAcyclic h) :
    h.termAcyclic := by
  intro a ⟨b, ab, ba, different⟩
  have ab' := (Relation.reflTransGen_iff_eq_or_transGen.mp
    ((termReachable_iff_childPath h b a).mp ab)).resolve_left different
  have ba' := (Relation.reflTransGen_iff_eq_or_transGen.mp
    ((termReachable_iff_childPath h a b).mp ba)).resolve_left different.symm
  exact safe a (ba'.trans ab')

/-- A decreasing structural rank bounds depth independently of the size of
the fuel budget. The rank obligation concerns actual child calls. -/
public theorem termDepthAux_le_rank_succ (h : Heap) (rank : HeapAddr → Nat)
    (decreases : ∀ {parent child}, ImmediateChild h parent child → rank child < rank parent)
    (a : HeapAddr) (fuel : Nat) : h.termDepthAux a fuel ≤ rank a + 1 := by
  induction fuel generalizing a with
  | zero => simp [Heap.termDepthAux]
  | succ fuel ih =>
    have childBound {b : HeapAddr} (edge : ImmediateChild h a b) :
        h.termDepthAux b fuel ≤ rank a :=
      Nat.le_trans (ih b) (Nat.succ_le_of_lt (decreases edge))
    cases root : h.get? (h.deref a) with
    | none => simp [Heap.termDepthAux, root]
    | some cell =>
      cases cell with
      | ref => simp [Heap.termDepthAux, root]
      | con => simp [Heap.termDepthAux, root]
      | functor => simp [Heap.termDepthAux, root]
      | lis slot =>
        have lim : max (h.termDepthAux slot fuel) (h.termDepthAux (slot + 1) fuel) ≤ rank a :=
          Nat.max_le.mpr ⟨childBound (.listHead a slot root), childBound (.listTail a slot root)⟩
        simp only [Heap.termDepthAux, root]
        simpa only [Nat.add_comm 1 (rank a)] using Nat.add_le_add_left lim 1
      | str slot =>
        cases header : h.get? slot with
        | none => simp [Heap.termDepthAux, root, header]
        | some entry =>
          cases entry with
          | ref => simp [Heap.termDepthAux, root, header]
          | con => simp [Heap.termDepthAux, root, header]
          | str => simp [Heap.termDepthAux, root, header]
          | lis => simp [Heap.termDepthAux, root, header]
          | functor f =>
            have lim : (List.range f.arity).foldl (fun acc i =>
                max acc (h.termDepthAux (slot + 1 + i) fuel)) 0 ≤ rank a := by
              apply foldl_max_le_bound
              · exact Nat.zero_le _
              · intro i inside
                exact childBound (.str a slot f i root header (List.mem_range.mp inside))
            simp only [Heap.termDepthAux, root, header]
            simpa only [Nat.add_comm 1 (rank a)] using Nat.add_le_add_left lim 1

private theorem rankCompose (rank : HeapAddr → Nat) {source child target : HeapAddr}
    (first : child = source ∨ rank source < rank child)
    (later : target = child ∨ rank child < rank target) :
    target = source ∨ rank source < rank target := by
  rcases first with rfl | first
  · exact later
  · rcases later with rfl | later
    · exact .inr first
    · exact .inr (Nat.lt_trans first later)

/-- The legacy predicate rules out mutual reachability of distinct raw
addresses. A rank can certify it even when a raw child refers to itself. -/
private theorem noMutualOfRank (h : Heap) (rank : HeapAddr → Nat)
    (str : ∀ b v f i, h.get? (h.deref b) = some (.str v) →
      h.get? v = some (.functor f) → i < f.arity →
      v + 1 + i = b ∨ rank b < rank (v + 1 + i))
    (lis : ∀ b v, h.get? (h.deref b) ≠ some (.lis v)) : h.termAcyclic := by
  have oriented {a b : HeapAddr} (path : h.termReachable a b) : a = b ∨ rank b < rank a := by
    induction path with
    | refl => exact .inl rfl
    | str_subterm b v f i hstr hfun hi _ ih =>
      exact rankCompose rank (str b v f i hstr hfun hi) ih
    | lis_head b v hlist _ _ => exact False.elim (lis b v hlist)
    | lis_tail b v hlist _ _ => exact False.elim (lis b v hlist)
  intro a ⟨b, ab, ba, different⟩
  rcases oriented ab with same | ab
  · exact different same
  · rcases oriented ba with same | ba
    · exact different same.symm
    · exact (Nat.not_lt_of_ge (Nat.le_of_lt ba)) ab

private theorem getDerefOutside (h : Heap) (a : HeapAddr) (outside : h.cells.size ≤ a) :
    h.get? (h.deref a) = none := by
  rw [h.deref_of_ge_size a outside]
  exact Array.getElem?_eq_none_iff.mpr outside

private def unary : Functor := ⟨"f", 1⟩
private def aliasLoop : Heap := ⟨#[.str 1, .functor unary, .ref 0]⟩

private theorem aliasLoopView (a : Nat) :
    aliasLoop.get? (aliasLoop.deref a) =
      if a = 0 ∨ a = 2 then some (.str 1)
      else if a = 1 then some (.functor unary) else none := by
  by_cases inside : a < 3
  · have cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> rfl
  · have outside : aliasLoop.cells.size ≤ a := by
      change 3 ≤ a
      omega
    rw [getDerefOutside aliasLoop a outside]
    simp [show a ≠ 0 by omega, show a ≠ 1 by omega, show a ≠ 2 by omega]

private theorem aliasLoopLegacyAcyclic : aliasLoop.termAcyclic := by
  apply noMutualOfRank aliasLoop (fun a => if a = 2 then 1 else 0)
  · intro b v f i atRoot atFunctor hi
    rw [aliasLoopView] at atRoot
    split at atRoot
    next root =>
      have hv : v = 1 := by cases atRoot; rfl
      subst v
      have hf : f = unary := by
        change some (HeapCell.functor unary) = some (HeapCell.functor f) at atFunctor
        cases atFunctor
        rfl
      subst f
      change i < 1 at hi
      have hi0 : i = 0 := by omega
      subst i
      rcases root with rfl | rfl <;> decide
    next => split at atRoot <;> cases atRoot
  · intro b v impossible
    rw [aliasLoopView] at impossible
    split at impossible
    · cases impossible
    · split at impossible <;> cases impossible

/-- A reflexive-transitive reachability test cannot distinguish a zero-step
path from a nonempty return to the same raw address. -/
public theorem legacyAcyclicAllowsStrictCycle :
    ∃ h : Heap, h.termAcyclic ∧ ¬ StrictChildAcyclic h := by
  refine ⟨aliasLoop, aliasLoopLegacyAcyclic, ?_⟩
  intro safe
  exact safe 2 (.single (.str 2 1 unary 0 rfl rfl (by decide)))

/-- A forward, well-formed heap can satisfy the legacy acyclicity predicate
while depth keeps growing through a reference to the current structure. -/
public theorem legacyAcyclicDepthCounterexample :
    ∃ h : Heap, ∃ a : HeapAddr,
      h.forwardPointing ∧ h.termAcyclic ∧ h.wellFormed ∧ 2 ≤ h.cells.size ∧
      ¬ h.termDepthAux a h.cells.size ≤ h.cells.size - 1 := by
  refine ⟨aliasLoop, 2, ?_, aliasLoopLegacyAcyclic, ?_, by decide, by decide⟩
  · intro i inside
    change Nat at i
    change i < 3 at inside
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · exact Nat.zero_lt_one
    · trivial
    · trivial
  · intro i inside
    change Nat at i
    change i < 3 at inside
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · change (1 : Nat) < 3 ∧ (2 : Nat) < 3
      decide
    · trivial
    · exact (by decide : (0 : Nat) < 3)

private def binary : Functor := ⟨"f", 2⟩
private def beforeBind : Heap := ⟨#[.str 1, .functor binary, .ref 2, .ref 2]⟩
private def rawRun : UnifyState := ⟨beforeBind, [0, 2], Trail.empty, 0, false⟩

private theorem beforeBindView (a : Nat) :
    beforeBind.get? (beforeBind.deref a) =
      if a = 0 then some (.str 1) else if a = 1 then some (.functor binary)
      else if a = 2 ∨ a = 3 then some (.ref 2) else none := by
  by_cases inside : a < 4
  · have cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> rfl
  · have outside : beforeBind.cells.size ≤ a := by
      change 4 ≤ a
      omega
    rw [getDerefOutside beforeBind a outside]
    simp [show a ≠ 0 by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega]

private theorem beforeBindAcyclic : beforeBind.termAcyclic := by
  apply noMutualOfRank beforeBind (fun a => if a = 0 then 0 else 1)
  · intro b v f i atRoot _ _
    rw [beforeBindView] at atRoot
    split at atRoot
    next root =>
      have hv : v = 1 := by cases atRoot; rfl
      subst v
      subst b
      right
      simp
    next =>
      split at atRoot
      · cases atRoot
      · split at atRoot <;> cases atRoot
  · intro b v impossible
    rw [beforeBindView] at impossible
    split at impossible
    · cases impossible
    · split at impossible
      · cases impossible
      · split at impossible <;> cases impossible

private theorem rawRunAfterHasCycle : ¬ rawRun.step.heap.termAcyclic := by
  intro acyclic
  have toThree : rawRun.step.heap.termReachable 3 2 :=
    .str_subterm 3 2 1 binary 1 rfl rfl (by decide) (.refl 3)
  have toTwo : rawRun.step.heap.termReachable 2 3 :=
    .str_subterm 2 3 1 binary 0 rfl rfl (by decide) (.refl 2)
  exact acyclic 2 ⟨3, toTwo, toThree, by decide⟩

/-- An initially acyclic two-argument structure can be unified with its
variable successfully, creating a mutually reachable pair of raw addresses. -/
public theorem rawStepAcyclicCounterexample :
    ∃ us : UnifyState, us.heap.wellFormed ∧ us.heap.forwardPointing ∧ us.heap.termAcyclic ∧
      us.heap.chainsDescend ∧ us.pdlValid ∧ us.step.fail = false ∧ ¬ us.step.heap.termAcyclic := by
  refine ⟨rawRun, ?_, ?_, beforeBindAcyclic, ?_, ?_, rfl, rawRunAfterHasCycle⟩
  · intro i inside
    change Nat at i
    change i < 4 at inside
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · change (1 : Nat) < 4 ∧ (3 : Nat) < 4
      decide
    · trivial
    · exact (by decide : (2 : Nat) < 4)
    · exact (by decide : (2 : Nat) < 4)
  · intro i inside
    change Nat at i
    change i < 4 at inside
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact Nat.zero_lt_one
    · trivial
    · trivial
    · trivial
  · intro i inside
    change Nat at i
    change i < 4 at inside
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · exact .inl rfl
    · exact .inr (by decide : (2 : Nat) < 3)
  · intro i member
    simp [rawRun] at member
    rcases member with rfl | rfl <;> decide

end Mettapedia.AutoBooks.ClaudeProcWam.WAM.UnificationLimits
