module

public import Mettapedia.Machines.Refocusing

/-!
# Evaluation declarations: strict positions, evaluation contexts and the refocused frame machine

An evaluation declaration `(evaluation (values V …) (strict C I …) …)` reads a language's rewrite rules as
contractions at the root of a term and says where evaluation proceeds. A term headed by a declared value constructor is
a value. A strict constructor's declared argument positions are evaluated in the declared order, each once every
position before it in that order holds a value. Each declaration is one point of this family of evaluation orders:
call by value left to right or right to left, call by name, and short circuit are the same theory at different strict
position lists.

* `Lowered`: the rules a declaration elaborates to. Root rules are guarded by values at the strict positions, and each
  strict position has a congruence rule guarded by values at the positions before it.
* `lowered_iff_closure` (**Theorem 1**): for a well-formed declaration (no repeated strict position, no strict value
  constructor), the elaborated rules are the evaluation-context closure of the guarded root rules, where an evaluation
  context is a path of licensed frames.
* `signature`, `traversal`, `strategy`: the declaration as an instance of `Machines.Refocusing`. A licensed frame is a
  strict constructor with a hole at one of its strict positions and values at the positions before it. A frame keeps
  its other arguments as they are, so it may carry binders, and its hole may have another sort than its result.
  Inspection and resumption are the flat machine's focus, step-to-the-next-position and finish decisions. A finished
  term is a redex, contracted in place by the ordered rules, as a lazy constructor is.
* `credits`: search credits for the traversal, so administration cannot diverge.
* `decompose`, `unique`: the reduction semantics' own decomposition, by recursion on the term. It focuses on the first
  strict position, in evaluation order, whose argument is no value, independently of the machine. It satisfies the
  unique-decomposition laws against the traversal.
* `blockSimulation`, `outcomes` (**Theorem 2**): the ordered branching frame machine is a block simulation of the
  reduction semantics, and at every fuel their answers, faults and unmatched redexes agree in order and multiplicity.
  `source_step_iff`: when no root rule rewrites a value, the reduction semantics' successors are exactly the
  elaborated rules'.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control

open Mettapedia.Machines.Refocusing

/-- **A term structure**: a term is a constructor applied to a list of arguments, or a leaf a declaration does not
inspect (a variable, a binder). A constructor and its arguments determine the term, and each argument is smaller. -/
structure TermView where
  Term : Type
  Con : Type
  build : Con → List Term → Term
  view : Term → Option (Con × List Term)
  view_build : ∀ c args, view (build c args) = some (c, args)
  build_view : ∀ {t : Term} {c : Con} {args : List Term}, view t = some (c, args) → build c args = t
  size : Term → Nat
  size_arg : ∀ {t : Term} {c : Con} {args : List Term} {a : Term}, view t = some (c, args) → a ∈ args →
    size a < size t

/-- **Constructor trees** over constructors `Op`, with de Bruijn variables as leaves. -/
inductive ConTree (Op : Type) where
  | node (op : Op) (args : List (ConTree Op))
  | var (index : Nat)

theorem ConTree.size_arg {Op : Type} {op : Op} {args : List (ConTree Op)} {a : ConTree Op} (member : a ∈ args) :
    sizeOf a < sizeOf (ConTree.node op args) := by
  have := List.sizeOf_lt_of_mem member
  simp only [ConTree.node.sizeOf_spec]
  omega

/-- The term structure of constructor trees. -/
noncomputable abbrev TermView.ofConTree (Op : Type) : TermView where
  Term := ConTree Op
  Con := Op
  build := .node
  view
    | .node op args => some (op, args)
    | .var _ => none
  view_build _ _ := rfl
  build_view {t} {_} {_} viewed := by
    cases t with
    | node op args => cases viewed; rfl
    | var _ => cases viewed
  size := sizeOf
  size_arg {t} {_} {_} {_} viewed member := by
    cases t with
    | node op args => cases viewed; exact ConTree.size_arg member
    | var _ => cases viewed

/-- **An evaluation declaration** over a term structure: the value constructors, and each constructor's strict
argument positions in evaluation order (none for a lazy constructor). -/
structure Declaration (V : TermView) where
  values : List V.Con
  strict : V.Con → List Nat

namespace Declaration

variable {V : TermView} [DecidableEq V.Con] (d : Declaration V)

/-- **A well-formed declaration**: no strict position is repeated, and no value constructor is strict. -/
structure WellFormed : Prop where
  nodup : ∀ c, (d.strict c).Nodup
  valuesLazy : ∀ c ∈ d.values, d.strict c = []

/-- A value: a term headed by a declared value constructor. -/
def isValue (t : V.Term) : Bool :=
  match V.view t with
  | some (c, _) => decide (c ∈ d.values)
  | none => false

theorem isValue_of_view {t : V.Term} {c : V.Con} {args : List V.Term} (viewed : V.view t = some (c, args)) :
    d.isValue t = decide (c ∈ d.values) := by
  simp [isValue, viewed]

theorem isValue_build (c : V.Con) (args : List V.Term) : d.isValue (V.build c args) = decide (c ∈ d.values) :=
  d.isValue_of_view (V.view_build c args)

/-- **Ready**: every strict argument holds a value. -/
def Ready (t : V.Term) : Prop :=
  ∀ c args, V.view t = some (c, args) → ∀ q ∈ d.strict c, ∃ v, args[q]? = some v ∧ d.isValue v = true

/-! ## Frames -/

/-- A constructor with a hole among its arguments, at the `index`-th position of its evaluation order. -/
structure Slot (V : TermView) where
  con : V.Con
  index : Nat
  before : List V.Term
  after : List V.Term

/-- The term with the hole filled. -/
def Slot.plug {V : TermView} (f : Slot V) (t : V.Term) : V.Term := V.build f.con (f.before ++ t :: f.after)

/-- The arguments of a slot at the positions other than its hole. -/
def Slot.argument {V : TermView} (f : Slot V) (q : Nat) : Option V.Term :=
  if q < f.before.length then f.before[q]? else if q = f.before.length then none
  else f.after[q - (f.before.length + 1)]?

/-- Away from the hole, a slot's argument is the filled term's argument, whatever fills the hole. -/
theorem Slot.argument_eq {V : TermView} (f : Slot V) {q : Nat} (apart : q ≠ f.before.length) (t : V.Term) :
    f.argument q = (f.before ++ t :: f.after)[q]? := by
  unfold Slot.argument
  by_cases below : q < f.before.length
  · simp [below, List.getElem?_append_left below]
  · simp only [below, apart, ↓reduceIte]
    rw [List.getElem?_append_right (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, q = f.before.length + (k + 1) := ⟨q - f.before.length - 1, by omega⟩
    simp only [show f.before.length + (k + 1) - f.before.length = k + 1 by omega, List.getElem?_cons_succ]
    congr 1
    omega

variable {d}

/-- **A licensed frame**: its hole is the `index`-th strict position of its constructor, and every earlier strict
position holds a value. -/
def Licensed (f : Slot V) : Prop :=
  (d.strict f.con)[f.index]? = some f.before.length ∧
    ∀ i < f.index, ∀ q, (d.strict f.con)[i]? = some q → ∃ v, f.argument q = some v ∧ d.isValue v = true

/-! ### Deciding readiness and licensing -/

variable (d)

/-- Readiness as a computation. -/
def readyB (t : V.Term) : Bool :=
  match V.view t with
  | none => true
  | some (c, args) => (d.strict c).all fun q => (args[q]?).any d.isValue

/-- Licensing as a computation. -/
def licensedB (f : Slot V) : Bool :=
  decide ((d.strict f.con)[f.index]? = some f.before.length) &&
    ((d.strict f.con).take f.index).all fun q => (f.argument q).any d.isValue

variable {d}

theorem any_isValue {o : Option V.Term} : o.any d.isValue = true ↔ ∃ v, o = some v ∧ d.isValue v = true := by
  cases o <;> simp

theorem ready_iff {t : V.Term} : d.Ready t ↔ d.readyB t = true := by
  unfold Ready readyB
  cases viewed : V.view t with
  | none => simp
  | some pair =>
      obtain ⟨c, args⟩ := pair
      simp only [Option.some.injEq, Prod.mk.injEq, List.all_eq_true, any_isValue]
      constructor
      · exact fun ready => ready c args ⟨rfl, rfl⟩
      · rintro settled c' args' ⟨rfl, rfl⟩
        exact settled

theorem licensed_iff {f : Slot V} : Licensed (d := d) f ↔ d.licensedB f = true := by
  unfold Licensed licensedB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, any_isValue, List.mem_take_iff_getElem]
  refine and_congr_right fun _ => ⟨fun earlier q ⟨i, bound, at'⟩ => ?_, fun settled i below q at' => ?_⟩
  · exact earlier i (lt_of_lt_of_le bound (Nat.min_le_left _ _)) q (by rw [← at']; simp)
  · obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp at'
    exact settled _ ⟨i, Nat.lt_min.mpr ⟨below, bound⟩, rfl⟩

instance (t : V.Term) : Decidable (d.Ready t) := decidable_of_iff _ ready_iff.symm

instance (f : Slot V) : Decidable (Licensed (d := d) f) := decidable_of_iff _ licensed_iff.symm

variable (d)

/-- **The refocusing signature of a declaration**: one kind (sorts are carried by the terms), licensed frames, values
and redexes: terms that are no value and whose strict arguments are values. -/
def signature : Signature where
  Term := V.Term
  Kind := Unit
  Frame _ _ := {f : Slot V // Licensed (d := d) f}
  Value _ := {t : V.Term // d.isValue t = true}
  Redex _ := {t : V.Term // d.Ready t ∧ d.isValue t = false}
  plugFrame f t := f.1.plug t
  valueTerm v := v.1
  redexTerm r := r.1


/-! ## The traversal -/

variable {d}

theorem ready_of_leaf {t : V.Term} (leaf : V.view t = none) : d.Ready t := by
  intro c args viewed
  rw [leaf] at viewed
  cases viewed

theorem ready_of_lazy {t : V.Term} {c : V.Con} {args : List V.Term} (viewed : V.view t = some (c, args))
    (lazy : d.strict c = []) : d.Ready t := by
  intro c' args' viewed' q member
  rw [viewed] at viewed'
  cases viewed'
  simp [lazy] at member

theorem take_get_drop {α : Type} {args : List α} {p : Nat} (inside : p < args.length) :
    args.take p ++ args[p] :: args.drop (p + 1) = args := by
  rw [List.getElem_cons_drop, List.take_append_drop]

theorem licensed_first {c : V.Con} {p : Nat} {ps : List Nat} {args : List V.Term} (strict : d.strict c = p :: ps)
    (inside : p < args.length) : Licensed (d := d) ⟨c, 0, args.take p, args.drop (p + 1)⟩ :=
  ⟨by simp [strict, List.length_take, Nat.min_eq_left (le_of_lt inside)],
    fun i below => absurd below (Nat.not_lt_zero i)⟩

/-- In a list without repetition, an element sits at one index. -/
theorem nodup_index {l : List Nat} (nodup : l.Nodup) {i j x : Nat} (first : l[i]? = some x)
    (second : l[j]? = some x) : i = j := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp first
  obtain ⟨hj, same⟩ := List.getElem?_eq_some_iff.mp second
  exact (List.Nodup.getElem_inj_iff nodup).mp same.symm

theorem licensed_next (wf : d.WellFormed) {f : Slot V} (licensed : Licensed (d := d) f) {v : V.Term}
    (value : d.isValue v = true) {q : Nat} (next : (d.strict f.con)[f.index + 1]? = some q)
    (inside : q < (f.before ++ v :: f.after).length) :
    Licensed (d := d) ⟨f.con, f.index + 1, (f.before ++ v :: f.after).take q,
      (f.before ++ v :: f.after).drop (q + 1)⟩ := by
  have length : ((f.before ++ v :: f.after).take q).length = q := by
    simp only [List.length_take]; omega
  refine ⟨by rw [length]; exact next, ?_⟩
  intro i below q' found
  simp only at below found ⊢
  have apart : q' ≠ q := by
    intro same
    subst same
    have := nodup_index (wf.nodup f.con) found next
    omega
  rw [Slot.argument_eq _ (by rw [length]; exact apart) ((f.before ++ v :: f.after)[q]'inside)]
  simp only
  rw [take_get_drop inside]
  rcases Nat.lt_succ_iff_lt_or_eq.mp below with earlier | rfl
  · obtain ⟨w, argument, isValue⟩ := licensed.2 i earlier q' found
    have away : q' ≠ f.before.length := by
      intro same
      rw [same] at found
      have := nodup_index (wf.nodup f.con) found licensed.1
      omega
    rw [Slot.argument_eq _ away v] at argument
    exact ⟨w, argument, isValue⟩
  · rw [licensed.1] at found
    cases found
    exact ⟨v, by simp, value⟩

theorem ready_finish (wf : d.WellFormed) {f : Slot V} (licensed : Licensed (d := d) f) {v : V.Term}
    (value : d.isValue v = true) (last : (d.strict f.con)[f.index + 1]? = none) :
    d.Ready (f.plug v) := by
  intro c args viewed q member
  rw [Slot.plug, V.view_build] at viewed
  cases viewed
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp member
  have bound := (List.getElem?_eq_some_iff.mp found).1
  have short := List.getElem?_eq_none_iff.mp last
  rcases Nat.lt_or_ge i f.index with earlier | later
  · obtain ⟨w, argument, isValue⟩ := licensed.2 i earlier q found
    have away : q ≠ f.before.length := by
      intro same
      rw [same] at found
      have := nodup_index (wf.nodup f.con) found licensed.1
      omega
    rw [Slot.argument_eq _ away v] at argument
    exact ⟨w, argument, isValue⟩
  · have same : i = f.index := by omega
    subst same
    rw [licensed.1] at found
    cases found
    exact ⟨v, by simp, value⟩

theorem strict_not_value (wf : d.WellFormed) {f : Slot V} (licensed : Licensed (d := d) f) (t : V.Term) :
    d.isValue (f.plug t) = false := by
  rw [Slot.plug, isValue_build]
  by_cases member : f.con ∈ d.values
  · have lazy := wf.valuesLazy f.con member
    have := licensed.1
    rw [lazy] at this
    simp at this
  · simp [member]

variable (d)

/-- Inspection at a given view of the term. -/
def inspectAt (k : (d.signature).Kind) (t : V.Term) :
    (viewed : Option (V.Con × List V.Term)) → V.view t = viewed → Decision d.signature k
  | none, leaf => .redex ⟨t, ready_of_leaf leaf, by simp [isValue, leaf]⟩
  | some (c, args), viewed =>
      if member : c ∈ d.values then .value ⟨t, by simp [isValue, viewed, member]⟩
      else match strict : d.strict c with
        | [] => .redex ⟨t, ready_of_lazy viewed strict, by simp [isValue, viewed, member]⟩
        | p :: _ =>
            if inside : p < args.length then
              .descend (inner := k) args[p] ⟨⟨c, 0, args.take p, args.drop (p + 1)⟩, licensed_first strict inside⟩
            else .blocked t

/-- Inspection: a value returns; a strict constructor descends to its first strict position; a lazy one, or a leaf,
is a redex for the rules; a strict position beyond the arguments blocks. -/
def inspect (k : (d.signature).Kind) (t : V.Term) : Decision d.signature k := d.inspectAt k t (V.view t) rfl

/-- Resumption at a given next strict position. -/
def resumeAt (wf : d.WellFormed) {outer inner : (d.signature).Kind} (f : (d.signature).Frame outer inner)
    (v : (d.signature).Value inner) :
    (next : Option Nat) → (d.strict f.1.con)[f.1.index + 1]? = next → Decision d.signature outer
  | some q, next =>
      if inside : q < (f.1.before ++ v.1 :: f.1.after).length then
        .descend (inner := outer) (f.1.before ++ v.1 :: f.1.after)[q]
          ⟨⟨f.1.con, f.1.index + 1, (f.1.before ++ v.1 :: f.1.after).take q,
            (f.1.before ++ v.1 :: f.1.after).drop (q + 1)⟩, licensed_next wf f.2 v.2 next inside⟩
      else .blocked (f.1.plug v.1)
  | none, last => .redex ⟨f.1.plug v.1, ready_finish wf f.2 v.2 last, strict_not_value wf f.2 v.1⟩

/-- Resumption: a value fills its hole; the next strict position is descended to, or, after the last one, the
filled term is a redex; a next position beyond the arguments blocks. -/
def resume (wf : d.WellFormed) {outer inner : (d.signature).Kind} (f : (d.signature).Frame outer inner)
    (v : (d.signature).Value inner) : Decision d.signature outer := d.resumeAt wf f v _ rfl

theorem inspectAt_reconstruct (k : (d.signature).Kind) (t : V.Term) :
    ∀ (viewed : Option (V.Con × List V.Term)) (h : V.view t = viewed), (d.inspectAt k t viewed h).reconstruct = t
  | none, _ => rfl
  | some (c, args), viewed => by
      simp only [inspectAt]
      split_ifs with member
      · rfl
      · split
        · rfl
        · rename_i p ps strict
          split_ifs with inside
          · change Slot.plug _ _ = t
            simp only [Slot.plug]
            rw [take_get_drop inside, V.build_view viewed]
          · rfl

theorem resumeAt_reconstruct (wf : d.WellFormed) {outer inner : (d.signature).Kind}
    (f : (d.signature).Frame outer inner) (v : (d.signature).Value inner) :
    ∀ (next : Option Nat) (h : (d.strict f.1.con)[f.1.index + 1]? = next),
      (d.resumeAt wf f v next h).reconstruct = f.1.plug v.1
  | some q, next => by
      simp only [resumeAt]
      split_ifs with inside
      · change Slot.plug _ _ = _
        simp only [Slot.plug]
        rw [take_get_drop inside]
      · rfl
  | none, _ => rfl

/-- **The declaration's traversal.** -/
def traversal (wf : d.WellFormed) : Traversal d.signature where
  inspect k t := d.inspect k t
  resume f v := d.resume wf f v
  inspect_correct k t := d.inspectAt_reconstruct k t _ rfl
  resume_correct f v := d.resumeAt_reconstruct wf f v _ rfl

/-- **The declaration over a language's root contractions**, ordered: each redex's candidates (the rules) and each
candidate's instantiations. -/
def strategy (wf : d.WellFormed) {Candidate : Type} (candidates : V.Term → List Candidate)
    (attempt : V.Term → Candidate → List V.Term) : BranchingStrategy d.signature Candidate where
  toTraversal := d.traversal wf
  candidates r := candidates r.1
  attempt r candidate := attempt r.1 candidate


/-! ## Search credits -/

/-- The weight of a term: two for the node, and for each strict position its argument's weight and one more. -/
def weight (t : V.Term) : Nat :=
  match viewed : V.view t with
  | none => 1
  | some (c, args) => 2 + ((d.strict c).map fun q =>
      match found : args[q]? with
      | some a => weight a + 1
      | none => 1).sum
termination_by V.size t
decreasing_by exact V.size_arg viewed (List.mem_of_getElem? found)

omit [DecidableEq V.Con] in
theorem weight_pos (t : V.Term) : 0 < d.weight t := by
  rw [weight]
  split <;> omega

/-- The credit of a strict argument: its weight and one more, or one when it is missing. -/
def credit : Option V.Term → Nat
  | some a => d.weight a + 1
  | none => 1

omit [DecidableEq V.Con] in
theorem weight_view {t : V.Term} {c : V.Con} {args : List V.Term} (viewed : V.view t = some (c, args)) :
    d.weight t = 2 + ((d.strict c).map fun q => d.credit args[q]?).sum := by
  rw [weight]
  split
  · rename_i leaf; simp [leaf] at viewed
  · rename_i c' args' viewed'
    obtain ⟨rfl, rfl⟩ : c' = c ∧ args' = args := by simpa using viewed'.symm.trans viewed
    congr 2
    apply List.map_congr_left
    intro q _
    split <;> rename_i found <;> simp [credit, found]

/-- A frame's credit: one, and the credits of its strict positions after the hole. -/
def frameWeight (f : Slot V) : Nat :=
  1 + (((d.strict f.con).drop (f.index + 1)).map fun q => d.credit (f.argument q)).sum

variable {d}

theorem mem_drop_index {l : List Nat} {k q : Nat} (member : q ∈ l.drop k) : ∃ i, k ≤ i ∧ l[i]? = some q := by
  obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp member
  rw [List.getElem?_drop] at found
  exact ⟨k + j, Nat.le_add_right k j, found⟩

theorem drop_index {l : List Nat} {k q : Nat} (found : l[k]? = some q) : l.drop k = q :: l.drop (k + 1) := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp found
  exact (List.drop_eq_getElem_cons bound)

/-- Inverting inspection: a descent is to the first strict position of a strict constructor. -/
theorem inspectAt_descend {k inner : (d.signature).Kind} {t child : V.Term} {f : (d.signature).Frame k inner} :
    ∀ (viewed : Option (V.Con × List V.Term)) (h : V.view t = viewed),
      d.inspectAt k t viewed h = .descend child f →
        ∃ c args p ps, V.view t = some (c, args) ∧ d.strict c = p :: ps ∧ ∃ inside : p < args.length,
          child = args[p] ∧ f.1 = ⟨c, 0, args.take p, args.drop (p + 1)⟩
  | none, _, descended => by simp [inspectAt] at descended
  | some (c, args), viewed, descended => by
      simp only [inspectAt] at descended
      split_ifs at descended with member
      split at descended
      · cases descended
      · rename_i p ps strict
        split_ifs at descended with inside
        cases descended
        exact ⟨c, args, p, ps, viewed, strict, inside, rfl, rfl⟩

/-- Inverting resumption: a descent is to the next strict position. -/
theorem resumeAt_descend (wf : d.WellFormed) {outer inner next' : (d.signature).Kind}
    {f : (d.signature).Frame outer inner} {v : (d.signature).Value inner}
    {child : V.Term} {following : (d.signature).Frame outer next'} :
    ∀ (next : Option Nat) (h : (d.strict f.1.con)[f.1.index + 1]? = next),
      d.resumeAt wf f v next h = .descend child following →
        ∃ q, (d.strict f.1.con)[f.1.index + 1]? = some q ∧
          ∃ inside : q < (f.1.before ++ v.1 :: f.1.after).length,
            child = (f.1.before ++ v.1 :: f.1.after)[q] ∧
            following.1 = ⟨f.1.con, f.1.index + 1, (f.1.before ++ v.1 :: f.1.after).take q,
              (f.1.before ++ v.1 :: f.1.after).drop (q + 1)⟩
  | some q, h, descended => by
      simp only [resumeAt] at descended
      split_ifs at descended with inside
      cases descended
      exact ⟨q, h, inside, rfl, rfl⟩
  | none, _, descended => by simp [resumeAt] at descended

theorem resumeAt_not_value (wf : d.WellFormed) {outer inner : (d.signature).Kind}
    {f : (d.signature).Frame outer inner} {v : (d.signature).Value inner} {result : (d.signature).Value outer} :
    ∀ (next : Option Nat) (h : (d.strict f.1.con)[f.1.index + 1]? = next),
      d.resumeAt wf f v next h ≠ .value result
  | some q, h, returned => by
      simp only [resumeAt] at returned
      split_ifs at returned
  | none, _, returned => by simp [resumeAt] at returned

theorem sum_map_congr {l : List Nat} {f g : Nat → Nat} (same : ∀ q ∈ l, f q = g q) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left same]

variable (d)

/-- **Search credits of a declaration's traversal**: descending into a strict argument spends the node's two, and
resuming a frame spends one of its credit. -/
def credits (wf : d.WellFormed) : SearchCredits (d.traversal wf) where
  term _ t := d.weight t
  frame f := d.frameWeight f.1
  inspect_value _ t _ _ := d.weight_pos t
  inspect_descend _ t _ child f descended := by
    obtain ⟨c, args, p, ps, viewed, strict, inside, rfl, shape⟩ := inspectAt_descend _ rfl descended
    rw [weight_view d viewed, strict]
    simp only [frameWeight, shape, List.map_cons, List.sum_cons, Nat.zero_add, strict, List.drop_succ_cons,
      List.drop_zero]
    have tail : (ps.map fun q => d.credit (Slot.argument ⟨c, 0, args.take p, args.drop (p + 1)⟩ q)).sum =
        (ps.map fun q => d.credit args[q]?).sum := by
      apply sum_map_congr
      intro q member
      have apart : q ≠ p := by
        intro same
        have nodup := wf.nodup c
        rw [strict, List.nodup_cons] at nodup
        exact nodup.1 (same ▸ member)
      rw [Slot.argument_eq _ (by simp only [List.length_take]; omega) args[p], take_get_drop inside]
    rw [tail, List.getElem?_eq_getElem inside]
    simp only [credit]
    omega
  resume_value _ _ f v result returned := absurd returned (resumeAt_not_value wf _ rfl)
  resume_descend _ _ _ f v child following descended := by
    obtain ⟨q, next, inside, rfl, shape⟩ := resumeAt_descend wf _ rfl descended
    simp only [frameWeight, shape]
    rw [drop_index next, List.map_cons, List.sum_cons]
    have hole : (d.strict f.1.con)[f.1.index]? = some f.1.before.length := f.2.1
    have apartHole : q ≠ f.1.before.length := by
      intro same
      rw [same] at next
      have := nodup_index (wf.nodup f.1.con) next hole
      omega
    have here : f.1.argument q = some (f.1.before ++ v.1 :: f.1.after)[q] := by
      rw [Slot.argument_eq _ apartHole v.1, List.getElem?_eq_getElem inside]
    have tail : ((List.drop (f.1.index + 1 + 1) (d.strict f.1.con)).map fun q' => d.credit
          (Slot.argument ⟨f.1.con, f.1.index + 1, (f.1.before ++ v.1 :: f.1.after).take q,
            (f.1.before ++ v.1 :: f.1.after).drop (q + 1)⟩ q')).sum =
        ((List.drop (f.1.index + 1 + 1) (d.strict f.1.con)).map fun q' => d.credit (f.1.argument q')).sum := by
      apply sum_map_congr
      intro q' member
      obtain ⟨i, later, found⟩ := mem_drop_index member
      have apartNext : q' ≠ q := by
        intro same
        rw [same] at found
        have := nodup_index (wf.nodup f.1.con) found next
        omega
      have apartHole' : q' ≠ f.1.before.length := by
        intro same
        rw [same] at found
        have := nodup_index (wf.nodup f.1.con) found hole
        omega
      rw [Slot.argument_eq _ (by simp only [List.length_take]; omega) (f.1.before ++ v.1 :: f.1.after)[q],
        take_get_drop inside, Slot.argument_eq _ apartHole' v.1]
    rw [tail, here]
    simp only [credit]
    omega


/-! ## The reduction semantics' decomposition -/

/-- The decomposition of a term that is no value: a redex, or a term evaluation blocks on, in an evaluation
context. -/
inductive Focus (root : (d.signature).Kind)
  | redex {inner : (d.signature).Kind} (context : Context d.signature root inner) (redex : (d.signature).Redex inner)
  | blocked {inner : (d.signature).Kind} (context : Context d.signature root inner) (term : V.Term)

variable {d}

/-- The evaluation context of a single frame. -/
abbrev frameContext {outer inner : (d.signature).Kind} (f : (d.signature).Frame outer inner) :
    Context d.signature outer inner := Quiver.Path.nil.cons f

/-- A focus under an outer evaluation context. -/
def Focus.within {root middle : (d.signature).Kind} (outer : Context d.signature root middle) :
    Focus d middle → Focus d root
  | .redex context r => .redex (outer.comp context) r
  | .blocked context t => .blocked (outer.comp context) t

theorem Focus.within_within {root middle inner : (d.signature).Kind} (first : Context d.signature root middle)
    (second : Context d.signature middle inner) (focus : Focus d inner) :
    (focus.within second).within first = focus.within (first.comp second) := by
  cases focus with
  | redex context r => exact congrArg (Focus.redex · r) (Quiver.Path.comp_assoc _ _ _).symm
  | blocked context t => exact congrArg (Focus.blocked · t) (Quiver.Path.comp_assoc _ _ _).symm

theorem Focus.within_nil {root : (d.signature).Kind} (focus : Focus d root) : focus.within .nil = focus := by
  cases focus with
  | redex context r => exact congrArg (Focus.redex · r) (Quiver.Path.nil_comp context)
  | blocked context t => exact congrArg (Focus.blocked · t) (Quiver.Path.nil_comp context)

/-- A focus is a decomposition. -/
def Focus.decomposition {root : (d.signature).Kind} : Focus d root → Decomposition d.signature root
  | .redex context r => .redex context r
  | .blocked context t => .blocked context t

variable (d)

/-- A strict argument evaluation has yet to visit: one that is no value, or missing. -/
def pendingAt (args : List V.Term) (q : Nat) : Bool :=
  match args[q]? with
  | some a => !d.isValue a
  | none => true

variable {d}

theorem ready_of_settled {t : V.Term} {c : V.Con} {args : List V.Term} (viewed : V.view t = some (c, args))
    (settled : (d.strict c).findIdx? (d.pendingAt args) = none) : d.Ready t := by
  intro c' args' viewed' q member
  rw [viewed] at viewed'
  cases viewed'
  have settledAt := List.findIdx?_eq_none_iff.mp settled q member
  unfold pendingAt at settledAt
  split at settledAt
  · rename_i a found
    exact ⟨a, found, by simpa using settledAt⟩
  · cases settledAt

theorem pending_found {c : V.Con} {args : List V.Term} {i q : Nat}
    (found : (d.strict c).findIdx? (d.pendingAt args) = some i) (strictAt : (d.strict c)[i]? = some q) :
    d.pendingAt args q = true ∧
      ∀ j < i, ∀ q', (d.strict c)[j]? = some q' → ∃ v, args[q']? = some v ∧ d.isValue v = true := by
  obtain ⟨bound, pending, earlier⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  rw [List.getElem?_eq_getElem bound] at strictAt
  cases strictAt
  refine ⟨pending, fun j below q' at' => ?_⟩
  obtain ⟨jb, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  have settledAt := earlier j below
  unfold pendingAt at settledAt
  split at settledAt
  · rename_i a got
    exact ⟨a, got, by simpa using settledAt⟩
  · simp at settledAt

theorem found_bound {c : V.Con} {args : List V.Term} {i : Nat}
    (found : (d.strict c).findIdx? (d.pendingAt args) = some i) : ∃ q, (d.strict c)[i]? = some q :=
  ⟨_, List.getElem?_eq_getElem (List.findIdx?_eq_some_iff_getElem.mp found).1⟩

theorem take_get_drop_of {α : Type} {args : List α} {q : Nat} {a : α} (found : args[q]? = some a) :
    args.take q ++ a :: args.drop (q + 1) = args := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp found
  exact take_get_drop bound

theorem nonvalue_of_pending {args : List V.Term} {q : Nat} {a : V.Term} (pending : d.pendingAt args q = true)
    (argument : args[q]? = some a) : d.isValue a = false := by
  simpa [pendingAt, argument] using pending

theorem licensed_of_earlier {c : V.Con} {args : List V.Term} {i q : Nat} {a : V.Term}
    (strictAt : (d.strict c)[i]? = some q) (argument : args[q]? = some a)
    (earlier : ∀ j < i, ∀ q', (d.strict c)[j]? = some q' → ∃ v, args[q']? = some v ∧ d.isValue v = true)
    (apart : ∀ j < i, ∀ q', (d.strict c)[j]? = some q' → q' ≠ q) :
    Licensed (d := d) ⟨c, i, args.take q, args.drop (q + 1)⟩ := by
  have bound := (List.getElem?_eq_some_iff.mp argument).1
  refine ⟨by simp only [List.length_take]; rw [Nat.min_eq_left (le_of_lt bound)]; exact strictAt, ?_⟩
  intro j below q' at'
  obtain ⟨v, got, isValue⟩ := earlier j below q' at'
  refine ⟨v, ?_, isValue⟩
  rw [Slot.argument_eq _ (by simp only [List.length_take]; have := apart j below q' at'; omega) a,
    take_get_drop_of argument]
  exact got

theorem licensed_found {c : V.Con} {args : List V.Term} {i q : Nat} {a : V.Term}
    (found : (d.strict c).findIdx? (d.pendingAt args) = some i) (strictAt : (d.strict c)[i]? = some q)
    (argument : args[q]? = some a) :
    Licensed (d := d) ⟨c, i, args.take q, args.drop (q + 1)⟩ := by
  obtain ⟨pending, earlier⟩ := pending_found found strictAt
  refine licensed_of_earlier strictAt argument earlier fun j below q' at' => ?_
  rintro rfl
  obtain ⟨v, got, isValue⟩ := earlier j below q' at'
  simp [pendingAt, got, isValue] at pending

variable (d)

/-- **The decomposition of a term that is no value**, by recursion on the term: the first strict position, in
evaluation order, whose argument is no value is focused on; when there is none, the term is a redex; when that
argument is missing, evaluation blocks. -/
def focusOf (k : (d.signature).Kind) (t : V.Term) (nonvalue : d.isValue t = false) : Focus d k :=
  match viewed : V.view t with
  | none => .redex .nil ⟨t, ready_of_leaf viewed, nonvalue⟩
  | some (c, args) =>
      match found : (d.strict c).findIdx? (d.pendingAt args) with
      | none => .redex .nil ⟨t, ready_of_settled viewed found, nonvalue⟩
      | some i =>
          match strictAt : (d.strict c)[i]? with
          | none => absurd strictAt (by obtain ⟨q, at'⟩ := found_bound found; simp [at'])
          | some q =>
              match argument : args[q]? with
              | none => .blocked .nil t
              | some a =>
                  (focusOf k a (nonvalue_of_pending (pending_found found strictAt).1 argument)).within
                    (frameContext ⟨⟨c, i, args.take q, args.drop (q + 1)⟩, licensed_found found strictAt argument⟩)
termination_by V.size t
decreasing_by exact V.size_arg viewed (List.mem_of_getElem? argument)

/-- **The reduction semantics' decomposition** of a term. -/
def decompose (k : (d.signature).Kind) (t : V.Term) : Decomposition d.signature k :=
  if valued : d.isValue t = true then .value ⟨t, valued⟩
  else (d.focusOf k t (by simpa using valued)).decomposition

variable {d}

theorem focusOf_leaf {k : (d.signature).Kind} {t : V.Term} (nonvalue : d.isValue t = false) (leaf : V.view t = none) :
    d.focusOf k t nonvalue = .redex .nil ⟨t, ready_of_leaf leaf, nonvalue⟩ := by
  rw [focusOf]
  split
  · rfl
  · rename_i viewed; rw [leaf] at viewed; cases viewed


theorem focusOf_settled {k : (d.signature).Kind} {t : V.Term} {c : V.Con} {args : List V.Term} (nonvalue : d.isValue t = false)
    (viewed : V.view t = some (c, args)) (settled : (d.strict c).findIdx? (d.pendingAt args) = none) :
    d.focusOf k t nonvalue = .redex .nil ⟨t, ready_of_settled viewed settled, nonvalue⟩ := by
  rw [focusOf]
  split
  · rename_i leaf; simp [leaf] at viewed
  · rename_i c' args' viewed'
    obtain ⟨rfl, rfl⟩ : c' = c ∧ args' = args := by simpa using viewed'.symm.trans viewed
    split
    · rfl
    · rename_i i found; simp [found] at settled

theorem focusOf_descend {k : (d.signature).Kind} {t : V.Term} {c : V.Con} {args : List V.Term} {i q : Nat} {a : V.Term}
    (nonvalue : d.isValue t = false) (viewed : V.view t = some (c, args))
    (found : (d.strict c).findIdx? (d.pendingAt args) = some i) (strictAt : (d.strict c)[i]? = some q)
    (argument : args[q]? = some a) :
    d.focusOf k t nonvalue = (d.focusOf k a (nonvalue_of_pending (pending_found found strictAt).1 argument)).within
      (frameContext (outer := k) (inner := k)
        ⟨⟨c, i, args.take q, args.drop (q + 1)⟩, licensed_found found strictAt argument⟩) := by
  rw [focusOf]
  split
  · rename_i leaf; simp [leaf] at viewed
  · rename_i c' args' viewed'
    obtain ⟨rfl, rfl⟩ : c' = c ∧ args' = args := by simpa using viewed'.symm.trans viewed
    split
    · rename_i settled; simp [settled] at found
    · rename_i i' found'
      obtain rfl : i' = i := by simpa using found'.symm.trans found
      split
      · rename_i missing; simp [missing] at strictAt
      · rename_i q' strictAt'
        obtain rfl : q' = q := by simpa using strictAt'.symm.trans strictAt
        split
        · rename_i missing; simp [missing] at argument
        · rename_i a' argument'
          obtain rfl : a' = a := by simpa using argument'.symm.trans argument
          rfl

theorem focusOf_blocked {k : (d.signature).Kind} {t : V.Term} {c : V.Con} {args : List V.Term} {i q : Nat}
    (nonvalue : d.isValue t = false) (viewed : V.view t = some (c, args))
    (found : (d.strict c).findIdx? (d.pendingAt args) = some i) (strictAt : (d.strict c)[i]? = some q)
    (missing : args[q]? = none) : d.focusOf k t nonvalue = .blocked .nil t := by
  rw [focusOf]
  split
  · rename_i leaf; simp [leaf] at viewed
  · rename_i c' args' viewed'
    obtain ⟨rfl, rfl⟩ : c' = c ∧ args' = args := by simpa using viewed'.symm.trans viewed
    split
    · rename_i settled; simp [settled] at found
    · rename_i i' found'
      obtain rfl : i' = i := by simpa using found'.symm.trans found
      split
      · rename_i none'; simp [none'] at strictAt
      · rename_i q' strictAt'
        obtain rfl : q' = q := by simpa using strictAt'.symm.trans strictAt
        split
        · rfl
        · rename_i a' argument'; simp [argument'] at missing

theorem findIdx_at {l : List Nat} {p : Nat → Bool} {i q : Nat} (at' : l[i]? = some q) (here : p q = true)
    (earlier : ∀ j < i, ∀ q', l[j]? = some q' → p q' = false) : l.findIdx? p = some i := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp at'
  refine List.findIdx?_eq_some_iff_getElem.mpr ⟨bound, here, fun j below => ?_⟩
  rw [earlier j below _ (List.getElem?_eq_getElem _)]
  simp

omit [DecidableEq V.Con] in
theorem Slot.argument_hole (f : Slot V) : f.argument f.before.length = none := by
  simp [Slot.argument]

/-- The strict positions before a licensed frame's hole are settled, whatever fills it. -/
theorem settled_before {f : Slot V} (licensed : Licensed (d := d) f) (s : V.Term) :
    ∀ j < f.index, ∀ q', (d.strict f.con)[j]? = some q' → d.pendingAt (f.before ++ s :: f.after) q' = false := by
  intro j below q' at'
  obtain ⟨v, argument, isValue⟩ := licensed.2 j below q' at'
  have apart : q' ≠ f.before.length := by
    rintro rfl
    rw [Slot.argument_hole] at argument
    cases argument
  rw [Slot.argument_eq _ apart s] at argument
  simp [pendingAt, argument, isValue]

theorem drop_hole {α : Type} (l m : List α) (a : α) : (l ++ a :: m).drop (l.length + 1) = m := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih

omit [DecidableEq V.Con] in
theorem hole_argument (f : Slot V) (s : V.Term) : (f.before ++ s :: f.after)[f.before.length]? = some s := by
  simp

theorem nonvalue_plug (wf : d.WellFormed) {root k : (d.signature).Kind} (context : Context d.signature root k) :
    ∀ {s : V.Term}, d.isValue s = false → d.isValue (context.plug s) = false := by
  induction context with
  | nil => exact id
  | cons rest f ih => exact fun {s} _ => ih (strict_not_value wf f.2 s)

/-- Plugging a term that is no value into a frame focuses within the frame. -/
theorem focusOf_plug (wf : d.WellFormed) {k : (d.signature).Kind} (f : (d.signature).Frame k k) {s : V.Term}
    (nonvalue : d.isValue s = false) :
    d.focusOf k (f.1.plug s) (strict_not_value wf f.2 s) = (d.focusOf k s nonvalue).within (frameContext f) := by
  have hole : (d.strict f.1.con)[f.1.index]? = some f.1.before.length := f.2.1
  have pending : d.pendingAt (f.1.before ++ s :: f.1.after) f.1.before.length = true := by
    simp [pendingAt, nonvalue]
  have found := findIdx_at hole pending (settled_before f.2 s)
  rw [focusOf_descend _ (show V.view (f.1.plug s) = some (f.1.con, f.1.before ++ s :: f.1.after) from
    V.view_build _ _) found hole (hole_argument f.1 s)]
  have same : (⟨⟨f.1.con, f.1.index, (f.1.before ++ s :: f.1.after).take f.1.before.length,
      (f.1.before ++ s :: f.1.after).drop (f.1.before.length + 1)⟩,
      licensed_found found hole (hole_argument f.1 s)⟩ : (d.signature).Frame k k) = f := by
    apply Subtype.ext
    simp only [List.take_left', drop_hole]
  rw [same]

theorem focusOf_context (wf : d.WellFormed) {root k : (d.signature).Kind} (context : Context d.signature root k) :
    ∀ {s : V.Term} (nonvalue : d.isValue s = false),
      d.focusOf root (context.plug s) (nonvalue_plug wf context nonvalue) =
        (d.focusOf k s nonvalue).within context := by
  induction context with
  | nil => exact fun _ => (Focus.within_nil _).symm
  | @cons middle inner rest f ih =>
      obtain rfl : inner = middle := rfl
      intro s nonvalue
      show d.focusOf root (Context.plug rest (f.1.plug s)) _ = _
      rw [ih (strict_not_value wf f.2 s), focusOf_plug wf f nonvalue, Focus.within_within]
      rfl

/-- A redex is focused at the root. -/
theorem focusOf_redex {k : (d.signature).Kind} (r : (d.signature).Redex k) :
    d.focusOf k r.1 r.2.2 = .redex .nil r := by
  cases viewed : V.view r.1 with
  | none => exact focusOf_leaf r.2.2 viewed
  | some pair =>
      obtain ⟨c, args⟩ := pair
      have settled : (d.strict c).findIdx? (d.pendingAt args) = none := by
        refine List.findIdx?_eq_none_iff.mpr fun q member => ?_
        obtain ⟨v, argument, isValue⟩ := r.2.1 c args viewed q member
        simp [pendingAt, argument, isValue]
      exact focusOf_settled r.2.2 viewed settled

theorem decompose_nonvalue {k : (d.signature).Kind} {t : V.Term} (nonvalue : d.isValue t = false) :
    d.decompose k t = (d.focusOf k t nonvalue).decomposition := by
  rw [decompose, dite_eq_right_of_eq_false (by simp [nonvalue])]

/-- Inverting inspection: evaluation blocks where a strict constructor's first strict position is missing. -/
theorem inspectAt_blocked {k : (d.signature).Kind} {t b : V.Term} :
    ∀ (viewed : Option (V.Con × List V.Term)) (h : V.view t = viewed), d.inspectAt k t viewed h = .blocked b →
      b = t ∧ ∃ c args p ps, V.view t = some (c, args) ∧ c ∉ d.values ∧ d.strict c = p :: ps ∧ args.length ≤ p
  | none, _, blocked => by simp [inspectAt] at blocked
  | some (c, args), viewed, blocked => by
      simp only [inspectAt] at blocked
      split_ifs at blocked with member
      split at blocked
      · cases blocked
      · rename_i p ps strict
        split_ifs at blocked with inside
        cases blocked
        exact ⟨rfl, c, args, p, ps, viewed, member, strict, by omega⟩

/-- Inverting resumption: evaluation blocks where the next strict position is missing. -/
theorem resumeAt_blocked (wf : d.WellFormed) {outer inner : (d.signature).Kind}
    {f : (d.signature).Frame outer inner} {v : (d.signature).Value inner} {b : V.Term} :
    ∀ (next : Option Nat) (h : (d.strict f.1.con)[f.1.index + 1]? = next),
      d.resumeAt wf f v next h = .blocked b →
        b = f.1.plug v.1 ∧ ∃ q, (d.strict f.1.con)[f.1.index + 1]? = some q ∧
          (f.1.before ++ v.1 :: f.1.after).length ≤ q
  | some q, h, blocked => by
      simp only [resumeAt] at blocked
      split_ifs at blocked with inside
      cases blocked
      exact ⟨rfl, q, h, by omega⟩
  | none, _, blocked => by simp [resumeAt] at blocked

theorem decompose_context (wf : d.WellFormed) {root k : (d.signature).Kind} (context : Context d.signature root k)
    {s : V.Term} (nonvalue : d.isValue s = false) :
    d.decompose root (context.plug s) = ((d.focusOf k s nonvalue).within context).decomposition := by
  rw [decompose_nonvalue (nonvalue_plug wf context nonvalue), focusOf_context wf context nonvalue]

variable (d)

/-- **Unique decomposition**: the reduction semantics' own decomposition agrees with the traversal's decisions. -/
theorem unique (wf : d.WellFormed) (root : (d.signature).Kind) :
    (d.traversal wf).UniqueDecomposition (d.decompose root) where
  value v := by
    show d.decompose root v.1 = _
    rw [decompose, dite_eq_left_of_eq_true (by simpa using v.2)]
    rfl
  redex context r := by
    show d.decompose root (context.plug r.1) = _
    rw [decompose_context wf context r.2.2, focusOf_redex]
    exact congrArg (Decomposition.redex · r) (Quiver.Path.comp_nil context)
  inspect_blocked context t b blocked := by
    obtain ⟨rfl, c, args, p, ps, viewed, member, strict, outside⟩ := inspectAt_blocked _ rfl blocked
    have nonvalue : d.isValue b = false := by simp [d.isValue_of_view viewed, member]
    have found : (d.strict c).findIdx? (d.pendingAt args) = some 0 :=
      findIdx_at (q := p) (by simp [strict]) (by simp [pendingAt, List.getElem?_eq_none outside])
        fun j below => absurd below (Nat.not_lt_zero j)
    rw [decompose_context wf context nonvalue,
      focusOf_blocked nonvalue viewed found (by simp [strict]) (List.getElem?_eq_none outside)]
    exact congrArg (Decomposition.blocked · b) (Quiver.Path.comp_nil context)
  resume_blocked context f v b blocked := by
    obtain ⟨rfl, q, next, outside⟩ := resumeAt_blocked wf _ rfl blocked
    have nonvalue := strict_not_value wf f.2 v.1
    have found : (d.strict f.1.con).findIdx? (d.pendingAt (f.1.before ++ v.1 :: f.1.after)) =
        some (f.1.index + 1) := by
      refine findIdx_at next (by simp [pendingAt, List.getElem?_eq_none outside]) fun j below q' at' => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp below with earlier | rfl
      · exact settled_before f.2 v.1 j earlier q' at'
      · rw [f.2.1] at at'
        cases at'
        simp [pendingAt, v.2]
    rw [decompose_context wf context nonvalue,
      focusOf_blocked nonvalue (show V.view (f.1.plug v.1) = some (f.1.con, f.1.before ++ v.1 :: f.1.after) from
        V.view_build _ _) found next (List.getElem?_eq_none outside)]
    exact congrArg (Decomposition.blocked · _) (Quiver.Path.comp_nil context)


/-! ## Theorem 1: the elaborated congruence rules are the evaluation-context closure -/

/-- **The rules a declaration elaborates to.** A root rule fires where every strict argument is a value (its strict
operands instantiated by values); each strict position of a constructor has a congruence rule, which applies once
every earlier position in the evaluation order holds a value. -/
inductive Lowered (contract : V.Term → V.Term → Prop) : V.Term → V.Term → Prop
  | rule {r r' : V.Term} : d.Ready r → contract r r' → Lowered contract r r'
  | congruence {c : V.Con} {args : List V.Term} {i q : Nat} {x y : V.Term} :
      (d.strict c)[i]? = some q →
      (∀ j < i, ∀ q', (d.strict c)[j]? = some q' → ∃ v, args[q']? = some v ∧ d.isValue v = true) →
      args[q]? = some x → Lowered contract x y → Lowered contract (V.build c args) (V.build c (args.set q y))

/-- **The evaluation-context closure** of the root rules at terms whose strict arguments are values. -/
def ContextClosure (root : (d.signature).Kind) (contract : V.Term → V.Term → Prop) (t t' : V.Term) : Prop :=
  ∃ (k : (d.signature).Kind) (context : Context d.signature root k) (r r' : V.Term),
    d.Ready r ∧ contract r r' ∧ t = context.plug r ∧ t' = context.plug r'

variable {d}

theorem set_take_drop {α : Type} {l : List α} {q : Nat} (bound : q < l.length) (y : α) :
    l.set q y = l.take q ++ y :: l.drop (q + 1) := by
  simp [List.set_eq_take_append_cons_drop, bound]

omit [DecidableEq V.Con] in
theorem set_hole (f : Slot V) (x y : V.Term) :
    (f.before ++ x :: f.after).set f.before.length y = f.before ++ y :: f.after := by
  simp

theorem Lowered.plug {contract : V.Term → V.Term → Prop} {root k : (d.signature).Kind}
    (context : Context d.signature root k) : ∀ {x y : V.Term}, Lowered d contract x y →
      Lowered d contract (context.plug x) (context.plug y) := by
  induction context with
  | nil => exact id
  | cons rest f ih =>
      intro x y step
      refine ih ?_
      show Lowered d contract (V.build f.1.con (f.1.before ++ x :: f.1.after))
        (V.build f.1.con (f.1.before ++ y :: f.1.after))
      rw [← set_hole f.1 x y]
      refine .congruence f.2.1 (fun j below q' at' => ?_) (hole_argument f.1 x) step
      obtain ⟨v, argument, isValue⟩ := f.2.2 j below q' at'
      have apart : q' ≠ f.1.before.length := by
        rintro rfl
        rw [Slot.argument_hole] at argument
        cases argument
      exact ⟨v, (Slot.argument_eq _ apart x) ▸ argument, isValue⟩

/-- **Theorem 1.** For a well-formed declaration, the elaborated congruence rules step exactly where the
evaluation-context closure of the guarded root rules does. -/
theorem lowered_iff_closure (wf : d.WellFormed) (root : (d.signature).Kind) {contract : V.Term → V.Term → Prop}
    {t t' : V.Term} : Lowered d contract t t' ↔ ContextClosure d root contract t t' := by
  constructor
  · intro step
    induction step with
    | rule ready contracts => exact ⟨root, .nil, _, _, ready, contracts, rfl, rfl⟩
    | @congruence c args i q x y strictAt earlier argument _ ih =>
        obtain ⟨k, context, r, r', ready, contracts, rfl, rfl⟩ := ih
        have bound := (List.getElem?_eq_some_iff.mp argument).1
        let f : (d.signature).Frame root root := ⟨⟨c, i, args.take q, args.drop (q + 1)⟩,
          licensed_of_earlier strictAt argument earlier fun j below q' at' same =>
            absurd (nodup_index (wf.nodup c) at' (same ▸ strictAt)) (Nat.ne_of_lt below)⟩
        refine ⟨k, (frameContext f).comp context, r, r', ready, contracts, ?_, ?_⟩
        · exact (congrArg (V.build c) (take_get_drop_of argument).symm).trans
            (Context.plug_comp (frameContext f) context r).symm
        · exact (congrArg (V.build c) (set_take_drop bound _)).trans
            (Context.plug_comp (frameContext f) context r').symm
  · rintro ⟨k, context, r, r', ready, contracts, rfl, rfl⟩
    exact (Lowered.rule ready contracts).plug context

/-! ## Theorem 2: the refocused frame machine traces the reduction semantics -/

variable (d)

/-- The ordered contracta of the root rules: each candidate's instantiations, in candidate order. -/
def contracta {Candidate : Type} (candidates : V.Term → List Candidate) (attempt : V.Term → Candidate → List V.Term)
    (t : V.Term) : List V.Term :=
  (candidates t).flatMap (attempt t)

/-- **Search credits make administration terminate, unique decomposition makes refocusing complete**: the ordered
branching frame machine of a declaration is a block simulation of its reduction semantics. -/
theorem blockSimulation (wf : d.WellFormed) {Candidate : Type} (candidates : V.Term → List Candidate)
    (attempt : V.Term → Candidate → List V.Term) (root : (d.signature).Kind) :
    Mettapedia.GSLT.Distinction.BlockSimulation ((d.strategy wf candidates attempt).source (d.decompose root))
      ((d.strategy wf candidates attempt).machine root) Configuration.stable
      ((d.strategy wf candidates attempt).Block (d.decompose root)) :=
  BranchingStrategy.blockSimulation (BranchingStrategy.refocusingComplete (d.credits wf) (d.unique wf root))

/-- **Theorem 2.** Frontier by frontier at every fuel, the saturated frame machine's answers, faults and unmatched
redexes are the reduction semantics', in order and with multiplicity. -/
theorem outcomes (wf : d.WellFormed) {Candidate : Type} (candidates : V.Term → List Candidate)
    (attempt : V.Term → Candidate → List V.Term) (root : (d.signature).Kind) (fuel : Nat) (t : V.Term) :
    (((d.strategy wf candidates attempt).source (d.decompose root)).runFrontier fuel [t]).filterMap
        ((d.strategy wf candidates attempt).sourceOutcome (d.decompose root)) =
      (((d.strategy wf candidates attempt).saturated (d.credits wf) root).runFrontier fuel
        ((d.strategy wf candidates attempt).entry (d.credits wf) root t)).filterMap
        (d.strategy wf candidates attempt).outcome :=
  BranchingStrategy.outcomes (strategy := d.strategy wf candidates attempt) (d.credits wf) (d.unique wf root) fuel t

variable {d}

/-- **The reduction semantics is the elaborated rules.** When no root rule rewrites a value, a term's successors in
the reduction semantics are exactly the terms the elaborated congruence rules step it to. -/
theorem source_step_iff (wf : d.WellFormed) (root : (d.signature).Kind) {Candidate : Type} {candidates : V.Term → List Candidate}
    {attempt : V.Term → Candidate → List V.Term}
    (irreducible : ∀ r r', r' ∈ contracta candidates attempt r → d.isValue r = false) (t t' : V.Term) :
    t' ∈ ((d.strategy wf candidates attempt).source (d.decompose root)).step t ↔
      Lowered d (fun r r' => r' ∈ contracta candidates attempt r) t t' := by
  rw [lowered_iff_closure wf root]
  constructor
  · intro member
    obtain ⟨k, context, redex, contractum, contracted, rfl, rfl⟩ :=
      BranchingStrategy.source_step_sound
        (BranchingStrategy.refocusingComplete (d.credits wf) (d.unique wf root)) member
    exact ⟨k, context, redex.1, contractum, redex.2.1, contracted, rfl, rfl⟩
  · rintro ⟨k, context, r, r', ready, contracted, rfl, rfl⟩
    let redex : (d.signature).Redex k := ⟨r, ready, irreducible r r' contracted⟩
    have law : d.decompose root (context.plug r) = .redex context redex := (d.unique wf root).redex context redex
    simp only [BranchingStrategy.source, law]
    exact List.mem_map_of_mem contracted

end Declaration

end Mettapedia.GSLT.Control
