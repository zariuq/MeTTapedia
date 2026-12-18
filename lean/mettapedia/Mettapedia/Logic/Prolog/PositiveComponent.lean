module

public import Mettapedia.Logic.LP.FiniteDependencyClosure
public import Mettapedia.Logic.Prolog.PositiveFragment

/-!
# Positive components of a mixed Prolog program

A query sees all clauses of each reachable predicate. Compute that set
of predicate names before projecting any clauses. A clause with control
blocks admission if reached, even if a different clause for the same
predicate already supplied an answer. Missing predicates must have an
explicit declaration to stand for empty relations.

The signature is function-free. A relation symbol distinguishes arity.
These statements concern one program snapshot.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Prolog.PositiveFragment.Component

open Mettapedia.Logic
open LP.FiniteDependencyClosure

variable {σ : LP.LPSignature}

def targets (c : Clause σ) : List σ.relationSymbols :=
  match c.toLP? with
  | none => []
  | some rule => rule.body.map (·.symbol)

variable [DecidableEq σ.relationSymbols]

def dependencies (p : Program σ) (name : σ.relationSymbols) : Finset σ.relationSymbols :=
  ((p.clausesFor name).flatMap targets).toFinset

/-- Include calls to missing predicates in the carrier as well. -/
def carrier (p : Program σ) (root : σ.relationSymbols) : Finset σ.relationSymbols :=
  insert root (p.flatMap targets).toFinset

def reachable (p : Program σ) (root : σ.relationSymbols) : Finset σ.relationSymbols :=
  within (dependencies p) (carrier p root) {root}

theorem root_mem (p : Program σ) (root : σ.relationSymbols) : root ∈ reachable p root :=
  roots_subset_within (dependencies p) (carrier p root) {root} (by simp [carrier])
    (Finset.mem_singleton_self root)

theorem dependencies_closed (p : Program σ) (root : σ.relationSymbols)
    {name : σ.relationSymbols} (member : name ∈ reachable p root) :
    dependencies p name ⊆ reachable p root := by
  refine within_closed (dependencies p) (carrier p root) {root} ?_ member
  intro source _ target h
  obtain ⟨clause, used, edge⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
  exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_flatMap.mpr
    ⟨clause, (List.mem_filter.mp used).1, edge⟩))

theorem reachable_least (p : Program σ) (root : σ.relationSymbols)
    (s : Finset σ.relationSymbols) (contains : root ∈ s)
    (closed : ∀ name ∈ s, dependencies p name ⊆ s) :
    reachable p root ⊆ s :=
  within_least _ _ _ _ (Finset.singleton_subset_iff.mpr contains) closed

def select (p : Program σ) (names : Finset σ.relationSymbols) : Program σ :=
  p.filter (fun c => decide (c.head.symbol ∈ names))

/-- The selected list preserves order and every duplicate occurrence. -/
theorem clausesFor_select (p : Program σ) (names : Finset σ.relationSymbols)
    {name : σ.relationSymbols} (member : name ∈ names) :
    (select p names).clausesFor name = p.clausesFor name := by
  simp only [Program.clausesFor, select, List.filter_filter]
  congr 1
  funext c
  by_cases h : c.head.symbol = name <;> simp [h, member]

def defined (p : Program σ) (declarations : Finset σ.relationSymbols) :
    Finset σ.relationSymbols :=
  declarations ∪ (p.map (·.head.symbol)).toFinset

/-- Equal lookup results on the original closure suffice. The second
program can change the name universe and can have additional cycles. -/
theorem reachable_eq_of_lookup (p q : Program σ) (root : σ.relationSymbols)
    (same : ∀ name ∈ reachable p root, q.clausesFor name = p.clausesFor name) :
    reachable q root = reachable p root := by
  have edges (name) (member : name ∈ reachable p root) :
      dependencies q name = dependencies p name := by
    simp only [dependencies, same name member]
  have sub : reachable q root ⊆ reachable p root := by
    apply reachable_least _ _ _ (root_mem p root)
    intro name member
    rw [edges name member]
    exact dependencies_closed p root member
  refine Finset.Subset.antisymm sub (reachable_least _ _ _ (root_mem q root) ?_)
  intro name member
  rw [← edges name (sub member)]
  exact dependencies_closed q root member

private theorem defined_iff (p : Program σ) (decl : Finset σ.relationSymbols)
    (name : σ.relationSymbols) :
    name ∈ defined p decl ↔ name ∈ decl ∨ ∃ c, c ∈ p.clausesFor name := by
  simp [defined, Program.clausesFor]

variable [IsEmpty σ.functionSymbols] [DecidableEq σ.vars]

def extract (p : Program σ) (declarations : Finset σ.relationSymbols)
    (root : σ.relationSymbols) : Option (PositiveCore σ) :=
  let names := reachable p root
  if names ⊆ defined p declarations then PositiveCore.recognize (select p names)
  else none

omit [DecidableEq σ.relationSymbols] [IsEmpty σ.functionSymbols] in
private theorem safe_projection (p : Program σ) :
    (∃ rules, p.toLP? = some rules ∧ ∀ c ∈ rules, c.isRangeRestricted) ↔
      ∀ c ∈ p, ∃ r, c.toLP? = some r ∧ r.isRangeRestricted := by
  induction p with
  | nil => simp [Program.toLP?]
  | cons c rest ih =>
    rw [List.forall_mem_cons, ← ih]
    cases hc : c.toLP? <;> cases hr : Program.toLP? rest <;> simp [Program.toLP?, hc, hr]

omit [DecidableEq σ.relationSymbols] in
private theorem recognize_iff (p : Program σ) :
    (PositiveCore.recognize p).isSome = true ↔
      ∀ c ∈ p, ∃ r, c.toLP? = some r ∧ r.isRangeRestricted := by
  rw [← safe_projection]
  cases hp : p.toLP? with
  | none => simp [PositiveCore.recognize, hp]
  | some rules =>
    by_cases ok : PositiveCore.check rules = true
    · have h := (PositiveCore.check_exact rules).mp ok
      simp [PositiveCore.recognize, hp, ok]
      exact iff_of_true rfl h
    · have h := mt (PositiveCore.check_exact rules).mpr ok
      simp [PositiveCore.recognize, hp, ok, h]

/-- Admission is equivalent to the existence of a closed set of defined
predicates whose every clause projects to a safe rule. The witness need
not be the computed least set. -/
theorem extract_iff (p : Program σ) (declarations : Finset σ.relationSymbols)
    (root : σ.relationSymbols) :
    (extract p declarations root).isSome = true ↔
      ∃ s : Finset σ.relationSymbols, root ∈ s ∧
        (∀ name ∈ s, name ∈ declarations ∨ ∃ c ∈ p, c.head.symbol = name) ∧
        (∀ name ∈ s, dependencies p name ⊆ s) ∧
        ∀ c ∈ p, c.head.symbol ∈ s → ∃ r, c.toLP? = some r ∧ r.isRangeRestricted := by
  constructor
  · intro h
    unfold extract at h
    dsimp only at h
    split at h
    · rename_i allKnown
      refine ⟨reachable p root, root_mem p root, ?_, fun _ => dependencies_closed p root, ?_⟩
      · intro name member
        simpa [defined] using allKnown member
      · intro c member inSet
        exact (recognize_iff _).mp h c (List.mem_filter.mpr ⟨member, decide_eq_true inSet⟩)
    · contradiction
  · rintro ⟨s, contains, known, closed, safe⟩
    have le := reachable_least p root s contains closed
    have allKnown : reachable p root ⊆ defined p declarations := by
      intro name member
      simpa [defined] using known name (le member)
    unfold extract
    dsimp only
    simp only [allKnown, ↓reduceIte, recognize_iff]
    intro c member
    obtain ⟨inside, included⟩ := List.mem_filter.mp member
    exact safe c inside (le (of_decide_eq_true included))

/-- Changes outside the selected clauses preserve the full result of
extraction, including the relative order and multiplicity of the rules. -/
theorem extract_eq_of_select (p q : Program σ) (decl : Finset σ.relationSymbols)
    (root : σ.relationSymbols)
    (same : select q (reachable p root) = select p (reachable p root)) :
    extract q decl root = extract p decl root := by
  have lookup (name) (member : name ∈ reachable p root) :
      q.clausesFor name = p.clausesFor name := by
    rw [← clausesFor_select q _ member, same, clausesFor_select p _ member]
  have known : reachable p root ⊆ defined q decl ↔ reachable p root ⊆ defined p decl := by
    have agrees (name) (member : name ∈ reachable p root) :
        name ∈ defined q decl ↔ name ∈ defined p decl := by
      rw [defined_iff, defined_iff, lookup name member]
    exact ⟨fun h name member => (agrees name member).mp (h member),
           fun h name member => (agrees name member).mpr (h member)⟩
  simp only [extract, reachable_eq_of_lookup p q root lookup, same, known]

/-- In particular new control clauses at unrelated predicates are harmless
even when inserted between two original occurrences. -/
theorem insert_outside (pre extra post : Program σ) (decl : Finset σ.relationSymbols)
    (root : σ.relationSymbols)
    (outside : ∀ c ∈ extra, c.head.symbol ∉ reachable (pre ++ post) root) :
    extract (pre ++ extra ++ post) decl root = extract (pre ++ post) decl root := by
  apply extract_eq_of_select
  have empty : select extra (reachable (pre ++ post) root) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c member
    simp [outside c member]
  unfold select at empty ⊢
  simp only [List.filter_append, empty, List.append_nil]

/-- A reached occurrence that cannot project to LP blocks the root, even
if all other occurrences have positive bodies. -/
theorem refuse_control (p : Program σ) (decl : Finset σ.relationSymbols)
    (root : σ.relationSymbols) (c : Clause σ) (member : c ∈ p)
    (reached : c.head.symbol ∈ reachable p root) (impure : c.toLP? = none) :
    extract p decl root = none := by
  cases result : extract p decl root with
  | none => rfl
  | some core =>
    have ok : (extract p decl root).isSome = true := by simp [result]
    obtain ⟨s, contains, _, closed, safe⟩ := (extract_iff p decl root).mp ok
    obtain ⟨rule, projected, _⟩ := safe c member (reachable_least p root s contains closed reached)
    simp [impure] at projected

namespace Examples

private abbrev unary : LP.LPSignature where
  constants := Nat
  vars := Nat
  relationSymbols := Nat
  relationArity := fun _ => 1
  functionSymbols := Empty
  functionArity := Empty.elim

private def atom (name : Nat) : LP.Atom unary := ⟨name, fun _ => .var 0⟩
private def link (head body : Nat) : Clause unary :=
  { head := atom head, body := .call (atom body) }
private def commit (head : Nat) : Clause unary := { head := atom head, body := .cut }

/-- The two clauses for predicate 0 both survive, including around
an unrelated cut. The mutual dependency on 1 reaches a fixed point. -/
example : (extract [link 0 1, commit 2, link 1 0, link 0 1] ∅ 0).map (·.val.length) =
    some 3 := by decide

example : (extract [link 0 1, commit 1, link 1 0] ∅ 0).isNone = true := by decide
example : (extract [link 0 1] ∅ 0).isNone = true := by decide
example : (extract [link 0 1] {1} 0).isSome = true := by decide

end Examples

end Mettapedia.Logic.Prolog.PositiveFragment.Component
