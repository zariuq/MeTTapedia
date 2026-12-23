module

public import Mettapedia.Languages.MeTTa.HE.CheckedCastBatch
public import Mettapedia.Languages.MeTTa.HE.Spec.Type.Presentation.Exact
public import Mettapedia.GSLT.Dynamics.RegionRecipes

/-!
# Reading a first tuple typing at a first-success boundary

A complete HE type query exposes every occurrence. A cast or a call can use
an initial segment only when it already determines the first success. If the
probe fails, the complete search still owns conversions, later bindings and
diagnostics. The ordered columns here are the raw field alternatives,
including any error-shaped types used as data inside a tuple. Supplying
those columns, preserving the retained state and checking that the demand
is unmetered are obligations of the implementation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.TupleTypingAdmission

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type
open Spec.Eval.Completed (Frame TypeMatchingPolicy)
open Spec.Type.Presentation.Exact (orderedCartesian)
open Mettapedia.GSLT.Contracts.OccurrenceObservers
open Mettapedia.GSLT.Dynamics.ObservationQualified
open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability (available)
open Mettapedia.GSLT.Dynamics.ObservationQualified.RegionRecipes (boundary summarize)

variable {α : Type}

/-- Read one field from each column, without building any other row. -/
def firstRow (columns : List (List α)) : Option (List α) :=
  columns.mapM List.head?

theorem firstRow_eq (columns : List (List α)) :
    firstRow columns = (orderedCartesian columns).head? := by
  induction columns with
  | nil => rfl
  | cons choices columns ih =>
    unfold firstRow at *
    rw [List.mapM_cons, ih, orderedCartesian]
    cases choices with
    | nil => rfl
    | cons x xs =>
      cases orderedCartesian columns with
      | nil =>
        have empty : xs.flatMap (fun c => ([] : List (List α)).map (c :: ·)) = [] :=
          List.flatMap_eq_nil_iff.mpr (by simp)
        rw [List.flatMap_cons, empty]
        rfl
      | cons row rest => rfl

theorem rowCount (columns : List (List α)) :
    (orderedCartesian columns).length = (columns.map List.length).prod := by
  induction columns with
  | nil => rfl
  | cons choices columns ih =>
    rw [orderedCartesian, List.map_cons, List.prod_cons, ← ih]
    induction choices with
    | nil => simp
    | cons x xs step => simp [step, Nat.succ_mul, Nat.add_comm]

/-- Only head arrows are skipped. The other coordinates follow the raw
typing order. The suffix contains declarations, supertypes and ranges. -/
structure Query where
  head : List Atom
  rest : List (List Atom)
  suffix : List Atom

def Query.columns (q : Query) : List (List Atom) :=
  q.head.filter (fun t => !isFunctionType t) :: q.rest

def Query.all (q : Query) : List Atom :=
  (orderedCartesian q.columns).map Atom.expression ++ q.suffix

def Query.probe (q : Query) : Option Atom :=
  (firstRow q.columns).map Atom.expression

theorem Query.leading (q : Query) {t : Atom} (hit : q.probe = some t) :
    ∃ later, q.all = t :: later := by
  rw [Query.probe, firstRow_eq, ← List.head?_map] at hit
  obtain ⟨tail, rows⟩ := List.head?_eq_some_iff.mp hit
  exact ⟨tail ++ q.suffix, by rw [Query.all, rows, List.cons_append]⟩

theorem Query.length (q : Query) :
    q.all.length = (q.columns.map List.length).prod + q.suffix.length := by
  rw [Query.all, List.length_append, List.length_map, rowCount]

/-- The shortcut has no negative answer. A failed or unsupported comparison
leaves the entire ordered scan to the original checker. -/
def direct (q : Query) (subject expected : Atom) (before : Frame) : Option ResultSet := do
  let t ← q.probe
  let .success after _ _ _ ← CheckedTypeComparison.compare before expected t | none
  return [(subject, after)]

def full (q : Query) (subject expected : Atom) (before : Frame) : Option ResultSet :=
  (CheckedCastBatch.scan expected before q.all).map (fun c => c.raw subject)

theorem direct_exact (q : Query) (subject expected : Atom) (before : Frame) {out : ResultSet}
    (hit : direct q subject expected before = some out) :
    full q subject expected before = some out := by
  cases h : q.probe with
  | none => simp [direct, h] at hit
  | some t =>
    obtain ⟨later, eq⟩ := q.leading h
    cases checked : CheckedTypeComparison.compare before expected t with
    | none => simp [direct, h, checked] at hit
    | some decision =>
      cases decision with
      | mismatch => simp [direct, h, checked] at hit
      | success after valid unique model =>
        simp [direct, h, checked] at hit
        rw [full, eq, CheckedCastBatch.scan, checked]
        simpa [CheckedCastBatch.Choice.raw] using hit

def cast (q : Query) (subject expected : Atom) (before : Frame) : Option ResultSet :=
  match direct q subject expected before with
  | some out => some out
  | none => full q subject expected before

theorem cast_eq (q : Query) (subject expected : Atom) (before : Frame) :
    cast q subject expected before = full q subject expected before := by
  unfold cast
  split
  · exact (direct_exact q subject expected before ‹_›).symm
  · rfl

theorem cast_licensed (p : TypeMatchingPolicy) (space : Space) (lookup : TypeLookupRel)
    (q : Query) (subject expected : Atom) (before : Frame) {out : ResultSet}
    (queried : lookup before.bindings subject expected q.all)
    (accepted : cast q subject expected before = some out) :
    TypeCastBatchRel space subject expected before.bindings out (lookup := lookup)
      (matching := p.Rel) := by
  rw [cast_eq, full] at accepted
  obtain ⟨choice, _, rfl⟩ := Option.map_eq_some_iff.mp accepted
  exact choice.licensed p space lookup subject queried

/-- The product may not fit in the table used for a complete query.
An empty coordinate still makes the final product empty, even when
an earlier partial product was too large. -/
def fit (limit width : Nat) : Option Nat :=
  if width ≤ limit then some width else none

def extend (limit : Nat) (width : Option Nat) (factor : Nat) : Option Nat :=
  if factor = 0 then some 0 else width.bind fun w => fit limit (w * factor)

theorem extend_fit (limit width factor : Nat) :
    extend limit (fit limit width) factor = fit limit (width * factor) := by
  by_cases zero : factor = 0
  · simp [zero, extend, fit]
  by_cases ok : width ≤ limit
  · simp [extend, zero, fit, ok]
  · have tooMany : ¬ width * factor ≤ limit := by
      have growth := Nat.le_mul_of_pos_right width (Nat.pos_of_ne_zero zero)
      omega
    simp [extend, zero, fit, ok, tooMany]

theorem grow_fit (limit width : Nat) (sizes : List Nat) :
    sizes.foldl (extend limit) (fit limit width) = fit limit (width * sizes.prod) := by
  induction sizes generalizing width with
  | nil => simp
  | cons k ks ih => rw [List.foldl_cons, extend_fit, ih, List.prod_cons, Nat.mul_assoc]

def Query.width (q : Query) (limit : Nat) : Option Nat :=
  (q.columns.map List.length).foldl (extend limit) (fit limit 1)

theorem Query.width_exact (q : Query) (limit : Nat) :
    q.width limit = fit limit (orderedCartesian q.columns).length := by
  rw [width, grow_fit, Nat.one_mul, rowCount]

/-- An oversized table gives no evidence of rejection. The witness
from its first row can still certify a successful cast. This allowance
counts tuple rows only, before adding whole-expression declarations. -/
def limited (limit : Nat) (q : Query) (subject expected : Atom) (before : Frame) :
    Option ResultSet :=
  match q.width limit with
  | some _ => cast q subject expected before
  | none => direct q subject expected before

theorem limited_exact (limit : Nat) (q : Query) (subject expected : Atom) (before : Frame)
    {out : ResultSet} (accepted : limited limit q subject expected before = some out) :
    full q subject expected before = some out := by
  unfold limited at accepted
  split at accepted
  · rwa [cast_eq] at accepted
  · exact direct_exact q subject expected before accepted

theorem limited_licensed (p : TypeMatchingPolicy) (space : Space) (lookup : TypeLookupRel)
    (limit : Nat) (q : Query) (subject expected : Atom) (before : Frame) {out : ResultSet}
    (queried : lookup before.bindings subject expected q.all)
    (accepted : limited limit q subject expected before = some out) :
    TypeCastBatchRel space subject expected before.bindings out (lookup := lookup)
      (matching := p.Rel) := by
  apply cast_licensed p space lookup q subject expected before queried
  rw [cast_eq]
  exact limited_exact limit q subject expected before accepted

variable {Path Answer Retained : Type}

/-- Each step refines the bindings of each surviving path in turn.
Ineligible checks always expand the entire column. -/
structure Check (Path : Type) where
  query : Path → Query
  refine : Path → Atom → Option Path
  eligible : Bool

def Check.expand (c : Check Path) (p : Path) : List Path :=
  (c.query p).all.filterMap (c.refine p)

def Check.one (c : Check Path) (p : Path) : List Path :=
  match (c.query p).probe with
  | none => c.expand p
  | some t => (c.refine p t).toList

theorem Check.one_prefix (c : Check Path) (p : Path) : c.one p <+: c.expand p := by
  unfold one
  split
  · exact List.prefix_refl _
  · rename_i t hit
    obtain ⟨tail, rows⟩ := (c.query p).leading hit
    rw [expand, rows]
    exact List.IsPrefix.filterMap (c.refine p) (show [t] <+: t :: tail from ⟨tail, rfl⟩)

def Check.offer (c : Check Path) (ps : List Path) : List Path :=
  match ps with
  | [p] => if c.eligible then c.one p else c.expand p
  | _ => ps.flatMap c.expand

theorem Check.offer_prefix (c : Check Path) (ps : List Path) :
    c.offer ps <+: ps.flatMap c.expand := by
  unfold offer
  split
  · rename_i p
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split
    · exact c.one_prefix p
    · exact List.prefix_refl _
  · exact List.prefix_refl _

def advance (checks : List (Check Path)) (ps : List Path) : List Path :=
  checks.foldl (fun paths c => paths.flatMap c.expand) ps

def trial (checks : List (Check Path)) (ps : List Path) : List Path :=
  checks.foldl (fun paths c => c.offer paths) ps

theorem trial_prefix (checks : List (Check Path)) {short paths : List Path}
    (initial : short <+: paths) :
    trial checks short <+: advance checks paths := by
  induction checks generalizing short paths with
  | nil => exact initial
  | cons c cs ih => exact ih ((c.offer_prefix short).trans (initial.flatMap c.expand))

/-- The order on paths induces an order on accepted results, including the
bindings returned by the winner. Empty lists are failed paths. -/
structure Call (Path Answer : Type) where
  paths : List Path
  checks : List (Check Path)
  finish : Path → List Answer

def Call.run (x : Call Path Answer) : Trace Answer :=
  (advance x.checks x.paths).map x.finish

def Call.probe (x : Call Path Answer) : Trace Answer :=
  (trial x.checks x.paths).map x.finish

theorem Call.prefix (x : Call Path Answer) :
    x.probe <+: x.run :=
  List.IsPrefix.map x.finish (trial_prefix x.checks (List.prefix_refl x.paths))

def Call.commit (x : Call Path Answer) : Trace Answer :=
  if x.probe.flatten.isEmpty then x.run else x.probe

theorem Call.first (x : Call Path Answer) :
    x.commit.flatten.head? = x.run.flatten.head? := by
  unfold commit
  split
  · rfl
  · rename_i nonempty
    obtain ⟨later, eq⟩ := x.prefix
    rw [← eq, List.flatten_append]
    cases h : x.probe.flatten with
    | nil => simp [h] at nonempty
    | cons => rfl

/-- A caller can retain state besides the answer, for instance a work
counter. The criterion quantifies over each surrounding continuation. -/
def publish (keep : Call Path Answer → Trace Answer → Retained)
    (strategy : Call Path Answer → Trace Answer) (x : Call Path Answer) :
    Trace Answer × Retained :=
  (strategy x, keep x (strategy x))

theorem admission_iff (d : Demand) (reads : covers .first d = true)
    (keep : Call Path Answer → Trace Answer → Retained) (possible : Set (Call Path Answer)) :
    Call.commit ∈ available (publish keep) (publish keep Call.run)
        (boundary (publish keep Call.run) d).future possible ↔
      ∀ x ∈ possible, keep x x.commit = keep x x.run := by
  constructor
  · intro admitted x member
    have self : covers d d = true := (determines_iff d d).mp (fun _ _ h => h)
    exact congrArg Prod.snd (admitted member ⟨d, self⟩)
  · intro kept x member
    apply (boundary (publish keep Call.run) d).sufficient
    exact Prod.ext ((determines_iff .first d).mpr reads _ _ x.first) (kept x member)

theorem first_consumer (resume : Call Path Answer → Option Answer → Retained)
    (possible : Set (Call Path Answer)) :
    let keep := fun x (trace : Trace Answer) => resume x trace.flatten.head?
    Call.commit ∈ available (publish keep) (publish keep Call.run)
        (boundary (publish keep Call.run) .first).future possible := by
  exact (admission_iff .first rfl _ possible).mpr fun x _ => congrArg (resume x) x.first

namespace Controls

def p := Atom.symbol "P"
def q := Atom.symbol "Q"
def pp := Atom.expression [p,p]
def qp := Atom.expression [q,p]
def arrow := Atom.expression [.symbol "->", p]

def productQuery : Query := ⟨[arrow, p, p, q], [[p,q]], [q]⟩


theorem late_zero :
    let sizes := [2^16, 2^16, 0]
    sizes.foldl (extend (2^31)) (some 1) = some 0 ∧
    (sizes.take 2).foldl (extend (2^31)) (some 1) = none := by
  decide

theorem capacity_boundary :
    productQuery.width 5 = none ∧ productQuery.width 6 = some 6 ∧
    limited 5 productQuery p pp Frame.empty = some [(p, Frame.empty.bindings)] ∧
    limited 5 productQuery p qp Frame.empty = none ∧
    limited 6 productQuery p qp Frame.empty = some [(p, Frame.empty.bindings)] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem order_and_multiplicity :
    productQuery.probe = some pp ∧
    productQuery.all = [pp, .expression [p,q], pp, .expression [p,q], qp, .expression [q,q], q] :=
  ⟨rfl, rfl⟩

theorem first_binding :
    direct productQuery p (.var "t") Frame.empty =
      some [(p, Frame.empty.bindings.assign "t" pp)] := by
  rfl

theorem suffix_fallback :
    let query : Query := ⟨[arrow], [[p]], [q]⟩
    query.probe = none ∧ cast query p q Frame.empty = some [(p, Frame.empty.bindings)] :=
  ⟨rfl, rfl⟩

theorem later_type :
    direct productQuery p qp Frame.empty = none ∧
    cast productQuery p qp Frame.empty = some [(p, Frame.empty.bindings)] :=
  ⟨rfl, rfl⟩

theorem all_errors :
    cast productQuery p (.symbol "Absent") Frame.empty =
      some (productQuery.all.map fun t =>
        (mkError p (.badType (.symbol "Absent") t), Frame.empty.bindings)) := by
  rfl

/-- Each answer is the previous binding, extended only if the actual type
agrees. The older binding needs a later type, the newer needs the first. -/
def correlated : Check Bool :=
  ⟨fun _ => productQuery,
   fun later ty => if ty = (if later then pp else qp) then some later else none,
   true⟩

def alternative : Call Bool Bool := ⟨[false,true], [correlated], fun p => [p]⟩

theorem per_parent_unsafe :
    alternative.commit.flatten.head? = some false ∧
    (alternative.paths.flatMap correlated.one).head? = some true :=
  ⟨rfl, rfl⟩

theorem must_retry :
    let x := {alternative with paths := [false]}
    x.probe.flatten = [] ∧ x.commit.flatten = [false] :=
  ⟨rfl, rfl⟩

def duplicated : Call Bool Bool := {alternative with paths := [true]}

theorem first_only :
    duplicated.commit.flatten = [true] ∧ duplicated.run.flatten = [true,true] ∧
      observe .count duplicated.commit ≠ observe .count duplicated.run :=
  ⟨rfl, rfl, by decide⟩

def spent (_ : Call Bool Bool) (t : Trace Bool) := t.length

theorem metered_refusal :
    Call.commit ∉ available (publish spent) (publish spent Call.run)
      (boundary (publish spent Call.run) .first).future {duplicated} := by
  intro valid
  have wrong := (admission_iff .first rfl spent {duplicated}).mp valid duplicated rfl
  exact (by decide : spent duplicated duplicated.commit ≠ spent duplicated duplicated.run) wrong

end Controls

end Mettapedia.Languages.MeTTa.HE.TupleTypingAdmission

