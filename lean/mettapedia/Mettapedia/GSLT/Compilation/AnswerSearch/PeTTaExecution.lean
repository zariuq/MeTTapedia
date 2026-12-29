module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Equations
public import Mettapedia.Languages.MeTTa.PeTTa.CompletedBy

/-!
# Completed searches on the PeTTa equation machine

The input boundary is a moded definition. The output boundary is a PeTTa
program with actual equation heads, argument patterns and bodies. An
implementation supplies a representation of question and answer values,
then checks each collection of matching heads and each body structurally.
A recursive occurrence only checks the call site and its argument syntax.

The observation is the written order of all occurrences with the final
store and input/output preserved. Replacing the list by a multiset is a
corollary. PeTTa collection produces an ordered expression. The body of a
bag-reading collection must work on every ordering of its input.

The fragment includes recursion, nested lets, literal superpositions,
data, conditionals and collection. The list-based PeTTa semantics waits for
a producer to finish and has no rule for an early `once` witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.PeTTaExecution

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Eval (Control clauses)
open CompletedEquations

universe u v
variable {Q : Type u} {V : Type v}

/-- The query includes its input ports and lexical assumptions.
Answer values can themselves be tuples. -/
structure Layout (Q : Type u) (V : Type v) where
  head : Q → String
  inputs : Q → List Atom
  encode : V → Atom

variable {L : Layout Q V} {p : Program} {P : Equations Q V}

def Layout.rows (L : Layout Q V) (p : Program) (q : Q) : List Control :=
  clauses p (L.head q) (L.inputs q)

def Layout.request (L : Layout Q V) (p : Program) (q : Q) : Control :=
  call p (L.head q) (L.inputs q)

/-- Check one branch of a ground call, under its actual matcher bindings.
The induction follows the syntax of a clause. At a call it checks the
port values without unfolding another rule. -/
inductive Body (L : Layout Q V) (p : Program) : Code Q V → Subst → Atom → Prop where
  | empty {env : Subst} :
      Body L p .empty env (.expression [.symbol "empty"])
  | quote {env : Subst} {x : V} {a : Atom} (value : applySubst env a = L.encode x) :
      Body L p (.quote x) env (.expression [.symbol "quote", a])
  | bound {env : Subst} {x : V} {a : String} (value : env.lookup a = some (L.encode x)) :
      Body L p (.quote x) env (.var a)
  | literal {env : Subst} {x : V} {a : String} (value : L.encode x = .symbol a) :
      Body L p (.quote x) env (.symbol a)
  | call {env : Subst} {q : Q} {args : List Atom}
      (site : Invocation p env (L.head q) args (L.inputs q)) :
      Body L p (.call q) env (.expression (.symbol (L.head q) :: args))
  | both {env : Subst} {a b : Code Q V} {e f : Atom}
      (left : Body L p a env e) (right : Body L p b env f) :
      Body L p (.superpose a b) env (.expression [.symbol "superpose", .expression [e, f]])
  | pattern {env : Subst} {a : Code Q V} {k : V → Code Q V} {pat e f : Atom}
      (first : Body L p a env e)
      (miss : ∀ v, SpaceSemantics.matchBinding env pat (L.encode v) = none → k v = .empty)
      (next : ∀ v bound, SpaceSemantics.matchBinding env pat (L.encode v) = some bound →
        Body L p (k v) bound f) :
      Body L p (.letE a k) env (.expression [.symbol "let", pat, e, f])
  | branch {env : Subst} {a : Code Q V} {k : V → Code Q V} {e yes no : Atom}
      (first : Body L p a env e)
      (next : ∀ v, Body L p (k v) env (if L.encode v == Effects.boolean true then yes else no)) :
      Body L p (.letE a k) env (.expression [.symbol "if", e, yes, no])
  | collectPattern {env : Subst} {a : Code Q V} {k : Multiset V → Code Q V} {pat e f : Atom}
      (first : Body L p a env e)
      (miss : ∀ vs : List V, SpaceSemantics.matchBinding env pat (.expression (vs.map L.encode)) = none →
        k vs = .empty)
      (next : ∀ (vs : List V) bound,
        SpaceSemantics.matchBinding env pat (.expression (vs.map L.encode)) = some bound →
        Body L p (k vs) bound f) :
      Body L p (.collapse a k) env (.expression [.symbol "let", pat,
        .expression [.symbol "collapse", e], f])

private theorem binds_fresh {env : Subst} {x : String} (fresh : env.lookup x = none) (v : Atom) :
    SpaceSemantics.matchBinding env (.var x) v = some ((x,v) :: env) := by
  rw [SpaceSemantics.matchBinding_var, BetaInlining.matchValue_atomic _ _ _ (by simp)]
  simp [Mettapedia.Languages.ProcessCalculi.MORK.matchAtom, fresh]

/-- An ordinary fresh variable is a pattern with exactly one match. -/
theorem Body.bind {env : Subst} {a : Code Q V} {k : V → Code Q V} {x : String} {e f : Atom}
    (fresh : env.lookup x = none) (first : Body L p a env e)
    (next : ∀ v, Body L p (k v) ((x, L.encode v) :: env) f) :
    Body L p (.letE a k) env (.expression [.symbol "let", .var x, e, f]) := by
  refine .pattern first ?_ ?_
  · intro v h
    rw [binds_fresh fresh] at h
    cases h
  · intro v bound h
    rw [binds_fresh fresh] at h
    cases h
    exact next v

theorem Body.collect {env : Subst} {a : Code Q V} {k : Multiset V → Code Q V}
    {x : String} {e f : Atom} (fresh : env.lookup x = none) (first : Body L p a env e)
    (next : ∀ vs : List V, Body L p (k vs) ((x, .expression (vs.map L.encode)) :: env) f) :
    Body L p (.collapse a k) env (.expression [.symbol "let", .var x,
      .expression [.symbol "collapse", e], f]) := by
  refine .collectPattern first ?_ ?_
  · intro vs h
    rw [binds_fresh fresh] at h
    cases h
  · intro vs bound h
    rw [binds_fresh fresh] at h
    cases h
    exact next vs

/-- Absence is an empty-list pattern on the completed collection. -/
theorem Body.absent {env : Subst} {a b : Code Q V} {e f : Atom}
    (first : Body L p a env e) (next : Body L p b env f) :
    Body L p (.collapse a fun xs => if xs.card = 0 then b else .empty) env
      (.expression [.symbol "let", .expression [], .expression [.symbol "collapse",e], f]) := by
  refine .collectPattern first ?_ ?_
  · rintro (_|⟨v,vs⟩) h
    · simp [SpaceSemantics.matchBinding, SpaceSemantics.matchValue,
        SpaceSemantics.matchValue.matchValues] at h
    · simp
  · rintro (_|⟨v,vs⟩) bound h <;>
      simp [SpaceSemantics.matchBinding, SpaceSemantics.matchValue,
        SpaceSemantics.matchValue.matchValues] at h
    subst bound
    exact next

/-- An empty selection, one matched body, or a decomposition of consecutive
selected occurrences. Distinct inferences can match the very same inputs. -/
inductive Selection (L : Layout Q V) (p : Program) : Code Q V → List Control → Prop where
  | none : Selection L p .empty []
  | one {a : Code Q V} {env : Subst} {e : Atom} (body : Body L p a env e) :
      Selection L p a [.evaluate env e]
  | join {a b : Code Q V} {left right : List Control}
      (l : Selection L p a left) (r : Selection L p b right) :
      Selection L p (.superpose a b) (left ++ right)

/-- Local obligations only. In particular there is no hypothesis on
termination, on a completed run, or on how many answers the program has. -/
structure Implements (L : Layout Q V) (p : Program) (P : Equations Q V) : Prop where
  arity : ∀ q, OrdinaryCall p (L.head q) (L.inputs q)
  rows : ∀ q, Selection L p (P q) (L.rows p q)

variable {a : Code Q V} {env : Subst} {e : Atom} {cs : List Control}
  {xs ys : List V} {ρ : Replies Q V} {q : Q} {w z : World} {out : Answers}

/-! ## From a finite derivation to a PeTTa computation -/

private theorem choice_end {s t : Search V} :
    Search.choice .written s t (.done xs) ↔
      ∃ ys zs, s (.done ys) ∧ t (.done zs) ∧ xs = ys ++ zs := by
  simp [Search.choice, Search.append]

private theorem filter_cons {f : V → Option Control} {x : V} :
    (x :: xs).filterMap f = (f x).toList ++ xs.filterMap f := by
  cases h : f x <;> simp [h]

private theorem series_batch {k : V → Search V} {f : V → Option Control} (encode : V → Atom)
    (each : ∀ v vs, k v (.done vs) → ∀ w, Batch p (f v).toList w (vs.map encode) w)
    (h : Search.series k (Search.exactList []) xs (.done ys)) (w : World) :
    Batch p (xs.filterMap f) w (ys.map encode) w := by
  induction xs generalizing ys with
  | nil =>
    have eq : ys = [] := Report.done.inj h
    subst ys
    exact .nil _
  | cons x xs ih =>
    obtain ⟨as, bs, first, rest, rfl⟩ := h
    rw [filter_cons,List.map_append]
    exact batch_append_iff.mpr ⟨_,_,_,each x _ first w,ih rest,rfl⟩

private theorem matching_forward {pat value f : Atom}
    (miss : SpaceSemantics.matchBinding env pat value = none → a = .empty)
    (next : ∀ bound, SpaceSemantics.matchBinding env pat value = some bound →
      ∀ {vs}, a.eval .written ρ (.done vs) → Yields p (.evaluate bound f) (vs.map L.encode))
    (h : a.eval .written ρ (.done xs)) (w : World) :
    Batch p (boundBody env pat f value).toList w (xs.map L.encode) w := by
  unfold boundBody
  cases hit : SpaceSemantics.matchBinding env pat value with
  | none =>
    rw [miss hit] at h
    obtain rfl : xs = [] := Report.done.inj (h.resolve_left (by simp))
    exact .nil _
  | some bound => exact batch_singleton_iff.mpr (next bound hit h w)

private theorem Body.forward (written : Body L p a env e)
    (calls : ∀ q vs, ρ q (.done vs) → ∀ w, Batch p (L.rows p q) w (vs.map L.encode) w)
    (h : a.eval .written ρ (.done xs)) :
    Yields p (.evaluate env e) (xs.map L.encode) := by
  induction written generalizing xs with
  | empty =>
    rcases h with bad | same
    · cases bad
    · have eq : xs = [] := Report.done.inj same
      subst xs
      exact .empty _ _
  | quote value =>
    rcases h with bad | same
    · cases bad
    · rw [Report.done.inj same, List.map_singleton, ← value]
      exact .quote _ _ _
  | bound value =>
    rcases h with bad | same
    · cases bad
    · rw [Report.done.inj same]
      exact .bound value
  | literal value =>
    rcases h with bad | same
    · cases bad
    · rw [Report.done.inj same, List.map_singleton, value]
      exact .symbol _ _ _
  | call site =>
    rcases h with bad | witness
    · cases bad
    · exact fun w => site.complete.mpr (sequence_iff.mpr (calls _ _ witness w))
  | both _ _ l r =>
    obtain ⟨as, bs, ha, hb, rfl⟩ := choice_end.mp h
    intro w
    rw [superpose_iff, List.map_append]
    exact .cons (l ha w) (batch_singleton_iff.mpr (r hb w))
  | @pattern env _ k pat e f _ miss _ first next =>
    obtain ⟨vs, ha, rest⟩ := Search.bind_done.mp h
    intro w
    apply (let_iff pat e f).mpr
    refine ⟨w, _, first ha w, ?_⟩
    rw [List.filterMap_map]
    exact series_batch (f := fun v => boundBody env pat f (L.encode v)) L.encode
      (fun v _ hv => matching_forward (L := L) (miss v) (next v) hv) rest w
  | @branch env _ _ e yes no _ _ first next =>
    obtain ⟨vs, ha, rest⟩ := Search.bind_done.mp h
    intro w
    apply (if_iff e yes no).mpr
    refine ⟨w, _, first ha w, ?_⟩
    rw [List.map_map,← List.filterMap_eq_map]
    exact series_batch (f := fun v => some (selectedBody env yes no (L.encode v))) L.encode
      (fun v _ hv w => batch_singleton_iff.mpr (next v hv w)) rest w
  | @collectPattern env _ k pat e f _ miss _ first next =>
    rcases h with ⟨vs, ha, rest⟩ | ⟨_, bad⟩
    · intro w
      apply (let_iff pat _ f).mpr
      refine ⟨w, _, (first ha).collapse w, ?_⟩
      rw [filter_cons,List.filterMap_nil,List.append_nil]
      exact matching_forward (L := L) (miss vs) (next vs) rest w
    · cases bad

private theorem Selection.forward (selection : Selection L p a cs)
    (calls : ∀ q vs, ρ q (.done vs) → ∀ w, Batch p (L.rows p q) w (vs.map L.encode) w)
    (h : a.eval .written ρ (.done xs)) (w : World) :
    Batch p cs w (xs.map L.encode) w := by
  induction selection generalizing xs with
  | none =>
    rcases h with bad | same
    · cases bad
    · have eq : xs = [] := Report.done.inj same
      subst xs
      exact .nil _
  | one body => exact batch_singleton_iff.mpr (body.forward calls h w)
  | join _ _ l r =>
    obtain ⟨as, bs, ha, hb, rfl⟩ := choice_end.mp h
    exact batch_append_iff.mpr ⟨w, _, _, l ha, r hb, List.map_append⟩

/-- A completed report, even in a recursive program, determines a finite
run from any initial world. -/
theorem Implements.forward (impl : Implements L p P)
    (h : P.runs .written q (.done xs)) :
    Yields p (L.request p q) (xs.map L.encode) := by
  let ok : Replies Q V := fun q r =>
    ∀ vs, r = .done vs → ∀ w, Batch p (L.rows p q) w (vs.map L.encode) w
  have sound : P.runs .written ≤ ok := by
    refine Reported.least (fun _ _ h => by cases h) ?_
    intro ρ below q r report ys same
    subst r
    exact (impl.rows q).forward (ρ := ρ) (fun q vs d => below q _ d vs rfl) report
  exact fun w => (supplied_call_iff (impl.arity q)).mpr (sound q _ h xs rfl w)

/-! ## From a PeTTa completion to a source report -/

variable {n : Nat}

private theorem batch_series {k : V → Search V} {f : V → Option Control} (encode : V → Atom)
    (each : ∀ v w out z, BatchBy p n (f v).toList w out z →
      ∃ vs, k v (.done vs) ∧ vs.map encode = out ∧ w = z)
    (h : BatchBy p n (xs.filterMap f) w out z) :
    ∃ ys, Search.series k (Search.exactList []) xs (.done ys) ∧
      ys.map encode = out ∧ w = z := by
  induction xs generalizing w out with
  | nil =>
    cases h
    exact ⟨[], rfl, rfl, rfl⟩
  | cons x xs ih =>
    rw [filter_cons] at h
    obtain ⟨mid, hs, ts, head, tail, rfl⟩ := h.split
    obtain ⟨a, ha, rfl, state⟩ := each x _ _ _ head
    obtain ⟨b, hb, rfl, state'⟩ := ih tail
    exact ⟨a ++ b, ⟨a, b, ha, hb, rfl⟩, List.map_append, state.trans state'⟩

private theorem matching_backward {pat value f : Atom}
    (miss : SpaceSemantics.matchBinding env pat value = none → a = .empty)
    (next : ∀ bound, SpaceSemantics.matchBinding env pat value = some bound →
      ∀ {w z out}, By p n (.evaluate bound f) w out z →
        ∃ vs, a.eval .written ρ (.done vs) ∧ vs.map L.encode = out ∧ w = z)
    (h : BatchBy p n (boundBody env pat f value).toList w out z) :
    ∃ vs, a.eval .written ρ (.done vs) ∧ vs.map L.encode = out ∧ w = z := by
  unfold boundBody at h
  cases hit : SpaceSemantics.matchBinding env pat value with
  | none =>
    rw [hit] at h
    cases h
    rw [miss hit]
    exact ⟨[],Or.inr rfl,rfl,rfl⟩
  | some bound =>
    rw [hit] at h
    exact next bound hit h.only

private theorem pattern_by {pat e f : Atom}
    (h : By p n (.evaluate env (.expression [.symbol "let",pat,e,f])) w out z) :
    ∃ u vs, By p n (.evaluate env e) w vs u ∧
      BatchBy p n (vs.filterMap (boundBody env pat f)) u out z := by
  obtain ⟨mid,vs,computed,after⟩ := h.push (d := .evaluate env e) (.bind env pat f)
    (fun values => .sequence (values.filterMap (boundBody env pat f)) [])
    (.let_enter rfl) (fun _ _ => .binding_return rfl rfl)
  exact ⟨mid,vs,computed,after.batch⟩

private theorem Body.backward (written : Body L p a env e)
    (calls : ∀ j < n, ∀ q w out z, BatchBy p j (L.rows p q) w out z →
      ∃ vs, ρ q (.done vs) ∧ vs.map L.encode = out ∧ w = z)
    (h : By p n (.evaluate env e) w out z) :
    ∃ vs, a.eval .written ρ (.done vs) ∧ vs.map L.encode = out ∧ w = z := by
  induction written generalizing w out z with
  | empty =>
    obtain ⟨rfl, rfl⟩ := empty_iff.mp h.completes
    exact ⟨[], Or.inr rfl, rfl, rfl⟩
  | @quote _ x _ value =>
    obtain ⟨rfl, rfl⟩ := (quote_iff _).mp h.completes
    exact ⟨[x], Or.inr rfl, by rw [value, List.map_singleton], rfl⟩
  | @bound _ x _ value =>
    obtain ⟨rfl, rfl⟩ := (Yields.bound value).completes_iff.mp h.completes
    exact ⟨[x], Or.inr rfl, rfl, rfl⟩
  | @literal _ x _ value =>
    obtain ⟨rfl, rfl⟩ := (symbol_iff _).mp h.completes
    exact ⟨[x], Or.inr rfl, by rw [List.map_singleton, value], rfl⟩
  | @call _ q _ site =>
    obtain ⟨j, lt, rows⟩ := site.smaller h
    obtain ⟨vs, reported, eq, state⟩ := calls j lt q w out z rows.batch
    exact ⟨_, Or.inr reported, eq, state⟩
  | @both env _ _ e f _ _ l r =>
    have step := h.next (u := w) (d := .sequence [.evaluate env e, .evaluate env f] [])
      (.superpose_enter (bindings := env) (alternatives := [e, f]) rfl)
    obtain ⟨mid, left, right, head, tail, rfl⟩ := step.batch.cons_cases
    obtain ⟨as, ha, rfl, state⟩ := l head
    obtain ⟨bs, hb, rfl, state'⟩ := r tail.only
    exact ⟨as ++ bs, choice_end.mpr ⟨_, _, ha, hb, rfl⟩, List.map_append, state.trans state'⟩
  | @pattern env _ k pat e f _ miss _ first next =>
    obtain ⟨mid, values, computed, tail⟩ := pattern_by h
    obtain ⟨vs, reported, rfl, state⟩ := first computed
    rw [List.filterMap_map] at tail
    obtain ⟨ys, trace, eq, state'⟩ := batch_series (k := fun v => (k v).eval .written ρ)
      (f := fun v => boundBody env pat f (L.encode v)) L.encode
      (fun v _ _ _ hv => matching_backward (L := L) (miss v) (next v) hv) tail
    exact ⟨ys, Search.bind_done.mpr ⟨vs, reported, trace⟩, eq, state.trans state'⟩
  | @branch env _ k e yes no _ _ first next =>
    obtain ⟨mid, values, computed, tail⟩ := h.push (d := .evaluate env e)
      (.branch env yes no) (fun vs => .sequence (vs.map (selectedBody env yes no)) [])
      (.if_enter rfl) (fun _ _ => .if_return rfl rfl)
    obtain ⟨vs, reported, rfl, state⟩ := first computed
    rw [List.map_map,← List.filterMap_eq_map] at tail
    obtain ⟨ys, trace, eq, state'⟩ := batch_series (k := fun v => (k v).eval .written ρ)
      (f := fun v => some (selectedBody env yes no (L.encode v))) L.encode
      (fun v _ _ _ hv => next v hv.only) tail.batch
    exact ⟨ys, Search.bind_done.mpr ⟨vs, reported, trace⟩, eq, state.trans state'⟩
  | @collectPattern env _ k pat e f _ miss _ first next =>
    obtain ⟨mid, values, computed, tail⟩ := pattern_by h
    obtain ⟨answers, producer, rfl⟩ := computed.collapse
    obtain ⟨vs, reported, rfl, state⟩ := first producer
    rw [filter_cons,List.filterMap_nil,List.append_nil] at tail
    obtain ⟨ys, trace, eq, state'⟩ :=
      matching_backward (L := L) (miss vs) (next vs) tail
    exact ⟨ys, Or.inl ⟨vs, reported, trace⟩, eq, state.trans state'⟩

private theorem Selection.backward (selection : Selection L p a cs)
    (calls : ∀ j < n, ∀ q w out z, BatchBy p j (L.rows p q) w out z →
      ∃ vs, ρ q (.done vs) ∧ vs.map L.encode = out ∧ w = z)
    (h : BatchBy p n cs w out z) :
    ∃ vs, a.eval .written ρ (.done vs) ∧ vs.map L.encode = out ∧ w = z := by
  induction selection generalizing w out z with
  | none =>
    cases h
    exact ⟨[], Or.inr rfl, rfl, rfl⟩
  | one body => exact body.backward calls h.only
  | join _ _ l r =>
    obtain ⟨mid, left, right, head, tail, rfl⟩ := h.split
    obtain ⟨as, ha, rfl, state⟩ := l head
    obtain ⟨bs, hb, rfl, state'⟩ := r tail
    exact ⟨as ++ bs, choice_end.mpr ⟨_, _, ha, hb, rfl⟩, List.map_append, state.trans state'⟩

/-- The induction measure is the actual available transition count. The
backward proof cannot appeal to a completion still to be justified. -/
private theorem Implements.reflect_rows (impl : Implements L p P)
    (h : BatchBy p n (L.rows p q) w out z) :
    ∃ vs, P.runs .written q (.done vs) ∧ vs.map L.encode = out ∧ w = z := by
  induction n using Nat.strong_induction_on generalizing q w out z with
  | ind n ih =>
    obtain ⟨vs, proof, eq, state⟩ := (impl.rows q).backward (ρ := P.runs .written)
      (fun j lt _ _ _ _ child => ih j lt child) h
    exact ⟨vs, (congrFun (P.unfold_at .written q) (.done vs)) ▸ proof, eq, state⟩

theorem Implements.reflect (impl : Implements L p P)
    (h : Completes p (L.request p q) w out z) :
    ∃ vs, P.runs .written q (.done vs) ∧ vs.map L.encode = out ∧ w = z := by
  obtain ⟨n, hn⟩ := completes_iff_run.mp h
  obtain ⟨_, _, selected⟩ := (impl.arity q).supplied.smaller (n := n) (w := w) (xs := out) (z := z) hn
  exact impl.reflect_rows (q := q) selected.batch

theorem Implements.complete_iff (impl : Implements L p P) :
    Completes p (L.request p q) w out z ↔
      ∃ vs, P.runs .written q (.done vs) ∧ vs.map L.encode = out ∧ w = z := by
  refine ⟨impl.reflect, ?_⟩
  rintro ⟨vs, h, rfl, rfl⟩
  exact impl.forward h w

/-- A faithful value representation rules out confusing two different
answer tuples even when all other parts of the run agree. -/
theorem Implements.ordered_iff (impl : Implements L p P)
    (faithful : Function.Injective L.encode) :
    Completes p (L.request p q) w (xs.map L.encode) z ↔
      P.runs .written q (.done xs) ∧ w = z := by
  rw [impl.complete_iff]
  constructor
  · rintro ⟨vs, h, eq, state⟩
    exact ⟨(List.map_injective_iff.mpr faithful eq) ▸ h, state⟩
  · rintro ⟨h, rfl⟩
    exact ⟨xs, h, rfl, rfl⟩

/-- The public bag observation of a PeTTa call, including the final world. -/
def ReturnsBag (L : Layout Q V) (p : Program) (q : Q) (w : World) (m : Multiset V)
    (z : World) : Prop :=
  ∃ out : Answers, Completes p (L.request p q) w out z ∧ (out : Multiset Atom) = m.map L.encode

theorem Implements.bag_iff (impl : Implements L p P)
    (faithful : Function.Injective L.encode) (m : Multiset V) :
    ReturnsBag L p q w m z ↔ P.Returns .written q m ∧ w = z := by
  constructor
  · rintro ⟨out, h, readback⟩
    obtain ⟨vs, reported, rfl, state⟩ := impl.reflect h
    exact ⟨⟨vs, reported, Multiset.map_injective faithful readback⟩, state⟩
  · rintro ⟨⟨vs, reported, rfl⟩, rfl⟩
    exact ⟨_, impl.forward reported w, rfl⟩

/-- From a definition, through the moded equation compiler, to the actual
declarative run judgment. In particular a finite empty bag has a run, and
an unfinished search cannot justify one. -/
theorem compiled_bag_iff {D : Definition Q V} (impl : Implements L p (compile D))
    (faithful : Function.Injective L.encode) (m : Multiset V) :
    ReturnsBag L p q w m z ↔ D.Ends .written q m ∧ w = z := by
  rw [impl.bag_iff faithful, compile_iff]

end Mettapedia.GSLT.Compilation.AnswerSearch.PeTTaExecution
