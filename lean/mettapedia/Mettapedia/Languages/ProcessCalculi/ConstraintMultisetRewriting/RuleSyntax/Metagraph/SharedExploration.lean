module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AcknowledgedExploration
public import Mettapedia.Machines.Cursor.OrderedAlternatives
import all Init.Data.List.Sort.Basic

/-!
# Independent readers of a shared exploration

One explorer retains the latest frontier. Earlier readers use only their
own observations of it. A reader ahead of the others advances the same
frontier one expansion at a time. Refusal and completion are absorbing.

The comparison is with independent searches at the requested cuts. The
cost counts state visits, including a refused visit. A physical reader can
charge more inside an expansion. A view can include that meter, or withhold
all terminal states until the search finishes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.SharedExploration

open Search.StructuralBreadthFirst AcknowledgedExploration

variable {K V O : Type} [LinearOrder K]

structure Cache (K V O : Type) where
  past : List O
  tip : Report K V

variable (rd : Reader K V) (observe : Report K V → O) (f : Frontier K) (v : V)

def initial : Cache K V O := ⟨[], run rd 0 f v⟩

def grow : Nat → Cache K V O → Cache K V O
  | 0, c => c
  | n+1, c =>
    match c.tip.cut with
    | .budget _ => grow n ⟨c.past ++ [observe c.tip], resume rd 1 c.tip⟩
    | _ => c

def ensure (requested : Nat) (c : Cache K V O) :=
  grow rd observe (requested - c.past.length) c

def readAt (requested : Nat) (c : Cache K V O) :=
  c.past[requested]?.getD (observe c.tip)

structure Valid (c : Cache K V O) : Prop where
  tip : c.tip = run rd c.past.length f v
  work : c.tip.work = c.past.length
  past : ∀ i < c.past.length, c.past[i]? = some (observe (run rd i f v))

theorem initial_valid : Valid rd observe f v (initial rd f v) := by
  refine ⟨rfl, ?_, by simp [initial]⟩
  simp only [initial, run, List.length_nil]
  split <;> rfl

private theorem unfinished {n : Nat} {w : V} (h : (run rd n f v).cut = .budget w) :
    (run rd n f v).frontier.queue ≠ [] ∧ (run rd n f v).published = n := by
  induction n generalizing f v with
  | zero =>
    cases q : f.queue <;> simp [run, q] at h ⊢
  | succ n ih =>
    cases q : f.queue with
    | nil => simp [run, q] at h
    | cons k ks =>
      cases hit : rd v k with
      | none => simp [run, q, hit] at h
      | some pair =>
        obtain ⟨next, edges⟩ := pair
        simp only [run, q, hit, add] at h ⊢
        obtain ⟨live, cost⟩ := ih _ _ h
        exact ⟨live, by omega⟩

private theorem push_valid {c : Cache K V O} (h : Valid rd observe f v c)
    {w : V} (active : c.tip.cut = .budget w) :
    Valid rd observe f v ⟨c.past ++ [observe c.tip], resume rd 1 c.tip⟩ := by
  have fact := unfinished rd f v (n := c.past.length) (w := w) (h.tip ▸ active)
  rw [← h.tip] at fact
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, split_budget, h.tip]
  · have one : (run rd 1 c.tip.frontier w).work = 1 := by
      cases q : c.tip.frontier.queue with
      | nil => exact (fact.1 q).elim
      | cons k ks =>
        cases hit : rd w k with
        | none => simp [run, q, hit]
        | some pair =>
          obtain ⟨next, edges⟩ := pair
          simp [run, q, hit, add]
          split <;> rfl
    simp [resume, active, add, one, fact.2]
  · intro i bound
    simp only [List.length_append, List.length_singleton] at bound
    by_cases earlier : i < c.past.length
    · rw [List.getElem?_append_left earlier]
      exact h.past i earlier
    · have eq : i = c.past.length := by omega
      simp [eq, h.tip]

/-- Every new point costs one visit. A final point needs no further visits,
even for a request beyond the end of the search. -/
theorem grow_exact (n : Nat) (c : Cache K V O) (h : Valid rd observe f v c) :
    let d := grow rd observe n c
    Valid rd observe f v d ∧ d.tip = run rd (c.past.length+n) f v ∧
      d.past.length ≤ c.past.length+n := by
  induction n generalizing c with
  | zero => exact ⟨h, h.tip, le_rfl⟩
  | succ n ih =>
    cases cut : c.tip.cut with
    | budget w =>
      have next := ih _ (push_valid rd observe f v h cut)
      simpa only [grow, cut, List.length_append, List.length_singleton, Nat.add_assoc,
        Nat.add_comm 1 n] using next
    | finished w | refused w =>
      simp only [grow, cut, split_budget, ← h.tip, resume]
      simp [h]

/-- A request for an older cut sees what was known at that cut. A
later reader's discoveries cannot leak into this observation. -/
theorem request_exact (i : Nat) (c : Cache K V O) (h : Valid rd observe f v c) :
    let d := ensure rd observe i c
    Valid rd observe f v d ∧ readAt observe i d = observe (run rd i f v) ∧
      d.tip = run rd (max c.tip.work i) f v := by
  by_cases earlier : i < c.past.length
  · simp only [ensure, Nat.sub_eq_zero_of_le earlier.le, grow]
    exact ⟨h, by simp [readAt, h.past i earlier], by rw [h.work, max_eq_left earlier.le, h.tip]⟩
  · obtain ⟨valid, tip, len⟩ := grow_exact rd observe f v (i - c.past.length) c h
    have eq : c.past.length + (i - c.past.length) = i := by omega
    rw [eq] at tip len
    refine ⟨valid, ?_, ?_⟩
    · simp [readAt, ensure, List.getElem?_eq_none len, tip]
    · rw [h.work, max_eq_right (by omega : c.past.length ≤ i)]
      exact tip

/-- The comparison index is a request limit. When exploration settles
early its actual number of visits can be strictly smaller. -/
private theorem furthest {c : Cache K V O} (h : Valid rd observe f v c)
    {k : Nat} (old : c.tip = run rd k f v) (i : Nat) :
    run rd (max c.tip.work i) f v = run rd (max k i) f v := by
  by_cases active : ∃ w, c.tip.cut = .budget w
  · obtain ⟨w, hw⟩ := active
    have a := (unfinished rd f v (n := k) (w := w) (old ▸ hw)).2
    have b := (unfinished rd f v (n := c.past.length) (w := w) (h.tip ▸ hw)).2
    rw [← old] at a
    rw [← h.tip] at b
    rw [h.work, ← b, a]
  · have settled (j : Nat) (eq : c.tip = run rd j f v) :
        run rd (max j i) f v = c.tip := by
      conv_lhs => rw [← Nat.add_sub_of_le (le_max_left j i), split_budget, ← eq]
      cases cut : c.tip.cut with
      | budget w => exact (active ⟨w, cut⟩).elim
      | finished _ | refused _ => simp [resume, cut]
    rw [h.work, settled c.past.length h.tip, settled k old]

/-- For any interleaving, including revisits and two readers at the same
cut, actual expansion work equals that of the furthest request alone. -/
theorem interleaving (requests : List Nat) (c : Cache K V O)
    (h : Valid rd observe f v c) {n : Nat} (eq : c.tip = run rd n f v) :
    let d := requests.foldl (fun s i => ensure rd observe i s) c
    Valid rd observe f v d ∧ d.tip = run rd (requests.foldl max n) f v ∧
      d.past.length = (run rd (requests.foldl max n) f v).work := by
  induction requests generalizing c n with
  | nil => exact ⟨h, eq, h.work.symm.trans (congrArg Report.work eq)⟩
  | cons i rest ih =>
    obtain ⟨valid, _, tip⟩ := request_exact rd observe f v i c h
    exact ih _ valid (tip.trans (furthest rd observe f v h eq i))

/-- The projection offered to a client that requires all terminal states.
A cycle test or another constraint on final reports can further narrow it. -/
def complete (accept : Frontier K → Bool) (r : Report K V) : Option (List K) :=
  match r.cut with
  | .finished _ => if accept r.frontier then some r.frontier.terminals else none
  | _ => none

/-- A reader held at an earlier budget cannot publish the result found
by another one. Any published list comes from completed exploration of
the original successor relation at the number of acknowledged visits. -/
theorem delivered (accept : Frontier K → Bool) (raw : K → List K)
    (sound : V → Prop) (startOK : sound v)
    (honest : ∀ a k b es, sound a → rd a k = some (b,es) →
      sound b ∧ ∀ j, j ∈ es ↔ j ∈ raw k)
    (i : Nat) (c : Cache K V (Option (List K))) (h : Valid rd (complete accept) f v c)
    (allowed : Bool) (ys : List K) :
    (if allowed then readAt (complete accept) i (ensure rd (complete accept) i c) else none) = some ys ↔
      let r := run rd i f v
      let search := explore raw r.published f
      allowed = true ∧ (∃ w, r.cut = .finished w) ∧ accept search = true ∧
        search.terminals = ys := by
  have point := (request_exact rd (complete accept) f v i c h).2.1
  obtain ⟨same, _⟩ := prefix_exact rd raw sound honest i f v startOK
  dsimp only at same ⊢
  rw [point]
  cases allowed <;> cases cut : (run rd i f v).cut <;> simp [complete, cut, same]

/-! ## Changing the rules after a cut

The graph stores a row for every expanded state, including those with no
successors. The rulebook may change on pending states. The check concerns
the graph observer, which sees the canonical successor set at each state.
The costs of finding the successors and individual proofs lie outside it.
-/

def recheck (now : K → List K) (s : Frontier K) : Bool :=
  s.edges.all fun row => decide (row.2.toFinset = (now row.1).toFinset)

variable (old now : K → List K)

private theorem recheck_step :
    recheck now (expand old f) = true ↔
      recheck now f = true ∧ expand old f = expand now f := by
  cases q : f.queue with
  | nil => simp [expand, q]
  | cons k ks =>
    have key : recheck now (expand old f) = true ↔
        recheck now f = true ∧ (old k).toFinset = (now k).toFinset := by
      simp [recheck, expand, q]
    rw [key]
    constructor
    · rintro ⟨before, same⟩
      exact ⟨before, by simp only [expand, q, same]⟩
    · rintro ⟨before, same⟩
      rw [same] at key
      exact key.mp (by simpa [recheck, expand, q] using before)

private theorem recheck_prefix (n : Nat) (ok : recheck now (explore old n f) = true) :
    recheck now f = true ∧
      ∀ i ≤ n, explore old i f = explore now i f := by
  induction n generalizing f with
  | zero =>
    refine ⟨ok, ?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    obtain ⟨step, tail⟩ := ih (expand old f) ok
    obtain ⟨before, same⟩ := (recheck_step f old now).mp step
    refine ⟨before, ?_⟩
    rintro (_ | i) hi
    · rfl
    · change explore old i (expand old f) = explore now i (expand now f)
      rw [tail i (by omega), same]

private theorem recheck_self (n : Nat) (ok : recheck now f = true) :
    recheck now (explore now n f) = true := by
  induction n generalizing f with
  | zero => exact ok
  | succ n ih =>
    exact ih (expand now f) ((recheck_step f now now).mpr ⟨ok, rfl⟩)

/-- Local checking of exactly the recorded rows is necessary and sufficient
for the full graph at the cut. Unvisited states have no obligations. -/
theorem recheck_iff (root : K) (n : Nat) :
    recheck now (explore old n (start root)) = true ↔
      explore old n (start root) = explore now n (start root) := by
  constructor
  · intro ok
    exact (recheck_prefix (start root) old now n ok).2 n le_rfl
  · intro same
    rw [same]
    exact recheck_self (start root) now n (by simp [recheck, start])

/-- A retained reader may have refused a request. Count only its published
rows when interpreting the graph under another set of rules. -/
theorem recheck_saved (root : K) (sound : V → Prop) (startOK : sound v)
    (honest : ∀ a k b es, sound a → rd a k = some (b,es) →
      sound b ∧ ∀ j, j ∈ es ↔ j ∈ old k)
    (c : Cache K V O) (h : Valid rd observe (start root) v c) :
    recheck now c.tip.frontier = true ↔
      c.tip.frontier = explore now c.tip.published (start root) := by
  obtain ⟨eq, _⟩ := prefix_exact rd old sound honest c.past.length (start root) v startOK
  rw [h.tip, eq]
  exact recheck_iff old now root _

/-- The retained prefix has the new reading at every earlier visit.
Use the revised rules for every expansion after the cut. -/
theorem resume_revised (root : K) (n : Nat)
    (ok : recheck now (explore old n (start root)) = true) :
    (∀ i ≤ n, explore old i (start root) = explore now i (start root)) ∧
    ∀ more, explore now more (explore old n (start root)) =
      explore now (n + more) (start root) := by
  refine ⟨(recheck_prefix (start root) old now n ok).2, ?_⟩
  intro more
  rw [(recheck_iff old now root n).mp ok, Nat.add_comm]
  simp only [explore, Function.iterate_add_apply]

/-! ## Pausing inside one expansion

The graph observer gets one whole row. The underlying machine enumerates
ports of a rule in order. A solution may make no successor. Retain the
occurrences of equal answers, and hide every tentative edge until all
branches, including unsuccessful ones, have finished. The meter counts
port-machine transitions, with a tick to open and one to publish a row.
This models logical work. It does not bound the time to solve a constraint.
-/

namespace Probes

open Mettapedia.Machines.Cursor

variable {X R : Type}

/-- Each rule starts with its own environment. An input port may use
bindings produced at earlier ports to choose its next posting. -/
structure Rules (K X R : Type) where
  plans : K → List (X × List (OrderedAlternatives.Port X R))
  decide : K → X → Option K

variable (d : Rules K X R)

def initialStack (k : K) : OrderedAlternatives.Frontier X R :=
  (d.plans k).map fun (x,ps) => .enter x ps

/-- Independent, recursive reading of the rules, with ordered occurrences. -/
def successors (k : K) : List K :=
  ((d.plans k).flatMap fun (x,ps) => OrderedAlternatives.run ps x).filterMap (d.decide k)

def extra (k : K) : Nat := 1 + OrderedAlternatives.work (initialStack d k)

structure Partial (K X R : Type) where
  todo : OrderedAlternatives.Frontier X R
  found : List K
  visits : Nat

structure State (K X R : Type) where
  graph : Frontier K
  pending : Option (Partial K X R)

def meter (s : State K X R) : Meter K :=
  ⟨s.graph, (s.pending.map fun p => p.visits + 1).getD 0⟩

def ready (k : K) (p : Partial K X R) : Prop :=
  p.found.reverse ++ (OrderedAlternatives.answers p.todo).filterMap (d.decide k) = successors d k ∧
  p.visits + OrderedAlternatives.work p.todo = OrderedAlternatives.work (initialStack d k)

def valid (s : State K X R) : Prop :=
  match s.pending, s.graph.queue with
  | none, _ => True
  | some p, k :: _ => ready d k p
  | some _, [] => False

def record (k : K) (p : Partial K X R) (hit : Option X)
    (tail : OrderedAlternatives.Frontier X R) : Partial K X R :=
  let found := match hit.bind (d.decide k) with
    | none => p.found
    | some j => j :: p.found
  ⟨tail, found, p.visits+1⟩

def advance (s : State K X R) : State K X R :=
  match s.graph.queue with
  | [] => s
  | k :: _ =>
    match s.pending with
    | none => ⟨s.graph, some ⟨initialStack d k, [], 0⟩⟩
    | some p =>
      match OrderedAlternatives.tick p.todo with
      | none => ⟨expand (fun _ => p.found.reverse) s.graph, none⟩
      | some (hit,tail) => ⟨s.graph, some (record d k p hit tail)⟩

omit [LinearOrder K] in
private theorem opened (k : K) :
    ready d k ⟨initialStack d k, [], 0⟩ := by
  simp [ready, initialStack, OrderedAlternatives.answers, List.flatMap_map,
    OrderedAlternatives.Frame.answers, successors]

omit [LinearOrder K] in
private theorem consumed {k : K} {p : Partial K X R} (ok : ready d k p)
    {hit : Option X} {tail : OrderedAlternatives.Frontier X R}
    (step : OrderedAlternatives.tick p.todo = some (hit,tail)) :
    ready d k (record d k p hit tail) ∧ p.visits + 1 < extra d k := by
  obtain ⟨answers, cost⟩ := ok
  have work := OrderedAlternatives.tick_work step
  rw [OrderedAlternatives.tick_answers step, List.filterMap_append] at answers
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · cases hit with
    | none => simpa [record] using answers
    | some x =>
      cases h : d.decide k x <;> simpa [record, h] using answers
  · simp only [record]
    omega
  · unfold extra
    omega

/-- One step on the actual pending alternatives has the same graph and
price observation as the meter with the recursive rule interpretation.
In particular, reaching one answer never licenses an early terminal. -/
theorem advance_exact (s : State K X R) (ok : valid d s) :
    valid d (advance d s) ∧ meter (advance d s) =
      tick (successors d) (extra d) (meter s) := by
  cases q : s.graph.queue with
  | nil => simp [advance, q, tick, meter, ok]
  | cons k ks =>
    cases a : s.pending with
    | none =>
      have cheap : 0 < extra d k := by simp [extra]
      simp [advance, q, a, valid, opened, meter, tick, cheap]
    | some p =>
      have hp : ready d k p := by simpa [valid, q, a] using ok
      cases h : OrderedAlternatives.tick p.todo with
      | some pair =>
        obtain ⟨hit, tail⟩ := pair
        obtain ⟨next, cheap⟩ := consumed d hp h
        constructor
        · simpa only [valid, advance, q, a, h] using next
        · simp [advance, q, a, h, meter, tick, cheap, record]
      | none =>
        have empty : p.todo = [] := by
          cases eq : p.todo with
          | nil => rfl
          | cons b bs =>
            obtain ⟨u, t, e⟩ := OrderedAlternatives.tick_some b bs
            rw [eq, e] at h
            contradiction
        obtain ⟨same, cost⟩ := hp
        simp [empty, OrderedAlternatives.answers] at same
        simp [empty, OrderedAlternatives.work] at cost
        have paid : p.visits + 1 = extra d k := by
          simp [extra, cost, OrderedAlternatives.work, Nat.add_comm]
        have publish : expand (fun _ => p.found.reverse) s.graph =
            expand (successors d) s.graph := expand_here q (fun _ => by rw [same])
        simp [advance, q, a, h, valid, meter, tick, paid, publish]

theorem visits (s : State K X R) (ok : valid d s) (n : Nat) :
    valid d ((advance d)^[n] s) ∧
      meter ((advance d)^[n] s) = (tick (successors d) (extra d))^[n] (meter s) := by
  induction n with
  | zero => exact ⟨ok, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨next, eq⟩ := advance_exact d _ ih.1
    exact ⟨next, eq.trans (congrArg _ ih.2)⟩

omit [LinearOrder K] in
/-- Changing the decision on untried proposals can change the suffix.
When the outstanding decisions agree, the saved frame is reusable for
the ordered, metered reading exactly when both observables agree. -/
theorem keep_iff (other : Rules K X R) (k : K) (p : Partial K X R)
    (before : ready d k p)
    (remaining : ∀ x ∈ OrderedAlternatives.answers p.todo, d.decide k x = other.decide k x) :
    ready other k p ↔ successors d k = successors other k ∧ extra d k = extra other k := by
  have eq : (OrderedAlternatives.answers p.todo).filterMap (d.decide k) =
      (OrderedAlternatives.answers p.todo).filterMap (other.decide k) := by
    generalize OrderedAlternatives.answers p.todo = xs at *
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have tail := ih (fun y hy => remaining y (List.mem_cons_of_mem _ hy))
      simp only [List.filterMap_cons, remaining x List.mem_cons_self, tail]
  obtain ⟨answers, cost⟩ := before
  unfold ready extra
  rw [← eq, answers, cost, Nat.add_left_cancel_iff]

theorem split_visits (s : State K X R) (ok : valid d s) (first more : Nat) :
    meter ((advance d)^[more] ((advance d)^[first] s)) =
      (tick (successors d) (extra d))^[first + more] (meter s) := by
  rw [← Function.iterate_add_apply, Nat.add_comm]
  exact (visits d s ok _).2

namespace Single

open OrderedAlternatives

/-- Retain both the rule occurrence and the result occurrence of
its ordered match. Equal substitutions can occupy different slots. -/
def matchesAt (k : K) (i : Fin (d.plans k).length) : List X :=
  OrderedAlternatives.run ((d.plans k).get i).2 ((d.plans k).get i).1

structure Firing (k j : K) where
  position : Fin (d.plans k).length
  slot : Fin (matchesAt d k position).length
  accepted : d.decide k ((matchesAt d k position).get slot) = some j

omit [LinearOrder K] in
theorem firing_iff (k j : K) : Nonempty (Firing d k j) ↔ j ∈ successors d k := by
  simp only [successors, List.mem_filterMap, List.mem_flatMap]
  constructor
  · rintro ⟨⟨i,r,h⟩⟩
    exact ⟨_, ⟨_, List.get_mem _ i, List.get_mem (matchesAt d k i) r⟩, h⟩
  · rintro ⟨x, ⟨a, m, h⟩, e⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
    change x ∈ matchesAt d k i at h
    obtain ⟨r,rfl⟩ := List.mem_iff_get.mp h
    exact ⟨⟨i,r,e⟩⟩

/-- The scan ends at the first state boundary. Further grants cannot
start a second expansion. -/
def probe (k : K) (p : Partial K X R) : Partial K X R :=
  match OrderedAlternatives.tick p.todo with
  | none => p
  | some (hit,tail) => record d k p hit tail

def grant (k : K) (p : Partial K X R) (n : Nat) := (probe d k)^[n] p

omit [LinearOrder K] in
theorem grants (k : K) (p : Partial K X R) (ok : ready d k p) (ns : List Nat) :
    let q := ns.foldl (grant d k) p
    ready d k q ∧ work q.todo = work p.todo - ns.sum := by
  have one (q : Partial K X R) (h : ready d k q) (n : Nat) :
      ready d k (grant d k q n) ∧ work (grant d k q n).todo = work q.todo - n := by
    induction n generalizing q with
    | zero => exact ⟨h, rfl⟩
    | succ n ih =>
      unfold grant
      rw [Function.iterate_succ_apply]
      cases e : q.todo with
      | nil =>
        have same : probe d k q = q := by simp [probe,e,OrderedAlternatives.tick]
        rw [same]
        simpa [grant,e,work] using ih q h
      | cons a rest =>
        obtain ⟨hit,tail,step⟩ := tick_some a rest
        rw [← e] at step
        have next := (consumed d h step).1
        rw [probe, step, ← e, tick_work step]
        simpa [grant, record] using ih _ next
  induction ns generalizing p with
  | nil => exact ⟨ok, rfl⟩
  | cons n ns ih =>
    obtain ⟨h,w⟩ := one p ok n
    simpa [w, Nat.sub_sub] using ih _ h

/-- A world offers distinct successor states. A partial list, even
one containing just a single hit, confers no right to publish. -/
def offers (p : Partial K X R) : Option (Set K) :=
  if p.todo.isEmpty then some {j | j ∈ p.found} else none

omit [LinearOrder K] in
theorem offers_iff (k : K) (ns : List Nat) (out : Set K) :
    let start : Partial K X R := ⟨initialStack d k, [], 0⟩
    offers (ns.foldl (grant d k) start) = some out ↔
      work (initialStack d k) ≤ ns.sum ∧ ∀ j, j ∈ out ↔ Nonempty (Firing d k j) := by
  intro start
  let q := ns.foldl (grant d k) start
  obtain ⟨⟨answers, _⟩, cost⟩ := grants d k start (opened d k) ns
  change work q.todo = work (initialStack d k) - ns.sum at cost
  change q.found.reverse ++ (OrderedAlternatives.answers q.todo).filterMap (d.decide k) = successors d k at answers
  change offers q = _ ↔ _
  rw [← Nat.sub_eq_zero_iff_le, ← cost]
  cases e : q.todo with
  | nil =>
    simp only [e, OrderedAlternatives.answers, List.flatMap_nil, List.filterMap_nil,
      List.append_nil] at answers
    simp [offers,e,work, Set.ext_iff, firing_iff, ← answers, Iff.comm]
  | cons a rest =>
    obtain ⟨_,_,step⟩ := tick_some a rest
    simp [offers,e,tick_work step]

#print axioms firing_iff
#print axioms grants
#print axioms offers_iff

end Single

/-! A posting can avoid trying a row if it rejects every possible
binding of that row. This saves two transitions in the ordered port
machine, one scan and one return from an empty solution frame. The
number skipped at later ports depends on all earlier substitutions. -/

open OrderedAlternatives (Port)

variable (keep : Port X R → X → R → Bool)

def restrict (ps : List (Port X R)) :=
  ps.map fun p => p.narrow (keep p)

def skipped : List (Port X R) → X → Nat
  | [], _ => 0
  | p :: ps, x => ((p.entries x).map fun r =>
      if keep p x r then ((p.bind x r).map (skipped ps)).sum else 1).sum

private theorem price_rows {A : Type} (rows : List A) (accepted : A → Bool)
    (price fast saved : A → Nat)
    (ok : ∀ a ∈ rows, price a =
      (if accepted a then fast a else 0) + 2 * saved a) :
    (rows.map price).sum = ((rows.filter accepted).map fast).sum + 2 * (rows.map saved).sum := by
  induction rows with
  | nil => simp
  | cons a xs ih =>
    have head := ok a List.mem_cons_self
    have tail := ih fun y m => ok y (List.mem_cons_of_mem _ m)
    cases e : accepted a <;> simp [e] at head ⊢ <;> omega

theorem price_restrict (ps : List (Port X R)) (x : X)
    (ok : ∀ p ∈ ps, p.Covers (keep p)) :
    OrderedAlternatives.cost ps x =
      OrderedAlternatives.cost (restrict keep ps) x + 2 * skipped keep ps x := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    have rest := fun y => ih y (fun q m => ok q (List.mem_cons_of_mem _ m))
    simp only [restrict, List.map_cons, OrderedAlternatives.cost, OrderedAlternatives.Port.narrow,
      skipped, Nat.add_assoc]
    apply congrArg (2 + ·)
    refine price_rows _ _ _ _ _ ?_
    intro r mem
    cases e : keep p x r with
    | false =>
      have empty : p.bind x r = [] := by
        by_contra alive
        exact Bool.false_ne_true (e.symm.trans (ok p List.mem_cons_self x r mem alive))
      simp [empty]
    | true =>
      simp only [↓reduceIte]
      generalize p.bind x r = ys
      induction ys with
      | nil => simp
      | cons y ys ih' =>
        have h := rest y
        simp only [restrict, OrderedAlternatives.Port.narrow] at h
        simp only [List.map_cons, List.sum_cons]
        omega

def indexed : Rules K X R where
  plans k := (d.plans k).map fun (x,ps) => (x,restrict keep ps)
  decide := d.decide

def savedRows (k : K) := ((d.plans k).map fun (x,ps) => skipped keep ps x).sum

def Covers (k : K) : Prop :=
  ∀ task ∈ d.plans k, ∀ p ∈ task.2, p.Covers (keep p)

omit [LinearOrder K] in
theorem indexed_row (k : K) (ok : Covers d keep k) :
    successors (indexed d keep) k = successors d k ∧
    extra d k = extra (indexed d keep) k + 2 * savedRows d keep k := by
  constructor
  · simp only [successors, indexed, List.flatMap_map]
    apply congrArg (List.filterMap (d.decide k))
    apply List.flatMap_congr
    rintro ⟨x,ps⟩ mem
    exact OrderedAlternatives.indexed ps keep (ok _ mem) x
  · simp only [extra, initialStack, OrderedAlternatives.work, List.map_map,
      Function.comp_def, OrderedAlternatives.Frame.work, indexed, savedRows]
    unfold Covers at ok
    generalize d.plans k = tasks at *
    induction tasks with
    | nil => simp
    | cons task tasks ih =>
      obtain ⟨x,ps⟩ := task
      have head := price_restrict keep ps x (ok _ List.mem_cons_self)
      have tail := ih fun a m => ok a (List.mem_cons_of_mem _ m)
      simp only [List.map_cons, List.sum_cons]
      omega

omit [LinearOrder K] in
/-- An answer-preserving index can be substituted into a pending
metered visit without an allowance adjustment exactly in the zero
saving case. The cost of the old work remains observable. -/
theorem indexed_pending_iff (k : K) (ok : Covers d keep k) (p : Partial K X R)
    (before : ready d k p) :
    ready (indexed d keep) k p ↔ savedRows d keep k = 0 := by
  obtain ⟨answers, price⟩ := indexed_row d keep k ok
  rw [keep_iff d (indexed d keep) k p before (fun _ _ => rfl), answers]
  constructor
  · rintro ⟨_, same⟩
    omega
  · intro saved
    exact ⟨rfl, by omega⟩

/-- Restoring the skipped charges suffices at every graph cut. This
observer sees the graph and paid ticks, not the inner sequence of rows. -/
theorem charge_skipped (ok : ∀ k, Covers d keep k) (s : State K X R)
    (good : valid d s) (n : Nat) :
    meter ((advance d)^[n] s) =
      (tick (successors (indexed d keep))
        (fun k => extra (indexed d keep) k + 2 * savedRows d keep k))^[n] (meter s) := by
  rw [(visits d s good n).2]
  exact metered_agree (fun k j => by rw [(indexed_row d keep k (ok k)).1])
    (fun k => (indexed_row d keep k (ok k)).2) _ _

end Probes

namespace Controls

def proposals (rows : List Nat) : Probes.Rules Nat Nat Nat where
  plans _ := [(0,[⟨fun _ => rows, fun x y => if y = 0 then [] else [x + y]⟩])]
  decide _ n := some n

/-- Insertion of a failed probe is invisible to the list of answers.
Adding a duplicate is invisible to the graph alone. Both edits matter
to the meter before the first graph row is ready. -/
theorem same_graph_different_price :
    let a := proposals [1]
    let b := proposals [1, 0]
    let c := proposals [1, 0, 1]
    Probes.successors a 0 = [1] ∧ Probes.successors b 0 = [1] ∧
    Probes.successors c 0 = [1, 1] ∧
    recheck (Probes.successors c) (explore (Probes.successors a) 1 (start 0)) = true ∧
    Probes.extra a 0 = 7 ∧ Probes.extra b 0 = 9 ∧ Probes.extra c 0 = 13 ∧
    ¬Probes.ready b 0 ⟨Probes.initialStack a 0, [], 0⟩ := by
  cbv

open Probes Single in
/-- The state observer can publish a unique offer even when the
occurrence observer must distinguish two different derivations. -/
theorem one_state_two_firings :
    let d := proposals [1,1]
    let p : Partial Nat Nat Nat := ⟨initialStack d 0, [], 0⟩
    offers ([3,0,7].foldl (grant d 0) p) = some {1} ∧
      ∃ a b : Firing d 0 1, a ≠ b := by
  intro d p
  constructor
  · apply (offers_iff d 0 [3,0,7] {1}).mpr
    refine ⟨by decide, fun j => ?_⟩
    rw [firing_iff, show successors d 0 = [1,1] from rfl]
    simp
  · refine ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩, rfl⟩,
            ⟨⟨0, by decide⟩, ⟨1, by decide⟩, rfl⟩, ?_⟩
    intro same
    have := congrArg (fun x : Firing d 0 1 => x.slot.val) same
    exact Nat.zero_ne_one this

#print axioms one_state_two_firings

def branch (_ : Nat) : Nat → Option (Nat × List Nat)
  | 0 => some (1, [1, 2])
  | 1 => some (2, [])
  | 2 => some (3, [3])
  | _ => some (4, [])

def acceptAll (_ : Frontier Nat) : Bool := true

/-- One terminal is known after two expansions. Reading that cut after
completion still cannot answer the complete question. -/
theorem earlier_withheld :
    let empty : Cache Nat Nat (Option (List Nat)) := initial branch (start 0) 0
    let done := ensure branch (complete acceptAll) 6 empty
    (run branch 2 (start 0) 0).frontier.terminals = [1] ∧
      done.past.length = 4 ∧ readAt (complete acceptAll) 2 done = none ∧
      readAt (complete acceptAll) 6 done = some [1, 3] := by
  cbv

def first : Nat → List Nat
  | 0 => [2, 1]
  | _ => []

def revised : Nat → List Nat
  | 0 => [1, 2, 2]
  | 1 => [4]
  | _ => []

/-- Reordering and repeating a successor leaves the first graph cut
valid. A fresh edge out of a terminal breaks the second cut, even though
all previously known positive edges still exist. -/
theorem new_branch :
    recheck revised (explore first 1 (start 0)) = true ∧
    recheck revised (explore first 2 (start 0)) = false ∧
    (explore first 5 (start 0)).terminals = [1, 2] ∧
    (explore revised 4 (explore first 1 (start 0))).terminals = [2, 4] := by
  cbv

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.SharedExploration
