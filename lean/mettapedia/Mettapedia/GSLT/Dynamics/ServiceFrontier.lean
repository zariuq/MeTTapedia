module

public import Mettapedia.GSLT.Dynamics.ServiceResumption

/-!
# Resuming a frontier after the service changes

A prefix returns an ordered list of worlds. Each world keeps a private state,
an answer on which the next program may depend, deferred intents, and the
request-indexed replies obtained so far. The service is a pure total function
per stage. No claim is made about replay of external effects.

There are two questions. An entered computation continues from its worlds;
it need not be a fresh invocation. To use it *as if fresh*, agreement on the
recorded replies is both sufficient and necessary at the full observation.
Necessity uses the fact that every branch has a result, including a refusal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ServiceResumption

open ContextualEffectHandlers

variable {Q : Type*} {R : Q → Type*} {S A B C E : Type*}

namespace Frontier

/-- Continue each occurrence once, in order, from its own state and branch.
A prefix with two equal values still has two occurrences. -/
def extend (now : ∀ q, R q) (xs : List (Result Q R S A E))
    (k : A → Resumption Q R S B E) : List (Result Q R S B E) :=
  xs.flatMap fun prior =>
    (runWorldsAt now (k prior.world.answer) prior.world.state prior.world.branch).map
      (Result.prepend prior.world.intents prior.replies)

/-- Only performed requests are obligations. A later invocation is live. -/
def Agrees (now : ∀ q, R q) (xs : List (Result Q R S A E)) : Prop :=
  ∀ x ∈ xs, ∀ e ∈ x.replies, now e.1 = e.2

variable (old now : ∀ q, R q) (s : S) (b : BranchTrace)

theorem agrees_run (p : Resumption Q R S A E) :
    Agrees now (runWorldsAt now p s b) := by
  induction p generalizing s b with
  | pure => simp [Agrees]
  | choose l r hl hr =>
    rw [runWorldsAt_choose]
    exact List.forall_mem_append.mpr ⟨hl _ _, hr _ _⟩
  | read k ih => exact ih s s b
  | write t _ ih => exact ih t b
  | intent e _ ih =>
    rw [runWorldsAt_intent]
    exact List.forall_mem_map.mpr (ih s b)
  | request q k ih =>
    rw [runWorldsAt_request]
    rw [Agrees, List.forall_mem_map]
    intro x hx i hi
    change i ∈ (⟨q,now q⟩ : Sigma R) :: x.replies at hi
    rcases List.mem_cons.mp hi with rfl | later
    · rfl
    · exact ih _ s b x hx i later

theorem rerun (p : Resumption Q R S A E)
    (valid : Agrees now (runWorldsAt old p s b)) :
    runWorldsAt old p s b = runWorldsAt now p s b := by
  induction p generalizing s b with
  | pure => rfl
  | choose l r hl hr =>
    rw [runWorldsAt_choose] at valid
    obtain ⟨left,right⟩ := List.forall_mem_append.mp valid
    rw [runWorldsAt_choose, runWorldsAt_choose, hl _ _ left, hr _ _ right]
  | read k ih => exact ih s s b valid
  | write t _ ih => exact ih t b valid
  | intent e _ ih =>
    rw [runWorldsAt_intent] at valid
    rw [runWorldsAt_intent, runWorldsAt_intent, ih _ _ (List.forall_mem_map.mp valid)]
  | request q k ih =>
    rw [runWorldsAt_request] at valid
    have facts := List.forall_mem_map.mp valid
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (runWorldsAt_ne_nil old (k (old q)) s b)
    have first : now q = old q := facts x hx _ List.mem_cons_self
    have rest : Agrees now (runWorldsAt old (k (old q)) s b) :=
      fun y hy _ he => facts y hy _ (List.mem_cons_of_mem _ he)
    rw [runWorldsAt_request, runWorldsAt_request, first, ih _ s b rest]

theorem extend_preserves_past (xs : List (Result Q R S A E)) (k : A → Resumption Q R S B E)
    (correct : Agrees now (extend old xs k)) : Agrees now xs := by
  intro x hx e he
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _
    (runWorldsAt_ne_nil old (k x.world.answer) x.world.state x.world.branch)
  exact correct _ (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩) e
    (List.mem_append_left _ he)

/-- A real result descends from every retained occurrence. In particular
a branch that stopped cannot have its earlier replies hidden by silence. -/
theorem agrees_extend_iff (xs : List (Result Q R S A E)) (k : A → Resumption Q R S B E) :
    Agrees now (extend now xs k) ↔ Agrees now xs := by
  constructor
  · exact extend_preserves_past now now xs k
  · intro valid z hz e he
    obtain ⟨x,hx,after⟩ := List.mem_flatMap.mp hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp after
    rcases List.mem_append.mp he with first | later
    · exact valid x hx _ first
    · exact agrees_run now _ _ _ _ hy _ later

/-- Agreement is exact for **the observation with reply history**. It
compares one continuation, not a universal quantification over clients. -/
theorem fresh_iff (p : Resumption Q R S A E) (k : A → Resumption Q R S B E) :
    extend now (runWorldsAt old p s b) k = runWorldsAt now (p.bind k) s b ↔
      Agrees now (runWorldsAt old p s b) := by
  constructor
  · intro same
    rw [← agrees_extend_iff now _ k, same]
    exact agrees_run _ _ _ _
  · intro valid
    rw [rerun old now _ _ _ valid, runWorldsAt_bind]
    rfl

/-- Two adjacent pieces with a common service can be fused without
discarding the prefix trace or changing the enumeration of branches. -/
theorem extend_bind (xs : List (Result Q R S A E)) (k : A → Resumption Q R S B E)
    (l : B → Resumption Q R S C E) :
    extend now (extend now xs k) l = extend now xs (fun x => (k x).bind l) := by
  simp only [extend, List.flatMap_assoc, List.flatMap_map, runWorldsAt_bind,
    List.map_flatMap, List.map_map, Function.comp_def, Result.prepend_comp]
  rfl

/-- Stop after at most n operations along *each* branch. This is a
mathematical cut, not a bound on total work and not a take of n answers.
Each leaf returns the actual remaining program, not a request to restart. -/
def slice : ℕ → Resumption Q R S A E → Resumption Q R S (Resumption Q R S A E) E
  | 0, p => .pure p
  | _ + 1, .pure x => .pure (.pure x)
  | n + 1, .choose l r => .choose (slice n l) (slice n r)
  | n + 1, .read k => .read fun t => slice n (k t)
  | n + 1, .write t p => .write t (slice n p)
  | n + 1, .intent e p => .intent e (slice n p)
  | n + 1, .request q k => .request q fun r => slice n (k r)

theorem slice_bind (p : Resumption Q R S A E) (n : ℕ) :
    (slice n p).bind id = p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => cases p <;> simp only [slice, Resumption.bind, id, ih]

theorem slice_add (p : Resumption Q R S A E) (i j : ℕ) :
    (slice i p).bind (slice j) = slice (i + j) p := by
  induction i generalizing p with
  | zero => simp [slice]
  | succ i ih =>
    rw [Nat.succ_add]
    cases p <;> simp only [slice, Resumption.bind, ih]
    cases j <;> rfl

abbrev Pending (Q : Type*) (R : Q → Type*) (S A E : Type*) :=
  Result Q R S (Resumption Q R S A E) E

def checkpoint (p : Resumption Q R S A E) (n : ℕ) :=
  runWorldsAt old (slice n p) s b

def finish (xs : List (Pending Q R S A E)) : List (Result Q R S A E) :=
  extend now xs id

theorem finish_iff (p : Resumption Q R S A E) (n : ℕ) :
    finish now (checkpoint old s b p n) = runWorldsAt now p s b ↔
      Agrees now (checkpoint old s b p n) := by
  simpa only [finish, checkpoint, slice_bind] using fresh_iff old now s b (slice n p) id

theorem checkpoint_add (p : Resumption Q R S A E) (i j : ℕ) :
    checkpoint old s b p (i + j) = extend old (checkpoint old s b p i) (slice j) := by
  unfold checkpoint
  rw [← slice_add, runWorldsAt_bind]
  rfl

/-- For a fixed revision the checkpoints adequate for a fresh call are
downward closed. A later result cannot repair a stale receipt. -/
theorem earlier (p : Resumption Q R S A E) {i j : ℕ} (le : i ≤ j)
    (correct : finish now (checkpoint old s b p j) = runWorldsAt now p s b) :
    finish now (checkpoint old s b p i) = runWorldsAt now p s b := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [finish_iff, checkpoint_add] at correct
  exact (finish_iff ..).mpr (extend_preserves_past old now _ _ correct)

theorem agrees_append (xs ys : List (Result Q R S A E)) :
    Agrees now (xs ++ ys) ↔ Agrees now xs ∧ Agrees now ys :=
  List.forall_mem_append

theorem finish_append (xs ys : List (Pending Q R S A E)) :
    finish now (xs ++ ys) = finish now xs ++ finish now ys :=
  List.flatMap_append

/-- Focus on one occurrence. Unselected siblings are neither run nor lost. -/
def advance (x : Pending Q R S A E) (n : ℕ) :=
  extend old [x] (slice n)

theorem advance_eq (x : Pending Q R S A E) (n : ℕ)
    (localValid : Agrees now (checkpoint old x.world.state x.world.branch x.world.answer n)) :
    finish now (advance old x n) = finish now [x] := by
  have eq := rerun old now _ _ _ localValid
  have switch : advance old x n = advance now x n := by
    simp only [advance, extend, List.flatMap_singleton, eq]
  rw [switch]
  simp only [finish, advance, extend_bind, slice_bind]
  rfl

theorem agrees_advance (x : Pending Q R S A E) (n : ℕ) :
    Agrees now (advance old x n) ↔ Agrees now [x] ∧
      Agrees now (checkpoint old x.world.state x.world.branch x.world.answer n) := by
  constructor
  · intro valid
    refine ⟨extend_preserves_past old now _ _ valid, ?_⟩
    intro y hy r hr
    apply valid (Result.prepend x.world.intents x.replies y) ?_ r (List.mem_append_right _ hr)
    exact List.mem_flatMap.mpr ⟨x, List.mem_singleton_self _, List.mem_map.mpr ⟨y,hy,rfl⟩⟩
  · rintro ⟨past,future⟩ z hz e he
    obtain ⟨a,ha,after⟩ := List.mem_flatMap.mp hz
    obtain rfl := List.mem_singleton.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp after
    rcases List.mem_append.mp he with first | later
    · exact past _ (List.mem_singleton_self _) _ first
    · exact future _ hy _ later

def start (p : Resumption Q R S A E) : List (Pending Q R S A E) :=
  [⟨⟨b, p, s, []⟩, []⟩]

/-- A scheduling history may select a different occurrence, a different
depth and a different service on each occasion. Finished leaves are kept
as values, never re-entered as their producer. -/
inductive Reached (p : Resumption Q R S A E) : List (Pending Q R S A E) → Prop
  | initial : Reached p (start s b p)
  | focus {l r : List (Pending Q R S A E)} {x : Pending Q R S A E}
      (previous : Reached p (l ++ [x] ++ r)) (service : ∀ q, R q) (n : ℕ) :
      Reached p (l ++ advance service x n ++ r)

theorem finish_start (p : Resumption Q R S A E) :
    finish now (start s b p) = runWorldsAt now p s b := by
  simp only [finish, start, extend, List.flatMap_singleton, id]
  exact List.map_id _

theorem checkpoint_reached (p : Resumption Q R S A E) (n : ℕ) :
    Reached s b p (checkpoint old s b p n) := by
  let root : Pending Q R S A E := ⟨⟨b,p,s,[]⟩, []⟩
  have reached := Reached.focus (l := []) (r := []) (x := root)
    (p := p) (s := s) (b := b) .initial old n
  have same : advance old root n = checkpoint old s b p n := by
    simp only [root, advance, extend, List.flatMap_singleton, checkpoint]
    exact List.map_id _
  simpa only [List.nil_append, List.append_nil, same] using reached

/-- Even across a history of interventions, a cut admits the fresh
reading precisely when all retained replies have that reading. -/
theorem finish_reached_iff {p : Resumption Q R S A E} {xs : List (Pending Q R S A E)}
    (path : Reached s b p xs) :
    finish now xs = runWorldsAt now p s b ↔ Agrees now xs := by
  constructor
  · intro eq
    rw [← agrees_extend_iff now xs id]
    change Agrees now (finish now xs)
    rw [eq]
    exact agrees_run _ _ _ _
  · induction path with
    | initial => exact fun _ => finish_start now s b p
    | @focus l r x previous service n ih =>
      simp only [agrees_append, agrees_advance]
      rintro ⟨⟨left,past,future⟩,right⟩
      have prior := ih ((agrees_append ..).mpr ⟨(agrees_append ..).mpr ⟨left,past⟩,right⟩)
      rw [finish_append, finish_append, advance_eq service now x n future]
      simpa only [finish_append] using prior

/-- A completed observation may be tested against a third service, not
just the one used to finish the outstanding alternatives. -/
theorem explains_iff {p : Resumption Q R S A E} {xs : List (Pending Q R S A E)}
    (path : Reached s b p xs) :
    finish old xs = runWorldsAt now p s b ↔ Agrees now (finish old xs) := by
  constructor
  · intro eq
    rw [eq]
    exact agrees_run _ _ _ _
  · intro valid
    have past := extend_preserves_past old now xs id valid
    refine Eq.trans ?_ ((finish_reached_iff now _ _ path).mpr past)
    unfold finish extend
    apply List.flatMap_congr
    intro x hx
    apply congrArg (List.map _)
    apply rerun
    intro y hy r hr
    apply valid (Result.prepend x.world.intents x.replies y) ?_ r (List.mem_append_right _ hr)
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

def Seen (xs : List (Result Q R S A E)) (q : Q) (v : R q) : Prop :=
  ∃ x ∈ xs, (⟨q,v⟩ : Sigma R) ∈ x.replies

/-- Single-valuedness across all occurrences, including separate branches. -/
def Consistent (xs : List (Result Q R S A E)) : Prop :=
  ∀ q v w, Seen xs q v → Seen xs q w → v = w

theorem Agrees.consistent {handler : ∀ q, R q} {xs : List (Result Q R S A E)}
    (h : Agrees handler xs) : Consistent xs := by
  rintro q v w ⟨x,hx,he⟩ ⟨y,hy,hf⟩
  exact (h x hx _ he).symm.trans (h y hy _ hf)

/-- Total unrestricted services can be completed independently at each
request. An actual language may instead constrain several replies jointly. -/
theorem some_service_iff {p : Resumption Q R S A E} {xs : List (Pending Q R S A E)}
    (path : Reached s b p xs) :
    (∃ handler, finish old xs = runWorldsAt handler p s b) ↔ Consistent (finish old xs) := by
  constructor
  · rintro ⟨handler,eq⟩
    exact ((explains_iff old handler _ _ path).mp eq).consistent
  · intro good
    classical
    let response (q : Q) : R q :=
      if used : ∃ v, Seen (finish old xs) q v then used.choose else old q
    refine ⟨response, (explains_iff old response _ _ path).mpr ?_⟩
    rintro x hx ⟨q,v⟩ hv
    have seen : Seen (finish old xs) q v := ⟨x,hx,hv⟩
    have used := Exists.intro (p := Seen (finish old xs) q) v seen
    change response q = v
    unfold response
    rw [dite_eq_left used]
    exact good q _ _ used.choose_spec seen

end Frontier

end Mettapedia.GSLT.Dynamics.ServiceResumption
