module

public import Mettapedia.Data.List.OrderedOccurrenceCursor

/-!
# Ordered search under dependent choices

A port can use the bindings and occurrence identities of earlier ports to
choose its index. One occurrence can offer several substitutions. A branch
that fails at a later port returns to the remaining substitutions of this
occurrence before considering another row. Results are ordered lists.
The distinction between rejection, a selected result and a paused search
is observable even when a selected result emits no values.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.OrderedAlternatives

variable {X R A : Type}

/-- Entries are the rows of one read view. All matches of an entry are
in release order, including distinct solutions with the same observation. -/
structure Port (X R : Type) where
  entries : X → List R
  bind : X → R → List X

def run : List (Port X R) → X → List X
  | [], x => [x]
  | p :: ps, x => (p.entries x).flatMap fun r => (p.bind x r).flatMap (run ps)

/-- A narrowing may use any information already determined at this
point. Its order is the order of the original entries. -/
def Port.narrow (p : Port X R) (key : X → R → Bool) : Port X R :=
  ⟨fun x => (p.entries x).filter (key x), p.bind⟩

def Port.Covers (p : Port X R) (key : X → R → Bool) : Prop :=
  ∀ x r, r ∈ p.entries x → p.bind x r ≠ [] → key x r = true

theorem filter_flatMap (xs : List R) (p : R → Bool) (f : R → List A)
    (keep : ∀ r ∈ xs, f r ≠ [] → p r = true) :
    (xs.filter p).flatMap f = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih fun i m => keep i (List.mem_cons_of_mem _ m)
    cases h : p r with
    | true => simp [h,tail]
    | false =>
      have empty : f r = [] := by
        by_contra ne
        exact Bool.false_ne_true (h.symm.trans (keep r List.mem_cons_self ne))
      simp [h,tail,empty]

/-- Every residual question can be restricted by its own prefix.
No uniqueness assumption is made on values or results. -/
theorem indexed (ps : List (Port X R)) (key : Port X R → X → R → Bool)
    (covered : ∀ p ∈ ps, p.Covers (key p)) (x : X) :
    run (ps.map fun p => p.narrow (key p)) x = run ps x := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    have tail : run (ps.map fun p => p.narrow (key p)) = run ps :=
      funext fun y => ih (fun q m => covered q (List.mem_cons_of_mem _ m)) y
    rw [List.map_cons,run,tail,run]
    simp only [Port.narrow]
    refine filter_flatMap _ _ _ ?_
    intro r m nonempty
    apply covered p List.mem_cons_self x r m
    rintro h
    exact nonempty (by rw [h]; rfl)

/-- A continuation holds the bindings preceding the choices still open.
Returning to it discards all bindings specific to the last branch. -/
inductive Frame (X R : Type) where
  | enter (x : X) (rest : List (Port X R))
  | scan (p : Port X R) (x : X) (rows : List R) (rest : List (Port X R))
  | solutions (xs : List X) (rest : List (Port X R))

abbrev Frontier (X R : Type) := List (Frame X R)

def Frame.answers : Frame X R → List X
  | .enter x ps => run ps x
  | .scan p x rows ps => rows.flatMap fun r => (p.bind x r).flatMap (run ps)
  | .solutions xs ps => xs.flatMap (run ps)

def answers (todo : Frontier X R) : List X := todo.flatMap Frame.answers

def tick : Frontier X R → Option (Option X × Frontier X R)
  | [] => none
  | .enter x [] :: stack => some (some x, stack)
  | .enter x (p :: ps) :: stack => some (none, .scan p x (p.entries x) ps :: stack)
  | .scan _ _ [] _ :: stack => some (none, stack)
  | .scan p x (r :: rs) ps :: stack =>
    some (none, .solutions (p.bind x r) ps :: .scan p x rs ps :: stack)
  | .solutions [] _ :: stack => some (none, stack)
  | .solutions (x :: xs) ps :: stack =>
    some (none, .enter x ps :: .solutions xs ps :: stack)

theorem tick_answers {todo rest : Frontier X R} {hit : Option X}
    (step : tick todo = some (hit,rest)) :
    answers todo = hit.toList ++ answers rest := by
  cases todo with
  | nil => cases step
  | cons top more =>
    cases top with
    | enter x ps => cases ps <;> cases step <;> simp [answers,Frame.answers,run]
    | scan p x rs ps => cases rs <;> cases step <;> simp [answers,Frame.answers]
    | solutions xs ps => cases xs <;> cases step <;> simp [answers,Frame.answers]

/-- Work counts only cursor transitions. The cost of getting a row or
solving a constraint is separate. -/
def cost : List (Port X R) → X → Nat
  | [], _ => 1
  | p :: ps, x =>
    2 + ((p.entries x).map fun r =>
      2 + ((p.bind x r).map fun y => 1 + cost ps y).sum).sum

def Frame.work : Frame X R → Nat
  | .enter x ps => cost ps x
  | .scan p x rows ps =>
    1 + (rows.map fun r => 2 + ((p.bind x r).map fun y => 1 + cost ps y).sum).sum
  | .solutions xs ps => 1 + (xs.map fun y => 1 + cost ps y).sum

def work (todo : Frontier X R) : Nat := (todo.map Frame.work).sum

theorem tick_work {todo rest : Frontier X R} {hit : Option X}
    (step : tick todo = some (hit,rest)) : work todo = work rest + 1 := by
  cases todo with
  | nil => cases step
  | cons top more =>
    cases top with
    | enter x ps => cases ps <;> cases step <;> simp [work,Frame.work,cost] <;> omega
    | scan p x rs ps => cases rs <;> cases step <;> simp [work,Frame.work] <;> omega
    | solutions xs ps => cases xs <;> cases step <;> simp [work,Frame.work] <;> omega

/-- An empty output list can be a selected answer. Only a rejected
candidate permits the search to go past it. -/
inductive Stop (X R A : Type) where
  | drained
  | suspended (future : Frontier X R)
  | selected (answer : A) (future : Frontier X R)

def poll (admit : X → Option A) : Nat → Frontier X R → Stop X R A
  | _, [] => .drained
  | 0, frontier => .suspended frontier
  | fuel+1, frontier =>
    match tick frontier with
    | none => .drained
    | some (hit,rest) =>
      match hit.bind admit with
      | none => poll admit fuel rest
      | some a => .selected a rest

def Stop.results (admit : X → Option A) : Stop X R A → List A
  | .drained => []
  | .suspended rest => (answers rest).filterMap admit
  | .selected a rest => a :: (answers rest).filterMap admit

theorem tick_some (a : Frame X R) (as : Frontier X R) :
    ∃ hit rest, tick (a :: as) = some (hit,rest) := by
  cases a with
  | enter _ ps => cases ps <;> exact ⟨_,_,rfl⟩
  | scan _ _ rs _ => cases rs <;> exact ⟨_,_,rfl⟩
  | solutions xs _ => cases xs <;> exact ⟨_,_,rfl⟩

theorem poll_step {todo rest : Frontier X R} {hit : Option X}
    (admit : X → Option A) (n : Nat) (step : tick todo = some (hit,rest)) :
    poll admit (n+1) todo =
      match hit.bind admit with
      | none => poll admit n rest
      | some a => .selected a rest := by
  cases todo with
  | nil => cases step
  | cons => rw [poll,step]; simp

theorem poll_results (admit : X → Option A) (fuel : Nat) (todo : Frontier X R) :
    Stop.results admit (poll admit fuel todo) = (answers todo).filterMap admit := by
  induction fuel generalizing todo with
  | zero => cases todo <;> rfl
  | succ n ih =>
    cases todo with
    | nil => rfl
    | cons h t =>
      obtain ⟨hit,rest,step⟩ := tick_some h t
      rw [poll_step admit n step,tick_answers step]
      cases hit with
      | none => exact ih rest
      | some x =>
        cases val : admit x with
        | none => simpa [val] using ih rest
        | some => simp [val,Stop.results]

theorem suspended {admit : X → Option A} {fuel : Nat} {todo rest : Frontier X R}
    (h : poll admit fuel todo = .suspended rest) :
    rest ≠ [] ∧ work todo = fuel + work rest := by
  induction fuel generalizing todo with
  | zero =>
    cases todo with
    | nil => cases h
    | cons => cases h; exact ⟨by simp, by simp⟩
  | succ n ih =>
    cases todo with
    | nil => cases h
    | cons x xs =>
      obtain ⟨hit,tail,step⟩ := tick_some x xs
      rw [poll_step admit n step] at h
      cases reply : hit.bind admit with
      | some a => simp [reply] at h
      | none =>
        have smaller : poll admit n tail = .suspended rest := by simpa [reply] using h
        obtain ⟨ne,w⟩ := ih smaller
        exact ⟨ne,by rw [tick_work step,w]; omega⟩

theorem no_pause (admit : X → Option A) (todo : Frontier X R) :
    ∀ rest, poll admit (work todo) todo ≠ .suspended rest := by
  intro rest pause
  obtain ⟨ne,exactCost⟩ := suspended pause
  cases rest with
  | nil => contradiction
  | cons a as =>
    obtain ⟨_,_,step⟩ := tick_some a as
    have := tick_work step
    omega

def first? (admit : X → Option A) (ps : List (Port X R)) (x : X) : Option A :=
  match poll admit (cost ps x) [.enter x ps] with
  | .selected a _ => some a
  | _ => none

theorem first_correct (admit : X → Option A) (ps : List (Port X R)) (x : X) :
    first? admit ps x = (run ps x).findSome? admit := by
  have complete := no_pause admit [.enter x ps]
  have result := poll_results admit (cost ps x) [.enter x ps]
  simp only [work,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Frame.work] at complete
  have start : answers [.enter x ps] = run ps x := by simp [answers,Frame.answers]
  rw [start] at result
  have head : ∀ l : List X, (l.filterMap admit).head? = l.findSome? admit := by
    intro l
    induction l with
    | nil => rfl
    | cons y ys ih => cases h : admit y <;> simp [List.findSome?,h,ih]
  rw [← head,← result]
  unfold first?
  cases h : poll admit (cost ps x) [.enter x ps] with
  | suspended r => exact (complete r h).elim
  | drained | selected => rfl

/-- The order and multiplicity of the remaining solutions survive any
pause between transitions, even inside a choice for the same row. -/
theorem resume {admit : X → Option A} {fuel : Nat} {todo rest : Frontier X R}
    (h : poll admit fuel todo = .suspended rest) (extra : Nat) :
    poll admit (fuel + extra) todo = poll admit extra rest := by
  induction fuel generalizing todo with
  | zero =>
    cases todo with
    | nil => cases h
    | cons => cases h; rw [Nat.zero_add]
  | succ n ih =>
    cases todo with
    | nil => cases h
    | cons f fs =>
      obtain ⟨hit,tail,step⟩ := tick_some f fs
      rw [poll_step _ _ step] at h
      rw [Nat.succ_add,poll_step _ _ step]
      cases reply : hit.bind admit with
      | some a => simp [reply] at h
      | none =>
        apply ih
        simpa [reply] using h

/-- Two distinct successes at one row. The next port replies only to
the second substitution, and the next row is also admissible. -/
private def two : Port Nat Nat :=
  ⟨fun _ => [1,2], fun _ r => [r * 10, r * 10 + 1]⟩

private def odd : Port Nat Nat :=
  ⟨fun x => [x], fun _ r => if r % 2 = 1 then [r] else []⟩

example : run [two,odd] 0 = [11,21] := by decide
example : first? (fun _ => some ([] : List Nat)) [two,odd] 0 = some [] := by
  rw [first_correct]
  decide

example : ¬ two.Covers (fun _ r => r == 2) := by
  intro h
  have := h 0 1 (by decide) (by decide)
  contradiction

/-- The order on the selected posting comes from the same authoritative
rows. Equality of payloads is harmless because keys identify occurrences. -/
theorem posting_eq {K : Type} [DecidableEq K] (id : R → K)
    {rows selected : List R} (slot : (rows.map id).Nodup)
    (part : selected.Sublist rows) :
    rows.filter (fun r => decide (id r ∈ selected.map id)) = selected := by
  induction part with
  | slnil => rfl
  | @cons l r a sub ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp slot
    have skip : id a ∉ l.map id := fun m => fresh ((sub.map id).subset m)
    rw [List.filter_cons,ih tail]
    simp only [decide_eq_false skip, Bool.false_eq_true, ite_false]
  | @cons_cons l r a _ ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp slot
    have rest : r.filter (fun x => decide (id x ∈ (a :: l).map id)) =
        r.filter (fun x => decide (id x ∈ l.map id)) := by
      apply List.filter_congr
      intro x hx
      have ne : id x ≠ id a := fun e => fresh (e ▸ List.mem_map_of_mem hx)
      simp [ne]
    rw [List.filter_cons,rest,ih tail]
    simp

theorem posting_exact {K : Type} [DecidableEq K] (id : R → K)
    {rows selected : List R} (slot : (rows.map id).Nodup)
    (part : selected.Sublist rows) (f : R → List A)
    (covered : ∀ r ∈ rows, f r ≠ [] → id r ∈ selected.map id) :
    selected.flatMap f = rows.flatMap f := by
  have keep : ∀ r ∈ rows, f r ≠ [] → decide (id r ∈ selected.map id) = true :=
    fun r hr h => decide_eq_true (covered r hr h)
  simpa only [posting_eq id slot part] using filter_flatMap rows _ f keep

/-- Without injective occurrence identities a posting can silently lose
an answer even when it contains every identifier. -/
example : [7].Sublist [7,7] ∧ (∀ r ∈ [7,7], r ∈ [7]) ∧
    ([7].flatMap (fun x => [x])) ≠ ([7,7].flatMap (fun x => [x])) := by
  exact ⟨by decide, by simp, by decide⟩

namespace Trail

variable {K V : Type} [DecidableEq K]

/-- A speculative write saves the value it displaced. No freshness or
distinctness of the keys is assumed. Effects outside this store require
their own commit discipline. -/
def write (state : (K → V) × List (K × V)) (edit : K × V) :
    (K → V) × List (K × V) :=
  (Function.update state.1 edit.1 edit.2, (edit.1,state.1 edit.1) :: state.2)

def restore : Nat → ((K → V) × List (K × V)) → ((K → V) × List (K × V))
  | n+1, (f,(k,v) :: trail) => restore n (Function.update f k v, trail)
  | _, state => state

theorem pop (state : (K → V) × List (K × V)) (e : K × V) (n : Nat) :
    restore (n+1) (write state e) = restore n state := by
  rcases state with ⟨env,history⟩
  have inv : Function.update (Function.update env e.1 e.2) e.1 (env e.1) = env := by
    funext k
    by_cases h : k = e.1 <;> simp [h]
  simp only [write,restore,inv]

/-- A failed nested choice returns to the preceding substitution, even if
a key has been rebound repeatedly and the trail already has older entries. -/
theorem rollback (state : (K → V) × List (K × V)) (edits : List (K × V)) (n : Nat) :
    restore (edits.length + n) (edits.foldl write state) = restore n state := by
  induction edits generalizing state n with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, List.length_cons, Nat.succ_add, ← Nat.add_succ, ih, pop]

theorem rollback_exact (state : (K → V) × List (K × V)) (edits : List (K × V)) :
    restore edits.length (edits.foldl write state) = state :=
  (rollback state edits 0).trans (by cases state; rfl)

end Trail

end Mettapedia.Machines.Cursor.OrderedAlternatives
