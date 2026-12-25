module

public import Mettapedia.Machines.AssignableArguments.Indistinguishable
public import Mettapedia.Logic.Relation.FiniteReachability

/-!
# Comparing two states

No program tells two states between two programs apart exactly when they match, and their order
leaves one candidate for a matching (`Indistinguishable`). Here this is computed. All kept values
have names less than `names`.

* **What is read** is found from the kept values (`State.readSet`, `State.Idle.mem_readSet_iff`).
  It shows which variables count (`State.Idle.counted_iff`), and whether a state is as it has to be
  between two programs (`State.idle_iff`).
* **The comparison** (`State.Compared`). Each variable that counts needs a partner, for which equally
  many older ones count. Then the contents of partners are compared, and the two kept values of each
  name. From a reference one goes on to the first stop, which is a variable that counts or a term.
  Two stops differ at once, or some pairs of arguments are left to compare. Both sides of a pair are
  read, so there are finitely many pairs, and this comes to an end although a term may lead back to
  itself.
* **It is exact**: it finds no difference exactly when the states match
  (`State.Idle.compared_iff`), so exactly when no program tells them apart
  (`State.Idle.compared_iff_outs`). The same holds of two machines that decide at the retry, if their
  rule goes by the functor (`Late.compared_iff_outs`).

So a collector can be tried between two programs: compare the state that it leaves with the state
that it found.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments

open Relation (ReflTransGen)
open Mettapedia.Logic.Relation

universe u

/-! ## What is reached within a finite set -/

section Saturated

variable {α : Type u} [DecidableEq α] {next : α → List α} {all start : Finset α} {b : α}

/-- `start` and all that it leads to. So many rounds are enough when this lies in `all`. -/
def saturated (next : α → List α) (all start : Finset α) : Finset α :=
  saturate (fun a => (next a).toFinset) all.card start

theorem mem_saturated_iff (sub : start ⊆ all) (closed : ∀ a ∈ all, ∀ b ∈ next a, b ∈ all) :
    b ∈ saturated next all start ↔ ∃ a ∈ start, ReflTransGen (fun x y => y ∈ next x) a b := by
  classical
  have closed : ∀ a ∈ all, (next a).toFinset ⊆ all := fun a mem b at_b =>
    closed a mem b (List.mem_toFinset.1 at_b)
  have stable : ∀ (n : ℕ) (s : Finset α), s ⊆ all → all.card ≤ n + s.card →
      saturateStep (fun a => (next a).toFinset) (saturate (fun a => (next a).toFinset) n s) =
        saturate (fun a => (next a).toFinset) n s := by
    intro n
    induction n with
    | zero =>
      intro s sub le
      obtain rfl := Finset.eq_of_subset_of_card_le sub (by omega)
      exact (Finset.union_subset (Finset.Subset.refl _) (Finset.biUnion_subset.2 closed)).antisymm
        (subset_saturateStep _)
    | succ n ih =>
      intro s sub le
      rw [saturate]
      split_ifs with small
      · exact saturateStep_eq_of_card_le small
      · exact ih _ (Finset.union_subset sub
          (Finset.biUnion_subset.2 fun a mem => closed a (sub mem))) (by omega)
  constructor
  · intro mem
    refine (Finset.mem_filter.1 (saturate_subset_of_closed
      (t := all.filter fun c => ∃ a ∈ start, ReflTransGen (fun x y => y ∈ next x) a c)
      (fun c at_c d at_d => ?_) _ _ (fun a at_a => Finset.mem_filter.2 ⟨sub at_a, a, at_a, .refl⟩)
      mem)).2
    obtain ⟨at_c, a, at_a, path⟩ := Finset.mem_filter.1 at_c
    exact Finset.mem_filter.2 ⟨closed c at_c at_d, a, at_a, path.tail (List.mem_toFinset.1 at_d)⟩
  · rintro ⟨a, at_a, path⟩
    induction path with
    | refl => exact subset_saturate _ _ at_a
    | tail _ edge ih =>
      rw [saturated, ← stable _ _ sub (Nat.le_add_right ..)]
      exact mem_saturateStep.2 (.inr ⟨_, ih, List.mem_toFinset.2 edge⟩)

end Saturated

variable {F : Type u}

/-! ## The parts of a reference -/

mutual
/-- Two references are equal when their parts are. -/
def Ref.decEq [DecidableEq F] : (r s : Ref F) → Decidable (r = s)
  | .var v, .var w => decidable_of_iff (v = w) (by simp)
  | .shared f args, .shared g rest =>
    have := Ref.decAllEq args rest
    decidable_of_iff (f = g ∧ args = rest) (by simp)
  | .located f cells, .located g rest => decidable_of_iff (f = g ∧ cells = rest) (by simp)
  | .var _, .shared .. | .var _, .located .. | .shared .., .var _ | .shared .., .located ..
  | .located .., .var _ | .located .., .shared .. => isFalse nofun
def Ref.decAllEq [DecidableEq F] : (args rest : List (Ref F)) → Decidable (args = rest)
  | [], [] => isTrue rfl
  | r :: args, s :: rest =>
    have := Ref.decEq r s
    have := Ref.decAllEq args rest
    decidable_of_iff (r = s ∧ args = rest) (by simp)
  | [], _ :: _ | _ :: _, [] => isFalse nofun
end

instance [DecidableEq F] : DecidableEq (Ref F) := Ref.decEq

/-- The arguments of a term. -/
def Ref.arguments : Ref F → List (Ref F)
  | .var _ => []
  | .shared _ args => args
  | .located _ cells => cells.map .var

mutual
/-- All that stands in a reference, and it itself. -/
def Ref.parts : Ref F → List (Ref F)
  | .var v => [.var v]
  | .shared f args => .shared f args :: Ref.allParts args
  | .located f cells => .located f cells :: cells.map .var
def Ref.allParts : List (Ref F) → List (Ref F)
  | [] => []
  | r :: rest => r.parts ++ Ref.allParts rest
end

theorem Ref.self_mem_parts (r : Ref F) : r ∈ r.parts := by cases r <;> simp [Ref.parts]

theorem Ref.mem_allParts {r : Ref F} : ∀ {args : List (Ref F)}, r ∈ args → r ∈ Ref.allParts args
  | _ :: _, mem => by
    rw [Ref.allParts, List.mem_append]
    rcases List.mem_cons.1 mem with rfl | mem
    · exact .inl (Ref.self_mem_parts _)
    · exact .inr (Ref.mem_allParts mem)

mutual
theorem Ref.parts_closed {s t : Ref F} (link : t ∈ s.arguments) :
    ∀ {r : Ref F}, s ∈ r.parts → t ∈ r.parts
  | .var v, mem => by
    obtain rfl := List.mem_singleton.1 (by simpa [Ref.parts] using mem)
    cases link
  | .shared f args, mem => by
    rw [Ref.parts] at mem ⊢
    refine List.mem_cons_of_mem _ ((List.mem_cons.1 mem).elim ?_ (Ref.allParts_closed link))
    exact fun eq => Ref.mem_allParts (by rwa [eq] at link)
  | .located f cells, mem => by
    rw [Ref.parts] at mem ⊢
    refine List.mem_cons_of_mem _ ((List.mem_cons.1 mem).elim (fun eq => by rwa [eq] at link)
      fun mem => ?_)
    obtain ⟨w, _, rfl⟩ := List.mem_map.1 mem
    cases link
theorem Ref.allParts_closed {s t : Ref F} (link : t ∈ s.arguments) :
    ∀ {args : List (Ref F)}, s ∈ Ref.allParts args → t ∈ Ref.allParts args
  | _ :: _, mem => by
    rw [Ref.allParts, List.mem_append] at mem ⊢
    exact mem.imp (Ref.parts_closed link) (Ref.allParts_closed link)
end

/-! ## What is read, and what counts -/

/-- What a reference leads to in one step. -/
def State.links (c : State F) : Ref F → List (Ref F)
  | .var v => if v < c.next then (c.heap.store v).toList else []
  | r => r.arguments

theorem State.reaches_of_link {c : State F} {s t : Ref F} (link : t ∈ c.links s) :
    Reaches c.heap.store s t := by
  cases s with
  | var v =>
    simp only [State.links] at link
    split at link
    · exact .bound (Option.mem_toList.1 link) .here
    · cases link
  | shared f args => exact .part link .here
  | located f cells =>
    obtain ⟨w, mem, rfl⟩ := List.mem_map.1 link
    exact .cell mem .here

variable [DecidableEq F]

/-- The kept values whose names are less than `names`. -/
def State.keptValues (c : State F) (names : ℕ) : List (Ref F) := (List.range names).filterMap c.kept

/-- **What a state between two programs reads**, computed from its kept values. -/
def State.readSet (c : State F) (names : ℕ) : Finset (Ref F) :=
  saturated c.links ((c.keptValues names ++ (List.range c.next).filterMap c.heap.store).flatMap
    Ref.parts).toFinset (c.keptValues names).toFinset

section Read

variable {c : State F} {names v : ℕ} {s t : Ref F}

theorem State.mem_readSet : t ∈ c.readSet names ↔
    ∃ r ∈ c.keptValues names, ReflTransGen (fun x y => y ∈ c.links x) r t := by
  rw [State.readSet, mem_saturated_iff]
  · simp only [List.mem_toFinset]
  · intro r mem
    exact List.mem_toFinset.2 (List.mem_flatMap.2 ⟨r,
      List.mem_append_left _ (List.mem_toFinset.1 mem), r.self_mem_parts⟩)
  · intro s at_s t link
    obtain ⟨r, at_r, part⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 at_s)
    refine List.mem_toFinset.2 (List.mem_flatMap.2 ?_)
    cases s with
    | var v =>
      simp only [State.links] at link
      split at link
      · next lt => exact ⟨t, List.mem_append_right _ (List.mem_filterMap.2 ⟨v, List.mem_range.2 lt,
          Option.mem_toList.1 link⟩), t.self_mem_parts⟩
      · cases link
    | _ => exact ⟨r, at_r, Ref.parts_closed link part⟩

theorem State.reads_of_mem (mem : t ∈ c.readSet names) : Reads c t := by
  obtain ⟨r, at_r, path⟩ := State.mem_readSet.1 mem
  obtain ⟨k, _, found⟩ := List.mem_filterMap.1 at_r
  clear mem
  induction path with
  | refl => exact .inr ⟨k, r, found, .here⟩
  | tail _ link ih => exact ih.trans (State.reaches_of_link link)

theorem State.mem_readSet_of_reads (named : ∀ k, c.kept (k + names) = none) (regs : c.regs = [])
    (allocated : ∀ v, .var v ∈ c.readSet names → v < c.next) (read : Reads c t) :
    t ∈ c.readSet names := by
  have closed {s t : Ref F} (mem : s ∈ c.readSet names) (link : t ∈ c.links s) :
      t ∈ c.readSet names :=
    have ⟨r, at_r, path⟩ := State.mem_readSet.1 mem
    State.mem_readSet.2 ⟨r, at_r, path.tail link⟩
  rcases read with ⟨r, mem, _⟩ | ⟨k, r, found, reaches⟩
  · rw [regs] at mem
    cases mem
  · have lt : k < names := Nat.lt_of_not_le fun le => by
      cases (Nat.sub_add_cancel le ▸ named (k - names)).symm.trans found
    have mem : r ∈ c.readSet names := State.mem_readSet.2
      ⟨r, List.mem_filterMap.2 ⟨k, List.mem_range.2 lt, found⟩, .refl⟩
    clear found
    induction reaches with
    | here => exact mem
    | bound bound _ ih =>
      refine ih (closed mem ?_)
      simp only [State.links, ite_eq_left (allocated _ mem)]
      exact Option.mem_toList.2 bound
    | part link _ ih => exact ih (closed mem link)
    | cell link _ ih => exact ih (closed mem (List.mem_map_of_mem link))

/-- **The computed set is what is read.** -/
theorem State.Idle.mem_readSet_iff (idle : c.Idle) (named : ∀ k, c.kept (k + names) = none) :
    t ∈ c.readSet names ↔ Reads c t :=
  ⟨State.reads_of_mem, State.mem_readSet_of_reads named idle.regs fun v mem =>
    idle.allocated v (State.reads_of_mem mem)⟩

/-- A variable is allocated, and following it does not stop at a bound one. All else passes. -/
def State.checked (c : State F) : Ref F → Bool
  | .var v => decide (v < c.next) && match c.deref (.var v) with
    | .var w => (c.heap.store w).isNone
    | _ => true
  | _ => true

omit [DecidableEq F] in
theorem leads_chase {σ : ℕ → Option (Ref F)} : ∀ (n : ℕ) (r : Ref F),
    (∀ w, chase σ n r = .var w → σ w = none) → ∃ l, Leads σ r l (chase σ n r)
  | _, .shared .., _ => ⟨[], by rw [Leads.shared.chase_eq (Nat.zero_le _)]; exact .shared⟩
  | _, .located .., _ => ⟨[], by rw [Leads.located.chase_eq (Nat.zero_le _)]; exact .located⟩
  | 0, .var v, free => ⟨[], .free (free v rfl)⟩
  | n + 1, .var v, free => by
    simp only [chase] at free ⊢
    cases found : σ v with
    | none => exact ⟨[], .free found⟩
    | some r =>
      simp only [found] at free
      exact (leads_chase n r free).imp' _ fun _ path => .bound found path

/-- **Whether a state is as it has to be between two programs is decided** by what it reads. -/
theorem State.idle_iff (named : ∀ k, c.kept (k + names) = none) :
    c.Idle ↔ c.regs = [] ∧ c.live = [] ∧ ∀ t ∈ c.readSet names, c.checked t = true := by
  constructor
  · refine fun idle => ⟨idle.regs, idle.live, fun t mem => ?_⟩
    cases t with
    | var v =>
      have read := State.reads_of_mem mem
      refine Bool.and_eq_true_iff.2 ⟨decide_eq_true (idle.allocated v read), ?_⟩
      split
      · next eq => rw [idle.free_of_deref read eq]; rfl
      · rfl
    | shared | located => rfl
  · rintro ⟨regs, live, checked⟩
    have var {v : ℕ} (mem : .var v ∈ c.readSet names) :=
      Bool.and_eq_true_iff.1 (checked (.var v) mem)
    have allocated (v : ℕ) (mem : .var v ∈ c.readSet names) := of_decide_eq_true (var mem).1
    refine ⟨regs, live, fun v read =>
      allocated v (State.mem_readSet_of_reads named regs allocated read), fun r read => ?_⟩
    cases r with
    | var v =>
      refine (leads_chase c.next (.var v) fun w eq => ?_).imp fun _ path => ⟨_, path⟩
      have free := (var (State.mem_readSet_of_reads named regs allocated read)).2
      rw [State.deref, eq] at free
      exact Option.isNone_iff_eq_none.1 free
    | shared => exact ⟨[], _, .shared⟩
    | located => exact ⟨[], _, .located⟩

end Read

/-- The arguments of a term with locations. -/
def Ref.cells : Ref F → List ℕ
  | .located _ cells => cells
  | _ => []

/-- The variable counts: it is read and free, or it is an argument of a term that is read. -/
def State.Counted (c : State F) (names v : ℕ) : Prop :=
  .var v ∈ c.readSet names ∧ c.heap.store v = none ∨ ∃ t ∈ c.readSet names, v ∈ t.cells

instance (c : State F) (names : ℕ) : DecidablePred (c.Counted names) := fun v =>
  inferInstanceAs (Decidable (.var v ∈ c.readSet names ∧ c.heap.store v = none ∨
    ∃ t ∈ c.readSet names, v ∈ t.cells))

theorem State.Idle.counted_iff {c : State F} {names v : ℕ} (idle : c.Idle)
    (named : ∀ k, c.kept (k + names) = none) : c.Counted names v ↔ Counts c v := by
  simp only [State.Counted, idle.mem_readSet_iff named]
  refine or_congr_right ⟨?_, fun ⟨f, cells, mem, read⟩ => ⟨_, read, mem⟩⟩
  rintro ⟨_ | _ | ⟨f, cells⟩, read, mem⟩
  · cases mem
  · cases mem
  · exact ⟨f, cells, mem, read⟩

/-! ## The first stops -/

/-- The first stop on the way from `r`: a variable that counts, or the term at the end. -/
def State.stop (c : State F) (names : ℕ) (r : Ref F) : Ref F :=
  chase (fun v => if c.Counted names v then none else c.heap.store v) c.next r

/-- `l` leads from `r` to `s`, which is its first stop. -/
structure FirstStop (c : State F) (r : Ref F) (l : List ℕ) (s : Ref F) : Prop where
  way : Passes c.heap.store r l s
  static : ∀ v ∈ l, ¬ Counts c v
  stops : ∀ v, s = .var v → Counts c v

section Stops

variable {c c' : State F} {names : ℕ} {r r' s : Ref F} {l : List ℕ}
  {bare : F → ℕ → Prop} {R : Ref F → Ref F → Prop}

theorem State.Idle.stop_eq (idle : c.Idle) (named : ∀ k, c.kept (k + names) = none)
    (read : Reads c r) (first : FirstStop c r l s) : c.stop names r = s := by
  refine idle.chase_passes read first.way (fun u mem => ite_eq_right fun counted =>
    first.static u mem ((idle.counted_iff named).1 counted)) ?_
  cases s with
  | var v => exact .free (ite_eq_left ((idle.counted_iff named).2 (first.stops v rfl)))
  | shared => exact .shared
  | located => exact .located

theorem State.Idle.stop_first (idle : c.Idle) (named : ∀ k, c.kept (k + names) = none)
    (read : Reads c r) : ∃ l, FirstStop c r l (c.stop names r) := by
  obtain ⟨l, s, way, static, stop⟩ := idle.first_stop read
  have first : FirstStop c r l s := ⟨way, static, fun v eq => stop.elim
    (fun ⟨w, eq', counts⟩ => Ref.var.inj (eq'.symm.trans eq) ▸ counts) fun ⟨_, term⟩ =>
      (term v eq).elim⟩
  exact idle.stop_eq named read first ▸ ⟨l, first⟩

omit [DecidableEq F] in
theorem Moves.Meets.stops (meets : (movesInOrder c c').Meets bare R r r') : ∃ l l' s s',
    FirstStop c r l s ∧ FirstStop c' r' l' s' ∧ (movesInOrder c c').Heads bare R s s' := by
  induction meets with
  | heads heads =>
    refine ⟨[], [], _, _, ⟨.here, nofun, fun v eq => ?_⟩, ⟨.here, nofun, fun p eq => ?_⟩, heads⟩
    · cases heads with
      | moved moved => exact Ref.var.inj eq ▸ moved.1
      | _ => cases eq
    · cases heads with
      | moved moved => exact Ref.var.inj eq ▸ moved.2.1
      | _ => cases eq
  | replaced is _ ih =>
    obtain ⟨l, l', s, s', first, there, heads⟩ := ih
    exact ⟨_ :: l, l', s, s', ⟨.bound is.1 first.way, List.forall_mem_cons.2
      ⟨is.2.2, first.static⟩, first.stops⟩, there, heads⟩
  | inserted is _ ih =>
    obtain ⟨l, l', s, s', here, first, heads⟩ := ih
    exact ⟨l, _ :: l', s, s', here, ⟨.bound is.1 first.way, List.forall_mem_cons.2
      ⟨is.2.2, first.static⟩, first.stops⟩, heads⟩

/-- **Two references meet when their first stops agree.** -/
theorem State.Idle.meets_iff (idle : c.Idle) (idle' : c'.Idle)
    (named : ∀ k, c.kept (k + names) = none) (named' : ∀ k, c'.kept (k + names) = none)
    (read : Reads c r) (read' : Reads c' r') : (movesInOrder c c').Meets bare R r r' ↔
      (movesInOrder c c').Heads bare R (c.stop names r) (c'.stop names r') := by
  constructor
  · intro meets
    obtain ⟨_, _, _, _, first, first', heads⟩ := meets.stops
    rwa [idle.stop_eq named read first, idle'.stop_eq named' read' first']
  · intro heads
    obtain ⟨_, first⟩ := idle.stop_first named read
    obtain ⟨_, first'⟩ := idle'.stop_first named' read'
    exact .of_replaced first.way
      (fun u mem t found => ⟨found, read.trans (first.way.reaches_mem mem), first.static u mem⟩)
      (.of_inserted first'.way (fun u mem t found =>
        ⟨found, read'.trans (first'.way.reaches_mem mem), first'.static u mem⟩) (.heads heads))

end Stops

/-! ## The comparison -/

/-- What is left to compare when two first stops agree, and `none` when they differ. -/
def Ref.compare (moved : ℕ → ℕ → Prop) [∀ v, DecidablePred (moved v)] :
    Ref F → Ref F → Option (List (Ref F × Ref F))
  | .var v, .var p => if moved v p then some [] else none
  | .shared f args, .shared g args' =>
    if f = g ∧ args.length = args'.length then some (args.zip args') else none
  | .located f cells, .located g places =>
    if f = g ∧ cells.length = places.length ∧ ∀ q ∈ cells.zip places, moved q.1 q.2 then some []
    else none
  | .shared f args, .located g cells | .located f cells, .shared g args =>
    if f = g ∧ args = [] ∧ cells = [] then some [] else none
  | _, _ => none

section Compare

variable {moved : ℕ → ℕ → Prop} [∀ v, DecidablePred (moved v)] {m : Moves F} {s s' : Ref F}
  {R : Ref F → Ref F → Prop}

/-- What holds at the same places of two lists holds of the pairs. -/
theorem forall_zip_iff {α β : Type*} {l : List α} {l' : List β} {S : α → β → Prop} :
    (∀ (i : ℕ) (a : α) (b : β), l[i]? = some a → l'[i]? = some b → S a b) ↔
      ∀ q ∈ l.zip l', S q.1 q.2 := by
  refine ⟨fun all q mem => ?_, fun all i a b at_i at_i' => all (a, b) (List.mem_iff_getElem?.2
    ⟨i, List.getElem?_zip_eq_some.2 ⟨at_i, at_i'⟩⟩)⟩
  obtain ⟨i, at_i⟩ := List.mem_iff_getElem?.1 mem
  exact all i _ _ (List.getElem?_zip_eq_some.1 at_i).1 (List.getElem?_zip_eq_some.1 at_i).2

theorem Ref.heads_iff (same : ∀ v p, m.moved v p ↔ moved v p) :
    m.Heads (fun _ n => n = 0) R s s' ↔
      ∃ next, s.compare moved s' = some next ∧ ∀ q ∈ next, R q.1 q.2 := by
  constructor
  · intro heads
    cases heads with
    | moved is => exact ⟨[], ite_eq_left ((same _ _).1 is), nofun⟩
    | shared len parts => exact ⟨_, ite_eq_left ⟨rfl, len⟩, forall_zip_iff.1 parts⟩
    | located len is => exact ⟨[], ite_eq_left ⟨rfl, len, forall_zip_iff.1
        fun i w p at_i at_i' => (same _ _).1 (is i w p at_i at_i')⟩, nofun⟩
    | plain none len =>
      obtain rfl := List.eq_nil_of_length_eq_zero none
      obtain rfl := List.eq_nil_of_length_eq_zero len.symm
      exact ⟨[], ite_eq_left ⟨rfl, rfl, rfl⟩, nofun⟩
    | constant => exact ⟨[], ite_eq_left ⟨rfl, rfl, rfl⟩, nofun⟩
  · rintro ⟨next, found, all⟩
    cases s <;> cases s' <;> simp only [Ref.compare, Option.ite_none_right_eq_some,
      reduceCtorEq] at found
    · exact .moved ((same _ _).2 found.1)
    · obtain ⟨⟨rfl, len⟩, eq⟩ := found
      cases eq
      exact .shared len (forall_zip_iff.2 all)
    · obtain ⟨⟨rfl, rfl, rfl⟩, _⟩ := found
      exact .constant rfl
    · obtain ⟨⟨rfl, rfl, rfl⟩, _⟩ := found
      exact .plain rfl rfl nofun
    · obtain ⟨⟨rfl, len, is⟩, _⟩ := found
      exact .located len fun i w p at_i at_i' =>
        (same _ _).2 (forall_zip_iff.2 is i w p at_i at_i')

/-- What is left to compare stands in the two terms. -/
theorem Ref.compare_reaches {next : List (Ref F × Ref F)} {q : Ref F × Ref F}
    (found : s.compare moved s' = some next) (mem : q ∈ next) (σ σ' : ℕ → Option (Ref F)) :
    Reaches σ s q.1 ∧ Reaches σ' s' q.2 := by
  cases s <;> cases s' <;> simp only [Ref.compare, Option.ite_none_right_eq_some,
    reduceCtorEq] at found <;> obtain ⟨_, eq⟩ := found <;> cases eq
  · cases mem
  · exact ⟨.part (List.of_mem_zip mem).1 .here, .part (List.of_mem_zip mem).2 .here⟩
  · cases mem
  · cases mem
  · cases mem

end Compare

/-- Two variables are partners: in both states equally many older ones count. -/
def State.Partners (names : ℕ) (c c' : State F) (v p : ℕ) : Prop :=
  c.Counted names v ∧ c'.Counted names p ∧
    Nat.count (c.Counted names) v = Nat.count (c'.Counted names) p

instance (names : ℕ) (c c' : State F) (v : ℕ) : DecidablePred (State.Partners names c c' v) :=
  fun p => inferInstanceAs (Decidable (c.Counted names v ∧ c'.Counted names p ∧
    Nat.count (c.Counted names) v = Nat.count (c'.Counted names) p))

/-- One step of the comparison, at the first stops of the two references. -/
def State.compareStep (names : ℕ) (c c' : State F) (q : Ref F × Ref F) :
    Option (List (Ref F × Ref F)) :=
  (c.stop names q.1).compare (State.Partners names c c') (c'.stop names q.2)

/-- The pairs that are compared after this one. -/
def State.compareNext (names : ℕ) (c c' : State F) (q : Ref F × Ref F) : List (Ref F × Ref F) :=
  (State.compareStep names c c' q).getD []

/-- No way leads from the two references to two stops that differ. -/
def State.Same (names : ℕ) (c c' : State F) (r r' : Ref F) : Prop :=
  ∀ q ∈ saturated (State.compareNext names c c') (c.readSet names ×ˢ c'.readSet names) {(r, r')},
    (State.compareStep names c c' q).isSome

instance (names : ℕ) (c c' : State F) (r r' : Ref F) : Decidable (State.Same names c c' r r') :=
  inferInstanceAs (Decidable (∀ q ∈ saturated _ _ _, _))

instance {α β : Type*} (S : α → β → Prop) [∀ a b, Decidable (S a b)] :
    ∀ (o : Option α) (o' : Option β), Decidable (Option.Rel S o o')
  | none, none => isTrue .none
  | some _, some _ => decidable_of_iff _ Option.rel_some_some.symm
  | none, some _ | some _, none => isFalse nofun

/-- **The comparison finds no difference.** Each variable that counts has a partner. The contents of
partners are the same, and the two kept values of each name. -/
def State.Compared (names : ℕ) (c c' : State F) : Prop :=
  (∀ v < c.next, c.Counted names v → ∃ p < c'.next, State.Partners names c c' v p) ∧
  (∀ p < c'.next, c'.Counted names p → ∃ v < c.next, State.Partners names c c' v p) ∧
  (∀ v < c.next, ∀ p < c'.next, State.Partners names c c' v p →
    Option.Rel (State.Same names c c') (c.heap.store v) (c'.heap.store p)) ∧
  ∀ k < names, Option.Rel (State.Same names c c') (c.kept k) (c'.kept k)

instance (names : ℕ) (c c' : State F) : Decidable (State.Compared names c c') :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

section Compared

variable {c c' : State F} {names : ℕ} {r r' : Ref F}

open Classical in
omit [DecidableEq F] in
theorem State.Idle.fits_in_order (idle : c.Idle) (idle' : c'.Idle) :
    (movesInOrder c c').Fits c.next c'.next where
  moved_lt moved := idle.allocated _ moved.1.reads
  place_lt moved := idle'.allocated _ moved.2.1.reads
  replaced_lt is := idle.allocated _ is.2.1
  inserted_lt is := idle'.allocated _ is.2.1
  one_place moved moved' :=
    Nat.count_injective moved.2.1 moved'.2.1 (moved.2.2.symm.trans moved'.2.2)
  order moved moved' lt := Nat.lt_of_count_lt_count
    (moved.2.2 ▸ moved'.2.2 ▸ Nat.count_strict_mono moved.1 lt)
  exclusive moved is := is.2.2 moved.1
  exclusive' moved is := is.2.2 moved.2.1

theorem State.Idle.partners_iff (idle : c.Idle) (idle' : c'.Idle)
    (named : ∀ k, c.kept (k + names) = none) (named' : ∀ k, c'.kept (k + names) = none)
    (v p : ℕ) : (movesInOrder c c').moved v p ↔ State.Partners names c c' v p := by
  classical
  have count {d : State F} (idle : d.Idle) (named : ∀ k, d.kept (k + names) = none) (n : ℕ) :
      Nat.count (Counts d) n = Nat.count (d.Counted names) n :=
    (Nat.count_mono_left fun _ _ => (idle.counted_iff named).2).antisymm
      (Nat.count_mono_left fun _ _ => (idle.counted_iff named).1)
  refine and_congr (idle.counted_iff named).symm (and_congr (idle'.counted_iff named').symm ?_)
  rw [← count idle named, ← count idle' named']

/-- **No way leads to a difference exactly when the two references correspond.** -/
theorem State.Idle.same_iff (idle : c.Idle) (idle' : c'.Idle)
    (named : ∀ k, c.kept (k + names) = none) (named' : ∀ k, c'.kept (k + names) = none)
    (read : Reads c r) (read' : Reads c' r') : State.Same names c c' r r' ↔
      (movesInOrder c c').Sends (fun _ n => n = 0) r r' := by
  have step {s s' : Ref F} {R : Ref F → Ref F → Prop} (read : Reads c s) (read' : Reads c' s') :
      (movesInOrder c c').Meets (fun _ n => n = 0) R s s' ↔
        ∃ next, State.compareStep names c c' (s, s') = some next ∧ ∀ q ∈ next, R q.1 q.2 :=
    (idle.meets_iff idle' named named' read read').trans
      (Ref.heads_iff (idle.partners_iff idle' named named'))
  have left {q q' : Ref F × Ref F} (mem : q' ∈ State.compareNext names c c' q)
      (read : Reads c q.1 ∧ Reads c' q.2) : Reads c q'.1 ∧ Reads c' q'.2 := by
    obtain ⟨_, first⟩ := idle.stop_first named read.1
    obtain ⟨_, first'⟩ := idle'.stop_first named' read.2
    rw [State.compareNext] at mem
    cases found : State.compareStep names c c' q with
    | none => simp [found] at mem
    | some next =>
      rw [found, Option.getD_some] at mem
      have parts := Ref.compare_reaches found mem c.heap.store c'.heap.store
      exact ⟨(read.1.trans first.way.reaches).trans parts.1,
        (read.2.trans first'.way.reaches).trans parts.2⟩
  have read_iff (q : Ref F × Ref F) :
      q ∈ c.readSet names ×ˢ c'.readSet names ↔ Reads c q.1 ∧ Reads c' q.2 :=
    Finset.mem_product.trans (and_congr (idle.mem_readSet_iff named) (idle'.mem_readSet_iff named'))
  have reached {q : Ref F × Ref F} : q ∈ saturated (State.compareNext names c c')
      (c.readSet names ×ˢ c'.readSet names) {(r, r')} ↔
        ReflTransGen (fun x y => y ∈ State.compareNext names c c' x) (r, r') q := by
    rw [mem_saturated_iff (Finset.singleton_subset_iff.2 ((read_iff (r, r')).2 ⟨read, read'⟩))
      fun q mem q' next => (read_iff q').2 (left next ((read_iff q).1 mem))]
    simp only [Finset.mem_singleton, exists_eq_left]
  constructor
  · intro same
    refine ⟨fun s s' => (Reads c s ∧ Reads c' s') ∧
        ∀ q, ReflTransGen (fun x y => y ∈ State.compareNext names c c' x) (s, s') q →
          (State.compareStep names c c' q).isSome, fun s s' ⟨read, fine⟩ => ?_,
      ⟨read, read'⟩, fun q path => same q (reached.2 path)⟩
    obtain ⟨next, found⟩ := Option.isSome_iff_exists.1 (fine _ .refl)
    refine (step read.1 read.2).2 ⟨next, found, fun q mem => ?_⟩
    have mem : q ∈ State.compareNext names c c' (s, s') := by rwa [State.compareNext, found]
    exact ⟨left mem read, fun q' path => fine q' (.head mem path)⟩
  · intro sends q mem
    suffices (Reads c q.1 ∧ Reads c' q.2) ∧
        (movesInOrder c c').Sends (fun _ n => n = 0) q.1 q.2 by
      obtain ⟨next, found, _⟩ := (step this.1.1 this.1.2).1 this.2.meets
      exact Option.isSome_iff_exists.2 ⟨next, found⟩
    have path := reached.1 mem
    clear mem
    induction path with
    | refl => exact ⟨⟨read, read'⟩, sends⟩
    | tail _ edge ih =>
      obtain ⟨next, found, all⟩ := (step ih.1.1 ih.1.2).1 ih.2.meets
      exact ⟨left edge ih.1, all _ (by rwa [State.compareNext, found] at edge)⟩

/-- **The comparison decides whether two states match.** All kept values have names less than
`names`. -/
theorem State.Idle.compared_iff (idle : c.Idle) (idle' : c'.Idle)
    (named : ∀ k, c.kept (k + names) = none) (named' : ∀ k, c'.kept (k + names) = none) :
    State.Compared names c c' ↔ Matching c c' (movesInOrder c c') := by
  have partners := idle.partners_iff idle' named named'
  have rel {o o' : Option (Ref F)} (reads : ∀ r, o = some r → Reads c r)
      (reads' : ∀ r, o' = some r → Reads c' r) : Option.Rel (State.Same names c c') o o' ↔
        Option.Rel ((movesInOrder c c').Sends fun _ n => n = 0) o o' := by
    cases o <;> cases o' <;> simp only [Option.rel_some_some, Option.not_rel_none_some,
      Option.not_rel_some_none, Option.rel_none_none]
    exact idle.same_iff idle' named named' (reads _ rfl) (reads' _ rfl)
  have kept (k : ℕ) := rel (o := c.kept k) (o' := c'.kept k)
    (fun r found => .inr ⟨k, r, found, .here⟩) fun r found => .inr ⟨k, r, found, .here⟩
  have store {v p : ℕ} (moved : (movesInOrder c c').moved v p) :=
    rel (o := c.heap.store v) (o' := c'.heap.store p)
      (fun r found => moved.1.reads.trans (.bound found .here))
      fun r found => moved.2.1.reads.trans (.bound found .here)
  constructor
  · rintro ⟨all, all', stores, values⟩
    exact
      { counts := fun _ _ moved => ⟨moved.1, moved.2.1⟩
        all := fun v counts => (all v (idle.allocated _ counts.reads)
          ((idle.counted_iff named).2 counts)).imp fun p partner => (partners v p).2 partner.2
        all' := fun p counts => (all' p (idle'.allocated _ counts.reads)
          ((idle'.counted_iff named').2 counts)).imp fun v partner => (partners v p).2 partner.2
        alike :=
          { fits := idle.fits_in_order idle'
            store := fun v p moved => (store moved).1 (stores v (idle.allocated _ moved.1.reads) p
              (idle'.allocated _ moved.2.1.reads) ((partners v p).1 moved))
            replaced := fun _ _ is => is.1
            inserted := fun _ _ is => is.1
            regs := by
              show List.Forall₂ _ c.regs c'.regs
              rw [idle.regs, idle'.regs]
              exact .nil
            kept := fun k => by
              by_cases lt : k < names
              · exact (kept k).1 (values k lt)
              · show Option.Rel _ (c.kept k) (c'.kept k)
                rw [← Nat.sub_add_cancel (Nat.le_of_not_lt lt), named, named']
                exact .none } }
  · refine fun matching => ⟨fun v _ counted => ?_, fun p _ counted => ?_, fun v _ p _ partner => ?_,
      fun k _ => (kept k).2 (matching.alike.kept k)⟩
    · obtain ⟨p, moved⟩ := matching.all v ((idle.counted_iff named).1 counted)
      exact ⟨p, idle'.allocated _ moved.2.1.reads, (partners v p).1 moved⟩
    · obtain ⟨v, moved⟩ := matching.all' p ((idle'.counted_iff named').1 counted)
      exact ⟨v, idle.allocated _ moved.1.reads, (partners v p).1 moved⟩
    · have moved := (partners v p).2 partner
      exact (store moved).2 (matching.alike.store v p moved)

/-- **So it decides whether any program tells the two states apart.** -/
theorem State.Idle.compared_iff_outs (idle : c.Idle) (idle' : c'.Idle)
    (named : ∀ k, c.kept (k + names) = none) (named' : ∀ k, c'.kept (k + names) = none) :
    State.Compared names c c' ↔ ∀ ops, FollowingEnds c ops → outs c ops = outs c' ops :=
  (idle.compared_iff idle' named named').trans (indistinguishable_iff idle idle').symm

/-- **And whether any program tells two machines apart that decide at the retry**, if their rule goes
by the functor. -/
theorem Late.compared_iff_outs {m m' : Late F} (idle : m.toState.Idle) (idle' : m'.toState.Idle)
    (noted : m.Noted) (noted' : m'.Noted) (rule : m.rule = m'.rule)
    (functor : ∃ small older, m.rule = .byFunctor small older)
    (named : ∀ k, m.kept (k + names) = none) (named' : ∀ k, m'.kept (k + names) = none) :
    State.Compared names m.toState m'.toState ↔
      ∀ ops, m.layered.Follows ops → m.outs ops = m'.outs ops :=
  (idle.compared_iff idle' named named').trans
    (late_indistinguishable_iff idle idle' noted noted' rule functor).symm

end Compared

end Mettapedia.Machines.AssignableArguments
