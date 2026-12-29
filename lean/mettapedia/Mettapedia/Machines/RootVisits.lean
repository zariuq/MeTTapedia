module

public import Mettapedia.Machines.RememberedSetTrace

/-!
# Repeated root visits during one collection

A stream of roots interleaves several fields. Remembering just the
last reference from each field can avoid visiting it repeatedly,
without changing any entry, proof occurrence, or root count.

The condition on the visitor is exact when at least two fields can
be interleaved freely. After a successful visit the same reference
must remain a no-op through any further successful visits. Mere
idempotence on consecutive visits is weaker. The observable result
here includes the final state and any error, with its payload.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RootVisits

open RememberedSetTrace (Edges Reach)

universe u v w z

abbrev Action (R : Type u) (S : Type v) (E : Type w) := S → R → Except E S
abbrev Last (I : Type z) (R : Type u) := I → Option R

variable {R : Type u} {S : Type v} {E : Type w} {I : Type z}

def visit (step : Action R S E) : S → List R → Except E S
  | s, [] => .ok s
  | s, x :: xs =>
    match step s x with
    | .error e => .error e
    | .ok t => visit step t xs

inductive After (step : Action R S E) (x : R) : S → Prop
  | first {s t : S} : step s x = .ok t → After step x t
  | later {s t : S} {y : R} : After step x s → step s y = .ok t → After step x t

def Stable (step : Action R S E) :=
  ∀ x s, After step x s → step s x = .ok s

def empty : Last I R := fun _ => none

section
variable [DecidableEq I] [DecidableEq R]

def offer (prev : Last I R) (i : I) (x : R) : Last I R :=
  fun j => if j = i then some x else prev j

def selected : Last I R → List (I × R) → List R
  | _, [] => []
  | prev, (i,x) :: xs =>
    if prev i = some x then selected prev xs
    else x :: selected (offer prev i x) xs

def Valid (step : Action R S E) (s : S) (prev : Last I R) :=
  ∀ i x, prev i = some x → After step x s

omit [DecidableEq R] in
theorem Valid.insert {step : Action R S E} {s t : S} {prev : Last I R}
    (prior : Valid step s prev) (i : I) {x : R} (done : step s x = .ok t) :
    Valid step t (offer prev i x) := by
  intro j y same
  by_cases eq : j = i
  · subst j
    have same' : x = y := by simpa [offer] using same
    subst y
    exact .first done
  · exact .later (prior j y (by simpa [offer,eq] using same)) done

theorem continued {step : Action R S E} (stable : Stable step)
    (xs : List (I × R)) {s : S} {prev : Last I R} (known : Valid step s prev) :
    visit step s (selected prev xs) = visit step s (xs.map Prod.snd) := by
  induction xs generalizing s prev with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨i,x⟩ := pair
    rw [selected,List.map_cons]
    by_cases same : prev i = some x
    · rw [ite_eq_left same,visit,stable x s (known i x same)]
      exact ih known
    · rw [ite_eq_right same,visit,visit]
      cases done : step s x with
      | error => rfl
      | ok t => exact ih (known.insert i done)

theorem correct {step : Action R S E} (stable : Stable step)
    (xs : List (I × R)) (s : S) :
    visit step s (selected empty xs) = visit step s (xs.map Prod.snd) :=
  continued stable xs (fun _ _ h => by cases h)

theorem no_more (xs : List (I × R)) (prev : Last I R) :
    (selected prev xs).length ≤ xs.length := by
  induction xs generalizing prev with
  | nil => exact Nat.le_refl _
  | cons pair xs ih =>
    obtain ⟨i,x⟩ := pair
    rw [selected,List.length_cons]
    split
    · exact Nat.le_succ_of_le (ih _)
    · exact Nat.succ_le_succ (ih _)
end


theorem finish {step : Action R S E} {s t : S} {xs : List R}
    (prior : visit step s xs = .ok t) (y : R) :
    visit step s (xs ++ [y]) = step t y := by
  induction xs generalizing s with
  | nil =>
    cases prior
    rw [List.nil_append,visit]
    cases step t y <;> rfl
  | cons x xs ih =>
    rw [visit] at prior
    rw [List.cons_append,visit]
    cases one : step s x with
    | error => rw [one] at prior; contradiction
    | ok => rw [one] at prior; exact ih prior

theorem After.history {step : Action R S E} {x : R} {s : S} (used : After step x s) :
    ∃ t xs, visit step t (x :: xs) = .ok s := by
  induction used with
  | @first t s done =>
    refine ⟨t,[],?_⟩
    rw [visit,done]
    rfl
  | @later _ _ y _ done ih =>
    obtain ⟨t,xs,hit⟩ := ih
    exact ⟨t,xs ++ [y],(finish hit y).trans done⟩

section
variable [DecidableEq R]

/-- The second field carries an arbitrary sequence between two
visits of the same reference on the first field. -/
theorem skipped (x : R) (xs : List R) (prev : Last Bool R) (known : prev false = some x) :
    selected prev (xs.map (Prod.mk true) ++ [(false,x)]) =
      selected prev (xs.map (Prod.mk true)) := by
  induction xs generalizing prev with
  | nil => simp [selected,known]
  | cons y ys ih =>
    rw [List.map_cons,List.cons_append,selected,selected]
    split
    · exact ih prev known
    · exact congrArg (List.cons y) (ih _ (by simpa [offer] using known))

theorem exact_condition (step : Action R S E) :
    (∀ (xs : List (Bool × R)) (s : S),
      visit step s (selected empty xs) = visit step s (xs.map Prod.snd)) ↔ Stable step := by
  refine ⟨?_,fun stable => correct stable⟩
  intro preserves x s used
  obtain ⟨t,xs,found⟩ := used.history
  let pairs := (false,x) :: xs.map (Prod.mk true)
  have drop : selected empty (pairs ++ [(false,x)]) = selected empty pairs := by
    change selected empty ((false,x) :: (xs.map (Prod.mk true) ++ [(false,x)])) = _
    rw [selected,ite_eq_right (by nofun),skipped _ _ _ (by simp [offer])]
    simp only [pairs,selected,empty,reduceCtorEq,↓reduceIte]
  have read : pairs.map Prod.snd = x :: xs := by simp [pairs,Function.comp_def]
  have longer := preserves (pairs ++ [(false,x)]) t
  rw [drop,preserves,List.map_append,read,found,List.map_singleton,finish found] at longer
  exact longer.symm

end


/-- Tracing any valid root adds all reachable objects. An invalid
reference stops the scan with that reference as the error. -/
def mark (valid : R → Bool) (edges : Edges R) : Action R (R → Prop) R :=
  fun seen x => if valid x then .ok (fun y => seen y ∨ Reach edges x y) else .error x

theorem marked {edges : Edges R} {valid : R → Bool} {seen : R → Prop} {x : R}
    (prior : After (mark valid edges) x seen) :
    valid x = true ∧ ∀ y, Reach edges x y → seen y := by
  induction prior with
  | first done =>
    unfold mark at done
    split at done
    · cases done
      exact ⟨by assumption,fun _ path => .inr path⟩
    · contradiction
  | later _ done ih =>
    unfold mark at done
    split at done
    · cases done
      exact ⟨ih.1,fun y path => .inl (ih.2 y path)⟩
    · contradiction

theorem mark_stable (valid : R → Bool) (edges : Edges R) :
    Stable (mark valid edges) := by
  intro x seen prior
  obtain ⟨allowed,contains⟩ := marked prior
  rw [mark,ite_eq_left allowed]
  apply congrArg Except.ok
  funext y
  exact propext (or_iff_left_of_imp (contains y))

/-- The selected scan is complete for every reachable object and
keeps precisely the union with the prior marks, even with cycles. -/
theorem visit_reach (edges : Edges R) (valid : R → Bool) (xs : List R)
    (accepted : ∀ x ∈ xs, valid x = true) (seen : R → Prop) :
    visit (mark valid edges) seen xs =
      .ok (fun y => seen y ∨ ∃ x ∈ xs, Reach edges x y) := by
  induction xs generalizing seen with
  | nil => simp [visit]
  | cons x xs ih =>
    rw [visit,mark,ite_eq_left (accepted x List.mem_cons_self)]
    simp only
    rw [ih (fun u present => accepted u (List.mem_cons_of_mem _ present))]
    apply congrArg Except.ok
    funext y
    simp [or_assoc]

theorem selected_reach [DecidableEq I] [DecidableEq R]
    (edges : Edges R) (valid : R → Bool) (xs : List (I × R))
    (accepted : ∀ x ∈ xs, valid x.2 = true) (seen : R → Prop) :
    visit (mark valid edges) seen (selected empty xs) =
      .ok (fun y => seen y ∨ ∃ x ∈ xs, Reach edges x.2 y) := by
  rw [correct (mark_stable valid edges),visit_reach]
  · apply congrArg Except.ok
    funext y
    apply propext
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨x,h,path⟩
      obtain ⟨p,atRow,rfl⟩ := List.mem_map.mp h
      exact ⟨p,atRow,path⟩
    · rintro ⟨p,h,path⟩
      exact ⟨_,List.mem_map_of_mem h,path⟩
  · intro x member
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp member
    exact accepted p h

namespace Examples

def overwrite : Action Nat Nat Nat := fun _ x => .ok x

theorem idempotent (s x : Nat) :
    visit overwrite s [x,x] = visit overwrite s [x] := by
  simp [visit,overwrite]

theorem unstable : ¬ Stable overwrite := by
  intro stable
  have wrong := stable 1 2 (.later (.first (s := 0) rfl) (y := 2) rfl)
  cases wrong

theorem interleaving :
    let xs := [(false,1),(true,2),(false,1)]
    visit overwrite 0 (selected empty xs) = .ok 2 ∧
    visit overwrite 0 (xs.map Prod.snd) = .ok 1 := ⟨rfl,rfl⟩

theorem unallocated (edges : Edges Nat) (seen : Nat → Prop) :
    visit (mark (· != 0) edges) seen (selected empty [(true,4),(true,4),(false,0)]) =
      .error 0 := by
  rfl

end Examples


section
variable [DecidableEq R]

def triple (a b c : R) : List (Nat × R) := [(0,a),(1,b),(2,c)]

theorem warm (a b c : R) (n : Nat) (prev : Last Nat R)
    (first : prev 0 = some a) (second : prev 1 = some b) (third : prev 2 = some c) :
    selected prev (List.replicate n (triple a b c)).flatten = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons]
    simp only [triple,List.cons_append,List.nil_append,selected,first,second,third,↓reduceIte]
    exact ih

theorem repeated (a b c : R) (n : Nat) :
    selected empty (List.replicate (n+1) (triple a b c)).flatten = [a,b,c] := by
  rw [List.replicate_succ,List.flatten_cons]
  change selected empty ((0,a) :: (1,b) :: (2,c) :: (List.replicate n (triple a b c)).flatten) = _
  rw [selected,ite_eq_right (by nofun),selected,ite_eq_right (by simp [offer,empty]),
    selected,ite_eq_right (by simp [offer,empty]),warm _ _ _ _ _ (by simp [offer])
      (by simp [offer]) (by simp [offer])]

end

end Mettapedia.Machines.RootVisits
