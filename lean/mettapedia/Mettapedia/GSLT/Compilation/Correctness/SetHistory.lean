module

public import Mathlib.Data.Set.Basic

/-!
# Reading a persistent set through the citations of a derivation

A rule can inspect its selected members, in order, and its own parameters
and world. Its only effect on the set is to insert its optional conclusion.
The full reading keeps the set and a history of occurrences. The second
reading keeps only the history and forms the set of cited values afresh.
Both readings below run the very same rule relation. In particular there
can be several witnesses for a single list of selected values.

An address belongs to the written history even when an insertion is
idempotent. An instruction with no conclusion reserves an address but
cannot supply a member.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SetHistory

variable {α σ ι : Type}

/-- An address denotes an earlier emission. Repeated addresses are allowed. -/
def resolve (history : List (Option α)) : List Nat → Option (List α)
  | [] => some []
  | i :: rest => do
    let a ← history[i]?.join
    let more ← resolve history rest
    pure (a :: more)

def contents (history : List (Option α)) : Set α :=
  {x | some x ∈ history}

def add (s : Set α) : Option α → Set α
  | none => s
  | some x => {y | y = x ∨ y ∈ s}

theorem append (history : List (Option α)) (x : Option α) :
    contents (history ++ [x]) = add (contents history) x := by
  ext a
  cases x <;> simp [contents, add, or_comm]

theorem selected {history : List (Option α)} {ports : List Nat} {xs : List α}
    (h : resolve history ports = some xs) :
    ∀ x ∈ xs, x ∈ contents history := by
  induction ports generalizing xs with
  | nil =>
    simp [resolve] at h
    subst xs
    simp
  | cons i rest ih =>
    change (do let a ← history[i]?.join
               let more ← resolve history rest
               pure (a :: more)) = some xs at h
    cases e : history[i]? with
    | none => simp [e] at h
    | some v =>
      cases v with
      | none => simp [e] at h
      | some a =>
        cases r : resolve history rest with
        | none => simp [e,r] at h
        | some ys =>
          simp [e,r] at h
          subst xs
          intro x hx
          rcases List.mem_cons.mp hx with rfl | tail
          · exact List.mem_of_getElem? e
          · exact ih r x tail

/-- Each read picks one occurrence in the set. This relation does not
consume the member, even if a later premise picks it again. -/
inductive Reads (s : Set α) : List α → Prop
  | nil : Reads s []
  | take {x xs} : x ∈ s → Reads s xs → Reads s (x :: xs)

theorem reads_iff {s : Set α} {xs : List α} :
    Reads s xs ↔ ∀ x ∈ xs, x ∈ s := by
  constructor
  · intro r
    induction r with
    | nil => simp
    | take h _ ih => simpa only [List.forall_mem_cons] using And.intro h ih
  · induction xs with
    | nil => exact fun _ => .nil
    | cons x xs ih =>
      rw [List.forall_mem_cons]
      exact fun h => .take h.1 (ih h.2)

/-- The local carrier can change both order and multiplicity. A separate
position is selected for each read, even if the positions coincide. -/
structure Carrier (α : Type) where
  arrange : List α → List α
  members : ∀ xs x, x ∈ arrange xs ↔ x ∈ xs

inductive Positions (carrier : List α) : List α → Prop
  | nil : Positions carrier []
  | pick {i : Nat} {x xs} : carrier[i]? = some x → Positions carrier xs → Positions carrier (x :: xs)

theorem positions_iff {carrier xs : List α} :
    Positions carrier xs ↔ ∀ x ∈ xs, x ∈ carrier := by
  constructor
  · intro r
    induction r with
    | nil => simp
    | pick h _ ih =>
      rw [List.forall_mem_cons]
      exact ⟨List.mem_of_getElem? h, ih⟩
  · induction xs with
    | nil => exact fun _ => .nil
    | cons x xs ih =>
      rw [List.forall_mem_cons]
      intro h
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp h.1
      exact .pick hi (ih h.2)

structure Event (ι α : Type) where
  instruction : ι
  ports : List Nat
  emission : Option α

/-- The selected arguments, including their order, are visible to the
rule. It has no parameter for the ambient set. -/
abbrev Rule (ι σ α : Type) := ι → σ → List α → σ → Option α → Prop

variable (R : Rule ι σ α)

inductive Full : σ → List (Option α) → Set α → List (Event ι α) → σ → Set α → Prop
  | stop {w h s} : Full w h s [] w s
  | fire {w h s e xs w' es z t} :
    resolve h e.ports = some xs → Reads s xs →
    R e.instruction w xs w' e.emission →
    Full w' (h ++ [e.emission]) (add s e.emission) es z t →
    Full w h s (e :: es) z t

/-- The premise choices are resolved before contracting. The store
supplied to the rule contains only these values. -/
inductive Cited (C : Carrier α) : σ → List (Option α) → List (Event ι α) → σ → Prop
  | stop {w h} : Cited C w h [] w
  | fire {w h e xs w' es z} :
    resolve h e.ports = some xs → Positions (C.arrange xs) xs →
    R e.instruction w xs w' e.emission →
    Cited C w' (h ++ [e.emission]) es z →
    Cited C w h (e :: es) z

theorem trace_iff (C : Carrier α) {w z : σ} {h : List (Option α)} {es : List (Event ι α)} {t : Set α} :
    Full R w h (contents h) es z t ↔
      Cited R C w h es z ∧ t = contents (h ++ es.map Event.emission) := by
  induction es generalizing w h with
  | nil =>
    constructor
    · intro r
      cases r
      exact ⟨.stop, by simp⟩
    · rintro ⟨r,eq⟩
      cases r
      simp only [List.map_nil, List.append_nil] at eq
      subst t
      exact .stop
  | cons e es ih =>
    constructor
    · intro r
      cases r with
      | fire fetch _ act next =>
        rw [← append] at next
        obtain ⟨tail,eq⟩ := ih.mp next
        exact ⟨.fire fetch (positions_iff.mpr fun x m => (C.members _ x).mpr m) act tail,
          by simpa using eq⟩
    · rintro ⟨r,eq⟩
      cases r with
      | fire fetch _ act tail =>
        refine .fire fetch (reads_iff.mpr (selected fetch)) act ?_
        rw [← append]
        exact ih.mpr ⟨tail, by simpa using eq⟩

example : resolve [some 4, none, some 4] [2,0,2] = some [4,4,4] := by decide
example : resolve [some 4, none] [0,1] = none := by decide
example : resolve [some 4] [1] = none := by decide

/-- An operation testing absence in the whole set would invalidate the law. -/
example : let h := [some 4, some 7]
          resolve h [0] = some [4] ∧ 7 ∈ contents h ∧ 7 ∉ ([4] : List Nat) := by
  simp [resolve,contents]

#print axioms trace_iff

end Mettapedia.GSLT.Compilation.Correctness.SetHistory
