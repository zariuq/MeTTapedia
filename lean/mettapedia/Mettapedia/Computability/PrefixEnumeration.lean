module

public import Mathlib.Logic.Equiv.List

/-!
# Enumerating data directly at dependent indices

A word of natural numbers chooses constructors and supplies finite
payloads. The reader can change its type after seeing a prefix.
Consequently a binding constructor can request its body at the
extended scope and a telescope can direct all its arguments.

A successful prefix remains successful at every sufficiently large
height, with the unread suffix intact. Joining such witnesses requires
only concatenation of the words and the maximum of their heights.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.PrefixEnumeration

abbrev Reader (α : Type) := List Nat → Option (α × List Nat)
abbrev Family (α : Type) := Nat → Reader α

variable {α β γ : Type}

def value (x : α) : Reader α := fun rest => some (x,rest)

def apply (f : Reader (α → β)) (arg : Reader α) : Reader β := fun data =>
  (f data).bind fun g => (arg g.2).bind fun y => some (g.1 y.1,y.2)

scoped infixl:62 " ⋆ " => apply

def next (head : Reader α) (tail : α → Reader β) : Reader β := fun data =>
  (head data).bind fun h => tail h.1 h.2

def empty : Reader α := fun _ => none

def number : Reader Nat
  | [] => none
  | n :: rest => some (n,rest)

def branch (choices : List (Reader α)) : Reader α :=
  next number fun i => choices[i]?.getD empty

def readAs (α : Type) [Encodable α] : Reader α
  | [] => none
  | n :: rest => (Encodable.decode n).map fun x => (x,rest)

def offers (p : Family α) (x : α) :=
  ∃ (word : List Nat) (k : Nat), ∀ depth ≥ k, ∀ rest, p depth (word ++ rest) = some (x,rest)

namespace offers

theorem single (x : α) : offers (fun _ => value x) x :=
  ⟨[],0,fun _ _ _ => rfl⟩

theorem decoded [Encodable α] (x : α) : offers (fun _ => readAs α) x := by
  exact ⟨[Encodable.encode x],0,fun _ _ _ => by simp [readAs]⟩

theorem numbered (n : Nat) : offers (fun _ => number) n :=
  ⟨[n],0,fun _ _ _ => rfl⟩

theorem app {p : Family (α → β)} {q : Family α} {f x}
    (a : offers p f) (b : offers q x) :
    offers (fun n => p n ⋆ q n) (f x) := by
  obtain ⟨u,i,seen⟩ := a
  obtain ⟨v,j,known⟩ := b
  refine ⟨u ++ v,max i j,fun n le rest => ?_⟩
  simp only [apply,List.append_assoc,seen n (le_trans (le_max_left ..) le),Option.bind_some,
    known n (le_trans (le_max_right ..) le)]

theorem bind {p : Family α} {q : α → Family β} {x y}
    (a : offers p x) (b : offers (q x) y) :
    offers (fun n => next (p n) (fun u => q u n)) y := by
  obtain ⟨u,i,seen⟩ := a
  obtain ⟨v,j,known⟩ := b
  refine ⟨u ++ v,max i j,fun n le rest => ?_⟩
  simp only [next,List.append_assoc,seen n (le_trans (le_max_left ..) le),Option.bind_some,
    known n (le_trans (le_max_right ..) le)]

theorem select {p : Family α} {choices : Nat → List (Reader α)}
    (unfolding : ∀ n, p (n+1) = branch (choices n))
    (index : Nat) {x : α} (child : offers (fun n => (choices n)[index]?.getD empty) x) :
    offers p x := by
  obtain ⟨u,k,h⟩ := child
  refine ⟨index::u,k+1,?_⟩
  rintro (_|n) le rest
  · contradiction
  · rw [unfolding]
    exact h n (Nat.le_of_succ_le_succ le) rest

end offers

structure Enumeration (α : Type) where
  read : Family α
  complete : ∀ x, offers read x

namespace Enumeration

def encodable (α : Type) [Encodable α] : Enumeration α :=
  ⟨fun _ => readAs α,offers.decoded⟩

def singleton (x : α) (eq : ∀ y, x = y) : Enumeration α :=
  ⟨fun _ => value x,fun y => (eq y) ▸ offers.single x⟩

def noneOf [IsEmpty α] : Enumeration α :=
  ⟨fun _ => empty,fun x => isEmptyElim x⟩

def product (a : Enumeration α) (b : Enumeration β) : Enumeration (α × β) :=
  ⟨fun n => value Prod.mk ⋆ a.read n ⋆ b.read n,fun x =>
    ((offers.single _).app (a.complete x.1)).app (b.complete x.2)⟩

def sigma {B : α → Type} (a : Enumeration α) (b : ∀ i, Enumeration (B i)) :
    Enumeration (Σ i, B i) where
  read n := next (a.read n) fun i => value (Sigma.mk i) ⋆ (b i).read n
  complete x := offers.bind (q := fun i m => value (Sigma.mk i) ⋆ (b i).read m)
    (a.complete x.1) ((offers.single _).app ((b x.1).complete x.2))

def image (a : Enumeration α) (f : α → β) (total : Function.Surjective f) :
    Enumeration β where
  read n := value f ⋆ a.read n
  complete x := by
    obtain ⟨y,rfl⟩ := total x
    exact (offers.single _).app (a.complete y)

def listsAt (a : Enumeration α) : Family (List α)
  | 0 => empty
  | k+1 => branch [value [],value List.cons ⋆ a.read k ⋆ listsAt a k]

def lists (a : Enumeration α) : Enumeration (List α) where
  read := a.listsAt
  complete xs := by
    have split (n) : a.listsAt (n+1) =
        branch [value [],value List.cons ⋆ a.read n ⋆ a.listsAt n] := rfl
    induction xs with
    | nil => exact offers.select split 0 (offers.single [])
    | cons x _ ih => exact offers.select split 1 (((offers.single _).app (a.complete x)).app ih)

def atWord (a : Enumeration α) (depth : Nat) (word : List Nat) : Option α := do
  let (x,[]) ← a.read depth word | none
  return x

def atRank (a : Enumeration α) (n : Nat) : Option α :=
  (Encodable.decode n : Option (Nat × List Nat)).bind fun p => a.atWord p.1 p.2

theorem reaches (a : Enumeration α) (x : α) : ∃ n, a.atRank n = some x := by
  obtain ⟨w,k,seen⟩ := a.complete x
  refine ⟨Encodable.encode (k,w),?_⟩
  simp [atRank,atWord,show a.read k w = some (x,[]) by simpa using seen k le_rfl []]

theorem search_iff (a : Enumeration α) (ok : α → Bool) :
    (∃ n, (a.atRank n).any ok) ↔ ∃ x, ok x := by
  constructor
  · rintro ⟨n,h⟩
    cases e : a.atRank n with
    | none => rw [e] at h; contradiction
    | some x => rw [e] at h; exact ⟨x,h⟩
  · rintro ⟨x,h⟩
    obtain ⟨n,e⟩ := a.reaches x
    exact ⟨n,by rw [e];exact h⟩

#print axioms reaches
#print axioms search_iff

end Enumeration
end Mettapedia.Computability.PrefixEnumeration
