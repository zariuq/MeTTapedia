module

public import Mettapedia.Machines.ReadOnlyQuery

/-!
# Coordinates of adaptive read observations

A coordinate change must preserve every reached read, not only the
answer. The laws below compose such changes through the existing
query operations without altering their visit order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery

universe u v w x a b c d

variable {K : Type u} {V : Type v} {K' : Type w} {V' : Type x}

structure Coordinates (K : Type u) (V : Type v) (K' : Type w) (V' : Type x) where
  key : K → K'
  reply : V → V'
  first : K → V
  second : K' → V'

namespace Coordinates

variable (coords : Coordinates K V K' V')
variable {A : Type a} {B : Type b} {C : Type c} {D : Type d}

def event (entry : K × V) : K' × V' := (coords.key entry.1,coords.reply entry.2)

def observation (answer : A → B) (seen : Observation K V A) : Observation K' V' B :=
  ⟨answer seen.answer,seen.reads.map coords.event⟩

def Relates (answer : A → B) (first : Program K V A) (second : Program K' V' B) : Prop :=
  run coords.second second = coords.observation answer (run coords.first first)

theorem pure (answer : A → B) (initial : A) :
    coords.Relates answer (.pure initial) (.pure (answer initial)) := rfl

theorem read (answer : A → B) (key : K) (first : V → Program K V A) (second : V' → Program K' V' B)
    (same : coords.second (coords.key key) = coords.reply (coords.first key))
    (more : coords.Relates answer (first (coords.first key)) (second (coords.reply (coords.first key)))) :
    coords.Relates answer (.read key first) (.read (coords.key key) second) := by
  unfold Relates at more ⊢
  simp only [run,same,more,observation,event,List.map_cons]

theorem bind (answer : A → B) (result : C → D)
    {first : Program K V A} {second : Program K' V' B} (opened : coords.Relates answer first second)
    (continues : A → Program K V C) (continues' : B → Program K' V' D)
    (more : ∀ a, coords.Relates result (continues a) (continues' (answer a))) :
    coords.Relates result (ReadOnlyQuery.bind first continues) (ReadOnlyQuery.bind second continues') := by
  unfold Relates at opened more ⊢
  simp only [run_bind,opened,observation,more,List.map_append]

theorem map (answer : A → B) (result : C → D)
    {first : Program K V A} {second : Program K' V' B} (opened : coords.Relates answer first second)
    (f : A → C) (g : B → D) (same : ∀ a, g (answer a) = result (f a)) :
    coords.Relates result (ReadOnlyQuery.map f first) (ReadOnlyQuery.map g second) := by
  apply coords.bind answer result opened
  intro a
  rw [same]
  exact coords.pure result (f a)

theorem traverse {Item : Type c} {Item' : Type d} (items : List Item) (index : Item → Item')
    (answer : A → B) (first : Item → Program K V (List A)) (second : Item' → Program K' V' (List B))
    (visit : ∀ item ∈ items, coords.Relates (List.map answer) (first item) (second (index item))) :
    coords.Relates (List.map answer) (flatTraverse items first) (flatTraverse (items.map index) second) := by
  induction items with
  | nil => exact coords.pure (List.map answer) []
  | cons item rest ih =>
    simp only [List.map_cons,flatTraverse]
    apply coords.bind _ _ (visit item List.mem_cons_self)
    intro batch
    apply coords.map _ _ (ih fun later known => visit later (List.mem_cons_of_mem _ known))
    intro tail
    exact (List.map_append ..).symm

theorem fold {Item : Type c} {Item' : Type d} (items : List Item) (index : Item → Item')
    (answer : A → B) (initial : A)
    (first : A → Item → Program K V A) (second : B → Item' → Program K' V' B)
    (visit : ∀ item ∈ items, ∀ a, coords.Relates answer (first a item) (second (answer a) (index item))) :
    coords.Relates answer (foldQueries items initial first) (foldQueries (items.map index) (answer initial) second) := by
  induction items generalizing initial with
  | nil => exact coords.pure answer initial
  | cons item rest ih =>
    simp only [List.map_cons,foldQueries]
    apply coords.bind _ _ (visit item List.mem_cons_self initial)
    intro a
    exact ih a (fun later known => visit later (List.mem_cons_of_mem _ known))

#print axioms Coordinates.read
#print axioms Coordinates.bind
#print axioms Coordinates.traverse
#print axioms Coordinates.fold

end Coordinates

end Mettapedia.Machines.ReadOnlyQuery
