module

public import Mettapedia.GSLT.Logic.HigherOrderModalEvaluation

/-!
# Joining higher-order observations across a map of interfaces

A specialized vocabulary on J can join a general vocabulary on I when
each specialized state is a state at the corresponding general interface.
Both vocabularies retain every dependent reply field. A formula may nest
tests from either vocabulary in any order allowed by the interfaces.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.HigherOrderModal.Joined

open HigherOrderBisimulation

universe u v a

variable {I J : Type u} {X : I → Type v} {V : Vocabulary.{u,u} I} {W : Vocabulary.{u,u} J}
  {F : J → I} {i j : I} {p q : J} {A : I → Type a}

inductive Shape (V : Vocabulary.{u,u} I) (W : Vocabulary.{u,u} J) (F : J → I) :
    I → I → Type u where
  | outer {i j : I} (k : V.Skeleton i j) : Shape V W F i j
  | inner {p q : J} (k : W.Skeleton p q) : Shape V W F (F p) (F q)

def slots : {i j : I} → Shape V W F i j → Type u
  | _, _, .outer k => V.Slot k
  | _, _, .inner k => W.Slot k

def target : {i j : I} → (k : Shape V W F i j) → slots k → I
  | _, _, .outer k, f => V.interface k f
  | _, _, .inner k, f => F (W.interface k f)

def vocabulary (V : Vocabulary.{u,u} I) (W : Vocabulary.{u,u} J) (F : J → I) :
    Vocabulary.{u,u} I where
  Skeleton := Shape V W F
  Slot := slots
  interface := target

abbrev outer (W : Vocabulary.{u,u} J) (F : J → I) (k : V.Skeleton i j) :
    (vocabulary V W F).Skeleton i j := Shape.outer k

abbrev inner (V : Vocabulary.{u,u} I) (F : J → I) (k : W.Skeleton p q) :
    (vocabulary V W F).Skeleton (F p) (F q) := Shape.inner k

def outerReply (W : Vocabulary.{u,u} J) (F : J → I) (k : V.Skeleton i j) :
    Reply X k ≃ Reply X (outer W F k) where
  toFun z := reply (X := X) (outer W F k) (fun f => z (some f)) (z none)
  invFun z := reply (X := X) k (fun f => z (some f)) (z none)
  left_inv := reply_eta
  right_inv := reply_eta

def innerReply (V : Vocabulary.{u,u} I) (F : J → I) (k : W.Skeleton p q) :
    Reply (X ∘ F) k ≃ Reply X (inner V F k) where
  toFun z := reply (X := X) (inner V F k) (fun f => z (some f)) (z none)
  invFun z := reply (X := X ∘ F) k (fun f => z (some f)) (z none)
  left_inv := reply_eta
  right_inv := reply_eta

variable (L : System.{u,v,u,a} V X) (R : System.{u,v,u,a} W (X ∘ F))

def act : {i j : I} → (k : Shape V W F i j) → ((f : slots k) → X (target k f)) →
    X i → X j → Prop
  | _, _, .outer k, data, x, y => L.act ⟨k, data⟩ x y
  | _, _, .inner k, data, x, y => R.act ⟨k, data⟩ x y

def system : System (vocabulary V W F) X where
  Atom := L.Atom
  observes := L.observes
  act l := act L R l.skeleton l.payload

variable (l : Reader V X A) (r : Reader W (X ∘ F) (A ∘ F))

def list : {i j : I} → (k : Shape V W F i j) → X i →
    List (Reply (V := vocabulary V W F) (i := i) (j := j) X k)
  | _, _, .outer k, x => (l.list k x).map (outerReply W F k)
  | _, _, .inner k, x => (r.list k x).map (innerReply V F k)

def reader : Reader (vocabulary V W F) X A where
  atom := l.atom
  list := list l r

theorem mem_equiv {α β : Type*} (e : α ≃ β) (xs : List α) (y : β) :
    y ∈ xs.map e ↔ e.symm y ∈ xs := by
  rw [List.mem_map]
  exact ⟨fun ⟨x,h,eq⟩ => (e.eq_symm_apply.mpr eq) ▸ h,
    fun h => ⟨_,h,e.apply_symm_apply _⟩⟩

/-- Only the inner transitions are needed. Atom evaluation always belongs
to the general interface, including at a specialized state. -/
theorem correct {l : Reader V X L.Atom} {r : Reader W (X ∘ F) (L.Atom ∘ F)}
    (left : Correct L l)
    (right : ∀ {p q} (k : W.Skeleton p q) x z, z ∈ r.list k x ↔ responds R k x z) :
    Correct (system L R) (reader l r) := by
  constructor
  · exact left.atomic
  · intro i j k x z
    change Shape V W F i j at k
    cases k with
    | outer k =>
      exact (mem_equiv (outerReply W F k) _ z).trans (left.listed _ _ _)
    | inner k =>
      exact (mem_equiv (innerReply V F k) _ z).trans (right _ _ _)

end Mettapedia.GSLT.HigherOrderModal.Joined

