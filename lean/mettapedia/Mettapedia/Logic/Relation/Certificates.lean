module

public import Mathlib.Logic.Relation

/-!
# Checked witnesses for composite relations

A witness for one edge need not be unique. For a composite the witness
includes the intermediate vertex. For a path each visit records its
destination and its edge witness, so the checker never has to guess a
vertex or choose a direction. The existence of accepted witnesses is
exactly relational composition, path closure or equivalence closure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Relation

open _root_.Relation

universe u v w

structure Certificates {X : Type u} (R : X → X → Prop) (E : Type v) where
  check : X → X → E → Bool
  accepts : ∀ a b, (∃ p, check a b p = true) ↔ R a b

namespace Certificates

variable {X : Type u} {E : Type v} {F : Type w} {R S : X → X → Prop}

def via (c : Certificates R E) (same : ∀ a b, R a b ↔ S a b) : Certificates S E :=
  ⟨c.check,fun a b => (c.accepts a b).trans (same a b)⟩

def compose (first : Certificates R E) (last : Certificates S F) :
    Certificates (fun a b => ∃ x, R a x ∧ S x b) (X × E × F) where
  check a b p := first.check a p.1 p.2.1 && last.check p.1 b p.2.2
  accepts a b := by
    constructor
    · rintro ⟨⟨x,p,q⟩,ok⟩
      obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨x,(first.accepts _ _).mp ⟨p,u⟩,(last.accepts _ _).mp ⟨q,v⟩⟩
    · rintro ⟨x,u,v⟩
      obtain ⟨p,hp⟩ := (first.accepts _ _).mpr u
      obtain ⟨q,hq⟩ := (last.accepts _ _).mpr v
      exact ⟨(x,p,q),Bool.and_eq_true_iff.mpr ⟨hp,hq⟩⟩

def orient (c : Certificates R E) : Certificates (SymmGen R) (Bool × E) where
  check a b p := if p.1 then c.check a b p.2 else c.check b a p.2
  accepts a b := by
    constructor
    · rintro ⟨⟨dir,p⟩,ok⟩
      cases dir
      · exact Or.inr ((c.accepts b a).mp ⟨p,ok⟩)
      · exact Or.inl ((c.accepts a b).mp ⟨p,ok⟩)
    · rintro (u | v)
      · obtain ⟨p,ok⟩ := (c.accepts _ _).mpr u
        exact ⟨(true,p),ok⟩
      · obtain ⟨p,ok⟩ := (c.accepts _ _).mpr v
        exact ⟨(false,p),ok⟩

variable [DecidableEq X]

def refl : Certificates (X := X) Eq Unit where
  check a b _ := decide (a = b)
  accepts a b := by simp

def walk (c : Certificates R E) (a b : X) : List (X × E) → Bool
  | [] => decide (a = b)
  | (x,p) :: rest => c.check a x p && c.walk x b rest

def paths (c : Certificates R E) : Certificates (ReflTransGen R) (List (X × E)) where
  check := c.walk
  accepts a b := by
    constructor
    · rintro ⟨ps,ok⟩
      induction ps generalizing a with
      | nil =>
        obtain rfl : a = b := of_decide_eq_true ok
        exact .refl
      | cons p ps ih =>
        obtain ⟨x,q⟩ := p
        rw [walk] at ok
        obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
        exact (ih x rest).head ((c.accepts _ _).mp ⟨q,one⟩)
    · intro path
      induction path using ReflTransGen.head_induction_on with
      | refl => exact ⟨[],by simp [walk]⟩
      | @head x y step _ ih =>
        obtain ⟨p,one⟩ := (c.accepts _ _).mpr step
        obtain ⟨ps,rest⟩ := ih
        exact ⟨(y,p) :: ps,by rw [walk]; exact Bool.and_eq_true_iff.mpr ⟨one,rest⟩⟩

def equivalence (c : Certificates R E) : Certificates (EqvGen R) (List (X × Bool × E)) :=
  c.orient.paths.via fun _ _ => by rw [EqvGen.reflTransGen_symmGen]

#print axioms compose
#print axioms equivalence

end Certificates
end Mettapedia.Logic.Relation
