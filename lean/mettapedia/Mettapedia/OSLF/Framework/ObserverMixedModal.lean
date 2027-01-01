module

public import Mettapedia.OSLF.Framework.ObserverMixedEquations
public import Mettapedia.GSLT.Logic.HigherOrderModalTests

/-!
# Typed modal experiments on the raw observer extension

A read is non-destructive. An experiment chooses one well-formed
representative, runs the actual administrative steps there, and exposes
all the resulting fields together. The fields may have different types
and different binding contexts. Replacing the result at any port by
another representative of its class is allowed only at the same interface.

No assumption about the number of available representatives or answers is
used. The vocabulary contains only finite tests. In particular it has no
atom naming the class to be reconstructed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Mixed

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {p q : Pattern} {xs ys : List Pattern}

abbrev State {I : Type} (At : I → Pattern → Prop) (i : I) := { p : Pattern // At i p }

open Mettapedia.GSLT
open HigherOrderBisimulation
open HigherOrderModal (Formula Holds Equivalent responds agree)

variable {I : Type} {At : I → Pattern → Prop} {E : Setoid Pattern}
  {i : I} {x y : State At i}

structure Question (I : Type) where
  tag : Tag
  arity : ℕ
  port : Fin arity → I

/-- This permission concerns the source and result interfaces, never
the term being examined. -/
structure Access (I : Type) where
  atom : I → Atom → Prop
  ask : I → Question I → Prop

def vocabulary (I : Type) : Vocabulary I where
  Skeleton _ _ := Question I
  Slot q := Fin q.arity
  interface q := q.port

abbrev Fields (At : I → Pattern → Prop) (q : Question I) :=
  (r : Fin q.arity) → State At (q.port r)

def row {q : Question I} (a : Fields At q) := List.ofFn fun r => (a r).val

def Reads (base : BasePremiseEvaluator) (lang : LanguageDef.Source) (cut : CollType)
    (E : Setoid Pattern) (At : I → Pattern → Prop) (access : Access I)
    {i : I} (q : Question I) (x : State At i) (a : Fields At q) : Prop :=
  access.ask i q ∧ ∃ (source : State At i) (out : Fields At q),
    E.r x.val source.val ∧ Reply base lang cut q.tag source.val (row out) ∧
    ∀ r, E.r (out r).val (a r).val

def system (base : BasePremiseEvaluator) (lang : LanguageDef.Source) (cut : CollType)
    (E : Setoid Pattern) (At : I → Pattern → Prop) (access : Access I) :
    System (vocabulary I) (State At) where
  Atom _ := Atom
  observes {i} t x := access.atom i t ∧
    ∃ src : State At i, E.r x.val src.val ∧ Seen base lang t src.val
  act {i j} l x z := i = j ∧ E.r x.val z.val ∧
    Reads base lang cut E At access l.skeleton x l.payload

variable {access : Access I}

theorem Reads.change {q : Question I} {a : Fields At q}
    (h : Reads base lang cut E At access q x a) (e : E.r x.val y.val) :
    Reads base lang cut E At access q y a := by
  obtain ⟨perm,p,b,eq,reply,done⟩ := h
  exact ⟨perm,p,b,E.trans (E.symm e) eq,reply,done⟩

theorem atoms_change (e : E.r x.val y.val) (t : Atom) :
    (system base lang cut E At access).observes t x →
      (system base lang cut E At access).observes t y := by
  rintro ⟨perm,src,h,seen⟩
  exact ⟨perm,src,E.trans (E.symm e) h,seen⟩

/-- Using the same witness in both experiments works even when the
equation profile changes a head or gives infinitely many presentations. -/
theorem bisimulation :
    (fun (i : I) (x y : State At i) => E.r x.val y.val) ≤
      (system base lang cut E At access).Bisimilar := by
  apply HigherOrderModal.coinduction
  · intro i x y h
    exact E.symm h
  · intro i x y h t
    exact ⟨atoms_change h t,atoms_change (E.symm h) t⟩
  · intro i j x y h k a step
    obtain ⟨ij,eq,read⟩ := step
    exact ⟨a,⟨ij,E.trans (E.symm h) eq,read.change h⟩,fun _ => E.refl _⟩

theorem row_related {q : Question I} {a b : Fields At q}
    (h : ∀ r, E.r (a r).val (b r).val) : List.Forall₂ E.r (row a) (row b) := by
  apply List.forall₂_of_length_eq_of_get
  · simp [row]
  · intro n hn hm
    simp only [row,List.length_ofFn] at hn hm
    simp only [row,List.get_eq_getElem,List.getElem_ofFn]
    exact h ⟨n,hn⟩

/-- A typed profile need only admit inversion at its actual interfaces.
For example, the declared collection laws require a typed carrier. -/
structure InvertsAt (E : Setoid Pattern) (At : I → Pattern → Prop) : Prop where
  invert : ∀ {i p q k xs ys}, At i p → At i q →
    Shape k p xs → Shape k q ys → List.Forall₂ E.r xs ys → E.r p q

theorem Respects.atInterfaces (law : Respects E) : InvertsAt E At :=
  ⟨fun _ _ h g t => law.inverts h g t⟩

theorem Reads.invert {q : Question I} {a b : Fields At q}
    (law : InvertsAt E At) (left : Reads base lang cut E At access q x a)
    (right : Reads base lang cut E At access q y b)
    (pairs : ∀ r, E.r (a r).val (b r).val) : E.r x.val y.val := by
  obtain ⟨_,src,out,e,h,finish⟩ := left
  obtain ⟨_,src',out',d,h',finish'⟩ := right
  exact E.trans e (E.trans (law.invert src.property src'.property h.shape h'.shape (row_related (fun r =>
    E.trans (finish r) (E.trans (pairs r) (E.symm (finish' r)))))) (E.symm d))

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

