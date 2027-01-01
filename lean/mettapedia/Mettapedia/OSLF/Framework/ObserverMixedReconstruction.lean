module

public import Mettapedia.OSLF.Framework.ObserverMixedModal

/-!
# Finite characteristic formulas for mixed observer experiments

A finite reading tree is enough, even if an equation class has infinite
branching or contains cyclic readings. Only the left class needs a tree.
This criterion is separate from the syntactic coverage test on presentations.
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

open Mettapedia.GSLT
open HigherOrderBisimulation
open HigherOrderModal (Formula Holds Equivalent responds agree)

variable {I : Type} {At : I → Pattern → Prop} {E : Setoid Pattern}
  {i : I} {x y : State At i}

variable {access : Access I}

/-- A finite derivation using the available instruments. A tree node is
one complete experiment. Its subtrees describe every exposed port. -/
inductive Tree (base : BasePremiseEvaluator) (lang : LanguageDef.Source) (cut : CollType)
    (E : Setoid Pattern) (At : I → Pattern → Prop) (access : Access I) :
    {i : I} → State At i → Prop where
  | leaf {i : I} {x : State At i} {a : Atom}
      (done : (system base lang cut E At access).observes a x) :
    Tree base lang cut E At access x
  | branch {i : I} {x : State At i} {q : Question I} {a : Fields At q}
      (seen : Reads base lang cut E At access q x a)
      (more : ∀ r, Tree base lang cut E At access (a r)) :
    Tree base lang cut E At access x

theorem Tree.change (t : Tree base lang cut E At access x) (h : E.r x.val y.val) :
    Tree base lang cut E At access y := by
  cases t with
  | leaf seen => exact .leaf (atoms_change h _ seen)
  | branch seen more => exact .branch (seen.change h) more

/-- Each child is tested in the context in which it was returned, including
the extra local names introduced by its own scoped port. -/
theorem Tree.characteristic (law : InvertsAt E At) (t : Tree base lang cut E At access x) :
    ∃ φ : Formula (vocabulary I) (fun _ => Atom) i,
      ∀ y : State At i, Holds (system base lang cut E At access) φ y ↔ E.r x.val y.val := by
  induction t with
  | @leaf i x a observed =>
    refine ⟨.atom a,fun y => ?_⟩
    change (system base lang cut E At access).observes a y ↔ _
    refine ⟨?_,fun h => atoms_change h a observed⟩
    obtain ⟨_,l,e,seen⟩ := observed
    rintro ⟨_,r,d,other⟩
    exact E.trans e (E.trans (show E.r l.val r.val from
      (seen.faithful other).symm ▸ E.refl _) (E.symm d))
  | @branch i x q a seen _ ih =>
    choose test holds using ih
    let shape : (vocabulary I).Skeleton i i := q
    let position : Fin q.arity → HigherOrderModal.Port shape := fun r => some r
    refine ⟨.event (j := i) shape position test,fun y => ?_⟩
    change (∃ a : HigherOrderModal.Reply (State At) shape,
      responds (system base lang cut E At access) shape y a ∧
      ∀ r, Holds (system base lang cut E At access) (test r) (a (some r))) ↔ _
    constructor
    · rintro ⟨ans,⟨_,_,reply⟩,ok⟩
      exact seen.invert law reply (fun r => (holds r _).mp (ok r))
    · intro h
      exact ⟨HigherOrderModal.reply (X := State At) shape a y,
        ⟨rfl,E.refl _,seen.change h⟩,fun r => (holds r _).mpr (E.refl _)⟩

theorem Tree.modal_iff (law : InvertsAt E At) (t : Tree base lang cut E At access x) :
    Equivalent (system base lang cut E At access) i x y ↔ E.r x.val y.val := by
  constructor
  · intro equiv
    obtain ⟨φ,h⟩ := t.characteristic law
    exact (h y).mp ((equiv φ).mp ((h x).mpr (E.refl _)))
  · intro h
    exact HigherOrderModal.necessary _ _ _ _ (bisimulation _ _ _ h)

/-- Reconstruction without an image-finiteness assumption. -/
theorem Tree.bisimilar_iff (law : InvertsAt E At) (t : Tree base lang cut E At access x) :
    (system base lang cut E At access).Bisimilar i x y ↔ E.r x.val y.val :=
  ⟨fun h => (t.modal_iff law).mp (HigherOrderModal.necessary _ _ _ _ h),
    fun h => bisimulation _ _ _ h⟩

/-- Equality in the behavioural quotient of the actual instrument vocabulary
has exactly the prescribed kernel on every class with a finite reading. -/
theorem Tree.quotient_iff (law : InvertsAt E At) (t : Tree base lang cut E At access x) :
    (system base lang cut E At access).toClass x =
      (system base lang cut E At access).toClass y ↔
      Quotient.mk E x.val = Quotient.mk E y.val := by
  rw [System.class_eq_iff,t.bisimilar_iff law,Quotient.eq]

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

