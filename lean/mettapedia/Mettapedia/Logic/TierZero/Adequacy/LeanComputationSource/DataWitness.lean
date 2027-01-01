module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReflexivityMismatch

/-!
# Reflexivity on a postulate or an opaque value

Even if the type is independent of every universe argument, changing
the universe at the head can invalidate the given proof. The result
here concerns the actual typed judgment including the supplied witness.
The carrier is an abstract type in the first data universe.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityObservation

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice ProjectionShapes
open InstanceObservation (Profile Admissible File Entry Equivalent observes view select select_hit
  carrier carrier_ok element_point universeOne)
open EqualityModel (Fragment)
open ShapeLogRelCore (SafeCtx)
open EqualityRecursion (relation)
open Revision (Theory)
open ReadbackTerms (Entered)
open _root_.Lean (Name)
open Lean4Lean (VLevel recName)

abbrev HasWitness (t : Theory) (U : Nat) (Γ : List LocalDecl) (A x y : Expr) :=
  Revision.Derives t U .safe Γ (EqualityRecursion.reflexive one A x)
    (EqualityRecursion.reflexive one A x) (relation one A x y)

variable {t : Theory} {U : Nat} {Γ : List LocalDecl} {P : Name → Prop}
    {p : Profile} {m : TShape} {c a : Name} {ls ms : List VLevel}
    {A x y : Expr} {policy : AxiomPolicy}

theorem sees_name (hit : p c ls = some m) : sees p m (.const c ls) :=
  .const ⟨_,hit,TShape.le_refl _⟩

theorem independent_name (free : c ≠ eqName) (other : c ≠ recName eqName) :
    Independent (.const c ls) := by
  have n : nameEqB eqName c = false :=
    Bool.eq_false_iff.mpr fun h => free (nameEqB_iff.mp h).symm
  have r : nameEqB (recName eqName) c = false :=
    Bool.eq_false_iff.mpr fun h => other (nameEqB_iff.mp h).symm
  simp [Independent,Expr.mentions,n,r]

theorem submodel (ok : Admissible t p) (h : sees p m x) :
    LE_InterpWith (view p) Valuation.nil m x := by
  refine h.mono_Const ?_
  intro n name us hit
  apply EqualityShapes.WithRec.old _ hit
  rintro rfl
  obtain ⟨_,found,_⟩ := hit
  rw [ok.recursor] at found
  contradiction

def equality (fragment : Fragment t) : Entry t eqName canonicalEqType where
  info := EqualityRecursion.formerInfo
  present := fragment.extendsEq.visible.lookup EqualityRecursion.former_present
  typeOf := rfl
  allowed := ⟨by nofun,by nofun⟩
  refl := fun eq => Bool.false_ne_true
    ((show nameEqB eqName eqReflName = false from rfl).symm.trans (nameEqB_iff.mpr eq))
  recursor := apart

theorem exchange (fragment : Fragment t)
    (kind : Revision.Derives t U .safe Γ A A universeOne)
    (same : Revision.Derives t U .safe Γ x y A) : HasWitness t U Γ A x y := by
  have formed := same.trans same.symm
  have up : one.WF U := trivial
  exact .defeqDF (EqualityRecursion.compare_indices fragment.extendsEq up kind formed same)
    (EqualityRecursion.reflexivity fragment.extendsEq up kind formed)

theorem carrier_formed (domain : Entry t a universeOne) (mono : domain.info.uvars = 0) :
    Revision.Derives t U .safe Γ (InstanceObservation.ground a) (InstanceObservation.ground a) universeOne := by
  have typed := @Revision.Derives.constDF t U .safe Γ _ _ [] [] domain.present domain.allowed
    (by rw [domain.typeOf]; exact trivial) (fun _ h => nomatch h) (fun _ h => nomatch h) mono.symm .nil
  rw [domain.typeOf] at typed
  exact typed

theorem data_witness (file : File policy t) (safe : policy.allowUnsafe = false)
    (ctx : SafeCtx t U Γ) (entered : Entered .introduced U P t .safe Γ)
    (domain : Entry t a universeOne) (mono : domain.info.uvars = 0)
    (datum : Entry t c (InstanceObservation.ground a)) (left : ∀ l ∈ ls, l.WF U)
    (right : ∀ l ∈ ms, l.WF U) (len : ls.length = datum.info.uvars) :
    HasWitness t U Γ (InstanceObservation.ground a) (.const c ls) (.const c ms) ↔ Equivalent ls ms := by
  constructor
  · intro proof
    by_contra diff
    have ca := datum.distinct domain (by intro eq; cases eq)
    have ea := (equality file.fragment).distinct domain (by intro eq; cases eq)
    have ec := (equality file.fragment).distinct datum (by intro eq; cases eq)
    let q := select (carrier a) c ls TShape.zero
    have ok : Admissible t q := (carrier_ok domain).add (element_point datum ca ls)
    have free : ∀ us, q eqName us = none := by
      intro us
      simp [q,carrier,select,ec,ea,InstanceObservation.unobserved]
    have base : q a [] = some TShape.nat := by
      unfold q
      rw [select,ite_eq_right (Ne.symm ca)]
      exact select_hit ..
    refine no_reflexivity file safe ctx entered ok free ?_ ?_ ?_ ?_ proof
    · exact sees_name base
    · exact sees_name (select_hit ..)
    · exact independent_name (Ne.symm ec) datum.recursor
    · intro seen
      exact InstanceObservation.nonzero (InstanceObservation.unseen datum.recursor
        (InstanceObservation.select_miss diff) (submodel ok seen))
  · intro eq
    have typed := @Revision.Derives.constDF t U .safe Γ _ _ _ _ datum.present datum.allowed
      (by rw [datum.typeOf]; simp [InstanceObservation.ground,Expr.LevelWF]) left right len eq
    rw [datum.typeOf] at typed
    exact exchange file.fragment (carrier_formed domain mono) typed

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityObservation
