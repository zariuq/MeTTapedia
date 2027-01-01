module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DataWitness

/-!
# Reflexivity on the application of two fixed symbols

The public function and its argument may have unrelated lists of
universe parameters. One graph, active only at the first function
instance, returns a mark only on the first argument instance.
Thus both vectors can be recovered independently from a successful
use of reflexivity. Neither has to occur in the result type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityObservation

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice ProjectionShapes
open InstanceObservation (Profile Admissible File Entry Equivalent observes select select_hit
  carrier carrier_ok element_point universeOne graph graph_point)
open ShapeLogRelCore (SafeCtx)
open Revision (Theory)
open ReadbackTerms (Entered)
open _root_.Lean (Name)
open Lean4Lean (VLevel recName)

abbrev call (fn : Name) (ls : List VLevel) (arg : Name) (xs : List VLevel) :=
  Expr.app (.const fn ls) (.const arg xs)

variable {t : Theory} {U : Nat} {Γ : List LocalDecl} {P : Name → Prop}
    {p : Profile} {c a i : Name} {ls ms xs ys : List VLevel} {policy : AxiomPolicy}

theorem independent_call (ce : c ≠ eqName) (cr : c ≠ recName eqName)
    (ie : i ≠ eqName) (ir : i ≠ recName eqName) :
    Independent (call c ls i xs) := by
  have f := independent_name (ls := ls) ce cr
  have x := independent_name (ls := xs) ie ir
  simp only [Independent,Expr.mentions,Bool.or_eq_false_iff] at f x ⊢
  exact ⟨⟨f.1,x.1⟩,⟨f.2,x.2⟩⟩

abbrev testGraph := graph InstanceObservation.result

/-- A missing function observation and a failed argument test are
two different reasons the same output observation is impossible. -/
theorem call_requires (ok : Admissible t p) (cr : c ≠ recName eqName)
    (ir : i ≠ recName eqName)
    (visible : sees p TShape.zero (call c ms i ys))
    (key : ¬ Equivalent ls ms → p c ms = none)
    (hit : Equivalent ls ms → p c ms = some testGraph)
    (second : ¬ Equivalent xs ys → p i ys = none) :
    Equivalent ls ms ∧ Equivalent xs ys := by
  have seen := submodel ok visible
  have same : Equivalent ls ms := by
    by_contra changed
    obtain ⟨g,b,head,_,low⟩ := app_inv seen
    have le := InstanceObservation.unseen cr (key changed) head
    have bound := TShape.app_mono le (TShape.le_refl b)
    rw [TShape.app_bot_l] at bound
    exact InstanceObservation.nonzero (TShape.le_trans low bound)
  exact ⟨same, Classical.byContradiction fun diff =>
    InstanceObservation.absent_argument ir (second diff) cr (hit same) seen⟩

variable (file : File policy t) (safe : policy.allowUnsafe = false)
    (ctx : SafeCtx t U Γ) (entered : Entered .introduced U P t .safe Γ)
    (domain : Entry t a universeOne) (fn : Entry t c (InstanceObservation.arrow a))
    (arg : Entry t i (InstanceObservation.ground a))

include file safe ctx entered domain fn arg

theorem call_needed (proof : HasWitness t U Γ (InstanceObservation.ground a)
    (call c ls i xs) (call c ms i ys)) :
    Equivalent ls ms ∧ Equivalent xs ys := by
  have ca := fn.distinct domain (by intro eq; cases eq)
  have ci := fn.distinct arg (by intro eq; cases eq)
  have ia := arg.distinct domain (by intro eq; cases eq)
  have ea := (equality file.fragment).distinct domain (by intro eq; cases eq)
  have ei := (equality file.fragment).distinct arg (by intro eq; cases eq)
  have ec := (equality file.fragment).distinct fn (by intro eq; cases eq)
  let r := select (carrier a) i xs TShape.zero
  have part : Admissible t r := (carrier_ok domain).add (element_point arg ia xs)
  have free : ∀ us, r c us = none := by
    intro us
    simp [r,carrier,select,ci,ca,InstanceObservation.unobserved]
  have dom : r a [] = some TShape.nat := by
    unfold r
    rw [select,ite_eq_right (Ne.symm ia)]
    exact select_hit ..
  have test := graph_point fn free dom InstanceObservation.result Shape.HasType.zero_nat ls
  let q := select r c ls testGraph
  have ok : Admissible t q := part.add test
  have empty : ∀ us, q eqName us = none := by
    intro us
    simp [q,r,carrier,select,ec,ei,ea,InstanceObservation.unobserved]
  have first : q i xs = some TShape.zero := by
    unfold q
    rw [select,ite_eq_right (Ne.symm ci)]
    exact select_hit ..
  have original : sees q TShape.zero (call c ls i xs) :=
    .app (sees_name (select_hit ..)) (sees_name first)
      (TShape.le_app_lam'_single (x := InstanceObservation.result) (v := InstanceObservation.result))
  have tested : sees q TShape.zero (call c ms i ys) := by
    by_contra no
    refine no_reflexivity (A := InstanceObservation.ground a) (B := InstanceObservation.ground a)
      (x := call c ls i xs) (y := call c ls i xs) (z := call c ms i ys) file safe ctx entered ok empty ?_ original ?_ no proof
    · apply sees_name (p := q) (c := a) (ls := [])
      unfold q
      rw [select,ite_eq_right (Ne.symm ca),dom]
    · exact independent_call (Ne.symm ec) fn.recursor (Ne.symm ei) arg.recursor
  refine call_requires ok fn.recursor arg.recursor tested
    (fun no => InstanceObservation.select_miss no) ?_ ?_
  · intro yes
    unfold q
    rw [select,ite_eq_left rfl,ite_eq_left yes]
  · intro no
    unfold q
    rw [select,ite_eq_right (Ne.symm ci)]
    exact InstanceObservation.select_miss no

theorem call_witness (mono : domain.info.uvars = 0)
    (left : ∀ l ∈ ls, l.WF U) (right : ∀ l ∈ ms, l.WF U) (len : ls.length = fn.info.uvars)
    (leftArg : ∀ l ∈ xs, l.WF U) (rightArg : ∀ l ∈ ys, l.WF U) (num : xs.length = arg.info.uvars) :
    HasWitness t U Γ (InstanceObservation.ground a) (call c ls i xs) (call c ms i ys) ↔
      Equivalent ls ms ∧ Equivalent xs ys := by
  refine ⟨call_needed file safe ctx entered domain fn arg, ?_⟩
  rintro ⟨heads,inputs⟩
  exact exchange file.fragment (carrier_formed domain mono)
    (InstanceObservation.apply_same fn arg left right len leftArg rightArg num heads inputs)

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityObservation
