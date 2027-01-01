module

public import Mettapedia.OSLF.Framework.ObserverInvolutionQuotient
public import Mettapedia.OSLF.MeTTaIL.LinearEquations

/-!
# The involution as a declared equation

With one ordinary equation and no derived collection laws, the fixed-point
equality of the MeTTaIL presentation is exactly equality of the normal
forms constructed here. This is a statement about equations. It puts no
restriction on directed rules and grants no finiteness of arbitrary
directed dynamics.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Unary

open Mettapedia.OSLF.MeTTaIL
open Syntax DerivedContexts

variable {f c : String} {p q t : Pattern} {xs ys : List Pattern}

namespace Declaration

open Engine Match MatchSpec ContextualStep ReferenceStep
open Mettapedia.GSLT.LanguageDef.EquationSemantics
  (EquationInstanceAt EquationInstance EquationEquiv EquationGenerator
   DerivedInstance readsRaw readsRaw_of_none no_derivedInstance_of_no_derived_laws)

variable {source : LanguageDef.Source} {env : RelationEnv} {sort : String}

def law (f sort : String) : Equation where
  name := "cancel"
  typeContext := [("x",.base sort)]
  premises := []
  left := wrap f (wrap f (.fvar "x"))
  right := .fvar "x"

structure Isolated (source : LanguageDef.Source) (f sort : String) : Prop where
  single : source.equations = [law f sort]
  bags : source.usesCollection .hashBag = false
  sets : source.usesCollection .hashSet = false
  algebras : source.hasAlgebraDeclarations = false

namespace Isolated

theorem member (s : Isolated source f sort) : law f sort ∈ source.equations := by
  rw [s.single]; exact .head _

theorem only (s : Isolated source f sort) {e : Equation} (m : e ∈ source.equations) :
    e = law f sort := by rw [s.single,List.mem_singleton] at m; exact m

theorem aligned (s : Isolated source f sort) : EquationsAligned source := by
  intro e m
  rw [s.only m]
  rfl

theorem linear (s : Isolated source f sort) : LinearEquations source := by
  intro e m
  rw [s.only m]
  refine ⟨rfl,fun d => ?_⟩
  cases d <;> exact ⟨rfl, List.nodup_singleton _⟩

theorem plain (s : Isolated source f sort) : UnconditionalEquations source :=
  fun _ m => (s.linear _ m).1

theorem equation (s : Isolated source f sort) (p : Pattern) :
    EquationInstance (engineBasePremises env) source (wrap f (wrap f p)) p := by
  refine ⟨0,EquationInstanceAt.forward (equation := law f sort)
    (initialBindings := [("x",p)]) (finalBindings := [("x",p)]) s.member
    (GSLT.LanguageDef.EquationSemantics.readsRaw_of_none rfl) ?_ (PremisesAt.nil _) ?_ rfl⟩
  · rw [matchPattern_iff_matchRel]
    exact .apply (.cons (.apply (.cons .fvar .nil rfl) rfl) .nil rfl) rfl
  · simp [law,applyBindings]

theorem matched {bs : Bindings}
    (h : bs ∈ matchPattern (wrap f (wrap f (.fvar "x"))) p) :
    ∃ t, p = wrap f (wrap f t) ∧ bs = [("x",t)] := by
  cases matchPattern_iff_matchRel.mp h with
  | apply m =>
    cases m with
    | cons shell last outer =>
      cases last
      cases shell with
      | apply args =>
        cases args with
        | cons field rest inner =>
          cases rest
          cases field
          cases inner
          cases outer
          exact ⟨_,rfl,rfl⟩

theorem generator (s : Isolated source f sort)
    (h : EquationGenerator (engineBasePremises env) source p q) : normal f p = normal f q := by
  rcases h with ⟨fuel,instance_⟩|derived
  · cases instance_ with
    | forward m _ hit premises out _ =>
      obtain rfl := s.only m
      cases premises
      obtain ⟨x,rfl,rfl⟩ := matched hit
      simp only [law,applyBindings] at out
      subst q
      exact normal_twice _ _
    | reverse m _ hit premises out _ =>
      obtain rfl := s.only m
      cases premises
      simp [law,matchPattern] at hit
      obtain rfl := hit
      simp [law,wrap,applyBindings] at out
      subst q
      exact (normal_twice _ _).symm
    | moving m fail | declared m fail =>
      obtain rfl := s.only m
      cases fail
  · exact (no_derivedInstance_of_no_derived_laws s.bags s.sets s.algebras _ _ derived).elim

theorem reference_iff (s : Isolated source f sort) :
    Equivalent env source p q ↔ normal f p = normal f q := by
  rw [s.linear.iff_onePass,← equivalent_iff_unconditional s.plain s.aligned]
  constructor
  · intro h
    induction h with
    | rel _ _ step =>
      cases step with
      | inContext ctx g => exact normal_fill ctx (s.generator g)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  · intro eq
    have chain := Unary.equivalent_iff.mpr eq
    clear eq
    change Relation.EqvGen (Unary.Step f) _ _ at chain
    induction chain with
    | rel _ _ step =>
      cases step with
      | cancel ctx t => exact .rel _ _ (.inContext ctx (.inl (s.equation t)))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

end Isolated

end Declaration

end Mettapedia.OSLF.Framework.ObserverExtension.Unary

