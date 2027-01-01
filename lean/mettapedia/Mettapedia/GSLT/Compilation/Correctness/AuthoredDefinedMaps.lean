module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredExpansion

/-!
# Changing the representatives of an interpretation by definitions

A total selection of applicable equations gives an action on all
patterns. This can change the expression for an operation without
changing the occurrence of a reduction. Its outer conversions may now
need larger finite strata. The selected position, openings and proof
tree inside the step are unchanged.

Composition agrees with the underlying symbol map modulo the actual
target equations. No uniqueness of representatives is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages

open scoped _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax
open ReferenceStep (Equivalent equivalentSetoid)
open IndexedOperational (OperationalTranslation)
open Structural (Event)

namespace Expansion

variable (env : Engine.RelationEnv) (l : LanguageDef.Source) (plan : Plan)

/-- A successful choice is required only when an operation is requested
at the offered address. -/
def Available :=
  ∀ path d op args u, plan path d op args = some u →
    (read env l u d (.apply op args)).isSome

mutual
theorem total (ready : Available env l plan) (path : List Nat) (d : Nat) :
    ∀ x, (expand env l plan path d x).isSome
  | .fvar _ | .bvar _ => rfl
  | .lambda _ t | .multiLambda _ _ t => by
    rw [expand,Option.isSome_map]
    exact total ready _ _ t
  | .subst t u => by
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (total ready (path ++ [0]) (d+1) t)
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (total ready (path ++ [1]) d u)
    simp only [expand,hv,hw,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.isSome_some]
  | .collection _ xs _ => by
    rw [expand,Option.isSome_map]
    exact allFields ready _ _ _ xs
  | .apply op xs => by
    obtain ⟨fields,yes⟩ := Option.isSome_iff_exists.mp (allFields ready path d 0 xs)
    simp only [expand,yes,Option.bind_eq_bind,Option.bind_some]
    cases chosen : plan path d op fields with
    | none => rfl
    | some u => exact ready _ _ _ _ _ chosen
termination_by structural x => x

theorem allFields (ready : Available env l plan) (path : List Nat) (d i : Nat) :
    ∀ xs, (children env l plan path d i xs).isSome
  | [] => rfl
  | x :: xs => by
    obtain ⟨y,h⟩ := Option.isSome_iff_exists.mp (total ready (path ++ [i]) d x)
    obtain ⟨ys,more⟩ := Option.isSome_iff_exists.mp (allFields ready path d (i+1) xs)
    simp only [children,h,more,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.isSome_some]
termination_by structural xs => xs
end

end Expansion

structure DefinedMap (A B : Stage) where
  base : A ⟶ B
  plan : Expansion.Plan
  available : Expansion.Available B.provider B.definition plan

namespace DefinedMap

variable {A B C : Stage} (f : DefinedMap A B) (g : DefinedMap B C)

def render (x : Pattern) : Pattern :=
  (Expansion.expand B.provider B.definition f.plan [] x.looseBVarRange (f.base.term x)).get
    (Expansion.total _ _ _ f.available _ _ _)

theorem agreement (x : Pattern) : B.source.Equiv (f.base.term x) (f.render x) :=
  Expansion.equivalent _ _ _ _ _ _ (Option.some_get _).symm

theorem comp_agreement (x : Pattern) :
    C.source.Equiv ((f.base ≫ g.base).term x) (g.render (f.render x)) := by
  rw [show (f.base ≫ g.base).term x = _ from f.base.term_comp g.base x]
  exact C.source.equations.iseqv.trans
    (g.base.sourceAction.mapEquiv (f.agreement x)) (g.agreement _)

theorem converts {x y : Pattern} (h : A.source.Equiv x y) :
    B.source.Equiv (f.render x) (f.render y) :=
  let e := B.source.equations.iseqv
  e.trans (e.symm (f.agreement x)) (e.trans (f.base.sourceAction.mapEquiv h) (f.agreement y))

def action : OperationalTranslation A.source B.source where
  mapTerm := f.render
  mapEquiv := f.converts
  mapStep := by
    intro x y h
    obtain ⟨a,p,q,before,atPlace,after⟩ := f.base.sourceAction.mapStep h
    let eq := B.source.equations.iseqv
    exact ⟨a,p,q,eq.trans (eq.symm (f.agreement x)) before,atPlace,eq.trans after (f.agreement y)⟩

def emitted : OperationalTranslation A.execution B.execution where
  mapTerm := f.render
  mapEquiv := fun h => (B.converts _ _).mpr (f.converts ((A.converts _ _).mp h))
  mapStep := fun h => (B.fires_iff _ _).mpr (f.action.mapStep ((A.fires_iff _ _).mp h))

/-- Change just the outer representatives and the levels establishing
their conversions. In particular there is no reselection of a rule. -/
def occurrence (e : Event) (i j : Nat) : Event :=
  { e.act f.base with start := f.render e.start, finish := f.render e.finish, enter := i, leave := j }

theorem carries {e : Event} (h : Event.source A e) :
    ∃ i j, Event.program B (f.occurrence e i j) := by
  obtain ⟨p,atPlace,q⟩ := Event.carrySource f.base e h
  let eq := B.source.equations.iseqv
  have before : B.source.Equiv (f.render e.start) (e.act f.base).before :=
    eq.trans (eq.symm (f.agreement _)) ⟨e.enter,p⟩
  have after : B.source.Equiv (e.act f.base).after (f.render e.finish) :=
    eq.trans ⟨e.leave,q⟩ (f.agreement _)
  obtain ⟨i,pre⟩ := before
  obtain ⟨j,post⟩ := after
  exact ⟨i,j,(Event.check_iff _ _).mpr ⟨pre,atPlace,post⟩⟩

#print axioms comp_agreement
#print axioms emitted
#print axioms carries

end DefinedMap
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
