module

public import Mettapedia.GSLT.Core.OperationalComparison
public import Mettapedia.GSLT.Compilation.Correctness.JointCompilation
public import Mettapedia.GSLT.Core.OperationalColimitGraphs

/-!
# Finite observations of a language with recursive inference

The same finite supply of witnessed replies supports an entire positive
observation. In particular, a path modulo equations may end in a change
of representative even if there were no contractions at all.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open IndexedOperational IndexedOperational.OperationalColimits

namespace ConversionReads.Supply

variable (S : Supply)

abbrev theory : GSLT where
  Term := Pattern
  equations := S.equality
  rewrites := S.step
  rewrites_resp_left := by
    intro x y z eq step
    obtain ⟨a,b,w,pre,fire,post⟩ := S.step_iff.mp step
    have e := S.equality.iseqv
    exact ⟨z,S.step_iff.mpr ⟨a,b,w,e.trans (e.symm eq) pre,fire,post⟩,e.refl z⟩
  rewrites_resp_right := by
    intro x y z step eq
    obtain ⟨a,b,w,pre,fire,post⟩ := S.step_iff.mp step
    exact S.step_iff.mpr ⟨a,b,w,pre,fire,S.equality.iseqv.trans post eq⟩

namespace Batch

variable {S}

def inclusion (f : S.Batch) : OperationalTranslation f.stage.source S.theory where
  mapTerm := id
  mapEquiv h := ⟨f,h⟩
  mapStep h := ⟨f,h⟩

def passage {f g : S.Batch} (h : f.rows ⊆ g.rows) :
    OperationalTranslation f.stage.source g.stage.source where
  mapTerm := id
  mapEquiv := fun m => mono h _ _ m
  mapStep := S.step_mono h

theorem carry {f g : S.Batch} {x y : Pattern} {q : Test} (h : f.rows ⊆ g.rows)
    (read : q.holds f.stage.source x y) : q.holds g.stage.source x y :=
  Test.carry (passage h) _ read

end Batch

theorem reach {x y : Pattern} :
    (∃ f : S.Batch, f.stage.source.MultiStep x y) ↔ S.theory.MultiStep x y := by
  constructor
  · rintro ⟨f,h⟩
    exact Test.carry f.inclusion .reach h
  · intro run
    refine GSLT.MultiStep.rec (S := S.theory)
      (motive := fun a b _ => ∃ f : S.Batch, f.stage.source.MultiStep a b)
      (fun x => ⟨.empty S,GSLT.MultiStep.refl (S := (Batch.empty S).stage.source) x⟩) ?_ run
    rintro a b c ⟨f,first⟩ _ ⟨g,tail⟩
    exact ⟨f.join g,.step (S.step_mono (f := f) (g := f.join g)
      (fun _ m => List.mem_append_left _ m) first)
      (Batch.carry (f := g) (g := f.join g) (q := .reach) (x := b) (y := c)
        (fun _ m => List.mem_append_right _ m) tail)⟩

theorem finite (q : Test) (x y : Pattern) :
    (∃ f : S.Batch, q.holds f.stage.source x y) ↔ q.holds S.theory x y := by
  constructor
  · rintro ⟨f,h⟩
    exact Test.carry f.inclusion q h
  · intro seen
    cases q with
    | same => exact ⟨.empty S,seen⟩
    | equivalent => exact seen
    | contraction => exact seen
    | reach => exact S.reach.mpr seen
    | modulo =>
      obtain ⟨z,path,eq⟩ := seen
      obtain ⟨f,run⟩ := S.reach.mpr path
      obtain ⟨g,post⟩ := eq
      exact ⟨f.join g,z,Batch.carry (f := f) (g := f.join g) (q := .reach) (x := x) (y := z)
        (fun _ m => List.mem_append_left _ m) run,f.right g _ _ post⟩

end ConversionReads.Supply

namespace JointDerivation

open ModuleGrammar ModuleGrammar.Notation
open AuthoredCompilation
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open _root_.CategoryTheory

variable {Context Judgment Instance Label : Type}
variable {G : System Context Judgment Instance Label} {γ : Context}

abbrev System.source (G : System Context Judgment Instance Label) (γ : Context) :=
  (G.supply G.established γ).theory

/-- An actual source interpretation selected by the parser, including
the declaration table already available in the given context. -/
structure Reading (G : System Context Judgment Instance Label) (γ : Context) where
  text : String
  files : Files String
  pick : ApplicationPolicy
  translation : Translation
  issued : Issued (G.ambient γ) text files pick translation
  language : translation.entry.language = G.language γ

namespace Reading

variable (R : Reading G γ)

def converts (x y : Pattern) :=
  ∃ rs : List (Reply G γ), ConditionalExecution.conversion (Reply.supply R.translation.entry.language R.translation.program rs) x y

def fires (select : Nat → Bool) (x y : Pattern) :=
  ∃ rs : List (Reply G γ), ConditionalExecution.step (Reply.supply R.translation.entry.language R.translation.program rs) select x y

theorem converts_iff (x y : Pattern) : R.converts x y ↔ (G.source γ).Equiv x y :=
  (Reply.equality R.issued R.language x y).trans (G.valid_at _)

theorem fires_iff (select : Nat → Bool) (x y : Pattern) :
    R.fires select x y ↔ (G.source γ).Step x y :=
  (Reply.step R.issued R.language select x y).trans (G.valid_at _)

variable (select : Nat → Bool)

def presentation : OperationalComparison (G.source γ) where
  conversion := R.converts
  reduction := R.fires select
  converts := R.converts_iff
  steps := R.fires_iff select

def execution : GSLT := (R.presentation select).target

def comparison : (⟨G.source γ⟩ : OperationalTheory) ≅ ⟨R.execution select⟩ :=
  (R.presentation select).iso

theorem observes (q : Test) (x y : Pattern) :
    q.holds (R.execution select) x y ↔ q.holds (G.source γ) x y :=
  ⟨Test.carry (R.comparison select).inv q,Test.carry (R.comparison select).hom q⟩

end Reading
end JointDerivation
end Mettapedia.GSLT.Compilation.Correctness
