module

public import Mettapedia.GSLT.Compilation.Correctness.ConditionalExecution
public import Mettapedia.GSLT.Core.GSLTConstructions

/-!
# Scoped execution of an authored language

The choice of focus only decomposes an existing proof. The choice of
internal conversion controls which representatives a premise may see.
Both interpretations run the same declarations, including the same
recursive conditional equations. A path can finish at any equivalent
representative, even when it contains no contractions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ScopedContexts

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open PathsModulo (Library)
open ConditionalExecution (contraction conversion)

inductive Reading where
  | presentation
  | equational

variable (env : Engine.RelationEnv) (lang : LanguageDef.Source) (mode : Reading)

def policy : InternalBoundaryPolicy :=
  match mode with
  | .presentation => .presentation
  | .equational => declaredBoundaryPolicy env lang

/-- The declarations generate the equations. The observation selects
whether a rewrite is allowed to convert its internal requests. -/
abbrev atPolicy (reading : InternalBoundaryPolicy) : GSLT where
  Term := Pattern
  equations := equivalentSetoid env lang
  rewrites := StepModuloWith env lang reading
  rewrites_resp_left := by
    rintro a b t same ⟨redex, target, first, step, last⟩
    have e := (equivalentSetoid env lang).iseqv
    exact ⟨t, ⟨redex,target,e.trans (e.symm same) first,step,last⟩,e.refl _⟩
  rewrites_resp_right := by
    rintro a b c ⟨redex,target,first,step,last⟩ same
    exact ⟨redex,target,first,step,(equivalentSetoid env lang).iseqv.trans last same⟩

abbrev source := atPolicy env lang (policy env lang mode)

abbrev compile := ConditionalClosure.compile .schematic env lang

variable {n : Nat} (select : Nat → Bool)

/-- At the presentation boundary no internal change of representative
is allowed. The scoped calls and all their solutions are unchanged. -/
def fires (lib : Library n) (s : Pattern) (w : Witness) (t : Pattern) : Prop :=
  match mode with
  | .presentation =>
    Focused select (converted ⊥ lib.image) (modulo ⊥ lib.image) s w t
  | .equational => contraction lib select s w t

theorem fires_iff (s : Pattern) (w : Witness) (t : Pattern) :
    fires mode select (compile env lang) s w t ↔
      StepValid env lang s w t (policy env lang mode) := by
  cases mode with
  | presentation =>
    refine (modulo_iff_at env lang select .schematic ⊥ s t w).trans ?_
    exact ⟨stepValid_presentation_of_equational (fun _ _ => Iff.rfl) w,
      stepValid_equational_of_presentation ⊥ w⟩
  | equational => exact ConditionalExecution.contraction_iff env lang .schematic select s w t

def move (lib : Library n) (s t : Pattern) : Prop :=
  (∃ w, fires mode select lib s w t) ∨ conversion lib s t

theorem move_iff (s t : Pattern) :
    move mode select (compile env lang) s t ↔
      StepWith (policy env lang mode) env lang s t ∨ Equivalent env lang s t :=
  or_congr (exists_congr fun w => fires_iff env lang mode select s w t)
    (ConditionalExecution.conversion_iff env lang .schematic s t)

/-- A single source reduction accounts for one contraction. The same
rule occurrence, child replies and ordered list of premises are retained. -/
theorem step_iff (s t : Pattern) :
    (∃ a b w, conversion (compile env lang) s a ∧ fires mode select (compile env lang) a w b ∧
        conversion (compile env lang) b t) ↔ (source env lang mode).Step s t := by
  constructor
  · rintro ⟨a,b,w,pre,body,post⟩
    exact ⟨a,b,(ConditionalExecution.conversion_iff env lang .schematic _ _).mp pre,
      ⟨w,(fires_iff env lang mode select a w b).mp body⟩,
      (ConditionalExecution.conversion_iff env lang .schematic _ _).mp post⟩
  · rintro ⟨a,b,pre,⟨w,body⟩,post⟩
    exact ⟨a,b,w,(ConditionalExecution.conversion_iff env lang .schematic _ _).mpr pre,
      (fires_iff env lang mode select a w b).mpr body,
      (ConditionalExecution.conversion_iff env lang .schematic _ _).mpr post⟩

/-- Any explorer of exactly these two kinds of transitions sees the
same paths. Equality may occur between any two contractions. -/
theorem paths_iff_at (reading : InternalBoundaryPolicy) {R : Pattern → Pattern → Prop}
    (exactAt : ∀ s t, R s t ↔ StepWith reading env lang s t ∨ Equivalent env lang s t)
    (s t : Pattern) :
    Relation.ReflTransGen R s t ↔ (atPolicy env lang reading).closure.Step s t := by
  have E := (equivalentSetoid env lang).iseqv
  constructor
  · intro run
    induction run with
    | refl => exact ⟨_, .refl _, E.refl _⟩
    | tail _ edge ih =>
      obtain ⟨u,steps,same⟩ := ih
      rcases (exactAt _ _).mp edge with fire | eq
      · exact ⟨_, PathsModulo.snoc steps ⟨_,_,same,fire,E.refl _⟩, E.refl _⟩
      · exact ⟨u,steps,E.trans same eq⟩
  · rintro ⟨u,path,same⟩
    suffices Relation.ReflTransGen R s u from this.tail ((exactAt _ _).mpr (.inr same))
    clear same
    refine GSLT.MultiStep.rec (S := atPolicy env lang reading)
      (motive := fun a b _ => Relation.ReflTransGen R a b) (fun _ => .refl) ?_ path
    rintro _ _ _ ⟨a,b,pre,body,post⟩ _ ih
    exact .head ((exactAt _ _).mpr (.inr pre))
      (.head ((exactAt _ _).mpr (.inl body))
        (.head ((exactAt _ _).mpr (.inr post)) ih))

theorem paths_iff {R : Pattern → Pattern → Prop}
    (exactAt : ∀ s t, R s t ↔ StepWith (policy env lang mode) env lang s t ∨ Equivalent env lang s t)
    (s t : Pattern) :
    Relation.ReflTransGen R s t ↔ (source env lang mode).closure.Step s t :=
  paths_iff_at env lang (policy env lang mode) exactAt s t

theorem run_iff (s t : Pattern) :
    Relation.ReflTransGen (move mode select (compile env lang)) s t ↔
      (source env lang mode).closure.Step s t :=
  paths_iff env lang mode (move_iff env lang mode select) s t

theorem reachability (s t : Pattern) :
    Relation.ReflTransGen (move .presentation select (compile env lang)) s t ↔
      ∃ last, (source env lang .presentation).MultiStep s last ∧ Equivalent env lang last t :=
  run_iff env lang .presentation select s t

theorem reachability_modulo (s t : Pattern) :
    Relation.ReflTransGen (move .equational select (compile env lang)) s t ↔
      ∃ last, (source env lang .equational).MultiStep s last ∧ Equivalent env lang last t :=
  run_iff env lang .equational select s t

/-- Allowing conversions preserves each proof with its original
witness, even if a different set of positions was selected. -/
theorem lift_run {a s t} (b : Nat → Bool)
    (h : Relation.ReflTransGen (move .presentation a (compile env lang)) s t) :
    Relation.ReflTransGen (move .equational b (compile env lang)) s t := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih =>
    refine .tail ih ?_
    rcases edge with ⟨w,step⟩|equation
    · exact .inl ⟨w,(fires_iff env lang .equational b _ _ _).mpr
        (stepValid_equational_of_presentation _ w
          ((fires_iff env lang .presentation a _ _ _).mp step))⟩
    · exact .inr equation

#print axioms paths_iff_at
#print axioms fires_iff
#print axioms step_iff
#print axioms reachability
#print axioms reachability_modulo
#print axioms lift_run

end Mettapedia.GSLT.Compilation.Correctness.ScopedContexts
