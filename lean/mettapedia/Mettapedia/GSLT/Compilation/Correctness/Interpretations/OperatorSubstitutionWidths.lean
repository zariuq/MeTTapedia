module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionObjects

/-!
# Width-specific images

A grouped field selects a declaration by its actual width and its
position in the argument vector. Source and target must select the
same displayed widths. Empty groups still participate in that choice.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.Control.OperatorTemplates (Rule build)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ContextSubstitution (lift substitute substituteList_eq_map)
open TelescopeAbstraction (BetaSteps)
open DependentJudgments

open FamilyReading.Receiving (Hop)
open IndCompiler.Contextual
open ConstantExpansion (Bodies expand expandCtx)
open Pattern (literalHead)
open SourceOperands (value values freeText nominal scalar)
open LanguageDef.ModuleSource.SortReadback (bind_ok)
open Mettapedia.GSLT.FamilyInterpretation (hopApplication hopObjectAt hopSortName)
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open FormationSensitive (ContextFormation Judgment)

variable {A B : Program} {h : Hop} {images : Bodies Tower.Head}
  {d f : ConstructorNames.Interpretation} {n : Nat} {raw : String}
  {names : Binders} {a b : Atom} {p q : Pattern} {v u : Term n}
  {xs ys : List Atom} {fields : List (SourceOperands.Member n)}

def widths (fields : List (SourceOperands.Member n)) : Blocks.Shape :=
  fields.map fun x => Blocks.width x.1

def openedFields (fields : List (SourceOperands.Member n)) : List Pattern :=
  ((widths fields).zip (fields.map Prod.fst)).map Blocks.openEmpty

theorem atWidth {T : Motion.Theory} {shape : Blocks.Shape}
    (seen : values T n names xs = .ok fields)
    (sizes : widths fields = shape) (varied : shape.any Option.isSome)
    (found : ConstructorNames.lookup T.entry.view .operation
      (Blocks.code (literalHead raw) shape) = some d) :
    value T n names (.expression (.grounded (.string raw) :: xs)) = .ok (p,v) ↔
      p = .apply (Blocks.code (literalHead raw) shape) (openedFields fields) ∧
      readHead T.entry (Blocks.code (literalHead raw) shape) (fields.map Prod.snd) = some v := by
  have declared : constructor T.entry (Blocks.code (literalHead raw) shape) = some d :=
    by simp [constructor,found]
  rw [value,seen]
  unfold openedFields widths at *
  simp only [bind,pure,Except.bind,Except.pure,sizes,varied,declared,
    Option.isSome_some,ite_true]
  cases readHead T.entry (Blocks.code (literalHead raw) shape) (fields.map Prod.snd) with
  | none =>
    constructor
    · intro bad; contradiction
    · rintro ⟨_,bad⟩; contradiction
  | some t =>
    constructor
    · intro ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,eq⟩
      cases eq; rfl

/-- The receiving code is chosen by the transported operand vector,
not by an independently supplied label. -/
theorem width_image {shape : Blocks.Shape}
    (table : registry A.root.entry B.root.entry h = some images)
    (unchanged : h.ops.lookup raw = none)
    (fixed : ∀ a ∈ xs, FixedWidth h a)
    (inside : ∀ a ∈ xs, Object A B h a)
    (seen : values A.root n names xs = .ok fields)
    (sizes : widths fields = shape) (varied : shape.any Option.isSome)
    (source : ConstructorNames.lookup A.root.entry.view .operation
      (Blocks.code (literalHead raw) shape) = some d)
    (target : ConstructorNames.lookup B.root.entry.view .operation
      (Blocks.code (literalHead raw) shape) = some f)
    (outer : value A.root n names (.expression (.grounded (.string raw) :: xs)) = .ok (p,v)) :
    ∃ ys ts t, hopObjectAt h names (.expression (.grounded (.string raw) :: xs)) =
        .ok (.expression (.grounded (.string raw) :: ys)) ∧
      values B.root n names ys = .ok ts ∧ widths ts = shape ∧
      value B.root n names (.expression (.grounded (.string raw) :: ys)) =
        .ok (.apply (Blocks.code (literalHead raw) shape) (openedFields ts),t) ∧
      BetaSteps (expand images v) t := by
  obtain ⟨ys,ts,mapped,read,steps,_,same⟩ :=
    transportFields (fun a mem => (inside a mem).transported table) seen
  have equal : widths ts = shape := (same fixed).symm.trans sizes
  have left : constructor A.root.entry (Blocks.code (literalHead raw) shape) = some d :=
    by simp [constructor,source]
  have right : constructor B.root.entry (Blocks.code (literalHead raw) shape) = some f :=
    by simp [constructor,target]
  obtain ⟨_,call⟩ := (atWidth seen sizes varied source).mp outer
  obtain ⟨σ,ordered,rfl⟩ := (readHead_iff left _ _).mp call
  rw [ordered,forward_expanded] at steps
  obtain ⟨t,reduces,path⟩ := forwardHead_read (registry_block table source target) right steps
  refine ⟨ys,ts,t,?_,read,equal,(atWidth read equal varied target).mpr ⟨rfl,reduces⟩,path⟩
  rw [hopObjectAt,mapped]
  simp only [bind,Except.bind,hopApplication,unchanged]
  rfl

#print axioms atWidth
#print axioms width_image

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
