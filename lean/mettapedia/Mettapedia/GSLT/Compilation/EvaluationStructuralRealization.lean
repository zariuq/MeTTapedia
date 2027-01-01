module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralOperandSteps
public import Mettapedia.GSLT.Compilation.EvaluationStructuralValueQueries

/-! # Realization of finite recursive-data evaluations with guest contractions

The induction follows the source derivation. A child may return a different
term or use a different number of guest rewrites from its siblings. The
physical rule for that stage fills exactly the declared port before the next
child is evaluated. Guest contractions (`p.code.strategy`, `ScopedContraction.step_iff`,
and `ModuleProgram.RefStep`) operate on `ReferenceStep.Fixed.Step`, since guest
rules need not be linear or unconditional; value-only runs preserve schematic
`ReferenceStep.Step` in `EvaluationStructuralValueRuns`.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EvaluationMachineLowering
open Administration (whole OperandView)
open BindingExecution (Object)
open Control.StructuralValues (Evaluates Job)
open LanguageDef.WellSorted

/-- Preservation for the guest's own reference rules. -/
def Preserves (p : Program) (env : Engine.RelationEnv) : Prop :=
  ∀ g ∈ p.language.terms, ∀ {xs v}, Object p.language g.category (.apply g.label xs) →
    Fixed.Step env p.language (.apply g.label xs) v → Object p.language g.category v

theorem preserves_from_guest {p : Program} {env : Engine.RelationEnv}
    {lib : ModuleProgram.Library} {src : LanguageDef.ModuleSource.Module} {names : List String}
    {policy : LanguageDef.ModuleSource.ApplicationPolicy}
    (guests : ∀ g ∈ p.language.terms, ∃ out : ModuleProgram.Output (.base g.category),
      ModuleProgram.compileAt lib src (.base g.category) names policy = .ok out ∧
      out.entry.language.eraseBinderMetadata = p.language ∧ out.entry.SortedRows env) : Preserves p env := by
  intro g member xs v well edge
  obtain ⟨guest,compiled,same,rows⟩ := guests g member
  rw [←same] at well edge ⊢
  exact LanguageDef.SortedRewriting.sortedStep_preserves ((ModuleProgram.referenceStep_iff_sorted compiled env rows []
    LanguageDef.SortedRewriting.nil_mem_collectionFreeContexts_empty well).mp edge)

inductive Point (p : Program) where
  | input (sort : String) (term : Pattern) (typed : Object p.language sort term)
  | operands (cursor : Cursor p)

def Point.job {p : Program} : Point p → Job Control.TermView.ofPattern
  | .input _ t _ => .eval t
  | .operands c => c.job

def Point.sort {p : Program} : Point p → String
  | .input s .. => s
  | .operands c => c.g.category

def Point.wire {p : Program} (n : Layout) (k : Pattern) : Point p → Pattern
  | .input s t _ => .apply (n.eval s) [t,k]
  | .operands c => c.wire n k

private theorem realize_from {p : Program} {n : Layout} {l : LanguageDef.Source} {guest target : Engine.RelationEnv}
    (ok : executionCheck p n l = true) (preserves : Preserves p guest) {job events v}
    (run : Evaluates (p.code.strategy p.language guest) job events v) :
    ∀ point : Point p, point.job = job → ∀ k,
      Object p.language point.sort v ∧ Relation.ReflTransGen (Fixed.Step target l) (point.wire n k)
        (.apply (n.ret point.sort) [v,k]) := by
  induction run with
  | @enter h xs w v _ ih =>
    rintro (⟨sort,t,typed⟩ | ⟨c⟩) eq k
    · obtain rfl := Job.eval.inj eq
      obtain ⟨c,pos,cat,step⟩ := enterCursor_reading (mode := .literal) ok target typed k
      obtain ⟨well,tail⟩ := ih (.operands c) pos k
      change Object p.language c.g.category v at well
      change Relation.ReflTransGen _ (c.wire n k) (.apply (n.ret c.g.category) [v,k]) at tail
      rw [cat] at well tail
      exact ⟨well,step.reachable.trans tail⟩
    · cases eq
  | @data h xs fs declared =>
    rintro (⟨sort,t,typed⟩ | ⟨c⟩) eq k
    · cases eq
    · obtain ⟨rfl,rfl,empty⟩ := Job.fields.inj eq
      have done_ : c.pending = [] := List.map_eq_nil_iff.mp empty
      refine ⟨c.typed,?_⟩
      cases fs with
      | nil =>
        change p.code.fields _ = some [] at declared
        simp only [Point.wire,Point.sort,Cursor.wire,Cursor.view,declared,↓reduceIte,whole,OperandView.render]
        exact .refl
      | cons i rest =>
        change p.code.fields _ = some (i :: rest) at declared
        have exit_ := (c.checked ok).2.2
        simp only [declared] at exit_
        have path : Relation.ReflTransGen (Fixed.Step target l) _ _ :=
          (exit_only_reading (mode := .literal) exit_ target c.args k).reachable
        simpa [Point.wire,Point.sort,Cursor.wire,Cursor.view,declared,done_,focus,whole,OperandView.render] using path
  | @rewrite h xs e t w v active fires _ ih =>
    rintro (⟨sort,x,typed⟩ | ⟨c⟩) eq k
    · cases eq
    · obtain ⟨rfl,rfl,empty⟩ := Job.fields.inj eq
      have done_ : c.pending = [] := List.map_eq_nil_iff.mp empty
      change p.code.fields _ = none at active
      have table := (c.checked ok).2.2
      simp only [active] at table
      have step : Fixed.Step guest p.language (.apply c.g.label (List.ofFn c.args)) t := ⟨e,fires⟩
      obtain ⟨well,tail⟩ := ih (.input c.g.category t (preserves c.g c.declared c.typed step)) rfl k
      have moved := (ScopedContraction.step_iff table target guest (List.ofFn c.args) k _).mpr ⟨t,step,rfl⟩
      exact ⟨well,.head (by simpa [Point.wire,Cursor.wire,Cursor.view,active,done_,focus,whole,OperandView.render] using moved) tail⟩
  | @operand h xs i rest t w u z v atSlot _ _ left right =>
    rintro (⟨sort,x,typed⟩ | ⟨c⟩) eq k
    · cases eq
    · obtain ⟨rfl,rfl,orders⟩ := Job.fields.inj eq
      cases todo : c.pending with
      | nil => simp [portIndices,todo] at orders
      | cons port later =>
        obtain ⟨rfl,rfl⟩ := (by simpa [portIndices,todo] using orders :
          port.index.val = i ∧ portIndices later = rest)
        have get : (List.ofFn c.args)[port.index.val]? = some (c.args port.index) := by
          rw [List.getElem?_eq_getElem (by simp)]; simp
        obtain rfl := Option.some.inj (atSlot.symm.trans get)
        have fit := (c.replaceTyped (port := port) (todo ▸ List.mem_cons_self)).1
        obtain ⟨well,childPath⟩ := left (.input port.sort (c.args port.index) fit) rfl (c.suspend n port k)
        obtain ⟨d,pos,cat,advance⟩ := c.advance_reading (mode := .literal) ok target todo well k
        obtain ⟨final,tail⟩ := right (.operands d) pos k
        change Object p.language d.g.category _ at final
        change Relation.ReflTransGen _ (d.wire n k) (.apply (n.ret d.g.category) [v,k]) at tail
        rw [cat] at final tail
        refine ⟨final,?_⟩
        change Relation.ReflTransGen _ (c.wire n k) _
        rw [c.focused todo n k]
        exact childPath.trans (advance.reachable.trans tail)

theorem evaluation_returns {p : Program} {n : Layout} {l : LanguageDef.Source} {guest target : Engine.RelationEnv}
    (ok : executionCheck p n l = true) (preserves : Preserves p guest) {sort t w v}
    (typed : Object p.language sort t) (run : Evaluates (p.code.strategy p.language guest) (.eval t) w v) (outer : Pattern) :
    Object p.language sort v ∧ Relation.ReflTransGen (Fixed.Step target l)
      (.apply (n.eval sort) [t,outer]) (.apply (n.ret sort) [v,outer]) :=
  realize_from ok preserves run (.input sort t typed) rfl outer

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
