module

public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceAdmission
public import Mettapedia.GSLT.LanguageDef.IndexedOperationPrograms

/-!
# Registered recursors inside indexed applications

A library entry can be extended with further operations, equations and
context rules. Locate each component by its full family interfaces,
operation declarations and ordered clauses. The physical firing theorem
is for the component in the registered dependent model. The enclosing
application retains its own declarations and additional rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions
open IndexedOperations.Corpus (Backend registered)
open IndexedInductive.OperationSource (DirectModule)
open DependentSignatures (Schema InstanceAt)
open DependentSignatures.StructuralTreeFolds (wire)

structure Segment {α : Type} (part whole : List α) where
  offset : Nat
  fits : offset + part.length ≤ whole.length
  same : (whole.drop offset).take part.length = part

namespace Segment

variable {α : Type} {part whole : List α}

def position (s : Segment part whole) (i : Fin part.length) : Fin whole.length :=
  ⟨s.offset + i.val, (Nat.add_lt_add_left i.isLt _).trans_le s.fits⟩

theorem distinct (s : Segment part whole) : Function.Injective s.position := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem read (s : Segment part whole) (i : Fin part.length) :
    whole.get (s.position i) = part.get i := by
  have seen := congrArg (fun xs => xs[i.val]?) s.same
  simp only [List.getElem?_take, i.isLt, ↓reduceIte, List.getElem?_drop,
    List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem ((Nat.add_lt_add_left i.isLt _).trans_le s.fits)] at seen
  exact Option.some.inj seen

variable [DecidableEq α]

def valid (part whole : List α) (j : Nat) : Bool :=
  decide (j + part.length ≤ whole.length ∧ (whole.drop j).take part.length = part)

theorem valid_iff {i : Nat} :
    valid part whole i ↔ i + part.length ≤ whole.length ∧
      (whole.drop i).take part.length = part := by simp [valid]

def locate (part whole : List α) : Option (Segment part whole) :=
  match found : (List.range (whole.length+1)).find? (valid part whole) with
  | none => none
  | some i =>
    let ok := valid_iff.mp (List.find?_some found)
    some ⟨i,ok.1,ok.2⟩

theorem locate_iff : (locate part whole).isSome ↔ Nonempty (Segment part whole) := by
  unfold locate
  split
  · rename_i absent
    refine ⟨by simp, fun ⟨s⟩ => ?_⟩
    have inside : s.offset < whole.length+1 := Nat.lt_succ_of_le
      (Nat.le_trans (Nat.le_add_right _ _) s.fits)
    exact False.elim (List.find?_eq_none.mp absent _ (List.mem_range.mpr inside)
      (valid_iff.mpr (And.intro s.fits s.same)))
  · rename_i i found
    have ok := valid_iff.mp (List.find?_some found)
    exact ⟨fun _ => ⟨⟨i,ok.1,ok.2⟩⟩,fun _ => rfl⟩

end Segment

structure Component (p : Program) (b : Backend) where
  families : Segment (DependentFormation.interfaces b.core.families) p.entry.value.operations
  operations : Segment b.annotated.operationRows p.entry.value.operations
  steps : Segment b.core.rules p.entry.language.rewrites

def link (p : Program) (b : Backend) : Option (Component p b) := do
  let families ← Segment.locate (DependentFormation.interfaces b.core.families)
    p.entry.value.operations
  let ops ← Segment.locate b.annotated.operationRows p.entry.value.operations
  return ⟨families,ops,← Segment.locate b.core.rules p.entry.language.rewrites⟩

theorem link_iff (p : Program) (b : Backend) :
    (link p b).isSome ↔ Nonempty (Component p b) := by
  constructor
  · intro h
    exact ⟨(link p b).get h⟩
  · rintro ⟨⟨fs,ops,rs⟩⟩
    obtain ⟨_,hf⟩ := Option.isSome_iff_exists.mp (Segment.locate_iff.mpr ⟨fs⟩)
    obtain ⟨_,ho⟩ := Option.isSome_iff_exists.mp (Segment.locate_iff.mpr ⟨ops⟩)
    obtain ⟨_,hr⟩ := Option.isSome_iff_exists.mp (Segment.locate_iff.mpr ⟨rs⟩)
    simp [link,hf,ho,hr]

namespace Component

variable {p : Program} {b : Backend} (c : Component p b)

private theorem reattach (d : DirectModule)
    (xs : List ContextualOperationDeclarations.Operation) :
    IndexedOperations.attach d (IndexedOperations.attach d xs).operationRows =
        IndexedOperations.attach d xs := by
  simp [IndexedOperations.attach,ModuleSource.Module.operationRows,
    ModuleSource.Expr.operationRows,ModuleSource.Expr.argumentOperations,ModuleSource.Block.operationRows]

def source : ModuleSource.Module :=
  let steps := (p.entry.language.rewrites.drop c.steps.offset).take b.core.rules.length
  let ops := (p.entry.value.operations.drop c.operations.offset).take b.annotated.operationRows.length
  IndexedOperations.attach {b.core with rules := steps} ops

/-- Reconstruct the registered input from the selected clauses and
interfaces. A registration checks the implementation at this input. -/
theorem licensed :
    (p.entry.value.operations.drop c.families.offset).take
      (DependentFormation.interfaces b.core.families).length =
        DependentFormation.interfaces b.core.families ∧ registered c.source = some b := by
  refine ⟨c.families.same,?_⟩
  simp only [source,c.steps.same,c.operations.same]
  change registered (IndexedOperations.attach b.core b.annotated.operationRows) = some b
  have same : IndexedOperations.attach b.core b.annotated.operationRows = b.annotated := by
    cases b <;> apply reattach
  rw [same]
  cases b with
  | append => exact IndexedOperations.Corpus.registered_append
  | searchTree => exact IndexedOperations.Corpus.registered_search
  | vectorTree => exact IndexedOperations.Corpus.registered_vector

theorem rows (b : Backend) : b.inventory.length = b.core.rules.length := by
  cases b <;> decide +kernel

theorem qualified (b : Backend) :
    ∀ row ∈ b.inventory, Schema.Qualified row b.theory := by
  cases b with
  | append => exact DependentSignatures.CorpusSteps.Append.inventory_qualified
  | searchTree => exact DependentSignatures.StructuralFoldCases.SearchTree.both_qualified
  | vectorTree => exact DependentSignatures.StructuralFoldCases.VectorTree.both_qualified

def ordinal (i : Fin b.inventory.length) : Fin p.rewrites.length :=
  (c.steps.position (i.cast (rows b))).cast p.counts.1.symm

theorem ordinal_distinct : Function.Injective c.ordinal := by
  intro i j same
  have eq : c.steps.offset + i.val = c.steps.offset + j.val :=
    congrArg (fun x : Fin p.rewrites.length => x.val) same
  exact Fin.ext (Nat.add_left_cancel eq)

theorem written (i : Fin b.inventory.length) :
    (p.rewrites.get (c.ordinal i)).written = b.core.rules.get (i.cast (rows b)) :=
  (p.rewrite_at _).trans (c.steps.read _)

variable {n : Nat} (Γ : Tower.Ctx n) (a x y : Expr n)

/-- An occurrence in the larger theory and a typed substitution into
its registered schema, with arbitrary convertible display. -/
def At (j : Fin p.rewrites.length) : Prop :=
  ∃ (i : Fin b.inventory.length), c.ordinal i = j ∧
    (p.rewrites.get j).written = b.core.rules.get (i.cast (rows b)) ∧
    ∃ σ : Sub Tower.Head (b.inventory.get i).arity n,
      FormationSensitive.CtxMor b.theory (b.inventory.get i).telescope Γ σ ∧
      x = subst σ (b.inventory.get i).left ∧ y = subst σ (b.inventory.get i).right ∧
      Conv b.theory.headEq (subst σ (b.inventory.get i).leftType) a b.theory.computation

theorem instance_iff :
    (∃ j, c.At Γ a x y j) ↔ InstanceAt b.theory {s | s ∈ b.inventory} Γ a x y := by
  constructor
  · rintro ⟨_,i,_,_,args⟩
    exact ⟨_,List.get_mem b.inventory i,args⟩
  · rintro ⟨s,mem,args⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact ⟨c.ordinal i,i,rfl,c.written i,args⟩

theorem fires_iff (formed : FormationSensitive.ContextFormation b.theory Γ) :
    (∃ j, c.At Γ a x y j) ↔ ∃ k, DependentSignatures.FramedTransform.Fires (b.atContext Γ k)
      ((wire n).store (a,x)) ((wire n).store (a,y)) :=
  (c.instance_iff Γ a x y).trans (b.fires_iff Γ formed a x y)

theorem endpoints (formed : DependentSignatures.Formed b.theory Γ a)
    {j : Fin p.rewrites.length} (use : c.At Γ a x y j) :
    FormationSensitive.Judgment b.theory Γ x a ∧ FormationSensitive.Judgment b.theory Γ y a :=
  DependentSignatures.instance_endpoints (qualified b) formed ((c.instance_iff Γ a x y).mp ⟨j,use⟩)

end Component

#print axioms link_iff
#print axioms Component.licensed
#print axioms Component.ordinal_distinct
#print axioms Component.fires_iff
#print axioms Component.endpoints

end Mettapedia.GSLT.Compilation.Correctness.IndexedSource
