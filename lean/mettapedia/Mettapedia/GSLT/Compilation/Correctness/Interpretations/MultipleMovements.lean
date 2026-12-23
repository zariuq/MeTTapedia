module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.MovingHoles
public import Mettapedia.GSLT.Compilation.Correctness.DependentConstructorEquality

/-!
# Moving several copies inside one operation

Every intermediate application must be well typed. Replace one
field at a time, keeping its identity in the declared argument list.
The unchanged telescope witnesses that all other field types and the
result type are preserved at each intermediate application.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Endpoint AtPoint Query observe)
open Program (Alternatives SameFibre Stationary Segment Parts Level)

open Program (Sequence)
variable {P : Program} {x y X Y Z : P.State} {active : Bool} {n : Nat}

private theorem append_steps (left : Sequence P.LocalEdge X Y) (right : Sequence P.LocalEdge Y Z)
    (first : Level X Y) (last : Level Y Z) : Sequence P.LocalEdge X Z := by
  induction left with
  | one e => exact .more e first right (first.trans last).compatible
  | more e typed _ _ ih =>
    exact .more e typed (ih right (typed.symm.trans first) last) (first.trans last).compatible

/-- Two uses of the same path can change different occurrences. In
particular, moving two copies need not constitute a single step. -/
theorem Passage.add (h : Region P) (first : Level X Y) (last : Level Y Z)
    (one : Passage active x y X Y) (two : Passage active x y Y Z) : Passage active x y X Z := by
  refine ⟨fun quiet => (one.quiet quiet).trans h.retypes (two.quiet quiet),?_⟩
  intro on path
  have a := one.move on path
  have b := two.move on path
  rcases a with run | still
  · rcases b with next | stop
    · exact .inl (append_steps run next first last)
    · exact Segment.surround h.retypes (.inl run) (.refl _) (stop.equation last)
  · exact b.surround h.retypes (still.equation first) (.refl _)

namespace Column

variable {Γ : Context n} {hs : List (Call P.root.judgments n)}
    {op : ConstructorNames.Interpretation} {a b : Assignment op.before.arity n}
    {t : Term n}

abbrev atOperation (P : Program) (Γ : Context n) (hs : List (Call P.root.judgments n))
    (op : ConstructorNames.Interpretation) (t : Term n) (a : Assignment op.before.arity n) :=
  AtPoint P.root ⟨n,Γ,hs,⟨t,ConstructorNames.apply op a⟩⟩

/-- A changed argument has a licensed address and a movement of its
own. Unchanged arguments need no permission. -/
def Copies (active : Bool) (x y : P.State) (Γ : Context n) (hs : List (Call P.root.judgments n))
    (op : ConstructorNames.Interpretation) (a b : Assignment op.before.arity n) :=
  ∀ j, a j ≠ b j → Independent op j ∧
    ∃ w, (⟨op,j,w⟩ : Column) ∈ available P active ∧ ∃ X Y,
      View w Γ hs ⟨subst a (op.before.arguments.lookup j),a j⟩
        ⟨subst b (op.before.arguments.lookup j),b j⟩ X Y ∧ Passage active x y X Y

theorem Copies.types (moves : Copies active x y Γ hs op a b) (j : Fin op.before.arity) :
    subst a (op.before.arguments.lookup j) = subst b (op.before.arguments.lookup j) := by
  refine (subst_eq_iff_agree_freeVariables _ _ _).mpr fun i mem => ?_
  by_contra changed
  exact (moves i changed).1.2 j mem

theorem Copies.replace (moves : Copies active x y Γ hs op a b)
    {j : Fin op.before.arity} (change : a j ≠ b j) (c : Assignment op.before.arity n)
    (others : ∀ i, i ≠ j → c i = a i) (atIndex : c j = b j) :
    (∀ i, subst c (op.before.arguments.lookup i) = subst a (op.before.arguments.lookup i)) ∧
      subst c op.before.result = subst a op.before.result ∧ Copies active x y Γ hs op c b := by
  obtain ⟨result,fields⟩ := (moves j change).1
  have fixed (v : Term op.before.arity) (miss : j ∉ v.freeVariables) : subst c v = subst a v :=
    (subst_eq_iff_agree_freeVariables ..).mpr fun l mem =>
      others l (by rintro rfl; exact miss mem)
  refine ⟨fun i => fixed _ (fields i),fixed _ result,?_⟩
  intro i ne
  have diff : i ≠ j := by rintro rfl; exact ne atIndex
  rw [others i diff,fixed _ (fields i)]
  exact moves i (by rwa [others i diff] at ne)

theorem Copies.pass (h : Region P) (moves : Copies active x y Γ hs op a b)
    (start : atOperation P Γ hs op t a) (finish : atOperation P Γ hs op t b) :
    Passage active x y ⟨_,start⟩ ⟨_,finish⟩ := by
  suffices cover : ∀ js : List (Fin op.before.arity), (∀ i, a i ≠ b i → i ∈ js) →
      Passage active x y ⟨_,start⟩ ⟨_,finish⟩ from
    cover (List.finRange _) fun _ _ => List.mem_finRange _
  intro js
  induction js generalizing a with
  | nil =>
    intro none
    have same : a = b := funext fun i => Classical.byContradiction fun ne => (List.not_mem_nil (none i ne))
    subst b
    exact .constant (.refl _)
  | cons j js ih =>
    intro all
    by_cases same : a j = b j
    · exact ih moves start fun i diff => (List.mem_cons.mp (all i diff)).resolve_left (by
        rintro rfl; exact diff same)
    obtain ⟨_,w,mem,X,Y,inside,used⟩ := moves j same
    let c := Function.update a j (b j)
    have atIndex : c j = b j := Function.update_self ..
    have others (i) (off : i ≠ j) : c i = a i := Function.update_of_ne off _ _
    obtain ⟨fields,result,rest⟩ := moves.replace same c others atIndex
    obtain ⟨_,_,reg,known⟩ := visible mem
    obtain ⟨facts,type,term⟩ := formed_iff.mp start
    obtain ⟨args,replay⟩ := constructor_fields reg known term
    have next := (constructor_fields reg known (formed_iff.mp finish).2.2).1
    have middle : atOperation P Γ hs op t c := by
      refine formed_iff.mpr ⟨facts,type,term.context,replay c (fun i => ?_) result⟩
      rw [fields]
      by_cases diff : i = j
      · subst i; rw [atIndex,moves.types]; exact next _
      · rw [others i diff]; exact args _
    have localMove : Opening ⟨op,j,w⟩ (P := P) ⟨_,start⟩ X ⟨_,middle⟩ Y := by
      refine View.atSlot (unpack_apply ..) (unpack_apply ..)
        (erase_agrees fun i ne => (others i ne).symm) ?_
      dsimp only [sort]
      rw [fields,atIndex]
      rw [← moves.types j] at inside
      exact inside
    have first : Level (P := P) ⟨_,start⟩ ⟨_,middle⟩ := ⟨_,rfl⟩
    have last : Level (P := P) ⟨_,middle⟩ ⟨_,finish⟩ := ⟨_,rfl⟩
    refine Passage.add h first last (used.compose (localMove.passage h mem first.compatible))
      (ih rest middle ?_)
    intro i ne
    have diff : i ≠ j := by rintro rfl; exact ne atIndex
    exact (List.mem_cons.mp (all i (by rwa [others i diff] at ne))).resolve_left diff

end Column

#print axioms Column.Copies.pass

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
