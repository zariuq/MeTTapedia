module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.InstalledDenials
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.RestsInInferences

/-!
# Conditions at their source positions

The selected declaration determines which fields a negative call asks.
The two sides of a comparison are read at the indicated type. This
also supplies the element type of a literal with a collection rest.
The terms compared for apartness are the values after substitution.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType Pattern TypeExpr)
open DependentJudgments
open IndCompiler.Contextual
open Judgments.Notation (denied? denialName)

section Negative

theorem denialName_read (head : String) : denied? (denialName head) = some head := by
  simp [denied?,denialName]

variable {n : Nat}

/-- The whole call, including an open call, uses the declared name. -/
theorem readCall_name {ds : Signature} {entry : Entry} {scope : Names n}
    {call : Judgments.Call} {q : Call ds n} (read : readCall entry ds scope call = some q) :
    (ds.get q.index).header.name = call.head := by
  simp only [readCall] at read
  split at read
  · rename_i h
    obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp found
    cases eq
    exact eq_of_beq (List.findIdx_getElem (p := fun d : Declaration => d.header.name == call.head)
      (xs := ds) (w := h))
  · contradiction

/-- Every recognized negative call has the input positions of the
judgment after `not`, even inside a local telescope. -/
theorem IndCompiler.Contextual.Installation.denial_named (A : Installation) {entry : Entry} {scope : Names n}
    {head : String} {xs : List Pattern} {q : Call A.program.root.judgments n}
    (read : readCall entry A.program.root.judgments scope ⟨denialName head,xs⟩ = some q) :
    ∃ d ∈ A.denials, d.denial = q.index ∧ d.Matches ∧
      (A.program.root.judgments.get d.judgment).header.name = head := by
  have named : (A.program.root.judgments.get q.index).header.name = denialName head := readCall_name read
  obtain ⟨d,mem,same⟩ := A.checked_denials.covered q.index (List.mem_filter.mpr
    ⟨List.mem_finRange _,by rw [named,denialName_read]; rfl⟩)
  have fit := A.checked_denials.agrees d mem
  refine ⟨d,mem,same,fit,?_⟩
  have eq := fit.named
  rw [same,named] at eq
  have := congrArg denied? eq
  rwa [denialName_read,denialName_read,Option.some.injEq,eq_comm] at this

end Negative

namespace DependentJudgments.Motion

variable {m n : Nat} {e : Entry} {s : Scope m} {ty : TypeExpr}
    {a l r : Term m} {x y : Pattern} {ds : Signature}

/-- A typed condition compares the instantiated values, retaining its
position in the hypothesis list. -/
theorem written_comparison (guess : Suggestions) (sort : s.sort ty = some a)
    (left : comparedTerm e s (some ty) x = some l) (right : comparedTerm e s (some ty) y = some r)
    (σ : Assignment m n) (Γ : Context n) (hs : List (Call ds n)) :
    (∃ p : Branch ds m, premise e ds guess s (.proving .apart [] (some (ty,ty)) x y) = @some (Branch ds m) p ∧
      (p σ Γ hs).children = [⟨n,Γ,hs,.apart (subst σ a) (Guard.operand σ l) (Guard.operand σ r)⟩]) ∧
    (∃ p : Branch ds m, premise e ds guess s (.proving (.holds .equation) [] (some (ty,ty)) x y) = @some (Branch ds m) p ∧
      (p σ Γ hs).children = [⟨n,Γ,hs,.equation (subst σ a) (subst σ l) (subst σ r)⟩]) := by
  constructor
  · refine ⟨Guard.ask (.apart a l r),?_,rfl⟩
    simp [premise,below,comparePatterns,left,right,comparison,sort]
  · refine ⟨Guard.ask (.equation a l r),?_,rfl⟩
    simp [premise,below,comparePatterns,left,right,comparison,sort]

open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames (collLit collSplice)

/-- The declaration of a nullary constructor suffices to read a step
from an empty collection to the singleton containing that constructor.
There need be no collection constructor in the language. -/
theorem empty_to_singleton (guess : Suggestions) (kind : CollType) (name : String)
    {value : Term m} (head : expression e s.names (.apply name []) = some value)
    (sort : guess s.context value = some a) :
    operands e guess s (.collection kind [] none) (.collection kind [.apply name []] none) =
      some (collLit kind a [],collLit kind a [value]) := by
  have bare (ps : List Pattern) : expression e s.names (.collection kind ps none) = none := by
    rw [expression,expressionAt]
    rfl
  rw [operands,bare,bare]
  have given := expressionAt_of_none (some a) head
  simp [collectionHint,head,sort]
  rw [expressionAt,expressionAt]
  simp [collElement?,ConstructorNames.collTy,collectionElements,given]

/-- Every unannotated step that can be read as a conclusion has the
same meaning as a condition, including both endpoint types. -/
theorem step_in_condition (guess : Suggestions) {g : Goal ds m}
    (read : result e ds guess s (.rewriting x y) = some g) :
    premise e ds guess s (.proving (.holds .step) [] none x y) = @some (Branch ds m) (Guard.ask g) := by
  rw [result] at read
  simp [premise,below,read]

/-- A named rest uses its actual slot. Any listed instance of it is
appended to the written members, before bag and set identifications. -/
theorem written_rest {kind : CollType} {name : String} {xs : List Pattern} {value : Term m}
    (read : comparedTerm e s (some ty) (.collection kind xs (some name)) = some value) :
    ∃ a fields rest, collectionElements e a s.names xs = some fields ∧ s.names name = some rest ∧
      value = collSplice kind a fields rest ∧
      ∀ (σ : Assignment m n) (ys : List (Term n)),
        subst σ rest = collLit kind (subst σ a) ys →
          subst σ value = collLit kind (subst σ a) (fields.map (subst σ) ++ ys) := by
  unfold comparedTerm at read
  rw [expressionAt] at read
  obtain ⟨⟨_,a⟩,_,next⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
  dsimp only at next
  have done : (do
      let fields ← collectionElements e a s.names xs
      let tail ← s.names name
      return collSplice kind a fields tail) = some value := by
    split at next
    · split at next
      · contradiction
      · exact next
    · exact next
  obtain ⟨fields,known,h⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨rest,slot,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  exact ⟨_,_,_,known,slot,rfl,fun _ _ => subst_rest⟩

end DependentJudgments.Motion

#print axioms IndCompiler.Contextual.Installation.denial_named
#print axioms DependentJudgments.Motion.written_comparison
#print axioms DependentJudgments.Motion.empty_to_singleton
#print axioms DependentJudgments.Motion.step_in_condition
#print axioms DependentJudgments.Motion.written_rest

end Mettapedia.GSLT.Compilation.Correctness
