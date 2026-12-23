module

public import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignmentsBook
public import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignmentsTypes

/-!
# Endpoint typing for the installed open job

Read constructor parameters off the checked declaration. Inversion at
Box and Pair recovers the type of the original ambient value even when
it contains bound variables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.GSLT.LanguageDef WellSorted
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (Assignment)
open Batch.Phase (direct front back)

open VerifiedAssignments (imported under_one constructor_iff)

def atName (label : String) (rows : List (String × String × List TermParam)) :=
  (rows.filter (fun r => r.1 == label)).map Prod.snd

theorem parameters (label : String) :
    imported entry.language label = atName label constructors := by
  rw [← terms]
  simp only [schema,imported,atName,List.filter_map,List.map_map]
  rfl

abbrev Typed (Γ : List TypeExpr) (p : Pattern) :=
  HasType entry.language question.free Γ p T

variable {Γ : List TypeExpr} {p q : Pattern} {label : String}

theorem nullary (key : atName label constructors = [("T",[])]) :
    Typed Γ (.apply label []) :=
  (constructor_iff ((parameters label).trans key) (by intros; simp)).mpr .nil

theorem unary (key : atName label constructors = [("T",one)]) :
    Typed Γ (.apply label [p]) ↔ Typed Γ p := by
  rw [Typed,T,constructor_iff ((parameters label).trans key) (by intros; simp [one,T])]
  exact ⟨fun a => a.simple_cons_inv.1,fun a => .cons trivial rfl a .nil⟩

theorem pair :
    Typed Γ (.apply "Pair" [p,q]) ↔ Typed Γ p ∧ Typed Γ q := by
  have key : atName "Pair" constructors = [("T",two)] := rfl
  rw [Typed,T,constructor_iff ((parameters _).trans key) (by intros; simp [two,one])]
  exact ⟨fun a => ⟨a.simple_cons_inv.1,a.simple_cons_inv.2.simple_cons_inv.1⟩,
    fun a => .cons trivial rfl a.1 (.cons trivial rfl a.2 .nil)⟩

theorem group : Typed Γ (Batch.grouped "Box" p) ↔ Typed (T::Γ) p := by
  have key : atName "Box" constructors = [("T",binder)] := rfl
  rw [Batch.grouped,Typed,T,constructor_iff ((parameters _).trans key) (by intros; simp [binder])]
  constructor
  · intro args
    cases args with
    | cons _ e a _ =>
      simp only [parameterType?,Option.some.injEq] at e
      cases e
      cases a with
      | lambda b => exact b
  · intro a
    exact .cons trivial rfl (.lambda a) .nil

theorem external : Typed Γ v := .fvar rfl

theorem atom_typed (l : Leg) : Typed Γ (atom l) := by
  have a : Typed Γ Batch.a := nullary rfl
  have b : Typed Γ Batch.b := nullary rfl
  have s : Typed Γ Batch.sealedA := (unary (label := "Seal") rfl).mpr a
  cases l
  · exact b
  · exact s
  · exact s

theorem apart_typed (l : Leg) :
    Typed Γ (apart l).start ∧ Typed Γ (apart l).finish := by
  have key : atName "Check" constructors =
      [("T",[.simple "v" T,.simple "y" T])] := rfl
  refine ⟨?_,nullary rfl⟩
  exact (constructor_iff ((parameters _).trans key) (by intros; simp)).mpr
    (.cons trivial rfl external (.cons trivial rfl (atom_typed l) .nil))

theorem single_typed (l : Leg) (a : Typed Γ p) :
    Typed Γ (single l p).start ∧ Typed Γ (single l p).finish := by
  cases l
  · exact ⟨(unary (label := "Step") rfl).mpr a,(unary (label := "Return") rfl).mpr a⟩
  · exact ⟨pair.mpr ⟨a,a⟩,(unary (label := "Mid") rfl).mpr a⟩
  · exact ⟨(unary (label := "Mid") rfl).mpr a,(unary (label := "Result") rfl).mpr a⟩

theorem triple (l : Leg) (key : atName label constructors = [("T",three)]) :
    Typed Γ (.apply label (params l p)) ↔ Typed Γ p := by
  rw [Typed,T,constructor_iff ((parameters _).trans key) (by intros; simp [three,two,one])]
  exact ⟨fun a => a.simple_cons_inv.2.simple_cons_inv.1,
    fun a => .cons trivial rfl external (.cons trivial rfl a (.cons trivial rfl (atom_typed l) .nil))⟩

theorem branch_typed (l : Leg) :
    (Typed Γ (branch l p).start ↔ Typed Γ p) ∧ (Typed Γ (branch l p).finish ↔ Typed Γ p) :=
  ⟨triple l (label := inputName l) (by cases l <;> rfl),
   triple l (label := outputName l) (by cases l <;> rfl)⟩

theorem box_typed (l : Leg) :
    (Typed Γ (box l p).start ↔ Typed (T::Γ) p) ∧
    (Typed Γ (box l p).finish ↔ Typed (T::Γ) p) :=
  ⟨group.trans (branch_typed l).1,group.trans (branch_typed l).2⟩

theorem filled (σ : Assignment) : Typed (T::Γ) (fill σ) ↔ Typed Γ (σ 0) :=
  pair.trans ⟨fun h => under_one.mp h.2,fun h => ⟨.bvar rfl,under_one.mpr h⟩⟩

theorem recover (σ : Assignment) :
    (Typed Γ (wrapped.specialize σ).start ↔ Typed Γ (σ 0)) ∧
    (Typed Γ (wrapped.specialize σ).finish ↔ Typed Γ (σ 0)) := by
  rw [(assigned σ).2]
  exact ⟨(box_typed .source).1.trans (filled σ),(box_typed .source).2.trans (filled σ)⟩

theorem receiver (l : Batch.Phase) (a : Typed Γ p) :
    Typed Γ ((image l).plan.term p) := by
  apply Control.OperatorTemplates.Typing.typed _ a
  exact signatures_pass (images l) (by cases l <;> simp)

#print axioms recover
#print axioms receiver

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified
