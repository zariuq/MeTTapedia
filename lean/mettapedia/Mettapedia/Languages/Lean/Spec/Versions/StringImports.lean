module

public import Mettapedia.Languages.Lean.Spec.Literals
public import Mettapedia.Languages.Lean.Spec.Versions.ByteImports

/-!
# Implicit dependencies of the character expansion

Loading a family loads its constructors. It does not in general load
functions bearing their conventional names. This is relevant even
for an empty literal, since these are the requirements for giving
the *operation* on all strings a well-typed interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Text.Import

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean Bytes.Import

variable {E : Env} {keep : Name → Bool} {safety : DefinitionSafety}
  {n : Name} {U : Nat} {T : Expr}

private theorem retained :
    DeclaredAs (select E keep) safety n U T ↔
      DeclaredAs E safety n U T ∧ keep n = true := by
  constructor
  · rintro ⟨i,found,ok⟩
    exact ⟨⟨i,(plain.mp found).1,ok⟩,(plain.mp found).2⟩
  · rintro ⟨⟨i,found,ok⟩,yes⟩
    exact ⟨i,plain.mpr ⟨found,yes⟩,ok⟩

private theorem type_reads (closed : Closed E keep) (seen : keep n = true)
    (given : DeclaredAs E safety n U T) : T.NamesIn (fun x => keep x = true) := by
  obtain ⟨i,found,_,_,rfl⟩ := given
  exact closed.types found seen

def required : List Name :=
  [natName, natZeroName, natSuccName, charName, charOfNatName, listNilName,
   listConsName, stringName, stringOfListName]

theorem prelude_iff :
    PreludeLiterals (select E keep) safety ↔
      PreludeLiterals E safety ∧ ∀ n ∈ required, keep n = true := by
  constructor
  · intro h
    obtain ⟨_,s,_⟩ := h.string
    refine ⟨h.mono (fun found => (plain.mp found).1),?_⟩
    simp [required,(plain.mp h.nat).2,(retained.mp h.natZero).2,
      (retained.mp h.natSucc).2,(retained.mp h.char).2,(retained.mp h.charOfNat).2,
      (retained.mp h.listNil).2,(retained.mp h.listCons).2,(plain.mp s).2,
      (retained.mp h.stringOfList).2]
  · rintro ⟨h,all⟩
    obtain ⟨i,s,a⟩ := h.string
    exact ⟨plain.mpr ⟨h.nat,all _ (by simp [required])⟩,
      retained.mpr ⟨h.natZero,all _ (by simp [required])⟩,
      retained.mpr ⟨h.natSucc,all _ (by simp [required])⟩,
      retained.mpr ⟨h.char,all _ (by simp [required])⟩,
      retained.mpr ⟨h.charOfNat,all _ (by simp [required])⟩,
      retained.mpr ⟨h.listNil,all _ (by simp [required])⟩,
      retained.mpr ⟨h.listCons,all _ (by simp [required])⟩,
      ⟨i,plain.mpr ⟨s,all _ (by simp [required])⟩,a⟩,
      retained.mpr ⟨h.stringOfList,all _ (by simp [required])⟩⟩

/-- Under closure by types and blocks, only the four operations
have to be requested explicitly. No representation of List is assumed. -/
theorem roots (closed : Closed E keep) :
    PreludeLiterals (select E keep) safety ↔ PreludeLiterals E safety ∧
      keep charOfNatName = true ∧ keep stringOfListName = true ∧
      keep listNilName = true ∧ keep listConsName = true := by
  rw [prelude_iff]
  constructor
  · rintro ⟨h,all⟩
    exact ⟨h,all _ (by simp [required]),all _ (by simp [required]),
      all _ (by simp [required]),all _ (by simp [required])⟩
  · rintro ⟨h,ofNat,ofList,nil,cons⟩
    have nat : keep natName = true := (type_reads closed ofNat h.charOfNat).1
    have char : keep charName = true := (type_reads closed ofNat h.charOfNat).2
    have str : keep stringName = true := (type_reads closed ofList h.stringOfList).2
    have zero := closed.block h.nat nat natZeroName (by simp)
    have succ := closed.block h.nat nat natSuccName (by simp)
    refine ⟨h,?_⟩
    simp [required,nat,zero,succ,char,ofNat,nil,cons,str,ofList]

theorem selected_typed {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    {Γ : List LocalDecl} (closed : Closed E keep) (ok : PreludeLiterals E safety)
    (ofNat : keep charOfNatName = true) (ofList : keep stringOfListName = true)
    (nil : keep listNilName = true) (cons : keep listConsName = true) (s : String) :
    TypedDefEq true pg (select E keep) eqs U safety Γ
      (.lit (.strVal s)) (strLitToConstructor s) (.const stringName []) := by
  have enough := (roots closed).mpr ⟨ok,ofNat,ofList,nil,cons⟩
  exact .strLitDF rfl enough.string (enough.strLit_typed s).1

theorem all_names (safety : DefinitionSafety) :
    PreludeLiterals (select litEnv (fun _ => true)) safety :=
  prelude_iff.mpr ⟨litEnv_prelude safety,fun _ _ => rfl⟩

/-- The declarations of List and String survive and still the operations
cannot be installed. -/
theorem missing_cons (safety : DefinitionSafety) :
    let E := select litEnv (fun n => decide (n ≠ listConsName))
    E.lookup listName = some listInfo ∧ E.lookup stringName = some stringInfo ∧
      ¬ PreludeLiterals E safety := by
  dsimp only
  refine ⟨plain.mpr ?_,plain.mpr ?_,?_⟩
  · simp [litEnv, Env.extend, ConstInfo.name, listInfo, listNilInfo, listConsInfo,
      stringInfo, stringOfListInfo, listName, listNilName, listConsName, stringName, stringOfListName]
  · simp [litEnv, Env.extend, ConstInfo.name, stringInfo, stringOfListInfo,
      listConsName, stringName, stringOfListName]
  intro h
  have bad := (prelude_iff.mp h).2 listConsName (by simp [required])
  simp at bad

end Mettapedia.Languages.Lean.Spec.Revision.Text.Import
