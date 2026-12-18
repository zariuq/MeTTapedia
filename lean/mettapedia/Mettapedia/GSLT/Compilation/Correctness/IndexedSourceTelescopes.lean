module

public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceAdmission

/-!
# Telescope refusals through module selection

An invalid block cannot be rescued by later declarations. The
statement about a block sequence allows the input of an imported
application, any preceding blocks, and any suffix of the same theory.
It also gives a source-level refusal for direct module entries.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedSource

open Mettapedia.GSLT.LanguageDef
open ModuleSource
open InductiveSyntax (Family Binder)
open DependentSignatures (declarations)
open DependentFormation (Exposure ScopedBlock blockNames interfaces projection projection_iff
  refuses_ill_scoped imports)

variable {fs : List Family} {inst : Nat} {v w : Value} {bs : List Block}

theorem reached {mode : Exposure} (ok : (bs.flatMap (projection mode)).foldlM (applyBlock inst) v = .ok w)
    (inside : Block.inductives fs ∈ bs) :
    ScopedBlock fs ∧ ∃ before declared,
      (mode.sorts fs).foldlM (applyBlock inst) before =
        .ok declared ∧
      ∃ (later : List Block), later.foldlM (applyBlock inst)
        {declared with operations := declared.operations ++ interfaces fs} = .ok w := by
  obtain ⟨left,right,rfl⟩ := List.append_of_mem inside
  rw [List.flatMap_append,List.flatMap_cons,List.foldlM_append] at ok
  obtain ⟨before,_,projected⟩ := Except.bind_eq_ok ok
  rw [List.foldlM_append] at projected
  obtain ⟨added,localStep,rest⟩ := Except.bind_eq_ok projected
  have admitted : ScopedBlock fs := by
    by_contra bad
    rw [refuses_ill_scoped mode bad] at localStep
    contradiction
  rw [(projection_iff mode _).mpr admitted,List.foldlM_append] at localStep
  obtain ⟨declared,seen,last⟩ := Except.bind_eq_ok localStep
  cases last
  exact ⟨admitted,before,declared,seen,_,rest⟩

theorem repeated_field {f : Family} (hf : f ∈ fs) {d : InductiveSyntax.Constructor}
    (hd : d ∈ f.constructors) (bad : ¬ (d.fields.map Binder.name).Nodup) :
    ¬ ScopedBlock fs := by
  intro h
  let row : DependentSignatures.Declaration := ⟨d.name,f.parameters ++ d.fields,d.result⟩
  have present : row ∈ fs.flatMap declarations :=
    List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d,hd,rfl⟩)⟩
  have distinct := h.distinct row present
  change ((f.parameters ++ d.fields).map Binder.name).Nodup at distinct
  rw [List.map_append] at distinct
  exact bad (List.nodup_append.mp distinct).2.1

theorem shadowed_field {f : Family} (hf : f ∈ fs) {d : InductiveSyntax.Constructor}
    (hd : d ∈ f.constructors) {x : Binder} (hx : x ∈ d.fields) (bad : x.name ∈ blockNames fs) :
    ¬ ScopedBlock fs := by
  intro h
  let row : DependentSignatures.Declaration := ⟨d.name,f.parameters ++ d.fields,d.result⟩
  have present : row ∈ fs.flatMap declarations :=
    List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d,hd,rfl⟩)⟩
  exact h.external row present x (List.mem_append_right _ hx) bad

def direct (owner label : String) (rows : List Block) : ModuleData :=
  ⟨[],owner,[⟨label,[],.extend none rows⟩],some ([label],[])⟩

variable (lib : Library) (owner label : String) (policy : ApplicationPolicy)

theorem direct_evaluation {α : Type} (rows : List Block) (read : String → Value → Except Error α) :
    withEntry lib (direct owner label rows) read policy =
      (rows.foldlM (applyBlock 0) {entries := []}).bind fun result =>
        let name := owner ++ "." ++ label
        read name {result with instanceOf := (name :: result.instanceOf).eraseDups} := by
  simp [direct,withEntry,applyTheory,theoriesOf,ModuleSource.closure,lookupTheory,
    evalExpr,evalList,ModuleSource.liftExcept,fresh]
  simp [bind,Except.bind]
  dsimp only [StateT.run,StateT.bind,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,StateT.lift,
    Functor.map,StateT.map,pure,Except.pure,bind,Except.bind]
  cases rows.foldlM (applyBlock 0) {entries := []} <;> rfl

theorem ordinary_refusal {α : Type} (inside : Block.inductives fs ∈ bs)
    (read : String → Value → Except Error α) :
    ¬ ∃ x, withEntry lib (direct owner label bs) read policy = .ok x := by
  rintro ⟨x,seen⟩
  rw [direct_evaluation] at seen
  obtain ⟨_,applied,_⟩ := Except.bind_eq_ok seen
  obtain ⟨left,right,rfl⟩ := List.append_of_mem inside
  rw [List.foldlM_append] at applied
  obtain ⟨_,_,later⟩ := Except.bind_eq_ok applied
  rw [List.foldlM_cons] at later
  cases later

theorem direct_selection (mode : Exposure) (rows : List Block) :
    DependentFormation.select lib (direct owner label rows) policy mode =
      ((rows.flatMap (projection mode)).foldlM (applyBlock 0) {entries := []}).map fun result =>
        let name := owner ++ "." ++ label
        (name,{result with instanceOf := (name :: result.instanceOf).eraseDups}) := by
  change withEntry (imports mode lib) (direct owner label (rows.flatMap (projection mode)))
    (fun name v => .ok (name,v)) policy = _
  rw [direct_evaluation]
  cases (rows.flatMap (projection mode)).foldlM (applyBlock 0) {entries := []} <;> rfl

theorem selection_refusal (mode : Exposure) (inside : Block.inductives fs ∈ bs)
    (bad : ¬ ScopedBlock fs) :
    ¬ ∃ result, DependentFormation.select lib (direct owner label bs) policy mode =
      .ok result := by
  rintro ⟨result,selected⟩
  rw [direct_selection] at selected
  cases step : (bs.flatMap (projection mode)).foldlM (applyBlock 0) {entries := []} with
  | error _ => rw [step] at selected; cases selected
  | ok result => exact bad (reached step inside).1

theorem direct_refusal (inside : Block.inductives fs ∈ bs) (bad : ¬ ScopedBlock fs)
    (forms : Notation) : ¬ ∃ p, prepare lib (direct owner label bs) none policy forms = .ok p := by
  rintro ⟨p,h⟩
  exact selection_refusal lib owner label policy .grammar inside bad ⟨_,(prepared h).1⟩

#print axioms ordinary_refusal
#print axioms selection_refusal
#print axioms repeated_field
#print axioms shadowed_field
#print axioms reached
#print axioms direct_refusal

end Mettapedia.GSLT.Compilation.Correctness.IndexedSource
