module

public import Mettapedia.GSLT.Compilation.EvaluationSortedProfile
public import Mettapedia.Data.List.ExceptMapM

/-! # The evaluator inventory determined by a source grammar

Strict positions determine their own sorts in source order. The source rule
sorts determine the number, order and sort of the contraction wrappers. The
identity below compares both inventories to the actual emitted module's final
rewrite block, with multiplicities and no target-side admission test.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Control.AuthoredEvaluation (Spec)
open Administration (rawRows emitted_rows_for ControlShape possibleHead)
open SortedExecution (argumentSort)

def slots (s : Spec) (g : GrammarRule) : List OperandSlot :=
  (s.order g.label).map (fun i => ⟨i,argumentSort g i⟩)

def frames (n : Layout) (s : Spec) (g : GrammarRule) : List GrammarRule :=
  (slots s g).zipIdx.map (fun (p,i) => frameCtor n g p i)

def wrappers (n : Layout) (l : LanguageDef.Source) (ri : RewriteRule × Nat) : List RewriteRule :=
  ((Uniform.WellFormedCheck.ruleSorts l ri.1).filterMap (fun | .base sort => some sort | _ => none)).map
    (fun sort => contractionRule n ri.1 ri.2 sort (n.wrapperName ri.1))

def rows (l : LanguageDef.Source) (s : Spec) (keep : Bool)
    (selected : RootSelection l := allRoots l) : List RewriteRule :=
  let n := layout l
  (if keep then l.rewrites else []) ++
    (l.terms.flatMap (fun g => controlRules n s g (slots s g)) ++ l.typeNames.map (haltRule n) ++
      selected.val.flatMap (wrappers n l))

private theorem traversal_eq_map {α β ε : Type} {f : α → Except ε β} {xs : List α} {ys : List β}
    (read : xs.mapM f = .ok ys) (expected : α → β) (law : ∀ a b, f a = .ok b → b = expected a) :
    ys = xs.map expected := by
  have graph := Mettapedia.Data.List.mapM_success_forall₂ f xs ys read
  clear read
  induction graph with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons,law _ _ h,ih]

private theorem slot_exact {g : GrammarRule} {i : Nat} {s : OperandSlot} (read : readSlot g i = .ok s) :
    s = ⟨i,argumentSort g i⟩ := by
  unfold readSlot at read
  split at read
  · rename_i name ty found
    cases read
    simp [argumentSort,readSlot,found,Except.toOption]
  · contradiction

theorem constructor_exact {n : Layout} {s : Spec} {g : GrammarRule} {p : List GrammarRule × List RewriteRule}
    (read : constructorCode n s g = .ok p) :
    p = (frames n s g, controlRules n s g (slots s g)) := by
  unfold constructorCode at read
  cases h : (s.order g.label).mapM (readSlot g) with
  | error err => simp [h,bind,Except.bind] at read
  | ok captured =>
    have calculated : captured = slots s g := traversal_eq_map h _ (fun _ _ result => slot_exact result)
    simp only [h,bind,Except.bind,pure,Except.pure,Except.ok.injEq,calculated] at read
    exact read.symm

private theorem lift_exact {n : Layout} {l : LanguageDef.Source} {r : RewriteRule} {i : Nat} {rs : List RewriteRule}
    (ok : liftRule n l r i = .ok rs) : rs = wrappers n l (r,i) := by
  let ss := (Uniform.WellFormedCheck.ruleSorts l r).filterMap (fun | .base sort => some sort | _ => none)
  change (if ss.isEmpty then Except.error (Refusal.unlocatedRule r.name) else .ok (wrappers n l (r,i))) = .ok rs at ok
  split at ok
  · contradiction
  · exact (Except.ok.inj ok).symm

theorem emitted_rows {l : LanguageDef.Source} {s : Spec} {keep : Bool} {code : Code}
    {selected : RootSelection l} (h : emitFor l s keep selected = .ok code) : rawRows code = rows l s keep selected := by
  obtain ⟨_,_,parts,rs,cs,ls,actual⟩ := emitted_rows_for h
  have part := traversal_eq_map cs _ (fun _ _ read => constructor_exact read)
  have roots := traversal_eq_map ls _ (fun ri _ read => lift_exact (r := ri.1) (i := ri.2) read)
  rw [actual,part,roots]
  simp [rows,List.flatMap_def,Function.comp_def]

/-- Every source in the ordinary base-slot, located-root emission class
admits the exact ordered inventory above. -/
theorem admits_inventory {l : LanguageDef.Source} {s : Spec} (base : BaseSlotsFor l s) (located : LocatedRootsFor l)
    (keep : Bool) : ∃ code, emitFor l s keep = .ok code ∧ rawRows code = rows l s keep := by
  obtain ⟨code,h⟩ := (emitFor_coverage l s keep).mpr ⟨base,located⟩
  exact ⟨code,h,emitted_rows h⟩

/-- The declarations in the term blocks of the generated module. -/
def constructors (c : Code) : List GrammarRule :=
  c.module_.theories.flatMap (fun th => (LanguageDef.ModuleSource.StaticInterface.Blocks.blockList th).flatMap
    (fun | .terms gs => gs | _ => []))

theorem frame_suffix {l : LanguageDef.Source} {s : Spec} {keep : Bool} {c : Code}
    (h : emitFor l s keep = .ok c) :
    ∃ prefixRows, constructors c = prefixRows ++ l.terms.flatMap (frames (layout l) s) := by
  unfold emitFor at h
  cases cs : l.terms.mapM (constructorCode (layout l) s) with
  | error err => simp [cs,bind,Except.bind] at h
  | ok ps =>
    cases ls : l.rewrites.zipIdx.mapM (fun (r,i) => liftRule (layout l) l r i) with
    | error err => simp [cs,ls,bind,Except.bind] at h
    | ok rs =>
      simp only [cs,ls,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at h
      subst c
      have actual := traversal_eq_map cs _ (fun g p read => constructor_exact read)
      rw [actual]
      exact ⟨_,by simp [constructors,LanguageDef.ModuleSource.StaticInterface.Blocks.blockList,List.flatMap_def,
        Function.comp_def]
                  rw [←List.append_assoc]⟩

/-- At every declared strict stage the emitter installs precisely the
source-ordered siblings and a continuation of the enclosing sort, and the
frame constructor itself returns a continuation of the selected operand sort. -/
theorem frame_of_selection {l : LanguageDef.Source} {s : Spec} {keep : Bool} {c : Code} (h : emitFor l s keep = .ok c)
    {g : GrammarRule} (inLang : g ∈ l.terms) {stage index : Nat} (where_ : (s.order g.label)[stage]? = some index) :
    ∃ name inner, g.params[index]? = some (.simple name (.base inner)) ∧
      constructorRow ((layout l).frame g.label stage) ((layout l).kont inner)
        (g.params.eraseIdx index ++ [baseParam "kont" ((layout l).kont g.category)]) ∈ constructors c := by
  obtain ⟨nm,ty,param⟩ := ((emitFor_coverage l s keep).mp ⟨c,h⟩).1 g inLang index (List.mem_iff_getElem?.mpr ⟨stage,where_⟩)
  obtain ⟨old,all⟩ := frame_suffix h
  refine ⟨nm,ty,param,?_⟩
  rw [all]
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨g,inLang,List.mem_map.mpr ⟨(⟨index,ty⟩,stage),List.mk_mem_zipIdx_iff_getElem?.mpr ?_,rfl⟩⟩
  simp [slots,List.getElem?_map,where_,argumentSort,readSlot,param,Except.toOption]

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
