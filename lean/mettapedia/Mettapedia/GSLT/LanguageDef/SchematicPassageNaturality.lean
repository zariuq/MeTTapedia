module

public import Mettapedia.GSLT.LanguageDef.SchematicPassageTransport
public import Mettapedia.OSLF.MeTTaIL.PassageAnalysis

/-!
# Reflection of failure at a fixed passage

A symbol map may identify two constructors. It does not change the
indices a term reads, the scope required by the operands or which
variables are available for recovery. A fixed passage therefore
reflects failure as well as transporting positive results. This
concerns the movement of a supplied value, before any new matching.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchematicTransport

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep OccurrenceDependencies
open ScopedMatchingMaps (variableSpine?_map)
open StructuralRenamingSemantics (mapBindings)
open SymbolMapSimulation (lookup_mapBindings)

variable (s : LanguageDefSymbolMap)

mutual
theorem indices : ∀ t, reads (mapPattern s t) = reads t
  | .bvar _ | .fvar _ => rfl
  | .apply _ xs | .collection _ xs _ => indicesList xs
  | .lambda _ t => congrArg (outside 1) (indices t)
  | .multiLambda n _ t => congrArg (outside n) (indices t)
  | .subst t u => congrArg₂ List.append (congrArg (outside 1) (indices t)) (indices u)

theorem indicesList : ∀ xs, readList (mapPatternList s xs) = readList xs
  | [] => rfl
  | x :: xs => congrArg₂ List.append (indices x) (indicesList xs)
end

private theorem domain (a b : Analysis) (threshold : b.threshold = a.threshold)
    (allowed : b.action.allowed = a.action.allowed) (t : Pattern) :
    (b.act (mapPattern s t)).isSome = (a.act t).isSome := by
  simp only [Analysis.act, loose, threshold, PartialAssignment.act, indices, allowed]
  split_ifs <;> rfl

theorem same_domain (op : Passage) (t : Pattern) :
    ((passage s op).act (mapPattern s t)).isSome = (op.act t).isSome := by
  rw [← analyse_exact, ← analyse_exact op]
  cases op with
  | keep => exact domain s (.moving 0 0) (.moving 0 0) rfl rfl t
  | blocked => rfl
  | move d e => exact domain s (.moving d e) (.moving d e) rfl rfl t
  | apply ds d xs e ys outer =>
    simp only [passage, analyse, variableSpine?_map, List.length_map]
    cases RuleBinding.variableSpine? d xs with
    | none => rfl
    | some is =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      split
      · exact domain s (.applying d e is ys outer) (.applying d e is (ys.map (mapPattern s)) outer)
          (by simp only [Analysis.applying, Analysis.minimum, extra]) rfl t
      · rfl

theorem act_map (op : Passage) (t : Pattern) :
    (passage s op).act (mapPattern s t) = (op.act t).map (mapPattern s) := by
  cases h : op.act t with
  | some _ => exact act s op h
  | none =>
    have same := same_domain s op t
    rw [h] at same
    cases how : (passage s op).act (mapPattern s t) with
    | none => rfl
    | some _ => rw [how] at same; contradiction

variable {s : LanguageDefSymbolMap} {f g : Frame} (m : Frames s f g)

include m in
theorem Frames.call_map (bs d x args) :
    g.call (mapBindings s bs) d x (args.map (mapPattern s)) = (f.call bs d x args).map (mapPattern s) := by
  simp only [Frame.call,lookup_mapBindings,m.parameter,supply]
  cases bs.lookup x with
  | none => rfl
  | some v => exact act_map s _ v

end Mettapedia.GSLT.LanguageDef.SchematicTransport
