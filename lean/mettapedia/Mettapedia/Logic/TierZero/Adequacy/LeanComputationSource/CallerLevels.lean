module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicBlocks
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackSpecialization

/-!
# An independent motive level at an arbitrary caller

The block's own uvars occupy their original positions. One more
position is reserved for the motive. Normalizing the public signature
drops this last position, whereas the special target variable reads
exactly that extra coordinate. The induced substitutions preserve
both ordinary and family binders.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean.Spec
open FamilyFormation.WrittenOut (T)
open Files (Names)
open FieldIndices (Scope)
open Lean4Lean (VLevel)
open MotiveReading (reindex)
open BlockEnvironment (source)
open ReadbackSpecialization (Agrees)
open RecursorSubstitution (Map apply under_apply)
open UnseenValues (expr)
open FamilyIndices (outside)

namespace CallerLevels

noncomputable section

variable {N : Type} {Γ Δ : List (Ty H Empty)} {d : InductDecl}
    {src : Scope (Names N) Γ} {dst : Scope (Names N) Δ}
    {σ : Map (Names N) Γ Δ} {us : List VLevel} {n : Nat}

def augment (dst : Scope (Names N) Δ) (us : List VLevel) (m : VLevel) :=
  reindex dst (us ++ [m])

def motive (n : Nat) : VLevel := .param n

theorem last (size : us.length = n) (m : VLevel) :
    (motive n).inst (us ++ [m]) = m := by
  subst n
  rw [motive,VLevel.inst,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),Nat.sub_self]
  rfl

theorem leading (size : us.length = n) (m : VLevel) :
    (VLevel.params n).map (VLevel.inst (us ++ [m])) = us := by
  refine Eq.trans ?_ (VLevel.inst_map_id size)
  apply List.map_congr_left
  intro u mem
  obtain ⟨i,atIndex,rfl⟩ := List.mem_map.mp mem
  have within : i < us.length := by rw [size]; exact List.mem_range.mp atIndex
  rw [VLevel.inst,VLevel.inst,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
    List.getElem?_append_left within]

theorem target (dst : Scope (Names N) Δ) (size : us.length = n) (m : VLevel) :
    (augment dst us m).universeAt (motive n) = dst.universeAt m :=
  congrArg dst.universeAt (last size m)

theorem base (size : us.length = d.uvars) (clear : ∀ i, dst.localAt i = none) (m : VLevel) :
    source d (augment dst us m) = reindex dst us := by
  unfold source augment reindex
  congr 1
  · exact (funext clear).symm
  · funext l
    change dst.universeAt ((l.inst (VLevel.params d.uvars)).inst (us ++ [m])) = _
    rw [VLevel.inst_inst,leading size]
  · funext c ls
    simp only [List.map_map,Function.comp_def,VLevel.inst_inst,leading size]

variable (ok : Agrees σ us src dst)
include ok

theorem normalized (size : us.length = d.uvars) (clear : ∀ i, dst.localAt i = none) :
    Agrees σ us (source d src) dst where
  localAt i := (clear i).symm
  levelAt l := by
    change apply σ (src.universeAt (l.inst (VLevel.params d.uvars))) = _
    rw [ok.levelAt,VLevel.inst_inst,VLevel.inst_map_id size]
  headAt c ls := by
    change apply σ (src.constantAt c (ls.map (VLevel.inst (VLevel.params d.uvars)))) = _
    simp only [ok.headAt,List.map_map,Function.comp_def,VLevel.inst_inst,VLevel.inst_map_id size]
  fieldAt := ok.fieldAt
  dataAt := ok.dataAt

theorem former : Agrees (RecursorSubstitution.push σ) us (outside src) (outside dst) where
  localAt := by
    intro i
    change ((src.localAt i).map Elimination.under).map _ = (dst.localAt i).map Elimination.under
    simp only [← ok.localAt,Option.map_map,Function.comp_def,under_apply]
  levelAt l := (under_apply σ _).trans (congrArg Elimination.under (ok.levelAt l))
  headAt c ls := (under_apply σ _).trans (congrArg Elimination.under (ok.headAt c ls))
  fieldAt c := by
    change (apply (RecursorSubstitution.push σ) (Elimination.under (src.recordAt c).1),
      apply (RecursorSubstitution.push σ) (Elimination.under (src.recordAt c).2)) =
      (Elimination.under (dst.recordAt c).1,Elimination.under (dst.recordAt c).2)
    simp only [under_apply,← ok.fieldAt c]
  dataAt l := (under_apply σ _).trans (congrArg Elimination.under (ok.dataAt l))

theorem written {e : Expr} {w : T (Names N) Γ expr} (printed : src.write e = some w) :
    (reindex dst us).write e = some (apply σ w) := by
  rw [MotiveReading.specialization,← ok.write e,printed]
  rfl

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
