module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionUniverses
import Mathlib.Data.List.Forall2

/-!
# Changing universes with active projections

The final field test of the revised rule is pointwise. Only an
earlier field used in the remaining telescope needs the structural
stability criterion. A substitution is allowed to send an open
level to zero, including at a projection of an independent field.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Expr Lean4Lean
open Revision (Theory Derives)
open _root_.Lean (DefinitionSafety)

namespace ProjectionUniverses

variable {t : Theory} {U V : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x y T : Expr} {us : List VLevel}

private theorem slot (us : List VLevel) (xs : List Expr) (i : Nat) :
    (xs.map (·.instL us)).getD i (.sort .zero) = (xs.getD i (.sort .zero)).instL us :=
  getD_map_fix _ xs _ rfl i

theorem inactive_permitted (quiet : ProjectionFree.Inactive t) (U : Nat) (us : List VLevel) :
    LevelRenaming.Permitted t U us := by
  intro _ _ _ _ _ _ _ _ _ _ _ seen active
  exact (quiet seen active).elim

theorem Stable.specialize (ok : Stable t) (edition : t.revision = .v438) (wf : ∀ l ∈ us, l.WF V)
    (proof : Derives t U s Γ x y T) :
    Derives t V s (Γ.map (LocalDecl.instL us)) (x.instL us) (y.instL us) (T.instL us) := by
  have scope {ls : List VLevel} : ∀ l ∈ ls.map (VLevel.inst us), l.WF V := by
    intro l mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact VLevel.WF.inst wf
  induction proof with
  | bvar atVar => exact .bvar (atVar.instL us)
  | bvarZeta atVal => exact .bvarZeta (atVal.instL us)
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | sortDF _ _ eq => exact .sortDF (VLevel.WF.inst wf) (VLevel.WF.inst wf) (VLevel.inst_congr_l eq)
  | constDF hit safe bounded _ _ size eq =>
    rw [instL_instL]
    exact .constDF hit safe bounded scope scope (by simpa using size)
      (by simpa using eq.imp fun _ _ => VLevel.inst_congr_l)
  | appDF _ _ fn arg => rw [instL_inst]; exact .appDF fn arg
  | lamDF _ _ domain body => exact .lamDF domain body
  | forallEDF _ _ domain body => exact .forallEDF domain body
  | defeqDF _ _ types terms => exact .defeqDF types terms
  | beta _ _ body arg => rw [instL_inst,instL_inst]; exact .beta body arg
  | eta _ fn =>
    simp only [instL,Expr.lift,instL_liftN]
    exact .eta fn
  | proofIrrel _ _ _ dom first second => exact .proofIrrel dom first second
  | delta hit safe body left right _ size =>
    rw [instL_instL,instL_instL]
    exact .delta hit safe body left right scope (by simpa using size)
  | extra law safe left right result _ size =>
    rw [instL_instL,instL_instL,instL_instL]
    exact .extra law safe left right result scope (by simpa using size)
  | letDF _ _ _ dom val body => rw [instL_inst]; exact .letDF dom val body
  | zeta _ _ val body => rw [instL_inst,instL_inst]; exact .zeta val body
  | natLitDF found _ ctor =>
    rw [instL_natLitToConstructor] at ctor ⊢
    exact .natLitDF found ctor
  | strLitDF rev => cases edition.symm.trans rev
  | @projDF Γ tn _ T _ _ _ _ _ _ _ _ _ _ _ i ls params indices e _ v _
      _ ΔC l w BC tys doms bodies last
      enabled name ctor arity _ len small np ni ls1 ls2 _ levels _ _
      nt nd nb start steps next _ final _ valid head sortEq subject dependent fieldTy =>
    let change := fun x : Expr => x.instL us
    have stability := ok name enabled ctor arity
    rw [instL_appN,List.map_append] at subject
    simp only [instL_appN,List.map_append,instL,VLevel.inst_inst] at sortEq
    refine .projDF (ls := ls.map (VLevel.inst us)) (params := params.map change)
      (indices := indices.map change) (vT := w.inst us)
      (rTys := tys.map change) (stepDoms := doms.map change) (stepBodies := bodies.map change)
      (fieldLvl := v.inst us) (finalBody := change last)
      enabled name ctor arity ?_ len small (by simpa using np) (by simpa using ni)
      (by simpa using ls1) (by simpa using ls2) scope levels sortEq subject
      (by simpa using nt) (by simpa using nd) (by simpa using nb) ?_ ?_ ?_ ?_ ?_ fieldTy ?_
    · intro hidden
      simpa only [instL_instL,instL] using head hidden
    · rw [List.getElem?_map,start,Option.map_some]
      exact congrArg some (instL_instL ..)
    · intro j
      dsimp only [change]
      rw [List.getElem?_map,steps j,Option.map_some,instL,slot,slot]
    · intro j
      dsimp only [change]
      rw [List.getElem?_map,next j,Option.map_some,instL_inst,slot,
        ← projArgs_map (fun x => x.instL us) tn params i e (fun _ => rfl),slot]
    · intro j before guard needed
      dsimp only [change] at needed ⊢
      rw [slot,hasLooseBVar_instL] at needed
      rw [slot]
      have original := earlier (arguments := fun k =>
        (params ++ (List.range i).map (fun h => Expr.proj tn h e)).getD k (.sort .zero))
        stability len small start steps next t.guard us j before guard needed
      exact dependent j before original needed
    · dsimp only [change]
      rw [List.getElem?_map,final,Option.map_some,instL]
    · rw [← VLevel.inst_inst]
      exact field edition valid us
  | @projBeta Γ tn _ T _ _ _ _ _ _ _ _ _ _ _ _ ls args _ _ _ _ tys doms bodies
      enabled name ctor len levels small size val nt nd nb start steps next _ _ _
      typed project value =>
    let change := fun x : Expr => x.instL us
    simp only [instL,instL_appN] at project ⊢
    refine .projBeta (ls := ls.map (VLevel.inst us)) (args := args.map change)
      (aTys := tys.map change) (aDoms := doms.map change) (aBodies := bodies.map change)
      enabled name ctor len (by simpa using levels) small
      (by simpa using size) ?_ (by simpa using nt) (by simpa using nd) (by simpa using nb)
      ?_ ?_ ?_ ?_ project value
    · rw [List.getElem?_map,val,Option.map_some]
    · rw [List.getElem?_map,start,Option.map_some]
      exact congrArg some (instL_instL ..)
    · intro j
      dsimp only [change]
      rw [List.getElem?_map,steps j,Option.map_some,instL,slot,slot]
    · intro j
      dsimp only [change]
      rw [List.getElem?_map,next j,Option.map_some,instL_inst,slot,slot]
    · intro j
      dsimp only [change]
      rw [slot,slot]
      exact typed j
  | @structEta Γ tn _ _ _ _ _ _ _ _ _ nf _ _ params e _ _
      enabled name ctor len levels size _ _ obj fields =>
    rw [instL_appN] at obj
    simp only [instL_appN,projArgs_map (fun v => v.instL us) tn params nf e (fun _ => rfl)] at fields ⊢
    exact .structEta enabled name ctor len (by simpa using levels) (by simpa using size) obj fields
  | unique rev _ _ _ left right generic =>
    simp only [GenericPair.context,List.map_cons,LocalDecl.instL,Expr.lift,instL_liftN] at generic
    exact .unique rev left right generic

end ProjectionUniverses
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
