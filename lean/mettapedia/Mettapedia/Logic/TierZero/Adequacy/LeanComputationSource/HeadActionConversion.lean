module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadActionSignature

/-!
# Transporting all conversion rules through a head action

The primitive comparisons can be weakened from the empty
context. The projection and constructor spines are transported in
their original order. Applying the action to the projection rule
preserves the dependency test at each earlier position.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open InversionTransfer (SortMorphism)

namespace HeadAction

variable {t u : Theory} {φ : Expr → Expr}

theorem Interprets.morphism (move : Interprets t u φ) (U : Nat) : SortMorphism t u U φ where
  map_sort := move.action.sort
  map_forallE := move.action.pi
  map_derives {Γ x y T} typed := by
    have old := move.source
    have current := move.target
    have op := move.action
    induction typed with
    | bvar atVar =>
      rw [op.variableAt]
      exact .bvar (op.local_type atVar)
    | symm _ term => exact term.symm
    | trans _ _ left right => exact left.trans right
    | sortDF first second eq =>
      simp only [op.sort]
      exact .sortDF first second eq
    | constDF hit safe wf ls ms size eq =>
      exact outside move.closed _ (move.constant hit safe wf ls ms size eq)
    | appDF _ _ fn arg =>
      rw [op.pi] at fn
      rw [op.app,op.app,op.replace]
      exact .appDF fn arg
    | lamDF _ _ dom body =>
      rw [op.sort] at dom
      rw [op.lam,op.lam,op.pi]
      exact .lamDF dom body
    | forallEDF _ _ dom body =>
      rw [op.sort] at dom body
      rw [op.pi,op.pi,op.sort]
      exact .forallEDF dom body
    | defeqDF _ _ ty term => rw [op.sort] at ty; exact .defeqDF ty term
    | beta _ _ body val =>
      rw [op.app,op.lam,op.replace,op.replace]
      exact .beta body val
    | eta _ fn =>
      rw [op.pi] at fn
      rw [op.lam,op.app,op.variableAt,op.lift,op.pi]
      exact .eta fn
    | proofIrrel _ _ _ dom left right =>
      rw [op.sort] at dom
      exact .proofIrrel dom left right
    | delta seen safe body dom val wf size =>
      exact outside move.closed _ (move.delta seen safe body dom val wf size)
    | extra seen safe left right ty wf size =>
      exact outside move.closed _ (move.equation seen safe left right ty wf size)
    | bvarZeta atVar =>
      rw [op.variableAt]
      exact .bvarZeta (op.local_value atVar)
    | letDF _ _ _ dom val body =>
      rw [op.sort] at dom
      rw [op.letE,op.letE,op.replace]
      exact .letDF dom val body
    | zeta _ _ val body =>
      rw [op.letE,op.replace,op.replace]
      exact .zeta val body
    | natLitDF hit _ ctor =>
      obtain ⟨header,_,keep⟩ := move.record hit .family
      rw [move.literals hit,keep] at ctor ⊢
      rw [op.literal]
      exact .natLitDF header ctor
    | strLitDF rev => cases old.symm.trans rev
    | @projDF Γ tn _ T _ _ _ _ _ _ _ _ _ _ _ i ls params indices e _ v _
        ΓT ΔC l w BC tys doms bodies last
        enabled seen introAt shape _ len small np ni ls1 ls2 scope ctorWF _ _
        nt nd nb start steps next _ final _ guard head sortEq subject dependent field =>
      obtain ⟨found,typeEq,family⟩ := move.record seen .family
      obtain ⟨ctor,valueEq,_⟩ := move.record introAt .constructorAt
      change φ T = T at typeEq
      change φ (.forallTel ΔC BC) = .forallTel ΔC BC at valueEq
      rw [op.applications,family,List.map_append] at subject
      rw [op.applications,family,List.map_append,op.sort] at sortEq
      rw [op.sort] at field
      rw [op.project,op.project]
      refine .projDF (ls := ls) (params := params.map φ) (indices := indices.map φ)
        (vT := w) (rTys := tys.map φ) (stepDoms := doms.map φ) (stepBodies := bodies.map φ)
        (fieldLvl := v) (finalBody := φ last)
        (move.projections enabled) found ctor (op.arity typeEq shape) ?_ len small
        (by simpa using np) (by simpa using ni) ls1 ls2 scope ctorWF sortEq subject
        (by simpa using nt) (by simpa using nd) (by simpa using nb) ?_ ?_ ?_ ?_ ?_ field ?_
      · intro hidden
        have matchHead := head hidden
        rw [op.levels,typeEq,op.levels,op.products,op.sort,op.sort] at matchHead
        exact matchHead
      · rw [List.getElem?_map,start,Option.map_some,op.levels,valueEq]
      · intro k
        rw [List.getElem?_map,steps k,Option.map_some,op.pi,op.slot,op.slot]
      · intro k
        rw [List.getElem?_map,next k,Option.map_some,op.replace,op.slot,
          ← op.projected tn params i e,op.slot]
      · intro k before protectedLevel uses
        rw [op.slot,op.variables] at uses
        rw [op.slot]
        have proof := dependent k before (by simpa only [Theory.guard,current,old] using protectedLevel) uses
        rwa [op.sort] at proof
      · rw [List.getElem?_map,final,Option.map_some,op.pi]
      · simpa only [Theory.fieldGuard,current,old] using guard
    | @projBeta Γ tn _ T _ _ _ _ _ _ _ _ _ _ _ _ ls args _ _ ΔC BC tys doms bodies
        enabled seen introAt len size small count val nt nd nb start steps next _ _ _
        inputs project value =>
      obtain ⟨found,_,_⟩ := move.record seen .family
      obtain ⟨ctor,valueEq,make⟩ := move.record introAt .constructorAt
      change φ (.forallTel ΔC BC) = .forallTel ΔC BC at valueEq
      simp only [op.project,op.applications,make] at project ⊢
      refine .projBeta (ls := ls) (args := args.map φ)
        (aTys := tys.map φ) (aDoms := doms.map φ) (aBodies := bodies.map φ)
        (move.projections enabled) found ctor len size small
        (by simpa using count) ?_ (by simpa using nt) (by simpa using nd) (by simpa using nb)
        ?_ ?_ ?_ ?_ project value
      · rw [List.getElem?_map,val,Option.map_some]
      · rw [List.getElem?_map,start,Option.map_some,op.levels,valueEq]
      · intro k
        rw [List.getElem?_map,steps k,Option.map_some,op.pi,op.slot,op.slot]
      · intro k
        rw [List.getElem?_map,next k,Option.map_some,op.replace,op.slot,op.slot]
      · intro k
        rw [op.slot,op.slot]
        exact inputs k
    | @structEta Γ tn _ _ _ _ _ _ _ _ _ nf _ _ params e _ _
        enabled seen introAt len size count _ _ obj fields =>
      obtain ⟨found,_,family⟩ := move.record seen .family
      obtain ⟨ctor,_,make⟩ := move.record introAt .constructorAt
      simp only [op.applications,family,make,op.projected] at obj fields ⊢
      exact .structEta (move.eta enabled) found ctor len size (by simpa using count) obj fields
    | unique _ _ _ _ left right generic =>
      simp only [GenericPair.context,InversionTransfer.mapCtx_cdecl,op.shift,op.variableAt] at generic
      exact .unique current left right generic

end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
