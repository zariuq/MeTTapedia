module

public import Mettapedia.Validation.Lean.PeTTa.LocalBound

/-!
# Recovering specific traversal results from the common image table

Operation codes are shared. Distinguish the four operation tags before
reading their arguments. Recover trees from their current references,
using validity of the common store. No agreement of states is assumed
between the original insertion and a hit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

namespace Terms

open Lean4Lean (VLevel)
open Intern (Table)

variable {p : Program} {s : State} {m : Table} {ns : List Node} {result : Atom}
  {n id ty d i : Nat} {x : Tree}

theorem Computed.closed (proof : Computed ns (closeOp n id) (number d) (number i) result)
    (store : Store p s m ns) (target : Read ns id (.leaf (.localAt n ty))) (input : Read ns i x) :
    ∃ j, result = number j ∧ Read ns j (x.close n ty d) := by
  generalize eqOp : closeOp n id = action, cut : number d = depth,
    src : number i = arg at proof
  cases proof with
  | opening old =>
    cases old
    simp [closeOp,Opening.op,openOp,Syntax.opening,form] at eqOp
  | put | levels => simp [closeOp,putOp,levelsOp,form] at eqOp
  | closing seen before after =>
    simp only [closeOp,form,Atom.expression.injEq,List.cons.injEq,Intern.number_inj,
      true_and,and_true] at eqOp
    obtain ⟨rfl,rfl⟩ := eqOp
    cases Intern.number_inj.mp cut
    cases Intern.number_inj.mp src
    cases target.unique seen store
    cases input.unique before store
    exact ⟨_,rfl,after⟩

theorem Computed.replaced {floor : Int} {xs ys : Opening.Args}
    (proof : Computed ns (putOp floor xs ys) (number d) (number i) result)
    (store : Store p s m ns) (left : Opening.Present ns xs) (right : Opening.Present ns ys)
    (input : Read ns i x) :
    ∃ j, result = number j ∧ Read ns j (x.put floor (Opening.values xs) (Opening.values ys)) := by
  generalize eqOp : putOp floor xs ys = action, cut : number d = depth,
    src : number i = arg at proof
  cases proof with
  | opening old =>
    cases old
    simp [putOp,Opening.op,openOp,Syntax.opening,form] at eqOp
  | closing | levels => simp [closeOp,putOp,levelsOp,form] at eqOp
  | put l r before after =>
    simp [putOp,form,Intern.int] at eqOp
    obtain ⟨rfl,A,B⟩ := eqOp
    cases left.same l store A
    cases right.same r store B
    cases Intern.number_inj.mp src
    cases input.unique before store
    exact ⟨_,rfl,after⟩

theorem Computed.instantiated {ps ls : List VLevel}
    (proof : Computed ns (levelsOp ps ls) (number d) (number i) result)
    (store : Store p s m ns) (input : Read ns i x) :
    ∃ j y, result = number j ∧ Levels ps ls x y ∧ Read ns j y := by
  generalize eqOp : levelsOp ps ls = action, cut : number d = depth,
    src : number i = arg at proof
  cases proof with
  | opening old =>
    cases old
    simp [levelsOp,Opening.op,openOp,Syntax.opening,form] at eqOp
  | closing | put => simp [closeOp,putOp,levelsOp,form] at eqOp
  | levels before conversion after =>
    simp [levelsOp,form,(List.map_injective_iff.mpr Universe.term_injective).eq_iff] at eqOp
    obtain ⟨rfl,rfl⟩ := eqOp
    cases Intern.number_inj.mp src
    cases input.unique before store
    exact ⟨_,_,rfl,conversion,after⟩

end Terms

end Mettapedia.Validation.Lean.PeTTa
