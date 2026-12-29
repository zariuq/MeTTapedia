module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalSyntax
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Instantiating a declaration in a later context

Opening a universe telescope specializes both the types of its
binders and the universe arguments of every constant in its body.
New local variables occupy a disjoint initial segment.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace ReferenceSupply

open Mettapedia.GSLT.LanguageDef
open SignatureIndexedABT (Term Fields)
open SignatureIndexedABT.Scheme (supplied underBinders_underBinders)
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open CodedDerivations
open Lean4Lean (VLevel)
open LocalSyntax
open ConstantTable (Table Entry)

variable {D : ConstantTable.Table} {U V n k i : Nat} {s t a b v : Tree}
    {e f x y A B : Spec.Expr} {l m : VLevel} {ls : List VLevel}

/-- An expression is written under its own binders. The target
may already have term variables and a different level context. -/
def assignment (n : Nat) (ls : List VLevel) (i : Nat) : Tree :=
  universeAt n ((VLevel.param i).inst ls)

theorem at_level (n k : Nat) (ls : List VLevel) (l : VLevel) :
    (universeAt k l).substituteMany (underBinders k (assignment n ls)) =
      universeAt (n+k) (l.inst ls) := by
  induction l with
  | zero => rfl
  | param i =>
    change (Term.idx (k+i)).substituteMany (underBinders k (assignment n ls)) = _
    rw [Term.substituteMany_idx,SignatureIndexedABT.Scheme.underBinders_above _ (by omega),
      Nat.add_sub_cancel_left,assignment,universe_lift (Nat.zero_le n)]
  | succ l ih =>
    change (Term.node _ (.cons 0 (universeAt k l) .nil)).substituteMany _ = _
    rw [substitute_node,substitute_fields_cons,underBinders_zero,ih]
    rfl
  | max l m ih jh | imax l m ih jh =>
    change (Term.node _ (.cons 0 (universeAt k l) (.cons 0 (universeAt k m) .nil))).substituteMany _ = _
    rw [substitute_node,substitute_fields_cons,substitute_fields_cons,underBinders_zero,ih,jh]
    rfl

theorem at_head (n k i : Nat) (ls us : List VLevel) :
    (LocalSyntax.head k i us).substituteMany (underBinders k (assignment n ls)) =
      LocalSyntax.head (n+k) i (us.map (VLevel.inst ls)) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [LocalSyntax.head,applyLevel,substitute_node,substitute_fields_cons,
      substitute_fields_cons,underBinders_zero,ih,at_level]
    rfl

theorem inside (n : Nat) (ok : Reads D U k t e) (wf : ∀ l ∈ ls, l.WF V) :
    Reads D V (n+k) (t.substituteMany (underBinders k (assignment n ls))) (e.instL ls) := by
  induction ok with
  | var lt =>
    rw [Term.substituteMany_idx,SignatureIndexedABT.Scheme.underBinders_below _ lt]
    exact .var (by omega)
  | sort good =>
    rw [LocalSyntax.sort,substitute_node,substitute_fields_cons,underBinders_zero,at_level]
    exact .sort (VLevel.WF.inst wf)
  | @constant k i e us found good =>
    rw [constTree,substitute_node,substitute_fields_cons,underBinders_zero,at_head]
    change Reads _ _ _ _ (.const e.name (us.reverse.map (VLevel.inst ls)))
    rw [List.map_reverse]
    refine .constant found ?_
    intro u mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact VLevel.WF.inst wf
  | app _ _ ih jh =>
    rw [LocalSyntax.app,substitute_node,substitute_fields_cons,substitute_fields_cons,
      underBinders_zero]
    exact .app ih jh
  | lam _ _ ih jh =>
    rw [LocalSyntax.lam,substitute_node,substitute_fields_cons,substitute_fields_cons,
      underBinders_zero,underBinders_underBinders]
    exact .lam ih jh
  | pi _ _ ih jh =>
    rw [LocalSyntax.pi,substitute_node,substitute_fields_cons,substitute_fields_cons,
      underBinders_zero,underBinders_underBinders]
    exact .pi ih jh
  | bind _ _ _ ih jh kh =>
    rw [LocalSyntax.bind,substitute_node,substitute_fields_cons,substitute_fields_cons,
      substitute_fields_cons,underBinders_zero,underBinders_underBinders]
    exact .bind ih jh kh

theorem specialize (n : Nat) (ok : Reads D U 0 t e) (wf : ∀ l ∈ ls, l.WF V) :
    Reads D V n (t.substituteMany (assignment n ls)) (e.instL ls) := by
  have result := inside n ok wf
  rwa [underBinders_zero] at result


open SignatureIndexedABT.Scheme (underBinders_above underBinders_below substitute_lift
  substitute_supplied_lift lift_lift lift_nothing)

/-- A single supplied universe enters before the ones already
opened. Allow for the untouched prefix of inner universe binders. -/
theorem one_more (body : Tree) (n k : Nat) (ls : List VLevel) (l : VLevel) :
    (body.substituteMany (underBinders (k+1) (assignment n ls))).substituteMany
      (underBinders k (supplied 0 [universeAt n l])) =
    body.substituteMany (underBinders k (assignment n (l :: ls))) := by
  rw [Term.substituteMany_comp]
  congr 1
  funext i
  rcases Nat.lt_trichotomy i k with lt | rfl | gt
  · rw [underBinders_below _ (show i < k+1 by omega),Term.substituteMany_idx,
      underBinders_below _ lt,underBinders_below _ lt]
  · rw [underBinders_below _ (Nat.lt_succ_self _),Term.substituteMany_idx,
      underBinders_above _ (Nat.le_refl _),underBinders_above _ (Nat.le_refl _),Nat.sub_self]
    rfl
  · have eq : i-k = i-(k+1)+1 := by omega
    rw [underBinders_above _ gt,underBinders_above _ (Nat.le_of_lt gt),eq]
    have move (t : Tree) : (t.lift 0 (k+1)).substituteMany
        (underBinders k (supplied 0 [universeAt n l])) = t.lift 0 k := by
      have twice : (t.lift 0 1).lift 0 k = t.lift 0 (k+1) :=
        (lift_lift k 1 t).trans (by rw [Nat.add_comm])
      rw [← twice,substitute_lift]
      exact congrArg (Term.lift 0 k) ((substitute_supplied_lift 0 [universeAt n l] t).trans
        (lift_nothing t))
    rw [move]
    rfl

theorem starting (n k : Nat) (body : Tree) (bound : body.supportedAt k = true) :
    body.substituteMany (underBinders k (assignment n [])) = body := by
  rw [Term.substituteMany_congr_scoped (τ := .idx) (fun _ lt => underBinders_below _ lt) body bound,
    Term.substituteMany_ids]

end ReferenceSupply
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
