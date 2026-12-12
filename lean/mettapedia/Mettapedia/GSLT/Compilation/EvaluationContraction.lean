module

public import Mettapedia.GSLT.Compilation.EvaluationAdministration
public import Mettapedia.OSLF.MeTTaIL.BindingAgreement

/-! # Forward and inverse execution of the emitted contraction wrapper

A first-order, premise-free guest schema with range-restricted output
carries an arbitrary continuation through its real generated rule. Matching
and substitution take place on the guest operand, and the fresh continuation
cannot change any old variable's lookup. Guest operands themselves may
contain binders.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering
namespace Administration
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.OSLF.Framework.PredFiniteSufficient (matchPattern_applyBindings_complete
  applyBindings_injective_isMatchCorrect applyBindings_eq_of_agree_isMatchCorrect)

/-- Match-correct schemas here consist of metavariables, bound indices and
constructors. No reduction or matching result occurs in these conditions. -/
structure FlatRule (rule : RewriteRule) : Prop where
  ordinary : rule.bindings = none
  plain : rule.premises = []
  left : isMatchCorrectAux rule.left = true
  right : isMatchCorrectAux rule.right = true
  covered : freeVars rule.right ⊆ freeVars rule.left

theorem FlatRule.instances {rule : RewriteRule} (h : FlatRule rule) (s t : Pattern) :
    Fires rule s t ↔ ∃ bs, applyBindings bs rule.left = s ∧ applyBindings bs rule.right = t := by
  have matcher := matchRule_eq_matchPattern (leftByCapture_of_binderFree h.ordinary
    (binderFree_of_isMatchCorrectAux _ h.left)) s
  have builder (bs : Bindings) : ruleReduct? rule bs = some (applyBindings bs rule.right) := by
    rw [ruleReduct?_of_undeclared h.ordinary (keepsCaptures_of_premiseFree h.plain (binderFree_of_isMatchCorrectAux _ h.left))]
    exact congrArg some (applyBindingsScoped_zero_of_binderFree _ _ _ (binderFree_of_isMatchCorrectAux _ h.right))
  simp only [Fires,h.plain,eq_self,true_and,matcher,builder,Option.some.injEq]
  constructor
  · rintro ⟨b,matched,rhs⟩
    exact ⟨b,matchPattern_correct matched h.left,rhs⟩
  · rintro ⟨b,rfl,rfl⟩
    obtain ⟨b',matched,_⟩ := matchPattern_applyBindings_complete (bs := b) h.left
    have same := applyBindings_injective_isMatchCorrect h.left (matchPattern_correct matched h.left)
    exact ⟨b',matched,applyBindings_eq_of_agree_isMatchCorrect h.right (fun x mem => same x (h.covered mem))⟩

private theorem extended_lookup (b : Bindings) (name : String) (k p : Pattern)
    (fresh : name ∉ p.freeFvarNames) : applyBindings ((name,k) :: b) p = applyBindings b p := by
  apply Mettapedia.OSLF.MeTTaIL.Match.applyBindings_congr
  intro x member
  have neq : name ≠ x := fun eq => fresh (eq ▸ member)
  simp [neq]

private theorem flat_wrapped (n : Layout) {r : RewriteRule} (h : FlatRule r) (index : Nat) (sort name : String) :
    FlatRule (contractionRule n r index sort name) := by
  refine ⟨by simp [contractionRule,h.ordinary],h.plain,?_,?_,?_⟩
  · change isMatchCorrectAux (.apply _ [r.left,.fvar name]) = true
    simp [isMatchCorrectAux,isMatchCorrectListAux,h.left]
  · change isMatchCorrectAux (.apply _ [r.right,.fvar name]) = true
    simp [isMatchCorrectAux,isMatchCorrectListAux,h.right]
  · change freeVars (.apply _ [r.right,.fvar name]) ⊆ freeVars (.apply _ [r.left,.fvar name])
    intro x member
    simp only [freeVars,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,List.mem_singleton] at member ⊢
    exact member.imp (fun m => h.covered m) id

/-- On arbitrary emitted output, the wrapped row fires exactly when a guest
row fires, and the old continuation is returned verbatim. -/
theorem contraction_fires_iff (n : Layout) {rule : RewriteRule} (h : FlatRule rule)
    (index : Nat) (sort : String) (s k out : Pattern) :
    Fires (contractionRule n rule index sort (n.wrapperName rule)) (.apply (n.reduce sort) [s,k]) out ↔
      ∃ t, Fires rule s t ∧ out = .apply (n.eval sort) [t,k] := by
  let name := n.wrapperName rule
  have fresh := n.wrapperName_fresh rule
  have freshL : name ∉ rule.left.freeFvarNames := by
    intro mem; apply fresh; simp [ruleNames,mem,name] at *
  have freshR : name ∉ rule.right.freeFvarNames := by
    intro mem; apply fresh; simp [ruleNames,mem,name] at *
  rw [(flat_wrapped n h index sort name).instances]
  constructor
  · rintro ⟨b,left,right⟩
    change applyBindings b (.apply _ [rule.left,.fvar name]) = .apply _ [s,k] at left
    simp only [applyBindings,List.map_cons,List.map_nil,Pattern.apply.injEq,List.cons.injEq,
      true_and,and_true] at left
    refine ⟨applyBindings b rule.right,(h.instances ..).mpr ⟨b,left.1,rfl⟩,?_⟩
    change applyBindings b (.apply _ [rule.right,.fvar name]) = out at right
    simpa only [applyBindings,List.map_cons,List.map_nil,left.2] using right.symm
  · rintro ⟨t,takes,rfl⟩
    obtain ⟨b,read,build⟩ := (h.instances ..).mp takes
    refine ⟨(name,k) :: b,?_,?_⟩
    · change applyBindings _ (.apply _ [rule.left,.fvar name]) = _
      simp [applyBindings,extended_lookup b name k _ freshL,read]
    · change applyBindings _ (.apply _ [rule.right,.fvar name]) = _
      simp [applyBindings,extended_lookup b name k _ freshR,build]

/-- At the public halt frame even an operand containing open binders is
returned unchanged. A semantic value witness is supplied by the calling
machine when this row represents its final return. -/
def haltTransfer (n : Layout) (sort name x : String) (ctx : List (String × TypeExpr)) : RewriteRule :=
  controlRule name ctx (.apply (n.ret sort) [.fvar x,.apply (n.halt sort) []]) (value n sort (.fvar x))

theorem halt_transfer_fires (n : Layout) (sort name x : String) (ctx : List (String × TypeExpr)) (v out : Pattern) :
    Fires (haltTransfer n sort name x ctx) (.apply (n.ret sort) [v,.apply (n.halt sort) []]) out ↔ out = value n sort v := by
  have schema : FlatRule (haltTransfer n sort name x ctx) := by
    refine ⟨rfl,rfl,?_,?_,?_⟩
    · rfl
    · rfl
    · change freeVars (.apply _ [.fvar x]) ⊆ freeVars (.apply _ [.fvar x,.apply _ []])
      simp [freeVars]
  rw [schema.instances]
  constructor
  · rintro ⟨b,inp,rfl⟩
    change applyBindings b (.apply _ [.fvar x,.apply _ []]) = _ at inp
    change applyBindings b (.apply _ [.fvar x]) = _
    simp only [applyBindings,List.map_cons,List.map_nil,Pattern.apply.injEq,List.cons.injEq,
      true_and,and_true] at inp
    simp [applyBindings,value,inp]
  · rintro rfl
    exact ⟨[(x,v)],by simp [haltTransfer,controlRule,applyBindings],by simp [haltTransfer,controlRule,value,applyBindings]⟩

theorem halt_fires_iff (n : Layout) (sort : String) (v out : Pattern) :
    Fires (haltRule n sort) (.apply (n.ret sort) [v,.apply (n.halt sort) []]) out ↔ out = value n sort v :=
  halt_transfer_fires n sort _ _ _ v out

end Administration
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering
