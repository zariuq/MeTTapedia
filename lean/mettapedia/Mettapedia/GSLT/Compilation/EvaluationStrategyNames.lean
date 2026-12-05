import Mettapedia.GSLT.Compilation.EvaluationLocalStrategies

/-! # Transport of selected strategies across theory namespaces -/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
open Control.AuthoredEvaluation.Named (Block StrategyBlock resolveStrategy)
open LanguageDef.ModuleSource (matching UniqueStrategy selectStrategy StrategyError)
open Mettapedia.OSLF.MeTTaIL.Syntax

def renameTheory (f : String → String) : StrategyBlock → StrategyBlock
  | .structural key target vs body => .structural key (f target) vs body
  | .named b => .named {b with theoryName := f b.theoryName}
  | .focus key target vs rs => .focus key (f target) vs rs

@[simp] theorem renamed_target (f : String → String) (b : StrategyBlock) : (renameTheory f b).target = f b.target := by
  cases b <;> rfl
@[simp] theorem renamed_label (f : String → String) (b : StrategyBlock) : (renameTheory f b).label = b.label := by
  cases b <;> rfl

theorem rename_comp (f g : String → String) (b : StrategyBlock) :
    renameTheory g (renameTheory f b) = renameTheory (g ∘ f) b := by cases b <;> rfl

/-- Only names colliding with this key matter to its lookup. A map may
identify theories elsewhere in the same document. -/
def ReflectsKey (f : String → String) (bs : List StrategyBlock) (t n : String) : Prop :=
  ∀ b ∈ bs, b.label = n → f b.target = f t → b.target = t

def collisions (f : String → String) (bs : List StrategyBlock) (t n : String) : Nat :=
  bs.countP (fun b => b.label == n && f b.target == f t && b.target != t)

theorem matching_count (f : String → String) (bs : List StrategyBlock) (t n : String) :
    (matching (bs.map (renameTheory f)) (f t) n).length =
      (matching bs t n).length + collisions f bs t n := by
  induction bs with
  | nil => simp [matching,collisions]
  | cons b tail ih =>
    unfold matching collisions at *
    by_cases label : b.label = n <;> by_cases source : b.target = t <;>
      by_cases target : f b.target = f t <;> simp_all; omega

theorem matching_count_iff (f : String → String) (bs : List StrategyBlock) (t n : String) :
    (matching (bs.map (renameTheory f)) (f t) n).length = (matching bs t n).length ↔ ReflectsKey f bs t n := by
  rw [matching_count]
  simp [collisions,ReflectsKey,List.countP_eq_zero]

theorem matching_rename {f bs t n} (safe : ReflectsKey f bs t n) :
    matching (bs.map (renameTheory f)) (f t) n = (matching bs t n).map (renameTheory f) := by
  induction bs with
  | nil => rfl
  | cons b tail ih =>
    have rest := ih (fun x mem => safe x (List.mem_cons_of_mem _ mem))
    unfold matching at *
    by_cases label : b.label = n
    · have eq : f b.target = f t ↔ b.target = t :=
        ⟨safe b List.mem_cons_self label,congrArg f⟩
      by_cases source : b.target = t <;> simp [label,eq,source,rest]
    · simp [label,rest]

def renameSelectionError (f : String → String) : StrategyError → StrategyError
  | .missing t n => .missing (f t) n
  | .ambiguous t n k => .ambiguous (f t) n k

theorem select_rename {f bs t n} (safe : ReflectsKey f bs t n) :
    selectStrategy (bs.map (renameTheory f)) (f t) n =
      ((selectStrategy bs t n).map (renameTheory f)).mapError (renameSelectionError f) := by
  simp only [selectStrategy,matching_rename safe]
  cases matching bs t n with
  | nil => rfl
  | cons x xs => cases xs <;> simp [Except.map,Except.mapError,renameSelectionError]

/-- Constructor and field spelling, arity, sorts and binders are retained
in a grammar-preserving import. Control elaborates to the same declaration
after qualifying the selected theory, for both kinds of strategy. -/
theorem resolve_renamed {l l' : LanguageDef} (grammar : l'.terms = l.terms)
    (f : String → String) (b : StrategyBlock) :
    resolveStrategy (f b.target) l' (renameTheory f b) = resolveStrategy b.target l b := by
  have values : Control.AuthoredEvaluation.Named.resolveValue l' = Control.AuthoredEvaluation.Named.resolveValue l := by
    funext v
    simp [Control.AuthoredEvaluation.Named.resolveValue,Control.AuthoredEvaluation.Named.parameters,grammar]
  have orders : Control.AuthoredEvaluation.Named.namedOrder l' = Control.AuthoredEvaluation.Named.namedOrder l := by
    funext row
    simp [Control.AuthoredEvaluation.Named.namedOrder,Control.AuthoredEvaluation.Named.parameters,grammar]
  cases b <;> simp [renameTheory,StrategyBlock.target,resolveStrategy,Control.AuthoredEvaluation.Named.resolve,
    Control.AuthoredEvaluation.Named.resolveWith,values,
    Control.AuthoredEvaluation.Named.resolveOrders,orders,Control.AuthoredEvaluation.Named.focusOrders,
    Control.AuthoredEvaluation.Named.focusOrder,Control.AuthoredEvaluation.Named.parameters,grammar]
  case structural key target vs body => cases body <;> rfl

end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
