module

public import Mettapedia.GSLT.Control.AuthoredFocusSemantics

/-! # Source meaning of the complete named and visual sequential surface -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Named
open Mettapedia.OSLF.MeTTaIL.Syntax

def NamesField (ps : List TermParam) (spelling : String) (slot : Fin ps.length) : Prop :=
  (∃ ty, ps.get slot = .simple spelling ty) ∧ ∀ j : Fin ps.length, (ps.get j).bodyName = spelling → j = slot

def SeqRow (l : LanguageDef.Source) (row : String × List String) (order : Order) : Prop :=
  order.head = row.1 ∧ row.2.Nodup ∧ ∃ g, l.terms.filter (fun r => r.label == row.1) = [g] ∧
    ∃ slots : List (Fin g.params.length), List.Forall₂ (NamesField g.params) row.2 slots ∧ order.positions = slots.map Fin.val

private theorem fields_iff (head : String) (ps : List TermParam) (words : List String) (slots : List (Fin ps.length)) :
    words.mapM (field head ps) = .ok slots ↔ List.Forall₂ (NamesField ps) words slots :=
  traversal_iff _ _ (fun x i => field_iff (head := head) (name := x) (i := i)) words slots

theorem namedOrder_iff (l : LanguageDef.Source) (row : String × List String) (o : Order) :
    namedOrder l row = .ok o ↔ SeqRow l row o := by
  obtain ⟨head,words⟩ := row
  obtain ⟨label,order⟩ := o
  simp only [SeqRow]
  constructor
  · intro ready
    cases checked : parameters l head with
    | error err => simp [namedOrder,checked,bind,Except.bind] at ready
    | ok ps =>
      obtain ⟨g,found,rfl⟩ := (parameters_iff ..).mp checked
      by_cases distinct : words.Nodup
      · cases resolved : words.mapM (field head g.params) with
        | error why => simp [namedOrder,checked,distinct,resolved,bind,Except.bind] at ready
        | ok slots =>
          have same : Order.mk head (slots.map Fin.val) = ⟨label,order⟩ := by
            simpa [namedOrder,checked,distinct,resolved,bind,Except.bind,pure,Except.pure] using ready
          cases same
          exact ⟨rfl,distinct,g,found,slots,(fields_iff ..).mp resolved,rfl⟩
      · simp [namedOrder,checked,distinct,bind,Except.bind,throw] at ready
  · rintro ⟨rfl,distinct,g,found,slots,typed,rfl⟩
    have checked := (parameters_iff ..).mpr ⟨g,found,rfl⟩
    simp [namedOrder,checked,distinct,(fields_iff ..).mpr typed,bind,Except.bind,pure,Except.pure]

def SeqSpec (l : LanguageDef.Source) (b : Block) (s : Spec) : Prop :=
  List.Forall₂ (ValueHead l) b.values s.values ∧ List.Forall₂ (SeqRow l) b.sequences s.orders

def Means (target : String) (l : LanguageDef.Source) (b : StrategyBlock) (s : Spec) : Prop :=
  b.target = target ∧ match b with
    | .structural .. => False
    | .named named => SeqSpec l named s
    | .focus _ _ values contexts => FocusSpec l values contexts s

theorem resolve_iff_means (target : String) (l : LanguageDef.Source) (b : StrategyBlock) (s : Spec) :
    resolveStrategy target l b = .ok s ↔ Means target l b s := by
  cases b with
  | structural n t vs body => cases body <;> simp [Means,resolveStrategy]
  | focus n t vs rs => exact resolve_focus_iff target l n t vs rs s
  | named block =>
    obtain ⟨name,theoryName,vs,rs⟩ := block
    obtain ⟨values,orders⟩ := s
    have heads := traversal_iff (resolveValue l) _ (value_iff l) vs
    have fields := traversal_iff (namedOrder l) _ (namedOrder_iff l) rs
    by_cases hit : theoryName = target
    · simp only [Means,SeqSpec,←heads,←fields,hit,StrategyBlock.target,resolveStrategy,resolve,resolveWith,resolveOrders,true_and]
      cases a : vs.mapM (resolveValue l) <;> cases b : rs.mapM (namedOrder l) <;> simp [bind,Except.bind,pure,Except.pure]
    · simp [Means,StrategyBlock.target,resolveStrategy,resolve,resolveWith,hit,bind,Except.bind,throw]

end Mettapedia.GSLT.Control.AuthoredEvaluation.Named
