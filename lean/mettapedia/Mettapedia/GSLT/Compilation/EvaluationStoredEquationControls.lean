import Mettapedia.GSLT.Compilation.EvaluationStoredEquationReflection
import Mettapedia.GSLT.Control.EvaluationObservationControls

/-! # Two equal live equations at different declaration occurrences

Two named declarations store precisely the same AndTrue body. One data
occurrence contains a copy of the redex in each operand of a short-circuit
And; a second data occurrence shares that complete value. Only the first
operand of the selected root may change.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredEquation.Controls
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Machine)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open EvaluationMetagraphValues (tree)
open EvaluationMachineLowering.SourceInventory (ordinarySourceCheck ordinarySourceCheck_iff)
open private model boolLanguage from Mettapedia.GSLT.Control.EvaluationObservationControls

def tt_ := Pattern.apply "True" []
def ff_ := Pattern.apply "False" []
def both (a b : Pattern) := Pattern.apply "And" [a,b]
def lhs := both tt_ (.fvar "y")
def rhs := Pattern.fvar "y"

private def andRule (label : String) : RewriteRule :=
  {name := label,typeContext := [("y",.base "Exp")],premises := [],left := lhs,right := rhs}
def language := {boolLanguage with «rewrites» := [andRule "First",andRule "Second"]}
def machine : Machine := model language ⟨["True","False","Boom"],[⟨"And",[0]⟩]⟩
  (by decide_cbv) (by decide_cbv) (by decide_cbv) (by decide_cbv)

def redex := both tt_ ff_
def input := both redex redex
def result := both ff_ redex
def equation := stored lhs rhs
def st : Store Nat := ⟨{0,1,2,3},fun n => if n < 2 then equation else tree input⟩
def snap : Snapshot Nat machine.language := ⟨Fin.val,Fin.val_injective⟩
def offered (i : Nat) : Receipt Nat := ⟨i,i,2,[0],lhs,rhs,redex,[("y",ff_)],ff_,result⟩

theorem held : snap.Held st := by
  intro i
  change Fin 2 at i
  fin_cases i <;> exact ⟨by decide,rfl⟩

private theorem separate : ∀ i, snap.occurrence i ≠ 2 := by
  change ∀ i : Fin 2, i.val ≠ 2
  exact fun i => Nat.ne_of_lt i.isLt

set_option maxRecDepth 8192 in
private theorem rows (i : Fin 2) : issueOne machine snap st 2 input i = [offered i] := by
  have guard_ := data_guard (by decide : 2 ∈ st.live) (rfl : st.label 2 = tree input) separate
  have row := (designated_iff snap st i lhs rhs).mpr (show _ from by
    fin_cases i <;> exact ⟨by decide,rfl,rfl⟩)
  unfold issueOne
  rw [ite_eq_left guard_,row]
  let slot : Control.Declaration.Slot Control.TermView.ofPattern := ⟨"And",0,[],[redex]⟩
  have licensed : Control.Declaration.Licensed (d := machine.spec.declaration) slot := by
    refine ⟨rfl,?_⟩
    intro j lt; exact False.elim (Nat.not_lt_zero _ lt)
  let ctx : Mettapedia.Machines.Refocusing.Context machine.spec.declaration.signature () () := .cons .nil ⟨slot,licensed⟩
  have ready : machine.spec.declaration.Ready redex := (Control.Declaration.ready_iff (d := machine.spec.declaration) (t := redex)).mpr (by decide_cbv)
  let focus : machine.spec.declaration.signature.Redex () := ⟨redex,ready,by decide_cbv⟩
  have choose : machine.spec.declaration.decompose () input = .redex ctx focus :=
    (machine.spec.declaration.unique machine.admitted.strategy.wellFormed ()).redex ctx focus
  rw [choose]
  have yes : instances lhs rhs redex = [([("y",ff_)],ff_)] := by decide_cbv
  change (instances lhs rhs redex).map _ = _
  rw [yes]
  rfl

set_option maxRecDepth 8192 in
theorem two_receipts : issue machine snap st 2 input = [offered 0,offered 1] := by
  change (List.flatMap (fun i : Fin 2 => issueOne machine snap st 2 input i) (List.finRange 2)) = _
  rw [show List.finRange 2 = [(0 : Fin 2),1] by decide]
  simp [rows]

theorem two_firings (i : Fin 2) :
    let r := offered i
    let out := r.published st
    commit? machine snap st 2 input r (fun _ => true) = some out ∧
    Interchange.Ready ClosedValues.ground (Hosting.EvaluationContexts.licence machine.spec.declaration) [] st r.prepared ∧
    Fires (E := Extensions.identity.{0,0,0,0} ClosedValues.ground) (.parts (Hosting.EvaluationContexts.licence machine.spec.declaration) r.code) ClosedValues.ground
      (Interchange.state () [] st) (Interchange.state () ([] ++ Interchange.contribution ClosedValues.ground (Hosting.EvaluationContexts.licence machine.spec.declaration) st r.prepared.event) out) (fun _ => true) ∧
    snap.Held out ∧ out.label 2 = tree result ∧ out.label 3 = tree input := by
  let r := offered i
  obtain ⟨ord,fo⟩ := (ordinarySourceCheck_iff machine.language).mp (by decide_cbv)
  have mem : r ∈ issue machine snap st 2 input := by rw [two_receipts]; fin_cases i <;> simp [r]
  have use := (issued_all_iff machine ord fo Engine.RelationEnv.empty snap st 2 input r held (by decide) rfl separate).mp mem
  have done_ := (commit_iff_use machine ord fo Engine.RelationEnv.empty snap st 2 input r (fun _ => true) (r.published st) held (by decide) rfl separate).mpr ⟨use,rfl,rfl⟩
  have physical := commit_fires ord fo Engine.RelationEnv.empty held (by decide : 2 ∈ st.live) rfl separate done_ [] (fun _ mem => nomatch mem)
  exact ⟨done_,physical.1,physical.2.1,physical.2.2,rfl,rfl⟩

theorem wrong_source_id :
    commit? machine snap st 2 input {offered 0 with declaration := 1} (fun _ => true) = none := by
  unfold commit?; rw [two_receipts]; decide +kernel

theorem removed_declaration :
    commit? machine snap {st with live := st.live.erase 0} 2 input (offered 0) (fun _ => true) = none :=
  stale_refused _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl (by decide))))

theorem modified_root :
    commit? machine snap ((offered 0).published st) 2 input (offered 0) (fun _ => true) = none := by
  apply stale_refused; right; left
  change tree result ≠ tree input
  exact fun eq => (by decide : result ≠ input) (EvaluationMetagraphValues.tree_injective eq)

theorem vetoed :
    commit? machine snap st 2 input (offered 0) (fun _ => false) = none := by
  unfold commit?
  rw [two_receipts,ite_eq_left (List.mem_cons_self (a := offered 0))]
  rfl

/-- Equal equation contents issue the same literal clause. Its physical
read distinguishes the two declarations; the written value cannot. -/
theorem equal_clause_distinct_event :
    (offered 0).code = (offered 1).code ∧ (offered 0).answer = (offered 1).answer ∧
    (offered 0).prepared.event.selection.read ≠ (offered 1).prepared.event.selection.read :=
  ⟨rfl,rfl,by decide⟩

def ignored := {offered 0 with path := [1],result := both redex ff_}

/-- An unguarded literal can replace the other equal redex. The source
strategy can authorize only the first operand in this configuration. -/
theorem unguarded_later_operand :
    Fires (E := Extensions.identity.{0,0,0,0} ClosedValues.ground) (.parts RulePositions.anywhere ignored.code)
      ClosedValues.ground (Interchange.state () [] st)
      (Interchange.state () [(tree redex,tree redex),(equation,equation)] (ignored.published st)) (fun _ => true) ∧
    commit? machine snap st 2 input ignored (fun _ => true) = none := by
  constructor
  · have edit : Edit (st.label 2) [1] (tree ff_) (tree (both redex ff_)) :=
      (replace_exact _ _ _ _).mp rfl
    exact ScopedTransferFiring.publish st (0,[]) (2,[1]) equation (tree redex) (tree ff_) (tree (both redex ff_))
      RulePositions.anywhere [] (fun _ => true) (fun _ hx => nomatch hx) (by decide) (by decide) (by decide) rfl rfl edit rfl
  · unfold commit?
    rw [two_receipts]
    decide +kernel

/-- After removal of the first declaration the unlabelled target clause can
still read the second one, even when the permitted write is exactly the
original destination. Replaying the first receipt nevertheless fails. -/
theorem removed_id_value_still_available :
    let remaining := {st with live := st.live.erase 0}
    let r := offered 0
    Fires (E := Extensions.identity.{0,0,0,0} ClosedValues.ground) (.parts (Hosting.EvaluationContexts.licence machine.spec.declaration) r.code)
      ClosedValues.ground (Interchange.state () [] remaining)
        (Interchange.state () [(tree redex,tree redex),(equation,equation)] (r.published remaining)) (writeAt r.destination) ∧
      commit? machine snap remaining 2 input r (writeAt r.destination) = none := by
  intro remaining r
  have edit : Edit (remaining.label 2) [0] (tree ff_) (tree result) := (replace_exact _ _ _ _).mp rfl
  have readAt : RulePositions.probe (Hosting.EvaluationContexts.licence machine.spec.declaration) (remaining.label 2) [0] = some (tree redex) := by
    have shape := (ordinarySourceCheck_iff machine.language).mp (by decide_cbv)
    have mem : offered 0 ∈ issue machine snap st 2 input := two_receipts ▸ List.mem_cons_self
    obtain ⟨i,u⟩ := (issued_all_iff machine shape.1 shape.2 Engine.RelationEnv.empty snap st 2 input (offered 0) held (by decide) rfl separate).mp mem
    exact u.geometry.2.2.2.2.2.1
  constructor
  · exact ScopedTransferFiring.publish remaining (1,[]) (2,[0]) equation (tree redex) (tree ff_) (tree result)
      (Hosting.EvaluationContexts.licence machine.spec.declaration) [] (writeAt r.destination) (fun _ hx => nomatch hx)
      (by decide) (by decide) (by decide) rfl readAt edit rfl
  · exact stale_refused _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl (by decide))))

#print axioms removed_id_value_still_available
#print axioms unguarded_later_operand
#print axioms two_firings
end Mettapedia.GSLT.Compilation.EvaluationStoredEquation.Controls
