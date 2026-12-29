module

public import Mettapedia.OSLF.Syntax.ProcDeliveryRequirements
public import Mettapedia.OSLF.Syntax.ProcCompatibility

/-!
# Delivery, equality tests and scope boundaries

The same continuation can receive a name or reject a datum when its
channel is needed. A second use checks equality of occurrences across
clauses. The tests exercise the real match, including its refusal paths.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ProcMigration

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene


namespace DeliveryExamples

def clauses : List JoinClause := [
  ⟨left,.tuple [.bind 4,.bind 7]⟩, ⟨left,.bind 7⟩, ⟨right,.bind 8⟩]

def body : Proc := .send (.var 4) (.tuple [.var 7,.var 8,.var 7,.var 4])

def messages (address repeatValue : Data) : List (Name × Data) :=
  [(left,.tuple [address,firstMsg]), (left,repeatValue), (right,secondMsg)]

def packet (address repeatValue : Data) (r : Proc) :=
  Proc.par ((messages address repeatValue).map (fun m => Proc.send m.1 m.2) ++ [r])

def sent : Proc := .send freshOne (.tuple [firstMsg,secondMsg,firstMsg,.name freshOne])

def good : Subst := [(4,.name freshOne),(7,firstMsg),(8,secondMsg)]

theorem distinct_roles : (compileBody body).inputs =
    [(.channel,4),(.datum,7),(.datum,8),(.datum,4)] := by decide +kernel

theorem matching :
    matchJoinMessages clauses (messages (.name freshOne) firstMsg) = some good := by rfl

theorem delivered : joinBodyAfterMessages clauses (messages (.name freshOne) firstMsg) body =
    some sent := by
  rw [joinBodyAfterMessages,matching]
  simp [checkedSubstProc,body,substProc_send,
    substName,substData,lookup,procWF,dataWF,nameWF,dataListWF,good,sent,freshOne,firstMsg,secondMsg]

theorem three_inputs :
    firstStep (packet (.name freshOne) firstMsg (.join clauses body)) = some sent ∧
    firstStep (packet (.name freshOne) firstMsg (.pjoin clauses body)) =
      some (.par [.pjoin clauses body,sent]) :=
  ⟨firstStep_complete (.joinComm delivered),firstStep_complete (.pjoinComm delivered)⟩

theorem three_intrinsic :
    next (packet (.name freshOne) firstMsg (.join clauses body)) =
      some (output (.op (.freshN 1) .nil)
        (tuple [.op (.atomD "first") .nil,.op (.atomD "second") .nil,
          .op (.atomD "first") .nil,nameD (.op (.freshN 1) .nil)])) := by
  rw [next_exact,three_inputs.1]
  rfl

theorem unequal_occurrences :
    matchJoinMessages clauses (messages (.name freshOne) secondMsg) = none ∧
    firstStep (packet (.name freshOne) secondMsg (.join clauses body)) = none :=
  ⟨rfl,rfl⟩

theorem missing_channel :
    (compileBody body).missing [(4,hello),(7,firstMsg),(8,secondMsg)] = some (.channel,4) := by
  decide +kernel

theorem atom_refused :
    firstStep (packet hello firstMsg (.pjoin clauses body)) = none := by
  have mismatch : matchJoinMessages clauses (messages hello firstMsg) =
      some [(4,hello),(7,firstMsg),(8,secondMsg)] := by rfl
  simp [packet,firstStep,rootMatch,parallelMatch,RootAction.perform,decode_sends,mismatch,
    (failure_at missing_channel).2.2]

theorem no_extra_components :
    firstStep (.par [.send left hello,.nil,.join [⟨left,.wild⟩] .nil]) = none := rfl

theorem empty_join : firstStep (.par [.join [] .nil]) = some .nil := by
  apply firstStep_complete
  apply Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Step.joinComm (messages := [])
  simp [joinBodyAfterMessages,matchJoinMessages,checkedSubstProc,substProc_nil,procWF]

def quotedBody (x : ℕ) :=
  Proc.fresh x (.par [.quote (.send (.var x) (.var 0)),.send (.var x) (.var 0)])

theorem lexical_but_opaque :
    (compileBody (quotedBody 1)).inputs = [(.quotedDatum,0),(.datum,0)] ∧
    (compileBody (quotedBody 1)).missing [(0,hello)] = some (.quotedDatum,0) ∧
    (compileBody (quotedBody 0)).inputs = [] := by decide +kernel

theorem lexical_rename :
    (Scope.translate [1,0]).process (substProc capturingSubst receiverBindingOne) =
      (Scope.translate [1,0]).process (substProc capturingSubst receiverBindingTwo) := by
  have seen : (toProc [1,0] (substProc capturingSubst receiverBindingOne)).isSome := by
    rw [substProc_freshens]; rfl
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp seen
  exact (extends_process ht).trans (extends_process (substProc_respects_alpha.1.symm.trans ht)).symm

theorem freshens_without_capture :
    (((compileBody receiverBindingOne).apply ((Scope.translate [1,0]).after capturingSubst)).map
      (countVar (Var.zero : Var (ctxOf [1,0]) PSrt.dat))) = some 1 := by
  have seen : (toProc [1,0] (substProc capturingSubst receiverBindingOne)).isSome := by
    rw [substProc_freshens]; rfl
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp seen
  rw [substitution_exact,extends_process ht,← ht]
  exact substProc_respects_alpha.2

end DeliveryExamples

end Mettapedia.OSLF.Binding.ProcMigration
