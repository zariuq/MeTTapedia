module

public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.BagMemberCommunication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionPublication
import all Mathlib.Data.List.Sort

/-! # A nested COMM is one addressed firing, and duplicate sends are two witnesses
The example transmits an actual process to a continuation which drops its
bound name. A constant continuation would not test communication substitution.
A mismatched channel or two inputs alone do not fire. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.RhoCalculus.DirectBagControls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon)
open Mettapedia.OSLF.Framework.RedexPosition (plug)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax
open Metagraph
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open BagMemberCommunication Reduction

def zero := Pattern.apply "PZero" []
def chan := Pattern.apply "NQuote" [zero]
def other := Pattern.apply "NQuote" [output chan zero]
def aliasChan := Pattern.apply "NQuote" [.apply "PDrop" [chan]]
def payload := output chan zero
def body := Pattern.apply "PDrop" [.bvar 0]
def send_ := output chan payload
def receive := input chan body
def waiting := input other body

def reaction : Pattern → List Pattern
  | .collection .hashBag xs none => (outcomes xs).map par
  | _ => []

theorem two_senders :
    outcomes [send_,receive,send_] = [[payload,send_],[payload,send_]] := by decide +kernel

theorem channel_and_roles :
    outcomes [send_,waiting] = [] ∧ outcomes [receive,receive] = [] := by decide +kernel

def session_ := par [send_,receive]
def session := canon session_
def host := par [waiting,session]
def done_ := par [payload]
def result := par [waiting,done_]
def select_ := CollectionRoutes.Selector.member session_

theorem one_contraction : reaction session = [done_] := by decide_cbv

theorem choice : CollectionRoutes.Selects host [select_] [1] session := by
  apply CollectionRoutes.Selects.descend (v := session)
  · rfl
  · simp [select_,CollectionRoutes.permitted,host,par,session,Mettapedia.OSLF.MeTTaIL.CanonicalBags.canon_idempotent]
  · exact .here

theorem fires_in_rho : Nonempty (Reduces host result) := by
  have real (s t : Pattern) (h : t ∈ reaction s) : Nonempty (Reduces s t) := by
    unfold reaction at h
    split at h
    · obtain ⟨ys,hit,rfl⟩ := List.mem_map.mp h; exact source_step hit
    · cases h
  have inside := real session done_ (by rw [one_contraction]; exact .head _)
  obtain ⟨step⟩ := inside
  exact ⟨Reduces.par_any (before := [waiting]) (after := []) step⟩

theorem fires_in_transform :
    let data : Publication.Store Unit := ⟨{()},fun _ => wire host⟩
    ∃ path, CollectionWire.resolve host [1] = some path ∧
      RuleDomains.Fires (E := CollectionPublication.E) (.parts RulePositions.anywhere (CollectionPublication.program reaction))
        RuleDomains.ClosedValues.ground ⟨(),[],data.live,data.label⟩
        ⟨(),[(wire session,wire session)],data.live,Function.update data.label () (wire result)⟩ (fun _ => true) := by
  intro data
  obtain ⟨path,route,run⟩ := CollectionPublication.issue data [] (by intro _ mem; cases mem)
    reaction () (by decide +kernel) (host := host) (result := result) rfl choice
    (by rw [one_contraction]; exact List.mem_singleton_self done_) (by rfl) (fun _ => true)
  exact ⟨path,route,run rfl⟩

theorem nested_bag_set_sequence :
    let k := CollectionRoutes.Selector.member zero
    let inWrapper := fun kind => Pattern.apply "box" [.collection kind [zero,zero] none]
    (CollectionRoutes.scan (canon (inWrapper .hashBag)) [.field 0,k]).length = 2 ∧
    (CollectionRoutes.scan (canon (inWrapper .hashSet)) [.field 0,k]).length = 1 ∧
    CollectionRoutes.scan (canon (inWrapper .vec)) [.field 0,k] = [] ∧
    CollectionRoutes.scan (canon (inWrapper .vec)) [.field 0,.field 1] = [[0,1]] := by decide_cbv

end Mettapedia.Languages.ProcessCalculi.RhoCalculus.DirectBagControls
