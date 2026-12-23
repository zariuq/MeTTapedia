module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedReceiptIdentity
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedJudgmentTransport

/-!
# Proof identity before and after a new justification appears

The proof formerly at position six is now at position nine. The answer
at six still satisfies the query. Its hypothetical premise now cites
the other occurrence of the very same assumption.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open Mettapedia.TypeTheory.JudgmentDerivation (interpret)
open AuthoredStages.Derived.Ordered
open Phase (framework batch provider stage)

def saved : Origin := ⟨6,alternative⟩
def previous := shift.origin saved
def current : Origin := ⟨9,shift.send alternative⟩
def rival : Origin := ⟨6,shift.send (submit 2 a 1 0 0)⟩

def mutations : List Receipt :=
  let args := z a
  let ks := [leaf 0,.hyp 0,leaf 1]
  [.rule 2 args [leaf 0,.hyp 0], .rule 2 args [leaf 0,leaf 1,.hyp 0],
   .rule 2 args [leaf 0,.hyp 2,leaf 1], .rule 3 args ks, .rule 2 (z c) ks,
   .rule 2 (z (.bvar 0)) ks, .rule 2 [("other",0,a)] ks,
   .rule 2 args [leaf 0,.hyp 0,leaf 1,leaf 1], .hyp 0]

theorem refused :
    mutations.map ((framework .start).check) = List.replicate 9 none := by
  kernel_reflexivity

theorem local_choices :
    (framework .start).inspect alternative = some (desc 2 1 1 0 a "valid") := by
  kernel_reflexivity

theorem two_derivations :
    let f := framework .start
    ∃ (j : f.J) (d e : f.Evidence (f.root j)), d ≠ e ∧
      f.replay (f.root j) selectedTree = some d ∧
      f.replay (f.root j) alternative = some e ∧
      JudgmentCalls.emit f.layout d ≠ JudgmentCalls.emit f.layout e := by
  intro f
  obtain ⟨j,d,conclusion,dChecked,_,first⟩ := (f.inspect_iff ..).mp inspected
  obtain ⟨k,e,other,eChecked,_,second⟩ := (f.inspect_iff ..).mp local_choices
  have same : (framework .start).conclude selectedTree =
      (framework .start).conclude alternative := by kernel_reflexivity
  obtain rfl := Option.some.inj (conclusion.symm.trans (same.trans other))
  have distinct : d ≠ e := by
    intro eq
    subst e
    have impossible := first.symm.trans second
    have pos := congrArg (fun vs : List Visit => (vs[2]?).map Visit.position) impossible
    exact absurd pos (show some (Sum.inl 0 : Nat ⊕ Nat) ≠ some (.inl 1) by decide)
  exact ⟨j,d,e,distinct,dChecked,eChecked,fun equal => distinct (JudgmentCalls.emit_injective _ equal)⟩

section
set_option maxHeartbeats 0

theorem earlier : (framework .start).cites (batch .start) Phase.start.target saved = true := by
  kernel_reflexivity

theorem carried_at : (framework .later).cites (batch .later) Phase.later.target previous = true := by
  have moved := transferred.1.cites earlier
  rw [Phase.carried] at moved
  exact moved

theorem moved_to_nine :
    (framework .grown).locations (batch .grown) Phase.grown.target (shift.send alternative) = [9] := by
  kernel_reflexivity

theorem rival_present :
    (framework .grown).cites (batch .grown) Phase.grown.target rival = true := by
  kernel_reflexivity

theorem no_stale_position :
    ¬ (framework .grown).cites (batch .grown) Phase.grown.target previous := by
  change ¬ (framework .grown).cites (batch .grown) Phase.grown.target ⟨6,shift.send alternative⟩
  rw [← Family.location_iff (i := 6) (p := shift.send alternative),moved_to_nine]
  decide

theorem relocated :
    (framework .grown).cites (batch .grown) Phase.grown.target current := by
  unfold current
  rw [← Family.location_iff (i := 9) (p := shift.send alternative),moved_to_nine]
  decide

theorem same_tuple :
    ((provider .grown).tuples "accepted" [c])[6]? = some [c] := by
  kernel_reflexivity

end

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example
