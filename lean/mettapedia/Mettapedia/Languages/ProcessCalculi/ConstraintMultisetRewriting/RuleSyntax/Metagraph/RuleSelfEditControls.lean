module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundLiveDispatcher
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleHistory

/-! # A stored rule changes a proper part of another stored rule
There are two equal code occurrences on entry. The editor changes only
one, at the selected production's first member; the next invocation
reads the new body. A denied code read is independent of permission to
write data. A two-destination refusal returns no successor. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleSelfEditControls
open GroundLiveDispatcher Publication RulePositions RuleDomains RuleData RuleDomains.ClosedValues
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
def old : Tree := .leaf [false]
def new_ : Tree := .leaf [true]
def seed : Tree := .leaf [false,true]
def literalRule (l r : Tree) : Clause Unit := ⟨⟨(),⟨[l],[],[],[],[r]⟩,[]⟩,[.atTake 0],[],[]⟩
def editor := literalRule old new_
def worker := literalRule seed old
def updated := literalRule seed new_
def initial : State T Nat := ⟨(),[],{0,1,2,3},fun
  | 0 => (clause unit).write editor
  | 1 | 3 => (clause unit).write worker
  | _ => seed⟩

/-- Only tops plus the output slot of a clause and member zero of that
vector are needed for this control; data-space policy is language-owned. -/
def policy : Policy := fun label _ i => (label == tag && i == 5) || (label == [] && i == 0)
def replaceAt (a : Address Nat) : Request Nat := ⟨⟨[.site a],[],[.output a]⟩,[],[]⟩
def editAddress : Address Nat := (1,[5,0])
def code (i : Nat) : Address Nat := (i,[])
def access (_ : Address Nat) := true
def grant (_ : Write Nat) := true

def execute (src : Nat) (r : Request Nat) (s : State T Nat) :=
  run? (RuleHistory.self s) access (code src) policy none grant s r
def middle : State T Nat := ⟨(),[(old,old)],initial.present,
  Function.update initial.label 1 ((clause unit).write updated)⟩
def result (src : Nat) : Option Tree :=
  (execute 0 (replaceAt editAddress) initial).bind fun m =>
    (execute src (replaceAt (code 2)) m).map (fun t => t.label 2)

private theorem current {s : State T Nat} {n : Nat} {c : Clause Unit}
    (live : n ∈ s.present) (read : s.label n = (clause unit).write c) (r : Request Nat) :
    execute n r s = issueClause? policy none grant s c r := by
  have found : LiveRuleDispatch.read? unit (RuleHistory.self s) access (code n) = some c :=
    (LiveRuleDispatch.read_exact ..).mpr ⟨rfl,by simp [Store.read,RuleHistory.self,code,live,part?,read]⟩
  simp [execute,run?,found]

/-- Selection keeps both distinct addresses; there is no label-based
deduplication and no obligation to enumerate all code in the space. -/
theorem duplicate_selection :
    LiveRuleDispatch.entries unit (RuleHistory.self initial) access [code 1,code 3] =
      [(code 1,worker),(code 3,worker)] := by
  have found (i : Nat) (live : i ∈ initial.present) (eq : initial.label i = (clause unit).write worker) :
      LiveRuleDispatch.read? unit (RuleHistory.self initial) access (code i) = some worker :=
    (LiveRuleDispatch.read_exact ..).mpr ⟨rfl,by simp [Store.read,RuleHistory.self,code,live,part?,eq]⟩
  simp [LiveRuleDispatch.entries,found 1 (by decide) rfl,found 3 (by decide) rfl]

private theorem editor_passes : allowed policy none initial editor (replaceAt editAddress) = true := by decide +kernel

theorem edits_one_code : execute 0 (replaceAt editAddress) initial = some middle := by
  rw [current (c := editor) (by decide) rfl,issueClause?,ite_eq_left editor_passes]
  rfl

theorem latest_only_at_chosen_occurrence : result 1 = some new_ ∧ result 3 = some old := by
  have yes (v : Tree) (h : allowed policy none middle (literalRule seed v) (replaceAt (code 2)) = true) :
      (issueClause? policy none grant middle (literalRule seed v) (replaceAt (code 2))).map (fun s => s.label 2) = some v := by
    rw [issueClause?,ite_eq_left h]; rfl
  have last (i : Nat) (v : Tree) (live : i ∈ middle.present) (read : middle.label i = (clause unit).write (literalRule seed v))
      (admit_ : allowed policy none middle (literalRule seed v) (replaceAt (code 2)) = true) : result i = some v := by
    unfold result; rw [edits_one_code]
    change (execute i _ middle).map (fun s => s.label 2) = _
    rw [current live read]; exact yes v admit_
  exact ⟨last 1 _ (by decide) rfl (by decide +kernel),last 3 _ (by decide) rfl (by decide +kernel)⟩

theorem denied_code_read :
    run? (RuleHistory.self initial) (fun a => a.1 != 1) (code 1) policy none grant initial (replaceAt (code 2)) = none := rfl

def splitRule : Clause Unit :=
  ⟨⟨(),⟨[],[seed],[],[],[old,new_]⟩,[]⟩,[.fresh,.fresh],[],[]⟩
def splitRequest : Request Nat := ⟨⟨[],[.site (code 2)],[.site (code 4),.site (code 5)]⟩,[],[]⟩
def splitBank := FixedRuleReflection.bank unit [splitRule]
def publishTwo (can : Write Nat → Bool) := run? splitBank access (code 0) top none can initial splitRequest

theorem late_write_denial :
    (publishTwo grant).isSome ∧ (publishTwo (fun w => w.address.1 != 5)).isNone := by decide +kernel

/-- Reading a code occurrence is not an implicit linear take. This clause
matches its own first take pattern as data and replaces that pattern. The
new body is read on a later call; the current call finishes under the old
one, with the original occurrence and every sibling still present. -/
def selfPolicy : Policy := fun label _ i => (label == tag && (i == 1 || i == 5)) || (label == [] && i == 0)
def nextEditor := literalRule new_ new_
def rewriteSelf := run? (RuleHistory.self initial) access (code 0) selfPolicy none grant initial (replaceAt (0,[1,0]))

theorem self_changes_its_premise :
    rewriteSelf = some (⟨(),[(old,old)],initial.present,Function.update initial.label 0 ((clause unit).write nextEditor)⟩ : State T Nat) := by
  have body : LiveRuleDispatch.read? unit (RuleHistory.self initial) access (code 0) = some editor :=
    (LiveRuleDispatch.read_exact ..).mpr ⟨rfl,rfl⟩
  have ok : allowed selfPolicy none initial editor (replaceAt (0,[1,0])) = true := by decide +kernel
  unfold rewriteSelf run?; rw [body,Option.bind_some,issueClause?,ite_eq_left ok]; rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleSelfEditControls
