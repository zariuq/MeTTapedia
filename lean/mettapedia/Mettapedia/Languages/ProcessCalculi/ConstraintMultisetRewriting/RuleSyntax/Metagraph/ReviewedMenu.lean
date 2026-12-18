module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ReviewedTransfer
public import Mettapedia.GSLT.Dynamics.SupportCounts

/-!
# One capture for a menu of proposed explanations

The reference tries the original scoped transfer, extended by each
route's tests, against one entry state. The alternative runs the ordinary
transfer just once and filters paths at the assignment it found. Neither
side executes the proposals sequentially. In particular the theorem does
not authorize taking one occurrence twice or relaying a changed writer
decision across a pause.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Reviewed

open Mettapedia.OSLF.Binding
open ContextualFamily (Assignment)
open ScopedEncoding (Scope)
open Mettapedia.GSLT.Dynamics.LiveRoutes
open Mettapedia.GSLT.Dynamics.SupportProfiles
open Mettapedia.Machines.ReadOnlyQuery (run)
open Live (Q observed)

variable {S : Signature} {V O P : Type} {d : V → MetaArity S}
  {outer : O → Scope (ScopedRuleUse.Ext S d)}
  {I : Type} {View : I → Type} {N : Network View P}
  {a b : Sigma View} [LinearOrder P]

local notation "R" => ScopedOccurrences.Roots (S := ScopedRuleUse.Ext S d) outer

variable (ask : Assignment d d → P → Q (ScopedRuleUse.Ext S d) O Bool)
  (rule : Live.Rule S d O)
  [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O]

def policyFor (p : N.Path a b) : Review d O N a b := ⟨fun _ => p, ask⟩

def proposals (r : R) (menu : List (N.Path a b)) :=
  menu.filter fun p => (Live.attempt r (compile (policyFor ask p) rule)).isSome

def admittedBy (r : R) (e : Live.Entry S d O) (p : N.Path a b) :=
  (N.uses p).sort |>.all fun k => (run (observed r) (ask e.answer k)).answer

def once (r : R) (menu : List (N.Path a b)) :=
  match Live.attempt r rule with
  | none => []
  | some (e,_) => menu.filter (admittedBy ask r e)

theorem one_proposal (r : R) (p : N.Path a b) :
    (Live.attempt r (compile (policyFor ask p) rule)).isSome = true ↔
      ∃ (e : Live.Entry S d O) (next : R),
        Live.attempt r rule = some (e,next) ∧ admittedBy ask r e p = true := by
  have authorized (e : Live.Entry S d O) :
      admittedBy ask r e p = true ↔
        N.Traversable (current (policyFor ask p) r e.answer) p := by
    rw [Network.traversal]
    simp only [admittedBy,List.all_eq_true,Finset.mem_sort]
    exact ⟨fun h _ m => h _ m,fun h _ m => h m⟩
  constructor
  · intro h
    obtain ⟨⟨entry,next⟩,ok⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨⟨e,original,eq⟩,live⟩ :=
      (attempt_iff (policyFor ask p) rule r next entry.answer).mp ⟨entry,ok,rfl⟩
    exact ⟨e,next,(Live.attempt_exact ..).mpr original,
      (authorized e).mpr (by rw [eq]; exact live)⟩
  · rintro ⟨e,next,old,live⟩
    obtain ⟨entry,h,_⟩ := (attempt_iff (policyFor ask p) rule r next e.answer).mpr
      ⟨⟨e,(Live.attempt_exact ..).mp old,rfl⟩,(authorized e).mp live⟩
    exact Option.isSome_iff_exists.mpr ⟨_,h⟩

theorem once_exact (r : R) (menu : List (N.Path a b)) :
    once ask rule r menu = proposals ask rule r menu := by
  unfold once proposals
  cases h : Live.attempt r rule with
  | none =>
    symm
    apply List.filter_eq_nil_iff.mpr
    intro p _
    rw [one_proposal, h]
    simp
  | some pair =>
    obtain ⟨entry,out⟩ := pair
    apply List.filter_congr
    intro p _
    rw [Bool.eq_iff_iff, one_proposal, h]
    constructor
    · exact fun a => ⟨entry,out,rfl,a⟩
    · rintro ⟨e,n,eq,ok⟩
      cases eq
      exact ok

/-- The achieved footprint can be read from just the tokens present
in the menu, not the whole space or every possible permission. -/
def unavailable (r : R) (e : Live.Entry S d O) (ps : List (N.Path a b)) :=
  (tokens N.uses ps).filter fun k => (run (observed r) (ask e.answer k)).answer = false

theorem supported_proposals {r next : R} {e : Live.Entry S d O}
    (stored : Live.attempt r rule = some (e,next)) (ps : List (N.Path a b)) :
    proposals ask rule r ps = retain N.uses (unavailable ask r e ps) ps := by
  rw [← once_exact, once, stored, retain]
  apply List.filter_congr
  intro p h
  rw [Bool.eq_iff_iff,admittedBy,List.all_eq_true,decide_eq_true_eq,Finset.disjoint_left]
  simp only [Finset.mem_sort, unavailable, Finset.mem_filter]
  constructor
  · intro yes k used bad
    exact Bool.false_ne_true (bad.2.symm.trans (yes k used))
  · intro miss k used
    exact Bool.eq_true_of_not_eq_false fun failed =>
      miss used ⟨in_tokens N.uses h used,failed⟩

theorem any_proposal {r next : R} {e : Live.Entry S d O}
    (stored : Live.attempt r rule = some (e,next)) (ps : List (N.Path a b)) :
    0 < (proposals ask rule r ps).length ↔
      ∃ s ∈ basis N.uses ps, Disjoint s (unavailable ask r e ps) := by
  rw [supported_proposals ask rule stored, survives_iff, possible_iff]
  exact exists_congr fun _ =>
    and_congr_right' (Iff.trans (by rfl) Finset.disjoint_left.symm)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Reviewed
