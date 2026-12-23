module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.ConsultDecisions
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Examples

/-!
# An unchanged execution can lose a comparison

A held expert offers an ineligible 99, an eligible 4 and an eligible 2.
A different expert may later offer an eligible 9. The original 4 still
has the very same execution record then. A local comparison in its own
queue and a comparison across both queues make different choices.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Consult.Trials

open Examples (X Tm)
open Worlds.Packages (extend)
open Decisions
open LocalProgram (execute consistent evaluate Event best)
open Bindings.Search (Trace Valid Last)

def denied : Offer := ⟨7,false,99⟩
def first : Offer := ⟨8,true,4⟩
def second : Offer := ⟨9,true,2⟩
def late : Offer := ⟨10,true,9⟩
def roster := [denied,first,second]
abbrev before : World Tm := WorldAt PUnit.unit roster []
abbrev after : World Tm := WorldAt PUnit.unit roster [late]
abbrev remote : Args := (0,2,3)

def initial := offer X PUnit.unit roster [] first (by decide) rfl
def weaker := offer X PUnit.unit roster [] second (by decide) rfl
def surviving := offer X PUnit.unit roster [late] first (by decide) rfl

def winner := best (extend X Row) (consistent (extend X Row)) (D X) (pricing X 1)
  (sameRequest X)

theorem own_queue :
    winner.allows initial ∧ ¬ winner.allows weaker ∧ winner.allows surviving := by
  refine ⟨(winner_iff ..).mpr ?_, fun h => ?_, (winner_iff ..).mpr ?_⟩
  · intro p mem
    simp [roster] at mem
    rcases mem with rfl|rfl|rfl <;> decide
  · have le := (winner_iff ..).mp h first (by decide) rfl
    exact (by decide : ¬ first.priority ≤ second.priority) le
  · intro p mem
    simp [roster] at mem
    rcases mem with rfl|rfl|rfl <;> decide

theorem excluded :
    ¬ ∃ e : Event (D X) before, e.input = arg ∧ evaluate (D X) before (pricing X 1) e = 99 := by
  rintro ⟨e,caller,high⟩
  obtain ⟨o,m,ok,rfl⟩ := classified X PUnit.unit roster [] e caller
  rw [strength] at high
  simp [roster] at m
  rcases m with rfl|rfl|rfl
  · cases ok
  · cases high
  · cases high

def lateTrace := (results X after remote).head (by decide +kernel)

def challenger : Event (D X) after :=
  ⟨PUnit.unit,remote,_,_,issued X after (args := remote)
    (show lateTrace ∈ results X after remote from List.head_mem _)⟩

theorem offered : (A X).allows challenger ∧ evaluate (D X) after (pricing X 1) challenger = 9 := by
  constructor
  · change (report X PUnit.unit remote (late,none)).Legal after ∧ _
    refine ⟨?_,PUnit.unit,(extend X Row).id PUnit.unit,fun _ e => nomatch e⟩
    unfold Change.Legal
    decide +kernel
  · rfl

theorem away (e : Event (D X) before) (caller : e.input = remote) : False := by
  rcases e with ⟨⟨⟩,inp,events,c,run⟩
  change inp = remote at caller
  subst inp
  obtain ⟨t,v,_⟩ := (Adaptive.exact ((desk X 1).language.meaning before)
    (body (Data Tm PUnit.unit) (Edit Tm _ PUnit.unit)) (PUnit.unit,remote) events c).mp run
  have found := (checked X before remote t).mpr v
  have no : results X before remote = [] := by rfl
  rw [no] at found
  exact List.not_mem_nil found

def both (s : World Tm) (f g : Event (D X) s) :=
  f.input.1 = g.input.1 ∧ (g.input = arg ∨ g.input = remote)

def joint := best (extend X Row) (consistent (extend X Row)) (D X) (pricing X 1) both

theorem lost_priority :
    initial.log = surviving.log ∧ (A X).allows surviving ∧
    joint.allows initial ∧ ¬ joint.allows surviving := by
  refine ⟨rfl,own_queue.2.2.1,⟨own_queue.1.1,?_⟩,?_⟩
  · rintro e ok ⟨_,here|there⟩
    · exact own_queue.1.2 e ok (Eq.symm here)
    · exact (away e there).elim
  · intro win
    have denied := win.2 challenger offered.1 ⟨rfl,Or.inr rfl⟩
    exact denied (by decide +kernel)

def via : World Tm := start PUnit.unit (.refer 2) [late]

theorem real_referral :
    let t := referral X PUnit.unit [late] late
    t ∈ results X via arg ∧ (log via arg t).length = 6 ∧
      (Last (body _ _) t).selection.read = [1,2] ∧
      (Last (body _ _) t).produce = [.inr (.posted late)] := by
  refine ⟨(referral_iff ..).mpr ⟨late,by simp,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem unreachable :
    let empty : World Tm := start PUnit.unit (.refer 2) []
    results X empty arg = [] ∧
    results X (start PUnit.unit (.expert [denied]) [late]) arg = [] := by exact ⟨rfl,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Consult.Trials
