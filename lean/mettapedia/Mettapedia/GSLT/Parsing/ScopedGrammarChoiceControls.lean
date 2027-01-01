module

public import Mettapedia.GSLT.Parsing.ScopedGrammarControls

/-!
# Distinguishing alias grouping and candidate choice

A grouped spelling and separate registrations can have different
internal counts while supporting exactly the same future observations.
By contrast, offering old alternatives after an override can turn a
correct dispatch into a different winning attempt. The examples below
also preserve the multiplicity of tied attempts in the active bucket.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Mettapedia.GSLT.Parsing.ScopedGrammar.Controls

theorem alias_counts :
    result [.add newer] (fun s => s.current.counts (("Term",450),.nonright)) = .inr 1 ∧
    result (Aliases.separate newer) (fun s => s.current.counts (("Term",450),.nonright)) = .inr 3 := by
  decide +kernel

theorem common_future (suffix : List Step) :
    (run megalodon (Megalodon.start "Term") (.add newer :: suffix)).map Machine.view =
      (run megalodon (Megalodon.start "Term") (Aliases.separate newer ++ suffix)).map Machine.view :=
  Aliases.fusion ..

theorem aliases_fail_together (suffix : List Step) :
    let colliding := op "a" .pre 188 "fresh" ["b","fun","forall"]
    (run megalodon (Megalodon.start "Term") (Aliases.separate colliding ++ suffix)).map
      Machine.view = .error (.binderName "fun") := by
  intro colliding
  rw [← Aliases.fusion]
  have no : error megalodon (Megalodon.start "Term").current.observe colliding =
      some (.binderName "fun") := by unfold colliding; decide +kernel
  rw [refused_declaration no]
  rfl

namespace Attempts

open ParserAttemptSelection (Attempt select)

abbrev Candidate := Attempt String
def a : Candidate := ⟨7,true,2,"first"⟩
def b : Candidate := ⟨7,true,2,"second"⟩
def stale : Candidate := ⟨10,true,2,"displaced"⟩

def old : Declaration String Candidate :=
  ⟨"Expr","operator",[],⟨.operator .pre 300,[stale]⟩⟩

def fresh : Declaration String Candidate :=
  ⟨"Expr","operator",[],⟨.operator .pre 450,[a,b,a]⟩⟩

def initial : Machine String Candidate := ⟨Stacks.blank,[]⟩
def table := (initial.add old).add fresh

def requestAt : KeyedParserDispatch.Request String :=
  ⟨"Expr",.leading,.atom "operator",.symbol,"identifier"⟩

theorem installed : run megalodon initial [.add old,.add fresh] = .ok table := by
  have one : error megalodon initial.current.observe old = none := by decide +kernel
  have two : error megalodon (initial.add old).current.observe fresh = none := by decide +kernel
  rw [declared one,declared two]
  rfl

/-- An incorrect dispatch retaining every version of the key. -/
def allVersions := (table.current.buckets (old.key "operator")).flatMap Bucket.alternatives

theorem ordered :
    Latest.found table 550 requestAt = [a,b,a] ∧ allVersions = [a,b,a,stale] ∧
    Latest.found table 351 requestAt = [] ∧
    Latest.found (initial.add old) 351 requestAt = [stale] := by
  decide +kernel

theorem ties :
    select (Latest.found table 550 requestAt) = [a,b,a] := by
  rw [ordered.1]
  apply List.filter_eq_self.mpr
  intro x present
  apply List.all_eq_true.mpr
  intro y other
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at present other
  rcases present with rfl | rfl | rfl <;> rcases other with rfl | rfl | rfl <;>
    exact decide_eq_true le_rfl

theorem incomplete :
    select (Latest.found table 550 requestAt) ≠ [a] ∧
    select (Latest.found table 550 requestAt) ≠ [a,b] := by
  rw [ties]
  exact ⟨nofun,nofun⟩

/-- Inclusion of all source candidates alone is insufficient. Here
every current occurrence survives, but a hidden rule goes farther
and wins under the same attempt selection policy. -/
theorem spurious :
    (Latest.found table 550 requestAt).Sublist allVersions ∧
    stale ∈ select allVersions ∧ stale ∉ select (Latest.found table 550 requestAt) := by
  rw [ties,ordered.1,ordered.2.1]
  refine ⟨List.sublist_append_left [a,b,a] [stale],?_,by decide +kernel⟩
  apply (ParserAttemptSelection.mem_select_iff ..).mpr
  refine ⟨by simp,fun x mem => ?_⟩
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact (ParserAttemptSelection.farther_dominates _ _ (by decide)).le
  · exact (ParserAttemptSelection.farther_dominates _ _ (by decide)).le
  · exact (ParserAttemptSelection.farther_dominates _ _ (by decide)).le
  · exact le_rfl

end Attempts
end Mettapedia.GSLT.Parsing.ScopedGrammar.Controls
