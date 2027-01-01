module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIndexedRefusals
public import Mettapedia.GSLT.Compilation.Correctness.OrderedPortCongruence
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-!
# The two congruence occurrences of Down

Read the structural equations at the installed movement positions.
The pattern conversion calculus supports lifting the selected edge
through both constructors. The source movement record, both native
proofs and the displayed section action remain separate objects.
The flat pattern proof alone supplies no change of fibre.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Indexed

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Motion
open ModuleGrammar

open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern Equation)
open Engine (RelationEnv)
open DerivedContexts (OneHoleContext)
open AuthoredStages.Derived.Ordered.Native.Copying.Converting (Proof)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Identity (asked offered)

def laws (b : Bool) :=
  (theory b).source.sites.filterMap fun site =>
    match site.statement with
    | .movement m => m.ordinary?.bind Movements.structural
    | .inference _ => none

def downLaw : Equation := ⟨"Down",[],[],s z,z,none⟩

theorem same_law (b : Bool) : laws b = [downLaw] := rfl

def rule := Proof.raw 0 (s z) z

def atSucc : OneHoleContext := .apply "Succ" [] .hole []
def atTag : OneHoleContext := .apply "Tag" [] .hole []

def raised := Proof.under atSucc rule
def displayedProof := Proof.under atTag raised

theorem placed :
    raised = .infer (.edge [0] (s z) z (.raw 0 .forward [] [] [])) [.infer .nil []] ∧
    displayedProof = .infer (.edge [0,0] (s z) z (.raw 0 .forward [] [] [])) [.infer .nil []] :=
  ⟨rfl,rfl⟩

set_option maxHeartbeats 0
set_option maxRecDepth 70000

theorem checked (E : RelationEnv) (L : Syntax.LanguageDef.Source)
    (agrees : L.equations = laws true) :
    rule.verify E L (.conv (s z) z) ∧
    raised.verify E L (.conv (s (s z)) (s z)) ∧
    displayedProof.verify E L (.conv (t (s (s z))) (t (s z))) := by
  have original : rule.verify E L (.conv (s z) z) := by
    cases L
    simp only [same_law] at agrees
    subst_vars
    rfl
  have first := Proof.under_valid atSucc rule original
  exact ⟨original,first,Proof.under_valid atTag raised first⟩

theorem received :
    expression entry (n:=0) (fun _ => none) (s (s z)) = some offered ∧
    expression entry (n:=0) (fun _ => none) (s z) = some asked ∧
    expression entry (n:=0) (fun _ => none) (t (s (s z))) = some moved.before ∧
    expression entry (n:=0) (fun _ => none) (t (s z)) = some moved.after := by
  refine ⟨?_,?_,?_,?_⟩ <;> kernel_reflexivity

/-- Project the actual equation table of either selection. All
other fields of the supplied environment remain unchanged. -/
def layer (b : Bool) (L : Syntax.LanguageDef.Source) := {L with equations := laws b}

/-- Compile the selected Down record together with the displayed action.
The result contains one proof for
each occurrence, together with the full section receipt. -/
def issue (E : RelationEnv) (L : Syntax.LanguageDef.Source) (u : Term 0) :
    Option (tagFamily.Receipt [] offered asked × Proof × Proof) := do
  guard (rule.verify E L (.conv (s z) z))
  let r ← tagFamily.visit path u
  let first := Proof.under atSucc rule
  return (r,first,Proof.under atTag first)

theorem issue_iff (E : RelationEnv) (L : Syntax.LanguageDef.Source) (u : Term 0) :
    (issue E L u).isSome ↔
      rule.verify E L (.conv (s z) z) ∧ u = tag offered := by
  by_cases valid : rule.verify E L (.conv (s z) z)
  · simp [issue,valid]
    have eq : u = tag offered ↔ (tagFamily.visit path u).isSome :=
      (Section.domain tagFamily path u).symm
    rw [eq]
    cases tagFamily.visit path u <;> simp
  · simp [issue,valid]

theorem issue_sound {E : RelationEnv} {L : Syntax.LanguageDef.Source} {u : Term 0}
    {p q : Proof} {r : tagFamily.Receipt [] offered asked}
    (issued : issue E L u = some (r,p,q)) :
    r.path.origins = [equation true] ∧ r.before = u ∧ r.after = tag asked ∧
    p.verify E L (.conv (s (s z)) (s z)) ∧ q.verify E L (.conv (t (s (s z))) (t (s z))) ∧
    At (theory true) .nil u (value offered) ∧ At (theory true) .nil r.after (value asked) := by
  have valid := ((issue_iff ..).mp (Option.isSome_iff_exists.mpr ⟨_,issued⟩)).1
  simp only [issue,valid,guard,bind,pure,ite_true,Option.bind_some,Option.bind_eq_some_iff,
    Option.some.injEq,Prod.mk.injEq] at issued
  obtain ⟨r,hit,rfl,rfl,rfl⟩ := issued
  obtain ⟨same,input⟩ := (Section.visit_iff ..).mp hit
  have first := Proof.under_valid atSucc rule valid
  rw [← input,same]
  exact ⟨rfl,rfl,r.output,first,Proof.under_valid atTag _ first,r.typed⟩

/-- Compare with the result of compiling the selected Down record. -/
def compareAt (E : RelationEnv) (L : Syntax.LanguageDef.Source) (u v : Term 0)
    (p q : Proof) : Prop :=
  (issue E L u).map (fun r => (r.1.after,r.2)) = some (v,p,q)

theorem compare_iff (E : RelationEnv) (L : Syntax.LanguageDef.Source) (u v : Term 0)
    (p q : Proof) (agrees : L.equations = laws true) :
    compareAt E L u v p q ↔
      p = raised ∧ q = displayedProof ∧ u = tag offered ∧ v = tag asked := by
  have original := (checked E L agrees).1
  have exactIssue : issue E L (tag offered) = some (moved,raised,displayedProof) := by
    simp [issue,original,displayed_comparison.1,raised,displayedProof]
  constructor
  · intro ok
    obtain ⟨r,issued,_⟩ := Option.map_eq_some_iff.mp ok
    have same := ((issue_iff ..).mp (Option.isSome_iff_exists.mpr ⟨_,issued⟩)).2
    subst u
    unfold compareAt at ok
    rw [exactIssue,Option.map_some,Option.some.injEq] at ok
    simp only [Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl,rfl⟩ := ok
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    unfold compareAt
    rw [exactIssue]
    rfl

theorem alternative (E : RelationEnv) (L : Syntax.LanguageDef.Source) (agrees : L.equations = laws true) :
    let alt := displayedProof.reverse.reverse
    alt.verify E L (.conv (t (s (s z))) (t (s z))) ∧
    ¬ compareAt E L (tag offered) (tag asked) raised alt := by
  dsimp only
  rw [Proof.reverse_iff,Proof.reverse_iff,compare_iff _ _ _ _ _ _ agrees]
  exact ⟨(checked E L agrees).2.2,fun h => by cases h.2.1⟩

#print axioms checked
#print axioms received
#print axioms issue_sound
#print axioms compare_iff
#print axioms alternative

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Indexed
