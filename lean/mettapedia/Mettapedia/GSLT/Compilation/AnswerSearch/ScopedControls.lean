module

public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopedCode
public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingAdequacy

/-!
# Controls for matching beneath a binder

The premise of the lambda rule introduces a variable and a local
typing assumption. The answer of that premise is matched at depth
one before the arrow type is returned to the caller.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.Controls

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Hosting.Premises
open ModedInferences
open ModedInferences.Examples
open Mettapedia.GSLT.Compilation.AnswerSearch.Stream

def language : Page typing where
  sites := [true,false]
  distinct := (by decide : ([true,false] : List Bool).Nodup)
  covers := by
    change ∀ s : Bool, s ∈ [true,false]
    decide

def tests : Tests typing where
  check _ _ _ := true
  correct := by
    intro s q v
    cases s <;> exact iff_of_true rfl trivial

def identityQuery : Question Op :=
  ⟨[], [], .node .lam (.cons 0 (.node .base .nil) (.cons 1 (.idx 0) .nil))⟩

def localType : Hypothesis (Term Op) := ⟨⟨.idx 0,point .base⟩,0⟩

def localQuestion (hs : List (Hypothesis (Term Op))) : Question Op :=
  ⟨[point .base], hs, .idx 0⟩

set_option maxRecDepth 8192 in
theorem identity_result :
    (run (language.equations tests) 2 identityQuery).report = .done [endo] := by
  rfl

theorem identity_complete :
    (language.equations tests).Returns .written identityQuery {endo} :=
  ⟨[endo],(end_iff ..).mpr ⟨2,identity_result⟩,rfl⟩

theorem only_identity_type (a : Term Op) :
    ModedInferences.Derives typing language.supplies identityQuery a ↔ a = endo := by
  rw [← language.completed tests typing_wellModed identity_complete]
  exact Multiset.mem_singleton

/-- Removing the hypothetical declaration loses the answer. No ambient
hypothesis is made permanent by an earlier call. -/
theorem lexical :
    (run (language.equations tests) 1 (localQuestion [localType])).report = .done [point .base] ∧
    (run (language.equations tests) 1 (localQuestion [])).report = .done [] :=
  ⟨rfl,rfl⟩

theorem duplicate_hypotheses :
    (language.equations tests).Returns .written (localQuestion [localType,localType])
      {point .base,point .base} :=
  ⟨[point .base,point .base],(end_iff ..).mpr ⟨1,rfl⟩,rfl⟩

theorem two_derivations :
    let q := localQuestion [localType,localType]
    Nat.card { t // CallReturn.Evaluation
      (program typing language.supplies) (.call q) (point .base) t } = 2 := by
  have two := duplicate_hypotheses
  rw [Page.equations,Page.definition_eq] at two
  exact ((language.count_named two (point .base)).2.symm.trans (by simp))

/-- Giving input/output arities alone does not determine the middle
point of a transitive inference. The declaration derives it while the
left-to-right matcher misses it. -/
theorem mode_is_needed :
    let q : Question Op := ⟨[],[],same (point .zero) (point .two)⟩
    ¬asked.WellModed ∧ ModedInferences.Derives (closing asked) links q (point .done) ∧
      ¬∃ log, CallReturn.Evaluation (program (closing asked) links) (.call q) (point .done) log :=
  ⟨asked_not_wellModed,asked_derives,asked_not_found _⟩

end Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.Controls
