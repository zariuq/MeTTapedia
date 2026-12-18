module

public import Mettapedia.GSLT.Compilation.Correctness.GuardedRuleMaps
public import Mettapedia.GSLT.Compilation.Correctness.OpenHeadMaps

/-!
# Operational interpretation of a replacement at a parameterized head

For a head of distinct parameters, a named permutation admits a
single operational reading at the translated rule. An instance need
not arrive with a prescribed order of bindings. The matcher recovers
the corresponding pairs, including for open values. The proof covers
right sides containing binding, substitution and repeated parameters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term)
open AuthoredStages.HeadRule (Shape run run_iff passes passes_iff)

variable {t : RewriteRule}

theorem shaped (a : Shape t) : ∃ h, AuthoredStages.HeadRule.read t = some h := by
  have names (xs : List String) :
      (xs.map Pattern.fvar).mapM (fun x => match x with | .fvar y => some y | _ => none) = some xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.mapM_cons,ih];rfl
  unfold AuthoredStages.HeadRule.read
  simp only [a.head,Option.bind_eq_bind]
  erw [names a.parameters,Option.bind_some]
  split
  · exact ⟨_,rfl⟩
  · rename_i bad
    exact (bad ⟨rfl,a.distinct,a.bindings,a.premises,a.scope,a.closed⟩).elim

def guarded (a : Shape t) : Guarded.Shape t :=
  ⟨a.operator,a.parameters,a.head,a.distinct,a.bindings,by rw [a.premises];rfl⟩

theorem plain (a : Shape t) (x : Pattern) : Guarded.endpoint t x = run t x := by
  unfold Guarded.endpoint Guarded.run run
  rw [a.premises]
  cases Inputs.schematic.matchLeft t x with
  | nil => rfl
  | cons bs tail =>
    cases tail with
    | nil =>
      dsimp only
      cases ruleReduct? t bs .schematic <;> rfl
    | cons => rfl

namespace Image

variable {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)

def head (named : namedArguments? old new) (a : Shape t) : Shape (r.clause t) :=
  let b := Guarded.change r named (guarded a)
  Shape.mk b.operator b.parameters b.left b.distinct b.bindings
    (by simp [clause,a.premises])
    (r.scope named _ _ a.scope) (r.noRest named _ a.closed)

include named

theorem at_arguments (a : Shape t) (xs : List Pattern) (len : xs.length = a.parameters.length) :
    run (r.clause t) (term r.action (.apply a.operator xs)) =
      (run t (.apply a.operator xs)).map (term r.action) := by
  rw [← plain a,← plain (r.head named a)]
  exact Guarded.at_parameters r named (guarded a) xs len

theorem applied (a : Shape t) {x y : Pattern} (yes : run t x = some y) :
    run (r.clause t) (term r.action x) = some (term r.action y) := by
  obtain ⟨bs,matchAt,_⟩ := (run_iff a _ _).mp yes
  obtain ⟨xs,rfl,len⟩ := a.inputs matchAt
  rw [r.at_arguments named a xs len,yes]
  rfl

theorem checked (a : Shape t) : passes r.action t (r.clause t) :=
  passes_iff.mpr ⟨shaped a,shaped (r.head named a),fun _ _ => r.applied named a⟩

theorem replaced {declared : List (String × Nat)} (a : Shape t) (t' : RewriteRule)
    (hOld : (old.label, old.params.length) ∈ declared)
    (ok : InterpretationAgreement.RuleArityWF declared t)
    (hSpec : InterpretationAgreement.specRewriteRule r t = some t') :
    passes r.action t t' := by
  rw [← (r.clause_eq t t' hOld ok hSpec).1]
  exact r.checked named a

#print axioms at_arguments
#print axioms replaced

end Image
end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
