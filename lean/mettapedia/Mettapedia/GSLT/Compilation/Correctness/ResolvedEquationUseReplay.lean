module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUseMatcher

/-! # Replay with a submitted substitution

The checker validates a concrete assignment against the actual matcher
including its guard return. At a finite level it tests this very
assignment and both endpoints at their object sorts. Every success
is conclusive, and every well-formed use is accepted eventually.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations.Use

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ScopedEquationExecution (Orientation)
open EquationFirings (Reading)
open TypedOccurrences (Typing)
open OpenTypingSearch (Test)
open OpenTypingSearch.Test (exactTest impossible)
open Control.FairOccurrenceEnumeration (Enumerates)
open EquationClosure (Theory)

abbrev Check (judge : Typing) := ∀ Γ p a, Test (judge Γ p a)

def runWith {holds : Tests} (perform : ∀ ts i o, Test (holds ts i o))
    (depth : Nat) (s t : Pattern) (reading : Reading) (d : Receipt) :
    Test (FiredWith holds depth s t reading d) := by
  cases reading <;> cases d <;> try exact impossible id
  · rename_i domain code i f
    unfold FiredWith
    exact (exactTest _).both ((exactTest _).both ((exactTest _).both
      ((perform code.tests i f).both (exactTest _))))
  · rename_i mode spec left ts right c f a
    unfold FiredWith
    refine (exactTest _).both ((exactTest _).both ((exactTest _).both
      ((perform ts _ f).both (Test.both ?_ (exactTest _)))))
    split <;> exact exactTest _

variable {notationLanguage l : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}
  (v : Visit notationLanguage R) (side : Orientation)
  {judge : Typing} (inspect : Check judge) (Γ : List TypeExpr)
  (s t : Pattern) (d : Receipt)

def replayWith {holds : TypedOccurrences.Formation → Tests}
    (perform : ∀ f ts i o, Test (holds f ts i o)) :
    Test (Selected v side judge Γ s t d holds) := by
  cases found : formation v side with
  | error msg => exact impossible (by rintro ⟨_,h,_⟩; rw [found] at h; contradiction)
  | ok f =>
    exact ((typed Γ inspect f s t d).both
      (runWith (perform f) Γ.length s t (v.compiled.atSide side) d)).via (by simp [Selected,found])

variable (env : Engine.RelationEnv) (lang : LanguageDef.Source)

def finish {T : Theory} (give : ScopedSearch.Supply)
    (covers : ∀ x, Enumerates (fun n => give n x) (T.r x)) (hints : List Pattern)
    (ts : List ScopedPremiseCorrespondence.ToTransform.Test) (ini last : Bindings) :
    Test (checks env lang T ts ini last) where
  run n := decide (last ∈ ConditionalSearch.finish (RelationReads.image env lang) hints give n ts ini)
  sound n ok := (ConditionalSearch.finished covers _ hints ts ini).sound n last (of_decide_eq_true ok)
  complete ok := by
    obtain ⟨i,later⟩ := (ConditionalSearch.finished covers _ hints ts ini).complete last ok
    exact ⟨i,fun n le => decide_eq_true (later n le)⟩

/-- This works with any enumeration of equivalence classes. In
particular, the conditional interpreter can use its own least closure. -/
def replayAt {T : Theory} (give : ScopedSearch.Supply)
    (covers : ∀ x, Enumerates (fun n => give n x) (T.r x)) :
    Test (Instance v side judge Γ s t d env lang T) :=
  (replayWith v side inspect Γ s t d (holds := fun _ => checks env lang T)
    (fun _ => finish env lang give covers [s,t])).via
    (selected_iff _ _ _ _ _ _ _ (src := fun _ => conditions env lang T)
      (fun _ => condition_tests env lang T))

def replay : Test (Instance v side judge Γ s t d env lang (equivalentSetoid env lang)) :=
  replayAt v side inspect Γ s t d env lang (ConditionalSearch.representatives [s,t] env lang)
    (ConditionalSearch.representatives_exact [s,t] env lang)

theorem succeeds {P : Prop} (test : Test P) : (∃ n, test.run n = true) ↔ P := by
  constructor
  · rintro ⟨n,h⟩
    exact test.sound n h
  · intro h
    obtain ⟨n,later⟩ := test.complete h
    exact ⟨n,later n le_rfl⟩

theorem replay_iff :
    (∃ n, (replay v side inspect Γ s t d env lang).run n = true) ↔
      ∃ (p : ConversionReads.Ports)
        (fire : ConversionReads.Firing lang Γ.length s t (v.compiled.atSide side) p),
        receipt fire = d ∧ p.available env lang (equivalentSetoid env lang) ∧
        Formed v side judge Γ s t (receipt fire) :=
  (succeeds _).trans (instance_iff ..)

variable (notationLanguage R) (o : Offer notationLanguage R)

/-- An untrusted offer must recover the particular typed formation.
The recorded assignment is then replayed at its own orientation. -/
def verify : Test (∃ row : Visit notationLanguage R, row.offer = o ∧
    Instance row side judge Γ s t d env lang (equivalentSetoid env lang)) := by
  cases h : accept notationLanguage R o with
  | none =>
    exact impossible (by
      rintro ⟨row,source,_⟩
      rw [(accept_iff ..).mpr source] at h
      contradiction)
  | some row =>
    exact (replay row side inspect Γ s t d env lang).via (by
      constructor
      · exact fun hit => ⟨row,(accept_iff ..).mp h,hit⟩
      · rintro ⟨w,source,hit⟩
        cases Option.some.inj (h.symm.trans ((accept_iff ..).mpr source))
        exact hit)

#print axioms replay_iff
#print axioms verify

end Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations.Use
