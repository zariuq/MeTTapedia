module

public import Mettapedia.GSLT.Compilation.Reachability.NormalForms
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.LambdaDriverReading

/-!
# Evaluation against independent scoped λ-reduction

For any selection of β, reduction under a binder, and reduction on
either side of an application, a completed list gives exactly the
intrinsically scoped steps. A completed search gives exactly the
encodings of reachable irreducible terms. In both statements the output
ranges over *all* patterns. Thus a malformed extra result would violate
the theorem, even if all expected encodings were present.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.GSLT.Compilation.Correctness
open BottomUp.ReferenceSearch (Row Search)

open Mettapedia.OSLF.Binding LambdaContextualRung LambdaScopedAuthoringComparison
open Mettapedia.OSLF.NativeTypes.Instances.Lambda.ReferenceAgreement (selectedLanguage)
open Mettapedia.OSLF.NativeTypes.Instances.Lambda.Frontier (Selection SelectedStep)
open Mettapedia.OSLF.NativeTypes.Instances.Lambda.Decode (encode_injective)
open Relation

namespace Lambda

abbrev Closed := Term sig [] .term
variable (env : RelationEnv) (rules : Selection)

def reader : Catalogue env (selectedLanguage rules) Pattern :=
  singleton env _ (LambdaReading.equationFree rules)

/-- The encoding preserves and reflects steps, with no restriction
on the target pattern. -/
theorem move (s : Closed) (p : Pattern) :
    (reader env rules).move .any (encodeTerm s) p ↔
      ∃ t : Closed, SelectedStep rules [] s t ∧ encodeTerm t = p := by
  refine ((reader env rules).at_source .any (LambdaReading.encode_state s) p).trans ?_
  constructor
  · rintro ⟨y,step,eq⟩
    obtain ⟨t,rfl⟩ := LambdaReading.image env rules s .any y rfl step
    exact ⟨t,(LambdaReading.step_iff env rules s t).mp step,eq⟩
  · rintro ⟨t,h,rfl⟩
    exact ⟨encodeTerm t,(LambdaReading.step_iff env rules s t).mpr h,rfl⟩

theorem next_iff {budget : Nat} {s : Closed}
    (covered : ((reader env rules).next budget .any (encodeTerm s)).complete = true) (p : Pattern) :
    p ∈ ((reader env rules).next budget .any (encodeTerm s)).targets ↔
      ∃ t : Closed, SelectedStep rules [] s t ∧ encodeTerm t = p := by
  have v := (reader env rules).valid budget .any (encodeTerm s)
  exact Iff.trans ⟨v.sound p,v.covers covered p⟩ (move env rules s p)

theorem path (s : Closed) (p : Pattern) :
    ReflTransGen ((reader env rules).move .any) (encodeTerm s) p ↔
      ∃ t : Closed, ReflTransGen (SelectedStep rules []) s t ∧ encodeTerm t = p := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨s,.refl,rfl⟩
    | @tail x y _ step ih =>
      obtain ⟨a,trace,rfl⟩ := ih
      obtain ⟨b,e,rfl⟩ := (move env rules a y).mp step
      exact ⟨b,trace.tail e,rfl⟩
  · rintro ⟨t,h,rfl⟩
    induction h with
    | refl => exact .refl
    | @tail a b _ step ih =>
      exact ih.tail ((move env rules a _).mpr ⟨b,step,rfl⟩)

def Normal (s t : Closed) :=
  ReflTransGen (SelectedStep rules []) s t ∧ ¬∃ u, SelectedStep rules [] t u

theorem quiet (t : Closed) :
    (¬∃ p, (reader env rules).move .any (encodeTerm t) p) ↔ ¬∃ u, SelectedStep rules [] t u := by
  simp only [move]
  simp

/-- One native type answers the normalization question. -/
theorem native_iff (s t : Closed) :
    (referenceStructure env (selectedLanguage rules)).sat Env.closed (normalForm (encodeTerm t)) (encodeTerm s) ↔
      Normal rules s t := by
  have source := LambdaReading.encode_state s
  have target := LambdaReading.encode_state t
  rw [(reader env rules).sat_normalForm source target,Catalogue.Result,
      ← (reader env rules).path_iff source target,← (reader env rules).quiet_iff target]
  change ReflTransGen _ (encodeTerm s) (encodeTerm t) ∧
    (¬∃ p, (reader env rules).move .any (encodeTerm t) p) ↔ _
  rw [path,quiet,Normal]
  exact and_congr_left fun _ =>
    ⟨fun ⟨a,h,e⟩ => encode_injective a t e ▸ h,fun h => ⟨t,h,rfl⟩⟩

/-- The selected λ-reductions account for every result, even at a cut. -/
theorem sound {s : Closed} {budget visits : Nat} {p : Pattern}
    (found : p ∈ ((reader env rules).evaluate budget visits (encodeTerm s)).forms) :
    ∃ t : Closed, Normal rules s t ∧ encodeTerm t = p := by
  obtain ⟨steps,stop⟩ := ((reader env rules).valid_run budget visits (encodeTerm s)).form found
  obtain ⟨t,h,rfl⟩ := (path env rules s p).mp steps
  exact ⟨t,⟨h,(quiet env rules t).mp stop⟩,rfl⟩

theorem forms_iff {s : Closed} {budget visits : Nat} {runnable : Bool}
    (done : status ((reader env rules).evaluate budget visits (encodeTerm s)) runnable = .complete)
    (p : Pattern) :
    p ∈ ((reader env rules).evaluate budget visits (encodeTerm s)).forms ↔
      ∃ t : Closed, Normal rules s t ∧ encodeTerm t = p := by
  refine ⟨fun found => sound env rules found,?_⟩
  rintro ⟨t,h,rfl⟩
  exact ((reader env rules).decides (LambdaReading.encode_state s) done (LambdaReading.encode_state t)).mpr
    ((native_iff env rules s t).mpr h)

end Lambda
end Mettapedia.GSLT.Compilation.Reachability
