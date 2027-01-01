module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIndexedEquations
public import Mettapedia.GSLT.Compilation.Correctness.OrderedIndexedFunctions
public import Mettapedia.GSLT.Compilation.Correctness.OrderedIdentityClosed

/-!
# The complete boundary for the indexed Down comparison

A pattern derivation and a checked displayed section determine
the two query fields and both occurrences. To return an identity
witness, the interpreter additionally needs a typed choice for
the selected Down record. The original guest equation suffices
for the first operation. The second has a precise open domain
and admits no closed realization in the registered J package.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Indexed

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Motion
open ModuleGrammar

open Mettapedia.OSLF.MeTTaIL
open Engine (RelationEnv)
open AuthoredStages.Derived.Ordered.Native.Copying.Converting (Proof)
open Identity (Has Down offered asked)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open TypedEquality.Normalization (TypeEq)

variable {m : Nat} {Δ : Context m}

structure Comparison (m : Nat) where
  receipt : tagFamily.Receipt [] offered asked
  indexProof : Proof
  fieldProof : Proof
  indexPath : Term m

def Comparison.delivered (c : Comparison m) :=
  c.receipt.result (closedAt m) c.indexPath

def Comparison.equality (c : Comparison m) :=
  c.receipt.witness (closedAt m) c.indexPath

/-- Only the branch carrying its own source declaration is used.
The chosen operation does not edit the supplied language. -/
def resolve (E : RelationEnv) (L : Syntax.LanguageDef.Source)
    (read : Path.Choices (theory true) m) (u : Term 0) : Option (Comparison m) := do
  let (r,p,q) ← issue E L u
  let d ← r.path.interpret read (closedAt m)
  return ⟨r,p,q,d⟩

theorem resolve_iff (E : RelationEnv) (L : Syntax.LanguageDef.Source) (agrees : L.equations = laws true)
    (read : Path.Choices (theory true) m) (u : Term 0) (c : Comparison m) :
    resolve E L read u = some c ↔
      u = tag offered ∧ ∃ d, read (equation true) = some d ∧
        c = ⟨moved,raised,displayedProof,Identity.raised d⟩ := by
  have original := (checked E L agrees).1
  have exactIssue : issue E L (tag offered) = some (moved,raised,displayedProof) := by
    simp [issue,original,displayed_comparison.1,raised,displayedProof]
  by_cases input : u = tag offered
  · subst u
    simp only [resolve,exactIssue,bind,pure,Option.bind_some,true_and]
    change ((read (equation true)).map Identity.raised).bind
      (fun p => some (Comparison.mk moved raised displayedProof p)) = some c ↔ _
    cases read (equation true) <;> simp [eq_comm]
  · have failed : issue E L u = none := by
      by_contra h
      exact input ((issue_iff ..).mp (Option.isSome_iff_ne_none.mpr h)).2
    simp [resolve,failed,input]

theorem supported_iff (read : Path.Choices (theory true) m) :
    path.Supported Δ read (closedAt m) ↔
      ∀ d, read (equation true) = some d → Has Δ d Down := by
  constructor
  · intro h
    exact h.1.2.2.2
  · intro h
    exact ⟨⟨Identity.natural,Identity.successor Identity.origin,Identity.origin,h⟩,
      Identity.natural,Identity.successor (.var 0)⟩

theorem typed_domain (E : RelationEnv) (L : Syntax.LanguageDef.Source)
    (agrees : L.equations = laws true) (read : Path.Choices (theory true) m) (u : Term 0) :
    path.Supported Δ read (closedAt m) ∧ (resolve E L read u).isSome ↔
      u = tag offered ∧ ∃ d, read (equation true) = some d ∧ Has Δ d Down := by
  rw [supported_iff,Option.isSome_iff_exists]
  constructor
  · rintro ⟨ok,c,success⟩
    obtain ⟨input,d,hit,_⟩ := (resolve_iff E L agrees read u c).mp success
    exact ⟨input,d,hit,ok d hit⟩
  · rintro ⟨input,d,hit,ok⟩
    refine ⟨?_,⟨moved,raised,displayedProof,Identity.raised d⟩,
      (resolve_iff E L agrees read u _).mpr ⟨input,d,hit,rfl⟩⟩
    intro other seen
    cases Option.some.inj (hit.symm.trans seen)
    exact ok

theorem resolve_sound {E : RelationEnv} {L : Syntax.LanguageDef.Source} {u : Term 0}
    {read : Path.Choices (theory true) m} {c : Comparison m}
    (agrees : L.equations = laws true)
    (ready : path.Supported Δ read (closedAt m)) (issued : resolve E L read u = some c) :
    c.receipt.path.origins = [equation true] ∧ c.receipt.before = u ∧
    c.receipt.after = tag asked ∧
    c.indexProof.verify E L (.conv (s (s z)) (s z)) ∧
    c.fieldProof.verify E L (.conv (t (s (s z))) (t (s z))) ∧
    Has Δ c.indexPath (.id nat offered asked) ∧ Has Δ c.delivered (value asked) ∧
    Has Δ c.equality (.id (value asked) c.delivered (tag asked)) := by
  obtain ⟨rfl,d,hit,rfl⟩ := (resolve_iff E L agrees read u c).mp issued
  have given := (supported_iff read).mp ready d hit
  have ok := checked E L agrees
  exact ⟨rfl,rfl,rfl,ok.2.1,ok.2.2,Identity.raised_typed given,shifted given⟩

def argument : Path.Choices (theory true) 1 := supply true (some (.var 0))

def response : Comparison 1 := ⟨moved,raised,displayedProof,Identity.raised (.var 0)⟩

theorem with_input (E : RelationEnv) (L : Syntax.LanguageDef.Source) (agrees : L.equations = laws true) :
    resolve E L argument (tag offered) = some response ∧
    Has Identity.context response.delivered (value asked) ∧
    Has Identity.context response.equality (.id (value asked) response.delivered (tag asked)) ∧
    ¬ TypeEq Identity.extension Identity.context (value offered) (value asked) :=
  ⟨(resolve_iff E L agrees argument _ _).mpr ⟨rfl,.var 0,rfl,rfl⟩,
    open_response.1,open_response.2,Identity.distinct_fibres Identity.formed⟩

theorem without_input (E : RelationEnv) (L : Syntax.LanguageDef.Source)
    (agrees : L.equations = laws true) :
    compareAt E L (tag offered) (tag asked) raised displayedProof ∧
    (∀ read : Path.Choices (theory true) 0, path.Supported .nil read (closedAt 0) →
      ∀ u, resolve E L read u = none) ∧
    (∀ p : Term 0, ¬ Has .nil p (.id nat offered asked)) := by
  refine ⟨(compare_iff _ _ _ _ _ _ agrees).mpr ⟨rfl,rfl,rfl,rfl⟩,?_,Identity.no_closed_shift⟩
  intro read ok u
  by_contra found
  obtain ⟨_,d,_,typed⟩ := (typed_domain E L agrees read u).mp
    ⟨ok,Option.isSome_iff_ne_none.mpr found⟩
  exact Identity.no_closed_down d typed

#print axioms typed_domain
#print axioms resolve_sound
#print axioms with_input
#print axioms without_input

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Indexed
