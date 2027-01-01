module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation

/-!
# An authored, typed Transform step

One grammar derivation chooses the module application and the source of
each declaration. Its declaration certificate checks all positions.
A separate list records the sites actually visited by one execution.
The same declaration can be visited repeatedly, with different argument
choices. The proof below holds for any ambient object context.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation

open Mettapedia.OSLF.MeTTaIL
open Syntax Engine ReferenceStep
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext)
open ModuleGrammar (Entry Reader Files)
open ModuleReplay (Offer verifySource record)
open TypedFirings (visits)
open TypedOccurrenceReader (Reading)

variable {e : Entry}

/-- A proposal specifies all declarations independently of the proof
being checked. It cannot supply an interpreted set of rules. -/
structure Submission (e : Entry) where
  input : LanguageDef.Source
  origin : Input e input
  proposals : Reading input
  choices : Offers proposals

def Submission.issue (s : Submission e) :=
  certify s.origin s.proposals s.choices

abbrev Receipt (e : Entry) := (c : Installation e) → List (Offer c.receiver)

variable (env : RelationEnv) (free : FreeTypeContext) (Γ : List TypeExpr)
  (a b : TypeExpr) (x : Pattern) (w : Witness) (y : Pattern)

def execute (s : Submission e) (ids : Receipt e) (level : Nat) : Bool :=
  match s.issue with
  | .error _ => false
  | .ok c => verifySource c.receiver env free Γ a b x w y e (ids c) level

def Observed (c : Installation e) (data : List (Offer c.receiver)) : Prop :=
  ∃ tr : TypedOccurrences.Trace env c.chosen.language c.receiver.sites free Γ a b x w y,
    e.Respects c.receiver (visits tr) ∧ (visits tr).map (record c.receiver) = data

theorem execution_iff (s : Submission e) (ids : Receipt e) :
    (∃ level, execute env free Γ a b x w y s ids level) ↔
      ∃ c, s.issue = .ok c ∧ Observed env free Γ a b x w y c (ids c) := by
  unfold execute
  cases h : s.issue with
  | error msg => simp
  | ok c => simpa [Observed] using ModuleReplay.verifySource_iff c.receiver env free Γ a b x w y e (ids c)

variable (R : Reader) (input : Files String) (policy : ApplicationPolicy)

/-- The parser and the search for typing evidence can advance together.
The statement keeps the actual sequence of visits and all repeated
premise proofs. -/
theorem from_source (s : Submission e) (ids : Receipt e) :
    (∃ n p, (p,e) ∈ R.entriesAt input policy n ∧ execute env free Γ a b x w y s ids n) ↔
      R.Selects input policy e ∧
        ∃ c, s.issue = .ok c ∧ Observed env free Γ a b x w y c (ids c) := by
  constructor
  · rintro ⟨n,p,h,ok⟩
    exact ⟨(R.entriesAt_iff input policy e).mp ⟨n,p,h⟩,
      (execution_iff _ _ _ _ _ _ _ _ _ _).mp ⟨n,ok⟩⟩
  · rintro ⟨selected,c,assigned,tr,kept,seen⟩
    obtain ⟨p,h⟩ := (R.entry_iff input policy e).mpr selected
    obtain ⟨i,parse⟩ := R.entry_eventually input policy h
    obtain ⟨j,checked⟩ :=
      ModuleReplay.verifySource_complete c.receiver env free Γ a b x w y e tr kept
    rw [seen] at checked
    refine ⟨max i j,p,parse _ (le_max_left ..),?_⟩
    unfold execute
    rw [assigned]
    exact checked _ (le_max_right ..)

/-- Forget the typing certificates, keeping the very same source
witness and endpoints. The declaration itself is still in force. -/
theorem forget {c : Installation e} {data}
    (seen : Observed env free Γ a b x w y c data) :
    StepValid env c.chosen.language x w y ∧
      checkStep env c.chosen.language x w = some y ∧
      HasType c.chosen.language free Γ x a ∧ HasType c.chosen.language free Γ y b := by
  obtain ⟨tr,_⟩ := seen
  have step : TypedOccurrences.Step env c.chosen.language c.receiver.sites free Γ a b x w y := ⟨tr⟩
  exact ⟨(tr.valid (fun _ => rfl)),step.replays (fun _ => rfl),step.typed⟩

theorem unchanged {c : Installation e} {data}
    (same : c.chosen.language = e.language) (seen : Observed env free Γ a b x w y c data) :
    StepValid env e.language x w y := by
  rw [← same]
  exact (forget _ _ _ _ _ _ _ _ seen).1

/-- Replay first against the actual result, keeping its binder labels.
Only the final observation compares another spelling of that result. -/
def compareResult (s : Submission e) (ids : Receipt e) (level : Nat) : Bool :=
  match s.issue with
  | .error _ => false
  | .ok c =>
    match checkStep env c.chosen.language x w with
    | none => false
    | some t =>
      t.eraseBinderMetadata == y.eraseBinderMetadata &&
        verifySource c.receiver env free Γ a b x w t e (ids c) level

theorem compareResult_iff (s : Submission e) (ids : Receipt e) :
    (∃ level, compareResult env free Γ a b x w y s ids level) ↔
      ∃ (c : Installation e) (t : Pattern), s.issue = .ok c ∧
        Observed env free Γ a b x w t c (ids c) ∧ t.AlphaEquiv y := by
  constructor
  · rintro ⟨k,seen⟩
    unfold compareResult at seen
    split at seen <;> try contradiction
    rename_i c issued
    split at seen <;> try contradiction
    rename_i t _
    obtain ⟨same,proof⟩ := Bool.and_eq_true_iff.mp seen
    refine ⟨c,t,issued,?_,beq_iff_eq.mp same⟩
    exact (ModuleReplay.verifySource_iff c.receiver env free Γ a b x w t e (ids c)).mp
      ⟨k,proof⟩
  · rintro ⟨c,t,issued,seen,same⟩
    obtain ⟨k,proof⟩ :=
      (ModuleReplay.verifySource_iff c.receiver env free Γ a b x w t e (ids c)).mpr seen
    have replay := (forget _ _ _ _ _ _ _ _ seen).2.1
    refine ⟨k,?_⟩
    simp only [compareResult,issued,replay]
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr same,proof⟩

/-- All recorded applications, including those beneath binders, use
the original authored rule at the original ordinal. Local freshness
is discharged in the parameter declaration. -/
theorem source_sites {c : Installation e} {data}
    (seen : Observed env free Γ a b x w y c data) :
    ∀ o ∈ data, ∃ k : c.receiver.Selection, record c.receiver k = o ∧
      (e.language.rewrites.map LocalFreshness.rule)[o.position]? =
        some (TypedSourceContexts.ruleBody k.result.source) := by
  obtain ⟨tr,_,rfl⟩ := seen
  intro o member
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp member
  refine ⟨k,rfl,?_⟩
  rw [TypedOccurrenceReader.Reading.Selection.source_eq]
  rw [← c.chosen.projected.1]
  change (c.chosen.language.rewrites.map TypedSourceContexts.ruleBody)[k.position.val]? = _
  rw [List.getElem?_map,List.getElem?_eq_getElem k.position.isLt]
  rfl

/-- A direct call using one particular completed parse. -/
def check (p : Reader.Parse) (offer : (e : Entry) → Option (Submission e × Receipt e))
    (level : Nat) : Bool :=
  match R.entry input policy p with
  | none => false
  | some e => (offer e).any fun data => execute env free Γ a b x w y data.1 data.2 level

theorem checked (p : Reader.Parse) (offer : (e : Entry) → Option (Submission e × Receipt e))
    (level : Nat) (ok : check env free Γ a b x w y R input policy p offer level) :
    ∃ (selected : Entry) (c : Installation selected),
      R.entry input policy p = some selected ∧ selected.Annotates c.chosen.presentation ∧
      StepValid env c.chosen.language x w y ∧
      checkStep env c.chosen.language x w = some y ∧
      HasType c.chosen.language free Γ x a ∧ HasType c.chosen.language free Γ y b := by
  unfold check at ok
  split at ok
  · contradiction
  · rename_i selected found
    cases h : offer selected with
    | none => rw [h] at ok; contradiction
    | some data =>
      rw [h] at ok
      obtain ⟨c,_,observed⟩ :=
        (execution_iff env free Γ a b x w y data.1 data.2).mp ⟨level,ok⟩
      exact ⟨selected,c,found,c.chosen.authored,forget _ _ _ _ _ _ _ _ observed⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation

#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation.from_source
#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation.source_sites
#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation.checked

#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation.compareResult_iff
