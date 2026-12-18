module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementReplay
public import Mettapedia.GSLT.Compilation.Correctness.ModuleTrees
public import Mettapedia.GSLT.Compilation.Correctness.DependentData
public import Mettapedia.GSLT.Compilation.Correctness.DependentRefusal

/-!
# Dependent movement judgments from authored files

The parser certificate and the position in the selected source
belong to the same theory as every application in the proof.
A packed chart which finished saturation gives the same positive
observations as the increasing sequence of parse searches.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

open ModuleGrammar (Reader Files)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

def allowance (e : Entry) : Nat :=
  1 + 4 * (e.registration.profiles.map fun p => DependentFormation.depth p.2.type).sum

def infer : Advice := fun e _ => synthesize e (allowance e)

def refuted (T : Theory) := T.declarations.any (incompatible T.entry)

theorem refutation {T : Theory} (bad : refuted T) : ¬ T.Formed := by
  intro formed
  obtain ⟨q,member,mismatch⟩ := List.any_eq_true.mp bad
  have valid := T.declared.mpr formed q member
  cases q with
  | scope => contradiction
  | field Γ v t =>
    exact DependentFormation.mismatchAt_refutes mismatch Γ
      ((DependentFormation.answers_iff (P := program T.entry) _).mp valid)

theorem never_accepted {T : Theory} (bad : refuted T) (q : Query T) :
    ¬ ∃ h log, accept T q h log :=
  fun accepted => refutation bad ((accept_iff T q).mp accepted).1

variable (selection : Option String) (advice : Advice)

def load (docs : Files Atom) :=
  (read docs.library docs.main selection advice).toOption

def Provides (docs : Files Atom) (T : Theory) :=
  MovementTelescopes.select docs.library docs.main selection = .ok T.source ∧
  compile T.source advice = .ok T

theorem same_source {s T} (selected : compile s advice = .ok T) : T.source = s := by
  unfold compile at selected
  split at selected
  · contradiction
  · split at selected
    · contradiction
    · split at selected
      · contradiction
      · cases selected
        rfl

theorem load_iff (docs : Files Atom) (T : Theory) :
    load selection advice docs = some T ↔ Provides selection advice docs T := by
  unfold load read Provides
  cases h : MovementTelescopes.select docs.library docs.main selection with
  | error msg => simp [bind,Except.bind,Except.toOption]
  | ok s =>
    have ok : (compile s advice).toOption = some T ↔ compile s advice = .ok T := by
      cases compile s advice <;> simp [Except.toOption]
    change (compile s advice).toOption = some T ↔ _
    rw [ok]
    constructor
    · intro seen
      rw [same_source advice seen]
      exact ⟨rfl,seen⟩
    · rintro ⟨eq,seen⟩
      rw [Except.ok.inj eq]
      exact seen

variable (R : Reader) (input : Files String) (T : Theory) (q : Query T)

theorem source_iff :
    (∃ h p, (p,T) ∈ R.enumerate input (load selection advice) h) ↔
      ∃ docs, R.Parses input docs ∧ Provides selection advice docs T := by
  rw [R.enumerate_iff]
  exact exists_congr fun _ => and_congr_right (fun _ => load_iff ..)

theorem from_source :
    (∃ h p proof log, (p,T) ∈ R.enumerate input (load selection advice) h ∧ accept T q proof log) ↔
      ∃ docs, R.Parses input docs ∧ Provides selection advice docs T ∧
        T.Formed ∧ Valid T.entry q.requirements ∧ Derives T q := by
  simp only [exists_and_left,exists_and_right,accept_iff,source_iff]
  rw [← exists_and_right]
  exact exists_congr fun _ => and_assoc

theorem packed {rounds : Nat} {outputs}
    (done : R.packed input rounds (load selection advice) = some outputs) :
    (∃ p proof log, (p,T) ∈ outputs ∧ accept T q proof log) ↔
      ∃ docs, R.Parses input docs ∧ Provides selection advice docs T ∧
        T.Formed ∧ Valid T.entry q.requirements ∧ Derives T q := by
  rw [← from_source]
  simp only [exists_and_left,exists_and_right,R.packed_iff input rounds done,R.enumerate_iff]

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.from_source
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.packed
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.never_accepted
