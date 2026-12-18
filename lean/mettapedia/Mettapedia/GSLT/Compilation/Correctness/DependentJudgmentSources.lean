module

public import Mettapedia.GSLT.Compilation.Correctness.DependentObservations
public import Mettapedia.GSLT.Compilation.Correctness.ModuleTrees

/-!
# Dependent judgment proofs from an authored module

The same declaration positions and typed proof records have to be
available under the selected parser certificates. Neither the order of
the source declarations nor the hypotheses of the requested judgment
are recovered by lookup of their display names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open ModuleGrammar (Reader Files)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open JudgmentTelescopes (Section)

def load (selection : Option String) (docs : Files Atom) :=
  (read docs.library docs.main selection).toOption

def Provides (selection : Option String) (docs : Files Atom) (L : Language) :=
  ∃ name sections, JudgmentTelescopes.select docs.library docs.main selection = .ok (name,sections) ∧
    compile name sections = .ok L

theorem load_iff (selection : Option String) (docs : Files Atom) (L : Language) :
    load selection docs = some L ↔ Provides selection docs L := by
  unfold load read Provides
  cases h : JudgmentTelescopes.select docs.library docs.main selection with
  | error msg => simp [bind,Except.bind,Except.toOption]
  | ok pair =>
    obtain ⟨name,parts⟩ := pair
    simp only [bind,Except.bind,Except.ok.injEq,Prod.mk.injEq]
    cases c : compile name parts with
    | error msg =>
      simp only [Except.toOption]
      constructor
      · intro no; contradiction
      · rintro ⟨_,_,⟨rfl,rfl⟩,conflict⟩; rw [c] at conflict; contradiction
    | ok out =>
      constructor
      · intro e
        exact ⟨name,parts,⟨rfl,rfl⟩,c.trans (congrArg Except.ok (Option.some.inj e))⟩
      · rintro ⟨_,_,⟨rfl,rfl⟩,yes⟩
        rw [c] at yes
        exact congrArg some (Except.ok.inj yes)

theorem Provides.positions {selection : Option String} {docs L}
    (seen : Provides selection docs L) :
    ∃ name sections, JudgmentTelescopes.select docs.library docs.main selection = .ok (name,sections) ∧
      L.instructions.map Inference.label = (JudgmentTelescopes.inferences sections).map (·.name) := by
  obtain ⟨name,sections,chosen,h⟩ := seen
  exact ⟨name,sections,chosen,order h⟩

variable (R : Reader) (input : Files String) (selection : Option String) (L : Language)
  (q : Request L.judgments)

theorem source_iff :
    (∃ h p, (p,L) ∈ R.enumerate input (load selection) h) ↔
    ∃ docs, R.Parses input docs ∧ Provides selection docs L := by
  rw [R.enumerate_iff]
  exact exists_congr fun _ => and_congr_right (fun _ => load_iff ..)

theorem from_source :
    (∃ n p proof log, (p,L) ∈ R.enumerate input (load selection) n ∧ accept L q proof log) ↔
      ∃ docs, R.Parses input docs ∧ Provides selection docs L ∧ Formed L ∧ Derives L q := by
  simp only [exists_and_left,exists_and_right,accept_iff,source_iff]
  rw [← exists_and_right]
  exact exists_congr fun _ => and_assoc

theorem packed {rounds : Nat} {outputs}
    (done : R.packed input rounds (load selection) = some outputs) :
    (∃ p proof log, (p,L) ∈ outputs ∧ accept L q proof log) ↔
      ∃ docs, R.Parses input docs ∧ Provides selection docs L ∧ Formed L ∧ Derives L q := by
  rw [← from_source]
  simp only [exists_and_left,exists_and_right,R.packed_iff input rounds done,R.enumerate_iff]

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.from_source
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.packed
