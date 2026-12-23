import Mettapedia.GSLT.Compilation.Correctness.CertifiedJudgments
import Mettapedia.GSLT.Compilation.Correctness.FlatRuleImage

/-! # The obstruction at the installed Flat entry of the full file -/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FlatRuleImage

open CertifiedStages CertifiedStages.Partitions ModuleGrammar
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Blocks)

theorem contents :
    (replacements .bare).flatMap Blocks.declarations = ds ∧
    (replacements .bare).flatMap Blocks.inferences = rules := by
  unfold replacements Change.statements Change.inference Change.replaceTerm
  rw [move_eq,interpret_eq]
  constructor <;> kernel_reflexivity

theorem verified_read {input : Files String} {q : Request} {p : Reader.Parse}
    {t : Files Mettapedia.Languages.MeTTa.OSLFCore.Atom} (a : ModuleAt input q)
    (parseOk : Notation.reader.fileTrees input p = some t)
    (hit : (verify input q p).head? = some a) : read q t = some a.family := by
  have inside := List.mem_of_mem_head? hit
  unfold verify at inside
  split at inside
  · contradiction
  · rename_i tree' checked
    obtain rfl := Option.some.inj (checked.symm.trans parseOk)
    split at inside
    · contradiction
    · rename_i family seen
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp inside
      exact seen

theorem selected_fits (a : ModuleAt files (request "Flat")) (hit : first "Flat" = some a) :
    fits a.family = true := by
  have found := verified_read a parsed hit
  rw [at_name] at found
  have sel : Proofs.select (chosen "Flat") = some a.family :=
    (Option.filter_eq_some_iff.mp found).1
  have equality := input_of_selection sel
  rw [dataFlat] at equality
  obtain ⟨_,_,parts⟩ := Option.map_eq_some_iff.mp equality
  have fields : replacements .bare = a.family.family.contents := congrArg Prod.snd parts
  unfold fits FormationLaws.declarations Proofs.Assembly.inferences
  rw [← fields]
  exact decide_eq_true contents

theorem from_text (g : FormationLaws.Patterns.Guards) :
    ∃ a : ModuleAt files (request "Flat"), first "Flat" = some a ∧
      let proves := Proves g (FormationLaws.declarations a.family) a.family.inferences
      proves (con "B") ∧ proves (con "A") ∧ ¬ proves (pack (con "A") (con "Done")) := by
  have h := flat_installed
  rw [← first_entry, Option.isSome_map] at h
  obtain ⟨a,ok⟩ := Option.isSome_iff_exists.mp h
  exact ⟨a,ok,obstruction g a.family (selected_fits a ok)⟩

#print axioms from_text

end Mettapedia.GSLT.Compilation.Correctness.FlatRuleImage
