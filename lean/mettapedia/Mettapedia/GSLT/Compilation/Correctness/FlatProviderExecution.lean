import Mettapedia.GSLT.Compilation.Correctness.FlatProvider

/-!
# Executing UsingBoth against the selected judgments

The source evidence is read once per application. The same derivation
checker supplies a singleton or empty relation table to the interpreter.
The two tests keep the carrier required by each operational entry.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FlatRuleImage.Provider

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open Mettapedia.GSLT.LanguageDef.ModuleSource Judgments
open CertifiedStages CertifiedStages.Partitions ModuleGrammar
open FormationLaws.Patterns (Guards)

def subject (r : CollectionRepresentation) (x y : Pattern) : Pattern :=
  .apply "Tag" [match r with
    | .bare => .collection .hashBag [x,y] none
    | .wrapped => pack x y]

def witness (x y : Pattern) : Witness :=
  let b := [("y",y),("x",x)]
  .rule 10 b [.base b]

def run (r : CollectionRepresentation) (l : LanguageDef.Source) (x y : Pattern) :=
  checkStep env l (subject r x y) (witness x y)

def results (r : CollectionRepresentation) (good bad : Pattern)
    (d : AuthoredCompilation.Declaration) :=
  (run r d.language (con "A") good,run r d.language (con "A") bad,
    checkStep .empty d.language (subject r (con "A") good) (witness (con "A") good))

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem flat_checked :
    (statement "Flat").map (results .bare (con "B") (con "Done")) =
      some (some (con "Done"),none,none) := by
  rw [statement_eq readyFlat,dataFlat]
  kernel_reflexivity

theorem wrapped_checked :
    (statement "Wrapped").map
      (results .wrapped (pack (con "A") (con "B")) (pack (con "A") (con "Done"))) =
      some (some (con "Done"),none,none) := by
  rw [statement_eq readyWrapped,dataWrapped]
  kernel_reflexivity

theorem wrapped_fits (a : ModuleAt files (request "Wrapped"))
    (hit : first "Wrapped" = some a) : fits a.family := by
  have found := verified hit parsed
  rw [at_name] at found
  have sel : Proofs.select (chosen "Wrapped") = some a.family :=
    (Option.filter_eq_some_iff.mp found).1
  have equality := input_of_selection sel
  rw [dataWrapped] at equality
  obtain ⟨_,_,parts⟩ := Option.map_eq_some_iff.mp equality
  have fields : replacements .wrapped = a.family.family.contents := congrArg Prod.snd parts
  unfold fits FormationLaws.declarations Proofs.Assembly.inferences
  rw [← fields]
  apply decide_eq_true
  unfold replacements Change.statements Change.inference Change.replaceTerm
  rw [move_eq,interpret_eq]
  constructor <;> kernel_reflexivity

end


variable (g : Guards)

def Evidence {n : String} (a : ModuleAt files (request n)) (y : Pattern) :=
  Holds g (FormationLaws.declarations a.family) a.family.inferences "pair_ok" [con "A",y]

def Fires {n : String} (a : ModuleAt files (request n)) (provider : Engine.RelationEnv)
    (r : CollectionRepresentation) (y : Pattern) (order : Nat → Bool) :=
  ScopedContexts.fires .presentation order (a.result provider).program
    (subject r (con "A") y) (witness (con "A") y) (con "Done")

private theorem fires_iff {n : String} (a : ModuleAt files (request n)) (provider : Engine.RelationEnv)
    (r : CollectionRepresentation) (y : Pattern) (order : Nat → Bool) :
    Fires a provider r y order ↔ checkStep provider a.definition
      (subject r (con "A") y) (witness (con "A") y) = some (con "Done") :=
  (a.firings provider .presentation order _ _ _).trans (checkStep_eq_some_iff _ _ _).symm

/-- At these matched subjects the tree, provider and compiled step agree.
Refusal concerns this precise occurrence, assignment and witness. -/
theorem incidence {n : String} (a : ModuleAt files (request n)) (hit : first n = some a)
    (same : fits a.family) (r : CollectionRepresentation) (yes no : Pattern)
    (accept : accepts yes) (reject : accepts no = false)
    (checked : (statement n).map (results r yes no) = some (some (con "Done"),none,none))
    (order : Nat → Bool) :
    Evidence g a yes ∧ Fires a env r yes order ∧ ¬ Fires a .empty r yes order ∧
    ¬ Evidence g a no ∧ ¬ Fires a env r no order := by
  rw [← first_entry,hit,Option.map_some,Option.map_some,Option.some.injEq] at checked
  obtain ⟨step,rest⟩ := Prod.mk.inj checked
  obtain ⟨bad,empty⟩ := Prod.mk.inj rest
  have proved (y : Pattern) : Evidence g a y ↔ accepts y := by
    have read := (lookup g a.family same (con "A") y [con "A",y]).2
    rw [and_iff_right rfl] at read
    unfold Evidence
    rw [← read]
    have ha : accepts (con "A") = true := rfl
    cases hy : accepts y <;> simp [env,ha,hy]
  rw [proved,proved, fires_iff, fires_iff, fires_iff]
  have impossible {p : Pattern} : (none : Option Pattern) ≠ some p := by simp
  unfold run at bad step
  exact ⟨accept,step,fun h => impossible (empty.symm.trans h),
    fun h => Bool.false_ne_true (reject.symm.trans h),fun h => impossible (bad.symm.trans h)⟩

theorem flat_incidence (order : Nat → Bool) :
    Evidence g flat (con "B") ∧ Fires flat env .bare (con "B") order ∧
    ¬ Fires flat .empty .bare (con "B") order ∧
    ¬ Evidence g flat (con "Done") ∧ ¬ Fires flat env .bare (con "Done") order :=
  incidence g flat (issued_eq "Flat" flat_installed)
    (selected_fits _ (issued_eq "Flat" flat_installed)) .bare _ _ rfl rfl flat_checked order

theorem wrapped_incidence (order : Nat → Bool) :
    let yes := pack (con "A") (con "B")
    let no := pack (con "A") (con "Done")
    Evidence g wrapped yes ∧ Fires wrapped env .wrapped yes order ∧
    ¬ Fires wrapped .empty .wrapped yes order ∧
    ¬ Evidence g wrapped no ∧ ¬ Fires wrapped env .wrapped no order :=
  incidence g wrapped (issued_eq "Wrapped" wrapped_installed)
    (wrapped_fits _ (issued_eq "Wrapped" wrapped_installed)) .wrapped
    (pack (con "A") (con "B")) (pack (con "A") (con "Done")) rfl rfl wrapped_checked order

end Mettapedia.GSLT.Compilation.Correctness.FlatRuleImage.Provider
