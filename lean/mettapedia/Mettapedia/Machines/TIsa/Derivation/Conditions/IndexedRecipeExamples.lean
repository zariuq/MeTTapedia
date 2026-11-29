import Mettapedia.Machines.TIsa.Derivation.Conditions.IndexedRecipe
import Mettapedia.Machines.TIsa.Derivation.Conditions.Rows

/-!
The condition binds the key used by a later premise. The column excludes
the other ground atom but retains both occurrences of the matching atom.
-/

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.IndexedRecipe.Examples

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.GSLT.Dynamics.ObservationQualified.RegionRecipes (prepare catalogue)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Presentation.Schematic (rowSig)
open RuleSyntax.ComputedConditions (Condition)
open NamesOnTheStep (Expr)
open Mettapedia.Logic.LP
open FirstOrderTerms (instantiate instantiate_sound)
open ConditionRegion (Search Site)
open Rows (Bindings matcher)
open VersionedValidation (History)

local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

private def groundColumn : ColumnKeys.Keys matcher Unit (GroundTerm rowSig) where
  project value _ := .key (Rows.toGround value)
  request bindings pattern _ := instantiate bindings pattern
  sound := by
    intro bindings pattern value next position requested hit wanted
    change FirstOrderTerms.extend bindings pattern (Rows.toGround value) = some next at hit
    let semantics := FirstOrderTerms.semantics (σ := rowSig)
    obtain ⟨substitution, represented⟩ := semantics.extend_inhabited bindings pattern (Rows.toGround value) next hit
    obtain ⟨denotes, agrees⟩ := (semantics.extend_iff bindings pattern (Rows.toGround value) substitution).mp
      ⟨next, hit, represented⟩
    have grounded := instantiate_sound bindings substitution denotes pattern requested wanted
    exact Or.inl (congrArg ColumnKeys.Projection.key (GroundTerm.toTerm_injective (agrees.symm.trans grounded)))

private def choose (_ : Store Expr) (_ : Bindings) (_ : RTm) : Option Unit := some ()

private def facts : Store Expr := ⟨[(0, .sym 9), (1, .sym 4), (2, .sym 4)], 3⟩
private def question : Condition Nat RTm := ⟨.var 0, 1, []⟩
private def search : Search rowSig Nat Expr Nat :=
  ⟨matcher, ⟨⟨fun _ _ g => g⟩, fun _ _ => [.sym 4]⟩, [], fun _ => 0,
    .solve 1 facts [.condition question, .premise .read (.var 0)]
      (PointedMatch.start matcher) .fire .quiescent⟩

private def site : Option (Site search) :=
  Site.ofCursor search (Mettapedia.Machines.MachineCore.ObservedPrefix.initial
    (machine := core search.matcher search.answers search.rules)
    (observe := TableRecipeGuard.asked search.scope) (entry := search.entry))

private def history : History 0 Bool Nat := fun _ _ => 0
private def version : Cut 0 → Bool → Nat := fun _ _ => 0

private def reads : List (Option (List (List Nat))) :=
  match site with
  | none => []
  | some entry =>
    let saved := prepare (fun x : Site search => .pure x) history id version entry 0
    let recipe := columns (search := search) search.answers groundColumn choose
    (catalogue [recipe] saved 0 .ordered).map fun c =>
      match c.region.attempt saved.input with
      | .declined _ => none
      | .committed artifact =>
        let answers : List (PointedMatch Expr Bindings) := (c.region.decode artifact).1
        some (answers.map fun answer => answer.base.read)

theorem column_recipe_keeps_both_bound_occurrence_ids : reads = [some [[1], [2]]] := by
  decide +kernel

private def binding : Bindings := [(0, Rows.toGround (.sym 4))]

theorem chosen_column_omits_the_incompatible_atom :
    ((groundColumn.access choose).read facts binding (.var 0)).map Prod.fst = [1, 2] := by
  decide +kernel

theorem retaining_one_copy_is_not_a_licensed_index :
    ¬ ∃ access : CandidateAccess matcher, access.read facts binding (.var 0) = [(1, .sym 4)] := by
  rintro ⟨access, lost⟩
  let state := { Match.start matcher with bindings := binding }
  have checked := access.exact facts .read (.var 0) state
  change (access.read facts binding (.var 0)).filterMap
    (Derivation.attempt matcher .read (.var 0) state) =
    facts.occurrences.filterMap (Derivation.attempt matcher .read (.var 0) state) at checked
  rw [lost] at checked
  have different : ([(1, Expr.sym 4)].filterMap (Derivation.attempt matcher .read (.var 0) state)).length ≠
      (facts.occurrences.filterMap (Derivation.attempt matcher .read (.var 0) state)).length := by decide +kernel
  exact different (congrArg List.length checked)

end Mettapedia.Machines.TIsa.Derivation.Conditions.IndexedRecipe.Examples
