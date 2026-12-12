module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.QueryRace
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Exactness
public import Mettapedia.Languages.MeTTa.PeTTa.RunsPredicateQueries
import all Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Exactness
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mettapedia.Languages.MeTTa.PeTTa.RunsPredicateQueries
import all Mettapedia.Languages.MeTTa.PeTTa.UnifyingRename
import all Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Commits
import all Mettapedia.GSLT.Causality.DiscreteDoublePushout
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.PredicateQueryAdmission
import all Mettapedia.Languages.MeTTa.PeTTa.RunsChained
import all Mettapedia.Languages.MeTTa.PeTTa.UnifyingGround
import all Mettapedia.Languages.MeTTa.PeTTa.UnifyingTransform
import all Mettapedia.GSLT.Causality.FactLinearResources
import all Mettapedia.Tools.ExposedRepr

/-!
# PeTTa's complete read request, and the race between an add and a query on PeTTa's machine

* `readRequest_commit`: the complete read request of the ordered store
  (`StoreOperations.readRequest`, PeTTa's `readWithQuery`) is a complete query
  (`OccurrenceCommits.queryCommit`), so the race law of `OccurrenceCommits.QueryRace` applies to it.
* Three rows `(double 1)`, `(double 2)`, `(double 3)` and the query
  `(match &self (double $x) $x)`, at small size. On PeTTa's streaming machine the query reads the
  three rows and answers `1, 2, 3`; after `(add-atom &self (double 4))` it answers `1, 2, 3, 4`
  (`machine_runs`, `complete_query_reads`). The add's request makes a row inside the query's region
  (`add_double_conflicts`); the request of `(add-atom &self (p a))` makes a row outside it
  (`add_pa_commutes`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.MeTTa.PeTTa.RunsQueryRace

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

/-! ## The complete read request is a complete query -/

section Requests

open Mettapedia.Languages.MeTTa.ContextualTransform
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface

variable {Obj : Type} {Tm : Obj → Type} {a : Obj} {O : Type} [DecidableEq O]

/-- **The complete read request of the ordered store is a complete query** of its region, at the
rows it was asked over. -/
theorem readRequest_commit (label : O → Tm a) (select : Tm a → Bool) (rows : List O) :
    (StoreOperations.readRequest (a := a) label select rows).commit =
      queryCommit select (regionOf label rows.toFinset select) := by
  have collect := StoreOperations.collect_holds (a := a) label select rows
  change regionOf label rows.toFinset select =
    (rows.filter fun occurrence => select (label occurrence)).toFinset at collect
  rw [collect]
  rfl

end Requests

/-! ## Three rows of one shape, a query, and two adds -/

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.PeTTa.RunsAsFirings
open Mettapedia.Languages.ProcessCalculi.MORK (matchAtom)
open Mettapedia.Languages.MeTTa.PeTTa.RunsAsFirings.Controls (p a registry shape)

/-- `(double n)`. -/
def double (n : Int) : Atom := .expression [.symbol "double", .grounded (.int n)]

/-- Three rows of the `(double $x)` shape. -/
def doubles : List Atom := [double 1, double 2, double 3]
def doublesStore : Effects.State := NamedSpaces.Store.new doubles []
def doublesIds : List Row := Row.load 0 doubles

/-- The same store after the add. -/
def doublesAdded : Effects.State := NamedSpaces.Store.new (doubles ++ [double 4]) []

/-- `(match &self (double $x) $x)`. -/
def matchDouble : Atom :=
  .expression [.symbol "match", .symbol "&self", .expression [.symbol "double", .var "x"], .var "x"]

/-- `(add-atom &self (double 4))`. -/
def addDouble : Atom := .expression [.symbol "add-atom", .symbol "&self", double 4]

/-- `(add-atom &self (p a))`. -/
def addPa : Atom := .expression [.symbol "add-atom", .symbol "&self", p a]

/-- The region of the query: rows of the own space that `(double $x)` matches. -/
def doubleRegion : Atom → Bool :=
  selectAt .self fun atom => (matchAtom [] (.expression [.symbol "double", .var "x"]) atom).isSome

/-- The row the add of `(double 4)` makes, and the row the add of `(p a)` makes. -/
def doubleRow : Row := ⟨3, .self, double 4⟩
def paRow : Row := ⟨3, .self, p a⟩

/-- **On PeTTa's machine**: the query reads the three rows and answers `1, 2, 3`; after the add of
`(double 4)` it answers `1, 2, 3, 4`; the two adds each make one row. -/
theorem machine_runs :
    (requests rowSupply registry 30 (Streaming.enter { state := doublesStore } matchDouble)
        doublesIds).map shape =
      [([], [⟨0, .self, double 1⟩, ⟨1, .self, double 2⟩, ⟨2, .self, double 3⟩], [])] ∧
      Streaming.values (Streaming.advance registry 30
        (Streaming.enter { state := doublesStore } matchDouble)) =
          [.grounded (.int 1), .grounded (.int 2), .grounded (.int 3)] ∧
      Streaming.values (Streaming.advance registry 30
        (Streaming.enter { state := doublesAdded } matchDouble)) =
          [.grounded (.int 1), .grounded (.int 2), .grounded (.int 3), .grounded (.int 4)] ∧
      (requests rowSupply registry 30 (Streaming.enter { state := doublesStore } addDouble)
        doublesIds).map shape = [([], [], [doubleRow])] ∧
      (requests rowSupply registry 30 (Streaming.enter { state := doublesStore } addPa)
        doublesIds).map shape = [([], [], [paRow])] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The complete request of the query reads the same three rows as the machine. -/
theorem complete_query_reads :
    (readWithQuery rowSupply doubleRegion doublesIds).selection.read =
      [⟨0, .self, double 1⟩, ⟨1, .self, double 2⟩, ⟨2, .self, double 3⟩] := by
  decide +kernel

theorem doubleRow_fresh : doubleRow ∉ doublesIds.toFinset := by decide
theorem paRow_fresh : paRow ∉ doublesIds.toFinset := by decide
theorem doubleRow_inside : doubleRegion (rowSupply.located doubleRow) = true := by decide +kernel
theorem paRow_outside : doubleRegion (rowSupply.located paRow) = false := by decide +kernel

/-- **Positive control: the add of `(double 4)` conflicts with the query.** Its request's commit
spoils the commit of the query's complete request; with the add first the query as it was is
disabled, and asked again it reads the added row. -/
theorem add_double_conflicts :
    Spoils rowSupply.located (Commit.makeOne doubleRow)
        (readWithQuery rowSupply doubleRegion doublesIds).commit ∧
      ¬ Enabled rowSupply.located
        (fire doublesIds.toFinset (Commit.makeOne doubleRow : Commit Row Atom))
        (readWithQuery rowSupply doubleRegion doublesIds).commit ∧
      Enabled rowSupply.located
        (fire doublesIds.toFinset (readWithQuery rowSupply doubleRegion doublesIds).commit)
        (Commit.makeOne doubleRow : Commit Row Atom) ∧
      doubleRow ∈ regionOf rowSupply.located
        (fire doublesIds.toFinset (Commit.makeOne doubleRow : Commit Row Atom)) doubleRegion ∧
      doubleRow ∉ regionOf rowSupply.located doublesIds.toFinset doubleRegion := by
  have race := add_into_region_race rowSupply.located (region := doubleRegion) doubleRow_fresh
    doubleRow_inside
  rw [readRequest_commit]
  refine ⟨race.1, race.2.2.2.2.1, race.2.2.2.1, ?_, race.2.2.2.2.2.2.2.1⟩
  rw [race.2.2.2.2.2.2.1]
  exact Finset.mem_insert_self _ _

/-- **Negative control: the add of `(p a)` commutes with the query.** Its request's commit is
independent of the query's: both orders run, reach one store, and the query reads the same rows. -/
theorem add_pa_commutes :
    Independent rowSupply.located (readWithQuery rowSupply doubleRegion doublesIds).commit
        (Commit.makeOne paRow : Commit Row Atom) ∧
      fire (fire doublesIds.toFinset (readWithQuery rowSupply doubleRegion doublesIds).commit)
          (Commit.makeOne paRow : Commit Row Atom) =
        fire (fire doublesIds.toFinset (Commit.makeOne paRow : Commit Row Atom))
          (readWithQuery rowSupply doubleRegion doublesIds).commit ∧
      regionOf rowSupply.located (fire doublesIds.toFinset (Commit.makeOne paRow : Commit Row Atom))
          doubleRegion =
        regionOf rowSupply.located doublesIds.toFinset doubleRegion := by
  have commutes := add_outside_region_commutes rowSupply.located (region := doubleRegion)
    paRow_fresh paRow_outside
  rw [readRequest_commit]
  exact ⟨commutes.1, commutes.2.2.2.1, commutes.2.2.2.2⟩


#print axioms readRequest_commit
#print axioms machine_runs
#print axioms complete_query_reads
#print axioms add_double_conflicts
#print axioms add_pa_commutes

end Mettapedia.Languages.MeTTa.PeTTa.RunsQueryRace
