module

public import Mettapedia.Machines.ObserverLicence
public import Mettapedia.Machines.OrderedRead
public import Lean.Util.CollectAxioms
public import Lean.Compiler.Old

public meta import Lean.Util.CollectAxioms
public meta import Lean.Compiler.Old
public meta import Lean.Elab.Command
import all Mettapedia.Machines.ObserverLicence
import all Mettapedia.Machines.OrderedRead
import all Mettapedia.Machines.ObserverLicence.AdmissionSoundness
import all Mettapedia.Machines.ObserverLicence.HEPortfolio
import all Mettapedia.Machines.ObserverLicence.HEPreferredAnswers
import all Mettapedia.Machines.ObserverLicence.HEProjection
import all Mettapedia.Machines.ObserverLicence.HEPublication
import all Mettapedia.Machines.ObserverLicence.HEWitness
import all Mettapedia.Machines.ObserverLicence.HEWitnessRuns
import all Mettapedia.Machines.ObserverLicence.PortfolioBridge
import all Mettapedia.Machines.ObserverLicence.Presentations
import all Mettapedia.Machines.ObserverLicence.Table
import all Mettapedia.Machines.ObserverLicence.WeightedCounts
import all Mettapedia.Machines.OrderedRead.BinarySeek
import all Mettapedia.Machines.OrderedRead.ComparisonLowerBound
import all Mettapedia.Machines.OrderedRead.DenseRankScatter
import all Mettapedia.Machines.OrderedRead.OrderedDemand
import all Mettapedia.Machines.OrderedRead.RankTournament
import all Mettapedia.Machines.OrderedRead.RankTournamentCosts
import all Mettapedia.Machines.OrderedRead.Sequences

@[expose] public section

/-!
The kernel declarations are checked separately from Lean's generated partial
runtime companions. A companion must have the compiler's exact recursive
name shape and an existing safe, total parent. The compiler's implementation
of an inductive type's constructor index is checked the same way. No authored unsafe/partial
definition or new logical axiom is accepted.
-/

open Lean Elab Command

run_cmd do
  let environment ← getEnv
  let prefixes := [`Mettapedia.Machines.ObserverLicence, `Mettapedia.Machines.OrderedRead]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  let mut companions : Nat := 0
  for (name, info) in environment.constants.toList do
    if prefixes.any (fun scopePrefix => scopePrefix.isPrefixOf name) then
      if info.isUnsafe then
        let generatedIndex : Bool :=
          match name with
          | .str parent "_impl" =>
            match parent with
            | .str inductiveName "ctorIdx" =>
              (match environment.find? inductiveName with
                | some (.inductInfo _) => true
                | _ => false) &&
              (match environment.find? parent with
                | some parentInfo => !parentInfo.isUnsafe && !parentInfo.isPartial
                | none => false)
            | _ => false
          | _ => false
        unless generatedIndex do
          throwError "Unsafe declaration: {name}"
        companions := companions + 1
        continue
      if info.isPartial then
        let some parent := Compiler.isUnsafeRecName? name
          | throwError "Noncompiler partial declaration: {name}"
        let some parentInfo := environment.find? parent
          | throwError "Missing total parent for {name}"
        if parentInfo.isUnsafe || parentInfo.isPartial then
          throwError "Invalid parent for {name}"
        companions := companions + 1
        continue
      if let .axiomInfo _ := info then
        throwError "Added axiom: {name}"
      let axioms ← collectAxioms name
      for dependency in axioms do
        unless allowed.contains dependency do
          throwError "Unexpected axiom {dependency} in {name}"
      declarations := declarations + 1
      if let .thmInfo _ := info then
        theorems := theorems + 1
  if declarations == 0 || theorems == 0 then
    throwError "The requested namespaces were not audited"
  logInfo m!"W5 strict audit: {declarations} safe logical declarations; {theorems} theorem constants; {companions} compiler companions; only standard axioms"
