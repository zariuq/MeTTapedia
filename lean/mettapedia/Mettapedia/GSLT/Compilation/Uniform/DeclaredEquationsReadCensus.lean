import Mettapedia.OSLF.MeTTaIL.ReferenceStepDisciplines
import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
import Mettapedia.GSLT.Corpus.Aliased
import Mettapedia.GSLT.Corpus.AmbientComm
import Mettapedia.GSLT.Corpus.AmbientNu
import Mettapedia.GSLT.Corpus.ByteArithmetic
import Mettapedia.GSLT.Corpus.ByteDecode
import Mettapedia.GSLT.Corpus.ByteRecords
import Mettapedia.GSLT.Corpus.ByteScalars
import Mettapedia.GSLT.Corpus.ByteValues
import Mettapedia.GSLT.Corpus.CCS
import Mettapedia.GSLT.Corpus.CCSRec
import Mettapedia.GSLT.Corpus.CCSRep
import Mettapedia.GSLT.Corpus.CHRGroundKernel
import Mettapedia.GSLT.Corpus.CHRIR
import Mettapedia.GSLT.Corpus.CollectionNamedSets
import Mettapedia.GSLT.Corpus.CollectionNestedGuardedPetri
import Mettapedia.GSLT.Corpus.CollectionPetri
import Mettapedia.GSLT.Corpus.CollectionQuantifiedWorkflow
import Mettapedia.GSLT.Corpus.DatalogIR
import Mettapedia.GSLT.Corpus.DatalogIRJoin
import Mettapedia.GSLT.Corpus.DatalogIRLookup
import Mettapedia.GSLT.Corpus.ErlangChannel
import Mettapedia.GSLT.Corpus.ErlangData
import Mettapedia.GSLT.Corpus.ErlangMailbox
import Mettapedia.GSLT.Corpus.FullLambda
import Mettapedia.GSLT.Corpus.HOLRPrefix
import Mettapedia.GSLT.Corpus.MicromathKernel
import Mettapedia.GSLT.Corpus.OCamlIR
import Mettapedia.GSLT.Corpus.OCamlMachine
import Mettapedia.GSLT.Corpus.Pi
import Mettapedia.GSLT.Corpus.PythonSemantics
import Mettapedia.GSLT.Corpus.Radix16
import Mettapedia.GSLT.Corpus.Rho
import Mettapedia.GSLT.Corpus.Rholang
import Mettapedia.GSLT.Corpus.SouffleGroundKernel
import Mettapedia.GSLT.Corpus.UnivAlg

/-!
# Census: the corpus reads its declared equations as the sorted theory does

The sorted equation theory is contained in the reference equivalence on an aligned language whose orientations read by
the ordinary matcher are aligned rules and whose declared orientations have admitted declarations and linear matched
sides (`ReferenceStep.equivalent_of_sortedEquationEquiv`). The census reads, at the canonical presentation of every
language of the corpus, its equations, those declaring their binding dependencies, the sides of those that are not
linear, and whether its declared orientations are read alike (`census`).

* **Every presentation passes.** The six calculi with a declared equation, π, CCS, CCS with recursion and with
  replication, and the two ambient calculi, each declare one: the exchange of two restrictions. Each declaration is
  admitted in both orientations and both its sides are linear; no declared side of the corpus is non-linear. The other
  presentations declare no equation, so they pass with nothing to read.
* **The cores agree.** Each of the six calculi has a core, which reads its declared equation alike (`cores`).
* **The sorted theory of each of the six calculi is inside its reference equivalence**, its restriction exchange
  included (`piCanonical_sorted_in_reference` and its companions): each is aligned, its orientations read by the
  ordinary matcher are aligned rules, and its declared equations are read alike.

The language of `HOLRData.module` does not elaborate (`Corpus.HOLRData`), so it has no presentation to read.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.GSLT.Compilation.Uniform.DeclaredEquationsReadCensus

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (DeclaredEquationsRead OrientationsAligned ReferenceProfile Equivalent
  equivalent_of_sortedEquationEquiv)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (SortedEquationEquiv)
open Mettapedia.GSLT.Corpus

/-- **The census row of a presentation**: its equations, those declaring their binding dependencies, the sides of
those that are not linear, and whether its declared orientations are read alike. -/
def censusRow (language : LanguageDef) : ℕ × ℕ × ℕ × Bool :=
  let declared := language.equations.filter (·.bindings.isSome)
  (language.equations.length, declared.length,
    (declared.flatMap fun equation => [equation.left, equation.right]).countP
      fun side => !decide side.freeFvarNames.Nodup,
    decide (DeclaredEquationsRead language))

/-- **The census of the corpus**, at each canonical presentation, in the order of the corpus modules. -/
theorem census :
    [censusRow aliased, censusRow ambientCommCanonical, censusRow ambientNuCanonical, censusRow byteArithmetic,
      censusRow byteDecode, censusRow byteRecords, censusRow byteScalars, censusRow byteValues,
      censusRow ccsCanonical, censusRow ccsRecCanonical, censusRow ccsRepCanonical, censusRow chrGround,
      censusRow chrIR, censusRow namedSets, censusRow guardedPetri, censusRow petri, censusRow quantifiedWorkflow,
      censusRow datalogIR, censusRow datalogJoin, censusRow datalogLookup, censusRow erlangChannel,
      censusRow erlangData, censusRow erlangMailbox, censusRow fullLambda, censusRow holPrefix, censusRow micromath,
      censusRow ocamlIR, censusRow ocamlMachine, censusRow piCanonical, censusRow pythonSemantics,
      censusRow radix16, censusRow rho, censusRow rholangCanonical, censusRow souffleGround, censusRow univAlg] =
    [(1, 0, 0, true), (14, 1, 0, true), (9, 1, 0, true), (0, 0, 0, true),
      (0, 0, 0, true), (0, 0, 0, true), (0, 0, 0, true), (0, 0, 0, true),
      (4, 1, 0, true), (4, 1, 0, true), (9, 1, 0, true), (0, 0, 0, true),
      (0, 0, 0, true), (0, 0, 0, true), (0, 0, 0, true), (0, 0, 0, true), (0, 0, 0, true),
      (0, 0, 0, true), (0, 0, 0, true), (0, 0, 0, true), (0, 0, 0, true),
      (0, 0, 0, true), (0, 0, 0, true), (0, 0, 0, true), (0, 0, 0, true), (0, 0, 0, true),
      (0, 0, 0, true), (0, 0, 0, true), (8, 1, 0, true), (0, 0, 0, true),
      (0, 0, 0, true), (1, 0, 0, true), (5, 0, 0, true), (0, 0, 0, true), (14, 0, 0, true)] := by
  decide +kernel

/-- **The six calculi with a declared equation have cores, which read it alike**, with as many equations. -/
theorem cores :
    [piCanonical, ccsCanonical, ccsRecCanonical, ccsRepCanonical, ambientCommCanonical, ambientNuCanonical].all
      (fun language => (language.toCore.toOption.map (·.language)).any fun core => decide (DeclaredEquationsRead core) &&
        core.equations.length == language.equations.length) = true := by
  decide +kernel

/-! ## The six calculi with a declared equation -/

theorem piCanonical_read : DeclaredEquationsRead piCanonical := by decide +kernel

theorem ccsCanonical_read : DeclaredEquationsRead ccsCanonical := by decide +kernel

theorem ccsRecCanonical_read : DeclaredEquationsRead ccsRecCanonical := by decide +kernel

theorem ccsRepCanonical_read : DeclaredEquationsRead ccsRepCanonical := by decide +kernel

theorem ambientCommCanonical_read : DeclaredEquationsRead ambientCommCanonical := by decide +kernel

theorem ambientNuCanonical_read : DeclaredEquationsRead ambientNuCanonical := by decide +kernel

/-- **π's sorted theory of closed terms is inside its reference equivalence**, its restriction exchange included. -/
theorem piCanonical_sorted_in_reference (relEnv : RelationEnv) {left right : Pattern}
    (equivalent : SortedEquationEquiv (engineBasePremises relEnv) piCanonical left right) :
    Equivalent relEnv piCanonical left right :=
  equivalent_of_sortedEquationEquiv (by unfold ReferenceProfile; decide +kernel) (by decide +kernel) piCanonical_read
    equivalent

/-- CCS's sorted theory of closed terms is inside its reference equivalence. -/
theorem ccsCanonical_sorted_in_reference (relEnv : RelationEnv) {left right : Pattern}
    (equivalent : SortedEquationEquiv (engineBasePremises relEnv) ccsCanonical left right) :
    Equivalent relEnv ccsCanonical left right :=
  equivalent_of_sortedEquationEquiv (by unfold ReferenceProfile; decide +kernel) (by decide +kernel) ccsCanonical_read
    equivalent

/-- The sorted theory of closed terms of CCS with recursion is inside its reference equivalence. -/
theorem ccsRecCanonical_sorted_in_reference (relEnv : RelationEnv) {left right : Pattern}
    (equivalent : SortedEquationEquiv (engineBasePremises relEnv) ccsRecCanonical left right) :
    Equivalent relEnv ccsRecCanonical left right :=
  equivalent_of_sortedEquationEquiv (by unfold ReferenceProfile; decide +kernel) (by decide +kernel)
    ccsRecCanonical_read equivalent

/-- The sorted theory of closed terms of CCS with replication is inside its reference equivalence. -/
theorem ccsRepCanonical_sorted_in_reference (relEnv : RelationEnv) {left right : Pattern}
    (equivalent : SortedEquationEquiv (engineBasePremises relEnv) ccsRepCanonical left right) :
    Equivalent relEnv ccsRepCanonical left right :=
  equivalent_of_sortedEquationEquiv (by unfold ReferenceProfile; decide +kernel) (by decide +kernel)
    ccsRepCanonical_read equivalent

/-- The sorted theory of closed terms of the communicating ambient calculus is inside its reference equivalence. -/
theorem ambientCommCanonical_sorted_in_reference (relEnv : RelationEnv) {left right : Pattern}
    (equivalent : SortedEquationEquiv (engineBasePremises relEnv) ambientCommCanonical left right) :
    Equivalent relEnv ambientCommCanonical left right :=
  equivalent_of_sortedEquationEquiv (by unfold ReferenceProfile; decide +kernel) (by decide +kernel)
    ambientCommCanonical_read equivalent

/-- The sorted theory of closed terms of the ambient calculus with restriction is inside its reference
equivalence. -/
theorem ambientNuCanonical_sorted_in_reference (relEnv : RelationEnv) {left right : Pattern}
    (equivalent : SortedEquationEquiv (engineBasePremises relEnv) ambientNuCanonical left right) :
    Equivalent relEnv ambientNuCanonical left right :=
  equivalent_of_sortedEquationEquiv (by unfold ReferenceProfile; decide +kernel) (by decide +kernel)
    ambientNuCanonical_read equivalent

end Mettapedia.GSLT.Compilation.Uniform.DeclaredEquationsReadCensus

#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredEquationsReadCensus.census
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredEquationsReadCensus.cores
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredEquationsReadCensus.piCanonical_sorted_in_reference
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredEquationsReadCensus.ccsCanonical_sorted_in_reference
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredEquationsReadCensus.ccsRecCanonical_sorted_in_reference
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredEquationsReadCensus.ccsRepCanonical_sorted_in_reference
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredEquationsReadCensus.ambientCommCanonical_sorted_in_reference
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredEquationsReadCensus.ambientNuCanonical_sorted_in_reference
