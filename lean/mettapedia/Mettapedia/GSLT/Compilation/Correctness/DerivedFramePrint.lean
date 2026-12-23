module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedProjection
public import Mettapedia.GSLT.Compilation.Correctness.OrderedConvertedChecks
meta import Mettapedia.GSLT.Compilation.Correctness.OrderedConvertedChecks
meta import Mettapedia.GSLT.Compilation.Correctness.CertifiedProjection
meta import Mettapedia.GSLT.Compilation.Correctness.CertifiedTree
meta import Mettapedia.GSLT.Compilation.Correctness.CertifiedSource
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammarSource
meta import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Literals
meta import Lean.Elab.BuiltinNotation

/-!
# Projections of the two installed services

Start with the selected, judgment-aware applications of ConvertedJobs.
Print each projection, retaining its entry. Later checks replay
these proposed parses and compare each installation with the selected
service before admitting an event.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames.Projection

open ModuleGrammar Notation
open ReceivingOrigins.Literals (table)
open Mettapedia.GSLT.Parsing.ClassAwareParserPackCertificate (Certificate)
open Mettapedia.GSLT.Parsing.PresentationExprSemantics (CST)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open CertifiedStages.Partitions (grammar)
open Ordered.ConvertedJobs (old new)

inductive Side where
  | client
  | server

namespace Side

abbrev Data := List Char × Input × Certificate × CST × Atom

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

def generate (text : String) : Option Data := do
  let xs ← scan table text.toList
  let cs ← reader.tags 4096 text
  let c ← cs.head?
  let t ← reader.plan.replay xs c
  let a ← project grammar.interpret xs t
  return (text.toList,xs,c,t,a)

def earlier : Data := by_elab do
  let some d := generate old.projection.main | throwError "could not project the client"
  return Lean.toExpr d

def later : Data := by_elab do
  let some d := generate new.projection.main | throwError "could not project the server"
  return Lean.toExpr d

end

def input : Side → Data
  | .client => earlier
  | .server => later

variable (s : Side)

def text := String.ofList s.input.1
def tokens := s.input.2.1
def certificate := s.input.2.2.1
def root := s.input.2.2.2.1
def tree := s.input.2.2.2.2

def files : Files String := ⟨[],s.text⟩
def trees : Files Atom := ⟨[],s.tree⟩
def parse : Reader.Parse := ⟨[],s.certificate⟩

end Side

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames.Projection
