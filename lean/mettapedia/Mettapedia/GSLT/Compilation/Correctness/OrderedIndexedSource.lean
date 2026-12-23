module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedProjection
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedLibrary
meta import Mettapedia.GSLT.Compilation.Correctness.CertifiedProjection
meta import Mettapedia.GSLT.Compilation.Correctness.CertifiedTree
meta import Mettapedia.GSLT.Compilation.Correctness.CertifiedSource
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammarSource
meta import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Literals
meta import Lean.Elab.BuiltinNotation

/-!
# Source of the indexed provider examples

IndexedScopes imports a library whose selected dependency is
ArgumentMaps.Indexed. The library used here contains that theory.
The importing file includes the outer and inner Pi binders, the
Down equation and the two different image requests.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Indexed

open ModuleGrammar Notation
open ReceivingOrigins.Literals (table)
open Mettapedia.GSLT.Parsing.ClassAwareParserPackCertificate (Certificate)
open Mettapedia.GSLT.Parsing.PresentationExprSemantics (CST)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open CertifiedStages.Partitions (grammar)

namespace Library

def text := "Module ArgumentMaps {
  Theory Indexed() {
    Inductives {
      Nat parameters () indices () : Type {
        Zero () : Nat;
        Succ (n : Nat) : Nat;
      }
      TagValue parameters () indices (n : Nat) : Type {
        Tag (n : Nat) : TagValue n;
      }
    }
  }
  theory Indexed()
}
"

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

noncomputable def characters : List Char := by_elab return Lean.toExpr text.toList

def tokens : Input := by_elab do
  let some xs := scan table text.toList | throwError "could not scan indexed library declarations"
  return Lean.toExpr xs

theorem spelling : String.ofList characters = text := by kernel_reflexivity

def certificate : Certificate := by_elab do
  let some (candidate :: _) := reader.tags 4096 text | throwError "could not parse indexed library declarations"
  return Lean.toExpr candidate

def rootTree : CST := by_elab do
  let some t := reader.plan.replay tokens certificate | throwError "invalid indexed library parse certificate"
  return Lean.toExpr t

def tree : Atom := by_elab do
  let some t := project grammar.interpret tokens rootTree | throwError "indexed library projection failed"
  return Lean.toExpr t

end

end Library

def text := "import \"../../argument_maps.module\" as base
Module IndexedScopes {
  Theory Outer() {
    base.Indexed()
    Judgments { mark[n : Nat] -> [f : [i : Nat] TagValue n]; }
  }
  Theory Inner() {
    base.Indexed()
    Judgments { mark[n : Nat] -> [f : [i : Nat] TagValue i]; }
  }
  Theory Image() {
    base.Indexed()
    Judgments { view[k : Nat] -> [t : TagValue k]; }
  }
  Theory Lifted() {
    base.Indexed()
    Judgments { view[k : Nat] -> [f : [i : Nat] TagValue k]; }
  }
  Theory Converted() {
    Outer()
    Equations { Down . |- \"Succ\"(\"Zero\"()) = \"Zero\"(); }
    Rewrites {
      Ask . | mark(\"Zero\"(), ^i.\"Tag\"(\"Zero\"())) |- \"Zero\"() ~> \"Succ\"(\"Zero\"());
    }
  }
  Theory Shifted() {
    Image()
    Equations { Down . |- \"Succ\"(\"Zero\"()) = \"Zero\"(); }
    Rewrites {
      Ask . | view(\"Succ\"(\"Zero\"()), \"Tag\"(\"Succ\"(\"Zero\"())))
        |- \"Zero\"() ~> \"Succ\"(\"Zero\"());
    }
  }
  Theory Fixed() {
    Image()
    Equations { Down . |- \"Succ\"(\"Zero\"()) = \"Zero\"(); }
    Rewrites {
      Ask . | view(\"Zero\"(), \"Tag\"(\"Zero\"())) |- \"Zero\"() ~> \"Succ\"(\"Zero\"());
    }
  }
  theory Outer()
}
"

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

noncomputable def characters : List Char := by_elab return Lean.toExpr text.toList

def tokens : Input := by_elab do
  let some xs := scan table text.toList | throwError "could not scan indexed module declarations"
  return Lean.toExpr xs

theorem spelling : String.ofList characters = text := by kernel_reflexivity

def certificate : Certificate := by_elab do
  let some (candidate :: _) := reader.tags 4096 text | throwError "could not parse indexed module declarations"
  return Lean.toExpr candidate

def rootTree : CST := by_elab do
  let some t := reader.plan.replay tokens certificate | throwError "invalid indexed module parse certificate"
  return Lean.toExpr t

def tree : Atom := by_elab do
  let some t := project grammar.interpret tokens rootTree | throwError "indexed module projection failed"
  return Lean.toExpr t

end

def key := "../../argument_maps.module"
def files : Files String := ⟨[(key,Library.text)],text⟩
def parse : Reader.Parse := ⟨[Library.certificate],certificate⟩
def trees : Files Atom := ⟨[(key,Library.tree)],tree⟩

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Indexed
