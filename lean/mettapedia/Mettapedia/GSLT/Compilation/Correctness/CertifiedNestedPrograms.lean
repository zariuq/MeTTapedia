module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedNestedInstallation
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveOfferCodes
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentOwnership
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# The two installed languages and their primitive menus
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Transfers

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Paths (Mode Lines Chain)

def symbol (k spelling : String) : GrammarRule where
  label := k
  category := "T"
  params := []
  syntaxPattern := [.terminal spelling]

def ask : GrammarRule where
  label := "Ask"
  category := "T"
  params := [.simple "x" T]
  syntaxPattern := [.terminal "ask",.nonTerminal "x"]

def simple (name : String) (term : Pattern) : RewriteRule := ⟨name,[],[],term,B,none⟩

def query (name head : String) : RewriteRule :=
  ⟨name,[("x",T)],[.relationQuery head [.fvar "x"]],.apply "Ask" [.fvar "x"],constant "Done",none⟩

def language (name : String) (init : GrammarRule) (steps : List RewriteRule) :=
  LanguageDef.Source.ofRows name [.plain "T"] [init,symbol "B" "b",ask,symbol "Done" "done"] [] steps

def witness (i : Nat) := Witness.rule i [] []
def chain (x : Pattern) (i : Nat) : Chain Witness := [((T,x),witness i,(T,B))]
def reflexive (x : Pattern) : Lines := [(.conv x x,.refl)]

namespace Phase

def program : Phase → LanguageDef.Source
  | .early => Transfers.language "Transfers.Early" (symbol "A" "a")
      [simple "First" A,simple "Again" A,query "Use" "valid"]
  | .late => Transfers.language "Transfers.Late" (symbol "C" "c")
      [query "Read" "accepted",simple "Primary" C,simple "Secondary" C]

def offers : Phase → Mode.Offers .presentation
  | .early => ([witness 0],[reflexive A],[chain A 0,chain A 1])
  | .late => ([witness 1],[reflexive C],[chain C 2,chain C 1])

variable (i : Phase)

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem projection : i.image.map (·.program) = some i.program := by
  cases i <;> kernel_reflexivity

theorem installed_program : i.stage.definition = i.program := by
  have eq := i.projection
  rw [exposed,Option.map_some,Option.some.injEq] at eq
  exact eq

def menu : Catalog := ⟨i.setup i.program,i.offers⟩

theorem installed_menu : install i.stage .empty .presentation i.offers = i.menu := by
  have eq : selectedSteps i.stage .empty = i.setup i.program :=
    i.setup_eq.trans (congrArg i.setup i.installed_program)
  exact congrArg (fun s => configured .presentation s i.offers) eq

end Phase

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Transfers
