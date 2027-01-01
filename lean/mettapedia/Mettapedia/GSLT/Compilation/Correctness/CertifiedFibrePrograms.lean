module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedFibreInstallation
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveOfferCodes
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentOwnership
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# Wrapped bag languages and primitive proof menus
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Bags

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Paths (Mode Lines Chain)

def symbol (k spelling : String) : GrammarRule where
  label := k
  category := "T"
  params := []
  syntaxPattern := [.terminal spelling]

def wrapper : GrammarRule where
  label := "Bag"
  category := "T"
  params := [.simple "xs" (.collection .hashBag T)]
  syntaxPattern := [.terminal "items",.nonTerminal "xs"]
  collectionRepresentation := .wrapped

def ask : GrammarRule where
  label := "Ask"
  category := "T"
  params := [.simple "box" T]
  syntaxPattern := [.terminal "ask",.nonTerminal "box"]

def simple (name : String) (term : Pattern) : RewriteRule := ⟨name,[],[],term,done,none⟩

def witness (i : Nat) := Witness.rule i [] []
def chain (x : Pattern) (i : Nat) : Chain Witness := [((T,x),witness i,(T,done))]

namespace Phase

def argument : Phase → Bool → Pattern
  | .source,false => bag A A
  | .source,true => bag A B
  | .receiver,_ => .fvar "box"

def query (i : Phase) (mixed : Bool) : RewriteRule :=
  ⟨if mixed then "Mixed" else "Use",[("box",T)],[.relationQuery "mark" [i.argument mixed]],
    .apply "Ask" [.fvar "box"],done,none⟩

def symbols : Phase → List GrammarRule
  | .source => [symbol "A" "a",symbol "B" "b"]
  | .receiver => [symbol "C" "c"]

def program (i : Phase) : LanguageDef.Source :=
  LanguageDef.Source.ofRows ("Fibres." ++ i.title) [.plain "T"]
    (i.symbols ++ [wrapper,ask,symbol "Done" "done"]) []
    [simple "Left" (i.value 0),simple "Right" (i.value 1),i.query false,i.query true]

def offers (i : Phase) : Mode.Offers .presentation :=
  ([],[],[chain (i.value 0) 0,chain (i.value 1) 1])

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

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Bags
