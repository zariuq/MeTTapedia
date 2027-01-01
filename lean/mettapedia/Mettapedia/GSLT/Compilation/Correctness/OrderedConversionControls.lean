module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConversionTransport
public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionSupport

/-!
# A provider reply converted after an arity change

The source asks for known(A), receives B and uses B = A before
matching. The target asks for recorded(Wrap(C)), receives D and
uses D = Wrap(C). A provider returning Wrap(C) instead would allow
a literal proof with exactly the same erased witness and endpoints.
The selected record still asks for D.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Converted

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open TypedConversion (Query source Step Conversion supportStep)
open TypedConversion renaming Tree → Receipt
open Receipts (index transport)
open Control.OperatorTemplates (term)

def obj := TypeExpr.base "T"
def symbol (key : String) : GrammarRule where
  label := key
  category := "T"
  params := []
  syntaxPattern := [.terminal key]

def wrapper : GrammarRule where
  label := "Wrap"
  category := "T"
  params := [.simple "x" obj]
  syntaxPattern := [.terminal "wrap",.nonTerminal "x"]

def a := Pattern.apply "A" []
def b := Pattern.apply "B" []
def c := Pattern.apply "Wrap" [.apply "C" []]
def d := Pattern.apply "D" []

def use (key : String) (s t : Pattern) : RewriteRule :=
  ⟨"Use",[],[.relationQuery key [s]],s,t,none⟩
def parent (s t : Pattern) : RewriteRule :=
  ⟨"Parent",[],[.congruence s t],t,s,none⟩
def law (s t : Pattern) : Equation := ⟨"Alias",[],[],t,s,some ⟨[],[]⟩⟩

def earlier := LanguageDef.Source.ofRows "Client" [.plain "T"] [symbol "A",symbol "B"]
  [law a b] [use "known" a b,parent a b]
def later := LanguageDef.Source.ofRows "Server" [.plain "T"] [symbol "C",symbol "D",wrapper]
  [law c d] [parent c d,use "recorded" c d]

def old := (TypedOccurrenceReader.read earlier [⟨"known",[obj]⟩]).toOption.get (by decide +kernel)
def new := (TypedOccurrenceReader.read later [⟨"recorded",[obj]⟩]).toOption.get (by decide +kernel)

def input : old.sites.Site := (ModuleReplay.accept old {position := 0}).get (by decide +kernel)
def outer : old.sites.Site := (ModuleReplay.accept old {position := 1}).get (by decide +kernel)
def first : new.sites.Site := (ModuleReplay.accept new {position := 0}).get (by decide +kernel)
def second : new.sites.Site := (ModuleReplay.accept new {position := 1}).get (by decide +kernel)

def renumber (i : Nat) := if i = 0 then 1 else 0
def site (i : old.sites.Site) := if index old.sites i = 0 then second else first

def change : Image :=
  ⟨.templates [⟨"A",0,c,rfl⟩,⟨"B",0,d,rfl⟩] renumber,
    fun r => if r = "known" then "recorded" else r⟩

theorem positions (i : old.sites.Site) :
    index new.sites (site i) = change.plan.site (index old.sites i) := by
  change _ = renumber (index old.sites i)
  unfold site renumber
  split
  · exact (by decide +kernel : index new.sites second = 1)
  · exact (by decide +kernel : index new.sites first = 0)

def provide (name : String) (argument reply : Pattern) : RelationEnv :=
  ⟨fun rel xs => if rel = name ∧ xs = [argument] then [[reply]] else []⟩

def client := provide "known" a b
def server := provide "recorded" c d
def rival := provide "recorded" c c

def proof (reply : Pattern) : Receipt old.sites.Site :=
  .rule outer [] [.call ⟨a,a,b,b,b⟩
    (.rule input [] [.query ⟨⟨"known",[a],[reply]⟩,[a],[],[a]⟩ []]) [] []]

def sent := change.tree site (proof b)
def alternate := change.tree site (proof a)

def collapse (s t x : Pattern) := if x = t then s else x
def test (s t : Pattern) : Conversion (Setoid.ker (collapse s t)) :=
  fun x y => OpenTypingSearch.Test.exactTest (collapse s t x = collapse s t y)

theorem read :
    (transport change site client server .all .empty (test a b) (test c d) [] obj obj b a
      (proof b)).run 0 := by
  decide +kernel

local instance : DecidableEq Witness := witnessEq

theorem recorded :
    sent.ports.queries = [⟨"recorded",[c],[d]⟩] ∧
    sent.ports.equalities = [(c,c),(d,d),(d,c),(d,d)] ∧
    (proof b).witness (index old.sites) = (proof a).witness (index old.sites) ∧
    sent.witness (index new.sites) = alternate.witness (index new.sites) := by
  decide +kernel

theorem erased :
    checkStep rival later d (sent.witness (index new.sites)) = some c ∧
    checkStep server later d (sent.witness (index new.sites)) = none := by
  decide +kernel

theorem client_equation : (equivalentSetoid client earlier).r b a := by
  have used : EquationClosure.Instance .schematic client earlier (equivalentSetoid client earlier)
      (law a b) .forward 0 b a := by
    unfold EquationClosure.Instance
    dsimp only
    rw [ite_eq_left (by decide +kernel)]
    exact ⟨rfl,[],by decide +kernel,[],_,.equationalNil _,by decide +kernel⟩
  rw [← equivalent_fixed]
  exact .rel _ _ (.apply .hole (.inr ⟨law a b,by decide +kernel,.forward,0,used⟩))

theorem server_equation : (equivalentSetoid server later).r d c := by
  have used : EquationClosure.Instance .schematic server later (equivalentSetoid server later)
      (law c d) .forward 0 d c := by
    unfold EquationClosure.Instance
    dsimp only
    rw [ite_eq_left (by decide +kernel)]
    exact ⟨rfl,[],by decide +kernel,[],_,.equationalNil _,by decide +kernel⟩
  rw [← equivalent_fixed]
  exact .rel _ _ (.apply .hole (.inr ⟨law c d,by decide +kernel,.forward,0,used⟩))

#print axioms read
#print axioms recorded
#print axioms erased

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Converted
