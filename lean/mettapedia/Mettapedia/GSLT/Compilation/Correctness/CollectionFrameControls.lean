module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionFrames
public import Mettapedia.GSLT.Compilation.Correctness.FamilyVisitControls
meta import Mettapedia.GSLT.Compilation.Correctness.CollectionCongruence
meta import Mettapedia.GSLT.Compilation.Correctness.FamilyVisitControls
meta import Mettapedia.GSLT.Compilation.Correctness.HeadSeparation

/-!
# One rule position with two opaque heads at the same sort

The carriers agree on element and result types. The second member can
step while an earlier member stays inert. The named and structural
readings each keep their own carrier.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedCollections.Congruence.Examples

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ModuleGrammar (Entry)
open AuthoredCompilation (Family)
open AuthoredCompilation.Family.Controls (item atom constant carrier)

def call (k : CollType) : Clause := ⟨k,"p","q","r",by decide,by decide,by decide⟩

def advance : RewriteRule :=
  ⟨"Advance",[],[],atom "Seed",atom "Chosen",none⟩

def localTypes := [("p",item),("q",item),("r",.collection .hashBag item)]

def rewrite : RewriteRule :=
  ⟨"Member",localTypes,[.congruence (.fvar "p") (.fvar "q")],
    .collection .hashBag [.fvar "p"] (some "r"),
    .collection .hashBag [.fvar "q"] (some "r"),none⟩

def document : Document :=
  let blocks : List Block :=
    [.types [.plain "Item"],
     .terms [constant "Seed",constant "Chosen",constant "Stay",
       carrier "Group" "Item",carrier "More" "Item"] ["Group","More"],
     .rewrites [advance,rewrite]]
  Document.mk ⟨[],"Members",[⟨"Choices",[],.extend none blocks⟩],some (["Choices"],[])⟩ []

def read : Option Family := do
  let e ← Entry.choose ⟨[],document⟩ .nominal
  (Family.read e []).toOption

def seed := atom "Seed"
def chosen := atom "Chosen"
def stay := atom "Stay"
def input := [stay,seed,seed]
def output := [chosen,stay,seed]
def proof := (call .hashBag).proof 1 seed chosen [stay,seed] (.rule 0 [] [])

def heads : List (Option String) := [none,some "Group",some "More"]

def sort : Option String → TypeExpr
  | none => .collection .hashBag item
  | some _ => item

/-- The three frames preserve their heads. Changing the head, dropping a
repeated member or moving the answer back to the selected position
all fail exact replay. -/
def trials : Option Bool := do
  let a ← read
  let step :: rows := ResolvedCollections.table a.source.literals a.reading 0 | none
  let script (u : a.Use) := u.offer.annotations.collections.map Clause.label
  let pairs := heads.map fun f => [f,f]
  let test (u : a.Use) :=
    match script u with
    | [f,g] =>
      let j : ContextualReduction.Judgment := ⟨.empty,[],sort f,sort g⟩
      let issued (label : Option String) (out : List Pattern) :=
        (a.replay .empty j (value f .hashBag input) proof
          (value label .hashBag out) [u.offer,step.offer]).run 2
      decide (u.offer.position.val = 1 ∧ a.signature.rewrites.get u.offer.position = rewrite ∧
        u.result.source = (call .hashBag).rule "Member" localTypes f g ∧
        u.result.formation.premises = [.call [] item item]) &&
        (heads.all fun h => issued h output == decide (f = h)) &&
        !issued g [chosen,stay] && !issued g [stay,chosen,seed]
    | _ => false
  let stable (name : String) := HeadSeparation.check (· == name) a.source.literals a.signature
  return stable "Group" && stable "More" &&
    decide ((rows.map script).Perm pairs) && rows.all test

#guard trials == some true

def selections (k : CollType) :=
  Inputs.schematic.matchLeft ((call k).rule "Member" [] (some "Group") (some "Group"))
    (value (some "Group") (call k).kind input)

theorem duplicate :
    let c := call .hashBag
    let repeated := c.initial seed [stay,seed]
    selections .hashBag = [c.initial stay [seed,seed],repeated,repeated] := by
  rw [selections,Clause.enumerated]
  rfl

theorem vector :
    selections .vec = [(call .vec).initial stay [seed,seed]] ∧
    (call .vec).initial seed [stay,seed] ∉ selections .vec := by
  rw [selections,Clause.enumerated]
  decide

/-- A policy may license one carrier and leave the other opaque,
even though both carriers have result sort Item. -/
def policy : Control.FrameRelation ContextualReduction.Judgment where
  argument j f _ _ n next :=
    f = "Group" ∧ n = 0 ∧ j = ask .empty [] item ∧ next = ask .empty [] (sort none)
  element j k xs _ rest n next :=
    k = .hashBag ∧ rest = none ∧ n < xs.length ∧
      j = ask .empty [] (sort none) ∧ next = ask .empty [] item
  port _ _ _ _ _ _ := False
  group _ _ _ _ _ _ _ := False

def stage (a : Family) : Family.Stage := ⟨a,.empty,policy⟩

theorem licensed (a : Family) :
    Covers (stage a) .empty [] item item (some "Group") .hashBag input := by
  intro i h _ _ _ _ _ _
  exact ⟨_,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,h,rfl,rfl⟩

theorem denied (y : Pattern) :
    ¬ permits policy (ask .empty [] item) (ask .empty [] item)
      (some "More") .hashBag input 1 y := by
  rintro ⟨_,⟨bad,_⟩,_⟩
  contradiction

#print axioms licensed
#print axioms denied
#print axioms duplicate
#print axioms vector

end Mettapedia.GSLT.Compilation.Correctness.ResolvedCollections.Congruence.Examples
