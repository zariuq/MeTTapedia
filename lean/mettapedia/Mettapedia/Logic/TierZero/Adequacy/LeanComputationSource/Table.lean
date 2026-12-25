module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.PartsOfTexts
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.PartsOfTexts
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Semantics
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Semantics
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr

/-!
# What the inferences of Lean's kernel rest on

The inferences of `LeanComputationSource.Text` are sorted into five lists.

* `ground`: what is known of Lean's logic. These are its inferences without those that assume a declaration or the
  motive of a recursor, the inferences of the kernel about the values of universe levels, and the two facts that connect
  these values with the logic. Five judgments speak of the values of levels: `parameter`, `nonzero`, `leveled`, `lower`
  and `within`. What they mean is not said by inferences.
* `aboutNames`: two facts about the declarations of a file.
* `meanings`: the inferences by which the further judgments of the kernel hold.
* `facts`: what these judgments have in common, shown by cases and by induction.
* `clauses`: the inferences of the kernel, without those about the values of levels. A few of them ask that two terms
  differ. They hold without this premise, and it is left out here (`withoutClaims`).

`rules` is everything in this order. A fact is shown from what stands before it, and a clause from what stands before
the first clause. All lists are written out, so that a check looks an inference up and does not compute it.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## The operations and the judgments -/

/-- The sort formers and the operations of the text, in numbers. -/
def table : DefinitionCode :=
  evaluated% (tableOf (provedNumbers formers text.constructors text.judgments) [] [])

/-- The fields of the judgments of the text, in numbers. -/
def judgmentArities : List (List Arity) := evaluated% (text.judgments.map fun s => s.body.form.fields.map fun p =>
  codeField (provedNumbers formers text.constructors text.judgments) (Listed.parameters s.names).number p.arity)

/-- The judgments about the values of universe levels. -/
def levelJudgments : List Nat :=
  evaluated% (["parameter", "nonzero", "leveled", "lower", "within"].map judgmentNames.idxOf)

/-- Whether an inference concludes something about the values of universe levels. -/
def aboutLevels (c : InferenceCode) : Bool := (judgmentOf c.conclusion).any levelJudgments.contains

/-! ## What is known of the logic -/

/-- The judgments that no list of hypotheses has: that a file declares something, and the motive of a recursor. -/
def unlisted : List Nat := evaluated% (["issued", "motive"].map judgmentNames.idxOf)

/-- Whether an inference assumes nothing of this kind. -/
def listed (c : InferenceCode) : Bool :=
  c.premises.all fun p => p.hypotheses.all fun h => !(judgmentOf h).any unlisted.contains

/-- The places of the inferences about the values of levels, and of the two facts that connect them with the logic. -/
def levelPlaces : List Nat := evaluated% (((List.range firstFact).filter fun i =>
  Nat.ble firstOwn i && (codes[i]?).any aboutLevels) ++ ["FactParameter", "FactEqual"].map names.idxOf)

/-- **What is known of Lean's logic.** -/
def ground : List InferenceCode := evaluated% ((codes.take firstOwn).filter listed ++ part codes levelPlaces)

/-- **Two facts about the declarations of a file**: a declared constant is the same as itself, and it is declared in one
way. -/
def aboutNames : List InferenceCode := evaluated% (part codes (["FactSame", "FactName"].map names.idxOf))

/-! ## What the further judgments mean -/

/-- Whether this is the name of a fact. -/
def isFact (name : String) : Bool := name.startsWith "Fact" || name.startsWith "Lemma"

/-- The places of the inferences that say what the further judgments of the kernel mean. -/
def meaningPlaces : List Nat := evaluated% ((List.range names.length).filter fun i =>
  Nat.ble firstFact i && !(names[i]?).any isFact)

/-- **The inferences by which the further judgments of the kernel hold.** -/
def meanings : List InferenceCode := evaluated% (part codes meaningPlaces)

/-- The places of the facts about these judgments. -/
def factPlaces : List Nat := evaluated% ((List.range names.length).filter fun i => Nat.ble firstFact i &&
  (names[i]?).any fun name => isFact name &&
    !(["FactParameter", "FactEqual", "FactSame", "FactName"].contains name))

/-- **What these judgments have in common.** -/
def facts : List InferenceCode := evaluated% (part codes factPlaces)

/-! ## The inferences of the kernel -/

/-- An inference without the premises that are claims. -/
def withoutClaims (c : InferenceCode) : InferenceCode :=
  { c with premises := c.premises.filter fun p => (judgmentOf p.judgment).any (Nat.blt · firstClaim) }

/-- The places of the inferences of the kernel, without those about the values of levels. -/
def clausePlaces : List Nat := evaluated% ((List.range firstFact).filter fun i =>
  Nat.ble firstOwn i && !(codes[i]?).any aboutLevels)

/-- **The inferences of the kernel.** -/
def clauses : List InferenceCode := evaluated% ((part codes clausePlaces).map withoutClaims)

/-! ## Everything in one list -/

/-- **Everything in the order in which it is shown.** -/
def rules : List InferenceCode := evaluated% (ground ++ (aboutNames ++ (meanings ++ (facts ++ clauses))))

/-- The names of these inferences. -/
def ruleNames : List String := evaluated% (((names.zip codes).take firstOwn |>.filter (listed ·.2) |>.map (·.1)) ++
  part names (levelPlaces ++ ["FactSame", "FactName"].map names.idxOf ++ meaningPlaces ++ factPlaces ++ clausePlaces))

/-- The place of the first inference that says what a judgment of the kernel means. -/
def firstMeaning : Nat := evaluated% ((ground ++ aboutNames).length)

/-- The place of the first of the facts that are shown by cases and by induction. -/
def firstShown : Nat := evaluated% ((ground ++ (aboutNames ++ meanings)).length)

/-- The place of the first inference of the kernel. -/
def firstClause : Nat := evaluated% ((ground ++ (aboutNames ++ (meanings ++ facts))).length)

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
