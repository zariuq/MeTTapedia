module

public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionShared
public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUseControls
meta import Mettapedia.GSLT.Compilation.Correctness.TypedConversionEquations
meta import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUseControls

/-! # Converted queries, scoped children and repeated members

The Gate condition asks about A. Its provider returns B, so the
Alias equation is needed before matching the reply. A child under
a local binder can use a conversion at each of its three boundaries.
The ordinary equality can also present a child at the wrong sort.
The typed verifier rejects precisely that choice.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.TypedConversion.Controls

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open ResolvedEquations.Controls (a b item atom op data changed)
open ResolvedEquations.Use.Examples (gate aliasLaw localLaw consume outside)
open ResolvedEquations.Use (frame)
open EquationClosure (Theory)

def collapse : Equation :=
  ⟨"Forget",[("z",item)],[],.fvar "z",a,some ⟨[("z",[])],[⟨"z",.left,[],[]⟩]⟩⟩

def lang := LanguageDef.Source.ofRows "Sorts" [.plain "Item",.plain "Other"]
  [atom "A",atom "B",{atom "O" with category := "Other"},op .wrapped "Red",op .wrapped "Blue"]
  [gate,localLaw,aliasLaw,collapse,changed] [consume]

def service : RelationEnv :=
  ⟨fun name xs => if (name == "pair" || name == "ok") && xs == [a] then [[b]] else []⟩

def reading := (TypedOccurrenceReader.read lang
  [⟨"ok",[item]⟩,⟨"pair",[item]⟩,⟨"identity",[.arrow item item]⟩]).toOption.get (by decide +kernel)

def ask (name : String) : Query := ⟨⟨name,[a],[b]⟩,[a],[],[a]⟩

def passage (x : Pattern) : Passage := ⟨.bvar 0,x,a,b,a⟩

def child {I : Type} (i : I) (x : Pattern) : Tree I :=
  .call (passage x) (.rule i [("z",x)] []) [] []

def unchanged : Conversion ⊥ := inspectEquality ScopedSearch.unchanged ScopedSearch.unchanged_exact

/-- Only Gate and Alias are installed. The ordinary equality explorer
itself supplies the conversion required by this port. -/
def convertedGate : Except String Bool := do
  let all := ResolvedEquations.level lang reading 0
  let some q := all.equations[0]? | throw "no gate"
  let some law := all.equations[2]? | throw "no alias"
  let B : ResolvedEquations.Tables lang reading := ⟨[q,law],[]⟩
  let fire (change : Conversion (equivalentSetoid service B.language)) (reply : Query) :=
    (Law.replay q .forward .all [] a b (.rule [] []) service B.rules [.query reply []]
      (OpenTypingSearch.typed lang .empty) change).run 1
  let exactAt :=
    Law.replay q .forward .all [] a b (.rule [] []) service B.rules [.query (ask "pair") []]
      (OpenTypingSearch.typed lang .empty) unchanged
  let known := conditional service B.language [a,b]
  return fire known (ask "pair") && !(exactAt.run 1) &&
    !(fire known {ask "pair" with shown := [b]}) &&
    !(fire known {ask "pair" with use := ⟨"pair",[b],[b]⟩})

#guard convertedGate.toOption == some true

/-- A finite family of actual conversions in the full test table. -/
def representative (p : Pattern) := if p ∈ [a,b,outside,.bvar 0] then a else p
abbrev sample := Setoid.ker representative

def compareValues : Conversion sample := fun x y =>
  OpenTypingSearch.Test.exactTest (representative x = representative y)

private theorem maps_to (p : Pattern) :
    (equivalentSetoid service lang).r p (representative p) := by
  unfold representative
  split
  · rename_i member
    have used : EquationClosure.Instance .schematic service lang (equivalentSetoid service lang)
        collapse .forward 1 p a := by
      unfold EquationClosure.Instance
      dsimp only
      rw [ite_eq_left (by decide +kernel)]
      refine ⟨rfl,[("z",p)],?_,[],_,.equationalNil _,?_⟩
      all_goals
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl | rfl | rfl <;> decide +kernel
    rw [← equivalent_fixed]
    exact .rel _ _ (.apply .hole (.inr ⟨collapse,by decide +kernel,.forward,1,used⟩))
  · exact (equivalentSetoid _ _).iseqv.refl _

theorem actual : EquationClosure.Below sample (equivalentSetoid service lang) := by
  intro x y eq
  change representative x = representative y at eq
  have one := maps_to x
  rw [eq] at one
  exact (equivalentSetoid _ _).iseqv.trans one ((equivalentSetoid _ _).iseqv.symm (maps_to y))

def localPort := Premise.scopedStep ⟨[item],item,.bvar 0,a⟩

/-- The untyped guard can really enter the child at O, return A as
B and present B to its caller as A. All three comparisons hold. -/
theorem untyped_child :
    Inputs.PremiseValid .schematic service lang (frame localLaw .forward) [] localPort
      (.premiseStep (.rule 0 [("z",outside)] []) b [] []) []
      (.equational (equivalentSetoid service lang)) := by
  apply Inputs.PremiseValid.equationalStep (source := .bvar 0) (target := a)
    (instantiated := .bvar 0) (redex := outside) (contractum := a)
  · rfl
  · decide +kernel
  · exact actual (.bvar 0) outside ((compareValues _ _).sound 0 (by decide +kernel))
  · exact .equationalRule (rule := consume) (final := [("z",outside)])
      (by decide +kernel) (by decide +kernel) (.equationalNil _) (by decide +kernel)
  · exact actual a b ((compareValues _ _).sound 0 (by decide +kernel))
  · exact ⟨a,actual b a ((compareValues _ _).sound 0 (by decide +kernel)),by decide +kernel⟩
  · decide +kernel

/-- No choice of child formation or of equivalence can make O an Item. -/
theorem wrong_child {I : Type} (P : Operations I) (i : I) (T : Theory) :
    ¬ Action P .all (HasType lang .empty) T [] [] []
      (premise service lang (frame localLaw .forward) localPort)
      (.call [item] item item) (child i outside) := by
  intro valid
  have bad : HasType lang .empty [item] outside item := (step_types valid.2.2.2.1).1
  obtain ⟨n,later⟩ := (OpenTypingSearch.typed lang .empty [item] outside item).complete bad
  exact Bool.false_ne_true (later n le_rfl)

def scopedCalls : Except String Bool := do
  let B := ResolvedEquations.level lang reading 0
  let some step := B.equations[1]? | throw "no child"
  let some each := B.equations[4]? | throw "no members"
  let some i := (List.finRange B.language.rewrites.length).head? | throw "no rewrite"
  let trial (v : ResolvedEquations.Visit lang reading) s t d gs :=
    (Law.replay v .forward .all [] s t d service B.rules gs
      (OpenTypingSearch.typed lang .empty) compareValues).run 0
  let bs : Bindings := [("seq",.collection .vec [a,a] none)]
  let one : Tree B.rules.Site := .query (ask "ok") (bindParameter bs "x" a)
  let unmodified : Tree B.rules.Site :=
    .call ⟨.bvar 0,.bvar 0,a,a,a⟩ (.rule i [("z",.bvar 0)] []) [] []
  let same := (Law.replay step .forward .instantiated [] a b (.rule [] []) service B.rules
    [unmodified] (OpenTypingSearch.typed lang .empty) unchanged).run 0
  let items ws := trial each (data "Red" [a,a]) (data "Blue" [a,a]) (.rule bs bs) [.each ws]
  return B.equations.map (·.offer.position.val) == [0,1,2,3,4] &&
    trial step a b (.rule [] []) [child i a] && !(trial step a b (.rule [] []) [child i outside]) &&
    same && items [one,one] && !(items [one]) &&
    (Tree.obligations [child i a,one,one]).equalities ==
      [(.bvar 0,a),(a,b),(b,a),(b,a),(b,a)]

#guard scopedCalls.toOption == some true

/-- A judgment can observe the presentation of a binder. Matching
itself ignores binder labels. Therefore checking the filled columns
alone cannot in general establish all the provider's object judgments. -/
def canonical (Γ : List TypeExpr) (term : Pattern) (ty : TypeExpr) :=
  HasType lang .empty Γ term ty ∧ term.hasCanonicalBinderMetadata

def plain := Pattern.lambda none (.bvar 0)
def displayed := Pattern.lambda (some "z") (.bvar 0)
def identityQuery : Query := ⟨⟨"identity",[plain],[displayed]⟩,[displayed],[],[plain]⟩
def supplyName : RelationEnv :=
  ⟨fun name xs => if name == "identity" && xs == [plain] then [[displayed]] else []⟩
def here : Frame := ⟨.apply "" [],none,0⟩
def requested := Premise.relationQuery "identity" [plain]
def value := TypeExpr.arrow item item

def checked (policy : Columns) :=
  Action (source supplyName reading.sites) policy canonical ⊥ [] [] []
    (premise supplyName lang here requested) (.relation [value]) (.query identityQuery [])

theorem identity_columns :
    Nonempty (TypedOccurrences.WithTyping.Port supplyName lang reading.sites canonical [] [] here []
      requested (.relation [value]) (.base []) []) ∧
    checked .instantiated ∧ ¬ checked .all := by
  have argument : canonical [] plain value :=
    ⟨(OpenTypingSearch.typed lang .empty [] plain value).sound 0 (by decide +kernel),by decide +kernel⟩
  refine ⟨⟨.relation (by decide +kernel) ⟨[plain],by decide +kernel,.cons argument .nil⟩⟩,
    ?_,?_⟩
  · exact ⟨rfl,by decide +kernel,by decide +kernel,.cons rfl .nil,
      by decide +kernel,by decide +kernel,by decide +kernel,.cons argument .nil⟩
  · intro ok
    have raw : List.Forall₂ (canonical []) [displayed] [value] := ok.2.2.2.2.2.2.2.2.1
    exact Bool.false_ne_true (List.forall₂_cons.mp raw).1.2

#print axioms identity_columns
#print axioms actual
#print axioms untyped_child
#print axioms wrong_child

end Mettapedia.GSLT.Compilation.Correctness.TypedConversion.Controls
