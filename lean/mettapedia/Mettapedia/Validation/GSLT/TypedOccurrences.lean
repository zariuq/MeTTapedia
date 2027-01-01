module

public import Mettapedia.GSLT.Compilation.Correctness.TypedOccurrenceReader
public import Mettapedia.GSLT.Compilation.Correctness.RuleVisits
meta import Mettapedia.GSLT.Compilation.Correctness.TypedOccurrenceReader

/-!
# Selection of typed occurrences

The first call computes a structured answer. Its argument feeds the
second call, which cites the very same derivation and must agree on
the answer. The witness contains both citations in order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TypedOccurrences

open Mettapedia.OSLF.MeTTaIL
open Syntax Match Engine ReferenceStep
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences

def ty : TypeExpr := .base "Term"
def seed : Pattern := .apply "Seed" []
def run : Pattern := .apply "Run" []
def ask (x : Pattern) : Pattern := .apply "Ask" [x]
def answer (x : Pattern) : Pattern := .apply "Answer" [x]
def varX : Pattern := .fvar "x"

def nullary (c : String) : GrammarRule :=
  {label := c, category := "Term", params := [], syntaxPattern := [.terminal c]}

def unary (c : String) : GrammarRule :=
  {label := c, category := "Term", params := [.simple "t" ty],
   syntaxPattern := [.terminal c, .nonTerminal "t"]}

def leaf : RewriteRule := ⟨"Get", [], [], ask seed, answer seed, none⟩
def parent : RewriteRule :=
  ⟨"Twice", [("x",ty)], [.congruence (ask seed) (answer varX),
    .congruence (ask varX) (answer varX)], run, varX, none⟩

def language : LanguageDef.Source :=
  ⟨"Calls",[.plain "Term"],[nullary "Seed",nullary "Run",unary "Ask",unary "Answer"],
    [],[leaf,parent]⟩

def sites : Sites language where
  Site := Fin 2
  index := fun i => i
  formation i := if i.val = 0 then ⟨ty,ty,[],[]⟩ else
    ⟨ty,ty,[("x",[],ty)],[.call [] ty ty,.call [] ty ty]⟩

abbrev Typed (p : Pattern) : Prop := HasType language FreeTypeContext.empty [] p ty

theorem seed_typed : Typed seed :=
  .constructor (rule := nullary "Seed") (by simp [language])
    (by simp [UsesBareCollection,nullary,GrammarRule.bareParams]) .nil

theorem run_typed : Typed run :=
  .constructor (rule := nullary "Run") (by simp [language])
    (by simp [UsesBareCollection,nullary,GrammarRule.bareParams]) .nil

theorem ask_typed : Typed (ask seed) :=
  .constructor (rule := unary "Ask") (by simp [language])
    (by simp [UsesBareCollection,unary,GrammarRule.bareParams,ty])
    (.cons (by simp [MatchesParameterRepresentation]) rfl seed_typed .nil)

theorem answer_typed : Typed (answer seed) :=
  .constructor (rule := unary "Answer") (by simp [language])
    (by simp [UsesBareCollection,unary,GrammarRule.bareParams,ty])
    (.cons (by simp [MatchesParameterRepresentation]) rfl seed_typed .nil)

abbrev TraceHere := Trace RelationEnv.empty language sites FreeTypeContext.empty [] ty ty
abbrev StepHere := Step RelationEnv.empty language sites FreeTypeContext.empty [] ty ty

def first : Witness := .rule 0 [] []
def solution : Bindings := [("x",seed)]
def citation : Witness := .premiseStep first (answer seed) solution solution
def twice : Witness := .rule 1 [] [citation,citation]

theorem solved : Assigned language FreeTypeContext.empty [] [("x",[],ty)] solution := by
  intro x Δ a mem t found
  simp at mem
  obtain ⟨rfl,rfl,rfl⟩ := mem
  change some seed = some t at found
  rw [← Option.some.inj found]
  exact seed_typed

def child : TraceHere (ask seed) first (answer seed) :=
  .rule (sites := sites) (0 : Fin 2) ask_typed (by decide +kernel) (by intro _ _ _ h; contradiction)
    (.nil .nil) (by decide +kernel) answer_typed

def trace : TraceHere run twice seed :=
  .rule (sites := sites) (1 : Fin 2) run_typed (by decide +kernel) (by intro _ _ _ _ _ h; contradiction)
    (.cons solution
      (.call (s := ask seed) (t := answer varX) rfl (.ordinary _ _ _ _ _ List.suffix_rfl)
        rfl (by decide +kernel) child (by decide +kernel) (by decide +kernel)) solved
      (.cons solution
        (.call (s := ask varX) (t := answer varX) rfl (.ordinary _ _ _ _ _ List.suffix_rfl)
          rfl (by decide +kernel) child (by decide +kernel) (by decide +kernel)) solved
        (.nil (.supplied (by decide +kernel) .nil))))
    (by decide +kernel) seed_typed

theorem two_citations : StepHere run twice seed := ⟨trace⟩

theorem replay : checkStep RelationEnv.empty language run twice = some seed :=
  two_citations.replays (fun _ => rfl)

theorem missing_citation : ¬ StepHere run (.rule 1 [] [citation]) seed := by
  intro short
  obtain ⟨⟨i,hi⟩,index,_,_,count⟩ := short.site
  change i = 1 at index
  subst i
  change 2 = 1 at count
  contradiction

theorem wrong_answer : ¬ StepHere run twice run := by
  intro bad
  have eq := Option.some.inj (replay.symm.trans (bad.replays (fun _ => rfl)))
  contradiction

/-- Check the displayed formations independently by reconstructing them
from the actual rule indices. -/
def bothSites : Except String Bool := do
  let r ← TypedOccurrenceReader.read language []
  let a ← r.atRule ⟨0,by decide⟩
  let b ← r.atRule ⟨1,by decide⟩
  return a.formation = sites.formation (0 : Fin 2) && b.formation = sites.formation (1 : Fin 2) &&
    a.intrinsic.1.length = 0 && b.intrinsic.1.length = 2 && r.covers

#guard bothSites.toOption = some true

def identityRule : RewriteRule :=
  ⟨"Rename",[],[],.lambda (some "x") (.fvar "x"), .lambda (some "y") (.bvar 0),none⟩

def ambiguous : LanguageDef.Source :=
  ⟨"TwoSorts",[.plain "A",.plain "B"],[],[],[identityRule]⟩

/-- A binder may have either of two ground sorts. No unique sort can
be inferred from the body. The two sides of the rewrite must agree. -/
def alternatives : Except String Bool := do
  let r ← TypedOccurrenceReader.read ambiguous []
  let i : Fin ambiguous.rewrites.length := ⟨0,by decide⟩
  let sortOf := Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricImports.ordinarySort
    (Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDecode.heads r.source.families)
  let a ← sortOf (.base "A")
  let b ← sortOf (.base "B")
  let f ← r.check i [a,a]
  let g ← r.check i [b,b]
  return (r.atRule i).toOption.isNone && (r.check i [a,b]).toOption.isNone &&
    f.formation.input = .arrow (.base "A") (.base "A") &&
    g.formation.input = .arrow (.base "B") (.base "B") &&
    f.formation.input ≠ g.formation.input

#guard alternatives.toOption = some true

def allGrammar : GrammarRule :=
  {label := "All", category := "Term", params := [.simple "xs" (.collection .vec ty), .simple "x" ty],
   syntaxPattern := [.terminal "all",.nonTerminal "xs",.nonTerminal "x"]}

def allRule (carrier : String) : RewriteRule :=
  ⟨"Disjoint", [("xs",.collection .vec ty),("x",ty)],
    [.forAll carrier "x" (.forAll "xs" "y" (.freshness ⟨"x",.fvar "y"⟩))],
    .apply "All" [.fvar "xs",varX],varX,none⟩

def quantified (carrier : String) : LanguageDef.Source :=
  ⟨"Quantified", [.plain "Term"], [allGrammar], [], [allRule carrier]⟩

/-- Each member introduces a local variable, even when its spelling
shadows an outer formal. Returning the formal outside the quantifiers
therefore uses the argument of All. -/
def nested (carrier : String) : Except String Bool := do
  let r ← TypedOccurrenceReader.read (quantified carrier) []
  let f ← r.atRule ⟨0,by simp [quantified]⟩
  return f.formation.premises = [.each [] ty (.each [] ty .fresh)] &&
    f.formation.locals = [("xs",[],.collection .vec ty),("x",[],ty)] &&
    f.intrinsic.1.length = 1

#guard (nested "xs").toOption = some true
#guard (nested "x").toOption.isNone

def other : TypeExpr := .base "Other"
def ordered : List Pattern := [.bvar 0,.bvar 1]
def exchanged : List Pattern := [.bvar 1,.bvar 0]

/-- At the binding site the argument order may be different from the
order at the premise. The local telescope always starts with the
innermost binder. -/
def dependence (types : List TypeExpr) (binding request : List Pattern) (q : Nat := 0) :
    RuleBindingSpec where
  dependencies := [("F",types),("G",types)]
  occurrences := [⟨"F",.left,[0,0],binding⟩,
    ⟨"F",.premise 0 q 0,[],request⟩,
    ⟨"G",.premise 0 q 1,[],ordered⟩,⟨"G",.right,[0,0],binding⟩]

def declared (types : List TypeExpr) (binding request : List Pattern) : RewriteRule :=
  let binder (v : String) := Pattern.lambda (some "x") (.lambda (some "y") (.fvar v))
  RewriteRule.mk "Move" [("F",ty),("G",ty)]
    [.scopedStep ⟨types,ty,.fvar "F",.fvar "G"⟩] (binder "F") (binder "G")
    (some (dependence types binding request))

def one (r : RewriteRule) : LanguageDef.Source :=
  ⟨"One",[.plain "Term",.plain "Other"],[],[],[r]⟩

def readOne (r : RewriteRule) : Except String
    (Formation × List (MetavariableOccurrence × List TypeExpr)) := do
  let reading ← TypedOccurrenceReader.read (one r) []
  let code ← reading.atRule ⟨0,by simp [one]⟩
  return (code.formation,code.scopedUses.sites.map fun v => (v.occurrence,v.scope))

def retained (bs scope : List TypeExpr) (binding request : List Pattern) : Except String Bool := do
  let (f,uses) ← readOne (declared bs binding request)
  return f.locals = [("F",scope,ty),("G",bs,ty)] && f.premises = [.call bs ty ty] &&
    uses = [(⟨"F",.premise 0 0 0,[],request⟩,bs), (⟨"G",.premise 0 0 1,[],ordered⟩,bs),
      (⟨"F",.left,[0,0],binding⟩,scope), (⟨"G",.right,[0,0],binding⟩,scope)]

#guard (retained [ty,ty] [ty,ty] ordered exchanged).toOption = some true
#guard (retained [ty,other] [other,ty] exchanged ordered).toOption = some true
#guard (readOne (declared [ty,other] ordered exchanged)).toOption.isNone
#guard (readOne (declared [ty,ty] ordered [.bvar 2,.bvar 0])).toOption.isNone
#guard (readOne {(declared [ty,ty] ordered exchanged) with
  bindings := some (dependence [ty,ty] ordered exchanged 1)}).toOption.isNone

def scopeGrammar : GrammarRule :=
  {label := "Scope", category := "Term",
   params := [.simple "xs" (.collection .vec ty), .abstraction "body" (.arrow ty (.arrow ty ty))],
   syntaxPattern := [.terminal "scope",.nonTerminal "xs",.nonTerminal "body"]}

/-- The two quantifiers do not change the child addresses of the
endpoints, but both contribute to the premise address. -/
def nestedUse (q : Nat) : LanguageDef.Source :=
  let names := ["x","y"]
  let lhs := Pattern.apply "Scope" [.fvar "xs", names.foldr (fun n b => .lambda (some n) b) (.fvar "F")]
  let spec : RuleBindingSpec :=
    ⟨[("F",[ty,ty]),("xs",[])],
      [⟨"F",.left,[1,0,0],ordered⟩, ⟨"F",.premise 0 q 0,[],exchanged⟩,
       ⟨"F",.premise 0 q 1,[],ordered⟩, ⟨"F",.right,[1,0,0],ordered⟩]⟩
  let condition := Premise.scopedStep ⟨[ty,ty],ty,.fvar "F",.fvar "F"⟩
  let step := RewriteRule.mk "Nested" [("F",ty),("xs",.collection .vec ty)]
    [.forAll "xs" "u" (.forAll "xs" "v" condition)] lhs lhs (some spec)
  LanguageDef.Source.mk "Quantified" [.plain "Term"] [scopeGrammar] [] [step]

def nestedRetained (q : Nat) : Except String Bool := do
  let r ← TypedOccurrenceReader.read (nestedUse q) []
  let code ← r.atRule ⟨0,by simp [nestedUse]⟩
  return code.formation.premises = [.each [] ty (.each [] ty (.call [ty,ty] ty ty))] &&
    code.scopedUses.sites.any (fun o =>
      o.occurrence = ⟨"F",.premise 0 2 0,[],exchanged⟩ && o.scope = [ty,ty])

#guard (nestedRetained 2).toOption = some true
#guard (nestedRetained 1).toOption.isNone

/-- A parameter first received in a two-binder reply may depend on
only one of those binders. Its stored value then has the one-element
dependency context, not the two-element context of the reply. -/
def replying (slot : Nat) : RewriteRule :=
  let spec : RuleBindingSpec :=
    ⟨[("F",[ty,other]),("G",[other])],
      [⟨"F",.left,[0,0],ordered⟩,⟨"F",.premise 0 0 0,[],ordered⟩,
       ⟨"G",.premise 0 0 1,[],[.bvar slot]⟩,⟨"G",.right,[0],[.bvar 0]⟩]⟩
  let pre := Premise.scopedStep ⟨[ty,other],ty,.fvar "F",.fvar "G"⟩
  RewriteRule.mk "Reply" [("F",ty),("G",ty)] [pre]
    (.lambda none (.lambda none (.fvar "F"))) (.lambda none (.fvar "G")) (some spec)

def reply : Except String Bool := do
  let (f,uses) ← readOne (replying 1)
  return f.locals = [("F",[ty,other],ty),("G",[other],ty)] &&
    uses.contains (⟨"G",.premise 0 0 1,[],[.bvar 1]⟩,[ty,other])

#guard reply.toOption = some true
#guard (readOne (replying 0)).toOption.isNone

/-- The remainder is the final child of the collection. It has its own
spine just like an ordinary formal, independently at each occurrence. -/
def splicing (kind : CollType) (index : Nat) : RewriteRule :=
  let spec : RuleBindingSpec :=
    ⟨[("R",[ty])],
      [⟨"R",.left,[0,0,index],[.bvar 1]⟩,⟨"R",.right,[0,0,index],[.bvar 0]⟩]⟩
  let pattern := fun n => Pattern.lambda none (.lambda none
    (.collection .hashSet [.bvar n] (some "R")))
  RewriteRule.mk "Rest" [("R",.collection kind ty)] [] (pattern 0) (pattern 1) (some spec)

def rest : Except String Bool := do
  let (f,uses) ← readOne (splicing .hashSet 1)
  return f.locals = [("R",[ty,ty],.collection .hashSet ty)] &&
    uses = [(⟨"R",.left,[0,0,1],[.bvar 1]⟩,[ty,ty]),(⟨"R",.right,[0,0,1],[.bvar 0]⟩,[ty,ty])]

#guard rest.toOption = some true
#guard (readOne (splicing .vec 1)).toOption.isNone
#guard (readOne (splicing .hashSet 0)).toOption.isNone

def bagGrammar (name carrier : String) : GrammarRule :=
  {label := name, category := carrier, params := [.simple "items" (.collection .hashBag ty)],
   syntaxPattern := [.terminal "{",.nonTerminal "items",.terminal "}"], collectionRepresentation := .bare}

def bagTerm : Pattern := .collection .hashBag [seed] none

def twoBags : LanguageDef.Source :=
  ⟨"Bare",[.plain "Term",.plain "First",.plain "Second"],
    [nullary "Seed",bagGrammar "Bundle" "First", bagGrammar "Stack" "Second"],[],
    [⟨"Exchange",[],[],bagTerm,bagTerm,none⟩]⟩

/-- Two occurrences of identical syntax can have different declared
representations. A constructor of the wrong kind is never a choice. -/
def bagReadings : Except String Bool := do
  let r ← TypedOccurrenceReader.read twoBags []
  let i : Fin twoBags.rewrites.length := ⟨0,by decide⟩
  let a ← Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricImports.ordinarySort
    (Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDecode.heads r.source.families) ty
  let first : CollectionViews.Choice twoBags := some ⟨1,by decide⟩
  let second : CollectionViews.Choice twoBags := some ⟨2,by decide⟩
  let wrong : CollectionViews.Choice twoBags := some ⟨0,by decide⟩
  let x ← r.checkAs i ⟨[],[first,second]⟩ [a,a]
  let y ← r.checkAs i ⟨[],[second,first]⟩ [a,a]
  return x.formation.input = .base "First" && x.formation.output = .base "Second" &&
    y.formation.input = .base "Second" && y.formation.output = .base "First" &&
    (r.checkAs i ⟨[],[wrong,second]⟩ [a,a]).toOption.isNone &&
    (r.checkAs i ⟨[],[first]⟩ [a,a]).toOption.isNone &&
    (r.checkAs i ⟨[],[first,second,first]⟩ [a,a]).toOption.isNone

#guard bagReadings.toOption = some true

def unknown : LanguageDef.Source :=
  ⟨"Variable",[.plain "Term",.plain "Other"],[],[],
    [⟨"Open",[],[],varX,varX,none⟩]⟩

/-- A supplied variable sort need not be inferable from a constructor. -/
def variableReadings : Except String Bool := do
  let r ← TypedOccurrenceReader.read unknown []
  let i : Fin unknown.rewrites.length := ⟨0,by decide⟩
  let x ← r.checkAs i ⟨[("x",ty)],[]⟩ []
  let y ← r.checkAs i ⟨[("x",other)],[]⟩ []
  return x.formation.input = ty && y.formation.input = other &&
    (r.atRule i).toOption.isNone &&
    (r.checkAs i ⟨[("y",ty)],[]⟩ []).toOption.isNone &&
    (r.checkAs i ⟨[("x",.base "Missing")],[]⟩ []).toOption.isNone

#guard variableReadings.toOption = some true

def typedAlternative (x : String) (s : TypeExpr) :=
  TypedSourceContexts.checkWithContexts unknown [] ⟨[],[[(x,s)]]⟩

#guard (typedAlternative "x" ty).toOption.isSome
#guard (typedAlternative "x" other).toOption.isSome
#guard (typedAlternative "x" (.base "Missing")).toOption.isNone
#guard (typedAlternative "y" ty).toOption.isNone

def send (f : ReferenceStep.Frame) (p : Premise) : Option Pattern :=
  Inputs.schematic.request? f [("F",.bvar 0)] (Inputs.schematic.level f p) (.fvar "F") []

def onSlot (r : RewriteRule) (xs : List TypeExpr) :=
  send (Inputs.schematic.start r) (.scopedStep ⟨xs,ty,.fvar "F",.fvar "G"⟩)

/-- Merely changing the declared order changes the request under
identical binders. Slot zero is the nearest binder. -/
theorem forwarded_swap :
    onSlot (declared [ty,ty] ordered exchanged) [ty,ty] = some (.bvar 1) ∧
    onSlot (declared [ty,ty] ordered ordered) [ty,ty] = some (.bvar 0) := by
  decide +kernel

def received (n : Nat) : List Bindings :=
  let f := Inputs.schematic.start (replying 1)
  let p := Premise.scopedStep ⟨[ty,other],ty,.fvar "F",.fvar "G"⟩
  Inputs.schematic.outputs f (Inputs.schematic.level f p) (.fvar "G") (.bvar n) (some [])

/-- In the canonical one-variable context the second argument is
stored at zero. The first would escape its binder. -/
theorem reply_scope :
    received 1 = [[("G",.bvar 0)]] ∧ received 0 = [] := by
  decide +kernel

def nestedRequest : Option Pattern :=
  let r := (nestedUse 2).rewrites.get ⟨0,by decide⟩
  let p := Premise.scopedStep ⟨[ty,ty],ty,.fvar "F",.fvar "F"⟩
  let f := Inputs.schematic.start r
  let outer := Inputs.schematic.localSites f "xs" "u" (.forAll "xs" "v" p)
  let inner := Inputs.schematic.localSites outer "xs" "v" p
  send inner p

theorem nested_swap : nestedRequest = some (.bvar 1) := by decide +kernel

def consecutive : RewriteRule :=
  let under := Pattern.lambda none (.lambda none (.fvar "F"))
  let pre := Premise.scopedStep ⟨[ty,ty],ty,.fvar "F",.fvar "F"⟩
  let spec : RuleBindingSpec :=
    ⟨[("F",[ty,ty])],
      [⟨"F",.left,[0,0],ordered⟩, ⟨"F",.right,[0,0],ordered⟩,
       ⟨"F",.premise 0 0 0,[],ordered⟩, ⟨"F",.premise 0 0 1,[],ordered⟩,
       ⟨"F",.premise 1 0 0,[],exchanged⟩, ⟨"F",.premise 1 0 1,[],ordered⟩]⟩
  RewriteRule.mk "Consecutive" [("F",ty)] [pre,pre] under under (some spec)

theorem second_address :
    let f := Inputs.schematic.start consecutive
    let p := Premise.scopedStep ⟨[ty,ty],ty,.fvar "F",.fvar "F"⟩
    send f p = some (.bvar 0) ∧ send (Inputs.schematic.next f) p = some (.bvar 1) := by
  decide +kernel

#guard (readOne consecutive).toOption.isSome

def underGrammar : GrammarRule :=
  {label := "Nu", category := "Term", params := [.abstraction "body" (.arrow other ty)],
   syntaxPattern := [.terminal "nu", .nonTerminal "body"]}

/-- An in-place step transmits the enclosing binder context to the
return. The next request can use that very return in place. -/
def chain (first : String) : LanguageDef.Source :=
  let nu := fun x => Pattern.apply "Nu" [.lambda none (.fvar x)]
  let args := [("S",ty),("T",ty),("U",ty),("External",ty)]
  let ps := [Premise.congruence (.fvar first) (.fvar "T"), .congruence (.fvar "T") (.fvar "U")]
  let r := RewriteRule.mk "TwiceUnder" args ps (nu "S") (nu "U") none
  LanguageDef.Source.mk "Chain" [.plain "Term",.plain "Other"] [underGrammar] [] [r]

def transmitted (first : String) : Except String Formation := do
  let r ← TypedOccurrenceReader.read (chain first) []
  let code ← r.atRule ⟨0,by simp [chain]⟩
  return code.formation

#guard (transmitted "S").toOption.map (·.premises) =
  some [.call [other] ty ty,.call [other] ty ty]
#guard (transmitted "S").toOption.map (·.locals) =
  some [("S",[other],ty),("T",[other],ty),("U",[other],ty),("External",[],ty)]
#guard (transmitted "External").toOption.map (·.premises) =
  some [.call [] ty ty,.call [] ty ty]

def multiple (t : TypeExpr) : GrammarRule :=
  {label := "Many", category := "Term",
   params := [.multiAbstractionNamed ["entry"] "body" t],
   syntaxPattern := [.terminal "many",.nonTerminal "body"]}

def atMany (sort : TypeExpr) (arg : Pattern) : LanguageDef.Source :=
  let input := Pattern.apply "Many" [arg]
  let r := RewriteRule.mk "Stay" [("Z",ty)] [] input input none
  LanguageDef.Source.mk "Multiple" [.plain "Term"] [multiple sort] [] [r]

def arityAt (sort : TypeExpr) (arg : Pattern) : Except String (List TypeExpr) := do
  let r ← TypedOccurrenceReader.read (atMany sort arg) []
  let code ← r.atRule ⟨0,by simp [atMany]⟩
  let some (bs,_) := code.formation.locals.lookup "Z" | throw "missing formal Z"
  return bs

def many (n : Nat) (names : List String) : Pattern := .multiLambda n names (.fvar "Z")

#guard (arityAt ty (many 0 [])).toOption = some []
#guard (arityAt ty (many 2 ["left","right"])).toOption = some [ty,ty]
#guard (arityAt ty (many 5 [])).toOption = some (List.replicate 5 ty)
#guard (arityAt ty (.lambda none (.fvar "Z"))).toOption.isNone
#guard (arityAt (.arrow ty ty) (many 1 ["x"])).toOption.isNone
#guard (arityAt ty (.multiLambda 2 [] (.bvar 2))).toOption.isNone

/-- A swapped input is a real change, even for equal argument sorts. -/
theorem different_spines :
    Mettapedia.GSLT.LanguageDef.ModuleSource.DeclaredApplications.applyAt "F" ordered ≠
      Mettapedia.GSLT.LanguageDef.ModuleSource.DeclaredApplications.applyAt "F" exchanged :=
  fun h => by
    have eq := Mettapedia.GSLT.LanguageDef.ModuleSource.DeclaredApplications.applyAt_injective "F" h
    contradiction

end Mettapedia.Validation.GSLT.TypedOccurrences

#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.DeclaredApplications.prepared_uses
#print axioms Mettapedia.GSLT.Compilation.Correctness.ParametricSource.telescope_fold
#print axioms Mettapedia.GSLT.LanguageDef.Parametric.CollectionSplices.inclusion
#print axioms Mettapedia.GSLT.LanguageDef.Parametric.CollectionSplices.disjoint
#print axioms Mettapedia.GSLT.LanguageDef.Parametric.CollectionSplices.spread_arity
#print axioms Mettapedia.GSLT.LanguageDef.Parametric.CollectionSplices.spread_result
#print axioms Mettapedia.GSLT.LanguageDef.Parametric.CollectionSplices.spread_subst
#print axioms Mettapedia.GSLT.Compilation.Correctness.CaptureContexts.keeps
#print axioms Mettapedia.GSLT.Compilation.Correctness.TypedOccurrenceReader.capture_left
#print axioms Mettapedia.GSLT.Compilation.Correctness.TypedOccurrenceReader.capture_premise
#print axioms Mettapedia.GSLT.Compilation.Correctness.TypedSourceContexts.checkWithContexts_ordered
#print axioms Mettapedia.GSLT.Compilation.Correctness.CollectionViews.select_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.CollectionViews.first_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.CollectionViews.shapes_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.TypedOccurrenceReader.Reading.Selection.source_eq
#print axioms Mettapedia.GSLT.Compilation.Correctness.TypedOccurrenceReader.locate_exact
#print axioms Mettapedia.GSLT.Compilation.Correctness.TypedOccurrenceReader.extract_preserves_premises
#print axioms Mettapedia.GSLT.Compilation.Correctness.TypedOccurrenceReader.Reading.covered
#print axioms Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences.Trace.valid
#print axioms Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences.Step.replays
#print axioms Mettapedia.Validation.GSLT.TypedOccurrences.forwarded_swap
#print axioms Mettapedia.Validation.GSLT.TypedOccurrences.reply_scope
#print axioms Mettapedia.Validation.GSLT.TypedOccurrences.nested_swap
#print axioms Mettapedia.Validation.GSLT.TypedOccurrences.second_address
#print axioms Mettapedia.Validation.GSLT.TypedOccurrences.two_citations
#print axioms Mettapedia.Validation.GSLT.TypedOccurrences.replay
#print axioms Mettapedia.Validation.GSLT.TypedOccurrences.missing_citation
#print axioms Mettapedia.Validation.GSLT.TypedOccurrences.wrong_answer
