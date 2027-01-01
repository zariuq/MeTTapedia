module

public import Mettapedia.GSLT.Corpus.Rho
public import Mettapedia.GSLT.Corpus.CCS

/-!
# The soup class, decided from the presentation

`recognize` reads a language definition and either accepts it as a soup presentation (`Shape`) or refuses it
with a reason (`Refusal`). It reads only the presentation.

* **The bag.** Exactly one constructor is a bag of its own sort, written as a plain collection, that flattens and has a
  unit (`bagOf?`): parallel composition. Its sort is the soup sort. No other constructor of this sort is a plain bag or
  has laws of its own (`Refusal.otherCollection`).
* **The rewrites.** Each rewrite is the bag's congruence (`if S ~> T then {S, ...rest} ~> {T, ...rest}`), which
  the step absorbs as the frame of a firing, or a reaction: premise-free, its left side a bag of members with a
  rest that its right side keeps (`{m₁, …, mₖ, ...rest} ~> {n₁, …, ...rest}`). The rest is only handed on: no member
  mentions it (`Refusal.readsRest`). A premise-free rewrite of one member at the soup sort is a reaction with one
  member when the bag's congruence is present.
* **The members are patterns** (`walkMember`): unknowns, bound variables, and formers of the presentation, an
  abstraction where the former binds. A member that matches inside a collection, modulo that collection's laws,
  is refused (`Refusal.matchedInside`).
* **A reaction takes members** (`takenHead`): a taken member headed by the bag or by its unit is refused
  (`Refusal.takesNonMember`). No instance of it is a member of a soup, so the reaction never fires in the soup
  semantics and the presentation without it has the same meaning; its compiled rule fires at an unheated bag or at
  the unit, and with the rule a presentation can fail to be hosted (`Witness.takesUnit_not_hosted`,
  `Witness.takesEmptyBag_not_hosted`). A bare unknown is refused too (`Refusal.takesUnknown`): in the definition it
  also takes a whole composition, and none, while a soup holds members only.
* **No equation makes or removes a composition** (`betweenAtoms`, `Refusal.composes`): at the soup sort both sides of an
  equation begin with a constructor other than the unit. An equation such as `!P = {P | !P}` is refused.
* **Every equation that is not a bag law has principal matching.** No former inside a member has the sort of an
  equation (`Refusal.notPrincipal`): at that sort every member has an unknown or a bound variable, which the
  knowledge solves by the atom's own subterm. An unknown shared by two members is outside binders, at a sort whose
  equality the knowledge decides: a sort of an equation (closed terms modulo the equations), or a sort whose terms
  hold no bag (`Refusal.sharedUndecided`). The criterion is sufficient: it reads sorts, not the equations' shapes.
* **Twins** (`retraction?`): an equation `quote (drop N) = N` pairs a quote and a drop.

With these checks the soup semantics is the semantics of the definition itself (`OwnSteps`).

**Controls.**
* The paper's reflective calculus (`Corpus.rho`) is accepted (`rho_accepted`).
* CCS without restriction (`ccsWithoutRestriction`: the corpus CCS without `CNu`, the equations that mention it
  and its congruence) is refused (`ccsWithoutRestriction_refused`): its reaction matches inside the bag of
  summands (`CSum`), modulo that bag's laws. Prefix CCS without restriction, every guard a prefix and the names
  `a₀, a₁, …`, is accepted (`ccsPrefix_accepted`). With one more reaction that takes the unit, or the empty bag,
  it is refused (`ccsIdle_refused`, `ccsEmptyBag_refused`).
* The reflective calculus with one more equation, which commutes two outputs (`rhoSwap`), is refused, naming the
  equation and the reaction (`rhoSwap_refused`).

`NonPrincipal` shows that both refused matchings are not principal in the equational theory of their
presentation.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.OSLF.MeTTaIL.Syntax

/-! ## Verdicts -/

/-- **Why a presentation is not in the soup class.** -/
inductive Refusal where
  /-- No constructor is a flattening bag of its own sort with a unit. -/
  | noBag
  /-- Several constructors are. -/
  | severalBags (labels : List String)
  /-- A rewrite is neither a reaction nor the bag's congruence, or a member is not a pattern of the
  presentation. -/
  | notReaction (rule : String)
  /-- A member of a reaction matches inside a collection, modulo that collection's laws. -/
  | matchedInside (rule collection : String)
  /-- A made member mentions an unknown that no member binds. -/
  | unboundMade (rule unknown : String)
  /-- A rewrite of one member, without the bag's congruence. -/
  | rootWithoutCongruence (rule : String)
  /-- An equation whose sort cannot be read. -/
  | unsorted (equation : String)
  /-- The sort of an equation that is not a bag law is the sort of a former inside a reaction's member. -/
  | notPrincipal (equation rule : String)
  /-- An unknown shared by two members is under a binder, or at a sort whose equality the knowledge does not
  decide. -/
  | sharedUndecided (rule unknown : String)
  /-- A member a reaction takes is headed by the bag or by its unit: no instance of it is a member of a soup. -/
  | takesNonMember (rule head : String)
  /-- A reaction takes a bare unknown, which in the definition also stands for a whole composition, and for none. -/
  | takesUnknown (rule unknown : String)
  /-- A member of a reaction mentions the rest, which a reaction only hands on. -/
  | readsRest (rule rest : String)
  /-- Another constructor of the soup sort is a plain bag, or a collection with laws of its own. -/
  | otherCollection (label : String)
  /-- An equation at the soup sort makes or removes a composition, or has a side that is a bare unknown. -/
  | composes (equation : String)
deriving DecidableEq, Repr

/-- A reaction: the members it takes and makes, and the rest it keeps (`none` for a rewrite of one member). -/
structure ReactionShape where
  rule : String
  take : List Pattern
  make : List Pattern
  rest : Option String
deriving DecidableEq, Repr

/-- A quote and a drop paired by an equation `quote (drop N) = N`. -/
structure TwinPair where
  equation : String
  nameSort : String
  procSort : String
  quote : String
  drop : String
deriving DecidableEq, Repr

/-- **A soup presentation, read from a language definition.** -/
structure Shape where
  soupSort : String
  bag : String
  unit : String
  reactions : List ReactionShape
  congruences : List String
  equations : List (String × String)
  twins : List TwinPair
deriving DecidableEq, Repr

/-- The verdict of the recognizer. -/
inductive Verdict where
  | accepted (shape : Shape)
  | refused (reason : Refusal)
deriving DecidableEq, Repr

/-! ## Reading the members -/

/-- What a member mentions: an unknown of a type, under a binder or not, or a former at a sort. -/
inductive Occurrence where
  | unknown (name : String) (type : TypeExpr) (bound : Bool)
  | former (label : String) (sort : String)
deriving DecidableEq, Repr

/-- What a position of a former expects. -/
inductive Expect where
  /-- A term of a sort. -/
  | sort (s : String)
  /-- An abstraction over one name, its body of a sort. -/
  | body (type : TypeExpr) (s : String)
  /-- A value of another type, which only an unknown fills. -/
  | other (type : TypeExpr)
deriving DecidableEq, Repr

/-- What a parameter expects. -/
def expectOf : TermParam → Expect
  | .simple _ (.base s) => .sort s
  | .simple _ type => .other type
  | .abstractionNamed _ _ (.arrow (.base d) (.base s)) => .body (.arrow (.base d) (.base s)) s
  | .abstractionNamed _ _ type => .other type
  | .multiAbstractionNamed _ _ type => .other type

section Reading

variable (L : LanguageDef.Source)

/-- The constructor with a label. -/
def ctor? (label : String) : Option GrammarRule := L.terms.find? fun g => g.label == label

/-- A constructor that is a bag of its own sort, written as a plain collection, flattening, with a nullary unit of that
sort: `(sort, bag, unit)`. -/
def bagOf? (g : GrammarRule) : Option (String × String × String) :=
  match g.params, g.algebra?, g.collectionRepresentation with
  | [.simple _ (.collection .hashBag (.base s))], some ⟨true, some u⟩, .bare =>
      if s == g.category && L.terms.any (fun h => h.label == u && h.category == s && h.params.isEmpty) then
        some (s, g.label, u)
      else none
  | _, _, _ => none

/-- **Another collection of the soup sort**: a constructor of this sort, other than the bag, that is a plain bag or has
laws of its own. -/
def otherCollection? (soupSort bag unit : String) : Option String :=
  (L.terms.find? fun g => g.category == soupSort && bagOf? L g != some (soupSort, bag, unit) &&
    (g.algebra?.isSome || match g.bareParams with
      | [.simple _ (.collection .hashBag _)] => true
      | _ => false)).map (·.label)

variable (bag rule : String)

mutual
  /-- **A member read at what its position expects**: the unknowns and formers it mentions, or why it is not a
  soup member. `inside` is the former whose argument it is. -/
  def walkMember (inside : String) (bound : Bool) : Expect → Pattern → Except Refusal (List Occurrence)
    | .sort s, .fvar x => .ok [.unknown x (.base s) bound]
    | .body type _, .fvar x => .ok [.unknown x type bound]
    | .other type, .fvar x => .ok [.unknown x type bound]
    | _, .bvar _ => if bound then .ok [] else .error (.notReaction rule)
    | .sort s, .apply c args =>
        match ctor? L c with
        | some g =>
            if g.category == s then
              if c == bag then .error (.matchedInside rule c)
              else
                match walkArgs c bound g.params args with
                | .ok inner => .ok (.former c s :: inner)
                | .error e => .error e
            else .error (.notReaction rule)
        | none => .error (.notReaction rule)
    | .body _ s, .lambda _ body => walkMember inside true (.sort s) body
    | _, .collection _ _ _ => .error (.matchedInside rule inside)
    | _, _ => .error (.notReaction rule)
  termination_by structural _ p => p

  /-- The arguments of a former, against its parameters. -/
  def walkArgs (c : String) (bound : Bool) : List TermParam → List Pattern → Except Refusal (List Occurrence)
    | [], [] => .ok []
    | param :: params, p :: ps =>
        match walkMember c bound (expectOf param) p, walkArgs c bound params ps with
        | .ok here, .ok rest => .ok (here ++ rest)
        | .error e, _ => .error e
        | _, .error e => .error e
    | _, _ => .error (.notReaction rule)
  termination_by structural _ ps => ps
end

end Reading

/-! ## Reading the rewrites -/

/-- How a rewrite reads. -/
inductive RewriteKind where
  | congruence
  | reaction (take make : List Pattern) (rest : Option String)
  | other
deriving DecidableEq, Repr

section Rewrites

variable (L : LanguageDef.Source) (soupSort : String)

/-- **Classify a rewrite**: the bag's congruence, a reaction around a kept rest, a rewrite of one member at the
soup sort, or something else. -/
def classify (r : RewriteRule) : RewriteKind :=
  match r.premises, r.left, r.right with
  | [.congruence (.fvar a) (.fvar b)], .collection .hashBag [.fvar a'] (some x),
      .collection .hashBag [.fvar b'] (some y) =>
      if a == a' && b == b' && x == y && a != b && a != x && b != x then .congruence else .other
  | [], .collection .hashBag take (some x), .collection .hashBag make (some y) =>
      if x == y && !take.isEmpty then .reaction take make (some x) else .other
  | [], .apply c args, right =>
      if (ctor? L c).map (·.category) == some soupSort then .reaction [.apply c args] [right] none else .other
  | _, _, _ => .other

/-- The first error of a list of checks. -/
def firstError : List (Except Refusal Unit) → Except Refusal Unit
  | [] => .ok ()
  | .error e :: _ => .error e
  | .ok () :: rest => firstError rest

/-- **A taken member is not headed by the bag or its unit.** The bag and the unit are never members of a soup, so
a reaction that takes one never fires in the soup semantics, while its compiled rule fires at the occurrence of an
unheated bag or of the unit. Nor is it a bare unknown, which stands for a composition as well. -/
def takenHead (bag unit rule : String) : Pattern → Except Refusal Unit
  | .apply c _ => if c == bag || c == unit then .error (.takesNonMember rule c) else .ok ()
  | .fvar x => .error (.takesUnknown rule x)
  | _ => .ok ()

/-- The occurrences of a reaction's members, or why one is not a member. -/
def memberOccurrences (bag unit rule : String) (take : List Pattern) : Except Refusal (List Occurrence) :=
  match firstError (take.map (takenHead bag unit rule)) with
  | .error e => .error e
  | .ok () =>
      match take.mapM (walkMember L bag rule bag false (.sort soupSort)) with
      | .ok occurrences => .ok occurrences.flatten
      | .error e => .error e

/-- The unknowns of a list of occurrences, once per occurrence. -/
def unknownsOf (occurrences : List Occurrence) : List String :=
  occurrences.filterMap fun
    | .unknown x _ _ => some x
    | .former _ _ => none

/-- The rest, if a member mentions it. -/
def restRead? (take make : List Pattern) (rest : Option String) : Option String :=
  rest.filter fun x => (take ++ make).any fun p => p.freeFvarNames.contains x

/-- **Read a rewrite as a reaction**, with the occurrences of its members. -/
def reactionOf (bag unit : String) (congruent : Bool) (r : RewriteRule) :
    Except Refusal (Option (ReactionShape × List Occurrence)) :=
  match classify L soupSort r with
  | .congruence => .ok none
  | .other => .error (.notReaction r.name)
  | .reaction take make rest =>
      if rest.isNone && !congruent then .error (.rootWithoutCongruence r.name)
      else
        match restRead? take make rest with
        | some x => .error (.readsRest r.name x)
        | none =>
            match memberOccurrences L soupSort bag unit r.name take with
            | .error e => .error e
            | .ok occurrences =>
                match (make.flatMap Pattern.freeFvarNames).find? fun x => !(unknownsOf occurrences).contains x with
                | some x => .error (.unboundMade r.name x)
                | none => .ok (some (⟨r.name, take, make, rest⟩, occurrences))

end Rewrites

/-! ## Reading the equations -/

section Equations

variable (L : LanguageDef.Source)

/-- The sort of an equation: the sort of its left side's former, or of its left side's unknown. -/
def equationSort (e : Equation) : Option String :=
  match e.left with
  | .apply c _ => (ctor? L c).map (·.category)
  | .fvar x =>
      match e.typeContext.lookup x with
      | some (.base s) => some s
      | _ => none
  | _ => none

/-- **A side of an equation is an atom, or it stands at another sort**: it begins with a constructor other than the
unit, or it is a variable of another sort, or a collection that no constructor of the sort takes as it is. -/
def atomic (sort unit : String) (e : Equation) : Pattern → Bool
  | .apply label _ => label != unit
  | .fvar name => e.typeContext.all fun entry => entry.1 != name || entry.2 != .base sort
  | .collection kind _ _ => L.terms.all fun g => g.category != sort || match g.bareParams with
      | [.simple _ (.collection other _)] => other != kind
      | _ => true
  | .subst _ _ => false
  | _ => true

/-- **An equation between atoms, or at another sort.** It may have conditions, rests of collections, variables that move
across binders, and variables on one side only. -/
def betweenAtoms (sort unit : String) (e : Equation) : Bool :=
  atomic L sort unit e e.left && atomic L sort unit e e.right

/-- An equation `quote (drop N) = N` pairs a quote and a drop. -/
def retraction? (e : Equation) : Option TwinPair :=
  match e.left, e.right with
  | .apply q [.apply d [.fvar x]], .fvar x' =>
      match e.typeContext.lookup x, ctor? L q, ctor? L d with
      | some (.base n), some quote, some drop =>
          if x == x' && quote.category == n && drop.params.length == 1 && quote.params.length == 1 then
            some ⟨e.name, n, drop.category, q, d⟩
          else none
      | _, _, _ => none
  | _, _ => none

/-- One round of reachability through the parameters of constructors. -/
def reachStep (reached : List String) : List String :=
  reached ++ (L.terms.filter fun g => reached.contains g.category).flatMap fun g =>
    g.params.flatMap fun p => p.typeExpr.baseNames

/-- The sorts whose terms a term of sort `s` may hold. -/
def reaches (s : String) : List String := Nat.iterate (reachStep L) (L.terms.length + 1) [s]

/-- **The knowledge decides equality of an unknown shared by members**: every occurrence is outside binders, at
a sort of an equation or at a sort whose terms hold no bag. -/
def decided (soupSort : String) (equationSorts : List String) (occurrences : List Occurrence) (x : String) :
    Bool :=
  occurrences.all fun
    | .unknown y type bound =>
        y != x || (!bound && match type with
          | .base s => equationSorts.contains s || !(reaches L s).contains soupSort
          | _ => false)
    | .former _ _ => true

end Equations

/-! ## The recognizer -/

/-- **The recognizer.** -/
def recognize (L : LanguageDef.Source) : Except Refusal Shape :=
  match L.terms.filterMap (bagOf? L) with
  | [] => .error .noBag
  | [(soupSort, bag, unit)] =>
      match otherCollection? L soupSort bag unit with
      | some label => .error (.otherCollection label)
      | none =>
          let congruent := L.rewrites.any fun r => classify L soupSort r == .congruence
          match L.rewrites.mapM (reactionOf L soupSort bag unit congruent) with
          | .error e => .error e
          | .ok read =>
              let reactions := read.filterMap id
              let congruences := (L.rewrites.filter fun r => classify L soupSort r == .congruence).map (·.name)
              let sorted := L.equations.map fun e => (e, equationSort L e)
              match sorted.find? (fun p => p.2.isNone) with
              | some (e, _) => .error (.unsorted e.name)
              | none =>
                  match L.equations.find? fun e => !betweenAtoms L soupSort unit e with
                  | some e => .error (.composes e.name)
                  | none =>
                      let equations := sorted.filterMap fun p => p.2.map (p.1.name, ·)
                      let equationSorts := equations.map (·.2)
                      let principal := equations.flatMap fun (name, s) => reactions.map fun (r, occurrences) =>
                        if occurrences.any (fun | .former _ s' => s' == s | .unknown _ _ _ => false) then
                          (.error (.notPrincipal name r.rule) : Except Refusal Unit)
                        else .ok ()
                      let shared := reactions.flatMap fun (r, occurrences) =>
                        (unknownsOf occurrences).map fun x =>
                          if (unknownsOf occurrences).count x ≥ 2 &&
                              !decided L soupSort equationSorts occurrences x then
                            (.error (.sharedUndecided r.rule x) : Except Refusal Unit)
                          else .ok ()
                      match firstError (principal ++ shared) with
                      | .error e => .error e
                      | .ok () =>
                          .ok ⟨soupSort, bag, unit, reactions.map (·.1), congruences, equations,
                            L.equations.filterMap (retraction? L)⟩
  | bags => .error (.severalBags (bags.map (·.2.1)))

/-- The verdict on a presentation. -/
def verdict (L : LanguageDef.Source) : Verdict :=
  match recognize L with
  | .ok shape => .accepted shape
  | .error reason => .refused reason

/-- An accepted presentation is read as its shape. -/
theorem recognize_of_accepted {L : LanguageDef.Source} {shape : Shape} (accepted : verdict L = .accepted shape) :
    recognize L = .ok shape := by
  unfold verdict at accepted
  cases h : recognize L with
  | ok read =>
      rw [h] at accepted
      cases accepted
      rfl
  | error reason =>
      rw [h] at accepted
      cases accepted

/-- A refused presentation is refused for its reason. -/
theorem recognize_of_refused {L : LanguageDef.Source} {reason : Refusal} (refused : verdict L = .refused reason) :
    recognize L = .error reason := by
  unfold verdict at refused
  cases h : recognize L with
  | ok read =>
      rw [h] at refused
      cases refused
  | error found =>
      rw [h] at refused
      cases refused
      rfl

/-! ## Controls -/

section Controls

open Mettapedia.GSLT.Corpus (rho ccs)

/-- What the recognizer reads from the paper's reflective calculus. -/
def rhoShape : Shape where
  soupSort := "Proc"
  bag := "PPar"
  unit := "PZero"
  reactions := [⟨"Comm",
    [.apply "PInput" [.fvar "n", .lambda none (.fvar "p")], .apply "POutput" [.fvar "n", .fvar "q"]],
    [.subst (.fvar "p") (.apply "NQuote" [.fvar "q"])], some "rest"⟩]
  congruences := ["ParCong"]
  equations := [("QuoteDrop@0", "Name")]
  twins := [⟨"QuoteDrop@0", "Name", "Proc", "NQuote", "PDrop"⟩]

/-- **The paper's reflective calculus is a soup presentation**: parallel composition is its bag, communication its
reaction, the bag's congruence is absorbed, and quote-drop pairs the quote with the drop. -/
theorem rho_accepted : verdict rho = .accepted rhoShape := by decide +kernel

/-- **CCS without restriction**: the corpus presentation without `CNu`, the equations that mention it, and its
congruence. -/
def ccsWithoutRestriction : LanguageDef.Source :=
  { ccs with
    name := "CCSWithoutRestriction"
    terms := ccs.terms.filter fun g => g.label != "CNu"
    equations := ccs.equations.filter fun e =>
      !((e.left.constructorRefs ++ e.right.constructorRefs).any fun c => c.1 == "CNu")
    rewrites := ccs.rewrites.filter fun r => r.name != "ResCong" }

/-- Every equation of the corpus CCS mentions restriction. -/
theorem ccsWithoutRestriction_equations : ccsWithoutRestriction.equations = [] := by decide +kernel

/-- **CCS without restriction is refused**: its reaction matches inside the bag of summands. -/
theorem ccsWithoutRestriction_refused :
    verdict ccsWithoutRestriction = .refused (.matchedInside "React" "CSum") := by decide +kernel

/-- `{a.p, ~a.q, ...rest} ~> {p, q, ...rest}`. -/
def ccsReact : RewriteRule where
  name := "React"
  typeContext := [("a", .base "Name"), ("p", .base "Proc"), ("q", .base "Proc")]
  premises := []
  left := .collection .hashBag [.apply "CAct" [.fvar "a", .fvar "p"], .apply "CCoAct" [.fvar "a", .fvar "q"]]
    (some "rest")
  right := .collection .hashBag [.fvar "p", .fvar "q"] (some "rest")

/-- `{τ.p, ...rest} ~> {p, ...rest}`. -/
def ccsTau : RewriteRule where
  name := "Tau"
  typeContext := [("p", .base "Proc")]
  premises := []
  left := .collection .hashBag [.apply "CTau" [.fvar "p"]] (some "rest")
  right := .collection .hashBag [.fvar "p"] (some "rest")

/-- **Prefix CCS without restriction**: guards are prefixes, names are `a₀, a₁, …`. -/
def ccsPrefix : LanguageDef.Source where
  name := "CCSPrefix"
  types := ["Proc", "Name"]
  terms := [
    { label := "CNil", category := "Proc", params := [], syntaxPattern := [.terminal "0"] },
    { label := "CPar", category := "Proc", params := [.simple "ps" (.collection .hashBag (.base "Proc"))],
      syntaxPattern := [.terminal "{", .op (.sep "ps" "|" none), .terminal "}"],
      algebra? := some { flatten := true, unit := some "CNil" } },
    { label := "CAct", category := "Proc", params := [.simple "a" (.base "Name"), .simple "p" (.base "Proc")],
      syntaxPattern := [.nonTerminal "a", .terminal ".", .nonTerminal "p"] },
    { label := "CCoAct", category := "Proc", params := [.simple "a" (.base "Name"), .simple "p" (.base "Proc")],
      syntaxPattern := [.terminal "~", .nonTerminal "a", .terminal ".", .nonTerminal "p"] },
    { label := "CTau", category := "Proc", params := [.simple "p" (.base "Proc")],
      syntaxPattern := [.terminal "τ", .terminal ".", .nonTerminal "p"] },
    { label := "NZero", category := "Name", params := [], syntaxPattern := [.terminal "a"] },
    { label := "NNext", category := "Name", params := [.simple "a" (.base "Name")],
      syntaxPattern := [.nonTerminal "a", .terminal "'"] }]
  equations := []
  rewrites := [ccsReact, ccsTau, rhoParCongRewrite]

/-- What the recognizer reads from prefix CCS. -/
def ccsPrefixShape : Shape where
  soupSort := "Proc"
  bag := "CPar"
  unit := "CNil"
  reactions := [
    ⟨"React", [.apply "CAct" [.fvar "a", .fvar "p"], .apply "CCoAct" [.fvar "a", .fvar "q"]],
      [.fvar "p", .fvar "q"], some "rest"⟩,
    ⟨"Tau", [.apply "CTau" [.fvar "p"]], [.fvar "p"], some "rest"⟩]
  congruences := ["ParCong"]
  equations := []
  twins := []

/-- **Prefix CCS without restriction is a soup presentation**, with two reactions. -/
theorem ccsPrefix_accepted : verdict ccsPrefix = .accepted ccsPrefixShape := by decide +kernel

/-- `{0, ...rest} ~> {0, ...rest}`: a rule that takes the unit. -/
def ccsIdleRule : RewriteRule where
  name := "Idle"
  typeContext := []
  premises := []
  left := .collection .hashBag [.apply "CNil" []] (some "rest")
  right := .collection .hashBag [.apply "CNil" []] (some "rest")

/-- Prefix CCS with the rule that takes the unit. -/
def ccsIdle : LanguageDef.Source :=
  { ccsPrefix with name := "CCSPrefixIdle", rewrites := ccsPrefix.rewrites ++ [ccsIdleRule] }

/-- **A reaction that takes the unit is refused**, naming the reaction and the unit. -/
theorem ccsIdle_refused : verdict ccsIdle = .refused (.takesNonMember "Idle" "CNil") := by decide +kernel

/-- `{{}, ...rest} ~> {{}, ...rest}`: a rule that takes the empty bag. -/
def ccsEmptyBagRule : RewriteRule where
  name := "EmptyBag"
  typeContext := []
  premises := []
  left := .collection .hashBag [.apply "CPar" [.collection .hashBag [] none]] (some "rest")
  right := .collection .hashBag [.apply "CPar" [.collection .hashBag [] none]] (some "rest")

/-- Prefix CCS with the rule that takes the empty bag. -/
def ccsEmptyBag : LanguageDef.Source :=
  { ccsPrefix with name := "CCSPrefixEmptyBag", rewrites := ccsPrefix.rewrites ++ [ccsEmptyBagRule] }

/-- **A reaction that takes a bag is refused**, naming the reaction and the bag. -/
theorem ccsEmptyBag_refused : verdict ccsEmptyBag = .refused (.takesNonMember "EmptyBag" "CPar") := by
  decide +kernel

/-- `n!(m!(p)) = m!(n!(p))`: two outputs commute. -/
def swapEquation : Equation where
  name := "Swap"
  typeContext := [("N", .base "Name"), ("M", .base "Name"), ("P", .base "Proc")]
  premises := []
  left := .apply "POutput" [.fvar "N", .apply "POutput" [.fvar "M", .fvar "P"]]
  right := .apply "POutput" [.fvar "M", .apply "POutput" [.fvar "N", .fvar "P"]]

/-- The paper's reflective calculus with outputs that commute. -/
def rhoSwap : LanguageDef.Source := { rho with name := "RhoSwap", equations := rho.equations ++ [swapEquation] }

/-- **The extra equation is refused, with the reason**: its sort is the sort of the members of communication. -/
theorem rhoSwap_refused : verdict rhoSwap = .refused (.notPrincipal "Swap" "Comm") := by decide +kernel

end Controls

#print axioms rho_accepted
#print axioms ccsWithoutRestriction_refused
#print axioms ccsPrefix_accepted
#print axioms ccsIdle_refused
#print axioms ccsEmptyBag_refused
#print axioms rhoSwap_refused

end Mettapedia.GSLT.Compilation.Hosting.Soup
