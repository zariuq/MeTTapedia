module

public import MeTTailCore.MeTTaIL.Syntax
public meta import MeTTailCore.MeTTaIL.Syntax
public import MeTTailCore.MeTTaIL.Substitution
public meta import MeTTailCore.MeTTaIL.Substitution
public import Init.Data.String.Lemmas

@[expose] public section

namespace MeTTailCore.MeTTaIL.Match

open MeTTailCore.MeTTaIL.Syntax
open MeTTailCore.MeTTaIL.Substitution

abbrev Bindings := List (String × Pattern)

def Bindings.lookup (b : Bindings) (name : String) : Option Pattern :=
  b.find? (·.1 == name) |>.map (·.2)

def mergeBindings (b1 b2 : Bindings) : Option Bindings :=
  b2.foldlM (init := b1) fun acc (name, val) =>
    match acc.find? (·.1 == name) with
    | none => some ((name, val) :: acc)
    | some (_, existing) => if existing == val then some acc else none

/-- Enumerate every choice of one element together with the remaining list. -/
def pickEach : List α → List (α × List α)
  | [] => []
  | x :: xs =>
      let head := (x, xs)
      let tail := (pickEach xs).map (fun (y, ys) => (y, x :: ys))
      head :: tail

/-- MeTTa tuple/list view used by `cons`-style matching and construction.
`(a b c)` is represented as `.apply "a" [b, c]`, while `()` is empty. -/
def tupleElems : Pattern → List Pattern
  | .apply "()" [] => []
  | .apply "Expr" elems => elems
  | .apply ctor args => (.apply ctor []) :: args
  | p => [p]

/-- Inverse of `tupleElems` under the same MeTTa tuple/list convention. -/
def tupleOfElems : List Pattern → Pattern
  | [] => .apply "()" []
  | h :: tl =>
      match h with
      | .apply ctor [] => .apply ctor tl
      | _ => .apply "Expr" (h :: tl)

/-- Reduction law for string-head matching using the public string interface. -/
theorem startsWithChars (s pat : String) : s.startsWith pat = pat.toList.isPrefixOf s.toList := by
  apply Bool.eq_iff_iff.mpr
  rw [String.startsWith_string_iff, List.isPrefixOf_iff_prefix]

def dollarVarName? : Pattern → Option String
  | .apply ctor [] =>
      if ctor.startsWith "$" then
        let name := (ctor.drop 1).toString
        if name.isEmpty then none else some name
      else
        none
  | _ => none

mutual

def matchArgs : List Pattern → List Pattern → List Bindings
  | [], [] => [[]]
  | p :: ps, t :: ts =>
    (matchPattern p t).flatMap fun hb =>
      (matchArgs ps ts).filterMap fun tb =>
        mergeBindings hb tb
  | _, _ => []
termination_by pats => sizeOf pats

def matchBag : List Pattern → Option String → CollType → List Pattern → List Bindings
  | [], restVar, ct, termElems =>
    match restVar with
    | none => if termElems.isEmpty then [[]] else []
    | some rv => [[(rv, .collection ct termElems none)]]
  | ppat :: prest, restVar, ct, termElems =>
    (pickEach termElems).flatMap fun (telem, remaining) =>
      (matchPattern ppat telem).flatMap fun hb =>
        (matchBag prest restVar ct remaining).filterMap fun restB =>
          mergeBindings hb restB
termination_by ppats => sizeOf ppats

def matchPattern (pat term : Pattern) : List Bindings :=
  match pat, term with
  | .fvar x, t => [[(x, t)]]
  | .bvar n, .bvar m => if n == m then [[]] else []
  | .apply c1 pargs, .apply c2 targs =>
    if c1 == c2 && pargs.length == targs.length then
      matchArgs pargs targs
    else if !pargs.isEmpty then
      match dollarVarName? (.apply c1 []) with
      | some name =>
          match tupleElems (.apply c2 targs) with
          | [] => []
          | head :: tail =>
              if pargs.length == tail.length then
                (matchArgs pargs tail).filterMap fun tb =>
                  mergeBindings [(name, head)] tb
              else
                []
      | none => []
    else []
  | .lambda bodyPat, .lambda bodyConcrete =>
    matchPattern bodyPat bodyConcrete
  | .multiLambda npat bodyPat, .multiLambda nconc bodyConcrete =>
    if npat == nconc then matchPattern bodyPat bodyConcrete
    else []
  | .collection ct1 pelems rest1, .collection ct2 telems _rest2 =>
    if ct1 == ct2 then matchBag pelems rest1 ct1 telems
    else []
  | .subst pbody prepl, .subst tbody trepl =>
    (matchPattern pbody tbody).flatMap fun b1 =>
      (matchPattern prepl trepl).filterMap fun b2 =>
        mergeBindings b1 b2
  | _, _ => []
termination_by sizeOf pat

end

/-- Shared MeTTa-family matcher:
first tries exact structural matching (`matchPattern`), then supports the
standard `cons` pattern decomposition over tuple/list-shaped terms. -/
def matchPatternMeTTa (pat term : Pattern) : List Bindings :=
  let direct := matchPattern pat term
  if !direct.isEmpty then
    direct
  else
    match pat with
    | .apply "cons" [patHead, patTail] =>
        match tupleElems term with
        | [] => []
        | headVal :: tailVals =>
            let tailVal := tupleOfElems tailVals
            (matchPatternMeTTa patHead headVal).flatMap fun bsHead =>
              (matchPatternMeTTa patTail tailVal).filterMap fun bsTail =>
                mergeBindings bsHead bsTail
    | _ => []
termination_by sizeOf pat

theorem matchPatternMeTTa_dollar_head_application :
    matchPatternMeTTa
        (.apply "$pred" [.fvar "x"])
        (.apply "frog" [.apply "sam" []]) =
      [[("x", .apply "sam" []), ("pred", .apply "frog" [])]] := by
  have hcopy : ("$pred".drop 1).copy = "pred" := by
    apply String.toList_inj.mp
    simp [String.toList_copy_drop]
  simp [matchPatternMeTTa, matchPattern, matchArgs, dollarVarName?, tupleElems,
    mergeBindings, String.startsWith_string_iff, hcopy]

theorem matchPatternMeTTa_nested_dollar_head_application :
    matchPatternMeTTa
        (.apply "Expr" [.apply "$f" [.apply "leaf2" []], .apply "leaf3" []])
        (.apply "Expr" [.apply "leaf1" [.apply "leaf2" []], .apply "leaf3" []]) =
      [[("f", .apply "leaf1" [])]] := by
  have hcopy : ("$f".drop 1).copy = "f" := by
    apply String.toList_inj.mp
    simp [String.toList_copy_drop]
  simp [matchPatternMeTTa, matchPattern, matchArgs, dollarVarName?, tupleElems,
    mergeBindings, String.startsWith_string_iff, hcopy]

/-- Distinct literal application heads cannot match. The premise excludes
MeTTa's variable-headed application pattern. -/
theorem matchPattern_apply_ne_of_plain_head (h ctor : String) (pArgs tArgs : List Pattern)
    (different : h ≠ ctor) (plain : h.startsWith "$" = false) :
    matchPattern (.apply h pArgs) (.apply ctor tArgs) = [] := by
  simp [matchPattern, beq_iff_eq, different, dollarVarName?, plain]

/-- The MeTTa wrapper also has a separate `cons` destructuring case. -/
theorem matchPatternMeTTa_apply_ne_of_plain_head (h ctor : String) (pArgs tArgs : List Pattern)
    (different : h ≠ ctor) (plain : h.startsWith "$" = false) (notCons : h ≠ "cons") :
    matchPatternMeTTa (.apply h pArgs) (.apply ctor tArgs) = [] := by
  unfold matchPatternMeTTa
  simp [matchPattern_apply_ne_of_plain_head h ctor pArgs tArgs different plain]
  split <;> simp_all

/-- Gradually apply bindings to a rule output. Unknown metavariables and
unresolved collection rests remain explicit so later execution can resolve
them; a rest is spliced only from a same-kind collection whose own rest field
is closed. -/
def applyBindings (bindings : Bindings) (rhs : Pattern) : Pattern :=
  match rhs with
  | .fvar x =>
    match bindings.find? (·.1 == x) with
    | some (_, val) => val
    | none => .fvar x
  | .bvar n => .bvar n
  | .apply c [] =>
    if c.startsWith "$" then
      let name := (c.drop 1).toString
      if name.isEmpty then
        .apply c []
      else
        match bindings.find? (·.1 == name) with
        | some (_, val) => val
        | none => .apply c []
    else
      .apply c []
  | .apply c args =>
    .apply c (args.map (applyBindings bindings))
  | .lambda body =>
    .lambda (applyBindings bindings body)
  | .multiLambda n body =>
    .multiLambda n (applyBindings bindings body)
  | .subst body repl =>
    let body' := applyBindings bindings body
    let repl' := applyBindings bindings repl
    instantiateBVar repl' body'
  | .collection ct elems rest =>
    let elems' := elems.map (applyBindings bindings)
    let (restElems, unresolvedRest) := match rest with
      | some rv =>
        match bindings.find? (·.1 == rv) with
        | some (_, .collection boundCt relems none) =>
            if boundCt == ct then (relems, none) else ([], some rv)
        | _ => ([], some rv)
      | none => ([], none)
    .collection ct (elems' ++ restElems) unresolvedRest
termination_by sizeOf rhs

section CollectionRestParityFixtures

private def authoredOpenRest : Pattern :=
  .collection .hashBag [.apply "K" []] (some "rest")

private def splicedClosedRest : Pattern :=
  .collection .hashBag [.apply "K" [], .apply "V" []] none

-- A same-kind collection whose own rest field is closed is complete here.
#guard decide
    (applyBindings
      [("rest", .collection .hashBag [.apply "V" []] none)]
      authoredOpenRest = splicedClosedRest)

-- Missing and ill-shaped bindings preserve the authored open rest.
#guard decide (applyBindings [] authoredOpenRest = authoredOpenRest)
#guard decide
    (applyBindings [("rest", .apply "V" [])] authoredOpenRest = authoredOpenRest)

-- A different collection kind cannot discharge this rest obligation.
#guard decide
    (applyBindings
      [("rest", .collection .vec [.apply "V" []] none)]
      authoredOpenRest = authoredOpenRest)

-- A collection whose own rest is still open is not spliced prematurely.
#guard decide
    (applyBindings
      [("rest", .collection .hashBag [.apply "V" []] (some "tail"))]
      authoredOpenRest = authoredOpenRest)

end CollectionRestParityFixtures

section ExplicitSubstParityFixture

-- Eliminating an explicit substitution beneath an ambient binder lowers the
-- surviving outer reference. `openBVar 0` incorrectly left index 1 dangling.
private def ambientExplicitSubst : Pattern :=
  .lambda (.subst (.bvar 1) (.apply "K" []))

#guard decide
    (applyBindings [] ambientExplicitSubst = .lambda (.bvar 0))

end ExplicitSubstParityFixture

mutual

def isMatchCorrectAux : Pattern → Bool
  | .fvar _           => true
  | .bvar _           => true
  | .apply _ args     => isMatchCorrectListAux args
  | .lambda body      => isMatchCorrectAux body
  | .multiLambda _ b  => isMatchCorrectAux b
  | .subst _ _        => false
  | .collection _ _ _ => false

def isMatchCorrectListAux : List Pattern → Bool
  | []      => true
  | p :: ps => isMatchCorrectAux p && isMatchCorrectListAux ps

end

def Pattern.isMatchCorrect (p : Pattern) : Bool := isMatchCorrectAux p

def applyRule (rule : RewriteRule) (term : Pattern) : List Pattern :=
  if rule.premises.isEmpty then
    (matchPattern rule.left term).map fun b => applyBindings b rule.right
  else []

def rewriteStep (lang : RuntimeGrammar) (term : Pattern) : List Pattern :=
  lang.rewrites.flatMap fun rule => applyRule rule term

def rewriteToNormalForm (lang : RuntimeGrammar) (term : Pattern)
    (fuel : Nat := 1000) : Pattern :=
  match fuel with
  | 0 => term
  | fuel + 1 =>
    match rewriteStep lang term with
    | [] => term
    | q :: _ => rewriteToNormalForm lang q fuel

end MeTTailCore.MeTTaIL.Match
