module

public import Mettapedia.GSLT.Compilation.EvaluationComparison
public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.ScopedRootRules
public import Mettapedia.GSLT.Compilation.PrivateCalls.Comparison.HeadEvidence

/-! # Private questions for structural comparison

An end is compared by its constructor key and ordered computing fields.
A saved frame has the same decomposition with the focused field removed.
The comparison closes each child before advancing. An unanswered question
therefore cannot become a negative premise in shared-head retry.
Evidence identifies computing fields by their constructor port and groups
spine comparisons in their inner-to-outer order.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Comparison.StructuralComparison

open Mettapedia.OSLF.MeTTaIL Syntax
open EvaluationComparison (Field Theory)
open Source

def form (tag : String) (fields : List String) : String :=
  if fields.isEmpty then tag else
    "(" ++ String.intercalate " " (tag :: fields) ++ ")"

def clause (label : String) (premises : List String) (conclusion : String) : String :=
  form "infer" ([label] ++ premises ++ ["---",conclusion])

def sortTag (language : LanguageDef.Source) (ty : TypeExpr) : Except String String := do
  let .base name := ty | throw "comparison needs a declared base sort"
  let some i := (language.types.map TypeDecl.name).idxOf? name | throw s!"missing comparison sort {name}"
  return s!"PcSort{i}"

def abstraction (operand : String) : String := s!"(x. ({operand} x))"

def fieldPattern (g : GrammarRule) (position : Nat) : String :=
  match g.params[position]? with
  | some (.abstractionNamed ..) => abstraction s!"$f{position}"
  | _ => s!"$f{position}"

def part (language : LanguageDef.Source) (p : TermParam) (field : Field)
    (constructor position : Nat) (operand : String) : Except String String := do
  let some port := PortScopes.read? p | throw "missing comparison field declaration"
  let sort ← sortTag language port.result
  let slot := constructorPortTag constructor position
  match field,port.binders with
  | .term,.fixed [] => return form "PcCmpPart" [slot,sort,operand]
  | .body,.fixed [domain] => return form "PcCmpBody" [slot,← sortTag language domain,sort,operand]
  | _,_ => throw "comparison needs a plain or singly bound computing field"

def summary (S : Theory) (g : GrammarRule) (constructor : Nat) (hole : Option Nat) (key : String) :
    Except String (String × String) := do
  let fields := (g.params.zip (S.fields g.label)).zipIdx.filter (fun (_,i) => some i != hole)
  let fixed := fields.filterMap fun ((_,kind),i) => if kind == .fixed then some (fieldPattern g i) else none
  let live ← (fields.filter fun ((_,kind),_) => kind != .fixed).mapM fun ((p,kind),i) =>
    part S.program.presentation p kind constructor i (fieldPattern g i)
  return (form "PcCmpShape" [key,fixed.foldr (fun t rest => form "PcCmpList" [t,rest]) "PcCmpNil"],
    live.foldr (fun t rest => form "PcCmpList" [t,rest]) "PcCmpNil")

def shapes (S : Theory) (mode : Nat) (g : GrammarRule) (ordinal : Nat) :
    Except String (List String) := do
  let head := ScopedRootRules.constructor ordinal
  let subject := form head (g.params.zipIdx.map fun (_,i) => fieldPattern g i)
  let (key,parts) ← summary S g ordinal none s!"PcCmpCtor{ordinal}"
  let word := S.program.interface.word S.mode (.apply g.label [])
  let frames ← word.zipIdx.filterMapM fun (instruction,phase) => do
    let .field name none := instruction | return none
    let some position := g.params.findIdx? (·.bodyName == name)
      | throw s!"{g.label}.{name}: no frame port"
    let stage := s!"PcStage{mode}_{ordinal}_{phase+1}"
    let frame := form "PcCallFrame" [stage,subject]
    let (frameKey,siblings) ← summary S g ordinal (some position) stage
    return some (clause s!"cmp-frame-{ordinal}-{phase}" []
      (form "cmp-frame-fields" [frame,frameKey,siblings]))
  return clause s!"cmp-value-{ordinal}" [] (form "cmp-value-fields" [subject,key,parts]) :: frames

def viewTerm (language : LanguageDef.Source) (captures : List (String × String)) :
    (source : Pattern) → Except String String
  | .fvar name =>
    match captures.lookup name with
    | some operand => pure operand
    | none => throw s!"{name}: the equation has no supplied comparison operand"
  | .bvar 0 => pure "$local"
  | .apply label args => do
    let some ordinal := (language.terms.map GrammarRule.label).idxOf? label
      | throw s!"unknown equation constructor {label}"
    return form (ScopedRootRules.constructor ordinal)
      (← args.attach.mapM fun child => viewTerm language captures child.val)
  | _ => throw "the equation view requires a constructor template in one binder"
termination_by source => sizeOf source
decreasing_by
  have smaller := List.sizeOf_lt_of_mem child.property
  simp_wf
  omega

def binderApplication (language : LanguageDef.Source) (self : String) (body : Pattern) : Option Nat := do
  let .apply name arguments := body | none
  let ordinal ← (language.terms.map GrammarRule.label).idxOf? name
  let grammar ← language.terms[ordinal]?
  guard (grammar.params.length == 2 && arguments.length == 2)
  let ports := (grammar.params.map TermParam.bodyName).zip arguments
  guard (ports.lookup "function" == some (.fvar self) && ports.lookup "argument" == some (.bvar 0))
  return ordinal

def view (S : Theory) (e : Equation) (ordinal : Nat) :
    Except String (String × List String × List EquationViewOrigin) := do
  let .apply head args := e.left | throw "an equation view requires a constructor"
  let .fvar self := e.right | throw "an equation view requires a free subject"
  let language := S.program.presentation
  let some i := (language.terms.map GrammarRule.label).idxOf? head | throw "unknown view constructor"
  let some g := language.terms[i]? | throw "missing view constructor"
  let fields := (g.params.zip (S.fields head)).zipIdx
  let [((parameter,.body),position)] := fields.filter (fun ((_,kind),_) => kind != .fixed)
    | throw s!"{head}: the equation view requires one computing binder body"
  unless args.length == g.params.length && EvaluationComparison.independent e do
    throw s!"{head}: the equation does not specify an independent view"
  let some (.lambda (some bound) body) := args[position]? | throw "the view requires a named binder"
  unless e.premises.contains (.freshness ⟨bound,.fvar self⟩) do
    throw s!"{head}: the view requires freshness for its subject"
  let some ⟨.fixed [domain],result⟩ := PortScopes.read? parameter | throw "the view requires one binder"
  let owned ← (fields.filter (fun ((_,kind),_) => kind == .fixed)).mapM fun (_,j) => do
    let some (.fvar name) := args[j]? | throw "the view's fixed fields need owned variables"
    return (name,s!"$f{j}")
  unless (owned.map Prod.fst).Nodup && !((owned.map Prod.fst).contains self) do
    throw "the equation view has an overlapping fixed field"
  let domainTag ← sortTag language domain
  let resultTag ← sortTag language result
  let template ← viewTerm language ((self,"$whole") :: owned) body
  let opened := form s!"$f{position}" ["$local"]
  let object := form (ScopedRootRules.constructor i) (g.params.zipIdx.map fun (_,j) => fieldPattern g j)
  let value := form "PcHeadValue" ["$_",object]
  let stuck := "(PcHeadStopped $_ $head $frames)"
  let under := form "PcCmpScope" [domainTag,"$scope"]
  let whole := "(cmp-whole $head $frames $whole)"
  let one := fun expandRight left right a b =>
    let side := if expandRight then "Right" else "Left"
    let label := s!"cmp-view-{ordinal}-{side}"
    let work := form "fresh" ["$local",form "compare-terms" [under,resultTag,a,b,"$bit","($why $local)"]]
    let evidence := form "PcCmpEta" [side,s!"PcView{ordinal}","$whole",object,abstraction "$why"]
    (clause label [whole,work] (form "compare-structural" ["$scope",left,right,"$bit",evidence]),
      (⟨label,e.name,domainTag,expandRight,i,binderApplication language self body⟩ : EquationViewOrigin))
  let arrows := [one true value stuck opened template,one false stuck value template opened]
  return (head,arrows.map Prod.fst,arrows.map Prod.snd)

def questions : List String := [
  "(mode compare-observe (in $sort $a $b) (out $bit $why))",
  "(mode compare-terms (in $scope $sort $a $b) (out $bit $why))",
  "(mode compare-next (in $scope $next) (out $bit $why))",
  "(mode compare-ends (in $scope $left $right) (out $bit $why))",
  "(mode compare-structural (in $scope $left $right) (out $bit $why))",
  "(mode cmp-value-fields (in $value) (out $key $parts))",
  "(mode cmp-frame-fields (in $frame) (out $key $parts))",
  "(mode compare-parts (in $scope $a $b) (out $bit $why))",
  "(mode compare-part (in $scope $a $b) (out $bit $why))",
  "(mode compare-frames (in $scope $a $b) (out $bit $why))",
  "(mode compare-again (in $scope $sort $head $fs $gs) (out $bit $why))",
  "(infer cmp-start (compare-terms PcCmpOuter $sort $a $b $bit $why) --- (compare-observe $sort $a $b $bit $why))",
  "(infer cmp-terms (lazy-observe $sort $a $b $next $steps) (compare-next $scope $next $bit $why) --- (compare-terms $scope $sort $a $b $bit (PcCmpSeq $steps $why)))",
  "(infer cmp-identical --- (compare-next $_ PcLazyEqual Yes PcEnd))",
  "(infer cmp-folded --- (compare-next $_ (PcLazyFolded $_ $_) No PcEnd))",
  "(infer cmp-after-unfold (compare-ends $scope $left $right $bit $why) --- (compare-next $scope (PcLazyResumed $_ $left $right) $bit $why))",
  "(infer cmp-meet (compare-structural $scope $left $right $bit $why) --- (compare-next $scope (PcLazyMeet $left $right) $bit $why))",
  "(infer cmp-ends (lazy-select $left $right $choice) (lazy-continue $left $right $choice $next $steps) (compare-next $scope $next $bit $why) --- (compare-ends $scope $left $right $bit (PcCmpSeq $steps $why)))",
  "(infer cmp-values (cmp-value-fields $a $key $as) (cmp-value-fields $b $key $bs) (compare-parts $scope $as $bs $bit $why) --- (compare-structural $scope (PcHeadValue $_ $a) (PcHeadValue $_ $b) $bit $why))",
  "(infer cmp-value-clash (cmp-value-fields $a $key $as) (cmp-value-fields $b $other $bs) (check (/= $key $other)) --- (compare-structural $_ (PcHeadValue $_ $a) (PcHeadValue $_ $b) No PcEnd))",
  "(infer cmp-parts-done --- (compare-parts $_ PcCmpNil PcCmpNil Yes PcEnd))",
  "(infer cmp-parts-short-left --- (compare-parts $_ PcCmpNil (PcCmpList $_ $_) No PcEnd))",
  "(infer cmp-parts-short-right --- (compare-parts $_ (PcCmpList $_ $_) PcCmpNil No PcEnd))",
  "(infer cmp-parts-reject (compare-part $scope $a $b No $why) --- (compare-parts $scope (PcCmpList $a $_) (PcCmpList $b $_) No $why))",
  "(infer cmp-parts-next (compare-part $scope $a $b Yes $one) (compare-parts $scope $as $bs $bit $rest) --- (compare-parts $scope (PcCmpList $a $as) (PcCmpList $b $bs) $bit (PcCmpSeq $one $rest)))",
  "(infer cmp-part (compare-terms $scope $sort $a $b $bit $why) --- (compare-part $scope (PcCmpPart $slot $sort $a) (PcCmpPart $slot $sort $b) $bit (PcCmpField $slot $why)))",
  "(infer cmp-body (fresh $x (compare-terms (PcCmpScope $domain $scope) $sort ($a $x) ($b $x) $bit ($why $x))) --- (compare-part $scope (PcCmpBody $slot $domain $sort (x. ($a x))) (PcCmpBody $slot $domain $sort (x. ($b x))) $bit (PcCmpField $slot (PcCmpUnder $domain (x. ($why x))))))",
  "(infer cmp-frame-done --- (compare-frames $_ PcHeadHalt PcHeadHalt Yes PcEnd))",
  "(infer cmp-frame-short-left --- (compare-frames $_ PcHeadHalt (PcHeadFrame $_ $_) No PcEnd))",
  "(infer cmp-frame-short-right --- (compare-frames $_ (PcHeadFrame $_ $_) PcHeadHalt No PcEnd))",
  "(infer cmp-frame-clash (cmp-frame-fields $a $key $as) (cmp-frame-fields $b $other $bs) (check (/= $key $other)) --- (compare-frames $_ (PcHeadFrame $a $_) (PcHeadFrame $b $_) No PcEnd))",
  "(infer cmp-frame-reject (cmp-frame-fields $a $key $as) (cmp-frame-fields $b $key $bs) (compare-parts $scope $as $bs No $why) --- (compare-frames $scope (PcHeadFrame $a $_) (PcHeadFrame $b $_) No $why))",
  "(infer cmp-frame-next (cmp-frame-fields $a $key $as) (cmp-frame-fields $b $key $bs) (compare-parts $scope $as $bs Yes $one) (compare-frames $scope $fs $gs $bit $rest) --- (compare-frames $scope (PcHeadFrame $a $fs) (PcHeadFrame $b $gs) $bit (PcCmpSpine $one $rest)))",
  "(infer cmp-shared (compare-frames $scope $fs $gs Yes $why) --- (compare-structural $scope (PcHeadStopped $sort $head $fs) (PcHeadStopped $sort $head $gs) Yes $why))",
  "(infer cmp-retry (compare-frames $scope $fs $gs No $failed) (compare-again $scope $sort $head $fs $gs $bit $why) --- (compare-structural $scope (PcHeadStopped $sort $head $fs) (PcHeadStopped $sort $head $gs) $bit (PcCmpRetry $failed $why)))",
  "(infer cmp-again-folded (lazy-lookup (PcWaiting $sort $head) PcFolded) --- (compare-again $_ $sort $head $_ $_ No PcEnd))"
]

def emit (S : Theory) (mode : Nat) : Except String (List String × List EquationViewOrigin) := do
  let all ← S.program.presentation.terms.zipIdx.mapM fun (g,i) => shapes S mode g i
  let views ← S.extension.equations.zipIdx.mapM fun (eq,i) => view S eq i
  unless (views.map Prod.fst).Nodup do throw "comparison requires a qualified first equation view"
  let some strategy := S.program.catalogue.lookup S.mode | throw "missing comparison strategy"
  let visits := strategy.rows.any fun (_,word) => word.any fun item =>
    match item with | .field .. => true | _ => false
  let whole := if views.isEmpty then [] else [
    "(mode cmp-whole (in $head $frames) (out $term))",
    "(infer cmp-whole-root --- (cmp-whole $head PcHeadHalt $head))"] ++
    if visits then ["(infer cmp-whole-frame (must-plug $frame $head (PcCallSuffix $_ $parent)) (cmp-whole $parent $rest $term) --- (cmp-whole $head (PcHeadFrame $frame $rest) $term))"]
    else []
  let retry := s!"(infer cmp-again (lazy-lookup (PcWaiting $sort $head) (PcFound $rank $body)) (head-run (PcCallEntry PcMode{mode} $sort $body) $fs (PcHeadStopped $sort $body $fs) $left $one) (head-run (PcCallEntry PcMode{mode} $sort $body) $gs (PcHeadStopped $sort $body $gs) $right $two) (compare-ends $scope $left $right $bit $rest) --- (compare-again $scope $sort $head $fs $gs $bit (PcCmpSeq (PcCmpSeq (PcDefinitionUse Left $sort $head $rank $body $fs $one) (PcDefinitionUse Right $sort $head $rank $body $gs $two)) $rest)))"
  return (questions ++ all.flatten ++ [retry] ++ whole ++ views.flatMap (·.2.1) ++ HeadEvidence.emit mode,
    views.flatMap (·.2.2))

end Mettapedia.GSLT.Compilation.PrivateCalls.Comparison.StructuralComparison
