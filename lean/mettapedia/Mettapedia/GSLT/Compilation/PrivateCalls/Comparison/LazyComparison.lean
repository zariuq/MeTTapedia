module

public import Mettapedia.GSLT.Compilation.EvaluationComparisonTables
public import Mettapedia.GSLT.Compilation.PrivateCalls.Compile
public import Mettapedia.GSLT.Compilation.PrivateCalls.Comparison.StructuralComparison

/-! # The initial comparison and a ranked definition continuation

Computations return their ends through the head observer. When two different
heads stop, these clauses read the prepared snapshot and resume the selected
definition under its saved frames. Ends needing structural comparison are
returned to the comparison caller.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Comparison.LazyComparison

open Mettapedia.OSLF.MeTTaIL Syntax
open EvaluationComparison (Theory First)

private def mayView (S : Theory) (head : String) : Bool :=
  S.extension.equations.any fun eq => match eq.left with
    | .apply label _ => label == head
    | _ => false

private def declarations (S : Theory) (nativeNames : Bool) : Except String (List String × List WaitingOrigin) := do
  let waiting := (EvaluationComparison.Tables.declarations S.extension).map (·.head)
  let ordinary ← S.program.presentation.terms.zipIdx.mapM fun (g,i) => do
    let fields := String.intercalate " " ((List.range g.params.length).map fun j => s!"$f{j}")
    let head := if fields.isEmpty then s!"PcCtor{i}" else s!"(PcCtor{i} {fields})"
    let view := s!"(infer lazy-view-{i} --- (lazy-view {head} {if mayView S g.label then "PcMayView" else "PcPlain"}))"
    if waiting.contains g.label then
      let sort ← StructuralComparison.sortTag S.program.presentation (.base g.category)
      let key := s!"(PcWaiting $sort {head})"
      let rule := s!"lazy-entry-{i}"
      let entry := s!"(infer {rule} (read (waiting-entries {key} $entry)) --- (lazy-lookup {key} $entry))"
      return ([view,entry],some ⟨rule,sort,i⟩)
    else
      let entry := s!"(infer lazy-folded-{i} --- (lazy-lookup (PcWaiting $_ {head}) PcFolded))"
      return ([view,entry],none)
  let variableLookups := ["PcFree","PcAmbient","fv"].map fun tag =>
    s!"(infer lazy-folded-{tag} --- (lazy-lookup (PcWaiting $_ ({tag} $_)) PcFolded))"
  let openedLookups := if nativeNames then [
      "(infer lazy-folded-name (check (kind $name name)) --- (lazy-lookup (PcWaiting $_ $name) PcFolded))"]
    else []
  return (ordinary.flatMap Prod.fst ++ variableLookups ++ openedLookups,ordinary.filterMap Prod.snd)

private def observe (mode : Nat) (interpret : Bool) : List String :=
  let readers := if interpret then ["(mode natural-before (in $a $b))",
    "(infer smaller-rank (check (< $a $b)) --- (natural-before $a $b))"]
    else ["(host-rel waiting-entries (in $head) (out $entry))", "(host-rel natural-before 2)"]
  [
  "(mode lazy-observe (in $sort $a $b) (out $next $trace))",
  "(mode lazy-lookup (in $waiting) (out $entry))",
  "(mode lazy-view (in $value) (out $kind))",
  "(mode lazy-select (in $left $right) (out $choice))",
  "(mode lazy-continue (in $left $right $choice) (out $next $trace))",
  ] ++ readers ++ [
  "(infer lazy-equal --- (lazy-observe $_ $a $a PcLazyEqual PcEnd))",
  "(infer lazy-start (check (/= $a $b)) (head-observe $sort $a $left $beforeLeft) (head-observe $sort $b $right $beforeRight) (lazy-select $left $right $choice) (lazy-continue $left $right $choice $next $after) --- (lazy-observe $sort $a $b $next (PcLazyTrace $beforeLeft $beforeRight $after)))",
  "(infer lazy-shared-head --- (lazy-select (PcHeadStopped $_ $h $_) (PcHeadStopped $_ $h $_) PcLazyStructural))",
  "(infer lazy-values --- (lazy-select (PcHeadValue $_ $_) (PcHeadValue $_ $_) PcLazyStructural))",
  "(infer lazy-view-left (lazy-view $v PcMayView) --- (lazy-select (PcHeadValue $_ $v) (PcHeadStopped $_ $_ $_) PcLazyStructural))",
  "(infer lazy-view-right (lazy-view $v PcMayView) --- (lazy-select (PcHeadStopped $_ $_ $_) (PcHeadValue $_ $v) PcLazyStructural))",
  "(infer lazy-plain-left (lazy-view $v PcPlain) (lazy-lookup (PcWaiting $s $h) (PcFound $r $b)) --- (lazy-select (PcHeadValue $_ $v) (PcHeadStopped $s $h $_) (PcDefineRight $r $b)))",
  "(infer lazy-plain-right (lazy-view $v PcPlain) (lazy-lookup (PcWaiting $s $h) (PcFound $r $b)) --- (lazy-select (PcHeadStopped $s $h $_) (PcHeadValue $_ $v) (PcDefineLeft $r $b)))",
  "(infer lazy-folded-left (lazy-view $v PcPlain) (lazy-lookup (PcWaiting $s $h) PcFolded) --- (lazy-select (PcHeadValue $_ $v) (PcHeadStopped $s $h $_) PcNoDefinition))",
  "(infer lazy-folded-right (lazy-view $v PcPlain) (lazy-lookup (PcWaiting $s $h) PcFolded) --- (lazy-select (PcHeadStopped $s $h $_) (PcHeadValue $_ $v) PcNoDefinition))",
  "(infer lazy-structural --- (lazy-continue $left $right PcLazyStructural (PcLazyMeet $left $right) PcEnd))",
  "(infer lazy-folded --- (lazy-continue $left $right PcNoDefinition (PcLazyFolded $left $right) PcEnd))",
  s!"(infer lazy-resume-left (head-run (PcCallEntry PcMode{mode} $sort $body) $frames (PcHeadStopped $sort $body $frames) $end $tail) --- (lazy-continue (PcHeadStopped $sort $h $frames) $right (PcDefineLeft $rank $body) (PcLazyResumed Left $end $right) (PcDefinitionUse Left $sort $h $rank $body $frames $tail)))",
  s!"(infer lazy-resume-right (head-run (PcCallEntry PcMode{mode} $sort $body) $frames (PcHeadStopped $sort $body $frames) $end $tail) --- (lazy-continue $left (PcHeadStopped $sort $h $frames) (PcDefineRight $rank $body) (PcLazyResumed Right $left $end) (PcDefinitionUse Right $sort $h $rank $body $frames $tail)))"
  ]

private def choose (first : First) : List String :=
  let make := fun label e₁ e₂ tests choice =>
    s!"(infer lazy-{label} (check (/= $h $g)) (lazy-lookup (PcWaiting $s $h) {e₁}) (lazy-lookup (PcWaiting $t $g) {e₂}){tests} --- (lazy-select (PcHeadStopped $s $h $_) (PcHeadStopped $t $g $_) {choice}))"
  let l := "(PcFound $r $p)"
  let r := "(PcFound $q $b)"
  let leftOrder := if first == .later then " (natural-before $q $r)" else " (natural-before $r $q)"
  let rightOrder := if first == .later then " (natural-before $r $q)" else " (natural-before $q $r)"
  [make "left" l "(PcFound $q $_)" leftOrder "(PcDefineLeft $r $p)",
   make "right" "(PcFound $r $_)" r rightOrder "(PcDefineRight $q $b)",
   make "tie" l "(PcFound $r $_)" "" "(PcDefineLeft $r $p)",
   make "only-left" l "PcFolded" "" "(PcDefineLeft $r $p)",
   make "only-right" "PcFolded" r "" "(PcDefineRight $q $b)",
   make "both-folded" "PcFolded" "PcFolded" "" "PcNoDefinition"]

/-- The declared lookup inventory and the authored priority determine the
rules. The waiting-entry premise reads the snapshot supplied for the run. -/
@[no_expose] def compile (S : Theory) (interpret : Bool := false) : Except String Compile.Artifact := do
  let some strategy := S.program.catalogue.lookup S.mode | throw "missing comparison strategy"
  for (head,word) in strategy.rows do
    for instruction in word do
      if let .field port _ := instruction then
        unless (S.partNames head).contains port do
          throw s!"{head}.{port}: the comparison cannot focus a fixed part"
  let artifact ← Compile.compileHeads S.program S.mode interpret
  let some mode := (S.program.catalogue.map Prod.fst).idxOf? S.mode | throw "missing comparison strategy"
  let (lookups,waiting) ← declarations S interpret
  let (structural,views) ← StructuralComparison.emit S mode
  let paper := artifact.paper ++
    String.intercalate "\n" (observe mode interpret ++ lookups ++ choose S.first ++ structural) ++ "\n"
  let receipts := { artifact.receipts with views, waiting, laterFirst := some (S.first == .later) }
  return { artifact with paper, receipts }

end Mettapedia.GSLT.Compilation.PrivateCalls.Comparison.LazyComparison
