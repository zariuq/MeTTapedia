module

/-! Continue authored weak-head observation through the ranked definition
provider. The answer gives the forward firings in their execution order. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Comparison.HeadEvidence

def emit (mode : Nat) : List String := [
  "(mode head-evidence (in $sort $subject) (out $trace))",
  "(mode head-evidence-tail (in $end) (out $trace))",
  "(infer head-evidence-start (head-observe $sort $subject $end $first) (head-evidence-tail $end $rest) --- (head-evidence $sort $subject (PcHeadSequence $first $rest)))",
  "(infer head-evidence-value --- (head-evidence-tail (PcHeadValue $_ $_) PcEnd))",
  "(infer head-evidence-folded (lazy-lookup (PcWaiting $sort $head) PcFolded) --- (head-evidence-tail (PcHeadStopped $sort $head $_) PcEnd))",
  s!"(infer head-evidence-unfold (lazy-lookup (PcWaiting $sort $head) (PcFound $rank $body)) (head-run (PcCallEntry PcMode{mode} $sort $body) $frames (PcHeadStopped $sort $body $frames) $end $steps) (head-evidence-tail $end $rest) --- (head-evidence-tail (PcHeadStopped $sort $head $frames) (PcHeadSequence (PcDefinitionUse Left $sort $head $rank $body $frames $steps) $rest)))"
]

end Mettapedia.GSLT.Compilation.PrivateCalls.Comparison.HeadEvidence
