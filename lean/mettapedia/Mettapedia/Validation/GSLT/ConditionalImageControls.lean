import Mettapedia.Validation.GSLT.ConditionalImagePaths
import Mettapedia.GSLT.Compilation.Correctness.DerivedCertifiedFirings

/-!
# Replay of Ask through three collection presentations

Each submitted proof retains the step of Give, the conversions on
both sides of the recursive call, and the final assignments. Removing
a necessary line or reversing dependency order must break the proof.
-/

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ConditionalImagePaths.Controls

open Mettapedia.GSLT.Compilation.Correctness
open ReceivingOrigins.EntryFirings
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open CertifiedStages.Partitions (first)

def evidence {k : CollType} (giv : RewriteRule) (r : Row k) : Lines :=
  let arg := [("x",r.subject)]
  [(.premises (Inputs.schematic.start giv) arg [] [] arg, .nil),
   (.step r.request r.give r.subject, .rule arg),
   (.conv r.request r.request, .refl),
   (.conv r.subject r.subject, .refl),
   (.premise (frame k) r.input (condition k) r.premise r.final,
     .premiseStep r.request r.subject r.subject),
   (.premises (Inputs.schematic.next (frame k)) r.final [] [] r.final,.nil),
   (.premises (frame k) r.input [condition k] [r.premise] r.final,.cons r.final),
   (.step r.call r.ask done, .rule r.final)]

def verdicts {k : CollType} (l : LanguageDef.Source) (giv : RewriteRule) (r : Row k) : Bool :=
  let lines := evidence giv r
  let check := fun ls => verify .empty l ls (.step r.call r.ask done)
  check lines && !(check (lines.drop 1)) && !(check (lines.eraseIdx 1)) &&
    !(check (lines.eraseIdx 2)) && !(check (lines.eraseIdx 3)) && !(check lines.reverse)

def checkEntry (k : CollType) := do
  let a ← first (owner k)
  let views : List View := [.original, .expand, .identify]
  let batch := views.flatMap (choices k)
  let giv ← a.definition.rewrites[3]?
  return (batch.length, batch.all (verdicts a.definition giv))

#guard [CollType.hashBag,.hashSet,.vec].map checkEntry ==
  [some (6,true), some (6,true), some (3,true)]

end Mettapedia.Validation.GSLT.ConditionalImagePaths.Controls
