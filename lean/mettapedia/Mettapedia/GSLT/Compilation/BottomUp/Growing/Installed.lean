module

public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Revisions
public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Programs
public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Summaries
public import Mettapedia.GSLT.Compilation.AnswerSearch.LiveFile

/-!
# Keeping compiled calls when other arguments gain equations

The static artifact contains an open program for each occurrence.
A part may also have been unfolded. To keep such a part, validate
the two posting revisions of each question it copied. A call left
open dispatches against the new index. The test on the root alone
does not cover a folded helper call.

Summary observations are optional extra dependencies. Equality of
a summary by itself says nothing about answer multiplicity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

namespace Programs

open AnswerSearch

variable {H K X Q V : Type*} [DecidableEq K]
    (matchHead : H → Q → List (X → Q)) (route : H → Option K) (asked : Q → K)
    {rows : Book (Rule H X V)} {edits : List (Edit (Rule H X V))}

def before (rs : Book (Rule H X V)) : Equations Q V :=
  machine matchHead asked (index (key route) build rs)

def after (rs : Book (Rule H X V)) (steps : List (Edit (Rule H X V))) : Equations Q V :=
  machine matchHead asked
    ((update (key route) steps (index (key route) build rs)).run (fun e => build e.2))

theorem fresh (ord : Ordered rows) (path : History rows edits)
    (cover : Covers matchHead route asked) :
    after matchHead route asked rows edits =
      compile (definition matchHead (applyAll rows edits)) := by
  rw [after,updated _ _ ord path,compiled matchHead route asked (path.final_order ord) cover]

/-- At the same two revisions the whole ordered dispatch program
for q is unchanged. No scan of the other concrete keys is needed. -/
theorem stable (clock : Clock K) {q : Q}
    (same : stamp (revisions (key route) clock edits) (asked q) = stamp clock (asked q)) :
    before matchHead route asked rows q = after matchHead route asked rows edits q := by
  rw [before,after,machine,machine,retained _ edits _ _ clock _ same]

variable (clock : Clock K) (passes : List (LiveFile.Pass Q)) (keep : Q → Bool)

/-- Include dispatches below binders and inside negative queries,
whether or not the earlier run happened to demand them. -/
def Protected (rs : Book (Rule H X V)) (steps : List (Edit (Rule H X V))) :=
  ∀ q, keep q = true → ∀ i, LiveFile.needs (before matchHead route asked rs) passes q i →
    stamp (revisions (key route) clock steps) (asked i) = stamp clock (asked i)

theorem licensed (ok : Protected matchHead route asked clock passes keep rows edits) :
    LiveFile.Valid (before matchHead route asked rows) (after matchHead route asked rows edits)
      passes keep :=
  fun q use i call => stable matchHead route asked clock (ok q use i call)

/-- A whole file may retain some specializations while rebuilding
only the newly installed occurrences. Both early and completed
observations are those of the new source equations. -/
theorem live (ord : Ordered rows) (path : History rows edits)
    (cover : Covers matchHead route asked)
    (ok : Protected matchHead route asked clock passes keep rows edits) (o : Order) :
    (LiveFile.plan (before matchHead route asked rows) (after matchHead route asked rows edits)
      passes keep).runs o =
      Reported (Definition.step (definition matchHead (applyAll rows edits)) o) := by
  rw [(licensed matchHead route asked clock passes keep ok).reports,
    fresh matchHead route asked ord path cover,compile_reports]

/-- A new rigid key authorizes all previously captured questions
at distinct keys. Generic rows do not meet that test. -/
theorem new_argument {e : Row (Rule H X V)} {k : K}
    (rigid : key route e.2 = some k)
    (apart : ∀ q, keep q = true →
      ∀ i, LiveFile.needs (before matchHead route asked rows) passes q i → asked i ≠ k) :
    Protected matchHead route asked clock passes keep rows [.put e] := by
  intro q use i dep
  apply (stamp_iff ..).mpr
  intro change member
  obtain rfl := List.mem_singleton.mp member
  have separate := Ne.symm (apart q use i dep)
  simp [allowed,Edit.item,rigid,separate]

end Programs

namespace Analysis

variable {R S : Type*} [SemilatticeSup S] [OrderBot S] [DecidableLE S] (value : R → S)
    {rows : Book R} {edits : List (Edit R)}

/-- There is a separate certificate for a caller that used only a
property of the function, such as a restriction on result kinds.
Its validity can be tested using the counts without keeping all rows. -/
theorem valid_summary {targets : Set S} (separate : Separates targets)
    (ord : Ordered rows) (path : History rows edits) :
    summary value rows = summary value (applyAll rows edits) ↔
      ∀ u ∈ targets, (counts value rows u = 0 ↔
        edits.foldl (adjust value) (counts value rows) u = 0) := by
  rw [after_edits value ord path,same_iff value separate]

end Analysis

end Mettapedia.GSLT.Compilation.BottomUp.Growing
