module

public import Mettapedia.GSLT.Compilation.BottomUp.PartialSearch
public import Mettapedia.Machines.RegisterCode.PartialLive

/-!
# From a completed bag to register execution with clipped frames

The labels and the source bodies determine the search equations.
The machine uses lowered code, the normal return stack and a pointer
to the nearest absence handler. Only the live registers of the two
possible continuations are retained. The register validity checks
are local at each label and do not assume that the graph terminates.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.PartialSearch

open AnswerSearch
open Mettapedia.Machines.RegisterCode
open Mettapedia.Machines.RegisterCode.Partial

variable {V L O P H J : Type}
  (S : Sem V L O P H) (enter : Entry V H J)
  (nodes : Graph V L P H J (Node L O P H))
  (width : J → ℕ) (fuse : O → ℕ → Bool)
  (live : J → Finset ℕ) (clean : ℕ → H → List V → Regs V) (depth : ℕ)

/-- Every outcome, including a request for the full evaluator, is
preserved with the same transfer count. -/
theorem transfers (scopes : ScopedBlocks S nodes width) (entries : EntersScoped S)
    (checks : Live.Le S.toPatterns live (lower nodes width fuse))
    (pc : PC V J) (r : Reply V) (n fuel : ℕ) :
    slice (Live.compact S enter (lower nodes width fuse) (codeAnswer S fuse clean depth) live)
        fuel (.run pc (.root [])) = (.done r,n) ↔
      Returns (source S enter nodes (nodeAnswer S depth)) pc r n ∧ n ≤ fuel := by
  have pair := Live.preserves S enter (lower nodes width fuse) (codeAnswer S fuse clean depth)
    live checks
  rw [completes_iff, ← pair.same (Live.same_pc live pc) r n]
  change Returns (target S enter nodes width fuse (codeAnswer S fuse clean depth)) pc r n ∧ _ ↔ _
  rw [lower_eq S enter nodes width fuse scopes,codeAnswer_eq_nodeAnswer S fuse entries clean]

/-- At the root, a completed zero delivers the empty list. A decline
or an interruption cannot justify an empty bag. -/
theorem compiled (scopes : ScopedBlocks S nodes width) (entries : EntersScoped S)
    (checks : Live.Le S.toPatterns live (lower nodes width fuse))
    (pc : PC V J) (b : Multiset V) :
    Search.ends (Reported (step (source S enter nodes (nodeAnswer S depth))) pc) b ↔
    ∃ n r ys,
      slice (Live.compact S enter (lower nodes width fuse) (codeAnswer S fuse clean depth) live)
          n (.run pc (.root [])) = (.done r,n) ∧ r.report = some ys ∧ (ys : Multiset V) = b := by
  simp only [Search.ends, exact,
    transfers S enter nodes width fuse live clean depth scopes entries checks,le_refl,and_true]
  constructor
  · rintro ⟨ys,⟨r,n,run,ok⟩,equal⟩
    exact ⟨n,r,ys,run,ok,equal⟩
  · rintro ⟨n,r,ys,run,ok,equal⟩
    exact ⟨ys,⟨r,n,run,ok⟩,equal⟩

end Mettapedia.GSLT.Compilation.BottomUp.PartialSearch
