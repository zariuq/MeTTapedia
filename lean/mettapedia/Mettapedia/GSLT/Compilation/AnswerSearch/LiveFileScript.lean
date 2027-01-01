module

public import Mettapedia.GSLT.Compilation.AnswerSearch.LiveFileCuts
public import Mettapedia.GSLT.Compilation.AnswerSearch.ReflectedCode

/-!
# Whole-file observations

A file intersperses questions, reflective reads and changes to a
space. Actions after a question can depend on its answers. A read
resolves the space in the current world and instantiates the pattern
before checking whether altered rows could be seen.

An equation belongs to its public space even when its executable form
is private. A private implementation can keep that space unchanged.
A source-to-source implementation that rewrites visible rows must
check both the old and new sides of each affected observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.LiveFile

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics (query matchValue)

/-- An alignment of old and new rows. Unchanged occurrences line up.
Missing or added occurrences must miss this particular pattern. -/
inductive Aligned (pattern : Atom) : List Atom → List Atom → Prop where
  | nil : Aligned pattern [] []
  | keep {xs ys} (a : Atom) : Aligned pattern xs ys → Aligned pattern (a::xs) (a::ys)
  | drop {a xs ys} : matchValue [] pattern a = none →
      Aligned pattern xs ys → Aligned pattern (a::xs) ys
  | add {a xs ys} : matchValue [] pattern a = none →
      Aligned pattern xs ys → Aligned pattern xs (a::ys)

theorem Aligned.identical (pattern : Atom) (xs : List Atom) : Aligned pattern xs xs := by
  induction xs with
  | nil => exact .nil
  | cons a _ ih => exact .keep a ih

theorem Aligned.same {pattern : Atom} {xs ys : List Atom} (h : Aligned pattern xs ys)
    (template : Atom) : query xs pattern template = query ys pattern template := by
  unfold query
  induction h with
  | nil => rfl
  | keep a _ ih => simp only [List.filterMap_cons,ih]
  | drop miss _ ih | add miss _ ih => simp [miss,ih]

/-- A script can make an edit conditional on a previous answer.
For changes *inside* a question, Q and V may themselves carry the
cut, as in the dispatch theorem for stamped reads. -/
inductive Script (W S Q V X : Type) where
  | result (x : X)
  | edit (apply : W → W) (rest : Script W S Q V X)
  | inspect (space : W → S) (env : Subst) (pattern template : Atom)
      (next : List Atom → Script W S Q V X)
  | ask (o : Order) (q : Q) (next : List V → Script W S Q V X)

abbrev Visible (W S : Type) := W → S → List Atom

namespace Script

variable {W S Q V X : Type}

def reads (rows : Visible W S) (w : W) (space : W → S) (env : Subst) (pattern template : Atom) :=
  query (rows w (space w)) (applySubst env pattern) (applySubst env template)

/-- Only a completed question can advance to the next top-level item.
The separate dispatch law preserves finite prefixes as well. -/
def Runs (rows : Visible W S) (P : W → Equations Q V) :
    Script W S Q V X → W → X → W → Prop
  | .result x, w, y, z => x = y ∧ w = z
  | .edit move rest, w, y, z => Runs rows P rest (move w) y z
  | .inspect space env pat body next, w, y, z =>
    Runs rows P (next (reads rows w space env pat body)) w y z
  | .ask o q next, w, y, z =>
    ∃ xs, (P w).runs o q (.done xs) ∧ Runs rows P (next xs) w y z

/-- Only the continuations the source can actually take need checking.
The captured code and the matched rows are checked independently. -/
def Checked (before after : Visible W S) (source : W → Equations Q V) (old : Equations Q V)
    (passes : List (Pass Q)) (reuse : W → Q → Bool) : Script W S Q V X → W → Prop
  | .result _, _ => True
  | .edit move rest, w => Checked before after source old passes reuse rest (move w)
  | .inspect space env pat body next, w =>
    Aligned (applySubst env pat) (before w (space w)) (after w (space w)) ∧
      Checked before after source old passes reuse (next (reads before w space env pat body)) w
  | .ask o q next, w =>
    ValidAt old (source w) passes (reuse w) q ∧
      ∀ xs, (source w).runs o q (.done xs) →
        Checked before after source old passes reuse (next xs) w

variable {before after : Visible W S} {source : W → Equations Q V} {old : Equations Q V}
    {passes : List (Pass Q)} {reuse : W → Q → Bool} {file : Script W S Q V X} {w : W}

/-- The final result and world agree. Partial evaluation did not
itself publish an equation or perform any of the edits. -/
theorem Checked.correct (ok : Checked before after source old passes reuse file w)
    (y : X) (z : W) :
    Runs before source file w y z ↔
      Runs after (fun t => plan old (source t) passes (reuse t)) file w y z := by
  induction file generalizing w with
  | result => exact Iff.rfl
  | edit _ _ ih => exact ih ok
  | inspect space env pat body next ih =>
    rw [Runs,Runs]
    have same : reads before w space env pat body = reads after w space env pat body :=
      ok.1.same _
    rw [← same]
    exact ih _ ok.2
  | ask o q next ih =>
    rw [Runs,Runs,ok.1.reports]
    exact exists_congr fun xs => and_congr_right fun h => ih xs (ok.2 xs h)

/-- Keeping the public rows untouched removes all reflection checks.
Validation at reached rows suffices, even for an adaptive file. -/
theorem private_checked (valid : ∀ t, Valid old (source t) passes (reuse t))
    (rows : Visible W S) (file : Script W S Q V X) (w : W) :
    Checked rows rows source old passes reuse file w := by
  induction file generalizing w with
  | result => trivial
  | edit _ _ ih => exact ih _
  | inspect _ _ _ _ _ ih => exact ⟨Aligned.identical ..,ih _ _⟩
  | ask _ q _ ih => exact ⟨(valid w).at_root q,fun xs _ => ih xs w⟩

/-- If all files are allowed to ask for ordered public rows, a
private speedup can be used uniformly exactly when it preserves
that view. An unrestricted query can see a single changed body. -/
theorem all_files_iff (valid : ∀ t, Valid old (source t) passes (reuse t)) :
    (∀ (f : Script W S Q V (List Atom)) w y z, Runs before source f w y z ↔
      Runs after (fun t => plan old (source t) passes (reuse t)) f w y z) ↔
    before = after := by
  constructor
  · intro all
    funext w s
    let pat := Atom.var "row"
    let f : Script W S Q V (List Atom) := .inspect (fun _ => s) [] pat pat .result
    have read (rows : Visible W S) : reads rows w (fun _ => s) [] pat pat = rows w s :=
      ReflectedCode.wildcard _ _
    have original : Runs before source f w (before w s) w := ⟨read before,rfl⟩
    exact ((all f w _ _).mp original).1.symm.trans (read after)
  · rintro rfl f w y z
    exact (private_checked valid _ f w).correct y z

section Adaptive

open Mettapedia.GSLT.Contracts.LiveTheoryProjections

/-- A finite coverage list and an executable read comparison suffice
for an entire private file. The coverage list may include false
positives. A world reached by an edit can change the reuse decision
even for a call seen earlier in the very same file. -/
theorem rechecked_file {N R : Type} [DecidableEq S] [DecidableEq N] [DecidableEq R]
    (c : Classifier N R) (loader : Loader S N R Q V) (initial : Q → World S R)
    (live : W → Q → World S R) (footprint : Q → List Q)
    (covers : ∀ q i, needs (load c loader initial) passes q i → i ∈ footprint q)
    (rows : Visible W S) (file : Script W S Q V X) (w : W) (x : X) (z : W) :
    Runs rows (fun t => load c loader (live t)) file w x z ↔
      Runs rows (fun t => plan (load c loader initial) (load c loader (live t)) passes
        (reuseRows c loader initial (live t) footprint)) file w x z :=
  (private_checked (source := fun t => load c loader (live t))
    (reuse := fun t => reuseRows c loader initial (live t) footprint)
    (fun t => reuseRows_valid c loader initial (live t) footprint covers) rows file w).correct x z

end Adaptive

end Script

end Mettapedia.GSLT.Compilation.AnswerSearch.LiveFile
