module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LibraryRenaming

/-!
# Exact name occurrences under a change of alphabet

For a finite source alphabet, two readings that agree on all names
in scope read the same scheme. In particular a renaming may identify
unused names. To prove a name is required, it suffices to mark its
occurrences and distinguish the resulting scheme from the unmarked
one.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding (weaken)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act)
open GuardedPremises (empty unit)
open NameTransport (imageOf move)
open FamilyFormation.WrittenOut (T)
open Files (Names)
open Articles (Policy publishing name)

namespace LibraryRenaming

noncomputable section

variable {N K : Type} {p q : Policy} {f : K → N} {S : Files.Says K} {past : List K}
    {now : List N} {Ω : List (Ty H Empty)}

abbrev Scoped [DecidableEq K] (p : Policy) (past : List K) (S : Files.Says K) :=
  (publishing K p).Over past (s := (publishing K p).entry) S

theorem finite [DecidableEq K] (scope : Scoped p past S) (xs : List K)
    (a b : OpenAssignment (Names K).arity (Names N).arity Ω)
    (agree : ∀ i ∈ past, a i = b i) (other : ∀ i ∉ xs, a i = b i) :
    termIn (G := Names N) a S = termIn (G := Names N) b S := by
  induction xs generalizing a with
  | nil =>
    have same := funext (fun i => other i (by simp))
    rw [same]
  | cons i xs ih =>
    by_cases present : i ∈ past
    · exact ih a agree (fun j outside => by
        by_cases hit : j = i
        · exact hit.symm ▸ agree i present
        · exact other j (by simp [hit,outside]))
    let changed : OpenAssignment (Names K).arity (Names N).arity Ω :=
      fun j => if j = i then b j else a j
    refine ((scope i present).read_eq (η := a) (η' := changed)
      (fun j miss => (ite_eq_right miss).symm)).trans (ih changed ?_ ?_)
    · intro j used
      simp only [changed,agree j used,ite_self]
    · intro j outside
      by_cases hit : j = i
      · exact ite_eq_left hit
      · exact (ite_eq_right hit).trans (other j (by simp [hit,outside]))

theorem scope [DecidableEq K] [Fintype K] [DecidableEq N] (valid : Scoped p past S)
    (present : ∀ i ∈ past, f i ∈ now) : Scoped q now (move f S) := by
  intro d missing
  let G := Names N
  change act (asVariable d) (unit G) (empty G) (move f S) = weaken (move f S)
  rw [NameEmbedding.composite,weaken_eq_act (unit G),NameEmbedding.composite]
  refine finite valid Finset.univ.toList _ _ ?_ (by simp)
  intro i used
  exact asVariable_other (fun eq => missing (eq ▸ present i used))

theorem composite {L : Type} (f : K → N) (g : N → L) (S : Files.Says K) :
    move g (move f S) = move (fun i => g (f i)) S :=
  NameEmbedding.composite f (imageOf g) (empty _) S

def Marked (i : K) (S : Files.Says K) :=
  ∀ g : K → Bool, g i = true → move g S ≠ move (fun _ => false) S

theorem occurs [DecidableEq N] {i : K} (test : Marked i S)
    (valid : Scoped p now (move f S)) : f i ∈ now := by
  by_contra absent
  let g : N → Bool := fun c => decide (c = f i)
  let h : N → Bool := fun _ => false
  have read := (valid (f i) absent).read_eq (η := imageOf g) (η' := imageOf h) (by
    intro c neq
    have same : g c = h c := decide_eq_false neq
    exact congrArg (fun a : Bool => (constant a : T (Names Bool) [] name)) same)
  exact test (fun j => g (f j)) (decide_eq_true rfl)
    ((composite f g S).symm.trans (read.trans (composite f h S)))

end
end LibraryRenaming
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
