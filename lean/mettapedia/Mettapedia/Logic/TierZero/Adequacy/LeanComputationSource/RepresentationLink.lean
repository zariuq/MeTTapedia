module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.WrittenReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ByteListing
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumeralHeader
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The actual predicate required by a text representation

A fresh external name determines one scheme. Its representation can only have been offered by a list construction or by the corresponding encoded literal.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace RepresentationLink

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head convert const headSays)
open Files (Names Issued)
open Ordinary (From params)
open DeclarationOrder (Library)
open MixedAnswers (Compared Spelled Aligned Observation)
open Spec Spec.Revision
open ContextualAssumptions (Locals)
open SelectedSpine (TermAt)
open SequenceReading (sequenceTy listedAt)
open WrittenReading (literalAt textsAt encodedAt representationAt package revisedAt Represents)
open ContainerInstance (substitute)
open NumeralHeader (named)
open QuotientAgreement (edition tag)
open Articles (scheme)
open scoped UnseenValues

variable {N : Type} {old : Library N} {i : N}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {F : SelectedSpine.Host N} {M : Places N} {env : Scope (Names N) Ω}
    {h b : T (Names N) Ω head} {f e c l o q K x v : TermAt N Ω}
    {P : T (Names N) (expr :: Ω) expr} {ed : T (Names N) Ω edition}
    {s : T (Names N) Ω sequenceTy} {xs : List UInt8}
    {S R : T (Names N) Ω scheme}

noncomputable section

/-- An observation obtained in an earlier prefix still refers to
the unique entry at this name in the receiving library. -/
theorem one (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs)
    (left : From (Issued old) ⟨Ω,hs,headSays (named i) S⟩)
    (right : From (Issued old) ⟨Ω,hs,headSays (named i) R⟩) : S = R := by
  have clean : ∀ j ∈ hs, HeadInstantiation.Clear j := by
    intro j h
    cases locals _ h <;> nofun
  have quiet : ∀ j ∈ hs, HeadLevels.Unissued j := by
    intro j h
    cases locals _ h <;> nofun
  obtain ⟨s,a,rfl⟩ := (HeadInstantiation.lookup clean quiet).mp left
  obtain ⟨r,b,rfl⟩ := (HeadInstantiation.lookup clean quiet).mp right
  have same := List.inj_on_of_nodup_map ordered a b (show (i,s).1 = (i,r).1 from rfl)
  cases same
  rfl

theorem inversion (M : Places N) (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs) :
    Observation old hs (representationAt noSorts x v K ed) ↔
      Represents (From (Issued old)) ⟨Ω,hs,representationAt noSorts x v K ed⟩ := by
  have closed := WrittenReading.exact_steps (B := Names N)
  have intro : From (Issued old) ⟨Ω,hs,representationAt noSorts x v K ed⟩ ↔
      Represents (From (Issued old)) ⟨Ω,hs,representationAt noSorts x v K ed⟩ := by
    apply closed.recover _ _ rfl
    · rintro _ ⟨_,_,rfl⟩
      nofun
    · intro j h
      cases locals _ h <;> nofun
  exact ⟨fun answer => intro.mp (answer.read M locals (Nat.blt_eq.mp (by kernel_rfl)) (by kernel_rfl)),
    fun yes => MixedAnswers.observe M ordered (fun _ m => m) (intro.mpr yes)⟩

theorem sequence (M : Places N) (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs)
    (seen : From (Issued old) ⟨Ω,hs,headSays (named i) (textsAt noSorts ed h K f e c P o)⟩) :
    Observation old hs (representationAt noSorts (literalAt noSorts (named i) s)
      (package noSorts o l q) K ed) ↔
    From (Issued old) ⟨Ω,hs,listedAt noSorts h f e c s l⟩ ∧
    From (Issued old) ⟨Ω,hs,convert q q (substitute P l)⟩ := by
  rw [inversion M ordered locals]
  constructor
  · intro step
    cases step with
    | sequence _ _ _ _ _ _ _ _ _ _ _ _ line values proof =>
      cases one ordered locals seen line
      exact ⟨values,proof⟩
    | encoding _ _ _ _ _ _ _ line _ => cases one ordered locals seen line
  · rintro ⟨values,proof⟩
    exact .sequence _ _ _ _ _ _ _ _ _ _ _ _ seen values proof

/-- The immediate representation of a newer string contains the
byte literal specified by its own encoding declaration. -/
theorem encoding (M : Places N) (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs)
    (seen : From (Issued old) ⟨Ω,hs,headSays (named i) (encodedAt noSorts b K P o)⟩) :
    Observation old hs (representationAt noSorts (literalAt noSorts (named i) s)
      (package noSorts o l q) K (revisedAt noSorts)) ↔
    l = literalAt noSorts b s ∧ From (Issued old) ⟨Ω,hs,convert q q (substitute P l)⟩ := by
  rw [inversion M ordered locals]
  constructor
  · intro step
    cases step with
    | sequence _ _ _ _ _ _ _ _ _ _ _ _ line _ _ => cases one ordered locals seen line
    | encoding _ _ _ _ _ _ _ line proof =>
      cases one ordered locals seen line
      exact ⟨rfl,proof⟩
  · rintro ⟨rfl,proof⟩
    exact .encoding _ _ _ _ _ _ _ seen proof

/-- Even a well-typed list for another sequence cannot represent
these bytes. This uses injectivity of the spine before any semantic
claim about the element type. -/
theorem list_mismatch (M : Places N) (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs)
    (seen : From (Issued old) ⟨Ω,hs,headSays (named i) (textsAt noSorts ed h K f e c P o)⟩)
    {ys : List UInt8} (diff : xs ≠ ys) :
    ¬ Observation old hs (representationAt noSorts (literalAt noSorts (named i) (LiteralSyntax.bytes xs))
      (package noSorts o (SequenceReading.expand h f e c ys) q) K ed) := by
  intro answer
  have values := ((sequence M ordered locals seen).mp answer).1
  exact diff ((ByteListing.contents M ordered locals).mp
    (MixedAnswers.observe M ordered (fun _ m => m) values))

theorem encoding_mismatch (M : Places N) (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs)
    (seen : From (Issued old) ⟨Ω,hs,headSays (named i) (encodedAt noSorts b K P o)⟩)
    {ys : List UInt8} (diff : xs ≠ ys) :
    ¬ Observation old hs (representationAt noSorts (literalAt noSorts (named i) (LiteralSyntax.bytes xs))
      (package noSorts o (literalAt noSorts b (LiteralSyntax.bytes ys)) q) K (revisedAt noSorts)) := by
  intro answer
  have wrong := ((encoding M ordered locals seen).mp answer).1
  have injective {a a' : T (Names N) Ω sequenceTy}
      (eq : literalAt noSorts b a = literalAt noSorts b a') : a = a' := by cases eq; rfl
  exact diff (LiteralSyntax.bytes_injective (injective wrong.symm))

theorem two_kinds (ordered : (old.map Prod.fst).Nodup) (locals : Locals hs)
    (seen : From (Issued old) ⟨Ω,hs,headSays (named i) (textsAt noSorts ed h K f e c P o)⟩)
    {other : TermAt N Ω} {Q : T (Names N) (expr :: Ω) expr} :
    ¬ From (Issued old) ⟨Ω,hs,headSays (named i) (encodedAt noSorts b other Q v)⟩ := by
  intro otherShape
  cases one ordered locals seen otherShape

end

end RepresentationLink
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
