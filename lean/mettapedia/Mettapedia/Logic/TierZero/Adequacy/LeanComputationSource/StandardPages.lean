module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardProfiles

/-!
# Recursor uses of the standard public families

The same header and constructor table used for admitting each line
also answer its caller's questions. Small and large elimination for
the natural numbers share a table but expose different records and
computations.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open DeclarationOrder (Library)
open PublicDirectory (Book)
open CallerLevels (Registered Receives)
open ThreeFamilies (Symbol)
open Revision.Controls (eqNew natSmall dataRecord propOnly)
open Revision.HistoryControls (largeNat)
open CanonicalGroupReplay (iffNew nonemptyNew)
open CallerLevels (Internal InternalFamily UsesField UsesConstructor)
open Revision.CanonicalRecursion (display)
open ThreeFamilies (M Base env)
open PublicPage (Page)
open FamilyFormation.WrittenOut (T)
open Elimination (block)
open Ordinary (params)
open QuotientAdmission (eqHeader eqFamily)
open ChoiceAdmission (nonemptyHeader nonemptyFamily)
open PropextAdmission (iffHeader iffFamily)
open InductiveFiles (body)

namespace CanonicalFamilies

noncomputable section

def Group.contents : (g : Group) → T Base (params g.request.d.uvars) block
  | .equality => body eqHeader [eqFamily]
  | .iff => body iffHeader [iffFamily true]
  | .existence => body nonemptyHeader [nonemptyFamily]
  | .large => body NaturalPublication.header [NaturalPublication.family]
  | .small => body NaturalPublication.header [NaturalPublication.family]

theorem Group.written (g : Group) :
    NestedDeclaration.text (env g.request.d.uvars) g.request = some g.contents := by
  have typed : (env 1).universeAt (.param 0) = QuotientAdmission.u0 :=
    InstalledSignatures.faithful_universe_param0 ThreeFamilies.source.faithful
  have sort : (env 1).write (.sort (.param 0)) = some
      (UnseenValues.sortAt FamilyFormation.WrittenOut.noSorts QuotientAdmission.u0) := by
    rw [FieldIndices.Scope.write,typed]
  cases g with
  | iff | large | small => rfl
  | equality =>
    have first : (BlockEnvironment.source eqNew.d (env 1)).write (.sort (.param 0)) = _ := sort
    change NestedOpening.write _ _ _ (BlockEnvironment.source eqNew.d (env 1))
      [.sort (.param 0),.bvar 0] = _
    rw [NestedOpening.write,first]
    rfl
  | existence =>
    have first : (BlockEnvironment.source nonemptyNew.d (env 1)).write (.sort (.param 0)) = _ := sort
    change NestedOpening.write _ _ _ (BlockEnvironment.source nonemptyNew.d (env 1))
      [.sort (.param 0)] = _
    rw [NestedOpening.write,first]
    rfl

def Group.page (g : Group) : Page M (FamilyControls.current g.request) .v438 g.request where
  input := RecursorDeployment.input g.release
  external := g.internal.external g.direct.canonical _
  src := env g.request.d.uvars
  levels := rfl
  text := g.contents
  written := g.written
  first := g.request.d.types[0]'(by cases g <;> decide +kernel)
  atFirst := List.getElem?_eq_getElem _
  flags := g.features
  read := by cases g <;> rfl

theorem Group.exact_line (g : Group) : g.page.line = g.line := by
  cases g with
  | equality | iff | existence => rfl
  | large | small => exact (PropextAdmission.publish_zero_eq_self (N := Symbol) _).trans rfl

variable {N : Type} {a : N} {D : Book N} {old : Library N} {t : Theory}

theorem Group.caller (g : Group) (L : Places N) (f : Symbol → N)
    (book : Registered D a g.request.d (Recursors.declared g.features))
    (present : (a,NameTransport.move f g.line) ∈ old) (ordered : (old.map Prod.fst).Nodup)
    (more : Grows (Revision.addFamily .empty g.request) t) (valid : t.Valid) :
    Receives L D old t g.request := by
  rw [← g.exact_line] at present
  exact CallerLevels.moved_reception f (page := g.page) book g.internal present
    ordered g.direct g.release (by cases g <;> rfl) more valid.hidden

end
end CanonicalFamilies
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
