module

public import Mettapedia.GSLT.Compilation.Correctness.OccurrenceCarriers

/-!
# Reading a sequence of typed rule applications

An application records its declaration, the collection notation at
that occurrence and the remaining operands for formation. Once the
operations have been selected the reader constructs in their fibre.
A note about an expected sort can shorten the notation. It can never
supply an alternative constructor when the operation is ambiguous.

The trace can use one declaration many times. Its list of source
addresses, operations and operands determines every resulting visit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedCollections

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.Extension
open CollectionViews (Choice)
open CarrierChoices (restore store possible)

variable {l : LanguageDef.Source} {base : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}

theorem Visit.offer_injective : Function.Injective (Visit.offer (notationLanguage := base) (R := R)) := by
  intro v w same
  have x := (accept_iff base R v.offer v).mpr rfl
  have y := (accept_iff base R v.offer w).mpr same.symm
  exact Option.some.inj (x.symm.trans y)

structure Application (base : LanguageDef.Source) (R : TypedOccurrenceReader.Reading l) where
  site : Occurrence l
  labels : DeclarationDocument (Choice base)
  fields : Occurrence.Parameters R

namespace Application

variable (d : Application base R)

/-- Interpret only the address and the collection labels. A successful
interpretation may still lack a legal dependent sort assignment. -/
def operands : Option (Offer base R) := do
  let cs ← restore base d.site.places d.labels.values
  return ⟨d.site.position,⟨d.fields.extra,cs⟩,d.fields.arguments,d.fields.exposed⟩

def elaborate : Option (Visit base R) := do
  let x ← Occurrence.read base d.site d.labels
  let y ← Occurrence.formAt base d.site R x d.fields
  return y.val

theorem operands_eq :
    d.operands = (Occurrence.read base d.site d.labels).map
      (fun x => Occurrence.offer base d.site R x d.fields) := by
  unfold operands Occurrence.read
  split <;> rename_i h <;> rw (occs := .pos [1]) [h] <;> rfl

theorem elaborate_iff (v : Visit base R) :
    d.elaborate = some v ↔ d.operands = some v.offer := by
  rw [operands_eq]
  unfold elaborate
  cases h : Occurrence.read base d.site d.labels with
  | none => simp
  | some x =>
    change (Occurrence.formAt base d.site R x d.fields).bind (fun y => some y.val) = some v ↔
      some (Occurrence.offer base d.site R x d.fields) = some v.offer
    constructor
    · intro ok
      obtain ⟨y,read,same⟩ := Option.bind_eq_some_iff.mp ok
      have chosen := (Occurrence.formAt_iff base d.site R x d.fields y).mp read
      rw [Option.some.inj same] at chosen
      exact congrArg some ((accept_iff ..).mp chosen).symm
    · intro ok
      have exactOffer := (Option.some.inj ok).symm
      have okAt : Occurrence.agrees base R d.site x v := by
        change v.offer.position = d.site.position ∧ v.offer.annotations.collections = x.val
        rw [exactOffer]
        exact ⟨rfl,rfl⟩
      exact Option.bind_eq_some_iff.mpr ⟨⟨v,okAt⟩,
        (Occurrence.formAt_iff ..).mpr ((accept_iff ..).mpr exactOffer),rfl⟩

theorem elaborate_all (ds : List (Application base R)) (vs : List (Visit base R)) :
    ds.mapM elaborate = some vs ↔ ds.mapM operands = some (vs.map Visit.offer) := by
  rw [List.mapM_eq_some_iff_forall₂,List.mapM_eq_some_iff_forall₂,List.forall₂_map_right_iff]
  simp only [elaborate_iff]

def writeAt (v : Visit base R) (site : Occurrence l) : Application base R :=
  ⟨site,.bundle ((store base site.places v.offer.annotations.collections).map
    DeclarationDocument.declaration),Occurrence.parameters base R v.offer⟩

theorem at_site (v : Visit base R) (site : Occurrence l)
    (position : site.position = v.offer.position)
    (allowed : List.Forall₂ (possible base) site.places v.offer.annotations.collections) :
    (writeAt v site).elaborate = some v := by
  rw [elaborate_iff]
  unfold operands writeAt
  simp only [DeclarationDocument.values_bundle_map,CarrierChoices.restore_store base allowed,position]
  rfl

def write (v : Visit base R) : Application base R :=
  writeAt v (Occurrence.openAt v.offer.position)

theorem read_write (v : Visit base R) : (write v).elaborate = some v :=
  at_site v _ rfl (Occurrence.selected base R v).property

theorem read_sequence (vs : List (Visit base R)) :
    (vs.map write).mapM elaborate = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons,List.mapM_cons,read_write,ih]; rfl

/-- Two descriptions produce the same ordered instructions exactly when
their recovered operands coincide. Repeated occurrences are retained. -/
theorem faithful {ds es : List (Application base R)} {vs ws : List (Visit base R)}
    (left : ds.mapM elaborate = some vs) (right : es.mapM elaborate = some ws) :
    ds.mapM operands = es.mapM operands ↔ vs = ws := by
  rw [(elaborate_all ..).mp left,(elaborate_all ..).mp right,Option.some.injEq]
  exact ⟨fun h => List.map_injective_iff.mpr Visit.offer_injective h,congrArg _⟩

#print axioms elaborate_all
#print axioms at_site
#print axioms read_sequence
#print axioms faithful

end Application

end Mettapedia.GSLT.Compilation.Correctness.ResolvedCollections
