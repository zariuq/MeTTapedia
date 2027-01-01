module

public import Mettapedia.GSLT.Compilation.Correctness.CarrierOmission
public import Mettapedia.GSLT.Compilation.Correctness.CollectionFormations
public import Mettapedia.GSLT.LanguageDef.DependentElaboration

/-!
# Collection constructors at an occurrence of a rule

At a known type one may omit a uniquely determined constructor. At
an open position all choices remain available. When two operations
of the same sort use the same carrier, the selected operation matters.

The first layer is a document of labels. Reading it establishes one
operation per position, including the structural reading. The second
layer is the formation of the actual higher-order instruction at that
ordinal. It receives the selected operations as inputs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.Extension
open CollectionViews (Choice)

namespace CarrierChoices

variable (l : LanguageDef.Source)

theorem recover_possible {p : Position} {x y : Choice l}
    (read : recoverAt l p x = some y) : possible l p y := by
  apply (alternatives_iff l p y).mp
  unfold recoverAt at read
  split at read
  · rename_i h
    cases read
    simp [h]
  · split at read
    · cases read; assumption
    · contradiction

theorem restore_possible {sites : List Position} {tags cs : List (Choice l)}
    (read : restore l sites tags = some cs) :
    List.Forall₂ (possible l) sites cs := by
  unfold restore at read
  split at read
  · rename_i shape
    have paired := List.mapM_eq_some_iff_forall₂.mp read
    clear read
    induction sites generalizing tags cs with
    | nil =>
      cases tags <;> simp only [List.length_cons,List.length_nil] at shape
      · cases paired; exact .nil
      · omega
    | cons p ps ih =>
      cases tags with
      | nil => simp at shape
      | cons x xs =>
        simp only [List.zip_cons_cons] at paired
        cases paired with
        | cons atHead rest =>
          exact .cons (recover_possible l atHead) (ih (Nat.succ.inj shape) rest)
  · contradiction

end CarrierChoices

namespace ResolvedCollections

open CarrierChoices (Position possible restore store)

variable {l : LanguageDef.Source}

/-- The declaration fixes which sites need a carrier. Earlier formation
choices can also supply the expected sorts at some of these sites. -/
structure Occurrence (l : LanguageDef.Source) where
  position : Fin l.rewrites.length
  places : List Position
  shape : places.map Prod.fst = CollectionViews.kinds (body (l.rewrites.get position))

namespace Occurrence

def openAt (i : Fin l.rewrites.length) : Occurrence l where
  position := i
  places := (CollectionViews.kinds (body (l.rewrites.get i))).map (·,none)
  shape := by simp [Function.comp_def]

variable (base : LanguageDef.Source) (a : Occurrence l)

abbrev Labels := {xs : List (Choice base) // List.Forall₂ (possible base) a.places xs}

def read (doc : DeclarationDocument (Choice base)) : Option (Labels base a) :=
  match h : restore base a.places doc.values with
  | none => none
  | some xs => some ⟨xs,CarrierChoices.restore_possible base h⟩

theorem read_iff (doc : DeclarationDocument (Choice base)) (x : Labels base a) :
    read base a doc = some x ↔ restore base a.places doc.values = some x.val := by
  unfold read
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h,Subtype.ext_iff]

def labels : CoGSLTLayer (Occurrence l) where
  Fiber := Labels base
  sourceGSLT _ := ExactDeclarationCodec.documentGSLT (Choice base)
  elaborate := read base
  quote site x := .bundle ((store base site.places x.val).map DeclarationDocument.declaration)
  elaborate_quote site x := (read_iff base site _ x).mpr (by
    rw [DeclarationDocument.values_bundle_map]
    exact CarrierChoices.restore_store base x.property)
  elaborate_equation site d e equal := by
    change DeclarationDocument (Choice base) at d e
    change d.values = e.values at equal
    apply Option.ext
    intro x
    exact (read_iff base site d x).trans
      ((iff_of_eq (congrArg (fun cs => restore base site.places cs = some x.val) equal)).trans
        (read_iff base site e x).symm)
  elaborate_rewrite := by intros _ _ _ h; cases h

variable (R : TypedOccurrenceReader.Reading l)

def formations : CoGSLTLayer (Occurrence l) where
  Fiber _ := Visit base R
  sourceGSLT _ := GSLT.stepFree (Offer base R)
  elaborate _ := accept base R
  quote _ v := v.offer
  elaborate_quote _ v := (accept_iff base R _ v).mpr rfl
  elaborate_equation := by rintro _ _ _ rfl; rfl
  elaborate_rewrite := by intros _ _ _ h; cases h

def agrees (site : Occurrence l) (x : Labels base site) (v : Visit base R) : Prop :=
  v.offer.position = site.position ∧ v.offer.annotations.collections = x.val

instance decideAgreement (site : Occurrence l) (x : Labels base site) (v : Visit base R) :
    Decidable (agrees base R site x v) := by unfold agrees; infer_instance

abbrev At (site : Occurrence l) (x : Labels base site) :=
  {v : Visit base R // agrees base R site x v}

/-- Context and sort arguments still to be supplied after reading the
collection labels. The ordinal and operations have already been fixed. -/
structure Parameters where
  extra : TypedSourceContexts.Context
  arguments : SortsAt R
  exposed : Option (SortsAt R)

def parameters (o : Offer base R) : Parameters R := ⟨o.annotations.extra,o.arguments,o.exposed⟩

def offer (x : Labels base a) (fields : Parameters R) : Offer base R :=
  ⟨a.position,⟨fields.extra,x.val⟩,fields.arguments,fields.exposed⟩

/-- Construct the instruction inside the selected fibre. No alternative
constructor or occurrence is considered. -/
def formAt (x : Labels base a) (fields : Parameters R) : Option (At base R a x) :=
  match found : accept base R (offer base a R x fields) with
  | none => none
  | some v => some ⟨v,by
      have eq := (accept_iff ..).mp found
      change v.offer.position = a.position ∧ v.offer.annotations.collections = x.val
      rw [eq]
      exact ⟨rfl,rfl⟩⟩

theorem formAt_iff (x : Labels base a) (fields : Parameters R)
    (y : At base R a x) :
    formAt base a R x fields = some y ↔
      accept base R (offer base a R x fields) = some y.val := by
  unfold formAt
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h,Subtype.ext_iff]

/-- Independently supplied addresses must agree before reading any
remaining fields. A caller constructing an offer uses `formAt` directly. -/
def fromOffer (x : Labels base a) (o : Offer base R) : Option (At base R a x) :=
  if o.position = a.position ∧ o.annotations.collections = x.val then
    formAt base a R x (parameters base R o)
  else none

theorem fromOffer_iff (x : Labels base a) (o : Offer base R) (y : At base R a x) :
    fromOffer base a R x o = some y ↔ accept base R o = some y.val := by
  unfold fromOffer
  split
  · rename_i matchAt
    have same : offer base a R x (parameters base R o) = o := by
      unfold offer
      rw [← matchAt.1,← matchAt.2]
      rfl
    rw [formAt_iff,same]
  · rename_i bad
    rw [accept_iff]
    exact ⟨by intro h; contradiction,fun eq => (bad (eq ▸ y.property)).elim⟩

def proceed : CoGSLTLayer.FamilyReader (labels base) (formations base R) (agrees base R) :=
  fun site => fromOffer base site R

/-- Independent reading with compatibility and type-directed reading
produce the same instruction, including the same failure cases. -/
theorem composed :
    ∀ site s t, ((labels base).readWith (formations base R) (agrees base R)
      (proceed base R) site s t).map ((labels base).pairEquiv (formations base R)
        (agrees base R) site) =
      (@CoGSLTLayer.compatible _ (labels base) (formations base R) (agrees base R)
        (decideAgreement base R)).elaborate site (s,t) :=
  (@CoGSLTLayer.dependent_iff _ (labels base) (formations base R) (agrees base R)
    (proceed base R) (decideAgreement base R)).mp fun site x o y => fromOffer_iff base site R x o y

/-- Omitting the sort introduces no arbitrary default. All checked
applications are representable with their original list of choices. -/
def selected (v : Visit base R) : Labels base (openAt v.offer.position) :=
  ⟨v.offer.annotations.collections,by
    have offered := List.mem_sections.mp v.reading.offered
    apply List.forall₂_map_left_iff.mpr
    have roles := List.forall₂_map_right_iff.mp offered
    exact List.Forall₂.flip roles⟩

def atVisit (v : Visit base R) :
    At base R (openAt v.offer.position) (selected base R v) := ⟨v,rfl,rfl⟩

theorem selected_iff (v : Visit base R) (doc : DeclarationDocument (Choice base)) :
    read base (openAt v.offer.position) doc = some (selected base R v) ↔
      restore base (openAt v.offer.position).places doc.values = some v.offer.annotations.collections :=
  read_iff ..

theorem generate (v : Visit base R) :
    formAt base (openAt v.offer.position) R (selected base R v) (parameters base R v.offer) =
      some (atVisit base R v) := by
  rw [formAt_iff]
  exact (accept_iff _ _ _ v).mpr rfl

theorem incompatible {x : Labels base a} {o : Offer base R}
    (different : o.annotations.collections ≠ x.val) : fromOffer base a R x o = none := by
  simp [fromOffer,different]

#print axioms composed
#print axioms selected
#print axioms generate
#print axioms incompatible

end Occurrence

end ResolvedCollections

end Mettapedia.GSLT.Compilation.Correctness
