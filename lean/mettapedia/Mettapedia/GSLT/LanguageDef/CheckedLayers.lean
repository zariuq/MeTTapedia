module

public import Mettapedia.GSLT.LanguageDef.Authoring
public import Mettapedia.GSLT.LanguageDef.CompatibleLayers
public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef

/-!
# Language definitions over a checked core

A layer can speak directly about the positions in the issued clauses.
If it was written over a presentation, pull it back along the canonical
presentation map. This retains its whole authoring language, including
the terms it refuses. Its total space then corresponds exactly to the
source definitions whose bases have already been resolved.

Changing the spelling of a base can change the type of its declarations.
`LanguageDef.install` therefore asks how to elaborate them at the issued
core. A document can also have its own admission checks after this step.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax

universe u v i

namespace Mettapedia.GSLT.LanguageDef

def Extension.CoGSLTLayer.onCore (L : Extension.CoGSLTLayer.{0,u,i} LanguageDef.Source) :
    Extension.CoGSLTLayer.{0,u,i} CoreLanguageDef :=
  L.reindex CoreLanguageDef.presentation

namespace ExtensionComposition.CompositionalLayer

def onCore (L : CompositionalLayer.{0,u} LanguageDef.Source) :
    CompositionalLayer.{0,u} CoreLanguageDef :=
  L.reindex CoreLanguageDef.presentation

@[simp] theorem onCore_product (L : CompositionalLayer.{0,u} LanguageDef.Source)
    (R : CompositionalLayer.{0,v} LanguageDef.Source) :
    (L.product R).onCore = L.onCore.product R.onCore :=
  reindex_product _ _ _

@[simp] theorem onCore_toCoGSLTLayer (L : CompositionalLayer.{0,u} LanguageDef.Source) :
    L.onCore.toCoGSLTLayer = L.toCoGSLTLayer.onCore := rfl

end ExtensionComposition.CompositionalLayer
end Mettapedia.GSLT.LanguageDef

namespace Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef

open Mettapedia.GSLT.LanguageDef.ExtensionComposition

/-- Issue one core and elaborate the declarations over that same core.
The proof lets a layer refer to the specific successful read. -/
def install (source : LanguageDef.Source) (layer : CompositionalLayer.{0,u} CoreLanguageDef)
    (resolve : ∀ c, source.toCore = .ok c → layer.Fiber c) :
    Except CoreReduction.Failure (LanguageDef layer) :=
  match h : source.toCore with
  | .error e => .error e
  | .ok c => .ok (attach c layer (resolve c h))

theorem install_erase (source : LanguageDef.Source) (layer : CompositionalLayer.{0,u} CoreLanguageDef)
    (resolve : ∀ c, source.toCore = .ok c → layer.Fiber c) :
    (install source layer resolve).map (fun d => d.base) = source.toCore := by
  unfold install
  split <;> simp_all [Except.map]

theorem install_product (source : LanguageDef.Source)
    (L : CompositionalLayer.{0,u} CoreLanguageDef) (R : CompositionalLayer.{0,v} CoreLanguageDef)
    (left : ∀ c, source.toCore = .ok c → L.Fiber c)
    (right : ∀ c, source.toCore = .ok c → R.Fiber c) :
    install source (L.product R) (fun c h => (left c h, right c h)) =
      (match h : source.toCore with
      | .error e => .error e
      | .ok c => .ok ((attach c L (left c h)).addLayer R (right c h))) := by
  unfold install
  split <;> rfl

section Layers

variable {L : CompositionalLayer.{0,u} LanguageDef.Source}

/-- Issue the base once, then elaborate the declarations over the issued
core. The payload type can change, for instance from written rule names
to indices into the checked clauses. A source error and a rejected layer
have different results. -/
def lower {ε : Type v} (d : LanguageDef L) (target : CompositionalLayer.{0,i} CoreLanguageDef)
    (transport : ∀ c, d.base.toCore = .ok c → L.Fiber d.base → Except ε (target.Fiber c)) :
    Except (CoreReduction.Failure ⊕ ε) (LanguageDef target) :=
  match h : d.base.toCore with
  | .error problem => .error (.inl problem)
  | .ok c => match transport c h d.extension with
    | .error problem => .error (.inr problem)
    | .ok payload => .ok (attach c target payload)

section Admission

variable {ε : Type v} (d : LanguageDef L) (target : CompositionalLayer.{0,i} CoreLanguageDef)
  (transport : ∀ c, d.base.toCore = .ok c → L.Fiber d.base → Except ε (target.Fiber c))

theorem lower_failure {e : CoreReduction.Failure} (failed : d.base.toCore = .error e) :
    d.lower target transport = .error (.inl e) := by
  unfold lower
  split
  · rename_i _ h
    cases h.symm.trans failed
    rfl
  · rename_i _ h
    cases h.symm.trans failed

theorem lower_issued {c : CoreLanguageDef} (issued : d.base.toCore = .ok c) :
    d.lower target transport = match transport c issued d.extension with
    | .error e => .error (.inr e)
    | .ok x => .ok (attach c target x) := by
  unfold lower
  split
  · rename_i _ h
    cases h.symm.trans issued
  · rename_i _ h
    cases h.symm.trans issued
    rfl

/-- A successful result carries exactly the issued core and the
accepted payload at that core. -/
theorem lower_iff (out : LanguageDef target) :
    d.lower target transport = .ok out ↔
      ∃ h : d.base.toCore = .ok out.base, transport out.base h d.extension = .ok out.extension := by
  constructor
  · intro ok
    unfold lower at ok
    split at ok
    · contradiction
    · rename_i c checked
      split at ok
      · contradiction
      · rename_i _ accepted
        cases ok
        exact ⟨checked,accepted⟩
  · rintro ⟨issued,accepted⟩
    rw [lower_issued d target transport issued, accepted]

end Admission

/-- In the common case only the spelling of the base has changed. -/
def toCore {ε : Type v} (d : LanguageDef L)
    (transport : ∀ c, d.base.toCore = .ok c → L.Fiber d.base → Except ε (L.Fiber c.presentation)) :
    Except (CoreReduction.Failure ⊕ ε) (LanguageDef L.onCore) :=
  d.lower L.onCore transport

section Rebase
variable {ε : Type v} (d : LanguageDef L)
  (transport : ∀ c, d.base.toCore = .ok c → L.Fiber d.base → Except ε (L.Fiber c.presentation))

theorem source_failure {e : CoreReduction.Failure} (failed : d.base.toCore = .error e) :
    d.toCore transport = .error (.inl e) :=
  lower_failure d L.onCore transport failed

theorem on_issued {c : CoreLanguageDef} (issued : d.base.toCore = .ok c) :
    d.toCore transport = match transport c issued d.extension with
    | .error e => .error (.inr e)
    | .ok x => .ok (attach c L.onCore x) := by
  rw [toCore, lower_issued d L.onCore transport issued]
  cases transport c issued d.extension <;> rfl

theorem toCore_iff (out : LanguageDef L.onCore) :
    d.toCore transport = .ok out ↔
      ∃ h : d.base.toCore = .ok out.base, transport out.base h d.extension = .ok out.extension :=
  lower_iff d L.onCore transport out

end Rebase

/-- Read off the canonical presentation and the very same declarations. -/
def readback (d : LanguageDef L.onCore) : LanguageDef L :=
  attach d.base.presentation L d.extension

theorem readback_injective : Function.Injective (readback (L := L)) := by
  rintro ⟨c,x⟩ ⟨c',y⟩ h
  have eq : c = c' := CoreLanguageDef.presentation_injective (congrArg (·.base) h)
  subst c'
  have eqPayload : x = y := eq_of_heq (LanguageDef.mk.inj h).2
  cases eqPayload
  rfl

/-- Every decoration of an already resolved presentation comes from
one and only one decoration of the corresponding checked core. -/
theorem readback_exact (d : LanguageDef L) :
    (∃! issued : LanguageDef L.onCore, issued.readback = d) ↔
      CoreReduction.isResolved d.base = true := by
  constructor
  · rintro ⟨issued,rfl,_⟩
    exact issued.base.checked
  · rcases d with ⟨source,payload⟩
    intro ok
    have issued : ∃ c : CoreLanguageDef, c.presentation = source :=
      ⟨.ofResolved source ok, CoreLanguageDef.presentation_ofResolved _ _⟩
    obtain ⟨c,rfl⟩ := issued
    exact ⟨⟨c,payload⟩,rfl,fun _ h => readback_injective h⟩

theorem readback_product (R : CompositionalLayer.{0,v} LanguageDef.Source)
    (d : LanguageDef L.onCore) (p : R.Fiber d.base.presentation) :
    readback (L := L.product R) (d.addLayer R.onCore p) = d.readback.addLayer R p := rfl

/-- The issued clauses run with the reserved query provider. -/
theorem reducts_readback (d : LanguageDef L.onCore) (env : Engine.RelationEnv)
    (fuel : Nat) (s : Pattern) :
    d.base.reductsUsing env fuel s =
      ContextualStep.reductsUsing env d.readback.base fuel s :=
  d.base.reducts_exact env fuel s

end Layers
end Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef

namespace Mettapedia.GSLT.LanguageDef.CheckedAuthoring

open Mettapedia.GSLT.LanguageDef.ExtensionComposition
open Mettapedia.GSLT.LanguageDef.InferenceExtension

def source : LanguageDef.Source := .empty "ThreeLayers"

/-- The match delimiter belongs to the enclosing expression. -/
example : (match languageDef! (source) with | ⟨s,_⟩ => s.name) = "ThreeLayers" := by decide

def base : CoreLanguageDef := .ofResolved source (by decide)

def marker : ProofCalculus :=
  { judgments := [{ head := "Marked", arity := 0 }] }

abbrev proofLayer := calculusLayer.onCore

/-- All three documents have the same issued core. -/
def threeLayers (last : ProofCalculus) :
    LanguageDef ((proofLayer.product proofLayer).product proofLayer) :=
  languageDef! (base)
    with layer (proofLayer) { ProofCalculus.empty }
    and layer (proofLayer) { ProofCalculus.empty }
    and layer (proofLayer) { last }

example : (threeLayers marker).base = base := rfl

example : (threeLayers marker).extension =
    ((ProofCalculus.empty, ProofCalculus.empty), marker) := rfl

/-- Erasure alone cannot distinguish the two documents. Reading their
payloads in the authoring GSLT does distinguish them. -/
theorem final_layer_is_not_erased :
    (threeLayers marker).authoredSource ≠ (threeLayers ProofCalculus.empty).authoredSource := by
  intro same
  let L := (proofLayer.product proofLayer).product proofLayer
  have eq := congrArg (L.elaborate base) same
  have equal := Option.some.inj ((threeLayers marker).elaborate_authoredSource.symm.trans
    (eq.trans (threeLayers ProofCalculus.empty).elaborate_authoredSource))
  have judgments := congrArg
    (fun payload : (ProofCalculus × ProofCalculus) × ProofCalculus => payload.2.judgments) equal
  change marker.judgments = [] at judgments
  contradiction

/-- A proof document can carry one conversion interface. Two imports
with competing interfaces fail at the layer, independently of whether
the grammar passed its own checks. -/
def appendOnRead (d : LanguageDef calculusLayer) (extra : ProofCalculus) :
    Except (CoreReduction.Failure ⊕ String) (LanguageDef proofLayer) :=
  d.toCore fun _ _ declarations =>
    match ProofCalculus.append? declarations extra with
    | some combined => .ok combined
    | none => .error "two conversion interfaces"

def conversion (version : String) : ProofCalculus :=
  { judgments := [{ head := "Same", arity := 2 }], conversion := some ⟨"Same",version⟩ }

example :
    (appendOnRead (languageDef! (source) with layer (calculusLayer) { marker })
      (conversion "v1")).toOption.map (fun d => d.extension.judgments.map (·.head)) =
        some ["Marked", "Same"] := by decide +kernel

example : (match appendOnRead (languageDef! (source) with layer (calculusLayer) { conversion "v1" })
    (conversion "v2") with
  | .error (.inr _) => true
  | _ => false) = true := by decide +kernel

def missingSort : LanguageDef.Source :=
  { source with «terms» :=
      [{ label := "K", category := "Absent", params := [], syntaxPattern := [.terminal "K"] }] }

example : (match appendOnRead (languageDef! (missingSort) with layer (calculusLayer) { conversion "v1" })
    (conversion "v2") with
  | .error (.inl _) => true
  | _ => false) = true := by decide +kernel

end Mettapedia.GSLT.LanguageDef.CheckedAuthoring
