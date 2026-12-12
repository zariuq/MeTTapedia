module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.CheckedPlacedSearch
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.TypedPlacesControls
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.InductiveElaboration

import all Mettapedia.GSLT.LanguageDef.DependentSignatures.CheckedPlacedSearch
import all Mettapedia.GSLT.LanguageDef.DependentSignatures.TypedPlacesControls
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Examples.InductiveElaboration
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # Executable binder and identity-place controls

A table grants the single-binder place in the outer context and the
reflexivity place in the points context. The same inner directed rule is
valid at its own sort in both cases. Its indexed enclosing identity type
cannot keep the original display after replacement.
-/

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.CheckedPlacedControls

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.OSLF.Binding.WireCodec
open CheckedPlacedSearch CheckedPlaceFormation TypedPlacesControls
open IdentityConversionBoundary (pointsContext level)

abbrev decoder : StructuralConversionCode.RootDecoder Tower.rules.computation := .ofEmpty _ rfl
abbrev atoms : ReceiptCodecs.Symbols Tower.Head decoder.Code :=
  ReceiptCodecs.symbolsOf (Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.PatternCodec.WithScalars.towerHeadCodec PatternCodec.binaryScalars) (fun _ => ⟨Empty.elim,fun _ => none,fun e => nomatch e⟩)

abbrev eqs : List (Schema Tower.Head) := []
abbrev rules := [chooseArgument]

/-- A label is scoped to its exact ambient telescope. -/
def named : Authority Tower.rules
  | 2,Γ,0 => if same : ambient = Γ then some (same ▸ underBinder) else none
  | 3,Γ,0 => if same : pointsContext = Γ then some (same ▸ reflexivity) else none
  | _,_,_ => none

def checkedSort {n : Nat} (Γ : Tower.Ctx n) (a : Tower.Tm n) (u : Tower.Head) :
    Option (ReceiptCodecs.ContextData Tower.Head decoder.Code n × SortCode decoder n) := do
  let c ← FormationSensitiveElaboration.elaborate Tower.rules decoder (InductiveElaborationControls.choices decoder.Code)
    48 Γ a (.head u)
  return (c.context,(u,c.term))

/-- The root pool offers the actual rule at the identity substitution in
the three-variable context. It contains no proposed enclosing target. -/
def inner : Option Packet := do
  let (ctx,sort) ← checkedSort pointsContext indexType (.sort level)
  let cert ← Hosting.propose decoder rules (Γ := pointsContext) indexType
    (InductiveElaborationControls.choices decoder.Code) 48 ⟨0,by decide⟩ ids
  return .root ((rootCodec decoder atoms eqs rules pointsContext).put (ctx,sort,[],[cert]))

def binderPacket : Option Packet := do
  let root ← inner
  let productSort ← checkedSort ambient (underBinder.display lhs) (.sort (.max level level))
  let bodySort ← checkedSort pointsContext (inst0 lhs underBinder.family) (.sort level)
  let formed : LocalCode decoder underBinder.locals := (productSort.2,bodySort.2)
  let stable := (ReceiptCodecs.conversion atoms 3).put (.refl indexType)
  return .place 0 ((localCodec decoder atoms underBinder.locals).put formed) stable root

def outcomes := binderPacket.toList.toFinset.biUnion fun c => run decoder atoms eqs rules named c ambient
  (underBinder.display lhs) (.lam lhs)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem actual_binder : outcomes = {Tm.lam rhs} := by decide +kernel

theorem unseeded_binder : ∃ k, ∀ j, k ≤ j → Tm.lam rhs ∈ stage decoder atoms eqs rules named ambient
    (underBinder.display lhs) (fun _ => []) j (.lam lhs) := by
  have hit : Tm.lam rhs ∈ outcomes := by rw [actual_binder]; exact Finset.mem_singleton_self _
  obtain ⟨c,_,good⟩ := Finset.mem_biUnion.mp hit
  apply (eventual_paths decoder atoms eqs rules named (fun _ h => by cases h) _ _ _ _ _).mp
  exact Relation.ReflTransGen.single (sound decoder atoms eqs rules named (fun _ h => by cases h) c _ _ _ _ good)

/-- No receipt can transport the inner rewrite through this indexed
reflexivity family at the original display. This holds even if other
authorized places or alternate nested computations are offered. -/
theorem no_identity_packet (authority : Authority Tower.rules) (c : Packet) :
    reflexivity.filled rhs ∉ run decoder atoms eqs rules authority c pointsContext
      (reflexivity.display lhs) (reflexivity.filled lhs) := by
  intro h
  have placed := sound decoder atoms eqs rules authority (fun _ h => by cases h) c _ _ _ _ h
  have typed := placed.preserves (fun _ h => by cases h)
    (fun r member => List.mem_singleton.mp member ▸ qualified)
  exact indexed_target_changes_type.2 typed.2

theorem no_stability_code (raw : Data) : stableAt decoder atoms pointsContext reflexivity lhs rhs raw = false := by
  cases eq : stableAt decoder atoms pointsContext reflexivity lhs rhs raw with
  | false => rfl
  | true => exact (reflexivity_unstable ((stable_iff decoder atoms pointsContext reflexivity lhs rhs).mpr ⟨raw,eq⟩)).elim

theorem label_denied (form proof : Data) (child : Packet) :
    run decoder atoms eqs rules named (.place 1 form proof child) ambient (underBinder.display lhs) (.lam lhs) = ∅ := rfl

/-- Even a sequence of unrelated placed reactions at this display cannot
reach the ill-sorted identity endpoint. This includes every finite search stage. -/
theorem no_identity_path (authority : Authority Tower.rules) :
    ¬ Relation.ReflTransGen (Placed Tower.rules {e | e ∈ eqs} {r | r ∈ rules} (Permits authority)
      pointsContext (reflexivity.display lhs)) (reflexivity.filled lhs) (reflexivity.filled rhs) := by
  intro path
  have inv {t} (p : Relation.ReflTransGen (Placed Tower.rules {e | e ∈ eqs} {r | r ∈ rules}
      (Permits authority) pointsContext (reflexivity.display lhs)) (reflexivity.filled lhs) t) :
      FormationSensitive.Judgment Tower.rules pointsContext t (reflexivity.display lhs) := by
    induction p with
    | refl => exact indexed_source
    | tail _ step _ =>
      exact (step.preserves (fun _ h => by cases h) (fun r hr => List.mem_singleton.mp hr ▸ qualified)).2
  exact indexed_target_changes_type.2 (inv path)

end Mettapedia.GSLT.LanguageDef.DependentSignatures.CheckedPlacedControls

end
