module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.PlacedTransform
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.CheckedPlacedControls

import all Mettapedia.GSLT.LanguageDef.DependentSignatures.PlacedTransform
import all Mettapedia.GSLT.LanguageDef.DependentSignatures.CheckedPlacedControls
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

/-! # Entering a lambda and returning its scoped reduct on Transform

The saved input remains in the row during the nested reduction. The three
successive target states record entry, the root reaction, and structural
reconstruction of the abstraction at its original dependent product display.
-/

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.PlacedTransformControls

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions
open FramedTransform
open StructuralPhaseRules (frame)
open TypedPlacesControls CheckedPlacedControls
open IdentityConversionBoundary (pointsContext)

abbrev scalars := PatternCodec.binaryScalars
abbrev heads := Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.PatternCodec.WithScalars.towerHeadCodec scalars
abbrev wire (n : Nat) := StructuralConvertedPrograms.wire (n := n) heads scalars

theorem exists_packet : binderPacket.isSome = true := by decide +kernel
def packet := binderPacket.get exists_packet

def machine := PlacedTransform.install heads scalars decoder atoms eqs rules named packet ambient (underBinder.display lhs)
def caller := (wire 2).store (underBinder.display lhs,Tm.lam lhs)
def initial := frame false caller
def entered := box caller (frame false ((wire 3).store (indexType,lhs)))
def reduced := box caller (frame true ((wire 3).store (indexType,rhs)))
def answer := frame true ((wire 2).store (underBinder.display lhs,Tm.lam rhs))
def wrongDisplay := frame false ((wire 2).store ((.var 1 : Tower.Tm 2),Tm.lam lhs))

def next := Executable.successors machine.hooks machine.rows

theorem actual_path : Relation.ReflTransGen (Fires machine) initial answer := by
  apply (PlacedTransform.installed_iff heads scalars decoder atoms eqs rules named packet ambient (underBinder.display lhs)
    (.lam lhs) (.lam rhs)).mpr
  have member : Tm.lam rhs ∈ outcomes := by rw [actual_binder]; exact Finset.mem_singleton_self _
  obtain ⟨c,offered,yes⟩ := Finset.mem_biUnion.mp member
  have eq : binderPacket = some c := Option.mem_toList.mp (List.mem_toFinset.mp offered)
  have same : packet = c := Option.some.inj ((Option.some_get exists_packet).trans eq)
  exact same.symm ▸ yes

theorem no_id_crossing (plan : CheckedPlacedSearch.Packet) :
    ¬ Cross (PlacedTransform.install heads scalars decoder atoms eqs rules named plan pointsContext (reflexivity.display lhs))
      ((wire 3).store (reflexivity.display lhs,reflexivity.filled lhs)) ((wire 3).store (reflexivity.display lhs,reflexivity.filled rhs)) := by
  intro path
  exact no_identity_packet named plan ((PlacedTransform.installed_iff heads scalars decoder atoms eqs rules named plan
    pointsContext (reflexivity.display lhs) _ _).mp path)


private theorem outermost : ∃ form cv child, packet = CheckedPlacedSearch.Packet.place 0 form cv child := by
  let label : CheckedPlacedSearch.Packet → Option Nat
    | .root _ => none
    | .place i _ _ _ => some i
  have yes : label packet = some 0 := by decide +kernel
  cases h : packet with
  | root _ => rw [h] at yes; contradiction
  | place i f cv c =>
    rw [h] at yes
    obtain rfl : i = 0 := Option.some.inj yes
    exact ⟨f,cv,c,rfl⟩

theorem wrong_display_refused : next wrongDisplay = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z listed
  have fired := (executable_iff machine (PlacedTransform.install_ready heads scalars decoder atoms eqs rules named
    packet ambient (underBinder.display lhs)) _ _).mp listed
  obtain ⟨f,cv,c,shape⟩ := outermost
  have atLabel : named 2 ambient 0 = some underBinder := rfl
  simp only [machine,shape,PlacedTransform.install,atLabel] at fired
  exact PlacedTransform.wrong_at_entry heads scalars decoder atoms ambient underBinder f cv _
    lhs (.var 1) (fun eq => by cases eq) z fired

end Mettapedia.GSLT.LanguageDef.DependentSignatures.PlacedTransformControls

end
