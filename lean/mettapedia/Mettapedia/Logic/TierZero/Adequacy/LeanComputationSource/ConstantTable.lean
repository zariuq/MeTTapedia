module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalBinding
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionHistory
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Visible declarations at an article prefix

A reference needs the name, the number of universe parameters,
the type and the permitted unfolding. Extension preserves all
four observations when an earlier name cannot be replaced.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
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

namespace ConstantTable

open Lean4Lean (VLevel)
open Spec (Revision)

structure Entry where
  name : _root_.Lean.Name
  levels : Nat
  type : Spec.Expr
  body : Option Spec.Expr

/-- Transient numbers are local to the article. Its name table
determines which declarations they denote. -/
abbrev Table := Nat → Option Entry

def start : Table := fun _ => none

def Apart (D : Table) :=
  ∀ ⦃i j e f⦄, D i = some e → D j = some f → e.name = f.name → i = j

/-- Only transparent definitions request access to a body.
A declaration's own proof is checked before it can be cited. -/
structure Entry.Found (e : Entry) (base : Revision.Theory)
    (s : _root_.Lean.DefinitionSafety) (ci : Spec.ConstInfo) : Prop where
  seen : base.visible.lookup e.name = some ci
  safe : Spec.constAllowed s ci
  count : ci.uvars = e.levels
  type : ci.type = e.type
  delta : ∀ ⦃v⦄, e.body = some v → ci.deltaValue? = some v

def Available (D : Table) (base : Revision.Theory) (s : _root_.Lean.DefinitionSafety) :=
  ∀ ⦃i e⦄, D i = some e → ∃ ci, Entry.Found e base s ci

theorem initial (base : Revision.Theory) (s : _root_.Lean.DefinitionSafety) :
    Available start base s := fun _ _ h => nomatch h

theorem first : Apart start := fun _ _ _ _ h => nomatch h

variable {i k : Nat} {e : Entry} {D : Table} {base later : Revision.Theory}
    {s : _root_.Lean.DefinitionSafety}

def extend (D : Table) (i : Nat) (e : Entry) : Table := fun j => if i = j then some e else D j

theorem fresh (ok : Available D base s) (absent : base.visible.lookup e.name = none)
    (mem : D k = some e) : False := by
  obtain ⟨_,read⟩ := ok mem
  rw [read.seen] at absent
  cases absent

theorem further (ok : Available D base s) (more : Revision.Grows base later) :
    Available D later s := by
  intro i e found
  obtain ⟨ci,read⟩ := ok found
  exact ⟨ci,{read with seen := more.visible.lookup read.seen}⟩

theorem next (ok : Available D base s) (more : Revision.Grows base later)
    {ci : Spec.ConstInfo} (read : Entry.Found e later s ci) :
    Available (extend D i e) later s := by
  intro j x found
  unfold extend at found
  split at found
  · cases found
    exact ⟨_,read⟩
  · exact further ok more found

theorem keep_names (ok : Available D base s) (distinct : Apart D)
    (absent : base.visible.lookup e.name = none) : Apart (extend D i e) := by
  intro j k a b left right same
  unfold extend at left right
  split at left <;> split at right
  · exact ‹i = j›.symm.trans ‹i = k›
  · cases left
    exact (fresh ok (same ▸ absent) right).elim
  · cases right
    exact (fresh ok (same.symm ▸ absent) left).elim
  · exact distinct left right same

end ConstantTable
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
