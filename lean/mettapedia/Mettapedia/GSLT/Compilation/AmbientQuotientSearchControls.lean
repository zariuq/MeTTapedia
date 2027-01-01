module

public import Mettapedia.GSLT.Compilation.AmbientQuotientSearchReactions
public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.AmbientNuControls
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.AmbientCommControls
public import Mettapedia.GSLT.Corpus.AmbientNu
public import Mettapedia.GSLT.Corpus.AmbientComm

import all Mettapedia.GSLT.Compilation.AmbientQuotientSearchReactions
import all Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
import all Mettapedia.OSLF.NativeTypes.GeneratedLogic.AmbientNuControls
import all Mettapedia.OSLF.NativeTypes.GeneratedLogic.AmbientCommControls
import all Mettapedia.GSLT.Corpus.AmbientNu
import all Mettapedia.GSLT.Corpus.AmbientComm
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

/-! # Ambient quotient-search controls

The two authored module views declare the boundary and scope-extrusion
equations. A restriction can be pulled past an ambient name by weakening
that name; the inverse requires that the name admit strengthening. Concrete
controls distinguish a private name, the ambient that contains a capability,
and the rule/site label on an equivalent redex.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Mettapedia.GSLT.Compilation.AmbientQuotientSearch.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (FreeIn freeIn_bvar)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.Languages.ProcessCalculi.Ambient
open AmbientNuControls (a b x zero par amb enter leave dissolve restrict replicate)

theorem both_declare_boundary :
    "AmbientBoundary@0" ∈ Corpus.ambientNu.equations.map Equation.name ∧
      "AmbientBoundary@0" ∈ Corpus.ambientComm.equations.map Equation.name ∧
      "ScopeExtrusion@0" ∈ Corpus.ambientNu.equations.map Equation.name ∧
      "ScopeExtrusion@0" ∈ Corpus.ambientComm.equations.map Equation.name := by decide +kernel

def core (L : LanguageDef.Source) := L.toCore.toOption.map (·.language)

def moduleIdentifiers (L : LanguageDef.Source) : LanguageDef.Source :=
  { L with
    name := L.name ++ "." ++ L.name
    equations := L.equations.map fun (e : Equation) => {e with name := e.name ++ "@0"}}

/-- Actual file elaboration and the named OSLF reference model reduce to
the same complete core data after the two explicit source identifier
decorations. Neither comparison uses an empty common result. -/
theorem source_cores :
    (core Full.ambientNuCalc).isSome = true ∧ (core Comm.ambientCommCalc).isSome = true ∧
    core Corpus.ambientNu = (core Full.ambientNuCalc).map moduleIdentifiers ∧
    core Corpus.ambientComm = (core Comm.ambientCommCalc).map moduleIdentifiers := by decide_cbv

theorem rule_ordinals :
    Corpus.ambientNu.rewrites.map RewriteRule.name = ["In","Out","Open","ParCong","ResCong","AmbCong"] ∧
    Corpus.ambientComm.rewrites.map RewriteRule.name =
      ["In","Out","Open","CommName","CommCap","ParCong","ResCong","AmbCong"] := by decide +kernel

/-- Which inside names can come from outside the restriction in the
boundary law, in any ambient context. -/
theorem boundary_name_iff (underBinder : Pattern) :
    (∃ before, liftBVars 0 1 before = underBinder) ↔ ¬ FreeIn 0 underBinder := by
  constructor
  · rintro ⟨before,rfl⟩
    exact not_freeIn_liftBVars_below (by decide : 0 < 1)
  · intro fresh
    exact ⟨rename (dropIndex 0) underBinder,Steps.lift_drop fresh⟩

theorem bound_name_cannot_cross : ¬ ∃ before, liftBVars 0 1 before = .bvar 0 :=
  fun exists_ => ((boundary_name_iff _).mp exists_) (freeIn_bvar.mpr rfl)

open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution in
theorem boundary_firings :
    applyEquationAt Comm.ambientCoreCalc 1 Full.ambientBoundary .forward
      (amb (.bvar 0) (restrict (amb x zero))) =
        [restrict (amb (.bvar 1) (amb x zero))] ∧
    applyEquationAt Comm.ambientCoreCalc 0 Full.ambientBoundary .reverse (restrict (amb x zero)) = [] := by
  decide +kernel

def openPair := par [dissolve a zero, amb a zero]
def namedOpen : Labels.ReactionLabel := .rule 2
def namedRestrictedOpen : Labels.ReactionLabel := .under 4 (.rule 2)

theorem nu_open_exact : Nu.profile.run [()] openPair = [Nu.profile.canon zero] := by decide +kernel

theorem nu_needs_one_reaction : Nu.profile.canon zero ∉ Nu.profile.run [] openPair ∧
    Nu.profile.run [(),()] openPair = [] := by decide +kernel

theorem private_name_distinct :
    Nu.profile.canon (restrict (amb x zero)) ≠ Nu.profile.canon (amb a zero) := by decide +kernel

/-- The original rule witness on a plain presentation is Open, while the
equivalent redex with an unused enclosing restriction has ResCong(Open). -/
theorem rule_and_site :
    Labels.fromPool Nu.profile [openPair] 2 namedOpen openPair = [Nu.profile.canon zero] ∧
    Labels.fromPool Nu.profile [openPair] 2 namedRestrictedOpen openPair = [] ∧
    Labels.fromPool Nu.profile [restrict openPair] 2 namedRestrictedOpen openPair = [Nu.profile.canon zero] := by
  decide +kernel

theorem plain_presentations_miss_site :
    Labels.fromPool Nu.profile (AmbientNuForms.presentations (Nu.profile.canon openPair))
      2 namedRestrictedOpen openPair = [] := by decide +kernel

/-- Permitting arbitrary congruence sites preserves a primitive's name
across this example. The same candidate does not become an Out action. -/
theorem kind_under_restriction :
    Reactions.fromPool Nu.profile Reactions.Mobility.ordinal Reactions.nuCongruences [restrict openPair]
      2 1 .open openPair = [Nu.profile.canon zero] ∧
    Reactions.fromPool Nu.profile Reactions.Mobility.ordinal Reactions.nuCongruences [restrict openPair]
      2 0 .open openPair = [] ∧
    Reactions.fromPool Nu.profile Reactions.Mobility.ordinal Reactions.nuCongruences [restrict openPair]
      2 1 .exit openPair = [] := by decide +kernel

def openQuery := Reactions.query Nu.profile Reactions.Mobility.ordinal Reactions.nuCongruences ()
  (fun _ => [openPair]) 2 1

theorem three_verdicts :
    openQuery [.open] openPair zero = some true ∧
    openQuery [.open] openPair (amb b zero) = some false ∧
    openQuery [.exit] openPair zero = none := by decide +kernel

theorem prefix_is_a_boundary :
    Nu.profile.canon (dissolve a (restrict (amb x zero))) ≠
      Nu.profile.canon (restrict (dissolve a (amb x zero))) := by decide +kernel

theorem nesting_is_observable :
    Nu.profile.canon (amb a (amb b zero)) ≠ Nu.profile.canon (par [amb a zero,amb b zero]) := by decide +kernel

/-- Replication supplies a fresh pair of partners after every opening.
This class has a genuine self-reaction at every positive depth. -/
def replicated := par [replicate (dissolve a zero),replicate (amb a zero)]
def exposed := par [dissolve a zero,amb a zero,replicate (dissolve a zero),replicate (amb a zero)]
def loopClass := Nu.profile.canon replicated

theorem replicated_step :
    Reactions.Step (L := Full.ambientNuCalc) (reading := AmbientNuForms.reading)
      Reactions.Mobility.ordinal Reactions.nuCongruences loopClass .open loopClass := by
  have hit : loopClass ∈ Labels.fromPool Nu.profile [exposed] 2 namedOpen loopClass := by decide +kernel
  refine ⟨namedOpen, ⟨[],by simp,rfl⟩, ?_⟩
  have inDomain : Nu.profile.domain loopClass = true := by decide +kernel
  exact (Labels.sound Nu.profile (fun good => ⟨by simpa using (AmbientNuForms.typed_of_domain good).1.isWellScopedAt,
    (AmbientNuForms.typed_of_domain good).2⟩) rfl Labels.nu_agrees inDomain hit).2

theorem arbitrarily_many_openings (n : Nat) :
    Profile.Path (Reactions.Step (L := Full.ambientNuCalc) (reading := AmbientNuForms.reading)
      Reactions.Mobility.ordinal Reactions.nuCongruences) (List.replicate n .open) loopClass loopClass := by
  induction n with
  | zero => exact .nil _
  | succ _ ih => rw [List.replicate_succ]; exact .cons replicated_step ih

def sibling : Communicating.Observation := .context "hole" (.sibling "a" zero "b" zero) (by decide +kernel)
def beside : Communicating.Observation := .context "hole" (.par (amb b zero)) (by decide +kernel)
def nest : Communicating.Observation := .context "hole" (.grandparent "b" zero "a" zero) (by decide +kernel)

theorem locations_matter :
    (Communicating.profile.run [sibling] (enter b zero)).isEmpty = false ∧
    Communicating.profile.run [beside] (enter b zero) = [] ∧
    (Communicating.profile.run [nest] (leave b zero)).isEmpty = false := by decide +kernel

open AmbientCommControls (receiveName sendName receiveCap sendCap prefixed capIn)

def nameStart := par [receiveName (dissolve x zero), sendName a, amb a (amb b zero)]
def nameMiddle := par [dissolve a zero, amb a (amb b zero)]
def commSearch := Reactions.runWith Communicating.profile Reactions.MobileComm.ordinal Reactions.commCongruences
  (fun _ => [nameStart,nameMiddle]) 2 1

theorem ordered_communication :
    commSearch [.name,.move .open] nameStart = [Communicating.profile.canon (amb b zero)] ∧
      commSearch [.move .open,.name] nameStart = [] := by decide +kernel

def capStart := par [receiveCap (prefixed x zero),sendCap (capIn b)]

theorem typed_channels :
    Reactions.fromPool Communicating.profile Reactions.MobileComm.ordinal Reactions.commCongruences
      [capStart] 1 0 .capability capStart = [Communicating.profile.canon (enter b zero)] ∧
    Reactions.fromPool Communicating.profile Reactions.MobileComm.ordinal Reactions.commCongruences
      [capStart] 1 0 .name capStart = [] := by decide +kernel

end Mettapedia.GSLT.Compilation.AmbientQuotientSearch.Controls

end
