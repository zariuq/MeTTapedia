module

public import Mettapedia.GSLT.Parsing.ScopedGrammarState
public import Mettapedia.Languages.Lean.ParserAdapter4331
-- The correspondence proofs unfold the pinned implementation's scoped-extension update functions, whose bodies only the full upstream module provides.
import all Lean.ScopedEnvExtension

/-!
# Scoped-parser state correspondence for Lean 4.36

The portable frame operations are compared with the pinned implementation's
actual local and global update functions. Context is retained as an opaque
parameter in the frame theorem, so parser callbacks and active-name sets are
not replaced by hashes. Environment loading and command elaboration remain
separate executable boundaries.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ParserScope4331

open _root_.Lean
open Mettapedia.GSLT.Parsing.ScopedGrammarState

def exportFrame {Value : Type} (frame : Lean.ScopedEnvExtension.State Value) : Frame NameSet Value :=
  ⟨frame.state, frame.activeScopes, frame.delimitsLocal⟩

/-- Scope accounting accompanies the portable parser frame in a lossless export. -/
structure ScopeTracking where
  changed : Bool := false
  declarations : Array Name := #[]

def frameTracking {Value : Type} (frame : Lean.ScopedEnvExtension.State Value) : ScopeTracking :=
  ⟨frame.scopeChanged, frame.scopeChangedDecls⟩

def importFrame {Value : Type} (frame : Frame NameSet Value)
    (tracking : ScopeTracking := {}) : Lean.ScopedEnvExtension.State Value :=
  { state := frame.value
    activeScopes := frame.context
    delimitsLocal := frame.delimitsLocal
    scopeChanged := tracking.changed
    scopeChangedDecls := tracking.declarations }

theorem import_export_frame {Value : Type} (frame : Lean.ScopedEnvExtension.State Value) :
    importFrame (exportFrame frame) (frameTracking frame) = frame := rfl

theorem export_import_frame {Value : Type} (frame : Frame NameSet Value)
    (tracking : ScopeTracking := {}) :
    exportFrame (importFrame frame tracking) = frame := rfl

theorem local_update_agrees {Stored Entry Value : Type}
    (extension : Lean.ScopedEnvExtension Stored Entry Value)
    (frames : List (Lean.ScopedEnvExtension.State Value)) (entry : Entry) :
    (Lean.stateStackModify extension frames entry).map exportFrame =
      Frames.localUpdate extension.descr.addEntry entry (frames.map exportFrame) := by
  induction frames with
  | nil => rfl
  | cons top rest ih =>
      cases tracking : extension.descr.tracksScopes <;> cases boundary : top.delimitsLocal <;>
        simp [Lean.stateStackModify, Lean.ScopedEnvExtension.Descr.noteScopeChange,
          Frames.localUpdate, exportFrame, tracking, boundary, ih]

theorem global_update_agrees {Stored Entry Value : Type}
    (description : Lean.ScopedEnvExtension.Descr Stored Entry Value)
    (state : Lean.ScopedEnvExtension.StateStack Stored Entry Value) (entry : Entry) :
    (Lean.ScopedEnvExtension.addEntryFn description state (.global entry)).stateStack.map exportFrame =
      Frames.globalUpdate description.addEntry entry (state.stateStack.map exportFrame) := by
  cases state
  simp [Lean.ScopedEnvExtension.addEntryFn, Frames.globalUpdate, List.map_map, exportFrame]

theorem scoped_update_agrees {Stored Entry Value : Type}
    (description : Lean.ScopedEnvExtension.Descr Stored Entry Value)
    (state : Lean.ScopedEnvExtension.StateStack Stored Entry Value) (scopeName : Name) (entry : Entry) :
    (Lean.ScopedEnvExtension.addEntryFn description state (.scoped scopeName entry)).stateStack.map exportFrame =
      (state.stateStack.map exportFrame).map (fun frame =>
        if frame.context.contains scopeName then { frame with value := description.addEntry frame.value entry }
        else frame) := by
  cases state with
  | mk frames registry published =>
      simp only [Lean.ScopedEnvExtension.addEntryFn, List.map_map]
      apply List.map_congr_left
      intro frame member
      cases tracking : description.tracksScopes <;> cases active : frame.activeScopes.contains scopeName <;>
        simp [Lean.ScopedEnvExtension.Descr.noteScopeChange, exportFrame, tracking, active]

private def untrackedControl : Lean.ScopedEnvExtension.State Unit :=
  { state := () }

private def trackedControl : Lean.ScopedEnvExtension.State Unit :=
  { state := (), scopeChanged := true, scopeChangedDecls := #[Name.mkSimple "scopeProbe"] }

example : importFrame (exportFrame trackedControl) (frameTracking trackedControl) =
    trackedControl := rfl

example : exportFrame trackedControl = exportFrame untrackedControl := rfl

example : trackedControl ≠ untrackedControl := by
  intro equal
  cases congrArg Lean.ScopedEnvExtension.State.scopeChanged equal

end Mettapedia.Languages.Lean.ParserScope4331
