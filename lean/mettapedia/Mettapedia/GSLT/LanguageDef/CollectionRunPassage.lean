module

public import Mettapedia.GSLT.LanguageDef.CollectionRunExecution
public import Mettapedia.OSLF.MeTTaIL.PassageCollections

/-!
# Collection runs between two declared occurrences

The stored value can come from the matched side or a reply. Its binding
occurrence selects distinct local variables. At the use any sorted terms
may fill the same dependencies. Inverting the first occurrence and
applying the second transports both individual values and whole runs.

For a concrete run, a different implementation that only moves by depth
can be compared on the exact positions actually read. These tests are
necessary and sufficient before equations. They apply also to movements
out of binders and to permutations on an unchanged telescope.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.CollectionRun

open Mettapedia.OSLF.MeTTaIL
open Syntax Match RuleBinding ReferenceStep OccurrenceDependencies
open WellSorted
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVarsList_eq_map)

variable {l : LanguageDef.Source} {f : FreeTypeContext}
    {ds ambient origin use : List TypeExpr} {s : TypeExpr} {k : CollType}
    (a : Ports l f ds ambient origin) (b : Ports l f ds ambient use)

/-- Only the binding site has to admit recovery. -/
def Invertible : Prop :=
  (variableSpine? origin.length (supplied a).raw).isSome

def passage : Passage :=
  .apply ds origin.length (supplied a).raw use.length (supplied b).raw
    (extraScope use.length (supplied b).raw)

theorem Invertible.spine (h : Invertible a) :
    ∃ is, variableSpine? origin.length (supplied a).raw = some is ∧ is.length = ds.length := by
  obtain ⟨is, eq⟩ := Option.isSome_iff_exists.mp h
  have length := congrArg List.length (variableSpine?_arguments eq).1
  exact ⟨is,eq,by simpa [TypedOccurrenceArguments.raw] using length.symm⟩

theorem ready_passage (h : Invertible a) : ready (passage a b) := by
  obtain ⟨is,spine,arity⟩ := h.spine a
  have width : (supplied b).raw.length = ds.length := by simp [TypedOccurrenceArguments.raw]
  rw [ready_iff]
  refine ⟨.applying origin.length use.length is (supplied b).raw (extraScope use.length (supplied b).raw), ?_, ?_⟩
  · simp [passage, analyse, spine, arity, width]
  · simp [Analysis.applying, Analysis.minimum]

/-- This uses the actual minimal ambient context selected by Passage.act.
The assignment need not read all the ambient names. -/
theorem act_from_binding (h : Invertible a) (v : OpenPattern l f (ds ++ ambient) s) :
    (passage a b).act ((plug a).act v).val = some ((plug b).act v).val := by
  obtain ⟨is,spine,arity⟩ := h.spine a
  let input := ((plug a).act v).val
  let outer := extraScope use.length (supplied b).raw
  let needed := max outer (input.looseBVarRange - origin.length)
  have body : v.val.isWellScopedAt (ds.length + ambient.length) = true := by
    simpa only [ScopeSafeAt, List.length_append] using v.property.2.2.2
  have atOrigin : recoverValue? ds ambient.length origin.length (supplied a).raw input =
      some ⟨ds, ambient.length, v.val⟩ := recoverValue?_substitute spine arity body
  have fits : input.isWellScopedAt (origin.length + needed) = true :=
    (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by unfold needed; omega)
  have read := recoverValue?_strengthen atOrigin fits
  have bodyFits : v.val.isWellScopedAt (ds.length + needed) = true :=
    (recoverValue?_instance read).2.1
  have good : ∀ t ∈ (supplied b).raw, t.isWellScopedAt (use.length + needed) = true :=
    (Analysis.extraScope_le _ _ _).mp (le_max_left _ _)
  have width : (supplied b).raw.length = ds.length := by simp [TypedOccurrenceArguments.raw]
  rw [passage, Passage.act, read]
  exact instantiate_exact bodyFits width good

theorem members_from_binding (h : Invertible a) (xs : Run l f (ds ++ ambient) s) :
    (raw (xs.map (plug a).act)).mapM (passage a b).act =
      some (raw (xs.map (plug b).act)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (((plug a).act x).val :: raw (xs.map (plug a).act)).mapM _ = _
    rw [List.mapM_cons, act_from_binding a b h, Option.bind_eq_bind, Option.bind_some, ih]
    rfl

theorem receive {frame : Frame} {bs : Bindings} {name key : String} {port : ℕ} {path : List ℕ}
    (h : Invertible a) (xs : Run l f (ds ++ ambient) s)
    (found : bs.find? (fun row => row.1 == name) =
      some (key, ((plug a).act (pack k xs)).val))
    (route : frame.sending bs port name path use.length = passage a b) :
    frame.rest port bs k path use.length (some name) =
      some (raw (xs.map (plug b).act), none) := by
  rw [Substitution.act_pack] at found
  rw [Frame.rest, found, route]
  simp [pack, restContribution, members_from_binding a b h]

theorem produce {frame : Frame} {bs : Bindings} {name : String} {path : List ℕ}
    (h : Invertible a) (v : Value l f (ds ++ ambient) k s)
    (found : bs.lookup name = some ((plug a).act v).val)
    (route : produced frame bs name path use.length = passage a b) :
    frame.finishRest bs path use.length k (some name) = (atUse b v).map raw := by
  rw [Frame.finishRest, Frame.conclusion, found]
  simp only [Option.bind_eq_bind, Option.bind_some]
  unfold produced at route
  rw [route, act_from_binding a b h, atUse, ← closedElements_eq]
  rfl

/-- The legacy raw convention truncates an outward difference to zero. -/
def rawConflict (body : Pattern) : Option ℕ :=
  conflict body (raised (use.length - origin.length) (plug a).assignment) (plug b).assignment

theorem raw_exact {bs : Bindings} {sites : Pattern} {name key : String}
    (xs : Run l f (ds ++ ambient) s)
    (found : bs.find? (fun row => row.1 == name) =
      some (key, ((plug a).act (pack k xs)).val))
    (site : captureDepth name 0 sites = some origin.length) :
    resolved (restSplice sites bs use.length k (some name)) = (atUse b (pack k xs)).map raw ↔
      rawConflict a b (pack k xs).val = none := by
  rw [raw_splice _ _ _ _ _ _ _ found site, atUse_pack, Substitution.act_pack, unpack_pack,
    rawConflict, conflict_none, substitute_raised]
  change _ ↔ liftBVars 0 (use.length - origin.length) ((plug a).act (pack k xs)).val =
    ((plug b).act (pack k xs)).val
  rw [Substitution.act_pack, Substitution.act_pack]
  simp [pack, liftBVars, liftBVarsList_eq_map]

theorem moved_exact {bs : Bindings} {sites : Pattern} {name key : String}
    (xs : Run l f (ds ++ ambient) s)
    (found : bs.find? (fun row => row.1 == name) =
      some (key, ((plug a).act (pack k xs)).val))
    (site : captureDepth name 0 sites = some origin.length) :
    (restSpliceMoved? sites bs use.length k (some name)).bind resolved =
      (atUse b (pack k xs)).map raw ↔
      moveConflict origin.length use.length (pack k xs).val (plug a).assignment (plug b).assignment = none := by
  rw [← move_iff, atUse_pack]
  change _ ↔ moveBVars origin.length use.length ((plug a).act (pack k xs)).val =
    some ((plug b).act (pack k xs)).val
  rw [Substitution.act_pack] at found
  rw [Substitution.act_pack, Substitution.act_pack, restSpliceMoved?, found]
  simp only [pack, beq_self_eq_true, ↓reduceIte, site, move_collection, Option.map_some]
  cases (raw (xs.map (plug a).act)).mapM (moveBVars origin.length use.length) <;> simp [resolved]

end Mettapedia.GSLT.LanguageDef.CollectionRun
