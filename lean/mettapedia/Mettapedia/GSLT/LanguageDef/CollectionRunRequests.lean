module

public import Mettapedia.GSLT.LanguageDef.CollectionRunPassage

/-!
# Resolving collection parameters in requests

A parameter can be captured as a whole value before it is used as a
remainder. It can still be a bound variable at the capture site. The
request must use the value at the destination before deciding whether
it denotes a concrete sequence. A pending schematic tail is never a
successful reading of zero elements.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.CollectionRun

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep OccurrenceDependencies

@[simp] theorem resolved_asRemainder (x : String) (xs : Option (List Pattern)) :
    resolved (asRemainder x xs) = xs := by cases xs <;> rfl

/-- On every available passage the executable shape test is exact.
For a bag, vector or set already stored as a concrete collection it
is permissible to send its members independently. -/
theorem contribution_exact (op : Passage) (ok : ready op) (k : CollType) (name : String) (t : Pattern) :
    (restContribution k name op.act t).bind resolved = (op.act t).bind (closedElements k) := by
  have whole := (distributed_iff op).mp ok
  obtain ⟨a, read, zero⟩ := (ready_iff op).mp ok
  have acts : op.act = a.action.act := by
    funext p
    rw [← analyse_exact, read]
    simp [run, Analysis.act, zero]
  cases t with
  | bvar i => simp [restContribution]
  | collection kind xs tail =>
    rw [whole]
    cases tail <;> cases moved : xs.mapM op.act <;>
      simp [restContribution, moved, resolved, closedElements]
    split <;> rfl
  | _ =>
    rw [acts]
    simp only [restContribution, PartialAssignment.act]
    split <;> rfl

/-- A request projected to object values delegates to exactly the
same whole-value transport as a supplied ordinary argument. -/
theorem request_exact (frame : Frame) (port : ℕ) (bs : Bindings) (k : CollType) (name : String)
    (path : List ℕ) (d : ℕ) (ok : ready (frame.sending bs port name path d)) :
    (frame.rest port bs k path d (some name)).bind resolved =
      ((bs.lookup name).bind (frame.sending bs port name path d).act).bind (closedElements k) := by
  rw [Frame.rest, Bindings.lookup]
  cases bs.find? (·.1 == name) with
  | none => rfl
  | some p =>
    obtain ⟨_,v⟩ := p
    exact contribution_exact _ ok _ _ v

/-- The two sites can lie at different depths and have different
written argument lists. Their agreement is decidable on all terms. -/
theorem request_finish {f : Frame} {bs : Bindings} {name : String} {port : ℕ}
    {path other : List ℕ} {d e : ℕ} (kind : CollType)
    (ok : ready (f.sending bs port name path d))
    (same : difference (f.sending bs port name path d) (produced f bs name other e) = none) :
    (f.rest port bs kind path d (some name)).bind resolved =
      f.finishRest bs other e kind (some name) := by
  rw [request_exact _ _ _ _ _ _ _ ok, (difference_none _ _).mp same, Frame.finishRest, Frame.conclusion]
  rfl

open WellSorted

variable {l : LanguageDef.Source} {f : FreeTypeContext} {ds ambient origin use : List TypeExpr}
    {s : TypeExpr} {k : CollType} (a : Ports l f ds ambient origin) (b : Ports l f ds ambient use)

/-- The binding and use come from the actual rule and premise port.
The source value is allowed to be a variable at collection type. -/
theorem receive_value {frame : Frame} {bs : Bindings} {name : String} {port : ℕ} {path : List ℕ}
    (h : Invertible a) (v : Value l f (ds ++ ambient) k s)
    (found : bs.lookup name = some ((plug a).act v).val)
    (route : frame.sending bs port name path use.length = passage a b) :
    (frame.rest port bs k path use.length (some name)).bind resolved =
      (atUse b v).map raw := by
  have ok := ready_passage a b h
  rw [request_exact _ _ _ _ _ _ _ (route.symm ▸ ok), route, found, Option.bind_some,
    act_from_binding a b h, Option.bind_some, closedElements_eq]
  rfl

end Mettapedia.GSLT.LanguageDef.CollectionRun
