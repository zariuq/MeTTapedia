module

public import Mettapedia.GSLT.LanguageDef.CollectionRunSubstitution
public import Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec
public import Mettapedia.OSLF.MeTTaIL.PremiseScope

/-!
# Reading a sequence at an actual rule occurrence

At its use a remainder has its own argument list. First substitute those
arguments into the captured collection value, then read the result as a
sequence. The following comparisons use the existing executable scoped
instantiator and the underlying depth-based applier. They apply at a
premise endpoint as well as either side of a rewrite.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.CollectionRun

open Mettapedia.OSLF.MeTTaIL
open Syntax Match RuleBinding
open ReferenceStep (closedElements)
open ScopedRuleMatching (instantiateWith? instantiateArgsWith?)
open CaptureBindingSpec (captureSpine occurrenceAssignment_captureSpine substitute_shiftAssignment)
open Substitution (liftBVars liftBVarsList_eq_map)
open WellSorted

variable {l : LanguageDef.Source} {f : FreeTypeContext} {Γ ds ambient locals : List TypeExpr}
    {k : CollType} {s : TypeExpr}

theorem closedElements_iff {p : Pattern} {xs : List Pattern} :
    closedElements k p = some xs ↔ p = .collection k xs none := by
  cases p with
  | collection a ys tail =>
    cases tail with
    | none =>
      by_cases h : a = k
      · simp [closedElements, h]
      · simp [closedElements, h]
    | some => simp [closedElements]
  | _ => simp [closedElements]

theorem closedElements_eq (v : Value l f Γ k s) :
    closedElements k v.val = (unpack v).map raw := by
  obtain ⟨c, rfl⟩ := (classify l f Γ k s).symm.surjective v
  change closedElements k (write c).val = (unpack (write c)).map raw
  rw [unpack, read_write]
  cases c <;> simp [closedElements, write, pack]

/-- Every residual occurrence either supplies the typed members in order
or fails the shape test after substitution. -/
def atUse (args : Ports l f ds ambient locals) (body : Value l f (ds ++ ambient) k s) :
    Option (Run l f (locals ++ ambient) s) :=
  unpack ((plug args).act body)

theorem atUse_pack (args : Ports l f ds ambient locals) (xs : Run l f (ds ++ ambient) s) :
    atUse args (pack k xs) = some (xs.map (plug args).act) :=
  (plug args).unpack_act_of_some (unpack_pack k xs)

theorem atUse_exact (args : Ports l f ds ambient locals) (body : Value l f (ds ++ ambient) k s) :
    (instantiateValue? ⟨ds, ambient.length, body.val⟩ ambient.length locals.length
      (supplied args).raw).bind (closedElements k) = (atUse args body).map raw := by
  rw [plug_exact]
  exact closedElements_eq _

theorem instantiate_collection (operation : Pattern → Pattern → Pattern)
    (r : RewriteRule) (spec : RuleBindingSpec) (site : RulePatternSite) (path : List ℕ)
    (a : ScopedRuleMatching.Assignment) (xs : List Pattern) (x : String)
    (args : Ports l f ds ambient locals) (body : Value l f (ds ++ ambient) k s)
    (found : ScopedRuleMatching.lookup a x = some ⟨ds, ambient.length, body.val⟩)
    (address : arguments? r spec x site (path ++ [xs.length]) = some (supplied args).raw) :
    instantiateWith? operation r spec ambient.length site path locals.length a
      (.collection k xs (some x)) =
    (do
      let front ← instantiateArgsWith? operation r spec ambient.length site path locals.length a 0 xs
      let tail ← atUse args body
      pure (.collection k (front ++ raw tail) none)) := by
  rw [instantiateWith?]
  cases h : instantiateArgsWith? operation r spec ambient.length site path locals.length a 0 xs with
  | none => rfl
  | some front =>
    simp only [Option.bind_eq_bind, Option.bind_some, found, address, plug_exact]
    have readout := closedElements_eq ((plug args).act body)
    unfold atUse
    generalize ((plug args).act body) = value at *
    cases tail : unpack value with
    | none =>
      rw [tail, Option.map_none] at readout
      cases eq : value.val <;> simp [eq, closedElements] at readout ⊢
      split at readout <;> simp_all
    | some ys =>
      rw [unpack_iff.mp tail]
      simp

/-- Turn the older pair of an element list and a possible unresolved
name into an actual partial result. -/
def resolved (r : List Pattern × Option String) : Option (List Pattern) :=
  if r.2.isNone then some r.1 else none

/-- The depth-based applier succeeds exactly on the concrete branch.
The shift is decided by the original occurrence, wherever it was found. -/
theorem raw_splice (sites : Pattern) (b : Bindings) (name key : String)
    (depth capture : ℕ) (v : Value l f Γ k s)
    (bound : b.find? (fun row => row.1 == name) = some (key, v.val))
    (origin : captureDepth name 0 sites = some capture) :
    resolved (restSplice sites b depth k (some name)) =
      (unpack v).map (fun xs => (raw xs).map (liftBVars 0 (depth - capture))) := by
  obtain ⟨c, rfl⟩ := (classify l f Γ k s).symm.surjective v
  change b.find? _ = some (key, (write c).val) at bound
  change _ = (unpack (write c)).map _
  rw [unpack, read_write, restSplice, bound]
  cases c <;> simp [write, pack, origin, resolved]

theorem capture_act (args : Ports l f ds ambient locals) (v : OpenPattern l f (ds ++ ambient) s)
    (fits : ds.length ≤ locals.length)
    (spine : (supplied args).raw = captureSpine ds.length locals.length) :
    ((plug args).act v).val = liftBVars 0 (locals.length - ds.length) v.val := by
  change Mettapedia.OSLF.MeTTaIL.ContextSubstitution.substitute
    (occurrenceAssignment ds.length locals.length (supplied args).raw) v.val = _
  rw [spine, occurrenceAssignment_captureSpine fits, substitute_shiftAssignment]

/-- Under ordinary inward weakening, the two readings agree, including
the refusal of unresolved whole collection variables. -/
theorem splice_capture (sites : Pattern) (b : Bindings) (name key : String)
    (args : Ports l f ds ambient locals) (v : Value l f (ds ++ ambient) k s)
    (found : b.find? (fun row => row.1 == name) = some (key, v.val))
    (origin : captureDepth name 0 sites = some ds.length)
    (fits : ds.length ≤ locals.length)
    (spine : (supplied args).raw = captureSpine ds.length locals.length) :
    resolved (restSplice sites b locals.length k (some name)) = (atUse args v).map raw := by
  rw [raw_splice sites b name key _ _ v found origin, atUse, ← closedElements_eq, capture_act args v fits spine]
  obtain ⟨c, rfl⟩ := (classify l f (ds ++ ambient) k s).symm.surjective v
  change (unpack (write c)).map _ = closedElements k (liftBVars _ _ (write c).val)
  rw [unpack, read_write]
  cases c <;> simp [write, pack, liftBVars, liftBVarsList_eq_map, closedElements]

end Mettapedia.GSLT.LanguageDef.CollectionRun
