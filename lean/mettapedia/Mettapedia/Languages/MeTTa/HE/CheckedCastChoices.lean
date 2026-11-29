import Mettapedia.Languages.MeTTa.HE.CheckedCastBatch
import Mettapedia.Languages.MeTTa.HE.CheckedTypeChoices
import Mettapedia.Algorithms.ExhaustiveSearch

/-!
# Complete cast results over an exhaustive type query

Raw selection and contextual renewal are distinct source reads. Yet each
observable batch has a witness using one family: a changed binding records
the renewal's own first successful comparison, while unchanged bindings
retain the source frame. Thus it is enough to check every complete family
once. This does not identify source derivations or their read provenance.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.CheckedCastChoices

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed Spec.Type
open Spec.Type.RuntimeRefinement (renameTypeVars)
open CheckedCastBatch (unchanged_binding_result_exact)
open Mettapedia.Algorithms.ExhaustiveSearch (Cover)

def onlyFamily (lookup : TypeLookupRel) (chosen : List Atom) : TypeLookupRel :=
  fun binds subject expected family => lookup binds subject expected family ∧ family = chosen

abbrev Batch (space : Space) (p : Policy) (lookup : TypeLookupRel)
    (before : Frame) (original : Entry.Value) (expected : Atom) (values : List Result) : Prop :=
  ∃ raw, TypeCastBatchRel space original.erase expected before.bindings raw
      (lookup := lookup) (matching := p.matching.Rel) ∧
    List.Forall₂ (CastResultRel p lookup before original expected) raw values

theorem Batch.change_lookup {space : Space} {p : Policy} {origin target : TypeLookupRel}
    {before : Frame} {original : Entry.Value} {expected : Atom} {values : List Result}
    (source : Batch space p origin before original expected values)
    (admitted : ∀ bindings subject demand types, origin bindings subject demand types →
      target bindings subject demand types) :
    Batch space p target before original expected values := by
  obtain ⟨raw, batch, emitted⟩ := source
  exact ⟨raw, batch.change_lookup (admitted _ _ _),
    emitted.imp (fun _ _ item => item.change_lookup admitted)⟩

theorem Batch.rename (names : Equiv.Perm String) {space : Space} {p : Policy} {lookup : TypeLookupRel}
    {before : Frame} {original : Entry.Value} {expected : Atom} {values : List Result}
    (source : Batch space p lookup before original expected values) :
    Batch (Renaming.space names space) p (renameTypeLookup names lookup)
      (before.rename names) (original.rename names) (renameTypeVars names expected)
      (values.map (Result.rename names)) := by
  obtain ⟨raw, batch, emitted⟩ := source
  refine ⟨Renaming.results names raw, ?_, ?_⟩
  · simpa only [Frame.rename_bindings, Entry.Value.rename_erase] using batch.rename names
  · rw [Renaming.results, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact emitted.imp (fun _ _ item => item.rename names)

private theorem retain_frame_after_cast {p : Policy} {source target : TypeLookupRel} {before : Frame}
    {original : Entry.Value} {expected : Atom} {raw : ResultPair} {result : Result}
    (same : raw.2 = before.bindings) (done : CastResultRel p source before original expected raw result) :
    CastResultRel p target before original expected raw result := by
  refine ⟨done.readout, ?_, done.payload⟩
  rw [unchanged_binding_result_exact same done]
  exact .same _

private theorem retain_batch_after_cast {p : Policy} {source target : TypeLookupRel} {before : Frame}
    {original : Entry.Value} {expected : Atom} {raw : ResultSet} {values : List Result}
    (done : List.Forall₂ (CastResultRel p source before original expected) raw values) :
    (∀ row ∈ raw, row.2 = before.bindings) →
    List.Forall₂ (CastResultRel p target before original expected) raw values := by
  induction done with
  | nil => exact fun _ => .nil
  | cons first _ ih =>
    intro keeps
    exact .cons (retain_frame_after_cast (keeps _ List.mem_cons_self) first)
      (ih (fun _ member => keeps _ (List.mem_cons_of_mem _ member)))

private theorem renewal_witness {p : Policy} {lookup : TypeLookupRel} {before after : Frame}
    {original expected : Atom} (space : Space) (different : after.bindings ≠ before.bindings)
    (renewed : Frame.CastRenewRel p lookup original expected before after) :
    ∃ family, lookup before.bindings original expected family ∧
      TypeCastBatchRel space original expected before.bindings [(original, after.bindings)]
        (lookup := onlyFamily lookup family) (matching := p.matching.Rel) ∧
      Frame.CastRenewRel p (onlyFamily lookup family) original expected before after := by
  cases renewed with
  | same => exact (different rfl).elim
  | matched read positions skipped accepted unified =>
    exact ⟨_, read, .success ⟨read, rfl⟩ positions skipped accepted,
      .matched ⟨read, rfl⟩ positions skipped accepted unified⟩

/-- Both read choices may differ. The observable batch has a one-family
witness with the same raw list and the same contextual results. -/
theorem batch_witness {space : Space} {p : Policy} {lookup : TypeLookupRel}
    {before : Frame} {original : Entry.Value} {expected : Atom} {raw : ResultSet} {values : List Result}
    (batch : TypeCastBatchRel space original.erase expected before.bindings raw
      (lookup := lookup) (matching := p.matching.Rel))
    (delivered : List.Forall₂ (CastResultRel p lookup before original expected) raw values) :
    ∃ family, lookup before.bindings original.erase expected family ∧
      TypeCastBatchRel space original.erase expected before.bindings raw
        (lookup := onlyFamily lookup family) (matching := p.matching.Rel) ∧
      List.Forall₂ (CastResultRel p (onlyFamily lookup family) before original expected) raw values := by
  cases batch with
  | @failure _ _ types read denied =>
    refine ⟨types, read, .failure ⟨read, rfl⟩ denied, retain_batch_after_cast delivered ?_⟩
    intro row present
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp present
    rfl
  | @success _ _ types earlier later actual output read order skipped matched =>
    by_cases same : output = before.bindings
    · exact ⟨types, read, .success ⟨read, rfl⟩ order skipped matched,
        retain_batch_after_cast delivered (by
          intro row present
          obtain rfl := List.mem_singleton.mp present
          exact same)⟩
    · cases values with
      | nil => cases delivered
      | cons first rest =>
        cases delivered with
        | cons item tail =>
          cases tail
          have outputEq : first.2.bindings = output := (congrArg Prod.snd item.readout).symm
          obtain ⟨family, readAgain, rebased, renewal⟩ :=
            renewal_witness space (fun equal => same (outputEq.symm.trans equal)) item.renewed
          rw [outputEq] at rebased
          exact ⟨family, readAgain, rebased, .cons ⟨item.readout, renewal, item.payload⟩ .nil⟩

theorem batch_iff {space : Space} {p : Policy} {lookup : TypeLookupRel}
    {before : Frame} {original : Entry.Value} {expected : Atom} {values : List Result} :
    Batch space p lookup before original expected values ↔
      ∃ family, lookup before.bindings original.erase expected family ∧
        Batch space p (onlyFamily lookup family) before original expected values := by
  constructor
  · rintro ⟨raw, selected, delivered⟩
    obtain ⟨family, queried, batch, outputs⟩ := batch_witness selected delivered
    exact ⟨family, queried, raw, batch, outputs⟩
  · rintro ⟨_, _, actual⟩
    exact actual.change_lookup (fun _ _ _ _ legal => legal.1)

def checkSingleFamily (p : Policy) (space : Space) (lookup : TypeLookupRel) (before : Frame)
    (original : Entry.Value) (expected : Atom) (allowance : Nat) (family : List Atom)
    (queried : lookup before.bindings original.erase expected family) :
    Option (Cover (Batch space p (onlyFamily lookup family) before original expected)) := do
  let choice ← CheckedCastBatch.scan expected before family
  match fired : CheckedCastBatch.finish p space (onlyFamily lookup family) before original expected allowance family
    ⟨queried, rfl⟩ choice with
  | none => none
  | some checked =>
    some (Cover.singleton checked.values ⟨checked.raw, checked.selected, checked.delivered⟩
      (fun _ legal => by
        obtain ⟨raw, selected, delivered⟩ := legal
        have one := CheckedCastBatch.finish_preserves_raw p space _ before original expected allowance family
          ⟨queried, rfl⟩ choice fired
        have same : raw = checked.raw := (choice.raw_exact (fun _ atFamily => atFamily.2) selected).trans one.symm
        rw [same] at delivered
        exact CheckedCastBatch.emitted_unique (fun _ _ first second => first.2.trans second.2.symm)
          delivered checked.delivered))

private abbrev Denied (p : Policy) (before : Frame) (expected : Atom) (types : List Atom) : Prop :=
  ∀ actual ∈ types, ∀ record, ¬p.matching.Rel expected actual before.bindings record

private inductive Scan (p : Policy) (before : Frame) (expected : Atom) : List Atom → Type where
  | failed {types : List Atom} (denied : Denied p before expected types) : Scan p before expected types
  | selected (earlier : List Atom) (actual : Atom) (later : List Atom)
      (skipped : Denied p before expected earlier)
      (compared : CheckedTypeChoices.Comparison p.matching before.bindings expected actual)
      (nonempty : compared.permitted.values ≠ []) : Scan p before expected (earlier ++ actual :: later)

private theorem skip_cons {p : Policy} {before : Frame} {expected actual : Atom} {tail : List Atom}
    (here : ∀ out, ¬p.matching.Rel expected actual before.bindings out) (later : Denied p before expected tail) :
    Denied p before expected (actual :: tail) := by
  intro tested follows
  rcases List.mem_cons.mp follows with rfl | remaining
  · exact here
  · exact later _ remaining

private def Scan.prepend {p : Policy} {before : Frame} {expected actual : Atom} {tail : List Atom}
    (here : ∀ out, ¬p.matching.Rel expected actual before.bindings out) :
    Scan p before expected tail → Scan p before expected (actual :: tail)
  | .failed denied => .failed (skip_cons here denied)
  | .selected earlier now later denied compared nonempty =>
      .selected (actual :: earlier) now later (skip_cons here denied) compared nonempty

private def scan (p : Policy) (before : Frame) (expected : Atom) (allowance : Nat) :
    (types : List Atom) → Option (Scan p before expected types)
  | [] => some (.failed (by intro _ present; cases present))
  | actual :: later => do
    let compared ← CheckedTypeChoices.compare p.matching before expected actual allowance allowance
    if empty : compared.permitted.values = [] then
      let denied : ∀ out, ¬p.matching.Rel expected actual before.bindings out := fun out linked => by
        have found := (compared.permitted.exact out).mpr linked
        rw [empty] at found
        cases found
      return (← scan p before expected allowance later).prepend denied
    else return .selected [] actual later (by intro _ present; cases present) compared empty

private theorem first_has_type {first : Atom} {earlier later family : List Atom}
    (order : family = earlier ++ first :: later) : first ∈ family := by
  rw [order]
  exact List.mem_append_right _ List.mem_cons_self

private def failureValues (before : Frame) (original : Entry.Value) (expected : Atom) (family : List Atom) : List Result :=
  family.map (fun actual => castResult original (mkError original.erase (.badType expected actual)) before)

private def failedFamily (p : Policy) (space : Space) (lookup : TypeLookupRel) (before : Frame)
    (original : Entry.Value) (expected : Atom) (family : List Atom)
    (queried : lookup before.bindings original.erase expected family) (denied : Denied p before expected family) :
    Cover (Batch space p (onlyFamily lookup family) before original expected) := by
  let diagnostic := fun actual => mkError original.erase (.badType expected actual)
  let raw := family.map (fun actual => (diagnostic actual, before.bindings))
  let values := failureValues before original expected family
  have batch : TypeCastBatchRel space original.erase expected before.bindings raw
      (lookup := onlyFamily lookup family) (matching := p.matching.Rel) := .failure ⟨queried, rfl⟩ denied
  have emitted : List.Forall₂ (CastResultRel p (onlyFamily lookup family) before original expected) raw values := by
    have diagnostics (types : List Atom) :
        List.Forall₂ (CastResultRel p (onlyFamily lookup family) before original expected)
          (types.map fun actual => (diagnostic actual, before.bindings))
          (types.map fun actual => castResult original (diagnostic actual) before) := by
      induction types with
      | nil => exact .nil
      | cons actual rest ih => exact .cons ⟨(raw_castResult ..).symm, .same _, rfl⟩ ih
    exact diagnostics family
  refine Cover.singleton values ⟨raw, batch, emitted⟩ (fun _ ⟨_, selected, delivered⟩ => ?_)
  cases selected with
  | success query split _ hit =>
    exact (denied _ (first_has_type (query.2.symm.trans split)) _ hit).elim
  | failure query _ =>
    rw [query.2] at delivered
    exact CheckedCastBatch.emitted_unique (fun _ _ first second => first.2.trans second.2.symm) delivered emitted

private theorem selectedDelivery {p : Policy} {lookup : TypeLookupRel} {before after : Frame}
    {original : Entry.Value} {expected actual : Atom} {earlier later : List Atom}
    (queried : lookup before.bindings original.erase expected (earlier ++ actual :: later))
    (denied : Denied p before expected earlier)
    (renewed : Frame.TypeRenewRel p expected actual before after) :
    List.Forall₂ (CastResultRel p lookup before original expected)
      [(original.erase, after.bindings)] [castResult original original.erase after] := by
  have transported : Frame.CastRenewRel p lookup original.erase expected before after := by
    cases renewed with
    | unchanged _ => exact .same _
    | unified allowed retained => exact .matched queried rfl denied allowed retained
  exact .cons ⟨(raw_castResult ..).symm, transported, rfl⟩ .nil

private def successfulFamily (p : Policy) (space : Space) (lookup : TypeLookupRel) (before : Frame)
    (original : Entry.Value) (expected : Atom) (allowance : Nat) (earlier : List Atom) (actual : Atom) (later : List Atom)
    (queried : lookup before.bindings original.erase expected (earlier ++ actual :: later))
    (denied : Denied p before expected earlier)
    (compared : CheckedTypeChoices.Comparison p.matching before.bindings expected actual)
    (nonempty : compared.permitted.values ≠ []) :
    Option (Cover (Batch space p (onlyFamily lookup (earlier ++ actual :: later)) before original expected)) := do
  let possible ← CheckedTypeChoices.renewedChoices p before expected actual allowance compared
  return (possible.map (fun frame => [castResult original original.erase frame])).transport (fun _ => by
    have headRead : onlyFamily lookup (earlier ++ actual :: later) before.bindings original.erase expected
        (earlier ++ actual :: later) := ⟨queried, rfl⟩
    constructor
    · rintro ⟨frame, renewed, rfl⟩
      have matched := CheckedTypeComparison.policy_match renewed.source frame.certified.satisfiable p.matching
      exact ⟨_, .success headRead rfl denied matched, selectedDelivery headRead denied renewed⟩
    · rintro ⟨_, cast, emitted⟩
      obtain ⟨first, present⟩ := List.exists_mem_of_ne_nil _ nonempty
      have licensed := (compared.permitted.exact first).mp present
      cases cast with
      | failure read no =>
        exact (no actual (first_has_type read.2) first licensed).elim
      | @success _ _ types earlier' later' actual' output read order rejected matched =>
        have actualEq := CheckedCastBatch.first_applicable
          (fun t => ∃ r, p.matching.Rel expected t before.bindings r) actual actual' earlier earlier' later later'
          (read.2.symm.trans order) (fun t listed ⟨r, permitted⟩ => denied t listed r permitted)
          (fun t listed ⟨r, permitted⟩ => rejected t listed r permitted) ⟨first, licensed⟩ ⟨output, matched⟩
        have model : CheckedTypeChoices.Model output := by
          cases emitted with
          | cons returned _ => exact returned.model
        obtain ⟨frame, rawRecord, renewed⟩ := Frame.TypeRenewRel.of_modelled_match before (actualEq.symm ▸ matched) model
        have made := selectedDelivery headRead denied renewed
        rw [rawRecord] at made
        exact ⟨frame, renewed, CheckedCastBatch.emitted_unique (fun _ _ a b => a.2.trans b.2.symm) made emitted⟩)

/-- Visit the ordered family up to its first permitted comparison. The
fast singleton proof is an instance; the general scan retains all possible
reached presentations of that first comparison. -/
def checkFamily (p : Policy) (space : Space) (lookup : TypeLookupRel) (before : Frame)
    (original : Entry.Value) (expected : Atom) (allowance : Nat) (family : List Atom)
    (queried : lookup before.bindings original.erase expected family) :
    Option (Cover (Batch space p (onlyFamily lookup family) before original expected)) :=
  match checkSingleFamily p space lookup before original expected allowance family queried with
  | some result => some result
  | none =>
    match scan p before expected allowance family with
    | none => none
    | some (.failed denied) => some (failedFamily p space lookup before original expected family queried denied)
    | some (.selected earlier actual later denied compared nonempty) =>
      successfulFamily p space lookup before original expected allowance earlier actual later queried denied compared nonempty

/-- A scanned prefix is negative only if every position was checked and
none permitted a source match. In particular, a raw but unmodelled match
does not authorize moving past that position. -/
def rejectPrefix (p : Policy) (before : Frame) (expected : Atom) (allowance : Nat) (earlier : List Atom) :
    Option (PLift (∀ actual ∈ earlier, ∀ out, ¬p.matching.Rel expected actual before.bindings out)) :=
  match scan p before expected allowance earlier with
  | some (.failed denied) => some ⟨denied⟩
  | _ => none

open Spec.Type.RuntimeRefinement (TypeBindingSatisfied applyTypeValuation)

abbrev IncompatiblePrefix (before : Frame) (expected : Atom) (earlier : List Atom) : Prop :=
  ∀ actual ∈ earlier, ¬CheckedTypeComparison.Wild expected actual ∧
    ¬∃ valuation : String → Atom, TypeBindingSatisfied valuation before.bindings ∧
      applyTypeValuation valuation expected = applyTypeValuation valuation actual

private abbrev EventuallyEmpty (p : Policy) (before : Frame) (expected actual : Atom) : Prop :=
  ∃ needed, ∀ fuel, needed ≤ fuel → ∃ compared,
    CheckedTypeChoices.compare p.matching before expected actual fuel fuel = some compared ∧ compared.permitted.values = []

private theorem scan_eventually_empty (p : Policy) (before : Frame) (expected : Atom) (earlier : List Atom)
    (negative : ∀ actual ∈ earlier, EventuallyEmpty p before expected actual) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ denied,
      scan p before expected allowance earlier = some (Scan.failed (types := earlier) denied) := by
  induction earlier with
  | nil => exact ⟨0, fun _ _ => ⟨_, rfl⟩⟩
  | cons first rest ih =>
    obtain ⟨m, firstReady⟩ := negative first List.mem_cons_self
    obtain ⟨n, remaining⟩ := ih (fun actual member => negative actual (List.mem_cons_of_mem _ member))
    refine ⟨max m n, fun allowance enough => ?_⟩
    obtain ⟨compared, computed, empty⟩ := firstReady allowance (Nat.le_trans (Nat.le_max_left ..) enough)
    obtain ⟨denied, tail⟩ := remaining allowance (Nat.le_trans (Nat.le_max_right ..) enough)
    have none : ∀ out, ¬p.matching.Rel expected first before.bindings out := by
      intro out licensed
      have found := (compared.permitted.exact out).mpr licensed
      rw [empty] at found
      cases found
    refine ⟨skip_cons none denied, ?_⟩
    simp only [scan, computed, bind, Option.bind_some, dif_pos empty, tail, Scan.prepend]
    rfl

private theorem denied_eventually_empty (p : Policy) (before : Frame) (expected : Atom) (earlier : List Atom)
    (denied : Denied p before expected earlier) :
    ∀ actual ∈ earlier, EventuallyEmpty p before expected actual := by
  intro actual present
  obtain ⟨depth, budget, ready⟩ :=
    CheckedTypeChoices.compare_eventually_empty p.matching before expected actual (denied actual present)
  exact ⟨max depth budget, fun fuel enough =>
    ready fuel fuel (Nat.le_trans (Nat.le_max_left ..) enough) (Nat.le_trans (Nat.le_max_right ..) enough)⟩

theorem rejectPrefix_eventually (p : Policy) (before : Frame) (expected : Atom) (earlier : List Atom)
    (denied : Denied p before expected earlier) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ negative,
      rejectPrefix p before expected allowance earlier = some negative := by
  obtain ⟨lower, ready⟩ := scan_eventually_empty p before expected earlier
    (denied_eventually_empty p before expected earlier denied)
  refine ⟨lower, fun allowance enough => ?_⟩
  obtain ⟨evidence, computed⟩ := ready allowance enough
  exact ⟨⟨evidence⟩, by simp only [rejectPrefix, computed]⟩

theorem checkFamily_eventually_denied (p : Policy) (space : Space) (lookup : TypeLookupRel) (before : Frame)
    (original : Entry.Value) (expected : Atom) (family : List Atom)
    (queried : lookup before.bindings original.erase expected family) (denied : Denied p before expected family) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ cover,
      checkFamily p space lookup before original expected allowance family queried = some cover := by
  obtain ⟨lower, ready⟩ := scan_eventually_empty p before expected family
    (denied_eventually_empty p before expected family denied)
  refine ⟨lower, fun allowance enough => ?_⟩
  obtain ⟨_, computed⟩ := ready allowance enough
  cases first : checkSingleFamily p space lookup before original expected allowance family queried with
  | none =>
    simp only [checkFamily, first, computed]
    exact ⟨_, rfl⟩
  | some cover => exact ⟨cover, by simp only [checkFamily, first]⟩

theorem rejectPrefix_eventually_incompatible (p : Policy) (before : Frame) (expected : Atom) (earlier : List Atom)
    (finite : p.matching = .finite) (incompatible : IncompatiblePrefix before expected earlier) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ negative,
      rejectPrefix p before expected allowance earlier = some negative := by
  obtain ⟨lower, ready⟩ := scan_eventually_empty p before expected earlier (by
    intro actual presented
    obtain ⟨ordinary, no⟩ := incompatible actual presented
    unfold EventuallyEmpty
    rw [finite]
    obtain ⟨lower, ready⟩ := CheckedTypeChoices.finite_eventually_empty before expected actual ordinary no
    exact ⟨lower, fun fuel enough => ready fuel fuel enough⟩)
  refine ⟨lower, fun allowance enough => ?_⟩
  obtain ⟨denied, computed⟩ := ready allowance enough
  exact ⟨⟨denied⟩, by simp only [rejectPrefix, computed]⟩

abbrev Selected (space : Space) (p : Policy) (lookup : TypeLookupRel) (before : Frame)
    (original : Entry.Value) (expected : Atom) := { values : List Result // Batch space p lookup before original expected values }

/-- Check one exact presentation at its actual position. The mechanism
checks the ordered prefix and the requested record; it does not exhaust
the selected type's other records or read later types. -/
def selectFamily (p : Policy) (space : Space) (lookup : TypeLookupRel) (before : Frame)
    (original : Entry.Value) (expected : Atom) (earlierFuel depth allowance : Nat) (family : List Atom)
    (queried : lookup before.bindings original.erase expected family) (position : Nat) (record : Bindings) :
    Option (Selected space p lookup before original expected) :=
  match tail : family.drop position with
  | [] => none
  | actual :: later => do
    let earlier := family.take position
    let skipped ← rejectPrefix p before expected earlierFuel earlier
    let frame ← CheckedTypeChoices.select p before expected actual depth allowance record
    have order : family = earlier ++ actual :: later := by
      rw [← tail]
      exact (List.take_append_drop position family).symm
    have firstRead : lookup before.bindings original.erase expected (earlier ++ actual :: later) := order ▸ queried
    have allowed := CheckedTypeComparison.policy_match frame.property.2.source frame.val.certified.satisfiable p.matching
    return ⟨_, _, .success firstRead rfl skipped.down allowed, selectedDelivery firstRead skipped.down frame.property.2⟩

private theorem selectFamily_eventually_with_prefix (p : Policy) (space : Space) (lookup : TypeLookupRel) (before after : Frame)
    (original : Entry.Value) (expected actual : Atom) (earlier later : List Atom)
    (queried : lookup before.bindings original.erase expected (earlier ++ actual :: later))
    (renewed : Frame.TypeRenewRel p expected actual before after) :
    ∃ readDepth budget, ∀ earlierFuel depth allowance, readDepth ≤ depth → budget ≤ allowance →
      ∀ {certificate : PLift (Denied p before expected earlier)},
      rejectPrefix p before expected earlierFuel earlier = some certificate → ∃ chosen,
      selectFamily p space lookup before original expected earlierFuel depth allowance (earlier ++ actual :: later)
        queried earlier.length after.bindings = some chosen ∧
      chosen.val = [castResult original original.erase after] := by
  obtain ⟨d, b, succeeds⟩ := CheckedTypeChoices.select_eventually p before after expected actual renewed
  refine ⟨d, b, fun earlierFuel depth allowance depthOK allowanceOK _ skipped => ?_⟩
  obtain ⟨picked, read, same⟩ := succeeds depth allowance depthOK allowanceOK
  simp only [selectFamily]
  split
  · rename_i absent
    rw [List.drop_left] at absent
    cases absent
  · rename_i selected rest recognized
    rw [List.drop_left] at recognized
    obtain ⟨rfl, rfl⟩ := List.cons.inj recognized
    have present : (rejectPrefix p before expected earlierFuel ((earlier ++ actual :: later).take earlier.length)).isSome = true := by
      rw [List.take_left, skipped]
      rfl
    obtain ⟨_, denied⟩ := Option.isSome_iff_exists.mp present
    simp only [denied, read, bind, Option.bind_some]
    exact ⟨_, rfl, congrArg (fun frame : Frame => [castResult original original.erase frame]) same⟩

theorem selectFamily_eventually (p : Policy) (space : Space) (lookup : TypeLookupRel) (before after : Frame)
    (original : Entry.Value) (expected actual : Atom) (earlier later : List Atom) (earlierFuel : Nat)
    (queried : lookup before.bindings original.erase expected (earlier ++ actual :: later))
    {certificate : PLift (Denied p before expected earlier)}
    (skipped : rejectPrefix p before expected earlierFuel earlier = some certificate)
    (renewed : Frame.TypeRenewRel p expected actual before after) :
    ∃ readDepth budget, ∀ depth allowance, readDepth ≤ depth → budget ≤ allowance → ∃ chosen,
      selectFamily p space lookup before original expected earlierFuel depth allowance (earlier ++ actual :: later)
        queried earlier.length after.bindings = some chosen ∧
      chosen.val = [castResult original original.erase after] := by
  obtain ⟨d, b, checked⟩ := selectFamily_eventually_with_prefix p space lookup before after original expected
    actual earlier later queried renewed
  exact ⟨d, b, fun depth allowance depthOK allowanceOK => checked earlierFuel depth allowance depthOK allowanceOK skipped⟩

inductive FamilyChoice where
  | matched (position fuel : Nat) (record : Bindings)
  | exhausted

/-- Check only the proposed family. An exhausted family emits its ordered
diagnostics (possibly none), but only after every comparison is denied. -/
def replayFamily (p : Policy) (space : Space) (lookup : TypeLookupRel) (before : Frame)
    (original : Entry.Value) (expected : Atom) (allowance : Nat) (family : List Atom)
    (queried : lookup before.bindings original.erase expected family) :
    FamilyChoice → Option (Selected space p lookup before original expected)
  | .matched position fuel record =>
    selectFamily p space lookup before original expected allowance fuel fuel family queried position record
  | .exhausted => do
    let negative ← rejectPrefix p before expected allowance family
    let covered := failedFamily p space lookup before original expected family queried negative.down
    let values := failureValues before original expected family
    have result := (covered.exact values).mp (show values ∈ covered.values from List.mem_singleton_self _)
    return ⟨values, result.change_lookup (fun _ _ _ _ h => h.1)⟩

theorem replayFamily_eventually (p : Policy) (space : Space) (lookup : TypeLookupRel) (before : Frame)
    (original : Entry.Value) (expected : Atom) (family : List Atom)
    (queried : lookup before.bindings original.erase expected family) {values : List Result}
    (source : Batch space p (onlyFamily lookup family) before original expected values) :
    ∃ choice lower, ∀ allowance, lower ≤ allowance → ∃ checked,
      replayFamily p space lookup before original expected allowance family queried choice = some checked ∧
      checked.val = values := by
  obtain ⟨raw, cast, delivered⟩ := source
  cases cast with
  | @failure _ _ seen read denied =>
    have same : seen = family := read.2
    subst seen
    obtain ⟨lower, ready⟩ := rejectPrefix_eventually p before expected family denied
    refine ⟨.exhausted, lower, fun allowance enough => ?_⟩
    obtain ⟨negative, closed⟩ := ready allowance enough
    let covered := failedFamily p space lookup before original expected family queried negative.down
    have member := (covered.exact values).mpr ⟨_, .failure read denied, delivered⟩
    have output : failureValues before original expected family = values :=
      (List.mem_singleton.mp (show values ∈ [failureValues before original expected family] from member)).symm
    simp only [replayFamily, closed, bind, Option.bind_some]
    exact ⟨_, rfl, output⟩
  | @success _ _ candidates earlier later actual record read order denied matched =>
    have familyOrder : family = earlier ++ actual :: later := read.2.symm.trans order
    subst family
    have model : CheckedTypeChoices.Model record := by
      cases delivered with
      | cons first _ => exact first.model
    obtain ⟨after, rawRecord, renewed⟩ := Frame.TypeRenewRel.of_modelled_match before matched model
    have firstRead : onlyFamily lookup (earlier ++ actual :: later) before.bindings original.erase expected
        (earlier ++ actual :: later) := ⟨queried, rfl⟩
    have selected := selectedDelivery firstRead denied renewed
    rw [rawRecord] at selected
    have resultEq := CheckedCastBatch.emitted_unique (fun _ _ a b => a.2.trans b.2.symm) selected delivered
    obtain ⟨lower, prefixReady⟩ := rejectPrefix_eventually p before expected earlier denied
    obtain ⟨depth, budget, picked⟩ :=
      selectFamily_eventually_with_prefix p space lookup before after original expected actual earlier later queried renewed
    refine ⟨.matched earlier.length (max depth budget) after.bindings, lower, fun allowance enough => ?_⟩
    obtain ⟨_, checkedPrefix⟩ := prefixReady allowance enough
    obtain ⟨found, computed, exactOutput⟩ := picked allowance (max depth budget) (max depth budget)
      (Nat.le_max_left ..) (Nat.le_max_right ..) checkedPrefix
    exact ⟨found, computed, exactOutput.trans resultEq⟩

def checkWith (p : Policy) (space : Space) (lookup : TypeLookupRel) (before : Frame)
    (original : Entry.Value) (expected : Atom) (reader : Cover (lookup before.bindings original.erase expected))
    (check : ∀ family, lookup before.bindings original.erase expected family →
      Option (Cover (Batch space p (onlyFamily lookup family) before original expected))) :
    Option (Cover (Batch space p lookup before original expected)) := do
  let choices ← reader.bindKnown check
  return choices.transport (fun _ => batch_iff.symm)

def check (p : Policy) (space : Space) (lookup : TypeLookupRel) (before : Frame)
    (original : Entry.Value) (expected : Atom) (allowance : Nat)
    (reader : Cover (lookup before.bindings original.erase expected)) :
    Option (Cover (Batch space p lookup before original expected)) :=
  checkWith p space lookup before original expected reader (checkFamily p space lookup before original expected allowance)

/-- The presentation-transport theorem uses this fragment: acceptance
supplies one actual batch in each read family. -/
def checkSingleton (p : Policy) (space : Space) (lookup : TypeLookupRel) (before : Frame)
    (original : Entry.Value) (expected : Atom) (allowance : Nat)
    (reader : Cover (lookup before.bindings original.erase expected)) :
    Option (Cover (Batch space p lookup before original expected)) :=
  checkWith p space lookup before original expected reader (checkSingleFamily p space lookup before original expected allowance)

end Mettapedia.Languages.MeTTa.HE.CheckedCastChoices
