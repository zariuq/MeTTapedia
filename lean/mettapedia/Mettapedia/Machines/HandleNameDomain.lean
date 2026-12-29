module

meta import MeTTailCore.Tools.ReprMatchers
public import Std

/-!
# Domain-relative names and native-handle authority

A transported handle contains numeric name and resource identifiers.  Its
spelling is decoded relative to the originating name domain, not whichever
domain a worker previously used.  A borrowed operation installs that domain
for decoding and restores the previous context afterward.

Decoding is not authority.  Acquisition additionally requires an owned
capability for the same name domain, decoded kind, resource, and current
registry generation, together with a live entry.  Registry ownership is an
independent identity parameter: equal names and numeric IDs in two registries
do not make a capability issued by one valid in the other.  Textually copied
handles, wrong owners, stale generations, and revoked entries therefore remain
invalid even when their names decode correctly.  Borrowing a domain does not
create a capability or resurrect an old one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.HandleNameDomain

universe u

variable {Domain Owner : Type} [DecidableEq Domain] [DecidableEq Owner]
variable {Result : Type}

/-- Numeric wire names have no domain-independent spelling. -/
structure WireHandle where
  name : Nat
  resource : Nat
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Machines.HandleNameDomain.WireHandle

structure NameDomains (Domain : Type u) where
  spelling : Domain → Nat → Option String

structure DecodedHandle where
  kind : String
  resource : Nat
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Machines.HandleNameDomain.DecodedHandle

def decode (domains : NameDomains Domain) (domain : Domain) (wire : WireHandle) :
    Option DecodedHandle :=
  (domains.spelling domain wire.name).map fun kind => ⟨kind, wire.resource⟩

/-- The worker context before and after one borrowed operation. -/
structure Context (Domain : Type u) where
  current : Domain
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Machines.HandleNameDomain.Context

/-- Run with the originating domain, returning the untouched previous context. -/
def withDomain (previous : Context Domain) (origin : Domain)
    (operation : Context Domain → Result) : Result × Context Domain :=
  (operation { previous with current := origin }, previous)

omit [DecidableEq Domain] in
theorem withDomain_restores (previous : Context Domain) (origin : Domain)
    (operation : Context Domain → Result) :
    (withDomain previous origin operation).2 = previous := rfl

omit [DecidableEq Domain] in
theorem withDomain_decodes_in_origin (domains : NameDomains Domain)
    (previous : Context Domain) (origin : Domain) (wire : WireHandle) :
    (withDomain previous origin fun context =>
      decode domains context.current wire).1 = decode domains origin wire := rfl

/-- Registry entries bind both name-domain interpretation and an independent
native-registry owner identity. -/
structure Entry (Domain Owner : Type u) where
  domain : Domain
  owner : Owner
  kind : String
  generation : Nat
  resource : Nat
  live : Bool
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Machines.HandleNameDomain.Entry

structure Registry (Domain Owner : Type u) where
  owner : Owner
  current : Domain → Nat → Option (Entry Domain Owner)

/-- Authority is a separate, unforgeable input to this transition.  `none`
represents a merely textual copy, not an owned capability.  The owner field is
registry identity, not the spelling domain. -/
structure Capability (Domain Owner : Type u) where
  domain : Domain
  owner : Owner
  kind : String
  resource : Nat
  generation : Nat
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Machines.HandleNameDomain.Capability

def acquire (domains : NameDomains Domain) (registry : Registry Domain Owner)
    (domain : Domain) (wire : WireHandle) (authority : Option (Capability Domain Owner)) :
    Option Nat :=
  (decode domains domain wire).bind fun decoded =>
    authority.bind fun capability =>
      (registry.current domain wire.resource).bind fun entry =>
        if capability.domain = domain ∧ entry.domain = domain ∧
            capability.owner = registry.owner ∧ entry.owner = registry.owner ∧
            capability.kind = decoded.kind ∧ entry.kind = decoded.kind ∧
            capability.resource = wire.resource ∧
            capability.generation = entry.generation ∧ entry.live = true then
          some entry.resource
        else none

/-- The historical rule compared the capability owner with the name domain.
It is retained only as an executable counterexample to that conflation. -/
def legacyAcquire (domains : NameDomains Domain) (registry : Registry Domain Domain)
    (domain : Domain) (wire : WireHandle) (authority : Option (Capability Domain Domain)) :
    Option Nat :=
  (decode domains domain wire).bind fun decoded =>
    authority.bind fun capability =>
      (registry.current domain wire.resource).bind fun entry =>
        if capability.owner = domain ∧ entry.owner = domain ∧
            capability.kind = decoded.kind ∧ entry.kind = decoded.kind ∧
            capability.resource = wire.resource ∧
            capability.generation = entry.generation ∧ entry.live = true then
          some entry.resource
        else none

/-- Any successful acquisition has a complete decoding, ownership, kind,
resource, generation, and liveness witness. -/
theorem acquire_sound (domains : NameDomains Domain) (registry : Registry Domain Owner)
    (domain : Domain) (wire : WireHandle) (authority : Option (Capability Domain Owner))
    {resource : Nat} (success : acquire domains registry domain wire authority = some resource) :
    ∃ decoded capability entry,
      decode domains domain wire = some decoded ∧
      authority = some capability ∧
      registry.current domain wire.resource = some entry ∧
      capability.domain = domain ∧ entry.domain = domain ∧
      capability.owner = registry.owner ∧ entry.owner = registry.owner ∧
      capability.kind = decoded.kind ∧ entry.kind = decoded.kind ∧
      capability.resource = wire.resource ∧
      capability.generation = entry.generation ∧ entry.live = true ∧
      entry.resource = resource := by
  unfold acquire at success
  rw [Option.bind_eq_some_iff] at success
  obtain ⟨decoded, decodedFound, success⟩ := success
  rw [Option.bind_eq_some_iff] at success
  obtain ⟨capability, capabilityFound, success⟩ := success
  rw [Option.bind_eq_some_iff] at success
  obtain ⟨entry, entryFound, success⟩ := success
  split at success
  next valid =>
    cases success
    exact ⟨decoded, capability, entry, decodedFound, capabilityFound, entryFound,
      valid.1, valid.2.1, valid.2.2.1, valid.2.2.2.1, valid.2.2.2.2.1,
      valid.2.2.2.2.2.1, valid.2.2.2.2.2.2.1, valid.2.2.2.2.2.2.2.1,
      valid.2.2.2.2.2.2.2.2, rfl⟩
  next invalid => contradiction

/-- Correct transport composes origin-relative decoding and authority checking
with exact restoration, whether acquisition succeeds or fails. -/
theorem transport_acquire_composes (domains : NameDomains Domain)
    (registry : Registry Domain Owner) (previous : Context Domain) (origin : Domain)
    (wire : WireHandle) (authority : Option (Capability Domain Owner)) :
    (withDomain previous origin fun context =>
      acquire domains registry context.current wire authority) =
        (acquire domains registry origin wire authority, previous) := rfl

/-- A domain borrow by itself supplies no owned capability. -/
theorem borrow_mints_no_authority (domains : NameDomains Domain)
    (registry : Registry Domain Owner) (previous : Context Domain) (origin : Domain)
    (wire : WireHandle) :
    (withDomain previous origin fun context =>
      acquire domains registry context.current wire none).1 = none := by
  simp [withDomain, acquire]

theorem cross_owner_rejected (domains : NameDomains Domain)
    (registry : Registry Domain Owner) (domain : Domain) (wire : WireHandle)
    (capability : Capability Domain Owner)
    (different : capability.owner ≠ registry.owner) :
    acquire domains registry domain wire (some capability) = none := by
  unfold acquire
  cases decode domains domain wire with
  | none => rfl
  | some decoded =>
      cases registry.current domain wire.resource with
      | none => rfl
      | some entry => simp [different]

omit [DecidableEq Owner] in
/-- Information relevant to acquisition when the name domain and wire
value are fixed. A capability for a different name, resource or domain
cannot be used here, regardless of which registry is consulted. -/
def retained (domains : NameDomains Domain) (domain : Domain) (wire : WireHandle)
    (authority : Option (Capability Domain Owner)) : Option (Capability Domain Owner) :=
  authority.filter fun c => decide (c.domain = domain ∧ c.resource = wire.resource ∧
    domains.spelling domain wire.name = some c.kind)

omit [DecidableEq Owner] in
private theorem retained_some (domains : NameDomains Domain) (domain : Domain)
    (wire : WireHandle) (a : Option (Capability Domain Owner)) (c : Capability Domain Owner) :
    retained domains domain wire a = some c ↔
      a = some c ∧ c.domain = domain ∧ c.resource = wire.resource ∧
      domains.spelling domain wire.name = some c.kind := by
  simp [retained, Option.filter_eq_some_iff]

theorem acquire_retained (domains : NameDomains Domain) (registry : Registry Domain Owner)
    (domain : Domain) (wire : WireHandle) (a : Option (Capability Domain Owner)) :
    acquire domains registry domain wire (retained domains domain wire a) =
      acquire domains registry domain wire a := by
  cases h : retained domains domain wire a with
  | some c => rw [((retained_some _ _ _ _ _).mp h).1]
  | none =>
    cases result : acquire domains registry domain wire a with
    | none => simp [acquire]
    | some value =>
      obtain ⟨d, c, _, hd, ha, _, hc, _, _, _, kind, _, res, _⟩ :=
        acquire_sound domains registry domain wire a result
      have spelling : domains.spelling domain wire.name = some c.kind := by
        unfold decode at hd
        obtain ⟨name, found, rfl⟩ := Option.map_eq_some_iff.mp hd
        exact found.trans (congrArg some kind.symm)
      have := (retained_some domains domain wire a c).mpr ⟨ha, hc, res, spelling⟩
      simp [h] at this

omit [DecidableEq Owner] in
/-- A single live entry can distinguish any usable capability from a
different owner, generation, or plain value with the same spelling. -/
private def witness (c : Capability Domain Owner) : Registry Domain Owner where
  owner := c.owner
  current domain id :=
    if domain = c.domain ∧ id = c.resource then
      some ⟨domain, c.owner, c.kind, c.generation, id, true⟩
    else none

private theorem witness_reads (domains : NameDomains Domain) (domain : Domain)
    (wire : WireHandle) (a : Option (Capability Domain Owner)) (c : Capability Domain Owner) :
    acquire domains (witness c) domain wire a = some wire.resource ↔
      retained domains domain wire a = some c := by
  rw [retained_some]
  constructor
  · intro ok
    obtain ⟨d, b, e, hd, ha, he, bd, _, bo, _, bk, ek, br, bg, _⟩ :=
      acquire_sound domains (witness c) domain wire a ok
    unfold decode at hd
    obtain ⟨name, spelling, rfl⟩ := Option.map_eq_some_iff.mp hd
    simp only [witness] at he bo
    split at he
    · obtain ⟨dc, rc⟩ := ‹domain = c.domain ∧ wire.resource = c.resource›
      cases he
      have eq : b = c := by
        cases b
        cases c
        simp only [Capability.mk.injEq]
        exact ⟨bd.trans dc, bo, bk.trans ek.symm, br.trans rc, bg⟩
      exact ⟨ha.trans (congrArg some eq), dc.symm, rc.symm,
        spelling.trans (congrArg some ek.symm)⟩
    · contradiction
  · rintro ⟨rfl, dc, rc, spelling⟩
    simp [acquire, decode, witness, spelling, dc, rc]

/-- Equality under every acquisition context is exactly equality of
the retained information. This also characterizes when a bare numeric
representation suffices, by taking the second authority to be absent. -/
theorem same_acquisitions_iff (domains : NameDomains Domain) (domain : Domain)
    (wire : WireHandle) (a b : Option (Capability Domain Owner)) :
    (∀ registry, acquire domains registry domain wire a =
      acquire domains registry domain wire b) ↔
      retained domains domain wire a = retained domains domain wire b := by
  constructor
  · intro same
    have both : ∀ c, retained domains domain wire a = some c ↔
        retained domains domain wire b = some c := by
      intro c
      rw [← witness_reads, ← witness_reads, same]
    cases ha : retained domains domain wire a with
    | some c => exact ((both c).mp ha).symm
    | none =>
      cases hb : retained domains domain wire b with
      | none => rfl
      | some c => exact ha.symm.trans ((both c).mpr hb)
  · intro same registry
    rw [← acquire_retained domains registry domain wire a, same, acquire_retained]

/-- The exact condition for forgetting the retained part while keeping
the wire value in the same name domain. -/
theorem forget_iff (domains : NameDomains Domain) (domain : Domain) (wire : WireHandle)
    (a : Option (Capability Domain Owner)) :
    (∀ registry, acquire domains registry domain wire a =
      acquire domains registry domain wire none) ↔ retained domains domain wire a = none := by
  rw [same_acquisitions_iff]
  rfl

namespace Controls

inductive TwoDomains where
  | left | right
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Machines.HandleNameDomain.Controls.TwoDomains

open TwoDomains

inductive TwoOwners where
  | leftRegistry | rightRegistry
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Machines.HandleNameDomain.Controls.TwoOwners

open TwoOwners

def domains : NameDomains TwoDomains where
  spelling domain name :=
    match domain, name with
    | .left, 7 => some "owned-resource"
    | .right, 7 => some "different-resource"
    | _, _ => none

/-- The same two numeric IDs have different meanings in the two domains. -/
def wire : WireHandle := ⟨7, 1⟩

def leftEntry : Entry TwoDomains TwoOwners :=
  ⟨left, leftRegistry, "owned-resource", 1, 42, true⟩
def rightEntry : Entry TwoDomains TwoOwners :=
  ⟨right, rightRegistry, "different-resource", 1, 99, true⟩

def registry : Registry TwoDomains TwoOwners where
  owner := leftRegistry
  current domain resource :=
    match domain, resource with
    | .left, 1 => some leftEntry
    | .right, 1 => some rightEntry
    | _, _ => none

def leftCapability : Capability TwoDomains TwoOwners :=
  ⟨left, leftRegistry, "owned-resource", 1, 1⟩
def rightCapability : Capability TwoDomains TwoOwners :=
  ⟨right, rightRegistry, "different-resource", 1, 1⟩

theorem same_numeric_name_decodes_differently :
    decode domains left wire = some ⟨"owned-resource", 1⟩ ∧
      decode domains right wire = some ⟨"different-resource", 1⟩ := by
  exact ⟨rfl, rfl⟩

theorem correct_transport_preserves_interpretation_and_restores :
    (withDomain ⟨right⟩ left fun context =>
      acquire domains registry context.current wire (some leftCapability)) =
        (some 42, ⟨right⟩) := by
  rfl

theorem wrong_owner_refused_in_both_directions :
    acquire domains registry left wire (some rightCapability) = none ∧
      acquire domains registry right wire (some leftCapability) = none := by
  exact ⟨rfl, rfl⟩

/-- Correct text and a correct name domain are insufficient without ownership. -/
theorem copied_textual_handle_refused :
    acquire domains registry left wire none = none := by
  rfl

def revokedRegistry : Registry TwoDomains TwoOwners where
  owner := leftRegistry
  current domain resource :=
    if domain = left ∧ resource = 1 then some { leftEntry with live := false } else none

theorem borrowing_does_not_resurrect_revoked_handle :
    (withDomain ⟨right⟩ left fun context =>
      acquire domains revokedRegistry context.current wire (some leftCapability)) =
        (none, ⟨right⟩) := by
  rfl

def advancedRegistry : Registry TwoDomains TwoOwners where
  owner := leftRegistry
  current domain resource :=
    if domain = left ∧ resource = 1 then some { leftEntry with generation := 2 } else none

theorem stale_generation_refused_after_borrow :
    (withDomain ⟨right⟩ left fun context =>
      acquire domains advancedRegistry context.current wire (some leftCapability)) =
        (none, ⟨right⟩) := by
  rfl

theorem fresh_generation_after_stale_control_succeeds :
    acquire domains advancedRegistry left wire
      (some { leftCapability with generation := 2 }) = some 42 := by
  rfl

/-- Everything visible on the wire is identical in these two registries. -/
def sharedNames : NameDomains Unit := ⟨fun _ name =>
  if name = 7 then some "owned-resource" else none⟩

def sharedRegistry (owner : TwoOwners) (payload : Nat) : Registry Unit TwoOwners where
  owner := owner
  current _ id :=
    if id = 1 then some ⟨(), owner, "owned-resource", 1, payload, true⟩ else none

def sharedCapability : Capability Unit TwoOwners :=
  ⟨(), leftRegistry, "owned-resource", 1, 1⟩

theorem identical_wire_data_does_not_cross_registry_owners :
    acquire sharedNames (sharedRegistry leftRegistry 42) () ⟨7, 1⟩
        (some sharedCapability) = some 42 ∧
      acquire sharedNames (sharedRegistry rightRegistry 42) () ⟨7, 1⟩
        (some sharedCapability) = none := by
  exact ⟨rfl, rfl⟩

/-- A currently unsuccessful read can become successful in another
permitted context. The same numeric name alone would lose that result. -/
theorem rejected_here_observable_elsewhere :
    acquire sharedNames (sharedRegistry rightRegistry 42) () wire (some sharedCapability) =
      acquire sharedNames (sharedRegistry rightRegistry 42) () wire none ∧
    ¬∀ registry, acquire sharedNames registry () wire (some sharedCapability) =
      acquire sharedNames registry () wire none := by
  refine ⟨rfl, ?_⟩
  rw [forget_iff]
  decide

theorem unrelated_name_can_forget :
    ∀ registry, acquire sharedNames registry () ⟨7, 2⟩ (some sharedCapability) =
      acquire sharedNames registry () ⟨7, 2⟩ none :=
  (forget_iff _ _ _ _).mpr (by decide)

end Controls

#print axioms acquire_sound
#print axioms same_acquisitions_iff
#print axioms forget_iff
#print axioms Controls.rejected_here_observable_elsewhere
#print axioms Controls.unrelated_name_can_forget
#print axioms transport_acquire_composes
#print axioms borrow_mints_no_authority
#print axioms cross_owner_rejected
#print axioms Controls.correct_transport_preserves_interpretation_and_restores
#print axioms Controls.wrong_owner_refused_in_both_directions
#print axioms Controls.copied_textual_handle_refused
#print axioms Controls.borrowing_does_not_resurrect_revoked_handle
#print axioms Controls.stale_generation_refused_after_borrow
#print axioms Controls.identical_wire_data_does_not_cross_registry_owners

end Mettapedia.Machines.HandleNameDomain
