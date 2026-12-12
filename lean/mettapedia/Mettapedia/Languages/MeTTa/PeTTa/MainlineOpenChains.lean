module

public import Mettapedia.Data.List.FirstEquivalenceGroups
public import Mettapedia.Logic.LP.VariantMatchingEquivalence
public import Mettapedia.Logic.LP.FiniteNameFloor
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenTypeGuard

/-!
# One reached PeTTa argument with open declaration chains

One delivered argument occurrence checks every surviving declaration in
its own reached bindings. The result is a word of joint substitutions of
all seen arguments and the rest of each declaration. Similar seen tuples
share one continuation only after the residual chains have been transported
onto the representative's actual variables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenChains

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.UnificationRenaming (rename)
open Mettapedia.Logic.ConstraintTypes (Trace)
open IntrinsicTypeFacts (signature TypeTerm named)
open JointSchemeContracts (Equations)
open MainlineOpenTypeGuard (Bindings Spec Chain Query valueMatches)

structure Candidate where
  seen : List TypeTerm
  chain : Chain

def Candidate.map (f : TypeTerm → TypeTerm) (candidate : Candidate) : Candidate :=
  ⟨candidate.seen.map f, candidate.chain.map f⟩

def Candidate.copy (scope : Nat) (candidate : Candidate) : Candidate :=
  candidate.map (rename (Nat.pair scope))

def specTerms : Spec → List TypeTerm
  | .atom | .unchecked => []
  | .checked term => [term]

def Candidate.payload (candidate : Candidate) : List TypeTerm :=
  candidate.seen ++ candidate.chain.parameters.flatMap specTerms ++ specTerms candidate.chain.range

private theorem spec_terms_map (f : TypeTerm → TypeTerm) (spec : Spec) :
    specTerms (spec.map f) = (specTerms spec).map f := by cases spec <;> rfl

theorem payload_map (f : TypeTerm → TypeTerm) (candidate : Candidate) :
    (candidate.map f).payload = candidate.payload.map f := by
  simp only [Candidate.payload, Candidate.map, Chain.map, List.flatMap_map,
    spec_terms_map, List.map_append, List.map_flatMap]

private theorem name_belongs_to_copy (word : List TypeTerm) (scope name : Nat)
    (present : VariantMatching.Occurs (word.map (rename (Nat.pair scope))) name) : (Nat.unpair name).1 = scope := by
  obtain ⟨original, _, rfl⟩ := (VariantMatching.occurs_renamed_iff (σ := signature) word (Nat.pair scope) name).mp present
  simp

theorem copy_is_joint_variant (scope : Nat) (candidate : Candidate) :
    VariantMatching.VariantBatch candidate.seen (candidate.copy scope).seen := by
  exact ⟨Nat.pair scope, fun _ _ _ _ equal => (Nat.pair_eq_pair.mp equal).2, rfl⟩

abbrev CandidateTrace (Fault : Type) := Trace Candidate Fault Empty

/-- The same guard substitution is applied to the entire seen tuple and
every remaining parameter and the range. A failed chain has no candidate. -/
def advanceChain {World Fault : Type} (type metatype : Query World Fault) (world : World)
    (live seen : List TypeTerm) (value : TypeTerm) (chain : Chain) : CandidateTrace Fault :=
  match chain.parameters with
  | [] => .done
  | domain :: domains =>
    (valueMatches type metatype world (live ++ (Candidate.mk (seen ++ [value]) chain).payload) value domain).map fun bindings =>
      (Candidate.mk (seen ++ [value]) ⟨domains, chain.range⟩).map bindings.applyTerm

def offers {World Fault : Type} (type metatype : Query World Fault) (world : World)
    (live seen : List TypeTerm) (value : TypeTerm) : List Chain → CandidateTrace Fault
  | [] => .done
  | chain :: rest => (advanceChain type metatype world live seen value chain).append
      (offers type metatype world live seen value rest)

def sameSeen (first second : Candidate) : Bool := VariantMatching.sameVariant first.seen second.seen

theorem same_seen_iff (first second : Candidate) : sameSeen first second = true ↔
    VariantMatching.VariantBatch first.seen second.seen :=
  VariantMatching.same_variant_iff first.seen second.seen

theorem exact_seen : List.FirstEquivalenceGroups.Exact sameSeen :=
  ⟨fun candidate => (same_seen_iff candidate candidate).mpr (.refl candidate.seen),
    fun {first second} same => (same_seen_iff second first).mpr ((same_seen_iff first second).mp same).symm,
    fun {first second third} left right => (same_seen_iff first third).mpr
      (((same_seen_iff first second).mp left).trans ((same_seen_iff second third).mp right))⟩

/-- The term used for comparison is not substituted into the candidate.
Matching keeps the target's actual shared variables, which a later guard
or body can still bind. -/
def align (target source : Candidate) : Option Candidate :=
  (VariantMatching.solve source.seen target.seen).map fun pairs =>
    source.map (rename (VariantMatching.lookup pairs))

theorem align_preserves_seen {target source aligned : Candidate} (found : align target source = some aligned) :
    aligned.seen = target.seen := by
  unfold align at found
  cases matched : VariantMatching.solve source.seen target.seen with
  | none => simp [matched] at found
  | some pairs =>
    simp only [matched, Option.map_some, Option.some.injEq] at found
    subst aligned
    exact (VariantMatching.solve_sound _ _ pairs matched).2.2

theorem align_keeps_joint_payload {target source aligned : Candidate} (found : align target source = some aligned) :
    ∃ names : Nat → Nat, source.seen.map (rename names) = target.seen ∧
      aligned.chain = source.chain.map (rename names) := by
  unfold align at found
  cases matched : VariantMatching.solve source.seen target.seen with
  | none => simp [matched] at found
  | some pairs =>
    simp only [matched, Option.map_some, Option.some.injEq] at found
    subst aligned
    exact ⟨VariantMatching.lookup pairs, (VariantMatching.solve_sound _ _ pairs matched).2.2, rfl⟩

theorem align_keeps_private_variables {target source aligned : Candidate} (found : align target source = some aligned) :
    ∃ names : Nat → Nat, source.seen.map (rename names) = target.seen ∧
      aligned.chain = source.chain.map (rename names) ∧
      (∀ name, ¬ VariantMatching.Occurs source.seen name → names name = name) := by
  unfold align at found
  cases matched : VariantMatching.solve source.seen target.seen with
  | none => simp [matched] at found
  | some pairs =>
    simp only [matched, Option.map_some, Option.some.injEq] at found
    subst aligned
    exact ⟨VariantMatching.lookup pairs, (VariantMatching.solve_sound _ _ pairs matched).2.2, rfl,
      VariantMatching.solve_keeps_private matched⟩

/-- Actual apart copies preserve the private sharing of a residual chain
while moving the chain's public variables to the representative. -/
theorem align_copies_without_capture {target source aligned : Candidate} {targetScope sourceScope : Nat}
    (apart : sourceScope ≠ targetScope) (found : align (target.copy targetScope) (source.copy sourceScope) = some aligned) :
    ∃ names : Nat → Nat,
      Set.InjOn names {name | VariantMatching.Occurs (source.copy sourceScope).payload name} ∧
      aligned = (source.copy sourceScope).map (rename names) ∧ aligned.seen = (target.copy targetScope).seen := by
  have agrees := align_preserves_seen found
  unfold align at found
  cases solved : VariantMatching.solve (source.copy sourceScope).seen (target.copy targetScope).seen with
  | none => simp [solved] at found
  | some pairs =>
    simp only [solved, Option.map_some, Option.some.injEq] at found
    refine ⟨VariantMatching.lookup pairs, VariantMatching.solve_injective_with_private solved _ ?_, found.symm, agrees⟩
    intro name sourceMember _ targetMember
    change VariantMatching.Occurs (source.map (rename (Nat.pair sourceScope))).payload name at sourceMember
    rw [payload_map] at sourceMember
    have sourceTag := name_belongs_to_copy source.payload sourceScope name sourceMember
    have targetTag := name_belongs_to_copy target.seen targetScope name targetMember
    exact apart (sourceTag.symm.trans targetTag)

theorem align_complete {target source : Candidate} (same : sameSeen target source = true) :
    ∃ aligned, align target source = some aligned := by
  have reversed := exact_seen.symm same
  have matching := (same_seen_iff source target).mp reversed
  obtain ⟨pairs, known⟩ := VariantMatching.solve_complete _ _ matching
  exact ⟨source.map (rename (VariantMatching.lookup pairs)), by simp [align, known]⟩

abbrev CandidateGroup := List.FirstEquivalenceGroups.Group Candidate

def groups (candidates : List Candidate) : List CandidateGroup :=
  List.FirstEquivalenceGroups.groups sameSeen candidates

theorem group_has_exact_members {candidates : List Candidate} {group : CandidateGroup}
    (found : group ∈ groups candidates) : group.members = candidates.filter (sameSeen group.first) :=
  List.FirstEquivalenceGroups.members_eq_filter exact_seen found

def alignWord (target : Candidate) : List Candidate → Option (List Candidate)
  | [] => some []
  | first :: rest => do
    let head ← align target first
    let tail ← alignWord target rest
    pure (head :: tail)

/-- Directional transport cannot silently discard a witness in a certified
group. At each occurrence the exposed tuple becomes the representative's. -/
theorem align_word_exact (target : Candidate) (word : List Candidate)
    (variants : ∀ source ∈ word, sameSeen target source = true) :
    ∃ aligned, alignWord target word = some aligned ∧
      List.Forall₂ (fun source result => align target source = some result ∧ result.seen = target.seen) word aligned := by
  induction word with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons first rest ih =>
    obtain ⟨a, transport⟩ := align_complete (variants first List.mem_cons_self)
    obtain ⟨tail, done, linked⟩ := ih (fun source present => variants source (List.mem_cons_of_mem _ present))
    exact ⟨a :: tail, by simp [alignWord, transport, done], .cons ⟨transport, align_preserves_seen transport⟩ linked⟩

theorem every_group_aligns {candidates : List Candidate} {group : CandidateGroup}
    (found : group ∈ groups candidates) : ∃ aligned, alignWord group.first group.members = some aligned ∧
      List.Forall₂ (fun source result => align group.first source = some result ∧ result.seen = group.first.seen)
        group.members aligned := by
  apply align_word_exact
  intro source present
  rw [group_has_exact_members found, List.mem_filter] at present
  exact present.2

/-- A chain's modes participate in its flat comparison word. They do not
turn into unchecked modes when a type term is refined. -/
def specShape : Spec → TypeTerm
  | .atom => IndependentTypeOutput.row [named "kept"]
  | .unchecked => IndependentTypeOutput.row [named "unchecked"]
  | .checked term => IndependentTypeOutput.row [named "checked", term]

def chainShape (chain : Chain) : TypeTerm :=
  IndependentTypeOutput.row [IndependentTypeOutput.row (chain.parameters.map specShape), specShape chain.range]

def sameChainIn (seen : List TypeTerm) (first second : Chain) : Bool :=
  VariantMatching.sameVariant (seen ++ [chainShape first]) (seen ++ [chainShape second])

def uniqueChains (seen : List TypeTerm) (chains : List Chain) : List Chain :=
  (List.FirstEquivalenceGroups.groups (sameChainIn seen) chains).map List.FirstEquivalenceGroups.Group.first

structure Ready where
  seen : List TypeTerm
  chains : List Chain

def ready (group : CandidateGroup) : Option Ready :=
  (alignWord group.first group.members).map fun aligned =>
    ⟨group.first.seen, uniqueChains group.first.seen (aligned.map Candidate.chain)⟩

theorem group_offers_a_continuation {candidates : List Candidate} {group : CandidateGroup}
    (found : group ∈ groups candidates) : ∃ branch,
      ready group = some branch ∧ branch.seen = group.first.seen ∧ branch.chains ≠ [] := by
  obtain ⟨aligned, executed, exactWord⟩ := every_group_aligns found
  have nonempty : aligned ≠ [] := by
    unfold List.FirstEquivalenceGroups.Group.members at exactWord
    cases exactWord
    exact List.cons_ne_nil _ _
  refine ⟨⟨group.first.seen, uniqueChains group.first.seen (aligned.map Candidate.chain)⟩,
    by simp only [ready, executed, Option.map_some], rfl, ?_⟩
  cases aligned with
  | nil => exact (nonempty rfl).elim
  | cons first rest => simp [uniqueChains, List.FirstEquivalenceGroups.groups]

/-- Reserve names above every caller variable in the supplied live terms.
Each copied occurrence then has its own disjoint namespace. -/
def freshFloor (live : List TypeTerm) : Nat := FiniteNameFloor.floor (σ := signature) id live

theorem below_floor {live : List TypeTerm} {name : Nat} (appears : VariantMatching.Occurs live name) :
    name < freshFloor live := by
  obtain ⟨term, member, used⟩ := appears
  exact FiniteNameFloor.below (σ := signature) (coordinate := id) member used

def copyFrom : Nat → List Candidate → List Candidate
  | _, [] => []
  | scope, first :: rest => first.copy scope :: copyFrom (scope + 1) rest

theorem copy_from_origin {base : Nat} {word : List Candidate} {copied : Candidate}
    (member : copied ∈ copyFrom base word) :
    ∃ scope, base ≤ scope ∧ ∃ original ∈ word, copied = original.copy scope := by
  induction word generalizing base with
  | nil => exact (List.not_mem_nil member).elim
  | cons first rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨base, Nat.le_refl _, first, List.mem_cons_self, rfl⟩
    · obtain ⟨scope, upper, original, found, rfl⟩ := ih later
      exact ⟨scope, by omega, original, List.mem_cons_of_mem _ found, rfl⟩

theorem copy_from_covers {base : Nat} {word : List Candidate} {original : Candidate} (member : original ∈ word) :
    ∃ scope, original.copy scope ∈ copyFrom base word := by
  induction word generalizing base with
  | nil => exact (List.not_mem_nil member).elim
  | cons first rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨base, List.mem_cons_self⟩
    · obtain ⟨scope, found⟩ := ih (base := base + 1) later
      exact ⟨scope, List.mem_cons_of_mem _ found⟩

theorem copied_payload_cannot_capture_a_caller_name {live : List TypeTerm} {word : List Candidate}
    {copied : Candidate} {name : Nat} (member : copied ∈ copyFrom (freshFloor live) word)
    (used : VariantMatching.Occurs copied.payload name) : ¬ VariantMatching.Occurs live name := by
  obtain ⟨scope, above, original, _, rfl⟩ := copy_from_origin member
  change VariantMatching.Occurs (original.map (rename (Nat.pair scope))).payload name at used
  rw [payload_map] at used
  have tagged := name_belongs_to_copy original.payload scope name used
  intro old
  have below := below_floor old
  have nameAtLeast := Nat.unpair_left_le name
  omega

def prepare (live : List TypeTerm) (candidates : List Candidate) : List Ready :=
  (groups (copyFrom (freshFloor live) candidates)).filterMap ready

theorem preparation_drops_no_group (live : List TypeTerm) (candidates : List Candidate) :
    (prepare live candidates).length = (groups (copyFrom (freshFloor live) candidates)).length := by
  apply Nat.le_antisymm (List.length_filterMap_le _ _)
  apply Nat.le_of_not_gt
  intro removed
  obtain ⟨group, present, absent⟩ := List.length_filterMap_lt_length_iff_exists.mp removed
  obtain ⟨branch, made, _, _⟩ := group_offers_a_continuation present
  rw [made] at absent
  cases absent

theorem preparation_keeps_each_argument_variant {live : List TypeTerm} {candidates : List Candidate}
    {original : Candidate} (present : original ∈ candidates) :
    ∃ branch ∈ prepare live candidates, VariantMatching.VariantBatch branch.seen original.seen := by
  obtain ⟨scope, copyPresent⟩ := copy_from_covers (base := freshFloor live) present
  obtain ⟨group, grouped, similar⟩ := List.FirstEquivalenceGroups.covered exact_seen _ copyPresent
  obtain ⟨branch, made, seen, _⟩ := group_offers_a_continuation grouped
  refine ⟨branch, List.mem_filterMap.mpr ⟨group, grouped, made⟩, ?_⟩
  rw [seen]
  exact ((same_seen_iff group.first (original.copy scope)).mp similar).trans (copy_is_joint_variant scope original).symm

/-- Join an independently copied representative back to the caller's live
tuple before entering a suffix, instead of replacing the caller's terms. -/
def rejoin (caller copied : List TypeTerm) : Option Bindings :=
  if caller.length = copied.length then unifyTotalStructural (caller.zip copied) else none

private theorem zip_readout {σ : LPSignature} (theta : Subst σ) (first second : List (Term σ))
    (lengths : first.length = second.length) (joint : Unifies theta (first.zip second)) :
    first.map theta.applyTerm = second.map theta.applyTerm := by
  induction first generalizing second with
  | nil => cases second <;> simp_all
  | cons head rest ih =>
    cases second with
    | nil => simp at lengths
    | cons here later =>
      simpa only [List.map_cons, List.cons.injEq] using
        And.intro (joint (head, here) List.mem_cons_self)
          (ih later (Nat.succ.inj lengths) (fun p present => joint p (List.mem_cons_of_mem _ present)))

theorem rejoin_exact {caller copied : List TypeTerm} {bindings : Bindings}
    (joined : rejoin caller copied = some bindings) :
    caller.map bindings.applyTerm = copied.map bindings.applyTerm := by
  by_cases lengths : caller.length = copied.length
  · have known : unifyTotal (caller.zip copied) = some bindings := by
      simpa [rejoin, lengths, unifyTotalStructural_eq_unifyTotal (σ := signature)] using joined
    exact zip_readout bindings caller copied lengths (unifyTotal_sound _ _ known)
  · simp [rejoin, lengths] at joined

structure Entered where
  instantiation : Bindings
  branch : Ready

/-- Reuse the actual join in the continuation. Replacing the current
tuple without using its bindings would lose a caller variable shared with
an unvisited argument position. -/
def enter (caller : List TypeTerm) (ready : Ready) : Option Entered :=
  (rejoin caller ready.seen).map fun joined =>
    ⟨joined, ⟨ready.seen.map joined.applyTerm, ready.chains.map (Chain.map joined.applyTerm)⟩⟩

theorem enter_threads_caller {caller : List TypeTerm} {ready : Ready} {entered : Entered}
    (execution : enter caller ready = some entered) :
    caller.map entered.instantiation.applyTerm = entered.branch.seen ∧
      entered.branch.chains = ready.chains.map (Chain.map entered.instantiation.applyTerm) := by
  unfold enter at execution
  cases joined : rejoin caller ready.seen with
  | none => simp [joined] at execution
  | some bindings =>
    simp only [joined, Option.map_some, Option.some.injEq] at execution
    subst entered
    exact ⟨rejoin_exact joined, rfl⟩

end Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenChains
