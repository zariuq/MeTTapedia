module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.Rows

/-!
# Certified finite answers to decoded condition calls

The existing condition machine instantiates an argument list before reading the port. A
finite table supplies a point only for an equal port and argument list. The certificate
licenses every offered point; unlisted points have not been proved absent.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.FinitePortQueries

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Condition Relations groundRow relationGraph)
open RuleSyntax.Presentation.Schematic (inst inst_groundPart groundPart toTerm)
open RuleSyntax.ComputedConditions (RuleWithCondition callRow rows groundRow_inj inst_row
  RelationStep rewritesBy_relations_iff readsBag_forward_determined)
open Rows (Bindings matcher semantics answers)
open Mettapedia.Machines.TIsa.Derivation (Store publish)

local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm
local instance : Inhabited RTm := ⟨.var 0⟩

structure Offer (licensed : Relations) where
  port : Nat
  arguments : List Expr
  reply : Expr
  allowed : licensed port arguments reply

def Offer.point {licensed : Relations} (result : Offer licensed) : Expr :=
  groundRow result.port result.arguments result.reply

def collect {licensed : Relations} (all : List (Offer licensed)) (port : Nat) (arguments : List Expr) : List Expr :=
  (all.filter fun item => item.port == port && item.arguments == arguments).map Offer.point

def enumerate {licensed : Relations} (all : List (Offer licensed)) (c : Condition Nat RTm) (θ : Bindings) : List Expr :=
  match c.arguments.mapM (matcher.instantiate θ) with
  | none => []
  | some arguments => collect all c.name arguments

theorem mem_collect {licensed : Relations} (all : List (Offer licensed)) (port : Nat) (arguments : List Expr) (point : Expr) :
    point ∈ collect all port arguments ↔
      ∃ entry ∈ all, entry.port = port ∧ entry.arguments = arguments ∧ point = entry.point := by
  simp only [collect, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨entry, ⟨present, samePort, sameArgs⟩, rfl⟩
    exact ⟨entry, present, samePort, sameArgs, rfl⟩
  · rintro ⟨entry, present, samePort, sameArgs, rfl⟩
    exact ⟨entry, ⟨present, samePort, sameArgs⟩, rfl⟩

theorem enumerate_sound {licensed : Relations} (all : List (Offer licensed)) :
    Sound semantics (answers (enumerate all)) (relationGraph licensed) := by
  intro c θ point offered
  change point ∈ enumerate all c θ at offered
  unfold enumerate at offered
  split at offered
  · cases offered
  · obtain ⟨entry, _, _, _, rfl⟩ := (mem_collect all _ _ point).mp offered
    exact ⟨entry.port, entry.arguments, entry.reply, entry.allowed, rfl⟩

theorem missing_read_declines {licensed : Relations} (all : List (Offer licensed)) (c : Condition Nat RTm) (θ : Bindings)
    (noInput : c.arguments.mapM (matcher.instantiate θ) = none) : enumerate all c θ = [] := by
  simp only [enumerate, noInput]

/-- Use only for a relational port whose points do not count separate proofs of the same
reply. In particular this does not remove occurrences inside a reply's ordered batch. -/
def distinctPoints {licensed : Relations} (all : List (Offer licensed)) (c : Condition Nat RTm) (θ : Bindings) : List Expr :=
  (enumerate all c θ).dedup

theorem distinctPoints_sound {licensed : Relations} (all : List (Offer licensed)) :
    Sound semantics (answers (distinctPoints all)) (relationGraph licensed) := by
  intro c θ point present
  exact enumerate_sound all c θ point (List.mem_dedup.mp present)

/-- The finite table itself determines a relation, independently of how many
other points its authority could supply. -/
def listedRelation {licensed : Relations} (all : List (Offer licensed)) : Relations :=
  fun port args result => ∃ entry ∈ all, port = entry.port ∧ args = entry.arguments ∧ result = entry.reply

/-- Encode a finite list of replies to one request. The certificate concerns each listed
reply; an incomplete list remains a valid provider for its own firings. -/
def forRequest {licensed : Relations} (port : Nat) (arguments replies : List Expr)
    (valid : ∀ reply ∈ replies, licensed port arguments reply) : List (Offer licensed) :=
  replies.attach.map fun reply => ⟨port, arguments, reply.val, valid reply.val reply.property⟩

theorem listed_forRequest {licensed : Relations} (port : Nat) (arguments replies : List Expr)
    (valid : ∀ reply ∈ replies, licensed port arguments reply) (askedPort : Nat) (asked : List Expr) (reply : Expr) :
    listedRelation (forRequest port arguments replies valid) askedPort asked reply ↔
      askedPort = port ∧ asked = arguments ∧ reply ∈ replies := by
  constructor
  · rintro ⟨entry, present, number, argumentsEq, answerEq⟩
    obtain ⟨candidate, _, rfl⟩ := List.mem_map.mp present
    exact ⟨number, argumentsEq, answerEq ▸ candidate.property⟩
  · rintro ⟨portEq, argumentsEq, chosen⟩
    let entry : Offer licensed := ⟨port, arguments, reply, valid reply chosen⟩
    exact ⟨entry, List.mem_map.mpr ⟨⟨reply, chosen⟩, List.mem_attach _ _, rfl⟩, portEq, argumentsEq, rfl⟩

theorem listed_append {licensed : Relations} (first second : List (Offer licensed))
    (port : Nat) (arguments : List Expr) (reply : Expr) :
    listedRelation (first ++ second) port arguments reply ↔
      listedRelation first port arguments reply ∨ listedRelation second port arguments reply := by
  constructor
  · rintro ⟨entry, inside, exactPort, exactArgs, exactReply⟩
    rcases List.mem_append.mp inside with earlier | later
    · exact Or.inl ⟨entry, earlier, exactPort, exactArgs, exactReply⟩
    · exact Or.inr ⟨entry, later, exactPort, exactArgs, exactReply⟩
  · rintro (⟨entry, inside, exactPort, exactArgs, exactReply⟩ | ⟨entry, inside, exactPort, exactArgs, exactReply⟩)
    · exact ⟨entry, List.mem_append_left _ inside, exactPort, exactArgs, exactReply⟩
    · exact ⟨entry, List.mem_append_right _ inside, exactPort, exactArgs, exactReply⟩

/-- Listing a port's slice lets matching do the rest. This path can also serve
an instruction whose argument terms are not yet fully instantiated. -/
def portPoints {licensed : Relations} (all : List (Offer licensed)) (c : Condition Nat RTm) (_ : Bindings) : List Expr :=
  (all.filter fun entry => entry.port == c.name).map Offer.point

theorem portPoints_sound {licensed : Relations} (all : List (Offer licensed)) :
    Sound semantics (answers (portPoints all)) (relationGraph licensed) := by
  intro c bindings point listed
  obtain ⟨entry, _, rfl⟩ := List.mem_map.mp listed
  exact ⟨entry.port, entry.arguments, entry.reply, entry.allowed, rfl⟩

theorem portPoints_complete {licensed : Relations} (all : List (Offer licensed))
    (rules : List (RuleWithCondition Nat RTm)) (store : Store Expr) :
    CompleteAt semantics (answers (portPoints all)) (relationGraph (listedRelation all)) rules store := by
  intro rule _ take read afterTake afterRead _ _ took readThem earlier later c conditions values reached previous valid
    point inGraph matching
  change toTerm point ∈ relationGraph (listedRelation all) at inGraph
  obtain ⟨name, args, value, ⟨entry, inside, rfl, rfl, rfl⟩, onGraph⟩ := inGraph
  obtain ⟨bindings, hit⟩ := Option.isSome_iff_exists.mp matching
  obtain ⟨σ, denotation⟩ := semantics.extend_inhabited _ _ _ _ hit
  have computed := ((semantics.extend_iff _ _ _ _).mp ⟨bindings, hit, denotation⟩).2
  change σ.applyTerm (callRow rows c) = toTerm point at computed
  have same := (inst_groundPart σ _ _ (computed.trans onGraph)).1
  change inst (groundPart σ) (rows.row c.name c.arguments c.value) =
    groundRow entry.port entry.arguments entry.reply at same
  rw [inst_row] at same
  have atPort : entry.port = c.name := (groundRow_inj same).1.symm
  have pointEq : point = entry.point := (semantics.reflects _ _).mp onGraph
  exact List.mem_map.mpr ⟨entry, List.mem_filter.mpr ⟨inside, beq_iff_eq.mpr atPort⟩, pointEq.symm⟩

/-- A rule step using the listed relation has an actual firing, not just an
authorized answer in isolation. The shared matcher constructs the publication. -/
theorem realizes_listed_step {licensed : Relations} (all : List (Offer licensed))
    {rules : List (RuleWithCondition Nat RTm)} (fragment : Rows.Fragment rules) {s : Store Expr}
    (ok : s.WellFormed) {ρ : RuleWithCondition Nat RTm} (included : ρ ∈ rules) {after : Multiset Expr}
    (logical : RelationStep (listedRelation all) ρ (Rows.bagOf s) after) :
    ∃ next, Fires matcher (answers (portPoints all)) rules s next ∧ Rows.bagOf next = after := by
  have rewrites := (rewritesBy_relations_iff (R := listedRelation all) (P := {ρ | ρ ∈ rules})).mpr
    ⟨ρ, included, logical⟩
  obtain ⟨r, member, rewrite⟩ := rewrites
  obtain ⟨firing, admitted, _, read⟩ := readsBag_forward_determined member (Rows.positive fragment _ member)
    (Rows.readsBag_state s ok.1) rewrite
  obtain ⟨rule, matched, _, found, _, _, _, madeLength, readAs⟩ := conditionFiring_of_admits rules s ok.1
    (Rows.ground (listedRelation all)) (portPoints_complete all rules s)
    (fun r inside => Rows.rangeRestricted (portPoints all) r (fragment.noCollect r inside) (fragment.restricted r inside))
    firing admitted
  refine ⟨publish s matched.base, (fires_iff matcher (answers (portPoints all)) rules s _).mpr
    ⟨(rule, matched), found, rfl⟩, ?_⟩
  have same := Rows.bag_eq_of_readsAs readAs read
  rw [Rows.bagOf_publishWith _ _ _ madeLength.symm] at same
  exact same.symm

end Mettapedia.Machines.TIsa.Derivation.Conditions.FinitePortQueries
