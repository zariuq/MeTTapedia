module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenChains
public import Mettapedia.Logic.ConstraintTypes.TraceAnswers

/-! Publication groups type witnesses to one result occurrence. A producer
or body occurrence is not itself put in a global variant table. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenOutput

open Mettapedia.Logic.LP
open Mettapedia.Logic.ConstraintTypes (Trace)
open IntrinsicTypeFacts (signature TypeTerm)
open MainlineOpenTypeGuard (Bindings Query Chain Spec ground valueMatches)

structure Reply where
  value : TypeTerm
  seen : List TypeTerm

def Reply.map (f : TypeTerm → TypeTerm) (reply : Reply) : Reply := ⟨f reply.value, reply.seen.map f⟩
def Reply.tuple (reply : Reply) : List TypeTerm := reply.value :: reply.seen
def Reply.isClosed (reply : Reply) : Bool := reply.tuple.all ground

def needsCheck (entry : List Chain) : Bool :=
  entry.any fun chain => match chain.range with | .checked _ => true | _ => false

abbrev ReplyOffers (Fault : Type) := Trace Reply Fault Empty

def offers {World Fault : Type} (type metatype : Query World Fault) (world : World)
    (live : List TypeTerm) (body : Reply) :
    List Chain → ReplyOffers Fault
  | [] => .done
  | chain :: rest =>
    ((valueMatches type metatype world (live ++ body.tuple ++ [MainlineOpenChains.chainShape chain]) body.value chain.range).map
      fun bindings => body.map bindings.applyTerm).append (offers type metatype world live body rest)

def sameReply (first second : Reply) : Bool := VariantMatching.sameVariant first.tuple second.tuple

theorem same_reply_iff (first second : Reply) : sameReply first second = true ↔
    VariantMatching.VariantBatch first.tuple second.tuple :=
  VariantMatching.same_variant_iff first.tuple second.tuple

theorem exact_reply : List.FirstEquivalenceGroups.Exact sameReply :=
  ⟨fun reply => (same_reply_iff reply reply).mpr (.refl reply.tuple),
    fun {first second} same => (same_reply_iff second first).mpr ((same_reply_iff first second).mp same).symm,
    fun {first second third} left right => (same_reply_iff first third).mpr
      (((same_reply_iff first second).mp left).trans ((same_reply_iff second third).mp right))⟩

def variants (answers : List Reply) : List Reply :=
  (List.FirstEquivalenceGroups.groups sameReply answers).map List.FirstEquivalenceGroups.Group.first

theorem every_witness_has_a_representative {answers : List Reply} {answer : Reply} (present : answer ∈ answers) :
    ∃ representative ∈ variants answers, VariantMatching.VariantBatch representative.tuple answer.tuple := by
  obtain ⟨group, found, same⟩ := List.FirstEquivalenceGroups.covered exact_reply answers present
  exact ⟨group.first, List.mem_map.mpr ⟨group, found, rfl⟩, (same_reply_iff group.first answer).mp same⟩

theorem representatives_are_actual_witnesses {answers : List Reply} {representative : Reply}
    (present : representative ∈ variants answers) : representative ∈ answers := by
  obtain ⟨group, found, rfl⟩ := List.mem_map.mp present
  exact List.FirstEquivalenceGroups.first_occurs found

theorem distinct_variants (answers : List Reply) :
    (variants answers).Pairwise (fun x y => ¬ VariantMatching.VariantBatch (σ := signature) x.tuple y.tuple) := by
  unfold variants
  rw [List.pairwise_map]
  apply (List.FirstEquivalenceGroups.distinct_groups sameReply answers).imp
  intro left right distinct same
  rw [(same_reply_iff left.first right.first).mpr same] at distinct
  cases distinct

/-- A ground output asks only whether a successful type witness exists.
The open `findall` path releases variants only after its finite search has
completed. Faults and unfinished searches aren't completed empty groups. -/
def publish {Fault Effect : Type} (check : Bool) (body : Reply) (candidates : ReplyOffers Fault) :
    Trace Reply Fault Effect :=
  if !check then .answer body .done
  else if body.isClosed then
    match candidates with
    | .done => .done
    | .answer _ _ => .answer body .done
    | .fault error => .fault error
    | .effect impossible _ => nomatch impossible
  else
    match candidates.terminalFault with
    | some error => .fault error
    | none => Trace.ofAnswers (variants candidates.answers)

theorem closed_publishes_the_original_occurrence {Fault Effect : Type} {body witness : Reply}
    (closed : body.isClosed = true) (rest : ReplyOffers Fault) :
    (publish true body (.answer witness rest) : Trace Reply Fault Effect) = .answer body .done := by
  simp [publish, closed]

theorem open_publication_requires_completion {Fault Effect : Type} {body : Reply}
    (openTerm : body.isClosed = false) (candidates : ReplyOffers Fault)
    {failure : Fault} (stopped : candidates.terminalFault = some failure) :
    (publish true body candidates : Trace Reply Fault Effect) = .fault failure := by
  simp [publish, openTerm, stopped]

def publishEach {World Fault Effect : Type} (type metatype : Query World Fault) (entry : List Chain) (live : List TypeTerm)
    (body : Trace (Reply × World × List Chain) Fault Effect) : Trace Reply Fault Effect :=
  body.bind fun (answer, reached, surviving) =>
    publish (needsCheck entry) answer (offers type metatype reached live answer surviving)

theorem duplicate_body_occurrences_are_not_grouped {World Fault Effect : Type} (type metatype : Query World Fault)
    (entry : List Chain) (live : List TypeTerm) (answer : Reply) (world : World) (surviving : List Chain) :
    let body : Trace (Reply × World × List Chain) Fault Effect :=
      .answer (answer, world, surviving) (.answer (answer, world, surviving) .done)
    let checked := publish (Effect := Effect) (needsCheck entry) answer (offers type metatype world live answer surviving)
    publishEach type metatype entry live body = checked.append checked := by
  simp [publishEach, Trace.bind, Trace.append_done]

end Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenOutput
