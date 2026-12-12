module

public import Mettapedia.Languages.ProcessCalculi.MORK.VariantReadout
public import Mettapedia.Logic.ConstraintTypes.TraceAnswers
public import Mathlib.Data.List.Sigma

/-!
# Variant fibres local to one PeTTa answer occurrence

Open guards may produce different instantiations of the seen arguments.
Group the witnesses of one producer occurrence by the joint instantiated
tuple. The first representative is retained, as is every witness in its
fibre. Neither a canonical label nor a representative erases the original
substitution. Transport of the witnesses to a representative is separate
from partitioning them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGroupedVariants

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK
open Mettapedia.Logic.ConstraintTypes (Trace)

variable {Key Value Witness Input Output Fault Effect : Type}

structure Fibre (Key Value Witness : Type) where
  key : Key
  first : Value
  members : List (Value × Witness)

def indexed (ofValue : Value → Key) (candidates : List (Value × Witness)) :
    List (Sigma (fun _ : Key => Value)) :=
  candidates.map fun choice => Sigma.mk (ofValue choice.1) choice.1

def groups [DecidableEq Key] (ofValue : Value → Key) (candidates : List (Value × Witness)) :
    List (Fibre Key Value Witness) :=
  (indexed ofValue candidates).dedupKeys.map fun entry =>
    ⟨entry.1, entry.2, candidates.filter (fun value => ofValue value.1 == entry.1)⟩

theorem groups_keys [DecidableEq Key] (ofValue : Value → Key) (candidates : List (Value × Witness)) :
    (groups ofValue candidates).map Fibre.key = (indexed ofValue candidates).dedupKeys.keys := by
  simp [groups, List.keys, Function.comp_def]

theorem groups_nodup [DecidableEq Key] (ofValue : Value → Key) (candidates : List (Value × Witness)) :
    ((groups ofValue candidates).map Fibre.key).Nodup := by
  rw [groups_keys]
  exact List.nodupKeys_dedupKeys _

theorem groups_keys_iff [DecidableEq Key] (ofValue : Value → Key)
    (candidates : List (Value × Witness)) (key : Key) :
    key ∈ (groups ofValue candidates).map Fibre.key ↔
      ∃ choice ∈ candidates, ofValue choice.1 = key := by
  rw [groups_keys, ← List.dlookup_isSome, List.dlookup_dedupKeys, List.dlookup_isSome]
  simp [indexed, List.keys, Function.comp_def, List.mem_map]

/-- The key is present once, but the fibre keeps even coincident witness
occurrences: no deduplication is applied to its payload. -/
theorem membership_fibre [DecidableEq Key] {ofValue : Value → Key}
    {candidates : List (Value × Witness)} {group : Fibre Key Value Witness}
    (grouped : group ∈ groups ofValue candidates) :
    group.members = candidates.filter (fun choice => ofValue choice.1 == group.key) ∧
      (indexed ofValue candidates).dlookup group.key = some group.first := by
  obtain ⟨⟨key, first⟩, present, rfl⟩ := List.mem_map.mp grouped
  have d := List.mem_dlookup (List.nodupKeys_dedupKeys (indexed ofValue candidates)) present
  exact ⟨rfl, by simpa only [List.dlookup_dedupKeys, Option.mem_def] using d⟩

theorem representative_in_fibre [DecidableEq Key] {ofValue : Value → Key}
    {candidates : List (Value × Witness)} {group : Fibre Key Value Witness}
    (grouped : group ∈ groups ofValue candidates) :
    ofValue group.first = group.key ∧ ∃ witness, (group.first,witness) ∈ group.members := by
  obtain ⟨fibre, firstSeen⟩ := membership_fibre grouped
  have member := List.of_mem_dlookup (by simpa only [Option.mem_def] using firstSeen)
  obtain ⟨⟨value,witness⟩, found, equal⟩ := List.mem_map.mp member
  obtain ⟨keyEquals, rfl⟩ := Sigma.mk.inj_iff.mp equal
  refine ⟨keyEquals,witness,?_⟩
  rw [fibre, List.mem_filter]
  exact ⟨found, by simpa using keyEquals⟩

theorem fibre_member_key [DecidableEq Key] {ofValue : Value → Key}
    {candidates : List (Value × Witness)} {group : Fibre Key Value Witness} {value : Value} {witness : Witness}
    (grouped : group ∈ groups ofValue candidates) (found : (value,witness) ∈ group.members) :
    ofValue value = ofValue group.first := by
  rw [(membership_fibre grouped).1, List.mem_filter] at found
  exact (eq_of_beq found.2).trans (representative_in_fibre grouped).1.symm

/-- A closed result has no new binding variant. Zero matching witnesses
reject it; any positive number gives exactly its one original occurrence. -/
theorem closed_fibre (value : Value) (witnesses : List Witness) :
    (groups (fun _ : Value => ()) (witnesses.map (value, ·))).map Fibre.first =
      if witnesses.isEmpty then [] else [value] := by
  cases witnesses with
  | nil => rfl
  | cons first rest =>
      let candidates := (first :: rest).map (value, ·)
      have keyMem : () ∈ (groups (fun _ : Value => ()) candidates).map Fibre.key :=
        (groups_keys_iff _ _ _).mpr ⟨(value,first), by simp [candidates], rfl⟩
      cases h : groups (fun _ : Value => ()) candidates with
      | nil => simp [h] at keyMem
      | cons group more =>
          have nd := groups_nodup (fun _ : Value => ()) candidates
          rw [h, List.map_cons, List.nodup_cons] at nd
          have noMore : more = [] := by
            cases more with
            | nil => rfl
            | cons next tail =>
                exact (nd.1 (by simp [Subsingleton.elim group.key next.key])).elim
          have available : group ∈ groups (fun _ : Value => ()) candidates := by rw [h]; exact List.mem_cons_self
          have original := (membership_fibre available).2
          have firstSeen : (indexed (fun _ : Value => ()) candidates).dlookup group.key = some value := by
            cases group.key
            simp [indexed, candidates]
          have same := Option.some.inj (original.symm.trans firstSeen)
          simp [noMore,same]

/-- The key takes the whole tuple's sharing pattern at once. Normalizing
the arguments individually would erase correlations between slots. -/
def inputs {Chain : Type} (candidates : List (List Atom × Chain)) :
    List (Fibre (List Atom) (List Atom) Chain) :=
  groups VariantReadout.joint candidates

structure Reply where
  arguments : List Atom
  value : Atom

def replyKey (reply : Reply) : List Atom := VariantReadout.joint (reply.value :: reply.arguments)

theorem reply_key_exact (first second : Reply) :
    replyKey first = replyKey second ↔
      AtomRenaming.Variant (.expression (first.value :: first.arguments))
        (.expression (second.value :: second.arguments)) :=
  VariantReadout.joint_equal_iff_variant _ _

def outputs {Chain : Type} (candidates : List (Reply × Chain)) :
    List (Fibre (List Atom) Reply Chain) :=
  groups replyKey candidates

/-- A later witness can be transported by a joint finite renaming to the
representative. The same renaming must handle its arguments and result. -/
theorem output_member_variant {Chain : Type} {candidates : List (Reply × Chain)}
    {group : Fibre (List Atom) Reply Chain} {reply : Reply} {chain : Chain}
    (grouped : group ∈ outputs candidates) (within : (reply,chain) ∈ group.members) :
    AtomRenaming.Variant (.expression (reply.value :: reply.arguments))
      (.expression (group.first.value :: group.first.arguments)) :=
  (reply_key_exact _ _).mp (fibre_member_key grouped within)

/-- The finite query is local to one produced answer. In particular, two
equal producer answers are not looked up and combined as one occurrence. -/
def perOccurrence (producer : Trace Input Fault Effect) (reply : Input → List Output) :
    Trace Output Fault Effect :=
  producer.bind fun occurrence => Trace.ofAnswers (reply occurrence)

theorem filter_is_single_variant (producer : Trace Input Fault Effect) (test : Input → Bool) :
    producer.filter test = perOccurrence producer (fun occurrence => if test occurrence then [occurrence] else []) := by
  induction producer with
  | done | fault _ => rfl
  | answer value rest ih =>
      cases accepts : test value <;>
        simp [Trace.filter, perOccurrence, Trace.bind, accepts, Trace.ofAnswers, Trace.append, ih]
  | effect _ _ ih => simp [Trace.filter, perOccurrence, Trace.bind, ih]

theorem per_occurrence_answers (producer : Trace Input Fault Effect) (reply : Input → List Output) :
    (perOccurrence producer reply).answers = producer.answers.flatMap reply := by
  induction producer with
  | done | fault _ => rfl
  | answer value rest ih =>
      rw [show (perOccurrence (.answer value rest) reply).answers =
        ((Trace.ofAnswers (reply value)).append (perOccurrence rest reply)).answers from rfl,
        Trace.answers_append_ofAnswers, ih]
      rfl
  | effect event rest ih => exact ih

theorem per_occurrence_effects_and_fault (producer : Trace Input Fault Effect) (reply : Input → List Output) :
    (perOccurrence producer reply).effects = producer.effects ∧
      (perOccurrence producer reply).terminalFault = producer.terminalFault := by
  induction producer with
  | done | fault _ => exact ⟨rfl,rfl⟩
  | answer value rest ih =>
      change (((Trace.ofAnswers (reply value)).append (perOccurrence rest reply)).effects = _) ∧
        (((Trace.ofAnswers (reply value)).append (perOccurrence rest reply)).terminalFault = _)
      rw [Trace.effects_append_ofAnswers, Trace.fault_append_ofAnswers]
      exact ih
  | effect event rest ih =>
      exact ⟨congrArg (List.cons event) ih.1, ih.2⟩

#print axioms groups_nodup
#print axioms groups_keys_iff
#print axioms membership_fibre
#print axioms representative_in_fibre
#print axioms closed_fibre
#print axioms reply_key_exact
#print axioms output_member_variant
#print axioms per_occurrence_answers
#print axioms per_occurrence_effects_and_fault

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGroupedVariants
