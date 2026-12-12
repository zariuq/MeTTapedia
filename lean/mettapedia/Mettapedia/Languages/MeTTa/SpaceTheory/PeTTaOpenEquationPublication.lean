module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationResume
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaAddressedEquationBranch
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RetainedTransferPublication

/-!
# Addressed publication of a retained open PeTTa branch

A source entry certifies an ordered clause word once. At resumption the
head of its remaining suffix provides the original opening. The reached
store provides demand and authority; the original pin is not a guest
declaration. Publication updates only the selected continuation part.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Machines.ReadOnlyQuery (run)
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains RuleDomains.Interchange RuleDomains.ClosedValues
open PeTTaOpenEquationOrigins (Location View Opening select queued enter)
open PeTTaAddressedEquationBranch (atomCode)
open Unifying (Answer Configuration Transition)
open ConfigurationEncoding (index bindingsData)

/-- The client uses a live-unique activation number within its owner.
Neither this pair nor an emitted ordinal substitutes for the facet
and attempted use of the particular original opening. -/
abbrev Lookup := Nat × Nat

structure Citation where
  lookup : Lookup
  emitted : Nat
  location : Location
  use : Nat
  deriving DecidableEq, Repr

structure Entry where
  lookup : Lookup
  view : View
  head : String
  actual : List Atom
  bindings : Subst
  base : Nat
  word : List Opening
  original : select bindings actual base (view.candidates head actual.length) = some word

structure Cut (e : Entry) where
  emitted : Nat
  opening : Opening
  tail : List Opening
  rest : e.word.drop emitted = opening::tail
  earned : List Answer

theorem Cut.in_original {e : Entry} (c : Cut e) : c.opening ∈ e.word := by
  apply List.mem_of_mem_drop (i:=c.emitted)
  simp [c.rest]

/-- The selected opening cites the original facet and raw public
address or private code slot, not the reached program at that index. -/
theorem Cut.source {e : Entry} (c : Cut e) :
    (match c.opening.occurrence.location with
     | .installed i => e.view.installed[i]? = some c.opening.occurrence.schema
     | .stored i => ∃ a, e.view.atoms[i]? = some a ∧
                         PeTTaPresentation.readEquation a = some c.opening.occurrence.schema) ∧
    e.base ≤ c.opening.use ∧ c.opening.use < e.base + (e.view.candidates e.head e.actual.length).length := by
  have pair := (PeTTaOpenEquationOrigins.original e.original c.in_original).1
  obtain ⟨_,_,stored⟩ := List.mem_zipIdx pair
  have inGroup : c.opening.occurrence ∈ e.view.candidates e.head e.actual.length :=
    stored.symm ▸ List.getElem_mem ..
  exact ⟨PeTTaOpenEquationOrigins.stored_at (List.mem_filter.mp inGroup).1,
    PeTTaOpenEquationOrigins.use_range e.original c.in_original⟩

def Cut.allocated {e : Entry} (_c : Cut e) (reached : Configuration) : Prop :=
  e.base + (e.view.candidates e.head e.actual.length).length ≤ reached.uses

instance {e : Entry} (c : Cut e) (reached : Configuration) : Decidable (c.allocated reached) :=
  inferInstanceAs (Decidable (_ ≤ reached.uses))

/-- The local part transferred at this boundary. The outer caller
frames and world stay with the reached configuration. No copy of
that world is needed in the receipt. -/
structure Packet where
  lookup : Lookup
  emitted : Nat
  supply : Nat
  first : Opening
  tail : List Opening
  earned : List Answer

def Packet.cite (p : Packet) : Citation := ⟨p.lookup,p.emitted,p.first.occurrence.location,p.first.use⟩

def Cut.packet {e : Entry} (cut : Cut e) (reached : Configuration) : Packet :=
  ⟨e.lookup,cut.emitted,reached.uses,cut.opening,cut.tail,cut.earned⟩

def nested (tag : String) (fields : List Atom) : Atom := .expression (.symbol tag::fields)

def locationData : Location → Atom
  | .installed i => nested "installed" [index i]
  | .stored i => nested "stored" [index i]

private theorem index_injective : Function.Injective index := by
  intro u v same
  simpa using congrArg ConfigurationEncoding.readIndex same

private theorem bindings_injective : Function.Injective bindingsData := by
  intro a b same
  simpa using congrArg ConfigurationEncoding.readBindings same

private theorem schema_injective : Function.Injective SpaceSemantics.Equation.toAtom := by
  intro a b same
  simpa using congrArg LiveEquations.equationOfRow same

theorem location_injective : Function.Injective locationData := by
  intro a b same
  cases a <;> cases b <;> simp [locationData,nested,index_injective.eq_iff] at same ⊢ <;> exact same

def openingData (o : Opening) : Atom :=
  nested "opening" [locationData o.occurrence.location,index o.use,
    o.occurrence.schema.toAtom,bindingsData o.bindings]

theorem opening_injective : Function.Injective openingData := by
  rintro ⟨⟨a,e⟩,i,b⟩ ⟨⟨a',e'⟩,i',b'⟩ same
  simp [openingData,nested,location_injective.eq_iff,index_injective.eq_iff,
    schema_injective.eq_iff,bindings_injective.eq_iff] at same
  rcases same with ⟨rfl,rfl,rfl,rfl⟩
  rfl

def answerData (a : Answer) := nested "answer" [a.value, bindingsData a.bindings]

private theorem answer_injective : Function.Injective answerData := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ same
  simp [answerData,nested,bindings_injective.eq_iff] at same
  obtain ⟨rfl,rfl⟩ := same
  rfl

private theorem atom_injective : Function.Injective atomCode :=
  Mettapedia.GSLT.Compilation.EvaluationMetagraphValues.tree_injective.comp
    Mettapedia.Languages.MeTTa.OSLFCore.Bridge.GroundData.encode_injective

def Packet.data (opened : Bool) (p : Packet) :=
  nested (if opened then "opened" else "pending")
    [index p.lookup.1, index p.lookup.2, index p.emitted, index p.supply, openingData p.first,
      .expression (p.tail.map openingData), .expression (p.earned.map answerData)]

def Packet.code (opened : Bool) (p : Packet) := atomCode (p.data opened)

def Packet.receipt (p : Packet) :=
  atomCode (nested "retained" [index p.lookup.1,index p.lookup.2,index p.emitted,openingData p.first])

/-- Even equal bodies cannot interchange their source owner, scope,
bindings or unopened continuations in a live control packet. -/
theorem packet_exact {a b : Packet} {p q : Bool} :
    a.code p = b.code q ↔ p = q ∧ a=b := by
  constructor
  · intro same
    have read := atom_injective same
    rcases a with ⟨⟨owner,serial⟩,n,i,x,xs,earned⟩
    rcases b with ⟨⟨owner',serial'⟩,n',i',x',xs',earned'⟩
    cases p <;> cases q <;>
      simp [Packet.data,nested,index_injective.eq_iff,opening_injective.eq_iff,
        (List.map_injective_iff.mpr opening_injective).eq_iff,
        (List.map_injective_iff.mpr answer_injective).eq_iff] at read ⊢ <;> tauto
  · rintro ⟨rfl,rfl⟩
    rfl

/-- The pin attests the qualified occurrence and actual unifier. It
does not carry the writer's answer or the reached use counter. -/
theorem receipt_exact {a b : Packet} :
    a.receipt = b.receipt ↔ a.cite = b.cite ∧ a.first = b.first := by
  constructor
  · intro same
    have read := atom_injective same
    simp [nested,index_injective.eq_iff,opening_injective.eq_iff] at read
    obtain ⟨one,two,emitted,first⟩ := read
    have id : a.lookup=b.lookup := Prod.ext one two
    exact ⟨by simp [Packet.cite,id,emitted,first],first⟩
  · rintro ⟨cite,body⟩
    have id := congrArg Citation.lookup cite
    have emitted := congrArg Citation.emitted cite
    change a.lookup=b.lookup at id
    change a.emitted=b.emitted at emitted
    simp [Packet.receipt,id,emitted,body]

/-- Establish the original entry from the actual source named-call
boundary, not from an offer inferred from the current store. -/
theorem Entry.named_issued (e : Entry) (registry : SpaceSemantics.Program) (source : Configuration)
    (held : List Atom) (i : Nat)
    (view : e.view = View.current source) (base : e.base = source.uses)
    (actual : e.actual = held.map (Unifying.resolve e.bindings))
    (site : source.control = .arguments e.bindings (.function e.head) [] held i)
    (io : Eval.ioHead e.head = false) (notRemove : e.head ≠ "remove-atom")
    (lib : StdLib.known e.head = false)
    (admitted : held.length ∈ Eval.arities (Unifying.codeRegistry registry source.privateCode) e.head) :
    Transition registry source {source with
      control := .sequence (e.word.map Opening.control) []
      uses := source.uses+(e.view.candidates e.head e.actual.length).length} := by
  have ran := e.original
  rw [view,base,actual,List.length_map] at ran
  rw [view,actual,List.length_map]
  exact PeTTaOpenEquationOrigins.named_capture registry source e.head e.bindings held i
    site io notRemove lib admitted e.word ran

theorem Entry.dynamic_issued (e : Entry) (registry : SpaceSemantics.Program) (source : Configuration)
    (callee : Atom) (supplied : List Atom)
    (view : e.view = View.current source) (base : e.base = source.uses)
    (actual : e.actual = supplied.map (Unifying.resolve e.bindings))
    (site : source.control = .dynamic e.bindings callee supplied)
    (resolved : Unifying.resolve e.bindings callee = .symbol e.head)
    (native : (Eval.ioHead e.head || StdLib.known e.head) = false)
    (registered : (Unifying.codeEquations source.state source.privateCode).any (·.head == e.head) = true)
    (admitted : supplied.length ∈ Eval.arities
      (Unifying.runtimeRegistry registry source.state source.privateCode) e.head) :
    Transition registry source {source with
      control := .sequence (e.word.map Opening.control) []
      uses := source.uses+(e.view.candidates e.head e.actual.length).length
      frames := .dynamicCall :: source.frames} := by
  have ran := e.original
  rw [view,base,actual,List.length_map] at ran
  rw [view,actual,List.length_map]
  exact PeTTaOpenEquationOrigins.dynamic_capture registry source e.head e.bindings callee supplied
    site resolved native registered admitted e.word ran

variable {C : Type}
local instance : DecidableEq Tree := Ground.structuralEq

def Cut.plan {e : Entry} (cut : Cut e) (reached : Configuration) (pin : Nat) (dst : Address Nat)
    (strategy : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → StrategyReads.Q Nat Bool) :=
  let p := cut.packet reached
  LiveAddressed.Transfer.retained p.receipt (p.code false) (p.code true) pin dst strategy writer

/-- An invalid citation or exhausted supply cannot publish. A live
refusal after a valid citation leaves the original selection intact;
it is not a new selected answer word. -/
def publish {e : Entry} (cut : Cut e) (reached : Configuration) (claim : Citation)
    (pin : Nat) (dst : Address Nat) (strategy : TracedFiringPolicy.Strategy Nat C)
    (writer : Write Nat → StrategyReads.Q Nat Bool) (pins : Store Nat) (w : LiveAddressed.Checked.World Citation) :
    Option (Option (LiveAddressed.Checked.World Citation)) :=
  if claim ≠ (cut.packet reached).cite ∨ ¬ cut.allocated reached then none else
    some (LiveAddressed.Checked.fire (cut.plan reached pin dst strategy writer) claim
      ⟨w.knowledge,RetainedSpace.join pins w.storage,w.log⟩)

theorem publish_exact {e : Entry} (cut : Cut e) (reached next : Configuration) (claim : Citation)
    (pin : Nat) (dst : Address Nat) (strategy : TracedFiringPolicy.Strategy Nat C)
    (writer : Write Nat → StrategyReads.Q Nat Bool) (pins : Store Nat) (w : LiveAddressed.Checked.World Citation)
    (out : Store Nat) (registry : SpaceSemantics.Program)
    (there : pin ∈ pins.live) (original : pins.label pin = (cut.packet reached).receipt)
    (consistent : ground.Models (a:=()) (b:=()) () w.knowledge) :
    let p := cut.packet reached
    ((∃ t, publish cut reached claim pin dst strategy writer pins w = some (some t) ∧
        t.storage = RetainedSpace.join pins out) ∧
      next = enter reached cut.opening cut.tail cut.earned) ↔
    claim = p.cite ∧ cut.allocated reached ∧
      Transition registry (queued reached (cut.opening::cut.tail) cut.earned) next ∧
      (TracedFiringPolicy.decision strategy w.storage dst).answer.2 = some (p.code false) ∧
      (run (StrategyReads.store w.storage) (writer (.put dst (p.code true)))).answer = true ∧
      apply? w.storage (.put dst (p.code true)) = some out := by
  intro p
  let condition := PeTTaOpenEquationOrigins.resume_exact registry reached cut.opening cut.tail cut.earned next
  rw [condition]
  have physical := LiveAddressed.Transfer.checked_retained p.receipt (p.code false) (p.code true)
    pin dst strategy writer pins w.storage out w.knowledge claim w.log there original consistent
  by_cases ticket : claim = p.cite
  · by_cases allocated : cut.allocated reached
    · simp only [publish,p,ticket,allocated,ne_eq,not_true_eq_false,or_self,ite_false,Option.some.injEq,
        Cut.plan,true_and]
      rw [ticket] at physical
      rw [physical]
      tauto
    · simp [publish,p,ticket,allocated]
  · simp [publish,p,ticket]

/-- Every checked publication is an actual addressed firing. The
readback includes precisely the current guest policy and writer reads,
with the private receipt checked as a premise of the firing. -/
theorem publication_firing {e : Entry} (cut : Cut e) (reached : Configuration) (claim : Citation)
    (pin : Nat) (dst : Address Nat) (strategy : TracedFiringPolicy.Strategy Nat C)
    (writer : Write Nat → StrategyReads.Q Nat Bool) (pins : Store Nat) (w out : LiveAddressed.Checked.World Citation)
    (published : publish cut reached claim pin dst strategy writer pins w = some (some out)) :
    let f := cut.plan reached pin dst strategy writer
    let s := RetainedSpace.join pins w.storage
    Fires (E:=Extensions.identity.{0,0,0,0} ground)
      (.parts (LiveAddressed.policyAt s f) (ScopedTransferFiring.code
        (cut.packet reached).receipt ((cut.packet reached).code false) ((cut.packet reached).code true))) ground
      (state () w.knowledge s) (state () out.knowledge out.storage) (LiveAddressed.grant s f) ∧
    out.log = (claim,((TracedFiringPolicy.decision strategy w.storage dst).reads ++
      (run (StrategyReads.store w.storage) (writer (.put dst ((cut.packet reached).code true)))).reads).map
        (fun (k,v) => (RetainedSpace.key k,v))) :: w.log := by
  intro f s
  unfold publish at published
  split at published
  · cases published
  · simp only [Option.some.injEq] at published
    have stepped := (LiveAddressed.Checked.fire_exact ..).mp published
    refine ⟨stepped.fires,?_⟩
    rw [stepped.observations]
    simp only [Cut.plan,LiveAddressed.Transfer.retained_reads]

/-- Reusing the pure reached-policy observation still runs the
actual writer. The intervening batch is not evidence that the earlier
writer would have agreed now. -/
def publishSaved {e : Entry} (cut : Cut e) (reached : Configuration) (claim : Citation)
    (pin : Nat) (dst : Address Nat) (strategy : TracedFiringPolicy.Strategy Nat C)
    (writer : Write Nat → StrategyReads.Q Nat Bool) (pins : Store Nat) (w : LiveAddressed.Checked.World Citation)
    {origin : Store Nat} (saved : LiveAddressed.Checked.Saved (cut.plan reached pin dst strategy writer) origin)
    {can writes} (batch : Batch can origin writes (RetainedSpace.join pins w.storage)) :
    Option (Option (LiveAddressed.Checked.World Citation)) :=
  if claim ≠ (cut.packet reached).cite ∨ ¬ cut.allocated reached then none else
    some (LiveAddressed.Checked.resumeAt (cut.plan reached pin dst strategy writer) claim
      ⟨w.knowledge,RetainedSpace.join pins w.storage,w.log⟩ saved batch ((cut.packet reached).code false))

theorem publishSaved_exact {e : Entry} (cut : Cut e) (reached : Configuration) (claim : Citation)
    (pin : Nat) (dst : Address Nat) (strategy : TracedFiringPolicy.Strategy Nat C)
    (writer : Write Nat → StrategyReads.Q Nat Bool) (pins : Store Nat) (w : LiveAddressed.Checked.World Citation)
    {origin : Store Nat} (saved : LiveAddressed.Checked.Saved (cut.plan reached pin dst strategy writer) origin)
    {can writes} (batch : Batch can origin writes (RetainedSpace.join pins w.storage)) :
    publishSaved cut reached claim pin dst strategy writer pins w saved batch =
      publish cut reached claim pin dst strategy writer pins w := by
  let f := cut.plan reached pin dst strategy writer
  let world : LiveAddressed.Checked.World Citation := ⟨w.knowledge,RetainedSpace.join pins w.storage,w.log⟩
  let old := (cut.packet reached).code false
  by_cases invalid : claim ≠ (cut.packet reached).cite ∨ ¬ cut.allocated reached
  · simp [publishSaved,publish,invalid]
  · simp only [publishSaved,publish,invalid,ite_false,Option.some.injEq]
    rw [LiveAddressed.Checked.resumeAt_exact]
    change (if (TracedFiringPolicy.decision f.policy world.storage f.site).answer.2 = some old then
      LiveAddressed.Checked.fire f claim world else none) = _
    split
    · rfl
    · rename_i wrong
      cases h : LiveAddressed.Checked.fire f claim world with
      | none => rfl
      | some t =>
        have published := (LiveAddressed.Checked.fire_exact ..).mp h
        exact (wrong (LiveAddressed.Transfer.old_packet published.commit)).elim

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationPublication
