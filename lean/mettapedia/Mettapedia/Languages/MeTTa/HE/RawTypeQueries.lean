module

public import Mettapedia.Languages.MeTTa.HE.OrderedSpaceReads

/-!
# Reading type assignments through the HE space query

A direct type inquiry and a direct supertype inquiry use the same
offered binding word as an equation inquiry. They only read the
result variable; they do not merge with an evaluator's caller frame.
An assignment read drops the unchanged result variable and literal
undefined type. A supertype read keeps both as offered.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawTypeQueries

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply remember)
open Spec.Eval.Entry (Value)
open OrderedSpaceReads (QueryTarget Offer Reader)
open RawBindingReconciliation (Profile)

inductive Kind where
  | assignment
  | supertype
  deriving DecidableEq

def Kind.symbol : Kind → String
  | .assignment => ":"
  | .supertype => ":<"

structure Demand where
  subject : Atom
  output : String
  supply : Supply
  deriving DecidableEq

def Demand.query (demand : Demand) (kind : Kind) : QueryTarget :=
  ⟨.expression .active [.symbol kind.symbol,.ofAtom demand.subject,.var demand.output],demand.output,demand.supply⟩

def demand (base : String) (subject : Atom) (supply : Supply) : Demand :=
  let fenced := remember supply [subject]
  let chosen := chooseFreshName base fenced.used fenced.next
  ⟨subject,chosen.1,⟨chosen.1 :: fenced.used, chosen.2⟩⟩

def target (kind : Kind) (base : String) (subject : Atom) (supply : Supply) : QueryTarget :=
  (demand base subject supply).query kind

theorem output_is_fresh (kind : Kind) (base : String) (subject : Atom) (supply : Supply) :
    (target kind base subject supply).output ∉ (remember supply [subject]).used :=
  chooseFreshName_not_mem_avoid base (remember supply [subject]).used supply.next

def Kind.keeps : Kind → String → Atom → Bool
  | .assignment, output, read => read != .var output && read != Atom.undefinedType
  | .supertype, _, _ => true

def result (output : String) (offer : Offer) : Value :=
  RawBindingReadout.materialize (RawBindingScopeExit.graph offer.frame) (.var output)

def publish (kind : Kind) (output : String) (values : List Value) : List Atom :=
  (values.map Value.erase).filter (kind.keeps output)

def word (kind : Kind) (output : String) (offers : List Offer) : List Atom :=
  publish kind output (offers.map (result output))

theorem word_append (kind : Kind) (output : String) (first rest : List Offer) :
    word kind output (first ++ rest) = word kind output first ++ word kind output rest := by
  simp only [word,publish,List.map_append,List.filter_append]

def ReadsResults (output : String) (offers : List Offer) (values : List Value) : Prop :=
  List.Forall₂ (fun offer value =>
    RawBindingReadout.Materializes (RawBindingScopeExit.graph offer.frame) (.var output) value) offers values

theorem reads_results_iff (output : String) (offers : List Offer) (values : List Value) :
    ReadsResults output offers values ↔ offers.map (result output) = values := by
  constructor
  · intro reads
    induction reads with
    | nil => rfl
    | cons first _ ih =>
      exact congrArg₂ List.cons ((RawBindingReadout.materializes_iff ..).mp first) ih
  · rintro rfl
    induction offers with
    | nil => exact .nil
    | cons offer _ ih =>
      exact .cons ((RawBindingReadout.materializes_iff ..).mpr rfl) ih

abbrev Reply := List Atom × Supply

def read (space : Reader) (profile : Profile) (depth : Nat) (kind : Kind) (query : QueryTarget) : Option Reply :=
  (space profile depth query).map fun (offers,reached) => (word kind query.output offers,reached)

theorem read_exact (space : Reader) (profile : Profile) (depth : Nat) (kind : Kind) (query : QueryTarget)
    (outcome : List Atom) (reached : Supply) :
    read space profile depth kind query = some (outcome,reached) ↔
    ∃ offers values, space profile depth query = some (offers,reached) ∧
      ReadsResults query.output offers values ∧ outcome = publish kind query.output values := by
  constructor
  · intro finished
    obtain ⟨⟨offers, after⟩, offered, equal⟩ := Option.map_eq_some_iff.mp finished
    obtain ⟨same,rfl⟩ := Prod.mk.inj equal
    exact ⟨offers,offers.map (result query.output),offered,(reads_results_iff ..).mpr rfl,same.symm⟩
  · rintro ⟨offers,values,offered,readback,rfl⟩
    simp only [read,offered,Option.map_some,word,(reads_results_iff ..).mp readback]

theorem unavailable_exact (space : Reader) (profile : Profile) (depth : Nat) (kind : Kind) (query : QueryTarget) :
    read space profile depth kind query = none ↔ space profile depth query = none := by
  cases answer : space profile depth query <;> simp [read,answer]

theorem read_sources_cons (first : Reader) (rest : List Reader) (profile : Profile) (depth : Nat)
    (kind : Kind) (query : QueryTarget) :
    read (fun p d => OrderedSpaceReads.readSources p d (first :: rest)) profile depth kind query =
      (read first profile depth kind query).bind fun (localTypes,reached) =>
        (read (fun p d => OrderedSpaceReads.readSources p d rest) profile depth kind
          {query with supply := reached}).map fun (importedTypes,after) => (localTypes ++ importedTypes,after) := by
  cases localRead : first profile depth query with
  | none => simp [read,OrderedSpaceReads.readSources,localRead]
  | some localReply =>
    rcases localReply with ⟨localOffers,reached⟩
    cases imported : OrderedSpaceReads.readSources profile depth rest {query with supply := reached} with
    | none => simp [read,OrderedSpaceReads.readSources,localRead,imported]
    | some reply =>
      rcases reply with ⟨offers,after⟩
      simp [read,OrderedSpaceReads.readSources,localRead,imported,word_append]

theorem read_module (own : Reader) (dependencies : List Reader) (profile : Profile) (depth : Nat) (kind : Kind)
    (query : QueryTarget) (types : List Atom) (after : Supply) :
    read (OrderedSpaceReads.moduleReader own dependencies) profile depth kind query = some (types,after) ↔
    ∃ first reached later,
      read own profile depth kind query = some (first,reached) ∧
      read (fun p d => OrderedSpaceReads.readSources p d dependencies) profile depth kind
        {query with supply := reached} = some (later,after) ∧ types = first ++ later := by
  constructor
  · intro resolved
    obtain ⟨⟨offers,reached⟩,offered,equal⟩ := Option.map_eq_some_iff.mp resolved
    obtain ⟨same,rfl⟩ := Prod.mk.inj equal
    obtain ⟨first,localSupply,later,localRead,imported,rfl⟩ :=
      (OrderedSpaceReads.module_reads_own_then_dependencies ..).mp offered
    exact ⟨word kind query.output first,localSupply,word kind query.output later,
      by rw [read,localRead]; rfl,by rw [read,imported]; rfl,same.symm.trans (word_append ..)⟩
  · rintro ⟨first,reached,later,localRead,imported,rfl⟩
    obtain ⟨⟨localOffers,localSupply⟩,localWord,equalFirst⟩ := Option.map_eq_some_iff.mp localRead
    obtain ⟨sameFirst,rfl⟩ := Prod.mk.inj equalFirst
    obtain ⟨⟨importedOffers,finalSupply⟩,importedWord,equalLater⟩ := Option.map_eq_some_iff.mp imported
    obtain ⟨sameLater,rfl⟩ := Prod.mk.inj equalLater
    have offered := (OrderedSpaceReads.module_reads_own_then_dependencies own dependencies profile depth query
      (localOffers ++ importedOffers) finalSupply).mpr ⟨localOffers,localSupply,importedOffers,localWord,importedWord,rfl⟩
    change word kind query.output importedOffers = later at sameLater
    simp only [read,offered,Option.map_some,word_append,sameFirst,sameLater]

#print axioms output_is_fresh
#print axioms reads_results_iff
#print axioms read_exact
#print axioms unavailable_exact
#print axioms read_sources_cons
#print axioms read_module

end Mettapedia.Languages.MeTTa.HE.RawTypeQueries
