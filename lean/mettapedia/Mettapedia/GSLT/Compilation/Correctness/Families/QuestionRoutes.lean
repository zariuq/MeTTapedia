module

public import Mettapedia.GSLT.Compilation.Correctness.Families.Questions
public import Mettapedia.GSLT.Compilation.Correctness.Families.ChangeOfIndex

/-!
# A source question and its typed path to the receiving language

Interpret the written prefix and the word chosen by the cone as a
single typed action. Every intermediate object is installed from its
own declarations and providers. The empty path is available only at
the receiving vertex.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.TypedDiagram

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Receiving (Plan Hop positive)
open IndCompiler.Contextual DependentJudgments
open LbnfDecode (Decode)
open SortReadback (bind_ok)

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat}
    {plan : Plan n} (D : TypedDiagram r lookup plan)

abbrev receiver := D.source.readings.input plan.square.tip
abbrev destination := plan.square.vertices.entries[plan.square.tip]

structure Visit where
  start : Vertex
  input : Submission
  installed : submit r lookup start.site = .ok input
  hops : List Hop
  via : Reindexing.Passage input D.receiver
  selected : Reindexing.follow r lookup D.rank (destination (plan := plan)) D.receiver
    (D.source.readings.selected plan.square.tip) start input installed hops = some via

namespace Visit

def certified {D : TypedDiagram r lookup plan} (v : D.Visit) (k : Nat) :=
  v.via.links.all fun l => Receiving.admits l.action l.written k

theorem action {D : TypedDiagram r lookup plan} (v : D.Visit) {k : Nat} (yes : v.certified k) :
    Positive.Route v.via.action :=
  v.via.justified fun l mem => .inr ⟨k,List.all_eq_true.mp yes l mem⟩

theorem carry {D : TypedDiagram r lookup plan} (v : D.Visit) {k : Nat}
    (yes : v.certified k) (p : v.input.Claim) (ok : Positive.Family.answers v.input.program p) :
    Positive.Family.answers D.receiver.program (v.via.action.claim p) :=
  (v.action yes).send p ok

end Visit

def depart (site : Atom) : Decode D.Visit := do
  let v ← vertex site
  let some (_,i,lead) := plan.origins.find? (fun row => row.1 == v)
    | throw "no such origin in the selected family"
  let word ← (plan.square.route i).mapM fun j => do
    let some link := plan.maps[j]? | throw "missing generator in the cone"
    return link
  match chosen : submit r lookup v.site with
  | .error msg => throw msg
  | .ok s =>
    match read : Reindexing.follow r lookup D.rank (destination (plan := plan)) D.receiver
        (D.source.readings.selected plan.square.tip) v s chosen (lead ++ word) with
    | none => throw "ill-typed or disconnected route to the selected vertex"
    | some via => return ⟨v,s,chosen,lead ++ word,via,read⟩

theorem selected_route {site : Atom} {v : D.Visit} (seen : D.depart site = .ok v) :
    ∃ w i lead word, vertex site = .ok v.start ∧
      plan.origins.find? (fun row => row.1 == v.start) = some (w,i,lead) ∧
      (w == v.start) = true ∧ v.hops = lead ++ word ∧
      List.Forall₂ (fun j link => plan.maps[j]? = some link) (plan.square.route i) word := by
  unfold depart at seen
  obtain ⟨x,input,seen⟩ := bind_ok seen
  cases h : plan.origins.find? (fun row => row.1 == x) with
  | none => rw [h] at seen; contradiction
  | some row =>
    obtain ⟨w,i,lead⟩ := row
    rw [h] at seen
    obtain ⟨word,reading,seen⟩ := bind_ok seen
    split at seen <;> try contradiction
    split at seen <;> try contradiction
    cases Except.ok.inj seen
    have found := List.find?_some h
    refine ⟨w,i,lead,word,input,h,found,rfl,?_⟩
    apply (Mettapedia.Data.List.mapM_success_forall₂ _ _ _ reading).imp
    intro j link read
    cases eq : plan.maps[j]? with
    | none => rw [eq] at read; contradiction
    | some l =>
      rw [eq] at read
      cases Except.ok.inj read
      rfl

def routeFor (atSite : Atom) : Decode (Submission × List Hop) := do
  let v ← D.depart atSite
  return (v.input,v.hops)

theorem origin {site : Atom} {s : Submission} {hops : List Hop}
    (seen : D.routeFor site = .ok (s,hops)) :
    ∃ v w i lead word, vertex site = .ok v ∧ submit r lookup v.site = .ok s ∧
      plan.origins.find? (fun row => row.1 == v) = some (w,i,lead) ∧
      (w == v) = true ∧ hops = lead ++ word ∧
      List.Forall₂ (fun j link => plan.maps[j]? = some link) (plan.square.route i) word := by
  obtain ⟨v,atSite,chosen⟩ := bind_ok seen
  cases Except.ok.inj chosen
  obtain ⟨w,i,lead,word,first,whereAt,rest⟩ := D.selected_route atSite
  exact ⟨v.start,w,i,lead,word,first,v.installed,whereAt,rest⟩

#print axioms Visit.carry
#print axioms selected_route
#print axioms origin

end Mettapedia.GSLT.FamilyInterpretation.TypedDiagram
