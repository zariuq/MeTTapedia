module

public import Mettapedia.GSLT.Control.EvaluationAnswerDemand
public import Mettapedia.OSLF.Framework.GeneralCanonicalQueryOccurrences

/-! # Ordered evidence from finite extensional relation providers

A fact's ordinal is its position in the supplied table. Two identical rows
can therefore be different observations. Query lists use the source's nested
premise order. Erasing row identifiers recovers its actual ordered witness
list, including every repeated answer. For ordinary constructor patterns
there is at most one match per row; the row identifiers then suffice.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.QueryOccurrences
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ReferenceStep

open Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection (FirstOrder)
open Mettapedia.OSLF.Framework.GeneralCanonicalAgreement
abbrev Fact := Mettapedia.OSLF.MeTTaIL.GeneralPremise.ProviderRow
abbrev Call := String × List Pattern

private def offered (facts : List Fact) (name : String) : List (List Pattern) :=
  facts.filterMap fun f => if f.1 = name then some f.2 else none

def provider (facts : List Fact) : RelationEnv := providerRelEnv {signatures := [],rows := facts}

def extensions (seed : Bindings) (args row : List Pattern) :=
  (matchRelationArgs seed args row).filterMap (mergeBindings seed)

/-- Each successful row is kept once per source match. The typing of the
provider is an independent admission check. -/
def choices (q : Call) (seed : Bindings) : Nat → List Fact → List (Nat × Bindings)
  | _,[] => []
  | i,⟨name,tuple⟩::more =>
    (if name = q.1 then (extensions seed q.2 tuple).map (i,·) else []) ++ choices q seed (i+1) more

private def pick (q : Call) (b : Bindings) (f : Fact × Nat) :=
  if f.1.1 = q.1 then (extensions b q.2 f.1.2).map (f.2,·) else []

private theorem choices_zip (q : Call) (b : Bindings) (i : Nat) (facts : List Fact) :
    choices q b i facts = (facts.zipIdx i).flatMap (pick q b) := by
  induction facts generalizing i with
  | nil => rfl
  | cons f fs ih => obtain ⟨n,t⟩ := f; simp only [choices,List.zipIdx_cons,List.flatMap_cons,pick,ih]

theorem choice_iff {q : Call} {b next : Bindings} {facts : List Fact} {i : Nat} :
    (i,next) ∈ choices q b 0 facts ↔ ∃ row ext, facts[i]? = some ⟨q.1,row⟩ ∧
      ext ∈ matchRelationArgs b q.2 row ∧ mergeBindings b ext = some next := by
  rw [choices_zip,List.mem_flatMap]
  constructor
  · rintro ⟨⟨⟨name,row⟩,j⟩,offered,matched⟩
    simp only [pick] at matched
    split at matched <;> try contradiction
    rename_i same
    obtain ⟨found,foundMem,equal⟩ := List.mem_map.mp matched
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
    obtain ⟨ext,mem,merged⟩ := List.mem_filterMap.mp foundMem
    exact ⟨row,ext,same ▸ List.mem_zipIdx_iff_getElem?.mp offered,mem,merged⟩
  · rintro ⟨row,ext,offered,mem,merged⟩
    exact ⟨(⟨q.1,row⟩,i),List.mem_zipIdx_iff_getElem?.mpr offered,
      by simp only [pick,ite_true,List.mem_map,extensions]; exact ⟨next,List.mem_filterMap.mpr ⟨ext,mem,merged⟩,rfl⟩⟩

private theorem erase_choices (q : Call) (seed : Bindings) (i : Nat) (facts : List Fact) :
    (choices q seed i facts).map Prod.snd = (offered facts q.1).flatMap (extensions seed q.2) := by
  induction facts generalizing i with
  | nil => rfl
  | cons f rest ih =>
    obtain ⟨name,tuple⟩ := f
    by_cases same : name = q.1 <;> simp [choices,offered,same,ih,Function.comp_def]

theorem choices_exact (lang : LanguageDef.Source) (facts : List Fact) (q : Call) (external_ : q.1 ≠ "eq") (seed : Bindings) :
    (choices q seed 0 facts).map Prod.snd = relationQueryStep (provider facts) lang seed q.1 q.2 := by
  rw [erase_choices]
  simp [relationQueryStep,builtinRelationTuples,external_,provider,providerRelEnv,offered]
  rfl

private theorem filtered_position {facts : List Fact} {i : Nat} {name : String} {row : List Pattern}
    (atIndex : facts[i]? = some ⟨name,row⟩) :
    (offered facts name)[relationPosition facts name i]? = some row := by
  induction facts generalizing i with
  | nil => simp at atIndex
  | cons f fs ih =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj atIndex
      simp [offered,relationPosition]
    | succ i =>
      have tail := ih (by simpa using atIndex)
      by_cases same : f.relation = name <;>
        simpa [offered,relationPosition,same] using tail

open Mettapedia.OSLF.Binding.CanonicalRelationQueryEvents (RecordedEvent recordedEvents relationTuples)

/-- The global fact ordinal is the general machine's original provider-row
identity. Counting only its relation's preceding rows gives the canonical
event's tuple position. Its match position is zero in this fragment. -/
theorem canonical_event {facts : List Fact} (lang : LanguageDef.Source) {q : Call} (external_ : q.1 ≠ "eq")
    (simple : ∀ p ∈ q.2, FirstOrder p) {seed final : Bindings} {i : Nat}
    (picked : (i,final) ∈ choices q seed 0 facts) :
    ∃ event ∈ recordedEvents (provider facts) lang seed q.1 q.2,
      facts[i]? = some ⟨q.1,event.tuple⟩ ∧ event.tuplePosition = relationPosition facts q.1 i ∧
        event.matchPosition = 0 ∧ event.final = final := by
  obtain ⟨row,ext,selected,matched,merged⟩ := choice_iff.mp picked
  obtain ⟨j,atMatch⟩ := List.mem_iff_getElem?.mp matched
  have bound := (List.getElem?_eq_some_iff.mp atMatch).1
  have unique := matchRelationArgs_length_le_one (seed := seed) (values := row) simple
  obtain rfl : j = 0 := by omega
  let k := relationPosition facts q.1 i
  have located : (relationTuples (provider facts) lang seed q.1 q.2)[k]? = some row := by
    simpa [relationTuples,provider,providerRelEnv,builtinRelationTuples,external_,offered,k] using filtered_position selected
  refine ⟨⟨k,row,0,ext,final⟩,List.mem_flatMap.mpr ⟨(row,k),List.mem_zipIdx_iff_getElem?.mpr located,?_⟩,
    selected,rfl,rfl,rfl⟩
  exact List.mem_filterMap.mpr ⟨(ext,0),List.mem_zipIdx_iff_getElem?.mpr atMatch,by simp [merged]⟩

structure Evidence where
  indices : List Nat
  witnesses : List Witness
  final : Bindings
  deriving Repr

def extend (index : Nat) (b : Bindings) (e : Evidence) : Evidence :=
  ⟨index :: e.indices,.base b :: e.witnesses,e.final⟩

def derive (facts : List Fact) : List Call → Bindings → List Evidence
  | [],b => [⟨[],[],b⟩]
  | q :: qs,b => (choices q b 0 facts).flatMap fun (i,next) => (derive facts qs next).map (extend i next)

def Evidence.erase (e : Evidence) : List Witness × Bindings := (e.witnesses,e.final)

theorem derive_exact (lang : LanguageDef.Source) (facts : List Fact) (qs : List Call) (seed : Bindings)
    (external_ : ∀ q ∈ qs, q.1 ≠ "eq") (recur : Pattern → List (Witness × Pattern)) (sites : Pattern) :
    (derive facts qs seed).map Evidence.erase =
      premisesAtUsing (provider facts) lang recur sites seed (qs.map fun q => .relationQuery q.1 q.2) := by
  induction qs generalizing seed with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨name,args⟩ := q
    have rows := choices_exact lang facts (name,args) (external_ _ List.mem_cons_self) seed
    have tail (b : Bindings) := ih b (fun q mem => external_ q (List.mem_cons_of_mem _ mem))
    simp only [derive,List.map_flatMap,List.map_cons,premisesAtUsing,premiseAtUsing,isBase,
      ↓reduceIte,premiseStepWithEnv]
    rw [←rows]
    simp only [List.flatMap_map,List.map_map,Function.comp_def]
    apply List.flatMap_congr
    rintro ⟨i,b⟩ _
    rw [←tail]
    simp [Evidence.erase,extend,Function.comp_def,List.map_map]

private theorem key_lower (q : Call) (b : Bindings) (facts : List Fact) (i : Nat) :
    ∀ x ∈ choices q b i facts, i ≤ x.1 := by
  induction facts generalizing i with
  | nil => simp [choices]
  | cons f fs ih =>
    rcases f with ⟨name,tuple⟩
    intro x h
    simp only [choices,List.mem_append] at h
    rcases h with now | later
    · split at now <;> try contradiction
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp now
      exact le_rfl
    · exact (Nat.le_succ i).trans (ih _ x later)

private theorem pairwise_of_single {T : Type} {r : T → T → Prop} (xs : List T) (small : xs.length ≤ 1) :
    xs.Pairwise r := by
  cases xs with
  | nil => exact .nil
  | cons x rest => cases rest <;> simp_all

theorem choice_order (q : Call) (b : Bindings) (facts : List Fact) (i : Nat)
    (safe : ∀ p ∈ q.2, FirstOrder p) :
    (choices q b i facts).Pairwise (fun a z => a.1 < z.1) := by
  induction facts generalizing i with
  | nil => exact .nil
  | cons f fs ih =>
    rcases f with ⟨name,tuple⟩
    by_cases eq : name = q.1
    · rw [choices,ite_eq_left eq,List.pairwise_append]
      refine ⟨pairwise_of_single _ ?_,ih _,?_⟩
      · simp only [List.length_map]
        exact (List.length_filterMap_le ..).trans (matchRelationArgs_length_le_one (seed := b) (values := tuple) safe)
      · intro x hx z hz
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
        exact key_lower q b fs (i+1) z hz
    · simpa only [choices,ite_eq_right eq,List.nil_append] using ih (i+1)

theorem evidence_order (facts : List Fact) (qs : List Call) (b : Bindings)
    (safe : ∀ q ∈ qs, ∀ p ∈ q.2, FirstOrder p) :
    (derive facts qs b).Pairwise (fun x y => List.Lex (· < ·) x.indices y.indices) := by
  induction qs generalizing b with
  | nil => simp [derive]
  | cons q qs ih =>
    rw [derive,List.pairwise_flatMap]
    constructor
    · rintro ⟨i,next⟩ _
      rw [List.pairwise_map]
      exact (ih next (fun a mem => safe a (List.mem_cons_of_mem _ mem))).imp (fun h => List.Lex.cons h)
    · apply (choice_order q b facts 0 (safe q List.mem_cons_self)).imp
      rintro ⟨i,bi⟩ ⟨j,bj⟩ before x hx y hy
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact List.Lex.rel before

end Mettapedia.GSLT.Control.QueryOccurrences
