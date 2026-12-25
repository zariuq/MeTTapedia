module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Texts
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ToldSequents

/-!
# A text that continues a logic

Let a text import a logic and add sorts, operations, judgments and inferences. What its new judgments mean is said by
definitions. A definition is an inference `premises |- judgment` that can be used in both directions, and the
definitions are read over the operations and judgments of the longer text.

* `Introducing`: the definitions are right. All conditions of it can be computed, and then the definitions give the new
  judgments a meaning (`Introducing.introduces`).
* `computingTable`: the inferences of the logic, the laws of its claims, further inferences and the definitions, as one
  table in numbers. The further inferences are no definitions. Where the table is used, they have to be proved in
  another way.
* `Introducing.derivable`: if an inference of the longer text has a derivation in numbers from its premises, by the
  inferences of this table, then it is derivable from them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Local Facts Query)
open ParametricDecode (Declarations)
open FamilyImports (Embedding)
open SuppliedJudgments
open FamilyFormation
open JudgmentsWithProofs

variable {H K : Sorts} {h : Extends H K} {d : Declarations H} {k : Declarations K} (F : FormerPlaces K)
  (E : Embedding h d k)

/-! ## Definitions of the new judgments -/

/-- **The inferences `defs` define the judgments that the text `k` has beyond the imported ones.** `levels` lists the
level of every judgment, `0` for the imported ones. All conditions can be computed. -/
structure Introducing (levels : List Nat) {defs : List (Scheme K ParametricDecode.Rule)}
    (ds : List (Reading (withRules k defs))) : Prop where
  read : readings (withRules k defs) = .ok ds
  old_levels : ∀ i, levels[(E.heads.map i).val]?.getD 0 = 0
  no_more : levels.length ≤ k.judgments.length
  all_settled : ∀ r ∈ ds, settled r = true
  all_stratified : ∀ r ∈ ds, (codeProved F r).stratified levels = true
  all_apart : allApart (ds.map fun r => (codeProved F r).conclusion) = true

/-- The level of a judgment or claim. -/
def levelAt (k : Declarations K) (levels : List Nat) (i : (table (declared k.judgments) (claims K)).Site) : Nat :=
  levels[(provedNumbers F k.constructors k.judgments).judgment i]?.getD 0

variable {F E}

section Definitions
variable {levels : List Nat} {defs : List (Scheme K ParametricDecode.Rule)}
  {ds : List (Reading (withRules k defs))} (definitions : Introducing F E levels ds)
include definitions

theorem Introducing.claims_unleveled (c : Judgments.Claim) : levelAt F k levels (.inr c) = 0 := by
  have beyond : levels.length ≤ (provedNumbers F k.constructors k.judgments).judgment (.inr c) :=
    definitions.no_more.trans (Nat.le_add_right _ _)
  unfold levelAt
  rw [List.getElem?_eq_none beyond]
  rfl

set_option smartUnfolding false in
/-- **They define new judgments**, in every frame. -/
theorem Introducing.introduces {V : Type} (B : Frame (ParametricSource.objects k V)) :
    (pageOf (withRules k defs)).proving.Introduces (cs := .ofList k.constructors)
      (own := declared k.judgments) (tests := claims K) E.declared (levelAt F k levels) B where
  injective := fun {_} => TableMap.withTests_injective (TableMap.along_injective
    (rs := weakened h (declared d.judgments))
    (ts := declared k.judgments) E.heads.injective _)
  old
    | ⟨⟨.inl i, _⟩, _⟩ => by
        refine Eq.trans ?_ (definitions.old_levels i)
        refine congrArg (fun p => levels[p]?.getD 0) ?_
        have place {ts : Schemes K Relation} {i : ts.Site} {s : Scheme K Relation} (same : ts.entry i = s)
            (σ : Parameter s.names → Ty K V) {Γ : List (Ty K V)} (xs : Args (ParametricSource.ParameterTerms
              (CollectionSplices.extend (.ofList k.constructors)) B) (placesOf s σ) Γ) :
            (judgmentAt i same σ xs).head.index = i := by
          subst same
          rfl
        exact congrArg Fin.val (place _ _ _)
    | ⟨⟨.inr c, _⟩, _⟩ => definitions.claims_unleveled c
  claims := definitions.claims_unleveled
  bounded := ⟨levels.sum, fun _ => level_le_sum levels _⟩
  stratified s := by
    have passes := definitions.all_stratified s.reading ((reading_mem definitions.read _).mpr ⟨s, rfl⟩)
    exact Page.stratified_of (P := (pageOf (withRules k defs)).proving)
      (provedNumbers F k.constructors k.judgments) (.parameters s.reading.names)
        (Places.fin s.reading.scope.context.length).toListed passes
  determined := by
    refine Page.determined_of (P := (pageOf (withRules k defs)).proving)
      (defs := fun _ => True) (provedNumbers F k.constructors k.judgments) (fun s _ => ?_)
        (fun s => .parameters s.reading.names)
        (fun s => (Places.fin s.reading.scope.context.length).toListed) (fun s t _ _ differ => ?_) B
    · have settled := settled_site (definitions.all_settled s.reading ((reading_mem definitions.read _).mpr ⟨s, rfl⟩))
      exact ⟨settled.sorts, settled.terms⟩
    · have place (s : Site (withRules k defs)) :
          (ds.map fun r => (codeProved F r).conclusion)[s.position.val]? =
            some (codeProved F s.reading).conclusion := by
        rw [List.getElem?_map, reading_at definitions.read s]
        rfl
      have different : s.position.val ≠ t.position.val := fun equal =>
        differ (site_unique definitions.read (Fin.ext equal))
      rcases Nat.lt_or_gt_of_ne different with before | after
      · exact .inl (clash_of_allApart definitions.all_apart before (place s) (place t))
      · exact .inr (clash_of_allApart definitions.all_apart after (place t) (place s))
end Definitions

/-! ## Inferences of the longer text -/

section Inferences
variable {levels : List Nat} {defs extra : List (Scheme K ParametricDecode.Rule)}
  {ds : List (Reading (withRules k defs))} (definitions : Introducing F E levels ds)
  {rs : List (Reading d)} (read : readings d = .ok rs) {es : List (Reading (withRules k extra))}
  (accepted : readings (withRules k extra) = .ok es) (X : LawSchemes (.ofList k.constructors) (claims K))
  {laws : List InferenceCode} (coded : ∀ c ∈ laws, ∃ x Y L, codeLaw F E X x Y L = c)

variable (F E) in
/-- **The table of a logic, the laws of its claims, further inferences and the definitions**, in numbers of the longer
text. -/
def computingTable (rs : List (Reading d)) (laws : List InferenceCode) (es : List (Reading (withRules k extra)))
    (ds : List (Reading (withRules k defs))) : DefinitionCode :=
  tableOf (provedNumbers F k.constructors k.judgments)
    (rs.map (codeLogic F E) ++ laws ++ es.map (codeProved F)) (ds.map (codeProved F))

include definitions read accepted coded in
/-- The table has inferences of the page of the logic with the further inferences and the definitions. -/
theorem Introducing.coded_table : Coded (provedNumbers F k.constructors k.judgments)
    (E.logic.definitionsWith X E.declared (pageOf (withRules k extra)).proving (pageOf (withRules k defs)).proving)
      newOnes (computingTable F E rs laws es ds) := by
  refine coded_tableOf (fun c mem => ?_) (inPage_text F definitions.read)
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨s, Y, L, same, none⟩ := inPage_logic F E X read c mem
      exact ⟨.inl s, Y, L, same, none⟩
    · obtain ⟨x, Y, L, rfl⟩ := coded c mem
      exact ⟨.inl (.inr x), Y, L, rfl, rfl⟩
  · obtain ⟨s, Y, L, same, none⟩ := inPage_text F accepted c mem
    exact ⟨.inr s, Y, L, same, none⟩

include definitions read accepted coded in
set_option smartUnfolding false in
/-- **An inference of the longer text with a derivation in numbers is derivable** from its premises. The same is true of
any other inference with the operations and judgments of this text. -/
theorem Introducing.derivable {is : List (Scheme K ParametricDecode.Rule)}
    (r : Reading (withRules k is)) (distinct : r.names.Nodup) (p : Derivation)
    (derived : derivesClause (computingTable F E rs laws es ds) (codeProved (js := k.judgments) (is := is) F r) p =
      true) :
    (E.logic.definitionsWith X E.declared (pageOf (withRules k extra)).proving
      (pageOf (withRules k defs)).proving).DerivesInference newOnes (unknowns (js := k.judgments) (is := is) r)
        ((single (js := k.judgments) (is := is) r).proving.asks ())
        ((single (js := k.judgments) (is := is) r).proving.conclusion ()) := by
  have passes : derivesClause (computingTable F E rs laws es ds) (codeInference
      (provedNumbers F k.constructors k.judgments) (Places.parameters r.names distinct).toListed
        (Places.fin r.scope.context.length).toListed
        ((single (js := k.judgments) (is := is) r).proving.asks ())
        ((single (js := k.judgments) (is := is) r).proving.conclusion ())) p = true := derived
  exact derivesClause_sound (N := provedNumbers F k.constructors k.judgments) (A := unknowns r)
    (definitions.coded_table read accepted X coded) (.parameters r.names distinct)
    (Places.fin r.scope.context.length) _ _ p passes
end Inferences

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
