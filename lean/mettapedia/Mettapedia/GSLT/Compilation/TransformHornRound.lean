module

public import Mettapedia.GSLT.Compilation.FiniteHornRounds
public import Mettapedia.GSLT.Compilation.HornFactEncoding
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreClosure
public import Mettapedia.Languages.MeTTa.PeTTa.ReadSourceAfterRender

/-! # Compiling a finite Horn round to Transform

The emitted rules read an immutable snapshot and publish their conclusions to
a separate relation. The abstract execution is the existing positive set
store semantics, specialized to first-order matching on ground observations.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.TransformHornRound

open Mettapedia.GSLT.Parsing HornCertificate
open FiniteHornRounds HornFactEncoding
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst matchAtom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.MeTTa.PeTTa

structure ReadMake where
  read : List Syntax
  make : Syntax

def compile (rule : Rule) : ReadMake :=
  ⟨rule.body.map (atom "known"), atom "published" rule.head⟩

/-- A ground firing selects a value for each read port and shares one
substitution across the ports. The same value may serve more than one read. -/
structure Firing (rules : List ReadMake) where
  rule : ReadMake
  installed : rule ∈ rules
  selected : List Syntax
  assignment : Subst
  matched : matchAtom.matchAtomList [] rule.read selected = some assignment

def effect {rules : List ReadMake} (f : Firing rules) : RuleSyntax.SetStoreClosure.Instance Syntax :=
  ⟨f.selected.toFinset, {applySubst f.assignment f.rule.make}⟩

private theorem match_known (pattern : Atom) (value : GroundAtom) (seed : Substitution) :
    matchAtom (bindings seed) (atom "known" pattern) (fact "known" value) =
      (atSnapshot pattern value seed).map bindings := by
  rcases pattern with ⟨relation, args⟩
  rcases value with ⟨other, values⟩
  by_cases same : relation = other
  · subst other
    simpa [atSnapshot, atom, fact, matchAtom, matchAtom.matchAtomList] using matchTerms seed args values
  · simp [atSnapshot, atom, fact, matchAtom, matchAtom.matchAtomList, same]

private theorem match_published (pattern : Atom) (value : GroundAtom) (seed : Substitution) :
    matchAtom (bindings seed) (atom "known" pattern) (fact "published" value) = none := by
  simp [atom, fact, matchAtom, matchAtom.matchAtomList]

private theorem selected_sound (known : List GroundAtom) (produced : Set GroundAtom)
    (body : List Atom) (selected : List Syntax) (seed : Substitution) (final : Subst)
    (present : ∀ value ∈ selected, value ∈ known.map (fact "known") ∨
      ∃ output ∈ produced, value = fact "published" output)
    (matched : matchAtom.matchAtomList (bindings seed) (body.map (atom "known")) selected = some final) :
    ∃ result ∈ matchBody known body seed, bindings result = final := by
  induction body generalizing selected seed with
  | nil =>
    cases selected with
    | nil => exact ⟨seed, by simp [matchBody], Option.some.inj matched⟩
    | cons first rest => simp [matchAtom.matchAtomList] at matched
  | cons premise rest ih =>
    cases selected with
    | nil => simp [matchAtom.matchAtomList] at matched
    | cons first tail =>
      cases present first List.mem_cons_self with
      | inl member =>
        obtain ⟨value, inKnown, rfl⟩ := List.mem_map.mp member
        cases step : atSnapshot premise value seed with
        | none => simp [matchAtom.matchAtomList, match_known, step] at matched
        | some next =>
          have tailMatched : matchAtom.matchAtomList (bindings next) (rest.map (atom "known")) tail = some final := by
            simpa [matchAtom.matchAtomList, match_known, step] using matched
          obtain ⟨result, hit, exactResult⟩ := ih tail next
            (fun value inside => present value (List.mem_cons_of_mem _ inside)) tailMatched
          exact ⟨result,
            List.mem_flatMap.mpr ⟨value, inKnown, List.mem_flatMap.mpr ⟨next, by simp [step], hit⟩⟩,
            exactResult⟩
      | inr published =>
        obtain ⟨value, _, rfl⟩ := published
        simp [matchAtom.matchAtomList, match_published] at matched

private theorem selected_complete (known : List GroundAtom) (body : List Atom)
    (seed final : Substitution) (hit : final ∈ matchBody known body seed) :
    ∃ chosen : List Syntax, (∀ value ∈ chosen, value ∈ known.map (fact "known")) ∧
      matchAtom.matchAtomList (bindings seed) (body.map (atom "known")) chosen = some (bindings final) := by
  induction body generalizing seed with
  | nil =>
    have same : final = seed := by simpa [matchBody] using hit
    subst final
    exact ⟨[], by simp, rfl⟩
  | cons premise rest ih =>
    obtain ⟨value, inKnown, existsNext⟩ := List.mem_flatMap.mp hit
    obtain ⟨next, selected, tail⟩ := List.mem_flatMap.mp existsNext
    have step : atSnapshot premise value seed = some next := by simpa using selected
    obtain ⟨chosen, members, matched⟩ := ih next tail
    refine ⟨fact "known" value :: chosen, ?_, ?_⟩
    · intro v member
      rcases List.mem_cons.mp member with rfl | inside
      · exact List.mem_map.mpr ⟨value, inKnown, rfl⟩
      · exact members _ inside
    · simp [matchAtom.matchAtomList, match_known, step, matched]

def initial (known : List GroundAtom) : Finset Syntax := (known.map (fact "known")).toFinset

def finalRows (rules : Program) (known : List GroundAtom) : Finset Syntax :=
  initial known ∪ ((round rules known).map (fact "published")).toFinset

theorem emitted_closure (rules : Program) (known : List GroundAtom)
    (safe : ∀ rule ∈ rules, rangeRestricted rule = true) :
    RuleSyntax.SetStoreClosure.closure (effect (rules := rules.map compile)) (initial known) =
      (finalRows rules known : Set Syntax) := by
  classical
  apply Set.Subset.antisymm
  · apply (Mettapedia.GSLT.OpenEnded.ChaoticIteration.isLeast_target _ _).2
    constructor
    · exact Finset.subset_union_left
    · intro firing value produced
      obtain ⟨rule, inProgram, compiled⟩ := List.mem_map.mp firing.installed
      have present : ∀ row ∈ firing.selected, row ∈ known.map (fact "known") ∨
          ∃ output ∈ {v | v ∈ round rules known}, row = fact "published" output := by
        intro row member
        have inRows := produced.1 (Finset.mem_coe.mpr (List.mem_toFinset.mpr member))
        rcases Finset.mem_union.mp (Finset.mem_coe.mp inRows) with seed | published
        · exact Or.inl (List.mem_toFinset.mp seed)
        · obtain ⟨output, included, same⟩ := List.mem_map.mp (List.mem_toFinset.mp published)
          exact Or.inr ⟨output, included, same.symm⟩
      have matched := firing.matched
      rw [← compiled] at matched
      obtain ⟨answer, enabled, same⟩ := selected_sound known _ rule.body firing.selected [] firing.assignment present matched
      have bound := head_is_bound (safe rule inProgram) known enabled
      cases received : instantiateAtom answer rule.head with
      | none => simp [received] at bound
      | some output =>
        have posted : output ∈ round rules known :=
          List.mem_flatMap.mpr ⟨rule, inProgram, List.mem_filterMap.mpr ⟨answer, enabled, received⟩⟩
        have out : value = fact "published" output := by
          have eq : value = applySubst firing.assignment firing.rule.make := Finset.mem_singleton.mp produced.2
          rw [eq, ← compiled, ← same]
          exact apply_atom_of_instance _ _ _ _ received
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨output, posted, out.symm⟩))
  · intro value member
    rcases Finset.mem_union.mp (Finset.mem_coe.mp member) with seed | newlyPublished
    · exact RuleSyntax.SetStoreClosure.seed_subset_closure _ _ seed
    · obtain ⟨output, posted, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp newlyPublished)
      obtain ⟨rule, selected, enabled⟩ := List.mem_flatMap.mp posted
      obtain ⟨answer, matched, issued⟩ := List.mem_filterMap.mp enabled
      obtain ⟨chosen, included, witness⟩ := selected_complete known rule.body [] answer matched
      let firing : Firing (rules.map compile) :=
        ⟨compile rule, List.mem_map.mpr ⟨rule, selected, rfl⟩, chosen, bindings answer, witness⟩
      apply RuleSyntax.SetStoreClosure.closure_closed _ _ firing
      constructor
      · intro row present
        exact RuleSyntax.SetStoreClosure.seed_subset_closure _ _
          (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp present)))
      · change fact "published" output ∈ ({applySubst (bindings answer) (atom "published" rule.head)} : Finset Syntax)
        rw [apply_atom_of_instance _ _ _ _ issued]
        exact Finset.mem_singleton_self _

theorem terminal_round (rules : Program) (known : List GroundAtom)
    (safe : ∀ rule ∈ rules, rangeRestricted rule = true) (after : Finset Syntax)
    (run : Relation.ReflTransGen (RuleSyntax.SetStoreClosure.Step (effect (rules := rules.map compile))) (initial known) after)
    (settled : RuleSyntax.SetStoreClosure.Terminal (effect (rules := rules.map compile)) after) :
    after = finalRows rules known := by
  exact Finset.coe_injective
    ((RuleSyntax.SetStoreClosure.terminal_eq_closure _ _ run settled).trans (emitted_closure rules known safe))

theorem published_iff (rules : Program) (known : List GroundAtom) (output : GroundAtom) :
    fact "published" output ∈ finalRows rules known ↔ output ∈ round rules known := by
  constructor
  · intro member
    rcases Finset.mem_union.mp member with seed | produced
    · obtain ⟨other, _, equal⟩ := List.mem_map.mp (List.mem_toFinset.mp seed)
      have impossible := congrArg (readFact "published") equal
      simp [readFact_other (by decide : "known" ≠ "published")] at impossible
    · obtain ⟨other, included, equal⟩ := List.mem_map.mp (List.mem_toFinset.mp produced)
      have same : other = output := Option.some.inj (by simpa only [readFact_fact] using congrArg (readFact "published") equal)
      exact same ▸ included
  · intro present
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, present, rfl⟩))

def ruleSyntax (ruleNumber : Nat) (rule : ReadMake) : Syntax :=
  .expression [.symbol "transform", .symbol s!"r{ruleNumber}",
    .expression (.symbol "read" :: rule.read), .expression [.symbol "make", rule.make]]

def ruleText? (ruleNumber : Nat) (rule : ReadMake) : Option String :=
  ReadAfterRender.render? (ruleSyntax ruleNumber rule)

theorem ruleText_readback (ruleNumber : Nat) (rule : ReadMake) {text : String}
    (emitted : ruleText? ruleNumber rule = some text) :
    SpaceSemantics.readSource text = .ok [ruleSyntax ruleNumber rule] :=
  ReadAfterRender.readSource_render emitted ⟨_, rfl⟩

def emit? (program : Program) : Option (List String) := do
  if program.all rangeRestricted then
    (program.map compile).zipIdx.mapM fun (rule, number) => ruleText? number rule
  else none

end Mettapedia.GSLT.Compilation.TransformHornRound
