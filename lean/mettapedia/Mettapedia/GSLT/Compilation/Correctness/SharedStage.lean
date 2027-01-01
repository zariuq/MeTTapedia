module

public import Mettapedia.GSLT.Compilation.Correctness.MemberClasses
public import Mettapedia.GSLT.Compilation.Correctness.SharedMemberSteps
public import Mettapedia.GSLT.Compilation.Correctness.DependentRuleMaps
public import Mettapedia.GSLT.Compilation.Correctness.DependentDirectMaps
public import Mettapedia.GSLT.Compilation.Correctness.DeterminedReadings
public import Mettapedia.GSLT.Compilation.Correctness.FormationImages
public import Mettapedia.GSLT.Compilation.Correctness.FamilyConversion
public import Mettapedia.GSLT.Core.IndOperational
public import Mettapedia.GSLT.Core.OperationalColimitStageFactorization
public import Mettapedia.GSLT.Core.OperationalRealization
public import Mettapedia.OSLF.Framework.GSLTTypeSynthesis

/-!
# Transport along maps of dependent stages

A stage consists of an authored reading with its formation theory. A map
carries the evidence for each use of a rule, including the selected member
of a collection. In a filtered diagram, each finite
non-equational movement in the colimit has a witness at a common stage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.GSLT.LanguageDef
  (LanguageDefSymbolMap mapPattern mapPattern_id mapPattern_comp isGroundAt_mapPattern
   mapTypeExpr mapTypeExpr_id mapTypeExpr_comp mapTypeDecl mapTypeDecl_id mapTypeDecl_comp
   mapRewriteRule mapRewriteRule_id mapRewriteRule_comp mapPremise mapGrammarRule mapGrammarRule_id
   mapGrammarRule_comp mapEquation_id mapTermParam mapRuleBindingSpec mapMetavariableOccurrence)
open Mettapedia.GSLT.LanguageDef.StructuralRenamingSemantics (mapBindings)
open Mettapedia.GSLT.LanguageDef.SymbolMapSimulation
  (lookup_mapBindings lookup_mapBindings_collection mapBindings_bindParameter)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.SchematicTransport
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.PremiseValues
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

/-! ## Generic `guard_forAll_stage_transport` on `Classes` & `ForAllValid` -/

/-- Set-image transport for quantified collection guards: whenever `f : α → β` preserves
equivalence (`C.relation.r x y → D.relation.r (f x) (f y)`):
1. deduplicating the image of stage-1 representatives agrees with deduplicating the mapped list,
2. the number of stage-2 set representatives is at most the number of stage-1 set representatives,
3. any `D`-respecting predicate `P : β → Prop` holds on all stage-2 representatives iff `P ∘ f`
   holds on all stage-1 representatives. -/
theorem guard_forAll_stage_transport_set {α β : Type}
    (C : Classes α) (D : Classes β) (f : α → β)
    (hPres : ∀ x y, C.relation.r x y → D.relation.r (f x) (f y)) :
    (∀ xs : List α, D.distinct ((C.distinct xs).map f) = D.distinct (xs.map f)) ∧
    (∀ xs : List α, (D.visits .hashSet (xs.map f)).length ≤ (C.visits .hashSet xs).length) ∧
    (∀ (P : β → Prop), (∀ u v, D.relation.r u v → P v → P u) →
      ∀ xs : List α,
        (∀ b ∈ D.visits .hashSet (xs.map f), P b) ↔
        (∀ a ∈ C.visits .hashSet xs, P (f a))) := by
  have hImg : ∀ xs : List α, D.distinct ((C.distinct xs).map f) = D.distinct (xs.map f) :=
    (C.image_iff_preserves D f).mpr hPres
  refine ⟨hImg, ?_, ?_⟩
  · intro xs
    simp only [Classes.visits, beq_self_eq_true, ↓reduceIte]
    rw [← hImg xs]
    calc
      (D.distinct ((C.distinct xs).map f)).length
        ≤ ((C.distinct xs).map f).length := (D.sublist _).length_le
      _ = (C.distinct xs).length := List.length_map _
  · intro P hResp xs
    have hRespPull : ∀ x y, C.relation.r x y → P (f y) → P (f x) :=
      fun x y hxy hy => hResp (f x) (f y) (hPres x y hxy) hy
    rw [D.universal .hashSet (xs.map f) P hResp,
        C.universal .hashSet xs (fun a => P (f a)) hRespPull]
    constructor
    · intro h a ha
      exact h (f a) (List.mem_map_of_mem ha)
    · intro h b hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact h a ha

/-- Exact representative-slot transport for quantified set guards: stage-2 representatives
equal the mapped stage-1 representatives (preserving exact slot order and citation count)
for all input lists if and only if `f` both preserves and reflects equivalence. -/
theorem guard_forAll_stage_transport_exact {α β : Type}
    (C : Classes α) (D : Classes β) (f : α → β) :
    (∀ xs : List α, D.visits .hashSet (xs.map f) = (C.visits .hashSet xs).map f) ↔
      (∀ x y, D.relation.r (f x) (f y) ↔ C.relation.r x y) := by
  simpa [Classes.visits] using C.exact_visits_iff D f

/-- Bag and vector quantified guard transport: exact multiplicity and positional order are
preserved unconditionally for `HashBag` and `Vec` across every map `f`. -/
theorem guard_forAll_stage_transport_bag_vec {α β : Type}
    (C : Classes α) (D : Classes β) (f : α → β) (xs : List α) :
    D.visits .hashBag (xs.map f) = (C.visits .hashBag xs).map f ∧
    D.visits .vec (xs.map f) = (C.visits .vec xs).map f ∧
    (D.visits .hashBag (xs.map f)).length = (C.visits .hashBag xs).length ∧
    (D.visits .vec (xs.map f)).length = (C.visits .vec xs).length := by
  simp [Classes.bag, Classes.vector]

/-- Under the live equational `ForAllValid` semantics, a quantified collection guard holds on
`elems` if and only if every element `e ∈ elems` admits a valid equational premise witness. -/
theorem forAllValid_equational_iff_forall {input : ReferenceStep.Inputs} {env : RelationEnv}
    {lang : LanguageDef.Source} {T : Setoid Pattern}
    {sites : Frame} {bs : Bindings} {param : String} {body : Premise} :
    ∀ (elems : List Pattern),
      (∃ ws : List Witness,
        ReferenceStep.Inputs.ForAllValid input env lang sites bs param body elems ws (.equational T)) ↔
      (∀ e ∈ elems, ∃ w res,
        ReferenceStep.Inputs.PremiseValid input env lang sites (bindParameter bs param e) body w res (.equational T))
  | [] => by
      constructor
      · intro _ _ h; cases h
      · intro _; exact ⟨[], .equationalNil⟩
  | e :: rest => by
      constructor
      · rintro ⟨ws, hValid⟩
        cases hValid with
        | equationalCons hHead hTail =>
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hR
            · exact ⟨_, _, hHead⟩
            · exact (forAllValid_equational_iff_forall rest).mp ⟨_, hTail⟩ x hR
      · intro hAll
        obtain ⟨w, _, hHead⟩ := hAll e List.mem_cons_self
        obtain ⟨ws, hTail⟩ := (forAllValid_equational_iff_forall rest).mpr
          (fun x hx => hAll x (List.mem_cons_of_mem _ hx))
        exact ⟨w :: ws, .equationalCons hHead hTail⟩

/-- Permutation and duplicate invariance of live `ForAllValid` when `elems₁` and `elems₂` have
identical membership sets. -/
theorem forAllValid_equational_mem_iff {input : ReferenceStep.Inputs} {env : RelationEnv}
    {lang : LanguageDef.Source} {T : Setoid Pattern}
    {sites : Frame} {bs : Bindings} {param : String} {body : Premise}
    {elems₁ elems₂ : List Pattern} (hMem : ∀ e, e ∈ elems₁ ↔ e ∈ elems₂) :
    (∃ ws, ReferenceStep.Inputs.ForAllValid input env lang sites bs param body elems₁ ws (.equational T)) ↔
    (∃ ws, ReferenceStep.Inputs.ForAllValid input env lang sites bs param body elems₂ ws (.equational T)) := by
  rw [forAllValid_equational_iff_forall, forAllValid_equational_iff_forall]
  exact ⟨fun h e he => h e ((hMem e).mpr he), fun h e he => h e ((hMem e).mp he)⟩

/-- Contrast with unguarded `Classes.visits .hashSet`: when two distinct elements `x ≠ y` are
identified by `C.relation.r x y`, a non-respecting predicate (`fun a => a = x`) gives opposite
verdicts on `[y, x]` vs `[x, y]` under `C.visits .hashSet`. -/
theorem unguarded_hashSet_order_dependent {α : Type} (C : Classes α)
    {x y : α} (hEq : C.relation.r x y) (hNe : x ≠ y) :
    (∀ a ∈ C.visits .hashSet [y, x], a = x) ∧
    ¬ (∀ a ∈ C.visits .hashSet [x, y], a = x) := by
  have hXY := (C.compares x y).mpr hEq
  have hYX := (C.compares y x).mpr (C.relation.iseqv.symm hEq)
  refine ⟨?_, ?_⟩
  · simp [Classes.visits, Classes.distinct, hYX]
  · simp [Classes.visits, Classes.distinct, hXY, hNe.symm]

/-! ## Generalized `WithTyping.Trace` Transport and `ResolvedEquations.equality` Support -/

section WithTypingTransport

variable {s : LanguageDefSymbolMap} {env next : RelationEnv} {l k : LanguageDef.Source}
  (r : Rules s env next l k)
  {S : TypedOccurrences.Sites l} {T : TypedOccurrences.Sites k}
  {judge₁ judge₂ : TypedOccurrences.Typing}

/-- Site alignment decoupled from a fixed `PresentationMap` (depends only on `s` and `r.index`). -/
def SiteAligned (s : LanguageDefSymbolMap) (index : Nat → Nat)
    (S : TypedOccurrences.Sites l) (T : TypedOccurrences.Sites k) (i : S.Site) (j : T.Site) : Prop :=
  (T.index j).val = index (S.index i).val ∧
  T.formation j = FormationImages.formation s (S.formation i) ∧
  T.rule j = mapRewriteRule s (S.rule i)

private theorem withTyping_values
    (hJudge : ∀ Γ x a, judge₁ Γ x a → judge₂ (FormationImages.types s Γ) (mapPattern s x) (mapTypeExpr s a))
    {Γ Ω : List TypeExpr} {xs : List Pattern} {ts : List TypeExpr}
    (h : List.Forall₂ (judge₁ (Ω ++ Γ)) xs ts) :
    List.Forall₂ (judge₂ (FormationImages.types s Ω ++ FormationImages.types s Γ))
      (xs.map (mapPattern s)) (FormationImages.types s ts) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    have head := hJudge _ _ _ a
    rw [FormationImages.types, List.map_append] at head
    exact .cons head ih

private theorem withTyping_assigned
    (hJudge : ∀ Γ x a, judge₁ Γ x a → judge₂ (FormationImages.types s Γ) (mapPattern s x) (mapTypeExpr s a))
    {Γ : List TypeExpr} {xs : TypedOccurrences.Context} {before : Bindings}
    (h : TypedOccurrences.WithTyping.Assigned judge₁ Γ xs before) :
    TypedOccurrences.WithTyping.Assigned judge₂ (FormationImages.types s Γ)
      (FormationImages.locals s xs) (mapBindings s before) := by
  intro x Δ a m t eq
  obtain ⟨⟨y, δ, c⟩, inside, e⟩ := List.mem_map.mp m
  cases e
  rw [lookup_mapBindings] at eq
  obtain ⟨v, read, rfl⟩ := Option.map_eq_some_iff.mp eq
  have yes := hJudge _ _ _ (h y δ c inside v read)
  rw [FormationImages.types, List.map_append] at yes
  exact yes

private theorem siteAligned_image {i : S.Site} {j : T.Site}
    (ok : SiteAligned s r.index S T i j) :
    Mettapedia.GSLT.LanguageDef.SchematicTransport.Image s (S.rule i) (T.rule j) := by
  rw [ok.2.2]
  exact Mettapedia.GSLT.LanguageDef.SchematicTransport.declared s (S.rule i)

mutual
theorem withTyping_trace_transport
    (hJudge : ∀ Γ x a, judge₁ Γ x a → judge₂ (FormationImages.types s Γ) (mapPattern s x) (mapTypeExpr s a))
    {Γ a b x w y} (tr : TypedOccurrences.WithTyping.Trace env l S judge₁ Γ a b x w y)
    {ys : List T.Site} (ok : List.Forall₂ (SiteAligned s r.index S T) (TypedFirings.visits tr) ys) :
    ∃ tr' : TypedOccurrences.WithTyping.Trace next k T judge₂ (FormationImages.types s Γ)
      (mapTypeExpr s a) (mapTypeExpr s b) (mapPattern s x) (r.carry w) (mapPattern s y),
      TypedFirings.visits tr' = ys :=
  match tr with
  | .rule (initial := initial) (final := final) (proofs := proofs) i source matched initially children made target => by
    rw [TypedFirings.visits] at ok
    obtain ⟨j, rest, atSite, tail, rfl⟩ := List.forall₂_cons_left_iff.mp ok
    have mapped := siteAligned_image r atSite
    have send := withTyping_ports_transport hJudge children mapped.start tail
    have form : T.formation j = FormationImages.formation s (S.formation i) := atSite.2.1
    have pair : ∃ cs : TypedOccurrences.WithTyping.Ports next k T judge₂ (FormationImages.types s Γ)
        (Inputs.schematic.start (T.rule j)) (T.formation j).locals (mapBindings s initial)
          (T.rule j).premises (T.formation j).premises (r.carryList proofs) (mapBindings s final),
        TypedFirings.portVisits cs = rest := by
      rw [mapped.premises, form]
      exact send
    obtain ⟨cs, points⟩ := pair
    have before : judge₂ (FormationImages.types s Γ) (mapPattern s x) (T.formation j).input := by
      rw [form]
      exact hJudge _ _ _ source
    have after : judge₂ (FormationImages.types s Γ) (mapPattern s y) (T.formation j).output := by
      rw [form]
      exact hJudge _ _ _ target
    have entered : TypedOccurrences.WithTyping.Assigned judge₂ (FormationImages.types s Γ)
        (T.formation j).locals (mapBindings s initial) := by
      rw [form]
      exact withTyping_assigned hJudge initially
    have aEq : (T.formation j).input = mapTypeExpr s (S.formation i).input :=
      congrArg TypedOccurrences.Formation.input form
    have bEq : (T.formation j).output = mapTypeExpr s (S.formation i).output :=
      congrArg TypedOccurrences.Formation.output form
    rw [← aEq, ← bEq, Rules.carry, ← atSite.1]
    refine ⟨.rule j before ((mapped.matchLeft _).mem matched) entered cs
      (mapped.result r.reserved final made) after, ?_⟩
    rw [TypedFirings.visits, points]
termination_by structural tr

theorem withTyping_port_transport
    (hJudge : ∀ Γ x a, judge₁ Γ x a → judge₂ (FormationImages.types s Γ) (mapPattern s x) (mapTypeExpr s a))
    {Γ Ω α bs p d w out} (tr : TypedOccurrences.WithTyping.Port env l S judge₁ Γ Ω α bs p d w out)
    {β : Frame} (m : Frames s α β)
    {ys : List T.Site} (ok : List.Forall₂ (SiteAligned s r.index S T) (TypedFirings.childVisits tr) ys) :
    ∃ tr' : TypedOccurrences.WithTyping.Port next k T judge₂ (FormationImages.types s Γ)
      (FormationImages.types s Ω) β (mapBindings s bs) (mapPremise s p) (FormationImages.demand s d)
        (r.carry w) (mapBindings s out), TypedFirings.childVisits tr' = ys :=
  match tr with
  | .fresh (c := c) holds => by
    rw [TypedFirings.childVisits, List.forall₂_nil_left_iff] at ok
    subst ys
    exact ⟨.fresh (m.guard r.reserved r.providers (q := .freshness c) rfl holds), rfl⟩
  | .relation (j := name) (args := args) holds typed => by
    rw [TypedFirings.childVisits, List.forall₂_nil_left_iff] at ok
    subst ys
    obtain ⟨tuple, seen, good⟩ := typed
    have offer := m.offer r.reserved _ 0 args seen
    exact ⟨.relation (m.guard r.reserved r.providers (q := .relationQuery name args) rfl holds)
      ⟨_, offer, withTyping_values hJudge good⟩, rfl⟩
  | .call ends form depth sent child got merged => by
    rw [TypedFirings.childVisits] at ok
    have sub := withTyping_trace_transport hJudge child ok
    rw [FormationImages.types, List.map_append] at sub
    obtain ⟨tr', order⟩ := sub
    have input := m.request r.reserved _ _ _ _ sent
    have output := (m.outputs r.reserved _ _ _ _ (enter s _ _ _)).mem got
    refine ⟨.call (Rules.endpoints _ ends) (FormationImages.call _ form) ?_ ?_ tr' ?_
      (resolve s _ _ _ _ merged), ?_⟩
    · rw [FormationImages.types, List.length_map, depth, m.level]
    · rw [m.level]; exact input
    · rw [m.level]; exact output
    · exact order
  | .each (c := c) (x := x) (p := p) lookup common children => by
    rw [TypedFirings.childVisits] at ok
    have sub := withTyping_members_transport hJudge children (m.localSites c x p) ok
    rw [FormationImages.shared] at sub
    obtain ⟨cs, order⟩ := sub
    have same := FormationImages.scopes s common
    refine ⟨.each (lookup_mapBindings_collection _ lookup) ?_ cs, ?_⟩
    · rw [m.sites c]; exact same
    · exact order
termination_by structural tr

theorem withTyping_members_transport
    (hJudge : ∀ Γ x a, judge₁ Γ x a → judge₂ (FormationImages.types s Γ) (mapPattern s x) (mapTypeExpr s a))
    {Γ Ω Λ α before x a p d elems ws}
    (tr : TypedOccurrences.WithTyping.Members env l S judge₁ Γ Ω Λ α before x a p d elems ws)
    {β : Frame} (m : Frames s α β)
    {ys : List T.Site} (ok : List.Forall₂ (SiteAligned s r.index S T) (TypedFirings.memberVisits tr) ys) :
    ∃ tr' : TypedOccurrences.WithTyping.Members next k T judge₂ (FormationImages.types s Γ)
      (FormationImages.types s Ω) (FormationImages.types s Λ) β (mapBindings s before) x (mapTypeExpr s a)
      (mapPremise s p) (FormationImages.demand s d) (elems.map (mapPattern s))
      (r.carryList ws), TypedFirings.memberVisits tr' = ys :=
  match tr with
  | .nil => by
    rw [TypedFirings.memberVisits, List.forall₂_nil_left_iff] at ok
    subst ys
    exact ⟨.nil, rfl⟩
  | .cons result typed child tail => by
    rw [TypedFirings.memberVisits] at ok
    obtain ⟨front, back, rfl, head, rest⟩ := FormationImages.divide ok
    have one := withTyping_port_transport hJudge child m head
    rw [mapBindings_bindParameter] at one
    obtain ⟨q, hq⟩ := one
    obtain ⟨qs, hqs⟩ := withTyping_members_transport hJudge tail m rest
    have good := hJudge _ _ _ typed
    rw [FormationImages.types, List.map_append] at good
    exact ⟨.cons _ good q qs, by erw [TypedFirings.memberVisits, hq, hqs]⟩
termination_by structural tr

theorem withTyping_ports_transport
    (hJudge : ∀ Γ x a, judge₁ Γ x a → judge₂ (FormationImages.types s Γ) (mapPattern s x) (mapTypeExpr s a))
    {Γ α xs before ps ds ws after}
    (tr : TypedOccurrences.WithTyping.Ports env l S judge₁ Γ α xs before ps ds ws after)
    {β : Frame} (m : Frames s α β)
    {ys : List T.Site} (ok : List.Forall₂ (SiteAligned s r.index S T) (TypedFirings.portVisits tr) ys) :
    ∃ tr' : TypedOccurrences.WithTyping.Ports next k T judge₂ (FormationImages.types s Γ) β
      (FormationImages.locals s xs) (mapBindings s before) (ps.map (mapPremise s))
      (ds.map (FormationImages.demand s)) (r.carryList ws) (mapBindings s after),
      TypedFirings.portVisits tr' = ys :=
  match tr with
  | .nil values => by
    rw [TypedFirings.portVisits, List.forall₂_nil_left_iff] at ok
    subst ys
    exact ⟨.nil (FormationImages.carryFillers s hJudge values), rfl⟩
  | .cons middle head valid tail => by
    rw [TypedFirings.portVisits] at ok
    obtain ⟨front, back, rfl, first, rest⟩ := FormationImages.divide ok
    obtain ⟨q, hq⟩ := withTyping_port_transport hJudge head m first
    obtain ⟨qs, hqs⟩ := withTyping_ports_transport hJudge tail m.next rest
    exact ⟨.cons _ q (withTyping_assigned hJudge valid) qs, by erw [TypedFirings.portVisits, hq, hqs]⟩
termination_by structural tr
end

end WithTypingTransport

/-- Environment monotonicity of `ResolvedEquations.equality` (via identity `PresentationMap`). -/
theorem resolvedEquality_mono_env {base l : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}
    {env₁ env₂ : RelationEnv}
    (hEnv : ∀ rel req tup, tup ∈ env₁.tuples rel req → tup ∈ env₂.tuples rel req)
    {x y : Pattern}
    (h : (ResolvedEquations.equality base R env₁).r x y) :
    (ResolvedEquations.equality base R env₂).r x y := by
  obtain ⟨B, hB⟩ := h
  let pm : PresentationMap env₁ env₂ B.language B.language :=
    { symbols := .id
      rules := ⟨fun _ => rfl,
        ⟨rfl, fun rel args tuple ht => by
          have hMap : ∀ xs : List Pattern, xs.map (mapPattern .id) = xs := fun xs =>
            (List.map_congr_left fun p _ => mapPattern_id p).trans (List.map_id xs)
          change tuple.map (mapPattern .id) ∈ env₂.tuples rel (args.map (mapPattern .id))
          rw [hMap tuple, hMap args]
          exact hEnv rel args tuple ht⟩,
        id, fun i r hr => by rwa [mapRewriteRule_id]⟩
      types := fun t ht => by rwa [mapTypeDecl_id]
      terms := fun t ht => by rwa [mapGrammarRule_id]
      equations := fun e he => by rwa [mapEquation_id] }
  have hConv := pm.conversion hB
  change (equivalentSetoid env₂ B.language).r (mapPattern .id x) (mapPattern .id y) at hConv
  rw [mapPattern_id, mapPattern_id] at hConv
  exact ⟨B, hConv⟩

/-- Contextual congruence of `ResolvedEquations.equality`. -/
theorem resolvedEquality_fill {base l : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}
    {env : RelationEnv} {s t : Pattern}
    (h : (ResolvedEquations.equality base R env).r s t)
    (c : DerivedContexts.OneHoleContext) :
    (ResolvedEquations.equality base R env).r (c.fill s) (c.fill t) := by
  obtain ⟨D, same⟩ := h
  exact ⟨D, AuthoredStages.Expansion.fill _ _ c same⟩

/-- Support characterization for `ResolvedEquations.equality` along a symbol map `s`
preserving constructor declarations (`Terms s l k`), mirroring `FamilyConversion.supported_iff`. -/
theorem resolvedEquality_supported_iff
    {baseA baseB lA lB : LanguageDef.Source}
    {RA : TypedOccurrenceReader.Reading lA} {RB : TypedOccurrenceReader.Reading lB}
    {envA envB : RelationEnv}
    {s : LanguageDefSymbolMap} (hTerms : Terms s lA lB) :
    (∀ (d n : ℕ) (x y : Pattern) (v : ResolvedEquations.Visit baseA RA)
       (side : ScopedEquationExecution.Orientation),
       (v, side, y) ∈ ResolvedEquations.answers baseA RA envA d x n →
       ∃ m, mapPattern s y ∈ ResolvedEquations.representatives baseB RB envB (mapPattern s x) m) ↔
    (∀ {x y : Pattern},
      (ResolvedEquations.equality baseA RA envA).r x y →
      (ResolvedEquations.equality baseB RB envB).r (mapPattern s x) (mapPattern s y)) := by
  constructor
  · rintro ok x y ⟨D, h⟩
    rw [← equivalent_fixed] at h
    change Relation.EqvGen _ x y at h
    induction h with
    | refl => exact (ResolvedEquations.equality baseB RB envB).iseqv.refl _
    | symm _ _ _ ih => exact (ResolvedEquations.equality baseB RB envB).iseqv.symm ih
    | trans _ _ _ _ _ a b => exact (ResolvedEquations.equality baseB RB envB).iseqv.trans a b
    | rel _ _ edge =>
      cases edge with
      | apply c arg =>
        rw [← LanguageDef.CIGSLT.mapOneHoleContext_fill,
            ← LanguageDef.CIGSLT.mapOneHoleContext_fill]
        apply resolvedEquality_fill
        rcases arg with hStruct | ⟨e, known, side, d, used⟩
        · let E : ResolvedEquations.Tables baseB RB := ⟨[], []⟩
          have termsDE : Terms s D.language E.language := hTerms
          refine ⟨E, ?_⟩
          rw [← equivalent_fixed]
          exact .rel _ _ (.apply .hole (.inl (termsDE.structural hStruct)))
        · obtain ⟨v, member, rfl⟩ := List.mem_map.mp known
          obtain ⟨n, later⟩ := (ResolvedEquations.answers_exact baseA RA envA d _).complete
            (v, side, _) ⟨D, member, used⟩
          obtain ⟨k, seen⟩ := ok d n _ _ v side (later n le_rfl)
          exact (ResolvedEquations.representatives_exact baseB RB envB _).sound k _ seen
  · intro preserve d n x y v side used
    obtain ⟨k, appears⟩ := ResolvedEquations.reciprocal baseA RA envA _ _ used .hole
    have same : (ResolvedEquations.equality baseA RA envA).r x y :=
      (ResolvedEquations.representatives_exact baseA RA envA _).sound k _ (appears k le_rfl).1
    obtain ⟨m, visible⟩ :=
      (ResolvedEquations.representatives_exact baseB RB envB _).complete _ (preserve same)
    exact ⟨m, visible m le_rfl⟩

/-! ## Live `SharedStage n` Category, `Hom`, `mapEvent`, and `sharedOperational` -/

/-- Translate a guard relation query along a host symbol map. -/
def mapUse (s : LanguageDefSymbolMap) (u : RelationReads.Use) : RelationReads.Use :=
  ⟨s.relation u.relation, u.request.map (mapPattern s), u.result.map (mapPattern s)⟩

@[simp] theorem mapUse_id (u : RelationReads.Use) : mapUse .id u = u := by
  cases u with
  | mk rel req res =>
    have hMap : ∀ xs : List Pattern, xs.map (mapPattern .id) = xs := fun xs =>
      (List.map_congr_left fun p _ => mapPattern_id p).trans (List.map_id xs)
    change RelationReads.Use.mk rel (req.map (mapPattern .id)) (res.map (mapPattern .id)) = _
    rw [hMap req, hMap res]

theorem mapUse_comp (s t : LanguageDefSymbolMap) (u : RelationReads.Use) :
    mapUse (s.comp t) u = mapUse t (mapUse s u) := by
  cases u
  simp only [mapUse, LanguageDefSymbolMap.comp, List.map_map]
  refine congrArg₂ (RelationReads.Use.mk _) ?_ ?_
  · exact List.map_congr_left fun p _ => mapPattern_comp s t p
  · exact List.map_congr_left fun p _ => mapPattern_comp s t p

/-- An authored dependent-collection movement stage backed directly by
`SharedJudgments.Reading` and `SharedMovements` (`reading.ObjectProgram`),
retiring handwritten host languages. -/
structure SharedStage (n : Nat) where
  files : ModuleGrammar.Files Atom
  reading : SharedJudgments.Reading files
  program : reading.ObjectProgram
  context : DependentJudgments.Context n
  assumptions : List (DependentJudgments.Call reading.language.judgments n)
  ready : reading.Ready ⟨n, context, assumptions⟩
  callerTypes : List TypeExpr
  callerShape : DependentJudgments.Objects.parameters reading.language.entry context = some callerTypes
  env : RelationEnv
  domain : DependentJudgments.Objects.Domain

namespace SharedStage

variable {n : Nat} (A : SharedStage n)

abbrev caller : A.reading.Caller := ⟨n, A.context, A.assumptions⟩

/-- Typed dependent object state at `A.caller`, carrying full profile evidence
(`Objects.Admissible`) and grammatical shape (`Objects.shape`). -/
structure State where
  ty : DependentJudgments.Term n
  term : Pattern
  formed : DependentJudgments.Objects.Admissible A.reading.language.entry A.context term ty
  sort : TypeExpr
  shape : DependentJudgments.Objects.shape A.reading.language.entry ty = some sort

@[ext] theorem State.ext {x y : A.State}
    (hTy : x.ty = y.ty) (hTerm : x.term = y.term) (hSort : x.sort = y.sort) : x = y := by
  cases x; cases y; cases hTy; cases hTerm; cases hSort; rfl

/-- Live `SharedMovements` boundary induced by any pair of states. -/
def boundary (x y : A.State) : A.reading.Boundary A.caller x.ty y.ty :=
  ⟨A.callerTypes, x.sort, y.sort, A.callerShape, x.shape, y.shape⟩

/-- Conversion in the dependent signature of the caller. The outer
sort describes the shape of the operands and forgets family indices. -/
abbrev Convertible (a b : DependentJudgments.Term n) : Prop :=
  let R := DependentJudgments.rules A.reading.language.entry
  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Conv
    R.headEq a b R.computation

/-- Conversion of the actual endpoint types and equality of their
objects with finite support authorized by this caller. -/
def Equiv (x y : A.State) : Prop :=
  x.sort = y.sort ∧ A.Convertible x.ty y.ty ∧
  ∃ support : List RelationReads.Use,
    (∀ u ∈ support, A.reading.grant A.caller u) ∧
    (ResolvedEquations.equality A.reading.entry.literals A.program.reading
      (RelationReads.extend A.env support)).r x.term y.term

theorem equiv_iseqv : Equivalence A.Equiv where
  refl x := ⟨rfl, .refl _, [], (fun _ h => nomatch h), (ResolvedEquations.equality _ _ _).iseqv.refl x.term⟩
  symm := by
    rintro x y ⟨hSort, hType, support, hAuth, hEq⟩
    exact ⟨hSort.symm, .symm _ _ hType, support, hAuth, (ResolvedEquations.equality _ _ _).iseqv.symm hEq⟩
  trans := by
    rintro x y z ⟨hSort1, hType1, s1, hA1, hE1⟩ ⟨hSort2, hType2, s2, hA2, hE2⟩
    refine ⟨hSort1.trans hSort2, .trans _ _ _ hType1 hType2, s1 ++ s2, ?_, ?_⟩
    · intro u hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact hA1 u h1
      · exact hA2 u h2
    · have hMono1 : ∀ rel req tup,
          tup ∈ (RelationReads.extend A.env s1).tuples rel req →
          tup ∈ (RelationReads.extend A.env (s1 ++ s2)).tuples rel req := by
        intro rel req tup ht
        simp only [RelationReads.extend, List.mem_append, List.filterMap_append] at ht ⊢
        rcases ht with hE | hS
        · exact Or.inl hE
        · exact Or.inr (Or.inl hS)
      have hMono2 : ∀ rel req tup,
          tup ∈ (RelationReads.extend A.env s2).tuples rel req →
          tup ∈ (RelationReads.extend A.env (s1 ++ s2)).tuples rel req := by
        intro rel req tup ht
        simp only [RelationReads.extend, List.mem_append, List.filterMap_append] at ht ⊢
        rcases ht with hE | hS
        · exact Or.inl hE
        · exact Or.inr (Or.inr hS)
      exact (ResolvedEquations.equality _ _ _).iseqv.trans
        (resolvedEquality_mono_env hMono1 hE1)
        (resolvedEquality_mono_env hMono2 hE2)

def equivSetoid : Setoid A.State := ⟨A.Equiv, A.equiv_iseqv⟩

/-- Direct live typed object step from `SharedMovements` / `SharedEvidence`. -/
def DirectStep (x y : A.State) : Prop :=
  ∃ w data, A.program.Source (A.boundary x y) A.env A.domain x.term w y.term data

/-- Direct step is literally equivalent to a live `SharedMovements.ObjectProgram.Event`. -/
theorem directStep_iff_event (x y : A.State) :
    A.DirectStep x y ↔
      ∃ (v : A.reading.Supply A.caller)
        (z : A.program.Event (A.boundary x y) A.env A.domain v x.term),
        z.target = y.term := by
  constructor
  · rintro ⟨w, data, hSrc⟩
    obtain ⟨v, z, _, hTgt, _⟩ := (A.program.event_iff (A.boundary x y) A.env A.domain x.term w y.term data).mpr hSrc
    exact ⟨v, z, hTgt⟩
  · rintro ⟨v, z, hTgt⟩
    exact ⟨z.proof, z.data,
      (A.program.event_iff (A.boundary x y) A.env A.domain x.term z.proof y.term z.data).mp
        ⟨v, z, rfl, hTgt, rfl⟩⟩

/-- Modulo-equation step on `A.State`, subsuming both direct `ObjectProgram.Event`s
and `SharedMemberSteps.MemberStep`s. -/
def Step (x y : A.State) : Prop :=
  ∃ x' y' : A.State, A.Equiv x x' ∧ A.DirectStep x' y' ∧ A.Equiv y' y

theorem step_of_direct {x y : A.State} (h : A.DirectStep x y) : A.Step x y :=
  ⟨x, y, A.equiv_iseqv.refl x, h, A.equiv_iseqv.refl y⟩

/-- Every live `SharedMemberSteps.MemberStep` (with canonical binder metadata on the
collection carrier) induces a live `A.Step`. -/
theorem step_of_memberStep
    {x xF y : A.State} {xs : List Pattern} {site : MemberPresentations.Visit}
    {v : A.reading.Supply A.caller}
    (hOrig : x.term = SharedJudgments.Reading.ObjectProgram.original xs site)
    (hFocus : xF.term = site.focus) (hEqTy : x.ty = xF.ty)
    (hBefore : (MemberPresentations.carrier site.kind xs).hasCanonicalBinderMetadata)
    (hAfter : (MemberPresentations.carrier site.kind site.observed).hasCanonicalBinderMetadata)
    (m : A.program.MemberStep (A.boundary xF y) A.env A.domain v xs site)
    (hTgt : m.event.target = y.term) :
    A.Step x y := by
  have hSort : x.sort = xF.sort := by
    have h1 := x.shape
    rw [hEqTy] at h1
    exact Option.some.inj (h1.symm.trans xF.shape)
  have hConv := m.members.converted
  simp only [MemberPresentations.Visit.comparison,
    Pattern.eraseBinderMetadata_eq_self_of_canonical hBefore,
    Pattern.eraseBinderMetadata_eq_self_of_canonical hAfter] at hConv
  have hAuth : ∀ u ∈ v.answers.map (·.use), A.reading.grant A.caller u :=
    (A.reading.batch A.caller _).mp ⟨v.answers, rfl, v.approved⟩
  have hEquiv : A.Equiv x xF := by
    refine ⟨hSort, hEqTy ▸ .refl _, v.answers.map (·.use), hAuth, ?_⟩
    rw [hOrig, hFocus]
    exact hConv
  have hDir : A.DirectStep xF y := by
    refine (A.directStep_iff_event xF y).mpr ?_
    rcases xF with ⟨tyF, termF, formedF, sortF, shapeF⟩
    dsimp only at hFocus
    subst hFocus
    exact ⟨v, m.event, hTgt⟩
  exact ⟨xF, y, hEquiv, hDir, A.equiv_iseqv.refl y⟩

/-- Live operational GSLT of a `SharedStage`, reusing `GSLT` / `OperationalTheory`
directly (no new modal layer). -/
def toGSLT : GSLT.{0} where
  Term := A.State
  equations := A.equivSetoid
  rewrites := A.Step
  rewrites_resp_left := by
    rintro x y z hXY ⟨x', y', h1, hDir, h2⟩
    exact ⟨z, ⟨x', y', A.equiv_iseqv.trans (A.equiv_iseqv.symm hXY) h1, hDir, h2⟩, A.equiv_iseqv.refl z⟩
  rewrites_resp_right := by
    rintro x y z ⟨x', y', h1, hDir, h2⟩ hYZ
    exact ⟨x', y', h1, hDir, A.equiv_iseqv.trans h2 hYZ⟩

end SharedStage

/-- Non-equational + equational stage morphism `A ⟶ B` between authored
`SharedMovements` stages.

Data consists of 4 fields (`symbols`, `index`, `select`, `templates`), giving a clean
`Hom.ext` and `Category (SharedStage n)`. All transport theorems (`mapState`, `mapGrant`,
`mapEvent`, `mapEquiv`, `mapStep`) are proved from the structural `Prop` fields rather
than assumed. -/
structure SharedStage.Hom {n : Nat} (A B : SharedStage n) where
  -- Data (4 fields)
  symbols : LanguageDefSymbolMap
  index : Nat → Nat
  select : A.program.Visit → B.program.Visit
  templates : DependentJudgments.Templates A.reading.language.judgments B.reading.language.judgments
  -- Dependent judgment & rule realization (Prop)
  realizes : DependentJudgments.Realizes templates
  callerContext : A.context.mapConst templates.names = B.context
  callerAssumptions : A.assumptions.map templates.call = B.assumptions
  -- Host syntax, shifted rewrite ordinals, and chosen-operation alignment (Prop)
  reserved : Reserved symbols
  ambient : Providers symbols A.env B.env
  lookup : ∀ i r, A.program.signature.rewrites[i]? = some r →
    B.program.signature.rewrites[index i]? = some (mapRewriteRule symbols r)
  types : ∀ t, List.Mem t A.program.signature.types →
    List.Mem (mapTypeDecl symbols t) B.program.signature.types
  terms : Terms symbols A.program.signature B.program.signature
  aligned : ∀ v : A.program.Visit,
    SiteAligned symbols index A.program.sites B.program.sites v (select v)
  -- Dependent registry <-> host syntax coupling (Prop)
  readCallMap : ∀ rel args c,
    DependentJudgments.readCall A.reading.language.entry A.reading.language.judgments
      (n := n) (fun _ => none) ⟨rel, args⟩ = some c →
    DependentJudgments.readCall B.reading.language.entry B.reading.language.judgments
      (n := n) (fun _ => none) ⟨symbols.relation rel, args.map (mapPattern symbols)⟩ =
      some (templates.call c)
  shapeMap : ∀ {m} (a : DependentJudgments.Term m) (u : TypeExpr),
    DependentJudgments.Objects.shape A.reading.language.entry a = some u →
    DependentJudgments.Objects.shape B.reading.language.entry (a.mapConst templates.names) =
      some (mapTypeExpr symbols u)
  domainMap : ∀ {m} (Δ : DependentJudgments.Context m) (u : TypeExpr) (a : DependentJudgments.Term m),
    A.domain Δ u = some a →
    B.domain (Δ.mapConst templates.names) (mapTypeExpr symbols u) =
      some (a.mapConst templates.names)
  readMap : ∀ {m} (Γ : DependentJudgments.Context m) (p : Pattern)
      (a v : DependentJudgments.Term m) (fs : List DependentJudgments.Check),
    DependentJudgments.Objects.read A.reading.language.entry Γ p a = some (v, fs) →
    ∃ fs', DependentJudgments.Objects.read B.reading.language.entry
        (Γ.mapConst templates.names) (mapPattern symbols p) (a.mapConst templates.names) =
        some (v.mapConst templates.names, fs') ∧
      (DependentJudgments.Valid A.reading.language.entry fs →
       DependentJudgments.Valid B.reading.language.entry fs')
  -- Authorized equation support (Prop)
  supported : ∀ (support : List RelationReads.Use),
    (∀ u ∈ support, A.reading.grant A.caller u) →
    ∀ (d k : ℕ) (s t : Pattern)
      (v : ResolvedEquations.Visit A.reading.entry.literals A.program.reading)
      (side : ScopedEquationExecution.Orientation),
      (v, side, t) ∈ ResolvedEquations.answers A.reading.entry.literals A.program.reading
        (RelationReads.extend A.env support) d s k →
      ∃ m, mapPattern symbols t ∈
        ResolvedEquations.representatives B.reading.entry.literals B.program.reading
          (RelationReads.extend B.env (support.map (mapUse symbols)))
          (mapPattern symbols s) m

namespace SharedStage.Hom

variable {n : Nat} {A B C : SharedStage n}

@[ext] theorem ext {f g : SharedStage.Hom A B}
    (hSym : f.symbols = g.symbols)
    (hIdx : f.index = g.index)
    (hSel : f.select = g.select)
    (hTpl : f.templates = g.templates) : f = g := by
  cases f; cases g
  cases hSym; cases hIdx; cases hSel; cases hTpl
  rfl

def baseRules (f : SharedStage.Hom A B) :
    Rules f.symbols A.env B.env A.program.signature B.program.signature :=
  ⟨f.reserved, f.ambient, f.index, f.lookup⟩

abbrev carryWitness (f : SharedStage.Hom A B) : Witness → Witness :=
  f.baseRules.carry

/-- Transport of guard requests along `f`. -/
theorem mapRequest (f : SharedStage.Hom A B) {u : RelationReads.Use}
    {q : DependentJudgments.Request A.reading.language.judgments}
    (hReq : A.reading.request A.caller u = some q) :
    B.reading.request B.caller (mapUse f.symbols u) = some (f.templates.request q) := by
  obtain ⟨hGround, c, hRead, rfl⟩ := (DependentJudgments.Guards.request_iff A.caller u q).mp hReq
  apply (DependentJudgments.Guards.request_iff B.caller (mapUse f.symbols u) _).mpr
  refine ⟨?_, f.templates.call c, ?_, ?_⟩
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    rw [isGroundAt_mapPattern]
    exact hGround p hp
  · exact f.readCallMap u.relation u.result c hRead
  · simp [DependentJudgments.Templates.request, f.callerContext, f.callerAssumptions]

/-- Transport of authorized guard grants (`A.reading.grant → B.reading.grant`). -/
theorem mapGrant (f : SharedStage.Hom A B) {u : RelationReads.Use}
    (h : A.reading.grant A.caller u) :
    B.reading.grant B.caller (mapUse f.symbols u) := by
  obtain ⟨q, hReq, hDer⟩ := h
  exact ⟨f.templates.request q, f.mapRequest hReq, f.realizes.preserves hDer⟩

/-- Transport of `Objects.Admissible` at any context depth `m`. -/
theorem mapAdmissible (f : SharedStage.Hom A B) {m : Nat}
    {Γ : DependentJudgments.Context m} {p : Pattern} {a : DependentJudgments.Term m}
    (h : DependentJudgments.Objects.Admissible A.reading.language.entry Γ p a) :
    DependentJudgments.Objects.Admissible B.reading.language.entry
      (Γ.mapConst f.templates.names) (mapPattern f.symbols p) (a.mapConst f.templates.names) := by
  obtain ⟨hG, v, fs, hRead, hVal, hSnoc, hCtx, hTyp⟩ := h
  obtain ⟨fs', hRead', hVal'⟩ := f.readMap Γ p a v fs hRead
  refine ⟨by rw [isGroundAt_mapPattern]; exact hG, v.mapConst f.templates.names, fs',
    hRead', hVal' hVal, hSnoc.mapConst f.realizes.toTyped.constants,
    hCtx.mapConst f.realizes.toTyped.constants,
    hTyp.mapConst f.realizes.toTyped.constants⟩

/-- Induced state map `A.State → B.State`. -/
def mapState (f : SharedStage.Hom A B) (x : A.State) : B.State where
  ty := x.ty.mapConst f.templates.names
  term := mapPattern f.symbols x.term
  formed := by
    have h := f.mapAdmissible x.formed
    rwa [f.callerContext] at h
  sort := mapTypeExpr f.symbols x.sort
  shape := f.shapeMap x.ty x.sort x.shape

private theorem map_domains {m : Nat} (nm : Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.DeclName →
    Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.DeclName)
    (Γ : DependentJudgments.Context m) :
    DependentJudgments.Objects.domains (Γ.mapConst nm) =
      (DependentJudgments.Objects.domains Γ).map (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.mapConst nm) := by
  unfold DependentJudgments.Objects.domains
  rw [List.map_ofFn]
  congr 1
  funext i
  exact Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Ctx.lookup_mapConst nm Γ i.rev

/-- `callerTypes` commutes with `mapTypeExpr f.symbols`. -/
theorem mapCallerTypes (f : SharedStage.Hom A B) :
    A.callerTypes.map (mapTypeExpr f.symbols) = B.callerTypes := by
  have hA := A.callerShape
  unfold DependentJudgments.Objects.parameters at hA
  have hF : List.Forall₂ (fun t u => DependentJudgments.Objects.shape A.reading.language.entry t = some u)
      (DependentJudgments.Objects.domains A.context) A.callerTypes :=
    List.mapM_eq_some_iff_forall₂.mp hA
  have hMapped : List.Forall₂ (fun t u => DependentJudgments.Objects.shape B.reading.language.entry t = some u)
      (DependentJudgments.Objects.domains B.context) (A.callerTypes.map (mapTypeExpr f.symbols)) := by
    rw [← f.callerContext, map_domains, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hF.imp fun t u htu => f.shapeMap t u htu
  have hB' : DependentJudgments.Objects.parameters B.reading.language.entry B.context =
      some (A.callerTypes.map (mapTypeExpr f.symbols)) :=
    List.mapM_eq_some_iff_forall₂.mpr hMapped
  exact Option.some.inj (hB'.symm.trans B.callerShape)

/-- Transport of `Objects.Inhabits`. -/
theorem mapInhabits (f : SharedStage.Hom A B) {m : Nat}
    {Γ : DependentJudgments.Context m} {p : Pattern} {u : TypeExpr}
    (h : DependentJudgments.Objects.Inhabits A.reading.language.entry Γ p u) :
    DependentJudgments.Objects.Inhabits B.reading.language.entry
      (Γ.mapConst f.templates.names) (mapPattern f.symbols p) (mapTypeExpr f.symbols u) := by
  obtain ⟨a, hSh, hAdm⟩ := h
  exact ⟨a.mapConst f.templates.names, f.shapeMap a u hSh, f.mapAdmissible hAdm⟩

/-- Transport of `Objects.Opens` through nested local binders. -/
theorem mapOpens (f : SharedStage.Hom A B) {xs : List TypeExpr}
    {d : DependentJudgments.Objects.Telescope}
    (h : DependentJudgments.Objects.Opens A.reading.language.entry A.context A.domain xs d) :
    DependentJudgments.Objects.Opens B.reading.language.entry B.context B.domain
      (xs.map (mapTypeExpr f.symbols)) ⟨d.1, d.2.mapConst f.templates.names⟩ := by
  induction h with
  | current =>
    rw [List.map_nil, f.callerContext]
    exact .current
  | binder outer read stable ih =>
    exact .binder ih (f.domainMap _ _ _ read) (f.shapeMap _ _ stable)

/-- Transport of `Objects.Formable` across arbitrary extended local frames. -/
theorem mapFormable (f : SharedStage.Hom A B) {ts : List TypeExpr} {p : Pattern} {u : TypeExpr}
    (h : DependentJudgments.Objects.Formable A.reading.language.entry A.context A.domain ts p u) :
    DependentJudgments.Objects.Formable B.reading.language.entry B.context B.domain
      (ts.map (mapTypeExpr f.symbols)) (mapPattern f.symbols p) (mapTypeExpr f.symbols u) := by
  obtain ⟨d, hFrame, hInh⟩ := h
  obtain ⟨outer, xs, hParams, rfl, hOpens⟩ := (DependentJudgments.Objects.frame_iff ..).mp hFrame
  have hOutEq : outer = A.callerTypes := Option.some.inj (hParams.symm.trans A.callerShape)
  subst hOutEq
  refine ⟨⟨d.1, d.2.mapConst f.templates.names⟩, ?_, f.mapInhabits hInh⟩
  apply (DependentJudgments.Objects.frame_iff ..).mpr
  refine ⟨B.callerTypes, xs.map (mapTypeExpr f.symbols), B.callerShape, ?_, f.mapOpens hOpens⟩
  rw [List.map_append, List.map_reverse, f.mapCallerTypes]

/-- Transport of `Objects.typing` (both `HasType` and dependent `Objects.Formable`). -/
theorem mapTyping (f : SharedStage.Hom A B) (ts : List TypeExpr) (p : Pattern) (u : TypeExpr)
    (h : DependentJudgments.Objects.typing A.reading.language.entry A.context A.domain A.program.signature ts p u) :
    DependentJudgments.Objects.typing B.reading.language.entry B.context B.domain B.program.signature
      (FormationImages.types f.symbols ts) (mapPattern f.symbols p) (mapTypeExpr f.symbols u) := by
  refine ⟨?_, f.mapFormable h.2⟩
  have ht := f.terms.typed h.1
  have hEmpty : (LanguageDef.WellSorted.FreeTypeContext.empty).map f.symbols =
      LanguageDef.WellSorted.FreeTypeContext.empty := rfl
  rwa [hEmpty] at ht

/-- Transport of extended relation providers `RelationReads.extend`. -/
theorem extendedProviders (f : SharedStage.Hom A B) (support : List RelationReads.Use) :
    Providers f.symbols
      (RelationReads.extend A.env support)
      (RelationReads.extend B.env (support.map (mapUse f.symbols))) := by
  refine ⟨f.ambient.equality, fun rel args tuple hMem => ?_⟩
  simp only [RelationReads.extend, List.mem_append, List.mem_filterMap] at hMem ⊢
  rcases hMem with hAmb | ⟨u, huMem, huCond⟩
  · exact Or.inl (f.ambient.facts rel args tuple hAmb)
  · right
    refine ⟨mapUse f.symbols u, List.mem_map_of_mem huMem, ?_⟩
    split at huCond
    · rename_i hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hRes : u.result = tuple := Option.some.inj huCond
      subst hRes
      simp [mapUse]
    · cases huCond

def extendedRules (f : SharedStage.Hom A B) (support : List RelationReads.Use) :
    Rules f.symbols
      (RelationReads.extend A.env support)
      (RelationReads.extend B.env (support.map (mapUse f.symbols)))
      A.program.signature B.program.signature :=
  ⟨f.reserved, f.extendedProviders support, f.index, f.lookup⟩

mutual
private theorem extendedRules_carry (f : SharedStage.Hom A B) (support : List RelationReads.Use) :
    ∀ w : Witness, (f.extendedRules support).carry w = f.carryWitness w
  | .base _ => rfl
  | .premiseStep d _ _ _ => congrArg (fun d' => Witness.premiseStep d' _ _ _) (extendedRules_carry f support d)
  | .rule _ _ ds => congrArg (Witness.rule _ _) (extendedRules_carryList f support ds)
  | .forAll ds => congrArg Witness.forAll (extendedRules_carryList f support ds)

private theorem extendedRules_carryList (f : SharedStage.Hom A B) (support : List RelationReads.Use) :
    ∀ ds : List Witness, (f.extendedRules support).carryList ds = f.baseRules.carryList ds
  | [] => rfl
  | d :: ds => congrArg₂ List.cons (extendedRules_carry f support d) (extendedRules_carryList f support ds)
end

private theorem trace_cast_visits {env₁ env₂ : RelationEnv} {l : LanguageDef.Source} {S : TypedOccurrences.Sites l}
    {judge : TypedOccurrences.Typing} {Γ₁ Γ₂ : List TypeExpr} {a b : TypeExpr} {s t₁ t₂ : Pattern}
    {w₁ w₂ : Witness}
    (hEnv : env₁ = env₂) (hΓ : Γ₁ = Γ₂) (hW : w₁ = w₂) (hT : t₁ = t₂)
    (tr : TypedOccurrences.WithTyping.Trace env₁ l S judge Γ₁ a b s w₁ t₁) :
    ∃ tr' : TypedOccurrences.WithTyping.Trace env₂ l S judge Γ₂ a b s w₂ t₂,
      TypedFirings.visits tr' = TypedFirings.visits tr := by
  subst hEnv; subst hΓ; subst hW; subst hT
  exact ⟨tr, rfl⟩

/-- Non-equational + equational transport of a live `SharedMovements.ObjectProgram.Event`,
carrying exact selected visits (`vs` / `vs.map f.select`), exact mapped caller (`B.caller`),
exact mapped finite support (`v'.answers.map (·.use) = v.answers.map (mapUse f.symbols ∘ ·.use)`),
`carryWitness`, authored `occurrence` origins in `B.reading.entry.spelling.rewrites`, and
a live `Guards.Evidence` tree via `SharedEvidence.Event.tree`. -/
theorem mapEvent (f : SharedStage.Hom A B)
    {x y : A.State} {v : A.reading.Supply A.caller}
    (z : A.program.Event (A.boundary x y) A.env A.domain v x.term)
    (hTgt : z.target = y.term) :
    ∃ (vs : List A.program.Visit)
      (v' : B.reading.Supply B.caller)
      (z' : B.program.Event (B.boundary (f.mapState x) (f.mapState y))
              B.env B.domain v' (f.mapState x).term),
      vs.map ResolvedCollections.Visit.offer = z.data ∧
      v'.answers.map (·.use) = v.answers.map (fun c => mapUse f.symbols c.use) ∧
      z'.target = (f.mapState y).term ∧
      z'.proof = f.carryWitness z.proof ∧
      z'.data = (vs.map f.select).map ResolvedCollections.Visit.offer ∧
      (∀ u ∈ vs.map f.select,
        ∃ orig, B.reading.entry.spelling.rewrites[u.offer.position.val]? = some orig ∧
          ContextualApplications.Represents orig (B.program.signature.rewrites.get u.offer.position)) := by
  obtain ⟨tr, hData⟩ := (A.program.exact_steps (A.boundary x y) A.env A.domain v x.term z.proof z.target z.data).mp z.checked
  let support : List RelationReads.Use := v.answers.map (·.use)
  have hAuthA : ∀ u ∈ support, A.reading.grant A.caller u :=
    (A.reading.batch A.caller support).mp ⟨v.answers, rfl, v.approved⟩
  let supportB : List RelationReads.Use := support.map (mapUse f.symbols)
  have hAuthB : ∀ u ∈ supportB, B.reading.grant B.caller u := by
    intro u hu
    obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
    exact f.mapGrant (hAuthA u0 hu0)
  obtain ⟨eB, hSubB⟩ := (B.reading.submitted_iff B.caller).mpr B.ready
  obtain ⟨psB, hMapB, hAppB⟩ := (B.reading.batch B.caller supportB).mpr hAuthB
  let v' : B.reading.Supply B.caller := ⟨eB, hSubB, psB, hAppB⟩
  have hProvEq : v'.provider B.env = RelationReads.extend B.env supportB := by
    unfold SharedJudgments.Reading.Supply.provider
    rw [hMapB]
  let vs : List A.program.Visit := TypedFirings.visits tr
  have hAligned : List.Forall₂ (SiteAligned f.symbols f.index A.program.sites B.program.sites) vs (vs.map f.select) := by
    induction vs with
    | nil => exact .nil
    | cons u us ih => exact .cons (f.aligned u) ih
  have hTr0 := withTyping_trace_transport (f.extendedRules support) f.mapTyping tr hAligned
  obtain ⟨tr', hVisits'⟩ := hTr0
  have hRevEq : FormationImages.types f.symbols (A.boundary x y).context.reverse =
      (B.boundary (f.mapState x) (f.mapState y)).context.reverse := by
    change (A.callerTypes.reverse).map (mapTypeExpr f.symbols) = B.callerTypes.reverse
    rw [List.map_reverse, f.mapCallerTypes]
  have hCarry : (f.extendedRules support).carry z.proof = f.carryWitness z.proof :=
    f.extendedRules_carry support z.proof
  have hTgtMap : mapPattern f.symbols z.target = (f.mapState y).term := by
    rw [hTgt]; rfl
  obtain ⟨trB, hVisB⟩ := trace_cast_visits hProvEq.symm hRevEq hCarry hTgtMap tr'
  obtain ⟨inB⟩ := (DependentJudgments.Objects.formed_iff ..).mpr (f.mapState x).formed
  obtain ⟨outB⟩ := (DependentJudgments.Objects.formed_iff ..).mpr (f.mapState y).formed
  have hExecB : B.program.Executed (B.boundary (f.mapState x) (f.mapState y)) B.env B.domain v'
      (f.mapState x).term (f.carryWitness z.proof) (f.mapState y).term
      ((vs.map f.select).map ResolvedCollections.Visit.offer) := by
    apply (B.program.exact_steps ..).mpr
    exact ⟨trB, congrArg (List.map ResolvedCollections.Visit.offer) (hVisB.trans hVisits')⟩
  let z' : B.program.Event (B.boundary (f.mapState x) (f.mapState y)) B.env B.domain v' (f.mapState x).term :=
    ⟨inB, f.carryWitness z.proof, (f.mapState y).term, outB,
     (vs.map f.select).map ResolvedCollections.Visit.offer, hExecB⟩
  refine ⟨vs, v', z', hData, ?_, rfl, rfl, rfl, ?_⟩
  · change psB.map (·.use) = v.answers.map (fun c => mapUse f.symbols c.use)
    rw [hMapB]
    simp [supportB, support, List.map_map, Function.comp_def]
  · intro u _
    obtain ⟨orig, hOrig, hRep, _, _⟩ := B.program.occurrence u
    exact ⟨orig, hOrig, hRep⟩

/-- Transport of `DirectStep`. -/
theorem mapDirectStep (f : SharedStage.Hom A B) {x y : A.State}
    (h : A.DirectStep x y) : B.DirectStep (f.mapState x) (f.mapState y) := by
  obtain ⟨v, z, hTgt⟩ := (A.directStep_iff_event x y).mp h
  obtain ⟨_, v', z', _, _, hTgt', _, _, _⟩ := f.mapEvent z hTgt
  exact (B.directStep_iff_event (f.mapState x) (f.mapState y)).mpr ⟨v', z', hTgt'⟩

/-- Transport of authorized `Equiv`. -/
theorem mapEquiv (f : SharedStage.Hom A B) {x y : A.State}
    (h : A.Equiv x y) : B.Equiv (f.mapState x) (f.mapState y) := by
  obtain ⟨hSort, hType, support, hAuth, hEq⟩ := h
  refine ⟨congrArg (mapTypeExpr f.symbols) hSort,
    Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Conv.mapConst
      f.realizes.toTyped.constants hType, support.map (mapUse f.symbols), ?_, ?_⟩
  · intro u hu
    obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
    exact f.mapGrant (hAuth u0 hu0)
  · exact (resolvedEquality_supported_iff f.terms).mp (f.supported support hAuth) hEq

/-- Transport of modulo-equation `Step`. -/
theorem mapStep (f : SharedStage.Hom A B) {x y : A.State}
    (h : A.Step x y) : B.Step (f.mapState x) (f.mapState y) := by
  obtain ⟨x', y', h1, hDir, h2⟩ := h
  exact ⟨f.mapState x', f.mapState y', f.mapEquiv h1, f.mapDirectStep hDir, f.mapEquiv h2⟩

/-- Honest class-preservation boundary for `MemberConversion.Reading`:
a stage-`A` `MemberConversion.Reading` (carrying distinctness of surviving `HashSet` members)
transports to stage `B` with exact mapped surviving list `site.observed.map (mapPattern f.symbols)`
whenever `f` preserves and reflects `MemberConversion.same` on `site.observed` (preserving the
required set-class cuts, rather than blindly assuming equational growth keeps old separations). -/
theorem mapMemberConversion_of_reflects (f : SharedStage.Hom A B)
    {support : List RelationReads.Use} (hAuth : ∀ u ∈ support, A.reading.grant A.caller u)
    {xs : List Pattern} {site : MemberPresentations.Visit}
    (hSite : MemberConversion.Reading A.reading.entry.literals A.program.reading
      (RelationReads.extend A.env support) xs site)
    (hCanonErase : ∀ p, (mapPattern f.symbols p).eraseBinderMetadata =
      mapPattern f.symbols p.eraseBinderMetadata)
    (hDeclB : SourceCollections B.program.signature
      (MemberPresentations.carrier site.kind (site.written.map (mapPattern f.symbols))).eraseBinderMetadata)
    (hViewB : MemberPresentations.View site.kind
      (site.written.map (mapPattern f.symbols)) (site.observed.map (mapPattern f.symbols)))
    (hReflects : site.kind = .hashSet →
      ∀ a ∈ site.observed, ∀ b ∈ site.observed,
        MemberConversion.same B.reading.entry.literals B.program.reading
          (RelationReads.extend B.env (support.map (mapUse f.symbols)))
          (mapPattern f.symbols a) (mapPattern f.symbols b) →
        MemberConversion.same A.reading.entry.literals A.program.reading
          (RelationReads.extend A.env support) a b) :
    let siteB : MemberPresentations.Visit :=
      ⟨LanguageDef.CIGSLT.mapOneHoleContext f.symbols site.context,
       site.kind,
       site.written.map (mapPattern f.symbols),
       site.observed.map (mapPattern f.symbols)⟩
    MemberConversion.Reading B.reading.entry.literals B.program.reading
      (RelationReads.extend B.env (support.map (mapUse f.symbols)))
      (xs.map (mapPattern f.symbols)) siteB := by
  refine ⟨?_, hDeclB, hViewB, ?_⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hSite.assigned.imp fun a b hab => by
      change (ResolvedEquations.equality B.reading.entry.literals B.program.reading
        (RelationReads.extend B.env (support.map (mapUse f.symbols)))).r
        (mapPattern f.symbols a).eraseBinderMetadata (mapPattern f.symbols b).eraseBinderMetadata
      rw [hCanonErase a, hCanonErase b]
      exact (resolvedEquality_supported_iff f.terms).mp (f.supported support hAuth) hab
  · intro hSet
    rw [List.pairwise_map]
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hlt hSame => by
      have hDist := List.pairwise_iff_getElem.mp (hSite.distinct hSet) i j hi hj hlt
      exact hDist (hReflects hSet _ (List.getElem_mem hi) _ (List.getElem_mem hj) hSame))

theorem formation_id (a : TypedOccurrences.Formation) :
    FormationImages.formation .id a = a := by
  have hTypes : ∀ ts : List TypeExpr, FormationImages.types .id ts = ts := fun ts =>
    (List.map_congr_left fun u _ => mapTypeExpr_id u).trans (List.map_id ts)
  cases a with
  | mk inp out locs prems =>
    simp only [FormationImages.formation, mapTypeExpr_id]
    congr 1
    · unfold FormationImages.locals
      refine (List.map_congr_left fun x _ => ?_).trans (List.map_id locs)
      rcases x with ⟨nm, ts, ty⟩
      simp only [hTypes, mapTypeExpr_id, id_eq]
    · have hDem : ∀ d : TypedOccurrences.Demand, FormationImages.demand .id d = d := by
        intro d
        induction d with
        | fresh => rfl
        | relation ts => simp only [FormationImages.demand, hTypes]
        | call Γ a b => simp only [FormationImages.demand, hTypes, mapTypeExpr_id]
        | each Γ a d ih => simp only [FormationImages.demand, hTypes, mapTypeExpr_id, ih]
      exact (List.map_congr_left fun d _ => hDem d).trans (List.map_id prems)

theorem formation_comp (s t : LanguageDefSymbolMap) (a : TypedOccurrences.Formation) :
    FormationImages.formation (s.comp t) a =
      FormationImages.formation t (FormationImages.formation s a) := by
  have hTypes : ∀ ts : List TypeExpr,
      FormationImages.types (s.comp t) ts = FormationImages.types t (FormationImages.types s ts) := fun ts => by
    unfold FormationImages.types
    rw [List.map_map]
    exact List.map_congr_left fun u _ => mapTypeExpr_comp s t u
  cases a with
  | mk inp out locs prems =>
    simp only [FormationImages.formation, mapTypeExpr_comp]
    congr 1
    · unfold FormationImages.locals
      rw [List.map_map]
      refine List.map_congr_left fun x _ => ?_
      rcases x with ⟨nm, ts, ty⟩
      simp only [Function.comp_apply, hTypes, mapTypeExpr_comp]
    · have hDem : ∀ d : TypedOccurrences.Demand,
          FormationImages.demand (s.comp t) d =
            FormationImages.demand t (FormationImages.demand s d) := by
        intro d
        induction d with
        | fresh => rfl
        | relation ts => simp only [FormationImages.demand, hTypes]
        | call Γ a b => simp only [FormationImages.demand, hTypes, mapTypeExpr_comp]
        | each Γ a d ih => simp only [FormationImages.demand, hTypes, mapTypeExpr_comp, ih]
      rw [List.map_map]
      exact List.map_congr_left fun d _ => hDem d

def id (A : SharedStage n) : SharedStage.Hom A A where
  symbols := .id
  index := _root_.id
  select := _root_.id
  templates := DependentJudgments.Templates.identity A.reading.language.judgments
  realizes := DependentJudgments.Realizes.identity A.reading.language
  callerContext := Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Ctx.mapConst_id _
  callerAssumptions := by
    rw [funext (DependentJudgments.Templates.identity_call (n := n) (ds := A.reading.language.judgments))]
    exact List.map_id _
  reserved _ := rfl
  ambient := .ident A.env
  lookup i r h := by rwa [mapRewriteRule_id]
  types t ht := by rwa [mapTypeDecl_id]
  terms t ht := by rwa [mapGrammarRule_id]
  aligned v := ⟨rfl, (formation_id _).symm, (mapRewriteRule_id _).symm⟩
  readCallMap rel args c h := by
    have hMap : args.map (mapPattern .id) = args :=
      (List.map_congr_left fun p _ => mapPattern_id p).trans (List.map_id args)
    rw [hMap, DependentJudgments.Templates.identity_call]
    exact h
  shapeMap a u h := by
    simpa [DependentJudgments.Templates.identity,
      Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.mapConst_id,
      mapTypeExpr_id] using h
  domainMap Δ u a h := by
    simpa [DependentJudgments.Templates.identity,
      Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Ctx.mapConst_id,
      Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.mapConst_id,
      mapTypeExpr_id] using h
  readMap Γ p a v fs h := by
    refine ⟨fs, ?_, fun hv => hv⟩
    simpa [DependentJudgments.Templates.identity,
      Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Ctx.mapConst_id,
      Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.mapConst_id,
      mapPattern_id] using h
  supported support _ := by
    have hTermsId : Terms .id A.program.signature A.program.signature := fun t ht => by
      rwa [mapGrammarRule_id]
    have hMapSup : support.map (mapUse .id) = support :=
      (List.map_congr_left fun u _ => mapUse_id u).trans (List.map_id support)
    rw [hMapSup]
    exact (resolvedEquality_supported_iff hTermsId).mpr fun hEq => by
      rwa [mapPattern_id, mapPattern_id]

def comp (f : SharedStage.Hom A B) (g : SharedStage.Hom B C) : SharedStage.Hom A C where
  symbols := f.symbols.comp g.symbols
  index := g.index ∘ f.index
  select := g.select ∘ f.select
  templates := f.templates.thenMap g.templates
  realizes := f.realizes.compose g.realizes
  callerContext := by
    change A.context.mapConst (fun c => g.templates.names (f.templates.names c)) = C.context
    rw [← Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Ctx.mapConst_mapConst,
        f.callerContext, g.callerContext]
  callerAssumptions := by
    refine Eq.trans ?_ g.callerAssumptions
    rw [← f.callerAssumptions, List.map_map]
    exact List.map_congr_left fun x _ => f.templates.composite g.templates x
  reserved c := (g.reserved (f.symbols.constructor c)).trans (f.reserved c)
  ambient := f.ambient.comp g.ambient
  lookup i r h := by
    rw [mapRewriteRule_comp]
    exact g.lookup _ _ (f.lookup i r h)
  types t ht := by
    rw [mapTypeDecl_comp]
    exact g.types _ (f.types t ht)
  terms t ht := by
    rw [mapGrammarRule_comp]
    exact g.terms _ (f.terms t ht)
  aligned v := by
    have h1 := f.aligned v
    have h2 := g.aligned (f.select v)
    refine ⟨?_, ?_, ?_⟩
    · exact h2.1.trans (congrArg g.index h1.1)
    · dsimp only [Function.comp_apply]
      rw [h2.2.1, h1.2.1, formation_comp]
    · dsimp only [Function.comp_apply]
      rw [h2.2.2, h1.2.2, mapRewriteRule_comp]
  readCallMap rel args c h := by
    have h1 := f.readCallMap rel args c h
    have h2 := g.readCallMap (f.symbols.relation rel) (args.map (mapPattern f.symbols)) (f.templates.call c) h1
    rw [← f.templates.composite g.templates c] at h2
    have hArgs : (args.map (mapPattern f.symbols)).map (mapPattern g.symbols) =
        args.map (mapPattern (f.symbols.comp g.symbols)) := by
      rw [List.map_map]
      exact List.map_congr_left fun p _ => (mapPattern_comp f.symbols g.symbols p).symm
    rw [hArgs] at h2
    exact h2
  shapeMap a u h := by
    have h1 := f.shapeMap a u h
    have h2 := g.shapeMap (a.mapConst f.templates.names) (mapTypeExpr f.symbols u) h1
    simpa only [DependentJudgments.Templates.thenMap,
      Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.mapConst_mapConst,
      mapTypeExpr_comp] using h2
  domainMap Δ u a h := by
    have h1 := f.domainMap Δ u a h
    have h2 := g.domainMap (Δ.mapConst f.templates.names) (mapTypeExpr f.symbols u) (a.mapConst f.templates.names) h1
    simpa only [DependentJudgments.Templates.thenMap,
      Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Ctx.mapConst_mapConst,
      Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.mapConst_mapConst,
      mapTypeExpr_comp] using h2
  readMap Γ p a v fs h := by
    obtain ⟨fs1, hR1, hV1⟩ := f.readMap Γ p a v fs h
    obtain ⟨fs2, hR2, hV2⟩ := g.readMap (Γ.mapConst f.templates.names) (mapPattern f.symbols p)
      (a.mapConst f.templates.names) (v.mapConst f.templates.names) fs1 hR1
    refine ⟨fs2, ?_, fun hv => hV2 (hV1 hv)⟩
    simpa only [DependentJudgments.Templates.thenMap,
      Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Ctx.mapConst_mapConst,
      Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.mapConst_mapConst,
      mapPattern_comp] using hR2
  supported support hAuth := by
    have hTermsComp : Terms (f.symbols.comp g.symbols) A.program.signature C.program.signature :=
      fun t ht => by rw [mapGrammarRule_comp]; exact g.terms _ (f.terms t ht)
    have hAuthB : ∀ u ∈ support.map (mapUse f.symbols), B.reading.grant B.caller u := by
      intro u hu
      obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
      exact f.mapGrant (hAuth u0 hu0)
    have hMapSup : (support.map (mapUse f.symbols)).map (mapUse g.symbols) =
        support.map (mapUse (f.symbols.comp g.symbols)) := by
      rw [List.map_map]
      exact List.map_congr_left fun u _ => (mapUse_comp f.symbols g.symbols u).symm
    apply (resolvedEquality_supported_iff hTermsComp).mpr
    intro x y hEq
    have hEqB := (resolvedEquality_supported_iff f.terms).mp (f.supported support hAuth) hEq
    have hEqC := (resolvedEquality_supported_iff g.terms).mp (g.supported _ hAuthB) hEqB
    rw [hMapSup] at hEqC
    simpa only [mapPattern_comp] using hEqC

theorem mapState_id (A : SharedStage n) (x : A.State) : (Hom.id A).mapState x = x := by
  apply SharedStage.State.ext
  · exact Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.mapConst_id x.ty
  · exact mapPattern_id x.term
  · exact mapTypeExpr_id x.sort

theorem mapState_comp (f : SharedStage.Hom A B) (g : SharedStage.Hom B C) (x : A.State) :
    (f.comp g).mapState x = g.mapState (f.mapState x) := by
  apply SharedStage.State.ext
  · exact (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.mapConst_mapConst
      f.templates.names g.templates.names x.ty).symm
  · exact mapPattern_comp f.symbols g.symbols x.term
  · exact mapTypeExpr_comp f.symbols g.symbols x.sort

end SharedStage.Hom

theorem sym_id_comp (s : LanguageDefSymbolMap) : LanguageDefSymbolMap.id.comp s = s := by
  cases s; rfl

theorem sym_comp_id (s : LanguageDefSymbolMap) : s.comp LanguageDefSymbolMap.id = s := by
  cases s; rfl

theorem sym_assoc (s t u : LanguageDefSymbolMap) :
    (s.comp t).comp u = s.comp (t.comp u) := by
  cases s; cases t; cases u; rfl

instance (n : Nat) : Category.{0} (SharedStage n) where
  Hom := SharedStage.Hom
  id := SharedStage.Hom.id
  comp := SharedStage.Hom.comp
  id_comp f := SharedStage.Hom.ext (sym_id_comp f.symbols) rfl rfl
    (DependentJudgments.Templates.identity_left f.templates)
  comp_id f := SharedStage.Hom.ext (sym_comp_id f.symbols) rfl rfl
    (DependentJudgments.Templates.identity_right f.templates)
  assoc f g h := SharedStage.Hom.ext (sym_assoc f.symbols g.symbols h.symbols) rfl rfl
    (DependentJudgments.Templates.associative f.templates g.templates h.templates)

/-- Functor from authored `SharedMovements` stages (with non-equational + equational
growth morphisms) into `OperationalTheory.{0}`. -/
def sharedOperational (n : Nat) : SharedStage n ⥤ OperationalTheory.{0} where
  obj A := ⟨A.toGSLT⟩
  map f :=
    { mapTerm := f.mapState
      mapEquiv := f.mapEquiv
      mapStep := f.mapStep }
  map_id A := OperationalTranslation.ext (funext (SharedStage.Hom.mapState_id A))
  map_comp f g := OperationalTranslation.ext (funext (SharedStage.Hom.mapState_comp f g))

/-! ## Non-Equational Growth via `IndDiagram (SharedStage n)` -/

noncomputable section IndGrowth

/-- Ambient colimit GSLT of an arbitrary filtered diagram of `SharedMovements` stages. -/
abbrev indAmbient {n : Nat} (X : IndDiagram (SharedStage n)) : GSLT.{0} :=
  OperationalColimits.theory (X.F ⋙ sharedOperational n)

/-- Induced operational translation of an arbitrary ind-morphism `f : X.value ⟶ Y.value`. -/
abbrev indCarry {n : Nat} {X Y : IndDiagram (SharedStage n)} (f : X.value ⟶ Y.value) :
    OperationalTranslation (indAmbient X) (indAmbient Y) :=
  OperationalColimits.transport (sharedOperational n) f

/-- **S7(iii) Main Theorem: Non-equational growth and transport via `IndDiagram (SharedStage n)`.**

For arbitrary filtered diagrams `X Y : IndDiagram (SharedStage n)` and any ind-morphism
`f : X.value ⟶ Y.value` represented at `(i, j)` by `a : X.F.obj i ⟶ Y.F.obj j`:
1. Colimit step characterization from stage `i` to a finite later stage `k` with live
   `SharedStage.Equiv` + `SharedStage.DirectStep` (`SharedMovements.ObjectProgram.Event`
   + `Guards.Evidence` + authored `occurrence` origins) + trailing `Equiv` to `after`;
2. Any live stage-`i` `SharedMovements.ObjectProgram.Event` transports into `indAmbient Y`
   at `inject j (a.mapState x) ~> inject j (a.mapState y)`;
3. Any live stage-`i` `SharedMemberSteps.MemberStep` (with canonical binder metadata on the
   collection carrier) transports operationally into `indAmbient Y` at
   `inject j (a.mapState x) ~> inject j (a.mapState y)`;
4. OSLF Galois adjunction `semanticDiamond ⊣ semanticBox` on `indAmbient Y` (via existing
   `GSLTTypeSynthesis.semanticGalois`), plus **forward-only** transport of `semanticDiamond`
   and `semanticReach` along `indCarry f`.

**Scope note:** Clause (4) is strictly forward-only (`→`) along general non-isomorphism
growth `f : X.value ⟶ Y.value`; non-iso growth makes no modal reflection claim.
Bidirectional preservation and reflection (`↔`) holds along ind-isomorphisms
(`s7_iii_ind_iso_iff`) and cofinal reindexing (`s7_iii_ind_reindex_iff`). -/
theorem s7_iii_ind_non_equational_growth {n : Nat}
    {X Y : IndDiagram (SharedStage n)}
    (f : X.value ⟶ Y.value) {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (hRep : IndDiagram.Represents f i j a) :
    (∀ (x : (X.F.obj i).State) (y : (indAmbient X).Term),
      (indAmbient X).Step
        (OperationalColimits.inject (X.F ⋙ sharedOperational n) i x) y ↔
      ∃ (k : X.I) (u : i ⟶ k) (x' y' after : (X.F.obj k).State),
        (X.F.obj k).Equiv ((X.F.map u).mapState x) x' ∧
        (X.F.obj k).DirectStep x' y' ∧
        (X.F.obj k).Equiv y' after ∧
        OperationalColimits.inject (X.F ⋙ sharedOperational n) k after = y) ∧
    (∀ (x y : (X.F.obj i).State) (v : (X.F.obj i).reading.Supply (X.F.obj i).caller)
       (z : (X.F.obj i).program.Event ((X.F.obj i).boundary x y)
              (X.F.obj i).env (X.F.obj i).domain v x.term),
      z.target = y.term →
      (indAmbient Y).Step
        (OperationalColimits.inject (Y.F ⋙ sharedOperational n) j (a.mapState x))
        (OperationalColimits.inject (Y.F ⋙ sharedOperational n) j (a.mapState y))) ∧
    (∀ (x xF y : (X.F.obj i).State) (xs : List Pattern) (site : MemberPresentations.Visit)
       (v : (X.F.obj i).reading.Supply (X.F.obj i).caller),
       x.term = SharedJudgments.Reading.ObjectProgram.original xs site →
       xF.term = site.focus → x.ty = xF.ty →
       (MemberPresentations.carrier site.kind xs).hasCanonicalBinderMetadata →
       (MemberPresentations.carrier site.kind site.observed).hasCanonicalBinderMetadata →
       ∀ (m : (X.F.obj i).program.MemberStep ((X.F.obj i).boundary xF y)
              (X.F.obj i).env (X.F.obj i).domain v xs site),
      m.event.target = y.term →
      (indAmbient Y).Step
        (OperationalColimits.inject (Y.F ⋙ sharedOperational n) j (a.mapState x))
        (OperationalColimits.inject (Y.F ⋙ sharedOperational n) j (a.mapState y))) ∧
    (GaloisConnection (semanticDiamond (indAmbient Y)) (semanticBox (indAmbient Y)) ∧
     ∀ (Q : EquationPredicate (indAmbient Y)) (s : (indAmbient X).Term),
       (semanticDiamond (indAmbient X) ((indCarry f).equationMap.pullback Q) s →
        semanticDiamond (indAmbient Y) Q ((indCarry f).mapTerm s)) ∧
       (semanticReach (indAmbient X) ((indCarry f).equationMap.pullback Q) s →
        semanticReach (indAmbient Y) Q ((indCarry f).mapTerm s))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    rw [show (indAmbient X).Step _ _ ↔ OperationalColimits.Reduction (X.F ⋙ sharedOperational n)
      (OperationalColimits.inject (X.F ⋙ sharedOperational n) i x) y from Iff.rfl]
    rw [OperationalColimits.reduction_from_stage_iff (X.F ⋙ sharedOperational n) x y]
    constructor
    · rintro ⟨k, u, after, ⟨x', y', h1, hDir, h2⟩, hEq⟩
      exact ⟨k, u, x', y', after, h1, hDir, h2, hEq⟩
    · rintro ⟨k, u, x', y', after, h1, hDir, h2, hEq⟩
      exact ⟨k, u, after, ⟨x', y', h1, hDir, h2⟩, hEq⟩
  · intro x y v z hTgt
    have hStepI : (X.F.obj i).Step x y :=
      SharedStage.step_of_direct _ ((SharedStage.directStep_iff_event _ x y).mpr ⟨v, z, hTgt⟩)
    have hColimX : (indAmbient X).Step
        (OperationalColimits.inject (X.F ⋙ sharedOperational n) i x)
        (OperationalColimits.inject (X.F ⋙ sharedOperational n) i y) :=
      (OperationalColimits.inclusion (X.F ⋙ sharedOperational n) i).mapStep hStepI
    have hColimY := (indCarry f).mapStep hColimX
    rwa [OperationalColimits.transport_inject (sharedOperational n) hRep x,
         OperationalColimits.transport_inject (sharedOperational n) hRep y] at hColimY
  · intro x xF y xs site v hOrig hFocus hEqTy hBefore hAfter m hTgt
    have hStepI : (X.F.obj i).Step x y :=
      SharedStage.step_of_memberStep _ hOrig hFocus hEqTy hBefore hAfter m hTgt
    have hColimX : (indAmbient X).Step
        (OperationalColimits.inject (X.F ⋙ sharedOperational n) i x)
        (OperationalColimits.inject (X.F ⋙ sharedOperational n) i y) :=
      (OperationalColimits.inclusion (X.F ⋙ sharedOperational n) i).mapStep hStepI
    have hColimY := (indCarry f).mapStep hColimX
    rwa [OperationalColimits.transport_inject (sharedOperational n) hRep x,
         OperationalColimits.transport_inject (sharedOperational n) hRep y] at hColimY
  · refine ⟨semanticGalois (indAmbient Y), fun Q s => ⟨?_, ?_⟩⟩
    · intro hDia
      obtain ⟨t, hStep, hQt⟩ := (gsltDiamond_spec (indAmbient X) _ s).mp hDia
      exact (gsltDiamond_spec (indAmbient Y) Q.1 _).mpr
        ⟨(indCarry f).mapTerm t, (indCarry f).mapStep hStep, hQt⟩
    · intro hReach
      obtain ⟨z, hRun, hQz⟩ := hReach
      exact ⟨(indCarry f).mapTerm z, OperationalColimits.carryPath (indCarry f) hRun, hQz⟩

/-- **S7(iii) Companion: Ind-Isomorphism Invariance (`↔`).**
Along any ind-isomorphism `e : X.value ≅ Y.value`, reductions, `semanticDiamond`,
and `semanticBox` are both preserved and reflected. -/
theorem s7_iii_ind_iso_iff {n : Nat}
    {X Y : IndDiagram (SharedStage n)} (e : X.value ≅ Y.value) :
    (∀ x y : (indAmbient X).Term,
      (indAmbient X).Step x y ↔
      (indAmbient Y).Step ((indCarry e.hom).mapTerm x) ((indCarry e.hom).mapTerm y)) ∧
    (∀ (Q : EquationPredicate (indAmbient Y)) (s : (indAmbient X).Term),
      (semanticDiamond (indAmbient X) ((indCarry e.hom).equationMap.pullback Q) s ↔
       semanticDiamond (indAmbient Y) Q ((indCarry e.hom).mapTerm s)) ∧
      (semanticBox (indAmbient X) ((indCarry e.hom).equationMap.pullback Q) s ↔
       semanticBox (indAmbient Y) Q ((indCarry e.hom).mapTerm s))) := by
  have hStepIff : ∀ x y : (indAmbient X).Term,
      (indAmbient X).Step x y ↔
      (indAmbient Y).Step ((indCarry e.hom).mapTerm x) ((indCarry e.hom).mapTerm y) :=
    OperationalColimits.step_iff_iso (sharedOperational n) e
  refine ⟨hStepIff, fun Q s => ⟨?_, ?_⟩⟩
  · change gsltDiamond (indAmbient X) _ s ↔ gsltDiamond (indAmbient Y) Q.1 _
    rw [gsltDiamond_spec, gsltDiamond_spec]
    constructor
    · rintro ⟨t, hSt, hQt⟩
      exact ⟨(indCarry e.hom).mapTerm t, (hStepIff s t).mp hSt, hQt⟩
    · rintro ⟨t', hSt', hQt'⟩
      refine ⟨(indCarry e.inv).mapTerm t', ?_, ?_⟩
      · have hBack := (indCarry e.inv).mapStep hSt'
        rwa [OperationalColimits.inverse_term (sharedOperational n) e s] at hBack
      · have hInv : (indCarry e.hom).mapTerm ((indCarry e.inv).mapTerm t') = t' :=
          OperationalColimits.inverse_term (sharedOperational n) e.symm t'
        change Q.1 ((indCarry e.hom).mapTerm ((indCarry e.inv).mapTerm t'))
        rw [hInv]
        exact hQt'
  · change gsltBox (indAmbient X) _ s ↔ gsltBox (indAmbient Y) Q.1 _
    rw [gsltBox_spec, gsltBox_spec]
    constructor
    · intro hBox u' hSt'
      have hBack := (indCarry e.inv).mapStep hSt'
      rw [OperationalColimits.inverse_term (sharedOperational n) e s] at hBack
      have hQ := hBox ((indCarry e.inv).mapTerm u') hBack
      have hInv : (indCarry e.hom).mapTerm ((indCarry e.inv).mapTerm u') = u' :=
        OperationalColimits.inverse_term (sharedOperational n) e.symm u'
      change Q.1 ((indCarry e.hom).mapTerm ((indCarry e.inv).mapTerm u')) at hQ
      rwa [hInv] at hQ
    · intro hBox u hSt
      exact hBox ((indCarry e.hom).mapTerm u) ((hStepIff u s).mp hSt)

/-- **S7(iii) Companion: Cofinal Reindexing Invariance (`↔`).**
Reindexing an `IndDiagram (SharedStage n)` along any final functor `p : J ⥤ X.I`
preserves and reflects colimit reductions and OSLF `semanticDiamond` / `semanticBox`. -/
theorem s7_iii_ind_reindex_iff {n : Nat}
    (X : IndDiagram (SharedStage n)) {J : Type} [SmallCategory J] [IsFiltered J]
    (p : J ⥤ X.I) [p.Final] :
    (∀ (i j : J) (x : (X.F.obj (p.obj i)).State) (y : (X.F.obj (p.obj j)).State),
      (indAmbient (X.reindex p)).Step
        (OperationalColimits.inject ((X.reindex p).F ⋙ sharedOperational n) i x)
        (OperationalColimits.inject ((X.reindex p).F ⋙ sharedOperational n) j y) ↔
      (indAmbient X).Step
        (OperationalColimits.inject (X.F ⋙ sharedOperational n) (p.obj i) x)
        (OperationalColimits.inject (X.F ⋙ sharedOperational n) (p.obj j) y)) ∧
    (∀ (Q : EquationPredicate (indAmbient X)) (s : (indAmbient (X.reindex p)).Term),
      (semanticDiamond (indAmbient (X.reindex p))
          ((indCarry (X.reindexIso p).hom).equationMap.pullback Q) s ↔
       semanticDiamond (indAmbient X) Q ((indCarry (X.reindexIso p).hom).mapTerm s)) ∧
      (semanticBox (indAmbient (X.reindex p))
          ((indCarry (X.reindexIso p).hom).equationMap.pullback Q) s ↔
       semanticBox (indAmbient X) Q ((indCarry (X.reindexIso p).hom).mapTerm s))) :=
  ⟨OperationalColimits.reindex_reduction (sharedOperational n) X p,
   (s7_iii_ind_iso_iff (X.reindexIso p)).2⟩

end IndGrowth

#print axioms guard_forAll_stage_transport_set
#print axioms guard_forAll_stage_transport_exact
#print axioms withTyping_trace_transport
#print axioms SharedStage.Hom.mapEvent
#print axioms SharedStage.Hom.mapMemberConversion_of_reflects
#print axioms s7_iii_ind_non_equational_growth
#print axioms s7_iii_ind_iso_iff
#print axioms s7_iii_ind_reindex_iff

end Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport
