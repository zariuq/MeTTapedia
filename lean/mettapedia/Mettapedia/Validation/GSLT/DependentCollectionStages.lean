module

public import Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport
public import Mettapedia.GSLT.Compilation.Correctness.DependentStageConversion
public import Mettapedia.GSLT.Compilation.Correctness.TypedContractions

/-!
# Three stages of a dependent collection language

The first extension shifts rule positions. The next identifies two elements
of a set. The examples distinguish transport of old derivations from the
appearance of new answers and test conversion at distinct indices.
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
open Mettapedia.GSLT.LanguageDef.SchematicTransport
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.PremiseValues
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

section StageMapHelpers

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource

/-! ## Refusal invariance and non-derivability for `CheckSet(Nat, #{Zero, ZeroAlias})` -/

/-- Structural predicate: root is `CheckSet(_, #{elems...})` containing `"ZeroAlias"()`. -/
def hasCheckSetMember (head : String) : Pattern → Bool
  | .apply "CheckSet" [_, .collection .hashSet elems none] =>
    elems.any fun e => e == .apply head []
  | _ => false

/-- Equation regime where the only equation is the ground type alias `"NatAlias"() = "Nat"()`
and all constructors have `algebra? = none`. -/
def AliasOnly (lit l : LanguageDef.Source) (R : TypedOccurrenceReader.Reading l) : Prop :=
  l.terms.all (fun g => g.algebra?.isNone) = true ∧
  ∀ i : Fin l.equations.length,
    ∃ rows, DeterminedReadings.equations lit R i = some rows ∧
      ∀ v ∈ rows,
        v.law.premises = [] ∧ v.law.bindings = some ⟨[], []⟩ ∧
        v.law.left = .apply "NatAlias" [] ∧ v.law.right = .apply "Nat" []

private theorem alias_firing_endpoints {lit l lang : LanguageDef.Source}
    {R : TypedOccurrenceReader.Reading l} {d : Nat} {s t : Pattern}
    {v : ResolvedEquations.Visit lit R} {side : ScopedEquationExecution.Orientation}
    {p : ConversionReads.Ports}
    (hPrem : v.law.premises = []) (hBind : v.law.bindings = some ⟨[], []⟩)
    (hLeft : v.law.left = .apply "NatAlias" []) (hRight : v.law.right = .apply "Nat" [])
    (hFire : ConversionReads.Firing lang d s t (v.compiled.atSide side) p) :
    (s = .apply "NatAlias" [] ∧ t = .apply "Nat" []) ∨
    (s = .apply "Nat" [] ∧ t = .apply "NatAlias" []) := by
  have hAt := v.atSide side
  rw [hAt] at hFire
  unfold EquationFirings.orient at hFire
  have hRaw : EquationSemantics.readsRaw v.law = true := by
    simp [EquationSemantics.readsRaw, EquationSemantics.nullary, hBind, hLeft, hRight]
    decide
  cases side with
  | forward =>
    have hUse : ReferenceStep.EquationClosure.usable .schematic v.law .forward = true := by
      simp [ReferenceStep.EquationClosure.usable]
    simp only [hRaw, hUse, ↓reduceIte, EquationFirings.ordinary,
      ScopedEquationExecution.orientedRule, hPrem, hBind, hLeft, hRight] at hFire
    cases hFire with
    | plain _ _ hHit hBody hOut =>
      left
      obtain ⟨rfl, _⟩ := bodyTrace_nil_of_empty hBody
      rw [EquationFirings.ordinary_match] at hHit
      cases s with
      | apply f args =>
        cases args with
        | nil =>
          by_cases hf : f = "NatAlias"
          · subst hf
            simp only [ScopedPatterns.emit, ScopedPatterns.build, ScopedPatterns.buildList,
              ScopedPatterns.lowerAt, ScopedPatterns.lowerList, Option.map_some, Option.some.injEq] at hOut
            exact ⟨rfl, hOut.symm⟩
          · have hNe : ("NatAlias" == f) = false := beq_false_of_ne (Ne.symm hf)
            simp [ReferenceStep.EquationClosure.ordinary, Match.matchPatternReading, hNe] at hHit
        | cons _ _ =>
          simp [ReferenceStep.EquationClosure.ordinary, Match.matchPatternReading] at hHit
      | _ => simp [ReferenceStep.EquationClosure.ordinary, Match.matchPatternReading] at hHit
  | reverse =>
    have hUse : ReferenceStep.EquationClosure.usable .schematic v.law .reverse = true := by
      simp [ReferenceStep.EquationClosure.usable]
    simp only [hRaw, hUse, ↓reduceIte, EquationFirings.ordinary,
      ScopedEquationExecution.orientedRule, hPrem, hBind, hLeft, hRight] at hFire
    cases hFire with
    | plain _ _ hHit hBody hOut =>
      right
      obtain ⟨rfl, _⟩ := bodyTrace_nil_of_empty hBody
      rw [EquationFirings.ordinary_match] at hHit
      cases s with
      | apply f args =>
        cases args with
        | nil =>
          by_cases hf : f = "Nat"
          · subst hf
            simp only [ScopedPatterns.emit, ScopedPatterns.build, ScopedPatterns.buildList,
              ScopedPatterns.lowerAt, ScopedPatterns.lowerList, Option.map_some, Option.some.injEq] at hOut
            exact ⟨rfl, hOut.symm⟩
          · have hNe : ("Nat" == f) = false := beq_false_of_ne (Ne.symm hf)
            simp [ReferenceStep.EquationClosure.ordinary, Match.matchPatternReading, hNe] at hHit
        | cons _ _ =>
          simp [ReferenceStep.EquationClosure.ordinary, Match.matchPatternReading] at hHit
      | _ => simp [ReferenceStep.EquationClosure.ordinary, Match.matchPatternReading] at hHit

private theorem derived_no_algebra {L : LanguageDef.Source}
    (hNoAlg : L.terms.all (fun g => g.algebra?.isNone) = true)
    {s t : Pattern} (hD : EquationSemantics.DerivedInstance L s t) :
    (∃ xs ys, s = .collection .hashBag xs none ∧ t = .collection .hashBag ys none) ∨
    (∃ xs ys, s = .collection .hashSet xs none ∧ t = .collection .hashSet ys none ∧
      ∀ a, a ∈ xs ↔ a ∈ ys) := by
  have noAlg : ∀ {r k alg}, EquationSemantics.AlgebraRule L r k alg → False := by
    intro r k alg hA
    have hNone := List.all_eq_true.mp hNoAlg r hA.authored
    rw [hA.declared] at hNone
    cases hNone
  cases hD with
  | bagPerm _ _ _ => exact .inl ⟨_, _, rfl, rfl⟩
  | setPerm _ _ hP => exact .inr ⟨_, _, rfl, rfl, fun a => hP.mem_iff⟩
  | setDedup =>
    refine .inr ⟨_, _, rfl, rfl, fun x => ?_⟩
    simp
  | flatten hA _ _ => exact (noAlg hA).elim
  | singleton hA _ _ => exact (noAlg hA).elim
  | unitElim hA _ => exact (noAlg hA).elim
  | emptyUnit hA _ _ => exact (noAlg hA).elim

private theorem fill_ne_const_of_nonhole (c : DerivedContexts.OneHoleContext) (h : c ≠ .hole)
    (nm : String) (z : Pattern) : c.fill z ≠ .apply nm [] := by
  cases c with
  | hole => exact (h rfl).elim
  | apply _ pre _ post =>
    intro hEq
    have hLen := congrArg List.length (Pattern.apply.inj hEq).2
    simp at hLen
  | _ => intro hEq; cases hEq

/-- Under `AliasOnly`, `ResolvedEquations.equality` preserves `hasCheckSetMember "ZeroAlias"`
across arbitrary contexts and relation environments. -/
theorem hasCheckSetMember_invariant {lit l : LanguageDef.Source}
    {R : TypedOccurrenceReader.Reading l} {env : RelationEnv}
    (hAlias : AliasOnly lit l R) {s t : Pattern}
    (hEq : (ResolvedEquations.equality lit R env).r s t) :
    hasCheckSetMember "ZeroAlias" s = hasCheckSetMember "ZeroAlias" t := by
  obtain ⟨B, hB⟩ := hEq
  have hNoAlgB : B.language.terms.all (fun g => g.algebra?.isNone) = true := hAlias.1
  have hStepRoot : ∀ {x y : Pattern},
      (EquationSemantics.DerivedInstance B.language x y ∨
        ∃ e ∈ B.language.equations, ∃ side d,
          EquationClosure.Instance .schematic env B.language (equivalentSetoid env B.language) e side d x y) →
      ((x = .apply "NatAlias" [] ∧ y = .apply "Nat" []) ∨
       (x = .apply "Nat" [] ∧ y = .apply "NatAlias" []) ∨
       (∃ xs ys, x = .collection .hashBag xs none ∧ y = .collection .hashBag ys none) ∨
       (∃ xs ys, x = .collection .hashSet xs none ∧ y = .collection .hashSet ys none ∧
         ∀ a, a ∈ xs ↔ a ∈ ys)) := by
    intro x y hEdge
    rcases hEdge with hDer | ⟨e, hMemE, side, d, hInst⟩
    · rcases derived_no_algebra hNoAlgB hDer with hBag | hSet
      · exact .inr (.inr (.inl hBag))
      · exact .inr (.inr (.inr hSet))
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hMemE
      obtain ⟨rows, hDet, hAll⟩ := hAlias.2 v.offer.position
      have hvMem := (DeterminedReadings.equation_mem lit R hDet v).mpr rfl
      obtain ⟨hP, hBn, hL, hR⟩ := hAll v hvMem
      obtain ⟨p, ⟨hFire⟩, _⟩ := (v.ports_iff env B.language _ side d x y).mp hInst
      rcases alias_firing_endpoints hP hBn hL hR hFire with h1 | h2
      · exact .inl h1
      · exact .inr (.inl h2)
  have hFill : ∀ (c : DerivedContexts.OneHoleContext) {x y : Pattern},
      ((x = .apply "NatAlias" [] ∧ y = .apply "Nat" []) ∨
       (x = .apply "Nat" [] ∧ y = .apply "NatAlias" []) ∨
       (∃ xs ys, x = .collection .hashBag xs none ∧ y = .collection .hashBag ys none) ∨
       (∃ xs ys, x = .collection .hashSet xs none ∧ y = .collection .hashSet ys none ∧
         ∀ a, a ∈ xs ↔ a ∈ ys)) →
      hasCheckSetMember "ZeroAlias" (c.fill x) = hasCheckSetMember "ZeroAlias" (c.fill y) := by
    intro c x y hXY
    have hNotZero : x ≠ .apply "ZeroAlias" [] ∧ y ≠ .apply "ZeroAlias" [] := by
      rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl, _⟩
      · exact ⟨by decide, by decide⟩
      · exact ⟨by decide, by decide⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    cases c with
    | hole =>
      rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl, _⟩ <;> rfl
    | apply f pre inner post =>
      by_cases hf : f = "CheckSet"
      · subst hf
        rcases pre with _ | ⟨idx, _ | _⟩
        · rcases post with _ | ⟨col, _ | _⟩
          · rfl
          · cases col with
            | collection k _ rest => cases k <;> cases rest <;> rfl
            | _ => rfl
          · simp [DerivedContexts.OneHoleContext.fill, hasCheckSetMember]
        · rcases post with _ | _
          · simp only [DerivedContexts.OneHoleContext.fill, List.cons_append, List.nil_append]
            cases inner with
            | hole =>
              rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨xs, ys, rfl, rfl, hIff⟩
              · rfl
              · rfl
              · rfl
              · simp only [DerivedContexts.OneHoleContext.fill, hasCheckSetMember]
                apply Bool.eq_iff_iff.mpr
                simp only [List.any_eq_true, beq_iff_eq]
                exact ⟨fun ⟨a, ha, hEq⟩ => ⟨a, (hIff a).mp ha, hEq⟩,
                       fun ⟨a, ha, hEq⟩ => ⟨a, (hIff a).mpr ha, hEq⟩⟩
            | collection k preE innerE postE rest =>
              cases k with
              | hashSet =>
                cases rest with
                | none =>
                  simp only [DerivedContexts.OneHoleContext.fill, hasCheckSetMember]
                  have hElemIff : (innerE.fill x == Pattern.apply "ZeroAlias" []) =
                      (innerE.fill y == Pattern.apply "ZeroAlias" []) := by
                    by_cases hHole : innerE = .hole
                    · subst hHole
                      simp [DerivedContexts.OneHoleContext.fill, hNotZero.1, hNotZero.2]
                    · have h1 := fill_ne_const_of_nonhole innerE hHole "ZeroAlias" x
                      have h2 := fill_ne_const_of_nonhole innerE hHole "ZeroAlias" y
                      simp [h1, h2]
                  simp only [List.any_append, List.any_cons, hElemIff]
                | some _ => rfl
              | hashBag | vec => rfl
            | _ => rfl
          · simp [DerivedContexts.OneHoleContext.fill, hasCheckSetMember]
        · simp [DerivedContexts.OneHoleContext.fill, hasCheckSetMember]
      · simp [DerivedContexts.OneHoleContext.fill, hasCheckSetMember, hf]
    | _ => rfl
  rw [← equivalent_fixed] at hB
  change Relation.EqvGen _ s t at hB
  induction hB with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel _ _ edge =>
    cases edge with
    | apply c arg => exact hFill c (hStepRoot arg)

private theorem moveBVars_apply_nil (d e : Nat) (c : String) :
    ReferenceStep.moveBVars d e (.apply c []) = some (.apply c []) := by
  unfold ReferenceStep.moveBVars
  split <;> simp [Substitution.liftBVars, Substitution.lowerBVars?, Substitution.lowerBVarsList?]

private theorem agrees_apply_nil_inv {c : String} {t : Pattern}
    (h : ReferenceStep.Frame.agrees t (.apply c []) = true) :
    t = .apply c [] := by
  simp only [ReferenceStep.Frame.agrees, Pattern.eraseBinderMetadata, beq_iff_eq] at h
  cases t with
  | apply f args =>
    simp only [Pattern.eraseBinderMetadata, Pattern.apply.injEq] at h
    rcases h with ⟨rfl, hArgs⟩
    cases args with
    | nil => rfl
    | cons _ _ => cases hArgs
  | _ => simp [Pattern.eraseBinderMetadata] at h

/-- Direct-step and modulo-equation refusal of `CheckSet(idx, #{..., ZeroAlias, ...})`
at any depth and any authorized finite support whenever the only rule matching `"CheckSet"`
is `EachSet` and `"closed(_, ZeroAlias)"` is underivable. -/
theorem not_step_checkSet_zeroAlias (A : SharedStage 0)
    (hAssumpNil : A.assumptions = []) (hEnvEmpty : A.env = .empty)
    (hAlias : AliasOnly A.reading.entry.literals A.program.signature A.program.reading)
    (closedIdx : Fin A.reading.language.judgments.length)
    (hClosedFind : A.reading.language.judgments.findIdx (fun d => d.header.name == "closed") = closedIdx.val)
    (hClosedCount : (A.reading.language.judgments.get closedIdx).count = 2)
    (hCannot : cannotConcludeConst A.reading.language closedIdx.val 0 (Lean.Name.mkSimple "ZeroAlias") = true)
    (hZeroRead : ∀ (exp : Option (DependentJudgments.Term 0)),
      DependentJudgments.expressionAt A.reading.language.entry exp (fun _ => none) (.apply "ZeroAlias" []) =
        some (.const (Lean.Name.mkSimple "ZeroAlias")))
    (hVisits : ∀ v : A.program.Visit,
      (∃ f args, f ≠ "CheckSet" ∧ v.result.source.left = .apply f args) ∨
      (v.result.source.left = .apply "CheckSet" [.fvar "a", .collection .hashSet [] (some "xs")] ∧
       v.result.source.premises = [.forAll "xs" "x" (.relationQuery "closed" [.fvar "a", .fvar "x"])] ∧
       v.result.source.bindings = none))
    {x y : A.State} (hHas : hasCheckSetMember "ZeroAlias" x.term = true) :
    ¬ A.Step x y := by
  rintro ⟨x', y', hEquiv1, hDir, _⟩
  obtain ⟨_, _, sup, _, hEq⟩ := hEquiv1
  have hHas' : hasCheckSetMember "ZeroAlias" x'.term = true := by
    rw [← hasCheckSetMember_invariant hAlias hEq]; exact hHas
  cases hTerm : x'.term with
  | apply f args =>
    cases hArgs : args with
    | nil => simp [hTerm, hArgs, hasCheckSetMember] at hHas'
    | cons idx rest1 =>
      cases hRest1 : rest1 with
      | nil => simp [hTerm, hArgs, hRest1, hasCheckSetMember] at hHas'
      | cons col rest2 =>
        cases hRest2 : rest2 with
        | cons _ _ => simp [hTerm, hArgs, hRest1, hRest2, hasCheckSetMember] at hHas'
        | nil =>
          cases hCol : col with
          | collection k elems tail =>
            cases k with
            | hashBag | vec => simp [hTerm, hArgs, hRest1, hRest2, hCol, hasCheckSetMember] at hHas'
            | hashSet =>
              cases tail with
              | some _ => simp [hTerm, hArgs, hRest1, hRest2, hCol, hasCheckSetMember] at hHas'
              | none =>
                have hfEq : f = "CheckSet" := by
                  by_contra hfNe
                  simp [hTerm, hArgs, hRest1, hRest2, hCol, hasCheckSetMember, hfNe] at hHas'
                subst hfEq
                have hMemZero : Pattern.apply "ZeroAlias" [] ∈ elems := by
                  simp only [hTerm, hArgs, hRest1, hRest2, hCol, hasCheckSetMember,
                    List.any_eq_true, beq_iff_eq] at hHas'
                  obtain ⟨e, he, hEqE⟩ := hHas'
                  exact hEqE ▸ he
                obtain ⟨v, z, _⟩ := (A.directStep_iff_event x' y').mp hDir
                obtain ⟨vs, d, _, hChecked, _, _⟩ := z.replayed
                have hSV : ReferenceStep.StepValid (v.provider A.env)
                    {A.program.signature with rewrites := vs.map A.program.sites.rule}
                    (.apply "CheckSet" [idx, .collection .hashSet elems none]) d z.target := by
                  have hRaw := (ReferenceStep.checkStep_eq_some_iff ..).mp hChecked
                  have hPatEq : x'.term = .apply "CheckSet" [idx, .collection .hashSet elems none] := by
                    rw [hTerm, hArgs, hRest1, hRest2, hCol]
                  exact hPatEq ▸ hRaw
                cases hSV with
                | @rule _ _ rIdx rw bs _ _ hRw hMatch hPrems _ =>
                  have hRwMem : rw ∈ vs.map A.program.sites.rule := List.mem_of_getElem? hRw
                  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hRwMem
                  rcases hVisits u with ⟨g, gArgs, hgNe, hgLeft⟩ | ⟨hLeft, hPremsEq, hBindNone⟩
                  · -- Non-`CheckSet` rule cannot match `CheckSet`
                    change bs ∈ ReferenceStep.Inputs.schematic.matchLeft u.result.source _ at hMatch
                    have hNeB : (g == "CheckSet") = false := beq_false_of_ne hgNe
                    simp [ReferenceStep.Inputs.matchLeft, hgLeft, Match.matchPatternReading, hNeB] at hMatch
                  · -- `EachSet` rule: extract bindings `a ↦ idx`, `xs ↦ #{elems}`
                    change bs ∈ ReferenceStep.Inputs.schematic.matchLeft u.result.source _ at hMatch
                    have hCapA : Match.captureDepth "a" 0
                        (.apply "CheckSet" [.fvar "a", .collection .hashSet [] (some "xs")]) = some 0 := rfl
                    have hCapXs : Match.captureDepth "xs" 0
                        (.apply "CheckSet" [.fvar "a", .collection .hashSet [] (some "xs")]) = some 0 := rfl
                    have hNeVec : (CollType.hashSet == CollType.vec) = false := rfl
                    simp only [ReferenceStep.Inputs.matchLeft, ReferenceStep.Inputs.leftValue,
                      hLeft, hBindNone, Match.matchPatternReading, Match.matchArgsReading,
                      Match.matchBagReading, Match.readBinding, hNeVec, Bool.false_eq_true,
                      ReferenceStep.Inputs.atBinding, hCapA, hCapXs, Option.getD_some,
                      ReferenceStep.moveBVars, Nat.le_refl, Nat.sub_self, ↓reduceIte,
                      Substitution.liftBVars_zero, Option.map_some, Option.toList_some,
                      List.mem_flatMap, List.mem_singleton, List.mem_filterMap,
                      beq_self_eq_true, List.length_cons, List.length_nil, Bool.and_self] at hMatch
                    obtain ⟨b1, rfl, b2, hb2, hMrg⟩ := hMatch
                    obtain ⟨bCol, rfl, bNil, rfl, hMrg2⟩ := hb2
                    simp only [Match.mergeBindingsWith, List.foldlM_nil, pure, Option.some.injEq] at hMrg2
                    subst hMrg2
                    have hNeAXs : ("a" == "xs") = false := by decide
                    simp only [Match.mergeBindingsWith, List.foldlM_cons, List.foldlM_nil,
                      List.find?_cons, hNeAXs, List.find?_nil, bind, pure,
                      Option.bind_some, Option.some.injEq] at hMrg
                    subst hMrg
                    have hLkA : ([("xs", Pattern.collection .hashSet elems none), ("a", idx)] : Match.Bindings).lookup "a" = some idx := by
                      rfl
                    have hLkXs : ([("xs", Pattern.collection .hashSet elems none), ("a", idx)] : Match.Bindings).lookup "xs" =
                        some (.collection .hashSet elems none) := by
                      rfl
                    have hRuleU : A.program.sites.rule u = u.result.source := rfl
                    rw [hRuleU, hPremsEq] at hPrems
                    cases hPrems with
                    | cons hEach _ =>
                      cases hEach with
                      | base hB _ => cases hB
                      | step hE _ _ _ _ => cases hE
                      | forAll hLk hFA =>
                        change some (Pattern.collection .hashSet elems none) = some (Pattern.collection _ _ none) at hLk
                        cases hLk
                        -- Extract `PremiseValid` for `e = ZeroAlias ∈ elems`
                        have hElemPrem : ∀ {lang sites es ws},
                            ReferenceStep.ForAllValid (v.provider A.env) lang sites
                              [("xs", Pattern.collection .hashSet elems none), ("a", idx)] "x"
                              (.relationQuery "closed" [.fvar "a", .fvar "x"]) es ws →
                            Pattern.apply "ZeroAlias" [] ∈ es →
                            ∃ w res, ReferenceStep.PremiseValid (v.provider A.env) lang
                              sites (ReferenceStep.bindParameter [("xs", .collection .hashSet elems none), ("a", idx)] "x" (.apply "ZeroAlias" []))
                              (.relationQuery "closed" [.fvar "a", .fvar "x"]) w res := by
                          intro lang sites es ws hF hMem
                          induction es generalizing ws with
                          | nil => cases hMem
                          | cons hd tl ih =>
                            cases hF with
                            | cons hP hRest =>
                              rcases List.mem_cons.mp hMem with rfl | hTl
                              · exact ⟨_, _, hP⟩
                              · exact ih hRest hTl
                        obtain ⟨wZ, resZ, hPZ⟩ := hElemPrem hFA hMemZero
                        cases hPZ with
                        | step hE _ _ _ _ => cases hE
                        | base _ hObs =>
                          rw [ReferenceStep.Guard.read_query] at hObs
                          unfold ReferenceStep.Guard.query ReferenceStep.Guard.provided at hObs
                          let bs' := ReferenceStep.bindParameter [("xs", .collection .hashSet elems none), ("a", idx)] "x" (.apply "ZeroAlias" [])
                          have hBindA : bs'.lookup "a" = some idx := rfl
                          have hBindX : bs'.lookup "x" = some (.apply "ZeroAlias" []) := rfl
                          -- Extract queried tuple from `v.provider A.env`
                          simp only [List.mem_flatMap, List.mem_filterMap] at hObs
                          obtain ⟨tuple, hTup, m1, hAcc, _⟩ := hObs
                          cases hOff : ReferenceStep.Guard.offer _ bs' [.fvar "a", .fvar "x"] with
                          | none => rw [hOff] at hTup; cases hTup
                          | some req =>
                            rw [hOff] at hTup
                            simp only [List.mem_append] at hTup
                            have hNoBuiltin : ∀ lang, tuple ∉ Engine.builtinRelationTuples lang "closed" req := fun lang => by
                              simp [Engine.builtinRelationTuples]
                            have hInProv : tuple ∈ (v.provider A.env).tuples "closed" req :=
                              hTup.resolve_left (hNoBuiltin _)
                            -- Since `A.env = .empty`, `tuple` must come from an approved answer `c ∈ v.answers`
                            unfold SharedJudgments.Reading.Supply.provider at hInProv
                            rw [hEnvEmpty] at hInProv
                            simp only [RelationReads.extend, Engine.RelationEnv.empty, List.nil_append,
                              List.mem_filterMap, List.mem_map] at hInProv
                            obtain ⟨uAns, ⟨c, hcMem, rfl⟩, hCond⟩ := hInProv
                            split at hCond
                            · rename_i hRelReq
                              obtain ⟨hRelEq, _⟩ := hRelReq
                              have hResEq : c.use.result = tuple := Option.some.inj hCond
                              -- `hAcc` (with `address = none`) forces `tuple = [t0, ZeroAlias]`
                              have hTup2 : ∃ t0, tuple = [t0, .apply "ZeroAlias" []] := by
                                simp only [ReferenceStep.Inputs.scope, ReferenceStep.Guard.accept] at hAcc
                                cases hT : tuple with
                                | nil => simp [hT, ReferenceStep.Frame.readFields] at hAcc
                                | cons t0 ts1 =>
                                  cases hTs1 : ts1 with
                                  | nil =>
                                    simp [hT, hTs1, ReferenceStep.Frame.readFields] at hAcc
                                    obtain ⟨_, _, hm⟩ := hAcc
                                    split at hm <;> cases hm
                                  | cons t1 ts2 =>
                                    cases hTs2 : ts2 with
                                    | cons _ _ =>
                                      simp [hT, hTs1, hTs2, ReferenceStep.Frame.readFields] at hAcc
                                      obtain ⟨_, _, hm⟩ := hAcc
                                      split at hm
                                      · cases hm
                                      · simp only [List.mem_filterMap, List.mem_flatMap] at hm
                                        obtain ⟨_, ⟨_, _, hEmp⟩, _⟩ := hm
                                        split at hEmp <;> cases hEmp
                                    | nil =>
                                      rw [hT, hTs1, hTs2] at hAcc
                                      unfold ReferenceStep.Frame.readFields at hAcc
                                      simp only [List.mem_flatMap] at hAcc
                                      obtain ⟨first, hRec0, hRestAcc⟩ := hAcc
                                      have hFirstNil : first = [] := by
                                        unfold ReferenceStep.Frame.receive at hRec0
                                        dsimp only at hRec0
                                        have hLk0 : Match.Bindings.lookup
                                            (ReferenceStep.bindParameter [("xs", Pattern.collection .hashSet elems none), ("a", idx)] "x" (.apply "ZeroAlias" []))
                                            "a" = some idx := rfl
                                        rw [hLk0] at hRec0
                                        dsimp only at hRec0
                                        split at hRec0
                                        · exact List.mem_singleton.mp hRec0
                                        · cases hRec0
                                      subst hFirstNil
                                      have hMrgNil : Match.mergeBindings bs' [] = some bs' := rfl
                                      rw [hMrgNil] at hRestAcc
                                      simp only [List.mem_filterMap] at hRestAcc
                                      obtain ⟨later, hRec1All, _⟩ := hRestAcc
                                      unfold ReferenceStep.Frame.readFields at hRec1All
                                      simp only [List.mem_flatMap] at hRec1All
                                      obtain ⟨first1, hRec1, _⟩ := hRec1All
                                      unfold ReferenceStep.Frame.receive at hRec1
                                      dsimp only at hRec1
                                      have hLk1 : Match.Bindings.lookup bs' "x" = some (.apply "ZeroAlias" []) := rfl
                                      rw [hLk1] at hRec1
                                      dsimp only at hRec1
                                      have hAddrNone :
                                          (ReferenceStep.Inputs.schematic.localSites
                                            (ReferenceStep.Inputs.schematic.start u.result.source) "xs" "x"
                                            (.relationQuery "closed" [.fvar "a", .fvar "x"])).address = none := by
                                        simp [ReferenceStep.Inputs.localSites, ReferenceStep.Inputs.start,
                                          ReferenceStep.Address.start, hBindNone]
                                      have hActZero :
                                          ((ReferenceStep.Inputs.schematic.localSites
                                            (ReferenceStep.Inputs.schematic.start u.result.source) "xs" "x"
                                            (.relationQuery "closed" [.fvar "a", .fvar "x"])).sending bs' 1 "x" []
                                            (ReferenceStep.Inputs.schematic.localSites
                                              (ReferenceStep.Inputs.schematic.start u.result.source) "xs" "x"
                                              (.relationQuery "closed" [.fvar "a", .fvar "x"])).depth).act
                                            (.apply "ZeroAlias" []) = some (.apply "ZeroAlias" []) := by
                                        unfold ReferenceStep.Frame.sending ReferenceStep.Frame.forward ReferenceStep.atUse
                                        rw [hAddrNone]
                                        dsimp only [Bool.false_eq_true, ↓reduceIte]
                                        cases Match.captureDepth "x" 0 _ with
                                        | none => rfl
                                        | some d => exact moveBVars_apply_nil d _ "ZeroAlias"
                                      rw [hActZero] at hRec1
                                      simp only [Option.any_some] at hRec1
                                      split at hRec1
                                      · rename_i hAgr
                                        exact ⟨t0, by rw [agrees_apply_nil_inv hAgr]⟩
                                      · cases hRec1
                              obtain ⟨t0, hTupEq⟩ := hTup2
                              have hGrant : A.reading.grant A.caller c.use :=
                                (A.reading.batch A.caller (v.answers.map (·.use))).mp
                                  ⟨v.answers, rfl, v.approved⟩ c.use (List.mem_map_of_mem hcMem)
                              obtain ⟨qDer, hReqDer, hDer⟩ := hGrant
                              obtain ⟨_, callDer, hReadCall, rfl⟩ :=
                                (DependentJudgments.Guards.request_iff A.caller c.use qDer).mp hReqDer
                              rw [hRelEq, hResEq, hTupEq] at hReadCall
                              unfold DependentJudgments.readCall at hReadCall
                              dsimp only at hReadCall
                              rw [hClosedFind] at hReadCall
                              simp only [closedIdx.isLt, ↓reduceDIte, bind, pure,
                                Option.bind_eq_some_iff, Option.some.injEq] at hReadCall
                              obtain ⟨xsDer, hTeleDer, σDer, hVecDer, rfl⟩ := hReadCall
                              -- Unfold `readTelescope` on `[t0, ZeroAlias]`
                              unfold DependentJudgments.readTelescope at hTeleDer
                              simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hTeleDer
                              obtain ⟨v0, _, xs1, hTele1, rfl⟩ := hTeleDer
                              unfold DependentJudgments.readTelescope at hTele1
                              simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hTele1
                              obtain ⟨v1, hv1, xs2, hTele2, rfl⟩ := hTele1
                              unfold DependentJudgments.readTelescope at hTele2
                              cases Option.some.inj hTele2
                              have hv1Const : v1 = .const (Lean.Name.mkSimple "ZeroAlias") :=
                                Option.some.inj (hv1.symm.trans (hZeroRead _))
                              have hFwd := (DependentJudgments.vector_iff [v0, v1] σDer).mp hVecDer
                              have hSlot1 : 1 < (A.reading.language.judgments.get closedIdx).count := by omega
                              have hSlot0 : 0 < (A.reading.language.judgments.get closedIdx).count := by omega
                              have hRev1 : (⟨1, hSlot1⟩ : Fin (A.reading.language.judgments.get closedIdx).count).rev = ⟨0, hSlot0⟩ := by
                                apply Fin.ext
                                simp only [Fin.val_rev, hClosedCount]
                              have hSig0 : σDer ⟨0, hSlot0⟩ = .const (Lean.Name.mkSimple "ZeroAlias") := by
                                have hGet : (DependentJudgments.forward σDer)[1]? = some v1 := by
                                  rw [← hFwd]; rfl
                                simp only [DependentJudgments.forward, List.getElem?_ofFn, hSlot1,
                                  ↓reduceDIte, Option.some.injEq] at hGet
                                rw [hRev1] at hGet
                                exact hGet.trans hv1Const
                              exact not_derives_of_cannotConcludeConst hAssumpNil hSlot0 hSig0 hCannot hDer
                            · cases hCond
          | _ => simp [hTerm, hArgs, hRest1, hRest2, hCol, hasCheckSetMember] at hHas'
  | _ => simp [hTerm, hasCheckSetMember] at hHas'

end StageMapHelpers

/-! ## Concrete 3-Stage Authored Witness & Negative Controls (`S7ThreeStage`) -/

namespace S7ThreeStage

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)

def pNat : Pattern := .apply "Nat" []
def pZero : Pattern := .apply "Zero" []
def pZeroAlias : Pattern := .apply "ZeroAlias" []
def pOne : Pattern := .apply "One" []
def pFresh : Pattern := .apply "Fresh" []
def pDone : Pattern := .apply "Done" []
def pCleared : Pattern := .apply "Cleared" []
def pPinFresh : Pattern := .apply "Pin" [pFresh]
def pSingleZero : Pattern := .apply "CheckSet" [pNat, .collection .hashSet [pZero] none]
def pPair01 : Pattern := .apply "CheckSet" [pNat, .collection .hashSet [pZero, pZeroAlias] none]
def pPair10 : Pattern := .apply "CheckSet" [pNat, .collection .hashSet [pZeroAlias, pZero] none]
def pBagTriple : Pattern := .apply "Check" [pNat, .collection .hashBag [pZeroAlias, pOne, pZero] none]

def ctxCheckSetNat : DerivedContexts.OneHoleContext := .apply "CheckSet" [pNat] .hole []
def ctxCheckNat : DerivedContexts.OneHoleContext := .apply "Check" [pNat] .hole []

def doubledSetSite : MemberPresentations.Visit := ⟨ctxCheckSetNat, .hashSet, [pZero, pZeroAlias], [pZero, pZeroAlias]⟩
def onceSetSite : MemberPresentations.Visit := ⟨ctxCheckSetNat, .hashSet, [pZero, pZero], [pZero]⟩
def tripleBagSite : MemberPresentations.Visit := ⟨ctxCheckNat, .hashBag, [pZero, pOne, pZero], [pZero, pOne, pZero]⟩

def tAnswer : DependentJudgments.Term 0 := .const (Lean.Name.mkSimple "Answer")
def tFlag : DependentJudgments.Term 0 := .const (Lean.Name.mkSimple "Flag")

/-- 3-stage filtered diagram `0 → 1 → 2` in `SharedStage 0` over `Fin 3` (top element `2`). -/
def mkThreeStageDiagram (S0 S1 S2 : SharedStage 0)
    (h01 : S0 ⟶ S1) (h12 : S1 ⟶ S2) : IndDiagram (SharedStage 0) where
  I := Fin 3
  category := Preorder.smallCategory (Fin 3)
  filtered :=
    { cocone_objs := fun _ _ => ⟨⟨2, by omega⟩,
        homOfLE (Fin.mk_le_mk.mpr (by omega)), homOfLE (Fin.mk_le_mk.mpr (by omega)), trivial⟩
      cocone_maps := fun _ _ _ _ => ⟨⟨2, by omega⟩,
        homOfLE (Fin.mk_le_mk.mpr (by omega)), Subsingleton.elim _ _⟩
      nonempty := ⟨⟨0, by omega⟩⟩ }
  F :=
    { obj := fun
        | ⟨0, _⟩ => S0
        | ⟨1, _⟩ => S1
        | ⟨2, _⟩ => S2
      map := fun {i j} hij => by
        have hle : i.val ≤ j.val := leOfHom hij
        rcases i with ⟨iv, ilt⟩
        rcases j with ⟨jv, jlt⟩
        dsimp only at hle
        match iv, jv with
        | 0, 0 => exact 𝟙 S0
        | 0, 1 => exact h01
        | 0, 2 => exact h01 ≫ h12
        | 1, 1 => exact 𝟙 S1
        | 1, 2 => exact h12
        | 2, 2 => exact 𝟙 S2
        | 1, 0 | 2, 0 | 2, 1 | _ + 3, _ | _, _ + 3 => exact (by omega : False).elim
      map_id := fun i => by
        rcases i with ⟨iv, ilt⟩
        match iv with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | _ + 3 => omega
      map_comp := fun {i j k} f g => by
        have h1 : i.val ≤ j.val := leOfHom f
        have h2 : j.val ≤ k.val := leOfHom g
        rcases i with ⟨iv, ilt⟩
        rcases j with ⟨jv, jlt⟩
        rcases k with ⟨kv, klt⟩
        dsimp only at h1 h2 ⊢
        match iv, jv, kv with
        | 0, 0, 0 => exact (Category.id_comp _).symm
        | 0, 0, 1 => exact (Category.id_comp _).symm
        | 0, 0, 2 => exact (Category.id_comp _).symm
        | 0, 1, 1 => exact (Category.comp_id _).symm
        | 0, 1, 2 => rfl
        | 0, 2, 2 => exact (Category.comp_id _).symm
        | 1, 1, 1 => exact (Category.id_comp _).symm
        | 1, 1, 2 => exact (Category.id_comp _).symm
        | 1, 2, 2 => exact (Category.comp_id _).symm
        | 2, 2, 2 => exact (Category.id_comp _).symm
        | 1, 0, _ | 2, 0, _ | 2, 1, _ | _, 1, 0 | _, 2, 0 | _, 2, 1
        | _ + 3, _, _ | _, _ + 3, _ | _, _, _ + 3 => exact (by omega : False).elim }

/-- Witness bundle type for the 3-stage authored scenario (every theorem in `Bundle` is
kernel-proven for any `b : Bundle f0 f1 f2`):
- Stage 0: `DependentCollections.module` minus `ZeroEq` (`Universe`)
- Stage 1: theory join `Extra \/ Universe` (non-equational growth adding `Mark`/`Flag`/`Fresh`/
  `Pin`/`Cleared`/`markReady`/`MarkFresh`/`StampMark` and shifting `Universe` ordinals `0,1,2 ↦ 1,2,3`)
- Stage 2: Stage 1 + `ZeroEq` (equational growth collapsing `ZeroAlias = Zero`). -/
structure Bundle (f0 f1 f2 : ModuleGrammar.Files Atom) where
  stage0 : SharedStage 0
  stage1 : SharedStage 0
  stage2 : SharedStage 0
  files0 : stage0.files = f0
  files1 : stage1.files = f1
  files2 : stage2.files = f2
  hom01 : stage0 ⟶ stage1
  hom12 : stage1 ⟶ stage2
  hom01_index : hom01.index = Nat.succ
  hom01_rewrite : hom01.symbols.rewrite = id
  hom12_index : hom12.index = id
  hom12_symbols : hom12.symbols = .id
  -- Formed states
  singleZero0 : stage0.State
  singleZero0_term : singleZero0.term = pSingleZero
  done0 : stage0.State
  done0_term : done0.term = pDone
  pair01_0 : stage0.State
  pair01_0_term : pair01_0.term = pPair01
  pinFresh1 : stage1.State
  pinFresh1_term : pinFresh1.term = pPinFresh
  cleared1 : stage1.State
  cleared1_term : cleared1.term = pCleared
  pair01_1 : stage1.State
  pair01_1_term : pair01_1.term = pPair01
  done1 : stage1.State
  done1_term : done1.term = pDone
  pair01_2 : stage2.State
  pair01_2_term : pair01_2.term = pPair01
  pair10_2 : stage2.State
  pair10_2_term : pair10_2.term = pPair10
  onceZero2 : stage2.State
  onceZero2_term : onceZero2.term = onceSetSite.focus
  onceZero2_ty : onceZero2.ty = pair01_2.ty
  pair10_2_ty : pair10_2.ty = pair01_2.ty
  bagTriple2 : stage2.State
  bagTriple2_term : bagTriple2.term = pBagTriple
  bagTripleFocus2 : stage2.State
  bagTripleFocus2_term : bagTripleFocus2.term = tripleBagSite.focus
  bagTripleFocus2_ty : bagTripleFocus2.ty = bagTriple2.ty
  done2 : stage2.State
  done2_term : done2.term = pDone
  -- Positive 1: Stage 0 EachSet at ordinal 2
  supply0 : stage0.reading.Supply stage0.caller
  event0 : stage0.program.Event (stage0.boundary singleZero0 done0) stage0.env stage0.domain supply0 singleZero0.term
  event0_target : event0.target = done0.term
  event0_ordinal : ∃ bs ws, event0.proof = .rule 2 bs ws
  -- Positive 3: Stage 1 StampMark at ordinal 0
  supplyStamp1 : stage1.reading.Supply stage1.caller
  eventStamp1 : stage1.program.Event (stage1.boundary pinFresh1 cleared1) stage1.env stage1.domain supplyStamp1 pinFresh1.term
  eventStamp1_target : eventStamp1.target = cleared1.term
  eventStamp1_ordinal : ∃ bs ws, eventStamp1.proof = .rule 0 bs ws
  -- Negative 1: shifted ordinals witness (`EachSet` at 2 in Stage 0 vs `PeelBag` at 2 in Stage 1)
  rw0_at_2 : (stage0.program.signature.rewrites[2]?).map RewriteRule.name = some "EachSet"
  rw1_at_2 : (stage1.program.signature.rewrites[2]?).map RewriteRule.name = some "PeelBag"
  -- Negative 2: Stage 0 & Stage 1 refusal of `CheckSet(Nat, #{Zero, ZeroAlias})`
  no_pair_stage0 : ¬ stage0.Step pair01_0 done0
  no_pair_stage1 : ¬ stage1.Step pair01_1 done1
  -- Negative 3: Stage 1 local separation proof collapses in Stage 2
  sep1_head : HeadSeparation.check (· == "Zero") stage1.reading.entry.literals stage1.program.signature = true
  sep1_reading : MemberConversion.Reading stage1.reading.entry.literals stage1.program.reading .empty
    [pZero, pZeroAlias] doubledSetSite
  collapse2_same : MemberConversion.same stage2.reading.entry.literals stage2.program.reading .empty
    pZero pZeroAlias
  collapse2_head_false : HeadSeparation.check (· == "Zero") stage2.reading.entry.literals stage2.program.signature = false
  -- Positive 4: Stage 2 equational collapse (both orders, 1 citation, shifted ordinal 3) & HashBag 3 citations
  supply2_zero : stage2.reading.Supply stage2.caller
  step2_pair01 : stage2.program.MemberStep (stage2.boundary onceZero2 done2) stage2.env stage2.domain
    supply2_zero [pZero, pZeroAlias] onceSetSite
  step2_pair01_target : step2_pair01.event.target = done2.term
  step2_pair01_proof : ∃ bs w, step2_pair01.event.proof = .rule 3 bs [.forAll [w]]
  step2_pair10 : stage2.program.MemberStep (stage2.boundary onceZero2 done2) stage2.env stage2.domain
    supply2_zero [pZeroAlias, pZero] onceSetSite
  step2_pair10_target : step2_pair10.event.target = done2.term
  step2_pair10_proof : ∃ bs w, step2_pair10.event.proof = .rule 3 bs [.forAll [w]]
  supply2_both : stage2.reading.Supply stage2.caller
  step2_bagTriple : stage2.program.MemberStep (stage2.boundary bagTripleFocus2 done2) stage2.env stage2.domain
    supply2_both [pZeroAlias, pOne, pZero] tripleBagSite
  step2_bagTriple_target : step2_bagTriple.event.target = done2.term
  step2_bagTriple_proof : ∃ bs w1 w2 w3, step2_bagTriple.event.proof = .rule 1 bs [.forAll [w1, w2, w3]]

namespace Bundle

variable {f0 f1 f2 : ModuleGrammar.Files Atom} (b : Bundle f0 f1 f2)

abbrev diagram : IndDiagram (SharedStage 0) :=
  mkThreeStageDiagram b.stage0 b.stage1 b.stage2 b.hom01 b.hom12

/-- **Positive 2:** `hom01.mapEvent` transports Stage 0's live `EachSet` event (ordinal `2`)
into Stage 1 at **shifted ordinal `3`**, preserving exact mapped support, `Done` target,
and authored `occurrence` origins in `stage1.reading.entry.spelling.rewrites`. -/
theorem stage0_transport_shifted :
    ∃ (vs : List b.stage0.program.Visit)
      (v' : b.stage1.reading.Supply b.stage1.caller)
      (z' : b.stage1.program.Event
              (b.stage1.boundary (b.hom01.mapState b.singleZero0) (b.hom01.mapState b.done0))
              b.stage1.env b.stage1.domain v' (b.hom01.mapState b.singleZero0).term),
      vs.map ResolvedCollections.Visit.offer = b.event0.data ∧
      v'.answers.map (·.use) = b.supply0.answers.map (fun c => mapUse b.hom01.symbols c.use) ∧
      z'.target = (b.hom01.mapState b.done0).term ∧
      (∃ bs' ws', z'.proof = .rule 3 bs' ws') ∧
      (∀ u ∈ vs.map b.hom01.select,
        ∃ orig, b.stage1.reading.entry.spelling.rewrites[u.offer.position.val]? = some orig ∧
          ContextualApplications.Represents orig (b.stage1.program.signature.rewrites.get u.offer.position)) := by
  obtain ⟨vs, v', z', hData, hSup, hTgt, hPrf, _, hOrig⟩ := b.hom01.mapEvent b.event0 b.event0_target
  obtain ⟨bs, ws, hEq0⟩ := b.event0_ordinal
  refine ⟨vs, v', z', hData, hSup, hTgt, ?_, hOrig⟩
  rw [hPrf, hEq0]
  simp only [SharedStage.Hom.carryWitness, Rules.carry, SharedStage.Hom.baseRules,
    b.hom01_index]
  exact ⟨_, _, rfl⟩

/-- **Negative Control 1 (Misnumbered Map Refusal):**
No `SharedStage.Hom b.stage0 b.stage1` can use unshifted `index = id` with `symbols.rewrite = id`,
because ordinal `2` is `EachSet` in Stage 0 and `PeelBag` in Stage 1. -/
theorem no_unshifted_hom01 :
    ¬ ∃ h : SharedStage.Hom b.stage0 b.stage1, h.index = id ∧ h.symbols.rewrite = id := by
  rintro ⟨h, hIdx, hRw⟩
  cases h0 : b.stage0.program.signature.rewrites[2]? with
  | none =>
    have hW0 := b.rw0_at_2
    rw [h0] at hW0; cases hW0
  | some r0 =>
    have hName0 : r0.name = "EachSet" := by
      have h' := b.rw0_at_2
      rw [h0] at h'
      exact Option.some.inj h'
    have h1 := h.lookup 2 r0 h0
    rw [hIdx] at h1
    simp only [id_eq] at h1
    have hName1 : (b.stage1.program.signature.rewrites[2]?).map RewriteRule.name = some "EachSet" := by
      rw [h1]
      simp [mapRewriteRule, hRw, hName0]
    have hEq := Option.some.inj (hName1.symm.trans b.rw1_at_2)
    exact absurd hEq (by decide)

/-- **Negative Control 3 (Collapsed Local Separation Proof):**
Stage 1's 2-element `HashSet` separation `MemberConversion.Reading` on `[Zero, ZeroAlias]`
no longer holds in Stage 2 once `ZeroEq` identifies `Zero` and `ZeroAlias`. -/
theorem collapse2_no_reading :
    ¬ MemberConversion.Reading b.stage2.reading.entry.literals b.stage2.program.reading .empty
        [pZero, pZeroAlias] doubledSetSite := by
  intro hR
  have hDist := hR.distinct rfl
  simp only [doubledSetSite, List.pairwise_cons, List.mem_singleton, forall_eq] at hDist
  exact hDist.1 b.collapse2_same

/-- **Positive 3 in Colimit:** Stage 1's genuinely new non-equational rule `StampMark`
steps in `indAmbient b.diagram`. -/
theorem colimit_stage1_stampMark :
    (indAmbient b.diagram).Step
      (OperationalColimits.inject (b.diagram.F ⋙ sharedOperational 0) (⟨1, by omega⟩ : Fin 3) b.pinFresh1)
      (OperationalColimits.inject (b.diagram.F ⋙ sharedOperational 0) (⟨1, by omega⟩ : Fin 3) b.cleared1) := by
  have hS7 := (s7_iii_ind_non_equational_growth (X := b.diagram) (Y := b.diagram) (𝟙 b.diagram.value)
    (i := (⟨1, by omega⟩ : Fin 3)) (j := (⟨1, by omega⟩ : Fin 3)) (a := 𝟙 b.stage1)
    (IndDiagram.represents_id b.diagram (⟨1, by omega⟩ : Fin 3))).2.1
  have hStep := hS7 b.pinFresh1 b.cleared1 b.supplyStamp1 b.eventStamp1 b.eventStamp1_target
  change (indAmbient b.diagram).Step
    (OperationalColimits.inject (b.diagram.F ⋙ sharedOperational 0) (⟨1, by omega⟩ : Fin 3)
      ((SharedStage.Hom.id b.stage1).mapState b.pinFresh1))
    (OperationalColimits.inject (b.diagram.F ⋙ sharedOperational 0) (⟨1, by omega⟩ : Fin 3)
      ((SharedStage.Hom.id b.stage1).mapState b.cleared1)) at hStep
  simpa only [SharedStage.Hom.mapState_id] using hStep

/-- **Positive 4 in Colimit:** Both operand orders of `CheckSet(Nat, #{Zero, ZeroAlias})`
step to `Done` in `indAmbient b.diagram` (via Stage 2 `MemberStep`s with 1 citation),
while refused at both Stage 0 (`b.no_pair_stage0`) and Stage 1 (`b.no_pair_stage1`). -/
theorem colimit_stage2_pair01_and_pair10 :
    (indAmbient b.diagram).Step
      (OperationalColimits.inject (b.diagram.F ⋙ sharedOperational 0) (⟨2, by omega⟩ : Fin 3) b.pair01_2)
      (OperationalColimits.inject (b.diagram.F ⋙ sharedOperational 0) (⟨2, by omega⟩ : Fin 3) b.done2) ∧
    (indAmbient b.diagram).Step
      (OperationalColimits.inject (b.diagram.F ⋙ sharedOperational 0) (⟨2, by omega⟩ : Fin 3) b.pair10_2)
      (OperationalColimits.inject (b.diagram.F ⋙ sharedOperational 0) (⟨2, by omega⟩ : Fin 3) b.done2) := by
  have hS7 := (s7_iii_ind_non_equational_growth (X := b.diagram) (Y := b.diagram) (𝟙 b.diagram.value)
    (i := (⟨2, by omega⟩ : Fin 3)) (j := (⟨2, by omega⟩ : Fin 3)) (a := 𝟙 b.stage2)
    (IndDiagram.represents_id b.diagram (⟨2, by omega⟩ : Fin 3))).2.2.1
  have hCanon01 : (MemberPresentations.carrier onceSetSite.kind [pZero, pZeroAlias]).hasCanonicalBinderMetadata := by
    decide
  have hCanon10 : (MemberPresentations.carrier onceSetSite.kind [pZeroAlias, pZero]).hasCanonicalBinderMetadata := by
    decide
  have hCanonObs : (MemberPresentations.carrier onceSetSite.kind onceSetSite.observed).hasCanonicalBinderMetadata := by
    decide
  have h1 := hS7 b.pair01_2 b.onceZero2 b.done2 [pZero, pZeroAlias] onceSetSite b.supply2_zero
    b.pair01_2_term b.onceZero2_term b.onceZero2_ty.symm hCanon01 hCanonObs
    b.step2_pair01 b.step2_pair01_target
  have h2 := hS7 b.pair10_2 b.onceZero2 b.done2 [pZeroAlias, pZero] onceSetSite b.supply2_zero
    b.pair10_2_term b.onceZero2_term (b.pair10_2_ty.trans b.onceZero2_ty.symm) hCanon10 hCanonObs
    b.step2_pair10 b.step2_pair10_target
  change (indAmbient b.diagram).Step
    (OperationalColimits.inject (b.diagram.F ⋙ sharedOperational 0) (⟨2, by omega⟩ : Fin 3)
      ((SharedStage.Hom.id b.stage2).mapState b.pair01_2))
    (OperationalColimits.inject (b.diagram.F ⋙ sharedOperational 0) (⟨2, by omega⟩ : Fin 3)
      ((SharedStage.Hom.id b.stage2).mapState b.done2)) at h1
  change (indAmbient b.diagram).Step
    (OperationalColimits.inject (b.diagram.F ⋙ sharedOperational 0) (⟨2, by omega⟩ : Fin 3)
      ((SharedStage.Hom.id b.stage2).mapState b.pair10_2))
    (OperationalColimits.inject (b.diagram.F ⋙ sharedOperational 0) (⟨2, by omega⟩ : Fin 3)
      ((SharedStage.Hom.id b.stage2).mapState b.done2)) at h2
  exact ⟨by simpa only [SharedStage.Hom.mapState_id] using h1,
         by simpa only [SharedStage.Hom.mapState_id] using h2⟩

/-- A single supply supports the collapsed set and the three-member bag.
No supply makes the set step available before the alias equation. -/
theorem collection_table :
    b.stage2.Realizes (fun bag : Bool => if bag then b.bagTriple2 else b.pair01_2) (fun _ => b.done2) ∧
    ¬ b.stage1.Realizes (fun _ : Unit => b.pair01_1) (fun _ => b.done1) := by
  rw [← SharedStage.together, ← SharedStage.together]
  constructor
  · intro bag
    cases bag
    · exact b.stage2.step_of_memberStep (xF := b.onceZero2)
        (xs := [pZero,pZeroAlias]) (site := onceSetSite)
        b.pair01_2_term b.onceZero2_term b.onceZero2_ty.symm
        (by decide) (by decide) b.step2_pair01 b.step2_pair01_target
    · exact b.stage2.step_of_memberStep (xF := b.bagTripleFocus2)
        (xs := [pZeroAlias,pOne,pZero]) (site := tripleBagSite)
        b.bagTriple2_term b.bagTripleFocus2_term b.bagTripleFocus2_ty.symm
        (by decide) (by decide) b.step2_bagTriple b.step2_bagTriple_target
  · exact fun both => b.no_pair_stage1 (both ())

#print axioms collection_table

end Bundle

/-! ## Computable, sound `S7ThreeStage.build` decoder on parsed files -/

def eqOnlySymbolMap (eqMap : String → String) : LanguageDefSymbolMap :=
  { LanguageDefSymbolMap.id with equation := eqMap }

private theorem mapTypeExpr_eqOnly (f : String → String) (u : TypeExpr) :
    mapTypeExpr (eqOnlySymbolMap f) u = u := by
  induction u with
  | base _ => rfl
  | arrow a b iha ihb => simp [mapTypeExpr, iha, ihb]
  | multiBinder a iha => simp [mapTypeExpr, iha]
  | collection k a iha => simp [mapTypeExpr, iha]

private theorem mapPattern_eqOnly (f : String → String) (p : Pattern) :
    mapPattern (eqOnlySymbolMap f) p = p := by
  have hMap : ∀ p : Pattern, mapPattern (eqOnlySymbolMap f) p = mapPattern .id p := by
    intro q
    induction q using Pattern.inductionOn with
    | hbvar _ => rfl
    | hfvar _ => rfl
    | happly c args ih =>
      simp only [mapPattern, LanguageDef.mapPatternList_eq_map, eqOnlySymbolMap,
        LanguageDefSymbolMap.id, Pattern.apply.injEq, true_and]
      exact List.map_congr_left ih
    | hlambda _ body ih => simp [mapPattern, ih]
    | hmultiLambda _ _ body ih => simp [mapPattern, ih]
    | hsubst body repl ihb ihr => simp [mapPattern, ihb, ihr]
    | hcollection k elems rest ih =>
      simp only [mapPattern, LanguageDef.mapPatternList_eq_map, Pattern.collection.injEq,
        true_and, and_true]
      exact List.map_congr_left ih
  exact (hMap p).trans (mapPattern_id p)

private theorem mapTypeDecl_eqOnly (f : String → String) (t : TypeDecl) :
    mapTypeDecl (eqOnlySymbolMap f) t = t := by
  cases t; rfl

private theorem mapGrammarRule_eqOnly (f : String → String) (g : GrammarRule) :
    mapGrammarRule (eqOnlySymbolMap f) g = g := by
  cases g with
  | mk label cat params syn evalPol alg collRep =>
    have hP : params.map (mapTermParam (eqOnlySymbolMap f)) = params :=
      (List.map_congr_left fun p _ => by
        cases p <;> simp [mapTermParam, mapTypeExpr_eqOnly]).trans (List.map_id params)
    have hA : alg.map (LanguageDef.StructuralMorphism.mapCollectionAlgebra (eqOnlySymbolMap f).constructor) = alg := by
      cases alg with
      | none => rfl
      | some a =>
        cases a with
        | mk fl u =>
          cases u <;> rfl
    unfold mapGrammarRule
    dsimp only
    rw [hP, hA]
    rfl

private theorem mapRewriteRule_eqOnly (f : String → String) (r : RewriteRule) :
    mapRewriteRule (eqOnlySymbolMap f) r = r := by
  have hLPat : ∀ xs : List Pattern, xs.map (mapPattern (eqOnlySymbolMap f)) = xs := fun xs =>
    (List.map_congr_left fun p _ => mapPattern_eqOnly f p).trans (List.map_id xs)
  have hLTy : ∀ ts : List TypeExpr, ts.map (mapTypeExpr (eqOnlySymbolMap f)) = ts := fun ts =>
    (List.map_congr_left fun u _ => mapTypeExpr_eqOnly f u).trans (List.map_id ts)
  have hPrem : ∀ p : Premise, mapPremise (eqOnlySymbolMap f) p = p := by
    intro p
    induction p with
    | freshness c => cases c; simp [mapPremise, mapPattern_eqOnly]
    | congruence s t => simp [mapPremise, mapPattern_eqOnly]
    | scopedStep s =>
      cases s
      simp only [mapPremise, mapPattern_eqOnly, hLTy, mapTypeExpr_eqOnly]
    | relationQuery rel args =>
      unfold mapPremise
      rw [hLPat args]
      rfl
    | forAll c x body ih => simp [mapPremise, ih]
  cases r with
  | mk nm ctx prems left right bnd =>
    have hCtx : ctx.map (fun p => (p.1, mapTypeExpr (eqOnlySymbolMap f) p.2)) = ctx :=
      (List.map_congr_left fun p _ => by rcases p with ⟨x, u⟩; simp [mapTypeExpr_eqOnly]).trans (List.map_id ctx)
    have hPrems : prems.map (mapPremise (eqOnlySymbolMap f)) = prems :=
      (List.map_congr_left fun p _ => hPrem p).trans (List.map_id prems)
    have hBnd : bnd.map (mapRuleBindingSpec (eqOnlySymbolMap f)) = bnd := by
      cases bnd with
      | none => rfl
      | some spec =>
        cases spec
        simp only [Option.map_some, Option.some.injEq, mapRuleBindingSpec]
        congr 1
        · exact (List.map_congr_left fun d _ => by rcases d with ⟨n, ts⟩; simp [hLTy]).trans (List.map_id _)
        · exact (List.map_congr_left fun o _ => by cases o; simp [mapMetavariableOccurrence, hLPat]).trans (List.map_id _)
    unfold mapRewriteRule LanguageDef.mapTypeContext
    dsimp only
    rw [hCtx, hPrems, mapPattern_eqOnly, mapPattern_eqOnly, hBnd]
    rfl

private theorem formation_eqOnly (f : String → String) (fm : TypedOccurrences.Formation) :
    FormationImages.formation (eqOnlySymbolMap f) fm = fm := by
  have hTypes : ∀ ts : List TypeExpr, FormationImages.types (eqOnlySymbolMap f) ts = ts := fun ts =>
    (List.map_congr_left fun u _ => mapTypeExpr_eqOnly f u).trans (List.map_id ts)
  cases fm with
  | mk inp out locs prems =>
    simp only [FormationImages.formation, mapTypeExpr_eqOnly]
    congr 1
    · unfold FormationImages.locals
      refine (List.map_congr_left fun x _ => ?_).trans (List.map_id locs)
      rcases x with ⟨nm, ts, ty⟩
      simp only [hTypes, mapTypeExpr_eqOnly, id_eq]
    · have hDem : ∀ d : TypedOccurrences.Demand,
          FormationImages.demand (eqOnlySymbolMap f) d = d := by
        intro d
        induction d with
        | fresh => rfl
        | relation ts => simp only [FormationImages.demand, hTypes]
        | call Γ a b => simp only [FormationImages.demand, hTypes, mapTypeExpr_eqOnly]
        | each Γ a d ih => simp only [FormationImages.demand, hTypes, mapTypeExpr_eqOnly, ih]
      exact (List.map_congr_left fun d _ => hDem d).trans (List.map_id prems)

private theorem alias_compiled_eq {e1 e2 : Equation}
    (h1 : e1.premises = [] ∧ e1.bindings = some ⟨[], []⟩ ∧ e1.left = .apply "NatAlias" [] ∧ e1.right = .apply "Nat" [])
    (h2 : e2.premises = [] ∧ e2.bindings = some ⟨[], []⟩ ∧ e2.left = .apply "NatAlias" [] ∧ e2.right = .apply "Nat" []) :
    EquationFirings.declareWith .schematic e1 = EquationFirings.declareWith .schematic e2 := by
  unfold EquationFirings.declareWith EquationFirings.orient
  rcases h1 with ⟨hp1, hb1, hl1, hr1⟩
  rcases h2 with ⟨hp2, hb2, hl2, hr2⟩
  have hRaw1 : LanguageDef.EquationSemantics.readsRaw e1 = true := by
    simp [LanguageDef.EquationSemantics.readsRaw, LanguageDef.EquationSemantics.nullary, hb1, hl1, hr1]; decide
  have hRaw2 : LanguageDef.EquationSemantics.readsRaw e2 = true := by
    simp [LanguageDef.EquationSemantics.readsRaw, LanguageDef.EquationSemantics.nullary, hb2, hl2, hr2]; decide
  simp [hRaw1, hRaw2, ReferenceStep.EquationClosure.usable,
    ScopedEquationExecution.orientedRule, EquationFirings.ordinary,
    ScopedPremiseCorrespondence.RequestInputs.tests,
    hp1, hb1, hl1, hr1, hp2, hb2, hl2, hr2]

private theorem alias_compiled_empty_tests {e : Equation}
    (h : e.premises = [] ∧ e.bindings = some ⟨[], []⟩ ∧ e.left = .apply "NatAlias" [] ∧ e.right = .apply "Nat" [])
    (side : ScopedEquationExecution.Orientation) :
    match (EquationFirings.declareWith .schematic e).atSide side with
    | .disabled => True
    | .rule _ code => code.tests = []
    | .scoped _ _ _ tests _ => tests = [] := by
  rcases h with ⟨hp, hb, hl, hr⟩
  have hRaw : LanguageDef.EquationSemantics.readsRaw e = true := by
    simp [LanguageDef.EquationSemantics.readsRaw, LanguageDef.EquationSemantics.nullary, hb, hl, hr]; decide
  rw [EquationFirings.atSide_declareWith]
  unfold EquationFirings.orient
  cases side <;>
    simp [hRaw, ReferenceStep.EquationClosure.usable,
      ScopedEquationExecution.orientedRule, EquationFirings.ordinary,
      ScopedPremiseCorrespondence.RequestInputs.tests, hp, hb, hl, hr]

def checkAliasEq (e : Equation) : Bool :=
  e.premises.isEmpty && (e.bindings == some ⟨[], []⟩) &&
  e.left == .apply "NatAlias" [] && e.right == .apply "Nat" []

private theorem checkAliasEq_spec {e : Equation} (h : checkAliasEq e = true) :
    e.premises = [] ∧ e.bindings = some ⟨[], []⟩ ∧
    e.left = .apply "NatAlias" [] ∧ e.right = .apply "Nat" [] := by
  unfold checkAliasEq at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

def checkProp (P : Prop) [Decidable P] (msg : String) : Decode (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error msg

def checkStructUnchanged (l : LanguageDef.Source) (r : RewriteRule) :
    Decode (PLift (CollectionViews.apply (l := l) ⟨r, [], []⟩
      ((CollectionViews.fields ⟨r, [], []⟩).map fun _ => none) = .ok ⟨r, [], []⟩)) :=
  match CollectionViews.apply (l := l) ⟨r, [], []⟩
      ((CollectionViews.fields ⟨r, [], []⟩).map fun _ => none) with
  | .error msg => .error msg
  | .ok res =>
    if hEq : res.rule = r ∧ res.uses = [] ∧ res.remainders = [] then
      .ok ⟨by
        congr 1
        cases res
        rcases hEq with ⟨rfl, rfl, rfl⟩
        rfl⟩
    else .error "structural apply changed rule"

def checkFormed (L : DependentJudgments.Language) (fuel : Nat) (msg : String) :
    Decode (PLift (DependentJudgments.Formed L)) :=
  match h : DependentJudgments.propose L.entry fuel L.declarations with
  | none => .error msg
  | some _ => .ok ⟨DependentJudgments.accepted h⟩

def zeroAssignment {k : Nat} (h : k = 0) : DependentJudgments.Assignment k 0 :=
  fun i => Fin.elim0 (h ▸ i)

def checkZeroAliasCtor (e : DependentJudgments.Entry) (msg : String) :
    Decode { zi : DependentJudgments.ConstructorNames.Interpretation //
      DependentJudgments.constructor e "ZeroAlias" = some zi ∧
      zi.before.arity = 0 ∧
      ∀ h0 : zi.before.arity = 0,
        DependentJudgments.ConstructorNames.apply zi (zeroAssignment h0) =
          .const (Lean.Name.mkSimple "ZeroAlias") } :=
  match DependentJudgments.constructor e "ZeroAlias" with
  | none => .error msg
  | some zi =>
    if h0 : zi.before.arity = 0 then
      if h1 : DependentJudgments.ConstructorNames.apply zi (zeroAssignment h0) =
          .const (Lean.Name.mkSimple "ZeroAlias") then
        .ok ⟨zi, rfl, h0, fun _ => h1⟩
      else .error msg
    else .error msg

def stageAllowance (e : DependentJudgments.Entry) : Nat :=
  1 + 16 * e.registration.profiles.length

/-- Computable verifier for `visit_unique_at_ordinal` when `extra` is forced by one of our 3 shapes. -/
def verifyUniqueVisit (lit : LanguageDef.Source) {l : LanguageDef.Source} (R : TypedOccurrenceReader.Reading l)
    (i : Fin l.rewrites.length)
    (choices0 : List (CollectionViews.Choice lit))
    (extra0 : TypedSourceContexts.Context)
    (hForced : ∀ {r : RewriteRule} {extra : TypedSourceContexts.Context}
      {ts : ResolvedCollections.SortsAt R} {raw : R.code},
      ResolvedCollections.resolve lit l (l.rewrites.get i) choices0 = .ok r →
      ResolvedCollections.form R r extra ts = .ok raw → extra = extra0) :
    Decode { v0 : ResolvedCollections.Visit lit R // v0.offer.position = i ∧ ∀ v, v.offer.position = i → v = v0 } := do
  let ⟨hChoices⟩ ← checkProp (CollectionViews.choices lit (ResolvedCollections.body (l.rewrites.get i)) = [choices0])
    "expected singleton collection choices"
  match hRes : ResolvedCollections.resolve lit l (l.rewrites.get i) choices0 with
  | .error msg => throw msg
  | .ok r =>
    match hWr : TypedOccurrenceReader.written r with
    | .error msg => throw msg
    | .ok p =>
      match hCon : FormationChoices.constraints R r p.val (ResolvedCollections.structural l p.val extra0) with
      | .error msg => throw msg
      | .ok q =>
        match hAss : DeterminedReadings.assignments q with
        | some [ts0] =>
          match hForm : ResolvedCollections.form R r extra0 ts0 with
          | .error msg => throw msg
          | .ok raw =>
            match hProj : ResolvedCollections.project R raw extra0 with
            | .error msg => throw msg
            | .ok t =>
              if hSame : t = raw.source then
                match hAcc : ResolvedCollections.accept lit R ⟨i, ⟨extra0, choices0⟩, ts0, none⟩ with
                | none => throw "canonical offer rejected"
                | some v0 =>
                  have hV0Offer : v0.offer = ⟨i, ⟨extra0, choices0⟩, ts0, none⟩ :=
                    (ResolvedCollections.accept_iff lit R _ v0).mp hAcc
                  have hV0Pos : v0.offer.position = i := by rw [hV0Offer]
                  return ⟨v0, hV0Pos, visit_unique_at_ordinal i choices0 extra0 ts0 none v0 hV0Offer hChoices hForced
                    (fun hRes' hWr' hCon' => by
                      cases Except.ok.inj (hRes'.symm.trans hRes)
                      cases Except.ok.inj (hWr'.symm.trans hWr)
                      cases Except.ok.inj (hCon'.symm.trans hCon)
                      exact hAss)
                    (fun hRes' hForm' hProj' => by
                      cases Except.ok.inj (hRes'.symm.trans hRes)
                      cases Except.ok.inj (hForm'.symm.trans hForm)
                      cases Except.ok.inj (hProj'.symm.trans hProj)
                      exact .inl ⟨hSame, rfl⟩)⟩
              else
                match hWr2 : TypedOccurrenceReader.written t with
                | .error msg => throw msg
                | .ok p2 =>
                  match hCon2 : FormationChoices.constraints R t p2.val (ResolvedCollections.structural l p2.val []) with
                  | .error msg => throw msg
                  | .ok q2 =>
                    match hAss2 : DeterminedReadings.assignments q2 with
                    | some [ts1] =>
                      match hAcc : ResolvedCollections.accept lit R ⟨i, ⟨extra0, choices0⟩, ts0, some ts1⟩ with
                      | none => throw "canonical projected offer rejected"
                      | some v0 =>
                        have hV0Offer : v0.offer = ⟨i, ⟨extra0, choices0⟩, ts0, some ts1⟩ :=
                          (ResolvedCollections.accept_iff lit R _ v0).mp hAcc
                        have hV0Pos : v0.offer.position = i := by rw [hV0Offer]
                        return ⟨v0, hV0Pos, visit_unique_at_ordinal i choices0 extra0 ts0 (some ts1) v0 hV0Offer hChoices hForced
                          (fun hRes' hWr' hCon' => by
                            cases Except.ok.inj (hRes'.symm.trans hRes)
                            cases Except.ok.inj (hWr'.symm.trans hWr)
                            cases Except.ok.inj (hCon'.symm.trans hCon)
                            exact hAss)
                          (fun hRes' hForm' hProj' => by
                            cases Except.ok.inj (hRes'.symm.trans hRes)
                            cases Except.ok.inj (hForm'.symm.trans hForm)
                            cases Except.ok.inj (hProj'.symm.trans hProj)
                            exact .inr ⟨hSame, ts1, rfl, fun hWr2' hCon2' => by
                              cases Except.ok.inj (hWr2'.symm.trans hWr2)
                              cases Except.ok.inj (hCon2'.symm.trans hCon2)
                              exact hAss2⟩)⟩
                    | _ => throw "second sort assignment not uniquely determined"
        | _ => throw "sort assignments not uniquely determined"

def verifyUnaryExtra (lit : LanguageDef.Source) {l : LanguageDef.Source} (R : TypedOccurrenceReader.Reading l)
    (i : Fin l.rewrites.length) (choices0 : List (CollectionViews.Choice lit))
    (op x : String) (tX : TypeExpr) :
    Decode (PLift (∀ {r : RewriteRule} {extra : TypedSourceContexts.Context}
      {ts : ResolvedCollections.SortsAt R} {raw : R.code},
      ResolvedCollections.resolve lit l (l.rewrites.get i) choices0 = .ok r →
      ResolvedCollections.form R r extra ts = .ok raw → extra = [(x, tX)])) := do
  match hRes : ResolvedCollections.resolve lit l (l.rewrites.get i) choices0 with
  | .error msg => throw msg
  | .ok r =>
    let ⟨hNoCtx⟩ ← checkProp (r.typeContext = []) "nonempty typeContext"
    let ⟨hNoBind⟩ ← checkProp (r.bindings = none) "nonempty bindings"
    let ⟨hLeft⟩ ← checkProp (r.left = .apply op [.fvar x]) "unexpected unary LHS"
    let ⟨hNotEv⟩ ← checkProp (op ≠ Pattern.evalHead) "eval head"
    let ⟨hMiss⟩ ← checkProp (TypedSourceContexts.missing (FormationChoices.schema r) = [x]) "unexpected missing names"
    let ⟨hStruct⟩ ← checkStructUnchanged l r
    match hOrdX : ParametricImports.ordinarySort (ParametricDecode.heads R.source.families) tX with
    | .error msg => throw msg
    | .ok sX =>
      let ⟨hFields⟩ ← checkProp (monoConstructorFields R.source.signature op = some [sX])
        "unexpected unary constructor fields"
      return ⟨fun hRes' hForm => by
        cases Except.ok.inj (hRes'.symm.trans hRes)
        exact extra_forced_unary_fvar hNoCtx hNoBind hLeft hNotEv hMiss hStruct hFields hOrdX hForm⟩

def verifyBinarySpliceNilExtra (lit : LanguageDef.Source) {l : LanguageDef.Source} (R : TypedOccurrenceReader.Reading l)
    (i : Fin l.rewrites.length) (choices0 : List (CollectionViews.Choice lit))
    (op x z : String) (k : CollType) (tX tElem : TypeExpr) :
    Decode (PLift (∀ {r : RewriteRule} {extra : TypedSourceContexts.Context}
      {ts : ResolvedCollections.SortsAt R} {raw : R.code},
      ResolvedCollections.resolve lit l (l.rewrites.get i) choices0 = .ok r →
      ResolvedCollections.form R r extra ts = .ok raw → extra = [(x, tX), (z, .collection k tElem)])) := do
  match hRes : ResolvedCollections.resolve lit l (l.rewrites.get i) choices0 with
  | .error msg => throw msg
  | .ok r =>
    let ⟨hNoCtx⟩ ← checkProp (r.typeContext = []) "nonempty typeContext"
    let ⟨hNoBind⟩ ← checkProp (r.bindings = none) "nonempty bindings"
    let ⟨hLeft⟩ ← checkProp (r.left = .apply op [.fvar x, .collection k [] (some z)]) "unexpected binary splice-nil LHS"
    let ⟨hNotEv⟩ ← checkProp (op ≠ Pattern.evalHead) "eval head"
    let ⟨hNeXZ⟩ ← checkProp (x ≠ z) "colliding vars"
    let ⟨hMiss⟩ ← checkProp (TypedSourceContexts.missing (FormationChoices.schema r) = [x, z]) "unexpected missing names"
    let ⟨hStruct⟩ ← checkStructUnchanged l r
    let ⟨hRightUses⟩ ← checkProp (ParametricSource.uses [] r.right = []) "RHS has eval uses"
    match hPrems0 : r.premises.mapM (ParametricImports.ordinaryCondition (ParametricDecode.heads R.source.families)) with
    | .error msg => throw msg
    | .ok hs0 =>
      let ⟨hPremsUses0⟩ ← checkProp (ParametricSource.premisesUses [] hs0 = []) "premises have eval uses"
      match hOrdX : ParametricImports.ordinarySort (ParametricDecode.heads R.source.families) tX,
            hOrdE : ParametricImports.ordinarySort (ParametricDecode.heads R.source.families) tElem with
      | .ok sX, .ok sElem =>
        let ⟨hOrdZ⟩ ← checkProp
          (ParametricImports.ordinarySort (ParametricDecode.heads R.source.families) (.collection k tElem) =
            .ok (Ty.collection k sElem))
          "unexpected collection sort"
        let ⟨hFields⟩ ← checkProp (monoConstructorFields R.source.signature op = some [sX, Ty.collection k sElem])
          "unexpected binary constructor fields"
        return ⟨fun hRes' hForm => by
          cases Except.ok.inj (hRes'.symm.trans hRes)
          exact extra_forced_binary_splice_nil hNoCtx hNoBind hLeft hNotEv hNeXZ hMiss hStruct hFields hOrdX hOrdZ
            hRightUses (fun hs' hM => by cases Except.ok.inj (hM.symm.trans hPrems0); exact hPremsUses0) hForm⟩
      | _, _ => throw "ordinarySort failed"

def verifyBinarySpliceOneExtra (lit : LanguageDef.Source) {l : LanguageDef.Source} (R : TypedOccurrenceReader.Reading l)
    (i : Fin l.rewrites.length) (choices0 : List (CollectionViews.Choice lit))
    (op x y z : String) (k : CollType) (tX tElem : TypeExpr) :
    Decode (PLift (∀ {r : RewriteRule} {extra : TypedSourceContexts.Context}
      {ts : ResolvedCollections.SortsAt R} {raw : R.code},
      ResolvedCollections.resolve lit l (l.rewrites.get i) choices0 = .ok r →
      ResolvedCollections.form R r extra ts = .ok raw →
      extra = [(x, tX), (y, tElem), (z, .collection k tElem)])) := do
  match hRes : ResolvedCollections.resolve lit l (l.rewrites.get i) choices0 with
  | .error msg => throw msg
  | .ok r =>
    let ⟨hNoCtx⟩ ← checkProp (r.typeContext = []) "nonempty typeContext"
    let ⟨hNoBind⟩ ← checkProp (r.bindings = none) "nonempty bindings"
    let ⟨hLeft⟩ ← checkProp (r.left = .apply op [.fvar x, .collection k [.fvar y] (some z)]) "unexpected binary splice-one LHS"
    let ⟨hNotEv⟩ ← checkProp (op ≠ Pattern.evalHead) "eval head"
    let ⟨hNeXY⟩ ← checkProp (x ≠ y) "colliding vars xy"
    let ⟨hNeXZ⟩ ← checkProp (x ≠ z) "colliding vars xz"
    let ⟨hNeYZ⟩ ← checkProp (y ≠ z) "colliding vars yz"
    let ⟨hMiss⟩ ← checkProp (TypedSourceContexts.missing (FormationChoices.schema r) = [x, y, z]) "unexpected missing names"
    let ⟨hStruct⟩ ← checkStructUnchanged l r
    let ⟨hRightUses⟩ ← checkProp (ParametricSource.uses [] r.right = []) "RHS has eval uses"
    match hPrems0 : r.premises.mapM (ParametricImports.ordinaryCondition (ParametricDecode.heads R.source.families)) with
    | .error msg => throw msg
    | .ok hs0 =>
      let ⟨hPremsUses0⟩ ← checkProp (ParametricSource.premisesUses [] hs0 = []) "premises have eval uses"
      match hOrdX : ParametricImports.ordinarySort (ParametricDecode.heads R.source.families) tX,
            hOrdE : ParametricImports.ordinarySort (ParametricDecode.heads R.source.families) tElem with
      | .ok sX, .ok sElem =>
        let ⟨hOrdZ⟩ ← checkProp
          (ParametricImports.ordinarySort (ParametricDecode.heads R.source.families) (.collection k tElem) =
            .ok (Ty.collection k sElem))
          "unexpected collection sort"
        let ⟨hFields⟩ ← checkProp (monoConstructorFields R.source.signature op = some [sX, Ty.collection k sElem])
          "unexpected binary constructor fields"
        return ⟨fun hRes' hForm => by
          cases Except.ok.inj (hRes'.symm.trans hRes)
          exact extra_forced_binary_splice_one hNoCtx hNoBind hLeft hNotEv hNeXY hNeXZ hNeYZ hMiss hStruct hFields hOrdX hOrdE hOrdZ
            hRightUses (fun hs' hM => by cases Except.ok.inj (hM.symm.trans hPrems0); exact hPremsUses0) hForm⟩
      | _, _ => throw "ordinarySort failed"

def findWithProof {α : Type} (xs : List α) (p : α → Bool) (msg : String) :
    Decode { a : α // p a = true } :=
  match h : xs.find? p with
  | none => throw msg
  | some a => pure ⟨a, List.find?_some h⟩

def mkState (A : SharedStage 0) (ty : DependentJudgments.Term 0)
    (p : Pattern) (u : TypeExpr) (fuel : Nat) : Decode { st : A.State // st.term = p ∧ st.ty = ty } := do
  let ⟨hSh⟩ ← checkProp (DependentJudgments.Objects.shape A.reading.language.entry ty = some u) "unexpected state shape"
  let give := DependentJudgments.propose A.reading.language.entry fuel
  match DependentJudgments.Objects.admitWith A.reading.language.entry A.context p ty give with
  | none => throw "state not admissible"
  | some frm =>
    return ⟨⟨ty, p, (DependentJudgments.Objects.formed_iff ..).mp ⟨frm⟩, u, hSh⟩, rfl, rfl⟩

def chosenRule (L : DependentJudgments.Language) (fuel : Nat) (name : String) :
    Decode (DependentJudgments.Ticket L) := do
  let [t] := DependentJudgments.named L fuel name .nil [] []
    | throw s!"no unique checked application of {name}"
  return t

def leafRecord (L : DependentJudgments.Language) (t : DependentJudgments.Ticket L) :
    DependentJudgments.Record L :=
  [.enter t, .test, .yield ()]

/-- Stage 0/1/2 parsed objects and unique canonical visits before building `hom01` and `hom12`. -/
structure StageVisits (f0 f1 f2 : ModuleGrammar.Files Atom) where
  S0 : SharedStage 0
  S1 : SharedStage 0
  S2 : SharedStage 0
  files0 : S0.files = f0
  files1 : S1.files = f1
  files2 : S2.files = f2
  ctx0_nil : S0.context = .nil
  ctx1_nil : S1.context = .nil
  ctx2_nil : S2.context = .nil
  assump0_nil : S0.assumptions = []
  assump1_nil : S1.assumptions = []
  assump2_nil : S2.assumptions = []
  env0_empty : S0.env = .empty
  env1_empty : S1.env = .empty
  env2_empty : S2.env = .empty
  dom0 : ∀ {m}, S0.domain (m := m) = DependentJudgments.Objects.ordinary S0.reading.language.entry
  dom1 : ∀ {m}, S1.domain (m := m) = DependentJudgments.Objects.ordinary S1.reading.language.entry
  dom2 : ∀ {m}, S2.domain (m := m) = DependentJudgments.Objects.ordinary S2.reading.language.entry
  fuel0 : Nat
  fuel1 : Nat
  fuel2 : Nat
  formed0 : DependentJudgments.Formed S0.reading.language
  formed1 : DependentJudgments.Formed S1.reading.language
  ctx0 : DependentJudgments.Receipts S0.caller.requirements
  ctx1 : DependentJudgments.Receipts S1.caller.requirements
  ctx2 : DependentJudgments.Receipts S2.caller.requirements
  rw0Len : S0.program.signature.rewrites.length = 3
  rw1Len : S1.program.signature.rewrites.length = 4
  rw2Len : S2.program.signature.rewrites.length = 4
  v0_0 : S0.program.Visit
  v0_1 : S0.program.Visit
  v0_2 : S0.program.Visit
  p0_0 : v0_0.offer.position.val = 0
  p0_1 : v0_1.offer.position.val = 1
  p0_2 : v0_2.offer.position.val = 2
  u0_0 : ∀ v : S0.program.Visit, v.offer.position.val = 0 → v = v0_0
  u0_1 : ∀ v : S0.program.Visit, v.offer.position.val = 1 → v = v0_1
  u0_2 : ∀ v : S0.program.Visit, v.offer.position.val = 2 → v = v0_2
  v1_0 : S1.program.Visit
  v1_1 : S1.program.Visit
  v1_2 : S1.program.Visit
  v1_3 : S1.program.Visit
  p1_0 : v1_0.offer.position.val = 0
  p1_1 : v1_1.offer.position.val = 1
  p1_2 : v1_2.offer.position.val = 2
  p1_3 : v1_3.offer.position.val = 3
  u1_0 : ∀ v : S1.program.Visit, v.offer.position.val = 0 → v = v1_0
  u1_1 : ∀ v : S1.program.Visit, v.offer.position.val = 1 → v = v1_1
  u1_2 : ∀ v : S1.program.Visit, v.offer.position.val = 2 → v = v1_2
  u1_3 : ∀ v : S1.program.Visit, v.offer.position.val = 3 → v = v1_3
  v2_0 : S2.program.Visit
  v2_1 : S2.program.Visit
  v2_2 : S2.program.Visit
  v2_3 : S2.program.Visit
  p2_0 : v2_0.offer.position.val = 0
  p2_1 : v2_1.offer.position.val = 1
  p2_2 : v2_2.offer.position.val = 2
  p2_3 : v2_3.offer.position.val = 3

structure ThreeRuleStage (f : ModuleGrammar.Files Atom) where
  S : SharedStage 0
  files_eq : S.files = f
  ctx_nil : S.context = .nil
  assump_nil : S.assumptions = []
  env_empty : S.env = .empty
  dom_eq : ∀ {m}, S.domain (m := m) = DependentJudgments.Objects.ordinary S.reading.language.entry
  fuel : Nat
  ctx : DependentJudgments.Receipts S.caller.requirements
  rwLen : S.program.signature.rewrites.length = 3
  v0 : S.program.Visit
  v1 : S.program.Visit
  v2 : S.program.Visit
  p0 : v0.offer.position.val = 0
  p1 : v1.offer.position.val = 1
  p2 : v2.offer.position.val = 2
  u0 : ∀ v : S.program.Visit, v.offer.position.val = 0 → v = v0
  u1 : ∀ v : S.program.Visit, v.offer.position.val = 1 → v = v1
  u2 : ∀ v : S.program.Visit, v.offer.position.val = 2 → v = v2

structure FourRuleStage (f : ModuleGrammar.Files Atom) where
  S : SharedStage 0
  files_eq : S.files = f
  ctx_nil : S.context = .nil
  assump_nil : S.assumptions = []
  env_empty : S.env = .empty
  dom_eq : ∀ {m}, S.domain (m := m) = DependentJudgments.Objects.ordinary S.reading.language.entry
  fuel : Nat
  ctx : DependentJudgments.Receipts S.caller.requirements
  rwLen : S.program.signature.rewrites.length = 4
  v0 : S.program.Visit
  v1 : S.program.Visit
  v2 : S.program.Visit
  v3 : S.program.Visit
  p0 : v0.offer.position.val = 0
  p1 : v1.offer.position.val = 1
  p2 : v2.offer.position.val = 2
  p3 : v3.offer.position.val = 3
  u0 : ∀ v : S.program.Visit, v.offer.position.val = 0 → v = v0
  u1 : ∀ v : S.program.Visit, v.offer.position.val = 1 → v = v1
  u2 : ∀ v : S.program.Visit, v.offer.position.val = 2 → v = v2
  u3 : ∀ v : S.program.Visit, v.offer.position.val = 3 → v = v3

def verifyUnaryVisit (lit : LanguageDef.Source) {l : LanguageDef.Source} (R : TypedOccurrenceReader.Reading l)
    (i : Fin l.rewrites.length) (op x : String) (tX : TypeExpr) :
    Decode { v0 : ResolvedCollections.Visit lit R // v0.offer.position = i ∧ ∀ v, v.offer.position = i → v = v0 } := do
  let [choices0] := CollectionViews.choices lit (ResolvedCollections.body (l.rewrites.get i))
    | throw "expected singleton collection choices"
  let ⟨hEx⟩ ← verifyUnaryExtra lit R i choices0 op x tX
  verifyUniqueVisit lit R i choices0 [(x, tX)] hEx

def verifyBinarySpliceNilVisit (lit : LanguageDef.Source) {l : LanguageDef.Source} (R : TypedOccurrenceReader.Reading l)
    (i : Fin l.rewrites.length) (op x z : String) (k : CollType) (tX tElem : TypeExpr) :
    Decode { v0 : ResolvedCollections.Visit lit R // v0.offer.position = i ∧ ∀ v, v.offer.position = i → v = v0 } := do
  let [choices0] := CollectionViews.choices lit (ResolvedCollections.body (l.rewrites.get i))
    | throw "expected singleton collection choices"
  let ⟨hEx⟩ ← verifyBinarySpliceNilExtra lit R i choices0 op x z k tX tElem
  verifyUniqueVisit lit R i choices0 [(x, tX), (z, .collection k tElem)] hEx

def verifyBinarySpliceOneVisit (lit : LanguageDef.Source) {l : LanguageDef.Source} (R : TypedOccurrenceReader.Reading l)
    (i : Fin l.rewrites.length) (op x y z : String) (k : CollType) (tX tElem : TypeExpr) :
    Decode { v0 : ResolvedCollections.Visit lit R // v0.offer.position = i ∧ ∀ v, v.offer.position = i → v = v0 } := do
  let [choices0] := CollectionViews.choices lit (ResolvedCollections.body (l.rewrites.get i))
    | throw "expected singleton collection choices"
  let ⟨hEx⟩ ← verifyBinarySpliceOneExtra lit R i choices0 op x y z k tX tElem
  verifyUniqueVisit lit R i choices0 [(x, tX), (y, tElem), (z, .collection k tElem)] hEx

def buildThreeRuleStage (f : ModuleGrammar.Files Atom) : Decode (ThreeRuleStage f) := do
  let r ← SharedJudgments.read f
  let p ← r.objects
  let l := r.language
  let fuel := stageAllowance l.entry
  let some ctx := DependentJudgments.propose l.entry fuel r.empty.requirements
    | throw "stage 0 empty scope unformed"
  let some supEmpty := r.submit r.empty ctx [] | throw "stage 0 submit failed"
  let S : SharedStage 0 := ⟨f, r, p, .nil, [], supEmpty.ready, [], rfl, .empty,
    DependentJudgments.Objects.ordinary l.entry⟩
  let ⟨hRwLen⟩ ← checkProp (p.signature.rewrites.length = 3) "stage 0 rewrites length ≠ 3"
  let i0 : Fin p.signature.rewrites.length := ⟨0, Nat.lt_of_lt_of_eq (by decide) hRwLen.symm⟩
  let i1 : Fin p.signature.rewrites.length := ⟨1, Nat.lt_of_lt_of_eq (by decide) hRwLen.symm⟩
  let i2 : Fin p.signature.rewrites.length := ⟨2, Nat.lt_of_lt_of_eq (by decide) hRwLen.symm⟩
  let ⟨v0, hP0, hU0⟩ ← verifyBinarySpliceNilVisit r.entry.literals p.reading i0 "Check" "a" "xs" .hashBag (.base "U") (.base "El")
  let ⟨v1, hP1, hU1⟩ ← verifyBinarySpliceOneVisit r.entry.literals p.reading i1 "Check" "a" "x" "rest" .hashBag (.base "U") (.base "El")
  let ⟨v2, hP2, hU2⟩ ← verifyBinarySpliceNilVisit r.entry.literals p.reading i2 "CheckSet" "a" "xs" .hashSet (.base "U") (.base "El")
  return {
    S := S, files_eq := rfl, ctx_nil := rfl, assump_nil := rfl, env_empty := rfl, dom_eq := rfl
    fuel := fuel, ctx := ctx, rwLen := hRwLen
    v0 := v0, v1 := v1, v2 := v2
    p0 := congrArg Fin.val hP0, p1 := congrArg Fin.val hP1, p2 := congrArg Fin.val hP2
    u0 := fun v hv => hU0 v (Fin.ext hv)
    u1 := fun v hv => hU1 v (Fin.ext hv)
    u2 := fun v hv => hU2 v (Fin.ext hv) }

def buildFourRuleStage (f : ModuleGrammar.Files Atom) : Decode (FourRuleStage f) := do
  let r ← SharedJudgments.read f
  let p ← r.objects
  let l := r.language
  let fuel := stageAllowance l.entry
  let some ctx := DependentJudgments.propose l.entry fuel r.empty.requirements
    | throw "4-rule stage empty scope unformed"
  let some supEmpty := r.submit r.empty ctx [] | throw "4-rule stage submit failed"
  let S : SharedStage 0 := ⟨f, r, p, .nil, [], supEmpty.ready, [], rfl, .empty,
    DependentJudgments.Objects.ordinary l.entry⟩
  let ⟨hRwLen⟩ ← checkProp (p.signature.rewrites.length = 4) "4-rule stage rewrites length ≠ 4"
  let i0 : Fin p.signature.rewrites.length := ⟨0, Nat.lt_of_lt_of_eq (by decide) hRwLen.symm⟩
  let i1 : Fin p.signature.rewrites.length := ⟨1, Nat.lt_of_lt_of_eq (by decide) hRwLen.symm⟩
  let i2 : Fin p.signature.rewrites.length := ⟨2, Nat.lt_of_lt_of_eq (by decide) hRwLen.symm⟩
  let i3 : Fin p.signature.rewrites.length := ⟨3, Nat.lt_of_lt_of_eq (by decide) hRwLen.symm⟩
  let ⟨v0, hP0, hU0⟩ ← verifyUnaryVisit r.entry.literals p.reading i0 "Pin" "m" (.base "Mark")
  let ⟨v1, hP1, hU1⟩ ← verifyBinarySpliceNilVisit r.entry.literals p.reading i1 "Check" "a" "xs" .hashBag (.base "U") (.base "El")
  let ⟨v2, hP2, hU2⟩ ← verifyBinarySpliceOneVisit r.entry.literals p.reading i2 "Check" "a" "x" "rest" .hashBag (.base "U") (.base "El")
  let ⟨v3, hP3, hU3⟩ ← verifyBinarySpliceNilVisit r.entry.literals p.reading i3 "CheckSet" "a" "xs" .hashSet (.base "U") (.base "El")
  return {
    S := S, files_eq := rfl, ctx_nil := rfl, assump_nil := rfl, env_empty := rfl, dom_eq := rfl
    fuel := fuel, ctx := ctx, rwLen := hRwLen
    v0 := v0, v1 := v1, v2 := v2, v3 := v3
    p0 := congrArg Fin.val hP0, p1 := congrArg Fin.val hP1
    p2 := congrArg Fin.val hP2, p3 := congrArg Fin.val hP3
    u0 := fun v hv => hU0 v (Fin.ext hv)
    u1 := fun v hv => hU1 v (Fin.ext hv)
    u2 := fun v hv => hU2 v (Fin.ext hv)
    u3 := fun v hv => hU3 v (Fin.ext hv) }

def buildVisits (f0 f1 f2 : ModuleGrammar.Files Atom) : Decode (StageVisits f0 f1 f2) := do
  let s0 ← buildThreeRuleStage f0
  let s1 ← buildFourRuleStage f1
  let s2 ← buildFourRuleStage f2
  let ⟨hFormed0⟩ ← checkFormed s0.S.reading.language s0.fuel "stage 0 declarations unformed"
  let ⟨hFormed1⟩ ← checkFormed s1.S.reading.language s1.fuel "stage 1 declarations unformed"
  return {
    S0 := s0.S, S1 := s1.S, S2 := s2.S
    files0 := s0.files_eq, files1 := s1.files_eq, files2 := s2.files_eq
    ctx0_nil := s0.ctx_nil, ctx1_nil := s1.ctx_nil, ctx2_nil := s2.ctx_nil
    assump0_nil := s0.assump_nil, assump1_nil := s1.assump_nil, assump2_nil := s2.assump_nil
    env0_empty := s0.env_empty, env1_empty := s1.env_empty, env2_empty := s2.env_empty
    dom0 := s0.dom_eq, dom1 := s1.dom_eq, dom2 := s2.dom_eq
    fuel0 := s0.fuel, fuel1 := s1.fuel, fuel2 := s2.fuel
    formed0 := hFormed0, formed1 := hFormed1
    ctx0 := s0.ctx, ctx1 := s1.ctx, ctx2 := s2.ctx
    rw0Len := s0.rwLen, rw1Len := s1.rwLen, rw2Len := s2.rwLen
    v0_0 := s0.v0, v0_1 := s0.v1, v0_2 := s0.v2
    p0_0 := s0.p0, p0_1 := s0.p1, p0_2 := s0.p2
    u0_0 := s0.u0, u0_1 := s0.u1, u0_2 := s0.u2
    v1_0 := s1.v0, v1_1 := s1.v1, v1_2 := s1.v2, v1_3 := s1.v3
    p1_0 := s1.p0, p1_1 := s1.p1, p1_2 := s1.p2, p1_3 := s1.p3
    u1_0 := s1.u0, u1_1 := s1.u1, u1_2 := s1.u2, u1_3 := s1.u3
    v2_0 := s2.v0, v2_1 := s2.v1, v2_2 := s2.v2, v2_3 := s2.v3
    p2_0 := s2.p0, p2_1 := s2.p1, p2_2 := s2.p2, p2_3 := s2.p3 }

/-- The extension preserves the first equation. At the final stage it
may coexist with other equations, so uniqueness refers to its reading. -/
def firstAlias (A : SharedStage 0) :
    Decode {v : ResolvedEquations.Visit A.reading.entry.literals A.program.reading //
      checkAliasEq v.law = true ∧
      (A.program.signature.equations.length = 1 →
       A.program.signature.terms.all (fun g => g.algebra?.isNone) = true →
       AliasOnly A.reading.entry.literals A.program.signature A.program.reading)} := do
  let ⟨pos⟩ ← checkProp (0 < A.program.signature.equations.length) "missing alias equation"
  match h : DeterminedReadings.equations A.reading.entry.literals A.program.reading ⟨0, pos⟩ with
  | some [v] =>
    let ⟨ok⟩ ← checkProp (checkAliasEq v.law = true) "wrong alias equation"
    return ⟨v, ok, fun len alg => ⟨alg, fun i => by
      have hi : i = ⟨0, pos⟩ := Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.isLt len))
      subst i
      refine ⟨[v], h, fun w hw => ?_⟩
      cases List.mem_singleton.mp hw
      exact checkAliasEq_spec ok⟩⟩
  | _ => throw "expected a unique reading of the first equation"

/-- Both extensions insert a prefix at every affected table. A zero
shift retains the ordinals while allowing additional equations. -/
def aliasExtension (S0 S1 : SharedStage 0) (offset fuel : Nat)
    (renameEq : String → String)
    (formed : DependentJudgments.Formed S0.reading.language)
    (ctx0 : S0.context = .nil) (ctx1 : S1.context = .nil)
    (assump0 : S0.assumptions = []) (assump1 : S1.assumptions = [])
    (env0 : S0.env = .empty)
    (dom0 : ∀ {m}, S0.domain (m := m) = DependentJudgments.Objects.ordinary S0.reading.language.entry)
    (dom1 : ∀ {m}, S1.domain (m := m) = DependentJudgments.Objects.ordinary S1.reading.language.entry)
    (select : S0.program.Visit → S1.program.Visit)
    (align : ∀ v, SiteAligned (eqOnlySymbolMap renameEq) (· + offset)
      S0.program.sites S1.program.sites v (select v)) :
    Decode { h : S0 ⟶ S1 //
      h.index = (· + offset) ∧ h.symbols = eqOnlySymbolMap renameEq ∧
      AliasOnly S0.reading.entry.literals S0.program.signature S0.program.reading ∧
      (S1.program.signature.equations.length = 1 →
       S1.program.signature.terms.all (fun g => g.algebra?.isNone) = true →
       AliasOnly S1.reading.entry.literals S1.program.signature S1.program.reading) } := do
  let r0 := S0.reading; let r1 := S1.reading
  let p0 := S0.program; let p1 := S1.program
  let l0 := r0.language; let l1 := r1.language
  let ⟨hView⟩ ← checkProp (viewExtends l0.entry l1.entry = true) "viewExtends failed"
  let ⟨hShift⟩ ← checkProp (judgmentsShifted offset l0.judgments l1.judgments = true) "judgmentsShifted failed"
  let ⟨hInstr⟩ ← checkProp (l0.instructions.length + offset = l1.instructions.length) "instruction count"
  let ⟨hSz⟩ ← checkProp (∀ i : Fin l0.instructions.length,
      (l1.instructions.get ⟨i.val + offset, Nat.lt_of_lt_of_eq (Nat.add_lt_add_right i.isLt offset) hInstr⟩).size =
      (l0.instructions.get i).size) "instruction sizes"
  let dir : DependentJudgments.Direct l0 l1 :=
    { templates := shiftTemplates offset hShift
      image := fun i => ⟨⟨i.val + offset, Nat.lt_of_lt_of_eq (Nat.add_lt_add_right i.isLt offset) hInstr⟩,
        fun k => .var ⟨k.val, Nat.lt_of_lt_of_eq k.isLt (hSz i)⟩⟩ }
  let ⟨hDir⟩ ← checkProp (dir.check fuel = true) "Direct.check failed"
  have hReal : DependentJudgments.Realizes dir.templates := dir.checked formed hDir
  let ⟨shift⟩ ← checkProp (p1.signature.rewrites.drop offset = p0.signature.rewrites ∧
    offset ≤ p1.signature.rewrites.length) "rewrites do not align after the prefix"
  let ⟨hTyp⟩ ← checkProp (p0.signature.types.all (fun t => p1.signature.types.contains t) = true) "missing type"
  let ⟨hTrm⟩ ← checkProp (p0.signature.terms.all (fun t => p1.signature.terms.contains t) = true) "missing constructor"
  let ⟨hEq0Len⟩ ← checkProp (p0.signature.equations.length = 1) "expected just one source equation"
  let ⟨hNoAlg0⟩ ← checkProp (p0.signature.terms.all (fun g => g.algebra?.isNone) = true) "source has algebra"
  let ⟨_, _, only⟩ ← firstAlias S0
  let ⟨eq1, ok, next⟩ ← firstAlias S1
  have source := only hEq0Len hNoAlg0
  let sym : LanguageDefSymbolMap := eqOnlySymbolMap renameEq
  have hTerms : Terms sym p0.signature p1.signature := fun t ht => by
    rw [mapGrammarRule_eqOnly]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hTrm t ht)
  have hTermsId : Terms .id p0.signature p1.signature := fun t ht => by
    rw [mapGrammarRule_id]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hTrm t ht)
  let hom : S0 ⟶ S1 :=
    { symbols := sym
      index := (· + offset)
      select := select
      templates := shiftTemplates offset hShift
      realizes := hReal
      callerContext := by rw [ctx0, ctx1]; rfl
      callerAssumptions := by rw [assump0, assump1]; rfl
      reserved _ := rfl
      ambient := ⟨rfl, fun _ _ _ h => by
        rw [env0] at h; exact nomatch h⟩
      lookup := fun i r hi => by
        rw [mapRewriteRule_eqOnly]
        rw [← shift.1, List.getElem?_drop, Nat.add_comm] at hi
        exact hi
      types := fun t ht => by
        rw [mapTypeDecl_eqOnly]
        exact List.contains_iff_mem.mp (List.all_eq_true.mp hTyp t ht)
      terms := hTerms
      aligned := align
      readCallMap := fun rel args c hRead => by
        have hMapArgs : args.map (mapPattern sym) = args :=
          (List.map_congr_left fun p _ => mapPattern_eqOnly renameEq p).trans (List.map_id args)
        rw [hMapArgs]
        exact judgmentsShifted_readCall hView hShift rel args c hRead
      shapeMap := fun a u hSh => by
        rw [mapTypeExpr_eqOnly]
        change DependentJudgments.Objects.shape l1.entry (a.mapConst fun c => c) = some u
        rw [Tm.mapConst_id]
        exact viewExtends_shape hView a hSh
      domainMap := fun Δ u a hDom => by
        rw [dom0] at hDom
        rw [mapTypeExpr_eqOnly, dom1]
        change DependentJudgments.Objects.ordinary l1.entry (Δ.mapConst fun c => c) u = some (a.mapConst fun c => c)
        rw [Ctx.mapConst_id, Tm.mapConst_id]
        exact viewExtends_ordinary hView Δ u hDom
      readMap := fun Γ p a v fs hRead => by
        refine ⟨fs, ?_, valid_of_rulesRenaming_id hReal.toTyped.constants⟩
        rw [mapPattern_eqOnly]
        change DependentJudgments.Objects.read l1.entry (Γ.mapConst fun c => c) p (a.mapConst fun c => c) =
          some (v.mapConst fun c => c, fs)
        rw [Ctx.mapConst_id, Tm.mapConst_id, Tm.mapConst_id]
        exact viewExtends_read hView Γ p a v fs hRead
      supported := fun support _ => by
        apply (resolvedEquality_supported_iff hTerms).mpr
        intro x y hEq
        rw [mapPattern_eqOnly, mapPattern_eqOnly]
        refine resolvedEquality_of_determined_unconditional hTermsId (fun i => ?_) hEq
        obtain ⟨rows, det, laws⟩ := source.2 i
        exact ⟨rows, det, fun v hv =>
          ⟨eq1, alias_compiled_eq (checkAliasEq_spec ok) (laws v hv),
            alias_compiled_empty_tests (laws v hv)⟩⟩ }
  return ⟨hom, rfl, rfl, source, next⟩

def buildHom01 {f0 f1 f2 : ModuleGrammar.Files Atom} (sv : StageVisits f0 f1 f2) :
    Decode { h : sv.S0 ⟶ sv.S1 //
      h.index = Nat.succ ∧ h.symbols.rewrite = id ∧
      AliasOnly sv.S0.reading.entry.literals sv.S0.program.signature sv.S0.program.reading ∧
      AliasOnly sv.S1.reading.entry.literals sv.S1.program.signature sv.S1.program.reading } := do
  let ⟨hAl01⟩ ← checkProp
    ((sv.v0_0.result.formation = sv.v1_1.result.formation ∧ sv.v0_0.result.source = sv.v1_1.result.source) ∧
     (sv.v0_1.result.formation = sv.v1_2.result.formation ∧ sv.v0_1.result.source = sv.v1_2.result.source) ∧
     (sv.v0_2.result.formation = sv.v1_3.result.formation ∧ sv.v0_2.result.source = sv.v1_3.result.source))
    "visit alignment 01 failed"
  let ⟨len⟩ ← checkProp (sv.S1.program.signature.equations.length = 1) "extra stage 1 equation"
  let ⟨alg⟩ ← checkProp (sv.S1.program.signature.terms.all (fun g => g.algebra?.isNone) = true)
    "stage 1 has algebra"
  let rename := fun nm => if nm == "Alias@0" then "Alias@2" else nm
  let ⟨hom, idx, sym, only, next⟩ ← aliasExtension sv.S0 sv.S1 1 sv.fuel1 rename sv.formed0
    sv.ctx0_nil sv.ctx1_nil sv.assump0_nil sv.assump1_nil sv.env0_empty sv.dom0 sv.dom1
    (fun v =>
      match v.offer.position.val with
      | 0 => sv.v1_1
      | 1 => sv.v1_2
      | _ => sv.v1_3) (by
      intro v
      have hPosLt : v.offer.position.val < 3 := Nat.lt_of_lt_of_eq v.offer.position.isLt sv.rw0Len
      match hp : v.offer.position.val with
      | 0 =>
        have hv := sv.u0_0 v hp; subst hv
        exact ⟨by simp only [SharedJudgments.Reading.ObjectProgram.sites, ResolvedCollections.sites, sv.p0_0, sv.p1_1],
          by rw [formation_eqOnly]; exact hAl01.1.1.symm,
          by rw [mapRewriteRule_eqOnly]; exact hAl01.1.2.symm⟩
      | 1 =>
        have hv := sv.u0_1 v hp; subst hv
        exact ⟨by simp only [SharedJudgments.Reading.ObjectProgram.sites, ResolvedCollections.sites, sv.p0_1, sv.p1_2],
          by rw [formation_eqOnly]; exact hAl01.2.1.1.symm,
          by rw [mapRewriteRule_eqOnly]; exact hAl01.2.1.2.symm⟩
      | 2 =>
        have hv := sv.u0_2 v hp; subst hv
        exact ⟨by simp only [SharedJudgments.Reading.ObjectProgram.sites, ResolvedCollections.sites, sv.p0_2, sv.p1_3],
          by rw [formation_eqOnly]; exact hAl01.2.2.1.symm,
          by rw [mapRewriteRule_eqOnly]; exact hAl01.2.2.2.symm⟩
      | n + 3 => omega)
  return ⟨hom, idx, by rw [sym]; rfl, only, next len alg⟩

def buildHom12 {f0 f1 f2 : ModuleGrammar.Files Atom} (sv : StageVisits f0 f1 f2) :
    Decode { h : sv.S1 ⟶ sv.S2 // h.index = id ∧ h.symbols = .id } := do
  let ⟨hAl12⟩ ← checkProp
    ((sv.v1_0.result.formation = sv.v2_0.result.formation ∧ sv.v1_0.result.source = sv.v2_0.result.source) ∧
     (sv.v1_1.result.formation = sv.v2_1.result.formation ∧ sv.v1_1.result.source = sv.v2_1.result.source) ∧
     (sv.v1_2.result.formation = sv.v2_2.result.formation ∧ sv.v1_2.result.source = sv.v2_2.result.source) ∧
     (sv.v1_3.result.formation = sv.v2_3.result.formation ∧ sv.v1_3.result.source = sv.v2_3.result.source))
    "visit alignment 12 failed"
  let ⟨hom, idx, sym, _, _⟩ ← aliasExtension sv.S1 sv.S2 0 sv.fuel2 id sv.formed1
    sv.ctx1_nil sv.ctx2_nil sv.assump1_nil sv.assump2_nil sv.env1_empty sv.dom1 sv.dom2
    (fun v =>
      match v.offer.position.val with
      | 0 => sv.v2_0
      | 1 => sv.v2_1
      | 2 => sv.v2_2
      | _ => sv.v2_3) (by
      intro v
      have hPosLt : v.offer.position.val < 4 := Nat.lt_of_lt_of_eq v.offer.position.isLt sv.rw1Len
      match hp : v.offer.position.val with
      | 0 =>
        have hv := sv.u1_0 v hp; subst hv
        exact ⟨by simp only [SharedJudgments.Reading.ObjectProgram.sites, ResolvedCollections.sites, sv.p1_0, sv.p2_0],
          by rw [formation_eqOnly]; exact hAl12.1.1.symm,
          by rw [mapRewriteRule_eqOnly]; exact hAl12.1.2.symm⟩
      | 1 =>
        have hv := sv.u1_1 v hp; subst hv
        exact ⟨by simp only [SharedJudgments.Reading.ObjectProgram.sites, ResolvedCollections.sites, sv.p1_1, sv.p2_1],
          by rw [formation_eqOnly]; exact hAl12.2.1.1.symm,
          by rw [mapRewriteRule_eqOnly]; exact hAl12.2.1.2.symm⟩
      | 2 =>
        have hv := sv.u1_2 v hp; subst hv
        exact ⟨by simp only [SharedJudgments.Reading.ObjectProgram.sites, ResolvedCollections.sites, sv.p1_2, sv.p2_2],
          by rw [formation_eqOnly]; exact hAl12.2.2.1.1.symm,
          by rw [mapRewriteRule_eqOnly]; exact hAl12.2.2.1.2.symm⟩
      | 3 =>
        have hv := sv.u1_3 v hp; subst hv
        exact ⟨by simp only [SharedJudgments.Reading.ObjectProgram.sites, ResolvedCollections.sites, sv.p1_3, sv.p2_3],
          by rw [formation_eqOnly]; exact hAl12.2.2.2.1.symm,
          by rw [mapRewriteRule_eqOnly]; exact hAl12.2.2.2.2.symm⟩
      | n + 4 => omega)
  return ⟨hom, idx, sym⟩

/-- Build both maps and their witnesses from the three parses. The
result records the stage of each event and the counterexamples to
reverse transport. `CheckDependentStageKernel.built` proves success
for the parsed collection example by kernel reduction. -/
def build (f0 f1 f2 : ModuleGrammar.Files Atom) : Decode (Bundle f0 f1 f2) := do
  let sv ← buildVisits f0 f1 f2
  let ⟨hom01, hHom01Idx, hHom01Rw, hAlias0, hAlias1⟩ ← buildHom01 sv
  let ⟨hom12, hHom12Idx, hHom12Sym⟩ ← buildHom12 sv
  let S0 := sv.S0; let S1 := sv.S1; let S2 := sv.S2
  let r0 := S0.reading; let r1 := S1.reading; let r2 := S2.reading
  let p0 := S0.program; let p1 := S1.program; let p2 := S2.program
  let l0 := r0.language; let l1 := r1.language; let l2 := r2.language
  let fuel0 := sv.fuel0; let fuel1 := sv.fuel1; let fuel2 := sv.fuel2
  -- Construct formed states across the 3 stages
  let ⟨singleZero0, hSZ0, _⟩ ← mkState S0 tAnswer pSingleZero (.base "Answer") fuel0
  let ⟨done0, hD0, _⟩ ← mkState S0 tAnswer pDone (.base "Answer") fuel0
  let ⟨pair01_0, hP01_0, _⟩ ← mkState S0 tAnswer pPair01 (.base "Answer") fuel0
  let ⟨pinFresh1, hPF1, _⟩ ← mkState S1 tFlag pPinFresh (.base "Flag") fuel1
  let ⟨cleared1, hCl1, _⟩ ← mkState S1 tFlag pCleared (.base "Flag") fuel1
  let ⟨pair01_1, hP01_1, _⟩ ← mkState S1 tAnswer pPair01 (.base "Answer") fuel1
  let ⟨done1, hD1, _⟩ ← mkState S1 tAnswer pDone (.base "Answer") fuel1
  let ⟨pair01_2, hP01_2, hP01_2_ty⟩ ← mkState S2 tAnswer pPair01 (.base "Answer") fuel2
  let ⟨pair10_2, hP10_2, hP10_2_ty⟩ ← mkState S2 tAnswer pPair10 (.base "Answer") fuel2
  let ⟨onceZero2, hOZ2, hOZ2_ty⟩ ← mkState S2 tAnswer onceSetSite.focus (.base "Answer") fuel2
  let ⟨bagTriple2, hBT2, hBT2_ty⟩ ← mkState S2 tAnswer pBagTriple (.base "Answer") fuel2
  let ⟨bagTripleFocus2, hBTF2, hBTF2_ty⟩ ← mkState S2 tAnswer tripleBagSite.focus (.base "Answer") fuel2
  let ⟨done2, hD2, _⟩ ← mkState S2 tAnswer pDone (.base "Answer") fuel2
  -- Positive 1: Stage 0 `CheckSet(Nat, #{Zero}) ~> Done` via `EachSet` (ordinal 2)
  let cz0 ← chosenRule l0 fuel0 "ClosedZero"
  let repZ0 : r0.Reply := ⟨⟨"closed", [pNat, pZero], [pNat, pZero]⟩, leafRecord l0 cz0⟩
  let some supply0 := r0.submit S0.caller sv.ctx0 [repZ0] | throw "stage 0 ClosedZero reply failed"
  let give0 := DependentJudgments.propose l0.entry fuel0
  let some frmSZ0 := DependentJudgments.Objects.admitWith l0.entry S0.context singleZero0.term singleZero0.ty give0
    | throw "stage 0 singleZero admit failed"
  let moves0 := p0.moves (S0.boundary singleZero0 done0) S0.env S0.domain supply0
    (frmSZ0.advice done0.ty fuel0) frmSZ0 give0 1
  let ⟨ev0, hEv0Pred⟩ ← findWithProof moves0
    (fun z => z.target == done0.term && match z.proof with | .rule 2 _ _ => true | _ => false)
    "stage 0 EachSet event not found"
  -- Positive 3: Stage 1 `Pin(Fresh) ~> Cleared` via `StampMark` (ordinal 0)
  let mf1 ← chosenRule l1 fuel1 "MarkFresh"
  let repMF1 : r1.Reply := ⟨⟨"markReady", [pFresh], [pFresh]⟩, leafRecord l1 mf1⟩
  let some supplyStamp1 := r1.submit S1.caller sv.ctx1 [repMF1] | throw "stage 1 MarkFresh reply failed"
  let give1 := DependentJudgments.propose l1.entry fuel1
  let some frmPF1 := DependentJudgments.Objects.admitWith l1.entry S1.context pinFresh1.term pinFresh1.ty give1
    | throw "stage 1 pinFresh admit failed"
  let movesStamp1 := p1.moves (S1.boundary pinFresh1 cleared1) S1.env S1.domain supplyStamp1
    (frmPF1.advice cleared1.ty fuel1) frmPF1 give1 1
  let ⟨evStamp1, hEvSt1Pred⟩ ← findWithProof movesStamp1
    (fun z => z.target == cleared1.term && match z.proof with | .rule 0 _ _ => true | _ => false)
    "stage 1 StampMark event not found"
  -- Negative 1: ordinal 2 is `EachSet` in Stage 0 and `PeelBag` in Stage 1
  let ⟨hRw0At2⟩ ← checkProp ((p0.signature.rewrites[2]?).map RewriteRule.name = some "EachSet")
    "stage 0 ordinal 2 is not EachSet"
  let ⟨hRw1At2⟩ ← checkProp ((p1.signature.rewrites[2]?).map RewriteRule.name = some "PeelBag")
    "stage 1 ordinal 2 is not PeelBag"
  -- Negative 2: Stage 0 & Stage 1 refusal of `CheckSet(Nat, #{Zero, ZeroAlias})`
  let ⟨hClIdx0⟩ ← checkProp (0 < l0.judgments.length) "j0 empty"
  let ⟨hClFind0⟩ ← checkProp (l0.judgments.findIdx (fun d => d.header.name == "closed") = 0) "closed0 idx"
  let ⟨hClCnt0⟩ ← checkProp ((l0.judgments.get ⟨0, hClIdx0⟩).count = 2) "closed0 count"
  let ⟨hCan0⟩ ← checkProp (cannotConcludeConst l0 0 0 (Lean.Name.mkSimple "ZeroAlias") = true) "cannot0"
  let hZCons0 ← checkZeroAliasCtor l0.entry "missing/unexpected ZeroAlias in stage 0"
  let ⟨hVis0Raw⟩ ← checkProp
    ((sv.v0_0.result.source.left = .apply "Check" [.fvar "a", .collection .hashBag [] (some "xs")]) ∧
     (sv.v0_1.result.source.left = .apply "Check" [.fvar "a", .collection .hashBag [.fvar "x"] (some "rest")]) ∧
     (sv.v0_2.result.source.left = .apply "CheckSet" [.fvar "a", .collection .hashSet [] (some "xs")] ∧
      sv.v0_2.result.source.premises = [.forAll "xs" "x" (.relationQuery "closed" [.fvar "a", .fvar "x"])] ∧
      sv.v0_2.result.source.bindings = none))
    "stage 0 visit shapes"
  let ⟨hClIdx1⟩ ← checkProp (1 < l1.judgments.length) "j1 len"
  let ⟨hClFind1⟩ ← checkProp (l1.judgments.findIdx (fun d => d.header.name == "closed") = 1) "closed1 idx"
  let ⟨hClCnt1⟩ ← checkProp ((l1.judgments.get ⟨1, hClIdx1⟩).count = 2) "closed1 count"
  let ⟨hCan1⟩ ← checkProp (cannotConcludeConst l1 1 0 (Lean.Name.mkSimple "ZeroAlias") = true) "cannot1"
  let hZCons1 ← checkZeroAliasCtor l1.entry "missing/unexpected ZeroAlias in stage 1"
  let ⟨hVis1Raw⟩ ← checkProp
    ((sv.v1_0.result.source.left = .apply "Pin" [.fvar "m"]) ∧
     (sv.v1_1.result.source.left = .apply "Check" [.fvar "a", .collection .hashBag [] (some "xs")]) ∧
     (sv.v1_2.result.source.left = .apply "Check" [.fvar "a", .collection .hashBag [.fvar "x"] (some "rest")]) ∧
     (sv.v1_3.result.source.left = .apply "CheckSet" [.fvar "a", .collection .hashSet [] (some "xs")] ∧
      sv.v1_3.result.source.premises = [.forAll "xs" "x" (.relationQuery "closed" [.fvar "a", .fvar "x"])] ∧
      sv.v1_3.result.source.bindings = none))
    "stage 1 visit shapes"
  have hZeroExpr : ∀ {e : DependentJudgments.Entry} {zi : DependentJudgments.ConstructorNames.Interpretation},
      DependentJudgments.constructor e "ZeroAlias" = some zi →
      ∀ (hAr : zi.before.arity = 0),
      DependentJudgments.ConstructorNames.apply zi (zeroAssignment hAr) = .const (Lean.Name.mkSimple "ZeroAlias") →
      ∀ (exp : Option (DependentJudgments.Term 0)),
        DependentJudgments.expressionAt e exp (fun _ => none) (.apply "ZeroAlias" []) =
        some (.const (Lean.Name.mkSimple "ZeroAlias")) := by
    intro e zi hC hAr hAp exp
    have hNotEv : ("ZeroAlias" : String) ≠ Pattern.evalHead := by decide
    unfold DependentJudgments.expressionAt
    simp only [hNotEv, ↓reduceIte, hC, DependentJudgments.readTelescope, bind, pure, Option.bind_some]
    have hVec0 : ∀ (k : Nat) (h : k = 0),
        DependentJudgments.vector k ([] : List (DependentJudgments.Term 0)) = some (zeroAssignment h) := by
      rintro _ rfl
      apply (DependentJudgments.vector_iff [] _).mpr
      rfl
    rw [hVec0 zi.before.arity hAr]
    simp only [Option.bind_some, Option.some.injEq]
    exact hAp
  have hNoPair0 : ¬ S0.Step pair01_0 done0 := by
    refine not_step_checkSet_zeroAlias S0 sv.assump0_nil sv.env0_empty hAlias0 ⟨0, hClIdx0⟩ hClFind0 hClCnt0 hCan0
      (hZeroExpr hZCons0.2.1 hZCons0.2.2.1 (hZCons0.2.2.2 hZCons0.2.2.1)) (fun v => ?_) (by rw [hP01_0]; rfl)
    have hLt : v.offer.position.val < 3 := Nat.lt_of_lt_of_eq v.offer.position.isLt sv.rw0Len
    match hp : v.offer.position.val with
    | 0 => rw [sv.u0_0 v hp]; exact .inl ⟨"Check", _, by decide, hVis0Raw.1⟩
    | 1 => rw [sv.u0_1 v hp]; exact .inl ⟨"Check", _, by decide, hVis0Raw.2.1⟩
    | 2 => rw [sv.u0_2 v hp]; exact .inr hVis0Raw.2.2
    | n + 3 => omega
  have hNoPair1 : ¬ S1.Step pair01_1 done1 := by
    refine not_step_checkSet_zeroAlias S1 sv.assump1_nil sv.env1_empty hAlias1 ⟨1, hClIdx1⟩ hClFind1 hClCnt1 hCan1
      (hZeroExpr hZCons1.2.1 hZCons1.2.2.1 (hZCons1.2.2.2 hZCons1.2.2.1)) (fun v => ?_) (by rw [hP01_1]; rfl)
    have hLt : v.offer.position.val < 4 := Nat.lt_of_lt_of_eq v.offer.position.isLt sv.rw1Len
    match hp : v.offer.position.val with
    | 0 => rw [sv.u1_0 v hp]; exact .inl ⟨"Pin", _, by decide, hVis1Raw.1⟩
    | 1 => rw [sv.u1_1 v hp]; exact .inl ⟨"Check", _, by decide, hVis1Raw.2.1⟩
    | 2 => rw [sv.u1_2 v hp]; exact .inl ⟨"Check", _, by decide, hVis1Raw.2.2.1⟩
    | 3 => rw [sv.u1_3 v hp]; exact .inr hVis1Raw.2.2.2
    | n + 4 => omega
  -- Negative 3: Stage 1 local separation proof collapses in Stage 2
  let ⟨hSep1Head⟩ ← checkProp (HeadSeparation.check (· == "Zero") r1.entry.literals p1.signature = true)
    "stage 1 HeadSeparation Zero failed"
  let ⟨hSep2HeadFalse⟩ ← checkProp (HeadSeparation.check (· == "Zero") r2.entry.literals p2.signature = false)
    "stage 2 HeadSeparation Zero unexpectedly true"
  let sepTest1 := MemberConversion.inspect r1.entry.literals p1.reading .empty [pZero, pZeroAlias]
    doubledSetSite [(· == "Zero")]
  let ⟨hSep1Ok⟩ ← checkProp (sepTest1.run 2 = true) "stage 1 doubledSetSite inspect failed"
  have hSep1Reading := (sepTest1.sound 2 hSep1Ok).1
  let convTest2 := ResolvedSteps.conversion r2.entry.literals p2.reading .empty pZero pZeroAlias
  let ⟨hConv2Ok⟩ ← checkProp (convTest2.run 2 = true) "stage 2 Zero = ZeroAlias conversion failed"
  have hCollapse2Same : MemberConversion.same r2.entry.literals p2.reading .empty pZero pZeroAlias :=
    convTest2.sound 2 hConv2Ok
  -- Positive 4: Stage 2 equational collapse (both orders, 1 citation, ordinal 3) & HashBag (3 citations, ordinal 1)
  let cz2 ← chosenRule l2 fuel2 "ClosedZero"
  let co2 ← chosenRule l2 fuel2 "ClosedOne"
  let repZ2 : r2.Reply := ⟨⟨"closed", [pNat, pZero], [pNat, pZero]⟩, leafRecord l2 cz2⟩
  let repO2 : r2.Reply := ⟨⟨"closed", [pNat, pOne], [pNat, pOne]⟩, leafRecord l2 co2⟩
  let some supply2_zero := r2.submit S2.caller sv.ctx2 [repZ2] | throw "stage 2 ClosedZero reply failed"
  let some supply2_both := r2.submit S2.caller sv.ctx2 [repZ2, repO2] | throw "stage 2 ClosedZero/One reply failed"
  let give2 := DependentJudgments.propose l2.entry fuel2
  let marks2 : MemberConversion.Marks := p2.signature.terms.map fun g nm => nm == g.label
  let some frmP01_2 := DependentJudgments.Objects.admitWith l2.entry S2.context
    (SharedJudgments.Reading.ObjectProgram.original [pZero, pZeroAlias] onceSetSite) onceZero2.ty give2
    | throw "stage 2 pair01 admit failed"
  let some frmP10_2 := DependentJudgments.Objects.admitWith l2.entry S2.context
    (SharedJudgments.Reading.ObjectProgram.original [pZeroAlias, pZero] onceSetSite) onceZero2.ty give2
    | throw "stage 2 pair10 admit failed"
  let some frmBT_2 := DependentJudgments.Objects.admitWith l2.entry S2.context
    (SharedJudgments.Reading.ObjectProgram.original [pZeroAlias, pOne, pZero] tripleBagSite) bagTripleFocus2.ty give2
    | throw "stage 2 bagTriple admit failed"
  let ms01 := p2.memberSteps (S2.boundary onceZero2 done2) S2.env S2.domain supply2_zero
    [pZero, pZeroAlias] onceSetSite (frmP01_2.advice done2.ty fuel2) marks2 frmP01_2 give2 give2 give2 1
  let ms10 := p2.memberSteps (S2.boundary onceZero2 done2) S2.env S2.domain supply2_zero
    [pZeroAlias, pZero] onceSetSite (frmP10_2.advice done2.ty fuel2) marks2 frmP10_2 give2 give2 give2 1
  let msBag := p2.memberSteps (S2.boundary bagTripleFocus2 done2) S2.env S2.domain supply2_both
    [pZeroAlias, pOne, pZero] tripleBagSite (frmBT_2.advice done2.ty fuel2) marks2 frmBT_2 give2 give2 give2 1
  let ⟨st2_01, hSt2_01Pred⟩ ← findWithProof ms01
    (fun m => m.event.target == done2.term && match m.event.proof with | .rule 3 _ [.forAll [_]] => true | _ => false)
    "stage 2 pair01 MemberStep not found"
  let ⟨st2_10, hSt2_10Pred⟩ ← findWithProof ms10
    (fun m => m.event.target == done2.term && match m.event.proof with | .rule 3 _ [.forAll [_]] => true | _ => false)
    "stage 2 pair10 MemberStep not found"
  let ⟨st2_bag, hSt2_bagPred⟩ ← findWithProof msBag
    (fun m => m.event.target == done2.term && match m.event.proof with | .rule 1 _ [.forAll [_, _, _]] => true | _ => false)
    "stage 2 bagTriple MemberStep not found"
  return {
    stage0 := S0, stage1 := S1, stage2 := S2
    files0 := sv.files0, files1 := sv.files1, files2 := sv.files2
    hom01 := hom01, hom12 := hom12
    hom01_index := hHom01Idx, hom01_rewrite := hHom01Rw
    hom12_index := hHom12Idx, hom12_symbols := hHom12Sym
    singleZero0 := singleZero0, singleZero0_term := hSZ0
    done0 := done0, done0_term := hD0
    pair01_0 := pair01_0, pair01_0_term := hP01_0
    pinFresh1 := pinFresh1, pinFresh1_term := hPF1
    cleared1 := cleared1, cleared1_term := hCl1
    pair01_1 := pair01_1, pair01_1_term := hP01_1
    done1 := done1, done1_term := hD1
    pair01_2 := pair01_2, pair01_2_term := hP01_2
    pair10_2 := pair10_2, pair10_2_term := hP10_2
    onceZero2 := onceZero2, onceZero2_term := hOZ2
    onceZero2_ty := hOZ2_ty.trans hP01_2_ty.symm
    pair10_2_ty := hP10_2_ty.trans hP01_2_ty.symm
    bagTriple2 := bagTriple2, bagTriple2_term := hBT2
    bagTripleFocus2 := bagTripleFocus2, bagTripleFocus2_term := hBTF2
    bagTripleFocus2_ty := hBTF2_ty.trans hBT2_ty.symm
    done2 := done2, done2_term := hD2
    supply0 := supply0, event0 := ev0
    event0_target := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hEv0Pred
      exact hEv0Pred.1
    event0_ordinal := by
      simp only [Bool.and_eq_true] at hEv0Pred
      cases hP : ev0.proof with
      | rule idx bs ws =>
        rw [hP] at hEv0Pred
        match idx with
        | 2 => exact ⟨bs, ws, rfl⟩
        | 0 | 1 | _ + 3 => cases hEv0Pred.2
      | _ => rw [hP] at hEv0Pred; cases hEv0Pred.2
    supplyStamp1 := supplyStamp1, eventStamp1 := evStamp1
    eventStamp1_target := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hEvSt1Pred
      exact hEvSt1Pred.1
    eventStamp1_ordinal := by
      simp only [Bool.and_eq_true] at hEvSt1Pred
      cases hP : evStamp1.proof with
      | rule idx bs ws =>
        rw [hP] at hEvSt1Pred
        match idx with
        | 0 => exact ⟨bs, ws, rfl⟩
        | _ + 1 => cases hEvSt1Pred.2
      | _ => rw [hP] at hEvSt1Pred; cases hEvSt1Pred.2
    rw0_at_2 := hRw0At2, rw1_at_2 := hRw1At2
    no_pair_stage0 := hNoPair0, no_pair_stage1 := hNoPair1
    sep1_head := hSep1Head, sep1_reading := hSep1Reading
    collapse2_same := hCollapse2Same, collapse2_head_false := hSep2HeadFalse
    supply2_zero := supply2_zero, step2_pair01 := st2_01
    step2_pair01_target := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hSt2_01Pred
      exact hSt2_01Pred.1
    step2_pair01_proof := by
      have hM := ((Bool.and_eq_true _ _).mp hSt2_01Pred).2
      split at hM
      · exact ⟨_, _, by assumption⟩
      · cases hM
    step2_pair10 := st2_10
    step2_pair10_target := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hSt2_10Pred
      exact hSt2_10Pred.1
    step2_pair10_proof := by
      have hM := ((Bool.and_eq_true _ _).mp hSt2_10Pred).2
      split at hM
      · exact ⟨_, _, by assumption⟩
      · cases hM
    supply2_both := supply2_both, step2_bagTriple := st2_bag
    step2_bagTriple_target := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hSt2_bagPred
      exact hSt2_bagPred.1
    step2_bagTriple_proof := by
      have hM := ((Bool.and_eq_true _ _).mp hSt2_bagPred).2
      split at hM
      · exact ⟨_, _, _, _, by assumption⟩
      · cases hM }

end S7ThreeStage

#print axioms S7ThreeStage.Bundle.stage0_transport_shifted
#print axioms S7ThreeStage.Bundle.no_unshifted_hom01
#print axioms S7ThreeStage.Bundle.collapse2_no_reading
#print axioms S7ThreeStage.Bundle.colimit_stage1_stampMark
#print axioms S7ThreeStage.Bundle.colimit_stage2_pair01_and_pair10
#print axioms S7ThreeStage.build

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.GSLT.Compilation.Correctness.DependentFormation (rigid)
open Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar (Files)

namespace S7ThreeStage

abbrev carrierType (k : CollType) (tag : DependentJudgments.Term 0) : DependentJudgments.Term 0 :=
  ConstructorNames.collTy k (.app (.const `El) tag)

abbrev contracted : DependentJudgments.Term 0 := .const `Nat
abbrev redex : DependentJudgments.Term 0 := .app (.lam (.var ⟨0,by decide⟩)) contracted

abbrev EmptyAt (A : SharedStage 0) (k : CollType) (tag : DependentJudgments.Term 0) :=
  {s : A.State // s.term = .collection k [] none ∧ s.ty = carrierType k tag}

structure EmptyCases (A : SharedStage 0) (k : CollType) where
  numbers : EmptyAt A k contracted
  booleans : EmptyAt A k (.const `Bool)
  conversion : EmptyAt A k redex
  synonym : EmptyAt A k (.const `NatAlias)

variable {A : SharedStage 0} {k : CollType}

theorem EmptyAt.sort {a : DependentJudgments.Term 0} (x : EmptyAt A k a)
    {b : DependentJudgments.Term 0} (y : EmptyAt A k b) :
    x.val.sort = y.val.sort := by
  have p := x.val.shape
  have q := y.val.shape
  rw [x.property.2] at p
  rw [y.property.2] at q
  have notCarrier : Objects.container `El = none := by
    refine List.find?_eq_none.mpr ?_
    intro c _
    rw [beq_iff_eq]
    cases c <;> intro wrong <;> cases wrong
  have same : Objects.shape A.reading.language.entry (carrierType k a) =
      Objects.shape A.reading.language.entry (carrierType k b) := by
    simp only [carrierType,ConstructorNames.collTy,Objects.shape,Objects.rigid,notCarrier,
      Option.bind_eq_bind,Option.bind_some]
  exact Option.some.inj (p.symm.trans (same.trans q))

theorem EmptyCases.distinguishes (z : EmptyCases A k) :
    z.numbers.val.term = z.booleans.val.term ∧
    z.numbers.val.sort = z.booleans.val.sort ∧
    ¬ A.Equiv z.numbers.val z.booleans.val ∧
    ¬ Relation.ReflTransGen A.Equiv z.numbers.val z.booleans.val := by
  have ne : z.numbers.val.ty ≠ z.booleans.val.ty := by
    rw [z.numbers.property.2,z.booleans.property.2]
    intro h
    have eq : "Nat" = "Bool" := (Lean.Name.str.inj (Tm.const.inj
      (Tm.app.inj (Tm.app.inj h).2).2)).2
    exact absurd eq (by decide)
  have left : rigid z.numbers.val.ty := by rw [z.numbers.property.2]; rfl
  have right : rigid z.booleans.val.ty := by rw [z.booleans.property.2]; rfl
  exact ⟨z.numbers.property.1.trans z.booleans.property.1.symm,EmptyAt.sort _ _,
    fun eq => ne (SharedStage.rigid_indices left right eq),SharedStage.no_chain left right ne⟩

theorem EmptyCases.converts (z : EmptyCases A k) :
    z.conversion.val.ty ≠ z.numbers.val.ty ∧ A.Equiv z.conversion.val z.numbers.val := by
  refine ⟨?_,(SharedStage.at_same_term (EmptyAt.sort _ _)
    (z.conversion.property.1.trans z.numbers.property.1.symm)).mpr ?_⟩ <;>
    rw [z.conversion.property.2,z.numbers.property.2]
  · intro h; cases h
  · exact .rel _ _ (.congAppArg (.congAppArg (.betaPi (.var ⟨0,by decide⟩) contracted)))

theorem EmptyCases.alias_distinct (z : EmptyCases A k) :
    ¬ A.Equiv z.synonym.val z.numbers.val := by
  intro equal
  have rigidAlias : rigid z.synonym.val.ty := by rw [z.synonym.property.2]; rfl
  have rigidNat : rigid z.numbers.val.ty := by rw [z.numbers.property.2]; rfl
  have same := SharedStage.rigid_indices rigidAlias rigidNat equal
  rw [z.synonym.property.2,z.numbers.property.2] at same
  have eq : "NatAlias" = "Nat" := (Lean.Name.str.inj (Tm.const.inj
    (Tm.app.inj (Tm.app.inj same).2).2)).2
  exact absurd eq (by decide)

theorem EmptyAt.is_collection {a : DependentJudgments.Term 0} (x : EmptyAt A k a) :
    ∃ t, x.val.sort = .collection k t := by
  have classified : Objects.container (ConstructorNames.collTyName k) = some k := by
    have fields (p : Lean.Name) {x y : String} (h : x ≠ y) :
        (Lean.Name.str p x == Lean.Name.str p y) = false :=
      beq_false_of_ne fun e => h (Lean.Name.str.inj e).2
    have a₁ : "Vec" ≠ "HashBag" := by decide
    have a₂ : "Vec" ≠ "HashSet" := by decide
    have a₃ : "HashSet" ≠ "HashBag" := by decide
    cases k <;> simp [Objects.container,List.find?,ConstructorNames.collTyName,ConstructorNames.collTag,
      fields _ a₁,fields _ a₂,fields _ a₃]
  have shape := x.val.shape
  rw [x.property.2] at shape
  simp only [carrierType,ConstructorNames.collTy,Objects.shape,Objects.rigid,
    Option.bind_some,classified,guard,bind,pure,ite_true,
    Option.bind_eq_some_iff,Option.some.injEq] at shape
  grind

def readEmpty (A : SharedStage 0) (k : CollType) : Decode (EmptyCases A k) := do
  let scope := stageAllowance A.reading.language.entry
  let atIndex := fun a =>
    mkState A (carrierType k a) (.collection k [] none) (.collection k (.base "El")) scope
  return ⟨← atIndex contracted,← atIndex (.const `Bool),← atIndex redex,← atIndex (.const `NatAlias)⟩

variable {files : Files Atom}

def answerOnly (a : ThreeRuleStage files) :=
  [a.v0,a.v1,a.v2].all fun v => v.result.formation.input == .base "Answer"

theorem terminal (a : ThreeRuleStage files) (only : answerOnly a)
    {x y : a.S.State} {u} (sort : x.sort = .collection k u) : ¬ a.S.Step x y := by
  intro step
  obtain ⟨i,eq⟩ := SharedStage.starts_at_visit step
  have lt := i.offer.position.isLt
  have ord : i.offer.position.val = 0 ∨ i.offer.position.val = 1 ∨ i.offer.position.val = 2 := by
    have small : i.offer.position.val < 3 := Nat.lt_of_lt_of_eq lt a.rwLen
    omega
  have mem : i ∈ [a.v0,a.v1,a.v2] := by
    rcases ord with h|h|h
    · simp [a.u0 i h]
    · simp [a.u1 i h]
    · simp [a.u2 i h]
  have answer := eq_of_beq (List.all_eq_true.mp only i mem)
  rw [sort,answer] at eq
  contradiction

theorem no_move_from_empty (a : ThreeRuleStage files) (only : answerOnly a)
    {tag : DependentJudgments.Term 0} (x : EmptyAt a.S k tag) (y : a.S.State) :
    ¬ a.S.Step x.val y := by
  obtain ⟨_,atSort⟩ := EmptyAt.is_collection x
  exact terminal a only atSort

#print axioms no_move_from_empty
#print axioms EmptyCases.distinguishes
#print axioms EmptyCases.converts
#print axioms EmptyCases.alias_distinct
#print axioms terminal

end S7ThreeStage

end Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport
