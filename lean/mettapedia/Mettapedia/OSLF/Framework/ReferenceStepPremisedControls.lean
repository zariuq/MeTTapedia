module

public import Mettapedia.OSLF.Framework.EquationFrontierBinderProfileGenerated
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepDeclaredAgreement
public import Mettapedia.OSLF.MeTTaIL.LinearDeclaredEquations
public import Mettapedia.OSLF.MeTTaIL.RuleComparison
public import Mettapedia.OSLF.MeTTaIL.GeneralScopedMatch
public import Mettapedia.OSLF.MeTTaIL.RigidReplies

/-!
# Controls: a declared equation with premises in the reference relation

The guarded-binder profile authors an extrusion that declares its binding dependencies and asks the provider to allow
the extruded component. Both orientations match their linear input once.
The guard observes a variable with empty dependency telescope. Its answers
contain only closed tokens outside every equation redex. Consequently
the first layer of the generated congruence is a fixed point, and the
public scoped step has the following properties.

- **the reference relation reads the guarded extrusion**: an allowed key extrudes (`reference_extrudes`);
- **its relation modulo the equation is the canonical one** (`reference_stepModulo_iff`), so the profile's finite
  frontier, exact for the canonical relation, is exact for the reference relation too
  (`reference_frontier_empty_iff`);
- **a revoked key blocks it**: with no key allowed, a tucked state has no step in the reference relation modulo the
  equation (`reference_blocked`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ReferenceStepPremisedControls

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.EquationFrontierBinderProfile
open Mettapedia.OSLF.Framework.EquationFrontierBinderProfileGenerated
open Mettapedia.GSLT.LanguageDef.EquationSemantics (StepModuloEquations)

/-- The profile's rules are aligned. -/
theorem profile : ReferenceProfile language :=
  show ∀ rule ∈ language.rewrites, Mettapedia.OSLF.MeTTaIL.ReferenceStep.ruleAligned rule = true by decide +kernel

/-- Its guarded extrusion is read alike by both relations. -/
theorem readAlike : EquationsReadAlike language :=
  show ∀ equation ∈ language.equations, equationReadAlike equation = true by decide +kernel

/-- **The reference relation reads the guarded extrusion**: an allowed key extrudes. -/
theorem reference_extrudes {ambient : Nat} (allowed : List Token) (binder : Option String)
    (name : Fin (ambient + 1)) (key : Token) (admitted : key ∈ allowed) :
    AuthoredEquation (provider allowed) language (displayedPattern binder ⟨.tucked, name, key⟩)
      (State.pattern (⟨.exposed, name, key⟩ : State ambient)) :=
  (authoredEquation_iff_readAlike profile readAlike).mp (declared_named_forward allowed binder name key admitted)

open Engine Match RuleBinding ScopedRuleMatching EquationClosure
open ScopedEquationExecution (Orientation orientedRule)
open EquationFrontierBinderProfile (guard)

variable (allowed : List Token)

private theorem echoes : RootQueries.Echoes (provider allowed) := by
  intro rel asked row present a b zipped equal
  simp only [provider] at present
  split at present
  · obtain ⟨key,_,rfl⟩ := List.mem_map.mp present
    have mem : b ∈ [guard key] := by
      cases asked <;> simp_all only [List.zip_nil_left,List.zip_cons_cons,List.zip_nil_right,
        List.not_mem_nil,List.mem_singleton,Prod.mk.injEq]
    obtain rfl := List.mem_singleton.mp mem
    have same := Frame.agrees_iff.mp equal
    have erased : (guard key).eraseBinderMetadata = guard key := by
      cases key <;> rfl
    have h := erasure_guard key a ((show _ = _ from same).symm.trans erased)
    subst a
    exact beq_iff_eq.mpr rfl
  · cases present

private theorem agrees (s : Pattern) : LocalReading (provider allowed) language s := by
  apply RuleComparison.reading
  intro r m
  have all : language.rewrites.all (RuleComparison.accepts RuleComparison.query) := by decide +kernel
  exact ⟨List.all_eq_true.mp all _ m, .inr (echoes allowed)⟩

private abbrev prior := OnePass.equivalentSetoid (provider allowed) language

/-- A pattern that admits no generator in either direction at any subterm is isolated. -/
private theorem isolated {a b : Pattern} (same : OnePass.Equivalent (provider allowed) language a b) :
    (EquationInert a ∨ EquationInert b) → a = b := by
  induction same with
  | rel _ _ step =>
    cases step with
    | inContext ctx gen =>
      have hit := (generator_iff_readAlike profile readAlike).mpr gen
      rintro (x | y)
      · exact (inert_no_generator allowed (EquationInert.of_fill ctx _ x) hit).elim
      · exact (inert_no_generator_target allowed (EquationInert.of_fill ctx _ y) hit).elim
  | refl => exact fun _ => rfl
  | symm _ _ _ ih => exact fun h => (ih h.symm).symm
  | trans _ _ _ _ _ first second =>
    rintro (x | z)
    · obtain rfl := first (.inl x)
      exact second (.inl x)
    · obtain rfl := second (.inr z)
      exact first (.inr z)

private theorem rigid :
    RigidReplies (prior allowed) (provider allowed) language "allow" := by
  intro ask row mem x inside y equal
  have builtin : builtinRelationTuples language "allow" ask = [] := by
    cases ask with
    | nil => rfl
    | cons _ rest => cases rest <;> rfl
  simp only [builtin,List.nil_append,provider,ite_true] at mem
  obtain ⟨key,_,rfl⟩ := List.mem_map.mp mem
  obtain rfl := List.mem_singleton.mp inside
  exact isolated allowed equal (.inl (inert_guard _))

variable {d n m : Nat} {s t : Pattern} {dir : Orientation}
    {rule : RewriteRule} {decl : RuleBindingSpec}
    {first second : List Nat} {mid found : Assignment}

private def pairAt (d : Nat) (p q : Pattern) : Assignment :=
  [("Q",⟨[],d,q⟩),("P",⟨[.name],d,p⟩)]

private theorem capture_scope {ds : List TypeExpr} {xs : List Pattern} {v : ContextualValue}
    (read : recoverValue? ds d n xs t = some v) :
    v = ⟨ds,d,v.body⟩ ∧ v.body.isWellScopedAt (ds.length+d) := by
  obtain ⟨h,k⟩ := recoverValue?_context _ _ _ _ _ _ read
  have sent := recoverValue?_forward _ _ _ _ _ _ read
  rcases v with ⟨_,_,p⟩
  dsimp only at *
  subst_vars
  refine ⟨rfl,?_⟩
  unfold instantiateValue? at sent
  split at sent
  · cases sent
  split at sent
  · cases sent
  split at sent
  · cases sent
  · rename_i ok; simpa using ok

private theorem captured_pair {a b : Pattern}
    (hp : dependencies? decl "P" = some [.name])
    (hq : dependencies? decl "Q" = some [])
    (one : capture? rule decl d n .left first [] "P" a = some mid)
    (two : capture? rule decl d m .left second mid "Q" b = some found) :
    ∃ p q : Pattern, p.isWellScopedAt (1+d) ∧ q.isWellScopedAt d ∧ found = pairAt d p q := by
  simp only [capture?,hp,hq,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at one two
  obtain ⟨_,_,v,fv,av⟩ := one
  obtain ⟨_,_,u,fu,au⟩ := two
  obtain ⟨ev,p⟩ := capture_scope fv
  obtain ⟨eu,q⟩ := capture_scope fu
  simp only [List.length_cons,List.length_nil,Nat.zero_add] at p q
  refine ⟨_,_,p,q,?_⟩
  simp [assign,lookup] at av
  subst mid
  simp [assign,lookup] at au
  subst found
  exact congrArg₂ List.cons (congrArg (Prod.mk "Q") eu)
    (congrArg (fun z => [("P",z)]) ev)

private theorem paired {src : Pattern}
    (h : (orientedRule extrusionEquation dir).bindings = some decl)
    (read : found ∈ matchRuleAt (orientedRule extrusionEquation dir) decl d src) :
    ∃ p q : Pattern, p.isWellScopedAt (1+d) ∧ q.isWellScopedAt d ∧ found = pairAt d p q := by
  have shape := GeneralScopedMatch.matchRuleAt_iff.mp read
  cases dir <;> cases h <;> clear read
  all_goals casesm* GeneralScopedMatch.Matches .., GeneralScopedMatch.Arguments ..
  · rename_i a _ b
    exact captured_pair rfl rfl a b
  · rename_i b _ _ a
    exact captured_pair rfl rfl a b

private theorem guard_result {q : Pattern} {seed : Bindings}
    (seen : seed.lookup "Q" = some q) (out : Bindings) :
    out ∈ relationQueryStep (provider allowed) language seed "allow" [.fvar "Q"] ↔
      out = seed ∧ ∃ k ∈ allowed, guard k = q := by
  have builtin (a : List Pattern) : builtinRelationTuples language "allow" a = [] := by
    cases a with
    | nil => rfl
    | cons _ rest => cases rest <;> rfl
  simp only [relationQueryStep,builtin,List.nil_append,provider,ite_true,List.mem_flatMap,
    List.mem_map,List.mem_filterMap]
  constructor
  · rintro ⟨_,⟨k,member,rfl⟩,next,hit,done⟩
    by_cases ok : guard k = q
    · simp [matchRelationArgs,matchRelationArgument,seen,ok,mergeBindings] at hit
      subst next
      exact ⟨(Option.some.inj done).symm,k,member,ok⟩
    · simp [matchRelationArgs,matchRelationArgument,seen,Ne.symm ok] at hit
  · rintro ⟨rfl,k,m,h⟩
    exact ⟨_,⟨k,m,rfl⟩,[],by simp [matchRelationArgs,matchRelationArgument,seen,h,mergeBindings],rfl⟩

private theorem conditions_iff {q : Pattern} {seed : Bindings} {i : Inputs}
    {f : Frame} {T : Theory} (frozen : RigidReplies T (provider allowed) language "allow")
    (same : QueryColumns.check f "allow" [.fvar "Q"])
    (seen : seed.lookup "Q" = some q) (out : Bindings) :
    (∃ ws, i.PremisesValid (provider allowed) language f seed extrusionEquation.premises ws out
      (.equational T)) ↔ out = seed ∧ ∃ k ∈ allowed, guard k = q := by
  have shape : extrusionEquation.premises = [.relationQuery "allow" [.fvar "Q"]] := rfl
  have laws : ∀ p ∈ extrusionEquation.premises, RigidReplies.Supported T (provider allowed) language p := by
    intro p h
    obtain rfl := List.mem_singleton.mp (shape ▸ h)
    exact frozen
  rw [← guard_result allowed seen]
  simp only [RigidReplies.conditions laws]
  rw [shape]
  have tested : out ∈ Guard.observe (i.scope f) (provider allowed) language seed
      (.relationQuery "allow" [.fvar "Q"]) ↔
      out ∈ relationQueryStep (provider allowed) language seed "allow" [.fvar "Q"] := by
    cases i
    · rfl
    · exact QueryColumns.compare same (.inr (echoes allowed))
  rw [← tested]
  constructor
  · rintro ⟨_,ok⟩
    cases ok with
    | cons h n =>
      cases n
      cases h with
      | base _ h => exact h
      | step h => cases h
  · exact fun h => ⟨_,.cons (.base rfl h) (.nil _)⟩

private theorem restored {p q : Pattern}
    (h : (orientedRule extrusionEquation dir).bindings = some decl)
    (ps : p.isWellScopedAt (1+d)) (qs : q.isWellScopedAt d) (i : Inputs) :
    reconcile i decl d (pairAt d p q) (arguments i (pairAt d p q)) = some (pairAt d p q) := by
  cases i with
  | literal => exact congrArg some (Mettapedia.GSLT.LanguageDef.EquationSemantics.extendClosed_closedRoot _ _)
  | schematic =>
    have hp : dependencies? decl "P" = some [.name] := by cases dir <;> cases h <;> rfl
    have hq : dependencies? decl "Q" = some [] := by cases dir <;> cases h <;> rfl
    simp [reconcile,extendBodies?,assignBody?,arguments,bodies,pairAt,hp,hq,ps,qs,assign,lookup]

private theorem at_guard {p q : Pattern}
    (h : (orientedRule extrusionEquation dir).bindings = some decl)
    (ps : p.isWellScopedAt (1+d)) (qs : q.isWellScopedAt d)
    (i : Inputs) {T : Theory} (frozen : RigidReplies T (provider allowed) language "allow")
    (actual : Assignment) :
    (∃ ws result,
      i.PremisesValid (provider allowed) language
        (guardFrame i (orientedRule extrusionEquation dir) decl)
        (arguments i (pairAt d p q)) extrusionEquation.premises ws result (.equational T) ∧
        reconcile i decl d (pairAt d p q) result = some actual) ↔
      (∃ k ∈ allowed, guard k = q) ∧ actual = pairAt d p q := by
  have simple : QueryColumns.check (guardFrame i (orientedRule extrusionEquation dir) decl)
      "allow" [.fvar "Q"] := by cases dir <;> cases h <;> cases i <;> decide +kernel
  have seen : (arguments i (pairAt d p q)).lookup "Q" = some q := by cases i <;> rfl
  have identity := restored h ps qs i
  constructor
  · rintro ⟨ws,out,conditions,read⟩
    obtain ⟨rfl,hit⟩ :=
      (conditions_iff allowed (i := i) frozen simple seen out).mp ⟨ws,conditions⟩
    exact ⟨hit,Option.some.inj (read.symm.trans identity)⟩
  · rintro ⟨hit,rfl⟩
    obtain ⟨ws,valid⟩ :=
      (conditions_iff allowed (i := i) frozen simple seen _).mpr ⟨rfl,hit⟩
    exact ⟨ws,_,valid,identity⟩

private abbrev zeroLayer := level .literal (provider allowed) language 0

private theorem fixed_zero :
    RigidReplies (zeroLayer allowed) (provider allowed) language "allow" :=
  fun _ _ _ _ _ _ eq => eq

private theorem comparison {T : Theory}
    (frozen : RigidReplies T (provider allowed) language "allow")
    (dir : Orientation) (k : Nat) (s t : Pattern) :
    Instance .schematic (provider allowed) language T extrusionEquation dir k s t ↔
      Instance .literal (provider allowed) language (zeroLayer allowed) extrusionEquation dir k s t := by
  have linear : (orientedRule extrusionEquation dir).left.freeFvarNames.Nodup := by cases dir <;> decide +kernel
  have static : needsAssignment .schematic (orientedRule extrusionEquation dir) = false := by cases dir <;> decide +kernel
  have same (spec : RuleBindingSpec) :
      captures .schematic (orientedRule extrusionEquation dir) spec k s =
      captures .literal (orientedRule extrusionEquation dir) spec k s :=
    ContextualMatching.linear_solutions _ _ _ _ _ linear
  unfold Instance
  simp only [extrusion_not_raw,needsAssignment_literal,static,Bool.false_eq_true,ite_false,
    ScopedEquationExecution.orientedRule_premises,
    show extrusionEquation.premises.isEmpty = false from rfl,same]
  refine exists_congr fun spec => and_congr_right (fun bound => ?_)
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine exists_congr fun assignment => and_congr_right fun hit => ?_
  obtain ⟨p,q,ps,qs,rfl⟩ := paired bound hit
  refine exists_congr fun actual => and_congr_left fun _ => ?_
  rw [at_guard allowed bound ps qs .schematic frozen,
    at_guard allowed bound ps qs .literal (fixed_zero allowed)]

private theorem layer {T : Theory}
    (frozen : RigidReplies T (provider allowed) language "allow") :
    generate .schematic (provider allowed) language T = prior allowed := by
  have edges : Edge .schematic (provider allowed) language T =
      Edge .literal (provider allowed) language (zeroLayer allowed) := by
    funext a b
    apply propext
    constructor
    · rintro ⟨ctx,d | ⟨e,mem,way,k,valid⟩⟩
      · exact .apply ctx (.inl d)
      · obtain rfl := authored_equation_unique mem
        exact .apply ctx (.inr ⟨_,mem,way,k,(comparison allowed frozen way k _ _).mp valid⟩)
    · rintro ⟨ctx,d | ⟨e,mem,way,k,valid⟩⟩
      · exact .apply ctx (.inl d)
      · obtain rfl := authored_equation_unique mem
        exact .apply ctx (.inr ⟨_,mem,way,k,(comparison allowed frozen way k _ _).mpr valid⟩)
  unfold generate
  rw [edges]
  exact first_layer _ _

/-- At the first layer every provider row is a rigid guard.
It stays rigid under that layer's congruence, so the first layer is
already closed under all conditional instances. -/
theorem one_pass {s t : Pattern} :
    Equivalent (provider allowed) language s t ↔ OnePass.Equivalent (provider allowed) language s t := by
  constructor
  · apply equivalent_least (provider allowed) language (T := prior allowed)
    rw [layer allowed (rigid allowed)]
    exact fun _ _ h => h
  · intro h
    refine ⟨1,?_⟩
    change (generate .schematic (provider allowed) language (zeroLayer allowed)).r s t
    rw [layer allowed (fixed_zero allowed)]
    exact h

private theorem fixed_step {s t : Pattern} :
    Fixed.Step (provider allowed) language s t ↔
      StepWith (declaredBoundaryPolicy (provider allowed) language) (provider allowed) language s t := by
  have rigidNow : RigidReplies (equivalentSetoid (provider allowed) language)
      (provider allowed) language "allow" := by
    intro ask row mem x inside y same
    exact rigid allowed _ _ mem _ inside y ((one_pass allowed).mp same)
  have simple : ∀ r ∈ language.rewrites, ∀ p ∈ r.premises,
      RigidReplies.Supported (equivalentSetoid (provider allowed) language) (provider allowed) language p := by
    intro r mem p hm
    simp only [language,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> obtain rfl := List.mem_singleton.mp hm <;> exact rigidNow
  refine exists_congr fun w => ((agrees allowed s).iff (w := w)).trans ?_
  exact (RigidReplies.step simple).symm

/-- **The reference relation modulo the guarded extrusion is the canonical one.** -/
theorem reference_stepModulo_iff (allowed : List Token) {source target : Pattern} :
    StepModuloEquations (base allowed) language source target ↔ StepModulo (provider allowed) language source target :=
  (stepModuloEquations_iff_readAlike profile readAlike).trans (by
    simp only [StepModulo, StepModuloWith, OnePass.StepModulo, one_pass allowed, fixed_step allowed])

/-- **The finite frontier is exact for the reference relation**: it is empty exactly when the reference relation modulo
the equation has no step. -/
theorem reference_frontier_empty_iff {ambient : Nat} (allowed : List Token) (source : State ambient) :
    Mettapedia.OSLF.MeTTaIL.EquationFrontierBinderProfile.frontier allowed source = [] ↔
      ¬ ∃ target : Pattern, StepModulo (provider allowed) language source.pattern target := by
  rw [generated_frontier_empty_iff]
  exact not_congr (exists_congr fun _ => reference_stepModulo_iff allowed)

/-- **A revoked key blocks it**: with no key allowed, the tucked state has no step. -/
theorem reference_blocked :
    ¬ ∃ target : Pattern, StepModulo (provider []) language
      (State.pattern (⟨.tucked, 0, .permit⟩ : State 0)) target :=
  (reference_frontier_empty_iff [] _).mp (by decide +kernel)

#print axioms one_pass
#print axioms reference_stepModulo_iff
#print axioms reference_frontier_empty_iff
#print axioms reference_blocked



end Mettapedia.OSLF.Framework.ReferenceStepPremisedControls
