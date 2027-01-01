module

public import Mettapedia.GSLT.Compilation.Correctness.PrincipalApplications

/-!
# Recovering the dependent boundary of an observed application

A declaration contributes one grammatical result category. Reduction
preserves the shape of an already readable type. Consequently two
readable displays related by conversion or cumulativity have the same
shape in the registered calculus. An occurrence at a visible operation
can use its own declaration to supply the full dependent result.

For an object step, compute both boundary types from its terms. The
machine then exhibits the same proof at these types, independently of
any earlier choice of types having the same grammatical categories.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Objects

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern TypeExpr)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConversionCoherence (StepStar stepStar_head_shape)

variable {n : Nat} {e : Entry} {x y : Term n} {u w : TypeExpr}

private theorem spine_step {v} (h : rigid x = some v)
    (step : StepCore (rules e).computation (rules e).headEq x y) :
    rigid y = some v := by
  induction step generalizing v with
  | root bad => contradiction
  | congAppFun _ ih =>
    obtain ⟨_,found,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [rigid,ih found]
    rfl
  | congAppArg => exact h
  | _ => contradiction

theorem shape_step (h : shape e x = some u)
    (step : StepCore (rules e).computation (rules e).headEq x y) :
    shape e y = some u := by
  induction step generalizing u with
  | root bad => contradiction
  | congAppFun inner _ =>
    rw [shape] at h ⊢
    obtain ⟨v,head,tail⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨v,spine_step head inner,tail⟩
  | congAppArg _ ih =>
    rw [shape] at h ⊢
    obtain ⟨⟨c,k⟩,head,tail⟩ := Option.bind_eq_some_iff.mp h
    refine Option.bind_eq_some_iff.mpr ⟨(c,k),head,?_⟩
    cases t : container c with
    | none => simpa only [t] using tail
    | some kind =>
      simp only [t,bind,Option.bind_eq_some_iff] at tail ⊢
      obtain ⟨x,yes,a,ok,last⟩ := tail
      exact ⟨x,yes,a,ih ok,last⟩
  | congPiDom _ ih =>
    simp only [shape,bind,Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a,ok,rest⟩ := h
    exact ⟨a,ih ok,rest⟩
  | congPiCod _ ih =>
    simp only [shape,bind,Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a,ok,b,found,rest⟩ := h
    exact ⟨a,ok,b,ih found,rest⟩
  | _ => contradiction

private theorem shape_star (h : shape e x = some u) (steps : StepStar (rules e) x y) :
    shape e y = some u := by
  induction steps with
  | refl => exact h
  | tail _ step ih => exact shape_step ih step

/-- A readable shape excludes any adjustment through a universe
head. Conversion may still change indices by computation. -/
theorem shape_adjustment (h : shape e x = some u) (ok : shape e y = some w)
    (adjust : TypeAdjustment (rules e) x y) : u = w := by
  have join : ConversionCoherence.ChurchRosser (rules e) :=
    EmptyRootConversion.churchRosser (rules e) rfl LevelTower.headEq_symmetric
  have preserve : ∀ {s t : Term n}, TypeAdjustment (rules e) s t →
      Conv (rules e).headEq x s (rules e).computation →
      Conv (rules e).headEq x t (rules e).computation := by
    intro s t path
    induction path with
    | refl => exact id
    | conversion eq => exact fun same => .trans _ _ _ same eq
    | cumulative =>
      intro same
      obtain ⟨_,left,right⟩ := join same
      obtain ⟨_,rfl⟩ := stepStar_head_shape (EmptyRootConversion.rootPiHeadNeutral _ rfl) right
      have impossible := shape_star h left
      contradiction
    | trans _ _ left right => exact fun same => right (left same)
  obtain ⟨_,first,last⟩ := join (preserve adjust (.refl _))
  exact Option.some.inj ((shape_star h first).symm.trans (shape_star ok last))

#print axioms shape_adjustment

variable {L : Language} {g host : LanguageDef.Source} {Γ : Context n} {f : String} {xs : List Pattern}
  {i : ConstructorNames.Interpretation}

/-- Quantification over all possible displays of a grammatical type
can be eliminated for a complete application of a visible operation. -/
theorem inhabits_iff (grammar : complete L.entry g = .ok host)
    (formed : DependentJudgments.Formed L) (ordinary : f ≠ Pattern.evalHead)
    (named : ConstructorNames.lookup L.entry.view .operation f = some i) :
    Inhabits L.entry Γ (.apply f xs) u ↔
      ∃ a, principal L.entry n (.apply f xs) = some a ∧ shape L.entry a = some u ∧
        Admissible L.entry Γ (.apply f xs) a := by
  constructor
  · rintro ⟨b,display,yes⟩
    obtain ⟨x⟩ := (formed_iff ..).mpr yes
    obtain ⟨_,_,_,_,σ,seen,_,_,_,sort,_⟩ := Formed.declared g grammar formed x ordinary named
    have result : principal L.entry n (.apply f xs) = some (subst σ i.before.result) :=
      principal_iff.mpr ⟨i,σ,by simp [head,ordinary,constructor,named],seen,rfl⟩
    obtain ⟨typed,adjust⟩ := recover formed result yes
    exact ⟨_,result,sort.trans (congrArg some (shape_adjustment sort display adjust)),typed⟩
  · rintro ⟨a,_,seen,yes⟩
    exact ⟨a,seen,yes⟩

#print axioms inhabits_iff

open Control.FairOccurrenceEnumeration (Enumerates)

/-- Select the result category before requesting any arguments. When
the declaration has a readable shape, substitution cannot change it.
Only a result with an unknown shape calls for an instance comparison. -/
def generateAt (e : Entry) (Γ : Context n) (f : String) (u : TypeExpr)
    (suggest : Term n → List Pattern) (fuel rank : Nat) : List (List Pattern) :=
  match head e f with
  | none => []
  | some op =>
    match shape e op.before.result with
    | some category =>
      if category = u then
        (Arguments.arguments e Γ op.before.arguments suggest (Pattern.isGroundAt n) fuel rank).map Prod.fst
      else []
    | none =>
      (generate e Γ f suggest fuel rank).filterMap fun (xs,a) =>
        if shape e a = some u then some xs else none

/-- At every rank the specialized generator keeps exactly the original
choices, with their order and multiplicity. -/
theorem generateAt_eq (e : Entry) (Γ : Context n) (f : String) (u : TypeExpr)
    (suggest : Term n → List Pattern) (fuel rank : Nat) :
    generateAt e Γ f u suggest fuel rank =
      (generate e Γ f suggest fuel rank).filterMap fun (xs,a) =>
        if shape e a = some u then some xs else none := by
  unfold generateAt generate
  cases found : head e f with
  | none => rfl
  | some op =>
    cases seen : shape e op.before.result with
    | none => simp only [seen]
    | some cat =>
      simp only [seen]
      generalize Arguments.arguments e Γ op.before.arguments suggest (Pattern.isGroundAt n) fuel rank = args
      induction args with
      | nil => simp
      | cons arg tail ih =>
        rcases arg with ⟨xs,σ⟩
        have fixed := shape_subst e seen σ
        by_cases hit : cat = u <;> simp [hit,fixed] at ih ⊢ <;> exact ih

#print axioms generateAt_eq

/-- For a visible operation in a completed grammar the result category
is known before supplying a single field. At any other category the
generator returns immediately. At this one it needs only the fields. -/
theorem generateAt_declared (grammar : complete e g = .ok host)
    (ordinary : f ≠ Pattern.evalHead)
    (named : ConstructorNames.lookup e.view .operation f = some i) (Γ : Context n) :
    ∃ p ∈ host.terms, p.label = f ∧ ∀ u suggest fuel rank,
      generateAt e Γ f u suggest fuel rank =
        if TypeExpr.base p.category = u then
          (Arguments.arguments e Γ i.before.arguments suggest (Pattern.isGroundAt n) fuel rank).map Prod.fst
        else [] := by
  obtain ⟨hit,active,op,label⟩ := ConstructorNames.available named
  obtain ⟨p,mem,decl,read,same⟩ := operation _ _ grammar hit (by simp [fields,active,op])
  simp only [profile, Prod.mk.injEq] at same
  obtain ⟨name,cat,_⟩ := same
  obtain ⟨tag,fixed⟩ : decl.label = i.source.label ∧
      shape e i.before.result = some (.base decl.category) := by
    unfold production at read
    cases observed : shape e i.before.result with
    | none => simp [observed] at read
    | some t =>
      cases t <;> simp [observed,bind,pure,Option.bind_eq_some_iff] at read
      obtain ⟨_,_,_,_,rfl⟩ := read
      exact ⟨rfl,rfl⟩
  refine ⟨p,mem,name.trans (tag.trans label),?_⟩
  intro u suggest fuel rank
  simp only [generateAt, show head e f = some i by simp [head,ordinary,constructor,named],fixed,cat]

#print axioms generateAt_declared

theorem generateAt_exact (grammar : complete L.entry g = .ok host)
    (formed : DependentJudgments.Formed L) (ordinary : f ≠ Pattern.evalHead)
    (named : ConstructorNames.lookup L.entry.view .operation f = some i)
    (Γ : Context n) (u : TypeExpr) (suggest : Term n → List Pattern) (fuel : Nat) :
    Enumerates (generateAt L.entry Γ f u suggest fuel)
      (fun ys => Inhabits L.entry Γ (.apply f ys) u) := by
  have gen := generate_exact formed Γ f suggest fuel
  constructor
  · intro rank ys accepted
    rw [generateAt_eq] at accepted
    obtain ⟨⟨xs,a⟩,inside,result⟩ := List.mem_filterMap.mp accepted
    change (if shape L.entry a = some u then some xs else none) = some ys at result
    split at result
    · obtain rfl := Option.some.inj result
      exact ⟨a,by assumption,(gen.sound rank _ inside).2⟩
    · contradiction
  · intro ys yes
    obtain ⟨a,found,ok,typed⟩ := (inhabits_iff grammar formed ordinary named).mp yes
    obtain ⟨k,seen⟩ := gen.complete (ys,a) ⟨found,typed⟩
    refine ⟨k,fun rank le => ?_⟩
    rw [generateAt_eq]
    exact List.mem_filterMap.mpr ⟨(ys,a),seen rank le,by simp [ok]⟩

#print axioms generateAt_exact

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Objects

namespace Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading.ObjectProgram

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open DependentJudgments
open ModuleGrammar (Files)

variable {files : Files Atom} {r : Reading files} {γ : r.Caller} {a b : Term γ.depth}
  (p : r.ObjectProgram) (q : r.Boundary γ a b) (env : Engine.RelationEnv)
  (domain : Objects.Domain) (v : r.Supply γ)
  {f g : String} {xs ys : List Pattern} {w : Witness} {data : List p.Offer}
  {i j : ConstructorNames.Interpretation}

/-- A completed step synthesizes its own dependent boundary. The original
request fixes only the grammatical categories used by the inner machine.
The event uses the indices read from the two actual applications. -/
theorem synthesize (h : Objects.Advice)
    (src : f ≠ Pattern.evalHead) (tgt : g ≠ Pattern.evalHead)
    (first : ConstructorNames.lookup r.language.entry.view .operation f = some i)
    (last : ConstructorNames.lookup r.language.entry.view .operation g = some j)
    (ran : p.Executed q env domain v (.apply f xs) w (.apply g ys) data) :
    ∃ (a' b' : Term γ.depth) (q' : r.Boundary γ a' b'),
      Objects.principal r.language.entry γ.depth (.apply f xs) = some a' ∧
      Objects.principal r.language.entry γ.depth (.apply g ys) = some b' ∧
      r.boundary γ a' b' = some q' ∧
      q'.context = q.context ∧ q'.input = q.input ∧ q'.output = q.output ∧
      ∃ z : p.Event q' env domain v (.apply f xs),
        z.proof = w ∧ z.target = .apply g ys ∧ z.data = data ∧
        ∃ k n, ∀ m ≥ n, z ∈ p.moves q' env domain v h z.input
          (fun cs => (Listing.receipts cs).atRank k) m := by
  obtain ⟨_,_,grammar⟩ := p.written
  obtain ⟨left,right⟩ := p.executed_inhabits q env domain v ran
  obtain ⟨a',le,ls,_⟩ := (Objects.inhabits_iff grammar v.ready.1 src first).mp left
  obtain ⟨b',re,rs,_⟩ := (Objects.inhabits_iff grammar v.ready.1 tgt last).mp right
  let q' : r.Boundary γ a' b' := ⟨q.context,q.input,q.output,q.given,ls,rs⟩
  exact ⟨a',b',q',le,re,r.boundary_read γ a' b' q',rfl,rfl,rfl,
    (p.principal_moves q' env domain v h le re).mp ran⟩

#print axioms synthesize

end Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading.ObjectProgram
