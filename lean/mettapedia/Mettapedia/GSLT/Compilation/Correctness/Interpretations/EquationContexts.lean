module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.InferredPaths
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StrictChecks
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.EquationImages

/-!
# Equations at a position of an open term

An equation between the images of two operators has to hold after
every typed substitution. A proof under a constructor or under a group
of binders keeps the indicated position and extends the caller's
substitution over exactly those binders.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open FormationSensitive (ContextFormation)
open IndCompiler.Contextual
open FamilyReading.Receiving (Column substitute_constructor)

variable {ds : Signature} {n m k : Nat} {e : Entry} {B : Program} {Δ : Context m}
    {Γ : Context n} {hs : List (Call ds n)} {σ : Assignment m n}

theorem Caller.extend (call : Caller e ds Δ Γ hs σ) {a : Term m}
    (ready : ContextFormation (rules e) (Δ.snoc a)) :
    Caller e ds (Δ.snoc a) (Γ.snoc (subst σ a)) (hs.map Call.weaken) (liftSub σ) := by
  have ctx := formed_snoc ready call.context call.args
  refine ⟨ctx,call.args.lift a,?_⟩
  have wkMor : FormationSensitive.CtxMor (rules e) Γ (Γ.snoc (subst σ a)) (renSub wk) := by
    intro i
    rw [subst_renSub]
    exact .var i.succ
  refine List.forall_mem_flatMap.mpr ?_
  intro c mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  have ok := Goal.specialize (q := Goal.judgment p)
    (List.forall_mem_flatMap.mp call.hypotheses p hp) ctx wkMor
  simpa only [Valid,Goal.atSub,Goal.requirements,Call.atSub,Call.weaken,subst_renSub] using ok

namespace OpenSearch

theorem under_context {x y : Endpoint m} {q : Sequent ds} {fs : List (Call ds m)}
    (part : under k Δ fs x y = some q) (ok : ContextFormation (rules e) q.context) :
    ContextFormation (rules e) Δ := by
  induction k generalizing m with
  | zero => cases part; exact ok
  | succ k ih =>
    obtain ⟨_,_,_,_,_,rfl,rfl,below⟩ := under_succ.mp part
    cases ih below with
    | snoc base => exact base

theorem under_instance {x y : Endpoint m} {q : Sequent ds} {fs : List (Call ds m)}
    (part : under k Δ fs x y = some q) (ok : ContextFormation (rules e) q.context)
    (call : Caller e ds Δ Γ hs σ) :
    ∃ (l : Nat) (Ξ : Context l) (ks : List (Call ds l)) (τ : Assignment q.depth l),
      Caller e ds q.context Ξ ks τ ∧
        under k Γ hs (x.atSub σ) (y.atSub σ) = some ⟨l,Ξ,ks,q.goal.atSub τ⟩ := by
  induction k generalizing m n with
  | zero =>
    cases part
    exact ⟨n,Γ,hs,σ,call,rfl⟩
  | succ k ih =>
    obtain ⟨A,C,D,u,v,rfl,rfl,below⟩ := under_succ.mp part
    have next := call.extend (under_context below ok)
    obtain ⟨l,Ξ,ks,τ,visit,opened⟩ := ih below next
    refine ⟨l,Ξ,ks,τ,visit,under_succ.mpr ⟨subst σ A,subst (liftSub σ) C,subst (liftSub σ) D,
      subst (liftSub σ) u,subst (liftSub σ) v,rfl,rfl,?_⟩⟩
    have same : Call.weaken (ds := ds) (n := n) = Call.atSub (renSub wk) := by
      funext p
      simp only [Call.weaken,Call.atSub,subst_renSub]
    rw [same] at opened
    exact opened

def Universal (B : Program) (Δ : Context m) (g : Goal B.root.judgments m) : Prop :=
  ∀ ⦃n : Nat⦄ {Γ : Context n} {hs : List (Call B.root.judgments n)} {σ : Assignment m n},
    Caller B.root.entry B.root.judgments Δ Γ hs σ →
    Established B ⟨n,Γ,hs,g.atSub σ⟩

private theorem from_position {q r : Query B.root} (clear : Column.distinct B.root)
    (ready : Typed B.root q) (inside : Column.Inside B.root q r) (inner : Established B r) :
    Established B q := by
  obtain ⟨typed,proof⟩ := inner
  obtain ⟨j,width,g⟩ := Column.permission clear inside
  refine ⟨ready,Program.closed_by_use ((B.congruence_iff .modulo ⟨_,ready⟩ ⟨_,typed⟩ j).mpr
    ⟨rfl,width,g⟩) ?_⟩
  intro p mem
  rw [List.mem_singleton.mp mem]
  exact proof

private theorem field_subst (c : Column) {x : Term m} {args : Assignment c.head.before.arity m}
    (read : unpack c.head x = some args) :
    unpack c.head (subst σ x) = some (fun i => subst σ (args i)) := by
  rw [← unpack_head _ _ _ read, substitute_constructor, unpack_apply]

private theorem column_specialize {q r : Query B.root} (clear : Column.distinct B.root)
    (ready : Valid B.root.entry (q.goal.requirements q.context))
    (scope : ContextFormation (rules B.root.entry) r.context)
    (part : Column.Inside B.root q r) (inner : Universal B r.context r.goal) :
    Universal B q.context q.goal := by
  cases part with
  | @binder m Γ hs a b x y =>
    intro n Δ ks σ call
    have proof := inner (call.extend scope)
    exact from_position clear (call.question ready) (.binder ..) proof
  | @field m Γ hs t x y c mem l r left right off k Ξ facts b u v opened =>
    intro n Δ ks σ call
    obtain ⟨d,Ω,ws,τ,extended,h⟩ := under_instance opened scope call
    refine from_position clear (call.question ready) ?_ (inner extended)
    refine .field _ _ _ _ _ c mem _ _ (field_subst c left) (field_subst c right)
      (erase_agrees fun i ne => congrArg (subst σ) (agree_off off i ne)) Ω ws
      (subst τ b) (subst τ u) (subst τ v) ?_
    simpa only [Endpoint.atSub,Goal.atSub,subst_comp] using h

theorem equation_context {t x y : Term m}
    (ready : Valid e ((Goal.equation t x y : Goal ds m).requirements Δ)) :
    ContextFormation (rules e) Δ := by
  simp only [Valid,Goal.requirements,List.forall_mem_cons,Check.answer,
    DependentFormation.answers_iff] at ready
  exact ready.2.1.context


/-- Use the requested equation itself to supply arguments of a rule.
A match only proposes a substitution. Formation, the complete
conclusion and all premises must still pass the ordinary test. -/
def instantiated (B : Program) (Δ : Context m) (rank : Nat) (q : Goal B.root.judgments m) :=
  (List.finRange B.root.source.sites.length).any fun i =>
    let r := B.root.atIndex i
    (FamilyReading.Receiving.Matching.goal r.conclusion q 0
      (fun _ : Fin r.size => (none : Option (Term m)))).any fun f =>
      fits B Δ rank (search B Δ [] rank) q ⟨i,fun x =>
        (f x).getD (if h : x.val < m then .var ⟨x.val,h⟩ else .const .anonymous)⟩

theorem instantiated_tree {q : Goal B.root.judgments m} (ok : instantiated B Δ k q) :
    RuleTree B Δ [] q := by
  obtain ⟨i,_,hit⟩ := List.any_eq_true.mp ok
  obtain ⟨_,_,pass⟩ := (Option.any_eq_true ..).mp hit
  exact fits_tree pass fun _ p => tree (sound p)

def byDeclaration (B : Program) (Δ : Context m) (rank : Nat) (t x y : Term m) :=
  instantiated B Δ rank (.equation t x y) || instantiated B Δ rank (.equation t y x) ||
    conversion B Δ [] rank t x y

theorem byDeclaration_tree {t x y : Term m} (ok : byDeclaration B Δ k t x y) :
    RuleTree B Δ [] (.equation t x y) := by
  simp only [byDeclaration,Bool.or_eq_true] at ok
  rcases ok with (a | b) | c
  · exact instantiated_tree a
  · exact .reverse (instantiated_tree b)
  · exact conversion_sound c


/-- Reading a formal function applied to its local variables suggests
a substitution. The test below checks the original applied body.
The proposal needs no principle of function extensionality. -/
def bodyPattern : {m : Nat} → Term m → Term m
  | _,.app f x => .app (bodyPattern f) (bodyPattern x)
  | m,.lam b =>
    let body := bodyPattern b
    match body with
    | .app f (.var i) =>
      if i.val = 0 then (FamilyReading.Receiving.Matching.outside m 1 f).getD (.lam body)
      else .lam body
    | _ => .lam body
  | _,t => t

def proposeBody (r : Scheme ds) (q : Goal ds m) : Option (Assignment r.size m) := do
  let .equation t x y := r.conclusion | none
  let f ← FamilyReading.Receiving.Matching.goal (.equation t (bodyPattern x) (bodyPattern y)) q 0
    (fun _ : Fin r.size => (none : Option (Term m)))
  return fun i => (f i).getD (if h : i.val < m then .var ⟨i.val,h⟩ else .const .anonymous)

def matchesLaw (k : Nat) (t x y : Term m) : Goal ds m → Bool
  | .equation a u v => agreesAt k a t && agreesAt k u x && agreesAt k v y
  | _ => false

def bodyLaw (B : Program) (Δ : Context m) (k : Nat) (t x y : Term m) :=
  (List.finRange B.root.source.sites.length).any fun i =>
    let r := B.root.atIndex i
    (proposeBody r (.equation t x y)).any fun args =>
      let goal := r.conclusion.atSub args
      matchesLaw k t x y goal && fits B Δ k (search B Δ [] k) goal ⟨i,args⟩

private theorem matching_sound {a : Goal B.root.judgments m} {t x y : Term m}
    (ready : Valid B.root.entry ((Goal.equation t x y : Goal B.root.judgments m).requirements Δ))
    (matched : matchesLaw k t x y a) (proof : Universal B Δ a) :
    Universal B Δ (.equation t x y) := by
  cases a with
  | equation b u v =>
    obtain ⟨⟨ty,l⟩,r⟩ := (by simpa only [matchesLaw,Bool.and_eq_true] using matched :
      (agreesAt k b t ∧ agreesAt k u x) ∧ agreesAt k v y)
    intro n Γ hs σ caller
    obtain ⟨typed,proved⟩ := proof caller
    let dest : B.Claim := ⟨_,caller.question ready⟩
    let src : B.Claim := ⟨_,typed⟩
    have same : Program.Shows src dest := by
      apply Display.agrees_complete B.root (fun _ => Iff.rfl)
        (ps := [(subst σ b,subst σ t),(subst σ u,subst σ x),(subst σ v,subst σ y)]) rfl
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨.computation ((agreesAt_sound ty).substitute σ),
        .computation ((agreesAt_sound l).substitute σ),.computation ((agreesAt_sound r).substitute σ)⟩
    obtain ⟨i,agree⟩ := same
    refine ⟨dest.property,Program.closed_by_use (use := .inr (.inr (.inl i,src)))
      (Program.display_iff.mpr agree) ?_⟩
    intro z mem
    rw [List.mem_singleton.mp mem]
    exact proved
  | _ => contradiction

theorem body_sound {t x y : Term m} (formed : B.root.Formed)
    (ready : Valid B.root.entry ((Goal.equation t x y : Goal B.root.judgments m).requirements Δ))
    (ok : bodyLaw B Δ k t x y) : Universal B Δ (.equation t x y) := by
  obtain ⟨i,_,hit⟩ := List.any_eq_true.mp ok
  obtain ⟨args,_,both⟩ := (Option.any_eq_true ..).mp hit
  obtain ⟨seen,rule⟩ := Bool.and_eq_true_iff.mp both
  refine matching_sound ready seen ?_
  intro n Γ hs σ caller
  exact (fits_tree rule (fun _ p => tree (sound p))).specialize formed caller (fun _ h => by cases h)

theorem body_either {t x y : Term m} (formed : B.root.Formed)
    (ready : Valid B.root.entry ((Goal.equation t x y : Goal B.root.judgments m).requirements Δ))
    (ok : bodyLaw B Δ k t x y || bodyLaw B Δ k t y x) : Universal B Δ (.equation t x y) := by
  rcases Bool.or_eq_true_iff.mp ok with forward | backward
  · exact body_sound formed ready forward
  have other : Valid B.root.entry ((Goal.equation t y x : Goal B.root.judgments m).requirements Δ) := by
    simp only [Valid,Goal.requirements,List.forall_mem_cons] at ready ⊢
    tauto
  intro n Γ hs σ caller
  obtain ⟨l,r,law⟩ := Established.equation.mp (body_sound formed other backward caller)
  exact Established.equation.mpr ⟨r,l,.symm _ _ law⟩

/-- The immediate children come from the same declared fields as in
the stage itself. A lambda always opens at zero. -/
def contextual (B : Program) (rank : Nat) : Nat → Query B.root → Bool
  | fuel, q =>
    match q.goal with
    | .equation t x y =>
        (resolveChecks B.root.entry (q.goal.requirements q.context) rank).isSome &&
          (byDeclaration B q.context rank t x y ||
            (bodyLaw B q.context rank t x y || bodyLaw B q.context rank t y x) ||
            match fuel with
            | 0 => false
            | d+1 => Column.distinct B.root && (List.range (rank+1)).any fun i =>
                (equationColumn B.root i q).any fun r => contextual B rank d r.2)
    | _ => false
termination_by fuel _ => fuel

theorem contextual_sound {r : Nat} {q : Query B.root} (formed : B.root.Formed)
    (ok : contextual B r k q) :
    ContextFormation (rules B.root.entry) q.context ∧ Universal B q.context q.goal := by
  induction k using Nat.strong_induction_on generalizing q with
  | ind k ih =>
    cases k <;> rw [contextual] at ok
    all_goals
      split at ok <;> try contradiction
      rename_i t x y full
      obtain ⟨valid,rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨_,checked⟩ := Option.isSome_iff_exists.mp valid
      have ready := (replay_iff ..).mp ⟨_,resolves _ _ checked⟩
      constructor
      · rw [full] at ready
        exact equation_context ready
      rcases Bool.or_eq_true_iff.mp rest with root | inside
      · rw [full]
        rcases Bool.or_eq_true_iff.mp root with direct | body
        case inr =>
          rw [full] at ready
          exact body_either formed ready body
        intro n Γ hs σ caller
        exact (byDeclaration_tree direct).specialize formed caller (fun _ bad => by cases bad)
      first
      | contradiction
      | obtain ⟨clear,which⟩ := Bool.and_eq_true_iff.mp inside
        obtain ⟨i,_,hit⟩ := List.any_eq_true.mp which
        obtain ⟨⟨w,z⟩,found,pass⟩ := (Option.any_eq_true ..).mp hit
        obtain ⟨scope,prior⟩ := ih _ (Nat.lt_succ_self _) pass
        exact column_specialize clear ready scope (Column.inside_column found) prior


/-- Operator substitutions create applications of abstractions. The
computed terms are proposals. Both reductions and the typing of the
original question are checked in the formal context. -/
def displayedLaw (B : Program) (Δ : Context m) (k : Nat) (t x y : Term m) :=
  let u := DependentFormation.Standard.choices.normalize k x
  let v := DependentFormation.Standard.choices.normalize k y
  decide (x ≠ u ∨ y ≠ v) &&
    matchesLaw (ds := B.root.judgments) k t x y (.equation t u v) &&
    (resolveChecks B.root.entry ((Goal.equation t x y : Goal B.root.judgments m).requirements Δ) k).isSome &&
    contextual B k k ⟨_,Δ,[],.equation t u v⟩

theorem displayed_law {t x y : Term m} (formed : B.root.Formed)
    (ok : displayedLaw B Δ k t x y) : Universal B Δ (.equation t x y) := by
  simp only [displayedLaw,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨_,compare⟩,valid⟩,reduced⟩ := ok
  obtain ⟨_,checked⟩ := Option.isSome_iff_exists.mp valid
  have ready := (replay_iff ..).mp ⟨_,resolves _ _ checked⟩
  exact matching_sound ready compare (contextual_sound formed reduced).2

/-- Equality at formal arguments, stable under instantiation. -/
def formalLaw (B : Program) (Δ : Context m) (k : Nat) (t x y : Term m) :=
  byDeclaration B Δ k t x y || displayedLaw B Δ k t x y || contextual B k k ⟨_,Δ,[],.equation t x y⟩

theorem formal_law {t x y : Term m} (formed : B.root.Formed)
    (ok : formalLaw B Δ k t x y) : Universal B Δ (.equation t x y) := by
  simp only [formalLaw,Bool.or_eq_true] at ok
  rcases ok with (base | shown) | placed
  · intro n Γ hs σ call
    exact (byDeclaration_tree base).specialize formed call (fun _ bad => by cases bad)
  · exact displayed_law formed shown
  · exact (contextual_sound formed placed).2

#print axioms formal_law

end OpenSearch
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
