module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StableGuards

/-!
# Specializing the open judgments in an interpretation of a rule

The caller supplies one typed substitution. It is shared by the rule
conclusion and all its premises. Repetition and permutation of arguments
are ordinary context morphisms. The caller's hypotheses are checked in
their own telescope, which can be larger than the formal telescope.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open FormationSensitive (ContextFormation)
open FamilyReading.Receiving (ActionOf)
open IndCompiler.Contextual (Program)

variable {ds : Signature} {k m n : Nat} {e : Entry} {Δ : Context m} {Γ : Context n}
    {σ : Assignment m n}

theorem Goal.specialize_twice (g : Goal ds k) (τ : Assignment k m) (σ : Assignment m n) :
    (g.atSub τ).atSub σ = g.atSub (fun i => subst σ (τ i)) := by
  cases g <;> simp only [Goal.atSub,Endpoint.atSub,Call.atSub,subst_comp]

theorem formed_snoc {a : Term m}
    (before : ContextFormation (rules e) (Δ.snoc a))
    (scope : ContextFormation (rules e) Γ) (args : FormationSensitive.CtxMor (rules e) Δ Γ σ) :
    ContextFormation (rules e) (Γ.snoc (subst σ a)) := by
  cases before with
  | snoc _ typed sort => exact .snoc scope (typed.substitute args) sort

theorem Endpoint.specialize {x : Endpoint m} (ok : Valid e (x.requirements Δ))
    (scope : ContextFormation (rules e) Γ) (args : FormationSensitive.CtxMor (rules e) Δ Γ σ) :
    Valid e ((x.atSub σ).requirements Γ) := by
  obtain ⟨type,_,value⟩ := (Endpoint.checked e Δ x).mp ((replay_iff ..).mpr ok)
  exact (replay_iff ..).mp ((Endpoint.checked e Γ _).mpr
    ⟨formed_snoc type scope args,scope,value.substitute args⟩)

theorem Goal.specialize {q : Goal ds m}
    (ok : Valid e (q.requirements Δ)) (scope : ContextFormation (rules e) Γ)
    (args : FormationSensitive.CtxMor (rules e) Δ Γ σ) : Valid e ((q.atSub σ).requirements Γ) := by
  cases q with
  | judgment q =>
    exact (slots_iff _ _ _ _).mpr
      ⟨scope,typedSubstitution ((slots_iff _ _ _ _).mp ok).2 args⟩
  | step a b | path a b | absent a b =>
    obtain ⟨first,last⟩ := List.forall_mem_append.mp ok
    exact List.forall_mem_append.mpr
      ⟨Endpoint.specialize (x := a) first scope args,Endpoint.specialize (x := b) last scope args⟩
  | equation a x y | apart a x y =>
    simp only [Valid,Goal.requirements,Goal.atSub,List.forall_mem_cons,Check.answer,
      DependentFormation.answers_iff,List.not_mem_nil,false_implies,implies_true,and_true] at ok ⊢
    exact ⟨formed_snoc ok.1 scope args,⟨scope,ok.2.1.typing.substitute args⟩,
      ⟨scope,ok.2.2.typing.substitute args⟩⟩

/-- All the displayed assumptions of a caller, in the order received. -/
structure Caller (e : Entry) (ds : Signature) (Δ : Context m) (Γ : Context n)
    (hs : List (Call ds n)) (σ : Assignment m n) : Prop where
  context : ContextFormation (rules e) Γ
  args : FormationSensitive.CtxMor (rules e) Δ Γ σ
  hypotheses : Valid e (hs.flatMap (Call.requirements Γ))

namespace Caller

variable {hs : List (Call ds n)}

theorem supplied {r : Scheme ds} {σ : Assignment r.size n} {D : Sequent ds → Prop}
    (use : Tasks.Holds e D (applyAt r Γ hs σ).obligations) :
    Caller e ds r.telescope Γ hs σ := by
  obtain ⟨both,_⟩ := List.forall_mem_append.mp use.2.1
  obtain ⟨slots,fields⟩ := List.forall_mem_append.mp both
  obtain ⟨context,typed⟩ := (slots_iff _ _ _ _).mp slots
  exact ⟨context,typed,(List.forall_mem_append.mp fields).1⟩

theorem compose (call : Caller e ds Δ Γ hs σ) {Ξ : Context k} {τ : Assignment k m}
    (first : FormationSensitive.CtxMor (rules e) Ξ Δ τ) :
    Caller e ds Ξ Γ hs (fun i => subst σ (τ i)) :=
  ⟨call.context,typedSubstitution first call.args,call.hypotheses⟩

theorem question (call : Caller e ds Δ Γ hs σ) {g : Goal ds m}
    (formed : Valid e (g.requirements Δ)) :
    Valid e (Sequent.mk n Γ hs (g.atSub σ)).requirements :=
  List.forall_mem_append.mpr ⟨call.hypotheses,Goal.specialize formed call.context call.args⟩

variable {A B : Program}

theorem mapped (a : ActionOf A B) {hs : List (Call A.root.judgments n)}
    (call : Caller A.root.entry A.root.judgments Δ Γ hs σ) :
    Caller B.root.entry B.root.judgments (ConstantExpansion.expandCtx a.val.symbols Δ)
      (ConstantExpansion.expandCtx a.val.symbols Γ) (hs.map a.val.call) (a.val.arguments σ) :=
  ⟨a.property.constants.context call.context,
    a.property.constants.contextMorphism call.args,a.property.assumptions call.hypotheses⟩

end Caller

/-- For a structural guard which leaves its operands intact, the
pre- and post-application checks agree. Retain both occurrences. -/
def formalAsk (p : Goal ds m) : Branch ds m := fun σ Γ hs =>
  let q := Sequent.mk _ Γ hs (p.atSub σ)
  let extra := if structural p then q.requirements else []
  Tasks.mk (q.requirements ++ extra) [q] []

theorem formalAsk_checks (p : Goal ds m) (σ : Assignment m n)
    (Γ : Context n) (hs : List (Call ds n)) :
    Valid e (formalAsk p σ Γ hs).checks ↔ Valid e (Sequent.mk _ Γ hs (p.atSub σ)).requirements := by
  simp only [formalAsk,Valid,List.forall_mem_append]
  split <;> simp

/-- A list of open premises. The equalities used by the checker are
equalities of the actual goals, including their sorts. -/
def requests (ps : List (Goal ds m)) : Branch ds m := together (ps.map formalAsk)

theorem requests_hold (ps : List (Goal ds m)) {hs : List (Call ds n)}
    {D : Sequent ds → Prop} :
    Tasks.Holds e D (requests ps σ Γ hs) ↔
      ∀ p ∈ ps, Valid e (Sequent.mk n Γ hs (p.atSub σ)).requirements ∧
        D ⟨n,Γ,hs,p.atSub σ⟩ := by
  unfold requests together
  rw [Tasks.holds_all]
  simp only [List.forall_mem_map,Tasks.Holds,formalAsk_checks]
  simp [formalAsk]

theorem requirements_at_ids (g : Goal ds m) : g.atSub ids = g := by
  cases g <;> simp [Goal.atSub,Endpoint.atSub,Call.atSub,subst_ids]

/-- The order on the supplied list is the order in the declaration. -/
def HasRequests (r : Scheme ds) (ps : List (Goal ds r.size)) : Prop :=
  ∀ {n} (τ : Assignment r.size n) (Ξ : Context n) (ks : List (Call ds n)),
    r.premises τ Ξ ks = requests ps τ Ξ ks

theorem HasRequests.formation {r : Scheme ds} {ps : List (Goal ds r.size)}
    (ordered : HasRequests r ps) (ok : Valid e r.formation) :
    Valid e (r.conclusion.requirements r.telescope) ∧
    ∀ q ∈ ps, Valid e (q.requirements r.telescope) := by
  unfold Scheme.formation applyAt at ok
  simp only [ordered ids r.telescope [],requirements_at_ids,Sequent.requirements,
    List.flatMap_nil,List.nil_append] at ok
  obtain ⟨both,rest⟩ := List.forall_mem_append.mp ok
  refine ⟨(List.forall_mem_append.mp both).2,?_⟩
  intro q hq
  have item := (List.forall_mem_flatMap.mp rest) (formalAsk q ids r.telescope [])
    (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨q,hq,rfl⟩,rfl⟩)
  simpa only [requirements_at_ids,Sequent.requirements,List.flatMap_nil,List.nil_append]
    using (formalAsk_checks q ids r.telescope [] (e := e)).mp item

theorem HasRequests.children {r : Scheme ds} {ps : List (Goal ds r.size)}
    {σ : Assignment r.size n} {hs : List (Call ds n)} {D : Sequent ds → Prop}
    (ordered : HasRequests r ps) (use : Tasks.Holds e D (applyAt r Γ hs σ).obligations) :
    ∀ p ∈ ps, D ⟨_,Γ,hs,p.atSub σ⟩ := by
  intro p member
  apply use.2.2
  simp only [applyAt,ordered σ Γ hs,requests,together,Tasks.all,List.mem_flatMap,List.mem_map]
  exact ⟨_,⟨_,⟨p,member,rfl⟩,rfl⟩,List.mem_singleton.mpr rfl⟩

theorem HasRequests.instantiate {r : Scheme ds} {ps : List (Goal ds r.size)}
    {σ : Assignment r.size n} {hs : List (Call ds n)} {D : Sequent ds → Prop}
    (ordered : HasRequests r ps) (ok : Valid e r.formation)
    (call : Caller e ds r.telescope Γ hs σ)
    (available : ∀ p ∈ ps, D ⟨_,Γ,hs,p.atSub σ⟩) :
    Tasks.Holds e D (applyAt r Γ hs σ).obligations := by
  obtain ⟨goal,formed⟩ := ordered.formation ok
  have ready := (requests_hold ps (σ := σ) (Γ := Γ) (hs := hs) (e := e) (D := D)).mpr
    (fun p member => ⟨call.question (formed p member),available p member⟩)
  simp only [applyAt,ordered σ Γ hs,Tasks.Holds]
  exact ⟨ready.1,List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
    ⟨(slots_iff ..).mpr ⟨call.context,call.args⟩,call.question goal⟩,ready.2.1⟩,ready.2.2⟩

#print axioms Goal.specialize
#print axioms HasRequests.instantiate

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
