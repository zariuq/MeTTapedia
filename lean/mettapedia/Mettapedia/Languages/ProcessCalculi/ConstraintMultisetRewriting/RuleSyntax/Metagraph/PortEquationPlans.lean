module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.SharedPortSkeleton
public import Mettapedia.Logic.LP.StandardizeApart
public import Mettapedia.Logic.LP.ConjunctiveUnification

/-! # Lowering joint part queries to existing first-order unification
Auxiliary variables name source occurrence addresses. They are disjoint
from rule and caller variables. One constructor equation per distinct
parent supplies *all* its child ports. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortEquationPlans
open Mettapedia.Logic.LP PrincipalPart JointPartRequests SharedPortSkeleton
variable {σ : LPSignature} {O : Type}

abbrev Sig (σ : LPSignature) (O : Type) := σ.withVars (σ.vars ⊕ Addr O)
abbrev Eqn (σ : LPSignature) := Term σ × Term σ
def lift (t : Term σ) : Term (Sig σ O) := t.renameVars Sum.inl
def slot (a : Addr O) : Term (Sig σ O) := .var (.inr a)
def headEq (a : Addr O) (f : σ.functionSymbols) : Eqn (Sig σ O) :=
  (slot a,.app f (fun j => slot (child a j.val)))

def lifted (k : Knowledge σ) : Knowledge (Sig σ O) := k.map (fun (t,u) => (lift t,lift u))
def endpoints (w : World σ O) (q : Request σ O) : Knowledge (Sig σ O) :=
  match w q.occurrence with
  | none => []
  | some t => [(slot (q.occurrence,[]),lift t),(slot (q.occurrence,q.path),lift q.wanted)]

def options [DecidableEq O] (fs : List σ.functionSymbols) (ns : List (Edge O)) (a : Addr O) :=
  (fs.filter (fun f => ns.all (fun e => e.1 != a || decide (e.2 < σ.functionArity f)))).map (headEq a)

theorem mem_options [DecidableEq O] (fs : List σ.functionSymbols) (ns : List (Edge O))
    (a : Addr O) (e : Eqn (Sig σ O)) :
    e ∈ options fs ns a ↔ ∃ f ∈ fs, (∀ i, (a,i) ∈ ns → i < σ.functionArity f) ∧ headEq a f = e := by
  simp only [options,List.mem_map,List.mem_filter,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq]
  constructor
  · rintro ⟨f,⟨listed,fit⟩,eq⟩
    exact ⟨f,listed,fun i h => (fit (a,i) h).resolve_left (by simp),eq⟩
  · rintro ⟨f,listed,fit,eq⟩
    refine ⟨f,⟨listed,?_⟩,eq⟩
    rintro ⟨b,i⟩ h; by_cases same : b = a
    · subst b; exact Or.inr (fit i h)
    · exact Or.inl same

/-- Finite product of local choices. Repeated occurrences of a value in
a menu do not change existence, but may change enumeration cost. -/
def choices {X E : Type} (menu : X → List E) : List X → List (List E)
  | [] => [[]]
  | x::xs => (menu x).flatMap fun e => (choices menu xs).map (e :: ·)

theorem choice_models {X E : Type} (menu : X → List E) (P : E → Prop) (xs : List X) :
    (∃ es ∈ choices menu xs, ∀ e ∈ es, P e) ↔ ∀ x ∈ xs, ∃ e ∈ menu x, P e := by
  induction xs with
  | nil => simp [choices]
  | cons x xs ih =>
    constructor
    · rintro ⟨es,mem,ok⟩
      obtain ⟨e,haveE,ms⟩ := List.mem_flatMap.mp mem
      obtain ⟨ys,haveYs,rfl⟩ := List.mem_map.mp ms
      have tail := ih.mp ⟨ys,haveYs,fun z m => ok z (.tail _ m)⟩
      intro z h; rcases List.mem_cons.mp h with rfl | m
      · exact ⟨e,haveE,ok e (.head _)⟩
      · exact tail z m
    · intro ok
      obtain ⟨e,haveE,good⟩ := ok x (.head _)
      obtain ⟨ys,haveYs,tail⟩ := ih.mpr (fun z m => ok z (.tail _ m))
      exact ⟨e::ys,List.mem_flatMap.mpr ⟨e,haveE,List.mem_map.mpr ⟨ys,haveYs,rfl⟩⟩,
        fun z h => (List.mem_cons.mp h).elim (fun eq => eq ▸ good) (tail z)⟩

def parents [DecidableEq O] (ns : List (Edge O)) := (ns.map Prod.fst).dedup

def branches [DecidableEq O] (fs : Addr O → List σ.functionSymbols) (ns : List (Edge O)) :=
  choices (fun a => options (fs a) ns a) (parents ns)

/-- Exact model condition for the constructor branch of a lowering, not
just soundness of one arbitrarily chosen shape. -/
theorem branch_models [DecidableEq O] (fs : Addr O → List σ.functionSymbols) (ns : List (Edge O))
    (μ : Subst (Sig σ O)) :
    (∃ es ∈ branches fs ns, Unifies μ es) ↔
      ∀ a ∈ parents ns, ∃ f ∈ fs a, (∀ i, (a,i) ∈ ns → i < σ.functionArity f) ∧
        μ (.inr a) = .app f (fun j => μ (.inr (child a j.val))) := by
  rw [branches,show (∃ es ∈ choices (fun a => options (fs a) ns a) (parents ns), Unifies μ es) ↔ _ from
    choice_models _ (fun (e : Eqn (Sig σ O)) => μ.applyTerm e.1 = μ.applyTerm e.2) _]
  constructor
  · intro h a mem
    obtain ⟨e,opt,yes⟩ := h a mem
    obtain ⟨f,listed,fit,rfl⟩ := (mem_options ..).mp opt
    exact ⟨f,listed,fit,yes⟩
  · intro h a mem
    obtain ⟨f,listed,fit,yes⟩ := h a mem
    exact ⟨headEq a f,(mem_options ..).mpr ⟨f,listed,fit,rfl⟩,yes⟩

theorem parent_mem [DecidableEq O] {a : Addr O} {i} {ns : List (Edge O)} (h : (a,i) ∈ ns) :
    a ∈ parents ns := by simp [parents,List.mem_map]; exact ⟨_,h⟩

theorem base_models (w : World σ O) (qs : List (Request σ O)) (k : Knowledge σ)
    (μ : Subst (Sig σ O)) (live : ∀ q ∈ qs, (w q.occurrence).isSome = true) :
    Unifies μ (lifted k ++ qs.flatMap (endpoints w)) ↔
      (∀ e ∈ k, μ.applyTerm (lift e.1) = μ.applyTerm (lift e.2)) ∧
      ∀ q ∈ qs, ∃ t, w q.occurrence = some t ∧
        μ (.inr (q.occurrence,[])) = μ.applyTerm (lift t) ∧
        μ (.inr (q.occurrence,q.path)) = μ.applyTerm (lift q.wanted) := by
  rw [ConjunctiveUnification.unifies_append]
  constructor
  · rintro ⟨old,rest⟩
    refine ⟨fun e mem => old _ (List.mem_map_of_mem mem),?_⟩
    intro q mem
    obtain ⟨t,here⟩ := Option.isSome_iff_exists.mp (live q mem)
    have atQ := fun e (m : e ∈ endpoints w q) => rest e (List.mem_flatMap.mpr ⟨q,mem,m⟩)
    exact ⟨t,here,atQ (slot (q.occurrence,[]),lift t) (by simp [endpoints,here]),
      atQ (slot (q.occurrence,q.path),lift q.wanted) (by simp [endpoints,here])⟩
  · rintro ⟨old,atQ⟩
    constructor
    · intro e mem
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp mem; exact old p h
    · intro e mem
      obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp mem
      obtain ⟨t,here,root,leaf⟩ := atQ q hq
      simp only [endpoints,here,List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl <;> assumption

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortEquationPlans
