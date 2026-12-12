module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrincipalPortWaiting
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortConstructorSupport
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortPossibility

/-! # Exact first-order waiting without listing the signature
For an unreachable constructor port a provider may decline, provided
that no legal head has that port. Otherwise it returns *one* legal head
that supports it. The branch search needs neither a global maximum arity
nor a catalogue of every name of any arity. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FinitePortWaiting
open Mettapedia.Logic.LP ConjunctiveUnification PrincipalPart JointPartRequests SharedPortSkeleton
variable {σ : LPSignature} {O : Type}

/-- Interface of a constructor-availability decision, not write authority. -/
structure Supply (σ : LPSignature) where
  head : Nat → Option σ.functionSymbols
  enough : ∀ i f, head i = some f → i < σ.functionArity f
  absent : ∀ i, head i = none → ∀ f, σ.functionArity f ≤ i

/-- A finite index need cover ports, not constructor identities. The
input supplies all literal head names that must be preserved. -/
def fromIndex (fs : List σ.functionSymbols) (cover : PortPossibility.Covers fs) : Supply σ where
  head i := fs.find? (fun f => decide (i < σ.functionArity f))
  enough i f got := of_decide_eq_true (List.find?_some (p := fun g => decide (i < σ.functionArity g)) got)
  absent i miss f := by
    by_contra no
    obtain ⟨g,inside,bound⟩ := cover i ⟨f,Nat.lt_of_not_ge no⟩
    have := (List.find?_eq_none.mp miss) g inside
    simp [bound] at this

def ports (qs : List (Request σ O)) := qs.flatMap (·.path)

variable [DecidableEq σ.functionSymbols]
def names (s : Supply σ) (w : World σ O) (k : Knowledge σ) (qs : List (Request σ O)) :=
  match (ports qs).max?.bind s.head with
  | none => []
  | some f => PortConstructorSupport.catalogue f w k qs

theorem finite_model (s : Supply σ) (w : World σ O) (k : Knowledge σ) (qs : List (Request σ O))
    {δ : Subst σ} (model : Unifies δ k) (sat : JointPartWaiting.Satisfies w qs δ) :
    ∃ η, Unifies η k ∧ JointPartWaiting.Satisfies w qs η ∧
      JointPortPossibility.listed (fun _ => names s w k qs) w η qs := by
  cases top : (ports qs).max? with
  | none =>
    have empty := List.max?_eq_none_iff.mp top
    refine ⟨δ,model,sat,?_⟩
    intro e mem
    obtain ⟨q,hq,need⟩ := List.mem_flatMap.mp mem
    cases p : q.path with
    | nil => simp [p,demands] at need
    | cons i tail =>
      have present : i ∈ ports qs := List.mem_flatMap.mpr ⟨q,hq,by simp [p]⟩
      simp [empty] at present
  | some i =>
    obtain ⟨observed,big⟩ := List.max?_eq_some_iff.mp top
    obtain ⟨q,hq,port⟩ := List.mem_flatMap.mp observed
    obtain ⟨root,_,hit⟩ := sat q hq
    obtain ⟨existing,support⟩ := PortPossibility.requires_ports _ _ hit i port
    cases got : s.head i with
    | none => exact False.elim ((Nat.not_lt_of_ge (s.absent i got existing)) support)
    | some f =>
      have fits := s.enough i f got
      have wide (r : Request σ O) (member : r ∈ qs) (j) (h : j ∈ r.path) : j < σ.functionArity f :=
        lt_of_le_of_lt (big j (List.mem_flatMap.mpr ⟨r,member,h⟩)) fits
      have pad : q.wanted ∈ PortConstructorSupport.inputs w k qs :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,hq,.head _⟩)
      simpa only [names,top,Option.bind_some,got] using
        PortConstructorSupport.finite_witness f w k qs wide q.wanted pad model sat

variable [DecidableEq O] [DecidableEq σ.vars] [DecidableEq σ.constants]

/-- At a blocked path, use the vocabulary of the residual query, after
shared caller bindings have been applied. Do not construct it for
an ordinary request whose paths are already accessible. -/
def feasible (s : Supply σ) (w : World σ O) (θ : Subst σ) (qs : List (Request σ O)) :=
  match prepare w θ qs with
  | .ok eqs => (IncrementalPartAdmission.extend θ eqs).isSome
  | .error _ =>
    let targets := qs.map (PrincipalPortWaiting.request θ)
    let w' := PrincipalPortWaiting.world w θ
    let fs := names s w' [] targets
    (PortChoiceSearch.inspect (PrincipalPortWaiting.menu fs w') w' [] targets).found

theorem feasible_exact (s : Supply σ) (w : World σ O) {θ : Subst σ} {k : Knowledge σ}
    (principal : unifyTotalStructural k = some θ) (qs : List (Request σ O)) :
    feasible s w θ qs = true ↔ JointPortPossibility.possible w k qs := by
  have known := isMGU_of_unifyTotal ((unifyTotalStructural_eq_unifyTotal _).symm.trans principal)
  cases prep : prepare w θ qs with
  | ok eqs =>
    simp only [feasible,prep]
    rw [← Option.ne_none_iff_isSome]
    have no := IncrementalPartAdmission.no_extension (es := eqs) known
    rw [unifyTotalStructural_eq_unifyTotal,unifyTotal_eq_none_iff] at no
    exact (not_congr no).trans (not_not.trans (exists_congr fun δ => publication principal prep δ))
  | error err =>
    rw [← PrincipalPortWaiting.residual w known qs]
    simp only [feasible,prep,PortChoiceSearch.agrees]
    refine ⟨JointPortPossibility.sound _ _ _ _,?_⟩
    rintro ⟨δ,m,sat⟩
    obtain ⟨η,n,yes,allowed⟩ := finite_model s _ _ _ m sat
    exact JointPortPossibility.complete_on _ _ _ _ n yes (PrincipalPortWaiting.restrict_menu _ _ _ η allowed)

inductive Answer where
  | inconsistent | entailed | undecided | apart
  deriving DecidableEq, Repr

def askAll (s : Supply σ) (w : World σ O) (k : Knowledge σ) (qs : List (Request σ O)) :=
  match unifyTotalStructural k with
  | none => Answer.inconsistent
  | some θ => if qs.all (ask w θ) then .entailed else
      if feasible s w θ qs then .undecided else .apart

/-- All four observations, including inconsistent input. A definite no
does not rely on treating a partially listed catalogue as exhaustive. -/
theorem answers (s : Supply σ) (w : World σ O) (k : Knowledge σ) (qs : List (Request σ O)) :
    (askAll s w k qs = .inconsistent ↔ ¬Unifiable k) ∧
    (askAll s w k qs = .entailed ↔ Unifiable k ∧ ∀ δ, Unifies δ k → JointPartWaiting.Satisfies w qs δ) ∧
    (askAll s w k qs = .undecided ↔ JointPortPossibility.possible w k qs ∧
      ∃ δ, Unifies δ k ∧ ¬JointPartWaiting.Satisfies w qs δ) ∧
    (askAll s w k qs = .apart ↔ Unifiable k ∧ ¬JointPortPossibility.possible w k qs) := by
  cases h : unifyTotalStructural k with
  | none =>
    have no := unifyTotal_eq_none_iff.mp ((unifyTotalStructural_eq_unifyTotal _).symm.trans h)
    have impossible : ¬JointPortPossibility.possible w k qs := fun ⟨δ,m,_⟩ => no ⟨δ,m⟩
    simp [askAll,h,no,impossible]
  | some θ =>
    have principal := (unifyTotalStructural_eq_unifyTotal _).symm.trans h
    have model := unifyTotal_sound _ _ principal
    have yes := asks_exact (w := w) h qs
    change qs.all (ask w θ) = true ↔ ∀ δ, Unifies δ k → JointPartWaiting.Satisfies w qs δ at yes
    have maybe_ := feasible_exact s w h qs
    have yesSome : qs.all (ask w θ) = true → feasible s w θ qs = true :=
      fun hit => maybe_.mpr ⟨θ,model,yes.mp hit θ model⟩
    have neg : (∃ δ, Unifies δ k ∧ ¬JointPartWaiting.Satisfies w qs δ) ↔
        ¬∀ δ, Unifies δ k → JointPartWaiting.Satisfies w qs δ := by classical simp
    rw [neg,←yes,←maybe_]
    cases a : qs.all (ask w θ) <;> cases b : feasible s w θ qs <;>
      simp [askAll,h,a,b,show Unifiable k from ⟨θ,model⟩] at yesSome ⊢

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FinitePortWaiting
