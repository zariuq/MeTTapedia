module

public import Mettapedia.Logic.LP.FiniteClauseModels

/-!
# Finite model checking over an unbounded stock of variables

Refutation search needs fresh variables. Checking a finite model does not
require bounding that supply: one needs only the variables of the clause
currently being tested. Repeated occurrences share a coordinate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.ClauseModels

variable {σ : LPSignature} [DecidableEq σ.vars] {n : ℕ} (T : Tables σ n)

def testVars : Test σ → Finset σ.vars
  | .inl a => a.freeVars
  | .inr (s,t) => s.freeVars ∪ t.freeVars

def litVars : Lit (Test σ) → Finset σ.vars
  | .pos p | .neg p => testVars p

def support (c : List (Lit (Test σ))) : Finset σ.vars :=
  (c.map litVars).foldr (· ∪ ·) ∅

theorem mem_support (c : List (Lit (Test σ))) (x : σ.vars) :
    x ∈ support c ↔ ∃ l ∈ c, x ∈ litVars l := by
  induction c with
  | nil => simp [support]
  | cons l rest ih =>
    change x ∈ litVars l ∪ support rest ↔ _
    simp [ih]

theorem lookup_agree {ρ τ : σ.vars → Fin n} (t : Term σ)
    (h : ∀ x ∈ t.freeVars, ρ x = τ x) : lookup T ρ t = lookup T τ t := by
  induction t with
  | const => rfl
  | var x => exact h x (by simp [Term.freeVars])
  | app f args ih =>
    simp only [lookup]
    exact congrArg (T.func f) (funext fun i => ih i fun x hx =>
      h x (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩))

theorem evaluate_agree {ρ τ : σ.vars → Fin n} (p : Test σ)
    (h : ∀ x ∈ testVars p, ρ x = τ x) : evaluate T ρ p = evaluate T τ p := by
  rcases p with a | ⟨s,t⟩
  · exact congrArg (T.pred a.symbol) (funext fun i => lookup_agree T (a.args i) fun x hx =>
      h x (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩))
  simp only [evaluate]
  rw [lookup_agree T (ρ := ρ) (τ := τ) s (fun x hx => h x (Finset.mem_union_left _ hx)),
      lookup_agree T (ρ := ρ) (τ := τ) t (fun x hx => h x (Finset.mem_union_right _ hx))]

theorem accepts_agree {ρ τ : σ.vars → Fin n} (l : Lit (Test σ))
    (h : ∀ x ∈ litVars l, ρ x = τ x) : accepts T ρ l = accepts T τ l := by
  cases l with
  | pos => exact evaluate_agree T _ h
  | neg => exact congrArg (!·) (evaluate_agree T _ h)

def extend (positive : 0 < n) (s : Finset σ.vars) (assignment : ↥s → Fin n)
    (x : σ.vars) : Fin n :=
  if mem : x ∈ s then assignment ⟨x,mem⟩ else ⟨0,positive⟩

def localCheck (cs : Problem σ) : Bool :=
  if size : 0 < n then
    cs.all fun c => decide (∀ a : ↥(support c) → Fin n,
      c.any (accepts T (extend size (support c) a)) = true)
  else false

theorem localCheck_iff (cs : Problem σ) :
    localCheck T cs = true ↔ 0 < n ∧ @Models σ cs (Fin n) T.structureOf := by
  unfold localCheck
  split
  next size =>
    simp only [List.all_eq_true, decide_eq_true_eq, List.any_eq_true, Models, ← accepts_iff]
    refine ⟨fun h => ⟨size, ?_⟩,fun h c mem a => h.2 c mem _⟩
    intro c mem ρ
    obtain ⟨l,hl,h⟩ := h c mem (fun i => ρ i.val)
    refine ⟨l,hl,?_⟩
    refine (accepts_agree T (ρ := ρ) l ?_).trans h
    intro x hx
    simp [extend,(mem_support c x).mpr ⟨l,hl,hx⟩]
  next size => simp [size]

theorem same_check [Fintype σ.vars] (cs : Problem σ) :
    localCheck T cs = check T cs := by
  rw [Bool.eq_iff_iff, localCheck_iff, check_iff]

end Mettapedia.Logic.LP.ClauseModels
