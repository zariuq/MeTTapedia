module

public import Mettapedia.SetTheory.Hyperuniverse.ComprehensionDecision
public import Mettapedia.SetTheory.Hyperuniverse.PositiveFactors

/-!
# Classes of stocks satisfying a positive test

An assignment records which named resources remain. An injective
material labelling turns every finite stock into a set and every
test into a closed description of the stocks satisfying it. Distinct
spellings may deliberately share a resource before labelling.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.PositiveStocks

open Mettapedia.Data PositiveTests

variable {A P : Type}

def code : ℕ → Expression
  | 0 => .empty
  | n+1 => .pair .empty (code n)

theorem code_step (n : ℕ) (z : N) :
    member z (value (code (n+1))) ↔ z = emptySet ∨ z = value (code n) := by
  rw [code,pair_iff,value]

theorem step_ne_empty (n : ℕ) : value (code (n+1)) ≠ emptySet := by
  intro h
  have candidate := (code_step n emptySet).mpr (Or.inl rfl)
  exact member_empty _ (h ▸ candidate)

theorem code_injective : Function.Injective (value ∘ code) := by
  intro n m h
  change value (code n) = value (code m) at h
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => exact (step_ne_empty m h.symm).elim
  | succ n ih =>
    cases m with
    | zero => exact (step_ne_empty n h).elim
    | succ m =>
      have test (x) := (code_step n x).symm.trans (h ▸ (code_step m x))
      have left := (test (value (code n))).mp (Or.inr rfl)
      have right := (test (value (code m))).mpr (Or.inr rfl)
      exact congrArg Nat.succ (ih (m := m) (left.elim
        (fun e => right.elim (fun d => e.trans d.symm) Eq.symm) id))

def stock (mark : P → Expression) : List P → Expression
  | [] => .empty
  | p :: ps => .collect (.either (.equal (mark p)) (.inside (stock mark ps)))

def classOf (mark : A → Expression) : PositiveTest A → Expression
  | .none => .empty
  | .all => .collect .all
  | .atom a => .collect (.contains (mark a))
  | .both p q => .collect (.both (.inside (classOf mark p)) (.inside (classOf mark q)))
  | .either p q => .collect (.either (.inside (classOf mark p)) (.inside (classOf mark q)))

theorem mem_stock (mark : P → Expression) (ps : List P) (x : N) :
    member x (value (stock mark ps)) ↔ ∃ p ∈ ps, value (mark p) = x := by
  induction ps with
  | nil => simp [stock,value,member_empty]
  | cons p ps ih =>
    rw [stock,collect_iff]
    simp only [formula,realize,ih,List.mem_cons]
    grind

theorem mem_class (mark : A → Expression) (t : PositiveTest A) (x : N) :
    member x (value (classOf mark t)) ↔
      t.Holds (fun a => member (value (mark a)) x) := by
  induction t with
  | none => simp [classOf,value,member_empty,PositiveTest.Holds]
  | all | atom => rw [classOf,collect_iff]; simp [formula,realize,PositiveTest.Holds]
  | both _ _ a b | either _ _ a b =>
    rw [classOf,collect_iff]
    simp only [formula,realize,PositiveTest.Holds,a,b]

variable {mark : P → Expression}

theorem exact_at (inj : Function.Injective (value ∘ mark))
    (ps : List P) (p : P) :
    member (value (mark p)) (value (stock mark ps)) ↔ p ∈ ps := by
  rw [mem_stock]
  exact ⟨fun ⟨a,h,e⟩ => inj e ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem decide_at (inj : Function.Injective (value ∘ mark)) (v : A → P)
    (ps : List P) (p : PositiveTest A) :
    PositivePlans.mem (stock mark ps) (classOf (mark ∘ v) p) = true ↔
      p.Holds (fun a => v a ∈ ps) := by
  rw [PositivePlans.mem_iff,mem_class]
  exact p.congr fun a _ => exact_at inj ps (v a)

/-- For a failed implication one does not need to look outside
finite stocks. No restriction is imposed on the entire universe. -/
theorem included_iff (inj : Function.Injective (value ∘ mark)) (v : A → P)
    (p q : PositiveTest A) :
    PositivePlans.subset (classOf (mark ∘ v) p) (classOf (mark ∘ v) q) = true ↔
      PositiveTest.Entails v p q := by
  rw [PositivePlans.subset_iff]
  constructor
  · intro test w hit
    classical
    let ps := ((p.atoms ++ q.atoms).map v).filter (fun a => decide (w a))
    have same (a : A) (ha : a ∈ p.atoms ++ q.atoms) :
        member (value ((mark ∘ v) a)) (value (stock mark ps)) ↔ (w ∘ v) a := by
      rw [Function.comp_apply,exact_at inj]
      have present := List.mem_map_of_mem (f := v) ha
      simp only [ps,List.mem_filter,present,true_and,decide_eq_true_eq,Function.comp_apply]
    have yes := (mem_class _ p (value (stock mark ps))).mpr
        ((p.congr (z := w ∘ v) fun a ha => same a (List.mem_append_left _ ha)).mpr hit)
    exact (q.congr (w := fun a => member (value ((mark ∘ v) a)) (value (stock mark ps)))
      fun a ha => same a (List.mem_append_right _ ha)).mp ((mem_class ..).mp (test _ yes))
  · intro all x
    rw [mem_class,mem_class]
    exact all (fun r => member (value (mark r)) x)

/-- Already singleton experiments force material distinctness.
Different source spellings do not suffice. -/
theorem faithful_iff (tag : P → Expression) :
    (∀ p q, member (value (tag p)) (value (stock tag [q])) ↔ p = q) ↔
      Function.Injective (value ∘ tag) := by
  constructor
  · intro test a b h
    exact (test a b).mp ((mem_stock ..).mpr ⟨b,List.mem_cons_self,h.symm⟩)
  · intro inj p q
    rw [exact_at inj,List.mem_singleton]

end Mettapedia.SetTheory.Hyperuniverse.PositiveStocks
