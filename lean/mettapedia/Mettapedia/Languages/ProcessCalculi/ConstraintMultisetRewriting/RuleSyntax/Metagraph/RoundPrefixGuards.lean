module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixUnification

/-! # The existing first-order checks on a prefix of a round
The occurrence name is its entry ID or its make number, never its term
value. Two equal atoms at different live IDs give two elements of the
observation. Guard semantics is the existing first-order licence. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixGuards
open Mettapedia.Logic.LP
open RoundPrefixView RoundPrefixUnification
variable {I A : Type} [DecidableEq I]

def ids (s : Live I A) : Finset (I ⊕ Nat) :=
  ((s.original.map (fun (x : I × A) => (Sum.inl x.1 : I ⊕ Nat))) ++ s.born.zipIdx.map (fun (x : A × Nat) => (Sum.inr x.2 : I ⊕ Nat))).toFinset

def value (s : Live I A) (fallback : A) : I ⊕ Nat → A
  | .inl i => (s.original.lookup i).getD fallback
  | .inr n => s.born[n]?.getD fallback

private theorem lookup_hit (xs : Entries I A) (nd : (xs.map Prod.fst).Nodup) {i : I} {a : A} (in_ : (i,a) ∈ xs) :
    xs.lookup i = some a := by
  induction xs with
  | nil => cases in_
  | cons h t ih =>
    obtain ⟨j,b⟩ := h
    rcases List.mem_cons.mp in_ with eq|tail
    · cases eq; simp
    · have ne : i ≠ j := by
        rintro rfl; exact (List.nodup_cons.mp nd).1 (List.mem_map.mpr ⟨_,tail,rfl⟩)
      have unlike : (i == j) = false := by simpa using ne
      simpa only [List.lookup_cons,unlike] using ih (List.nodup_cons.mp nd).2 tail

theorem keeps_ids (base : Entries I A) (d : Delta I A) (nd : (base.map Prod.fst).Nodup) :
    ((materialize base d).original.map Prod.fst).Nodup :=
  nd.sublist ((List.filter_sublist (p := fun x : I × A => decide (x.1 ∉ d.gone)) (l := base)).map Prod.fst)

theorem scan_ids (q : A → Bool) (s : Live I A) (unique : (s.original.map Prod.fst).Nodup) (fallback : A) :
    ((scan q s).map Prod.fst).toFinset = (ids s).filter fun i => q (value s fallback i) = true := by
  apply Finset.ext; intro i; rw [Finset.mem_filter]
  cases i with
  | inl i =>
    simp only [scan,ids,List.map_append,List.map_map,List.mem_toFinset,List.mem_append,List.mem_map,
      Function.comp_apply,List.mem_filter,Sum.inl.injEq,reduceCtorEq,and_false,exists_false,or_false,value]
    constructor
    · rintro ⟨⟨j,a⟩,⟨mem,hit⟩,rfl⟩
      exact ⟨⟨(j,a),mem,rfl⟩,by simpa [lookup_hit s.original unique mem] using hit⟩
    · rintro ⟨⟨⟨j,a⟩,mem,rfl⟩,hit⟩
      exact ⟨(j,a),⟨mem,by simpa [lookup_hit s.original unique mem] using hit⟩,rfl⟩
  | inr n =>
    simp only [scan,ids,List.map_append,List.map_map,List.mem_toFinset,List.mem_append,List.mem_map,
      Function.comp_apply,List.mem_filter,Sum.inr.injEq,reduceCtorEq,and_false,exists_false,false_or,value]
    constructor
    · rintro ⟨⟨a,j⟩,⟨mem,hit⟩,rfl⟩
      have at_ := List.mk_mem_zipIdx_iff_getElem?.mp mem
      exact ⟨⟨(a,j),mem,rfl⟩,by simpa [at_] using hit⟩
    · rintro ⟨⟨⟨a,j⟩,mem,rfl⟩,hit⟩
      have at_ := List.mk_mem_zipIdx_iff_getElem?.mp mem
      exact ⟨(a,j),⟨mem,by simpa [at_] using hit⟩,rfl⟩

variable {σ : LPSignature} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

def found (hash : Head σ → Fin n) (base : Entries I (Term σ)) (d : Delta I (Term σ)) (θ : Subst σ)
    (mode : Which) (p : Term σ) := ((ask hash base d θ (mode,p)).map Prod.fst).toFinset

theorem certain_exact (hash : Head σ → Fin n) (base : Entries I (Term σ)) (nd : (base.map Prod.fst).Nodup)
    (d : Delta I (Term σ)) (θ : Subst σ) (p fallback : Term σ) :
    found hash base d θ .certain p = ConstraintMultisetRewriting.FirstOrderLicence.certain θ
      (value (materialize base d) fallback) (ids (materialize base d)) p := by
  have perm := (ask_exact hash base d θ (.certain,p)).map Prod.fst
  unfold found
  rw [List.toFinset_eq_of_perm _ _ perm,scan_ids _ _ (keeps_ids _ _ nd) fallback]
  ext i; simp [ConstraintMultisetRewriting.FirstOrderLicence.certain,matchesNow]

theorem potential_exact (hash : Head σ → Fin n) (base : Entries I (Term σ)) (nd : (base.map Prod.fst).Nodup)
    (d : Delta I (Term σ)) (θ : Subst σ) (p fallback : Term σ) :
    found hash base d θ .possible p = ConstraintMultisetRewriting.FirstOrderLicence.potential θ
      (value (materialize base d) fallback) (ids (materialize base d)) p := by
  have perm := (ask_exact hash base d θ (.possible,p)).map Prod.fst
  unfold found
  rw [List.toFinset_eq_of_perm _ _ perm,scan_ids _ _ (keeps_ids _ _ nd) fallback]
  ext i; simp [ConstraintMultisetRewriting.FirstOrderLicence.potential,matchesNow,unifyTotalStructural_eq_unifyTotal]

def check (hash : Head σ → Fin n) (base : Entries I (Term σ)) (d : Delta I (Term σ)) (θ : Subst σ) :
    Check (Term σ) → Bool
  | .equal l r => decide (θ.applyTerm l = θ.applyTerm r)
  | .predicate .any p => decide ((found hash base d θ .certain p).Nonempty)
  | .predicate .none p => decide (found hash base d θ .possible p = ∅)
  | .count p k => decide ((found hash base d θ .certain p).card = k ∧ found hash base d θ .possible p ⊆ found hash base d θ .certain p)

theorem check_exact (hash : Head σ → Fin n) (base : Entries I (Term σ)) (nd : (base.map Prod.fst).Nodup)
    (d : Delta I (Term σ)) (θ : Subst σ) (p : Check (Term σ)) (fallback : Term σ) :
    check hash base d θ p = ConstraintMultisetRewriting.FirstOrderLicence.check θ
      (value (materialize base d) fallback) (ids (materialize base d)) p := by
  cases p with
  | equal => rfl
  | predicate quant t => cases quant <;> simp only [check,ConstraintMultisetRewriting.FirstOrderLicence.check,
      certain_exact hash base nd d θ t fallback,potential_exact hash base nd d θ t fallback]
  | count p k => simp only [check,ConstraintMultisetRewriting.FirstOrderLicence.check,certain_exact hash base nd d θ p fallback,
      potential_exact hash base nd d θ p fallback]

def collect (hash : Head σ → Fin n) (base : Entries I (Term σ)) (d : Delta I (Term σ)) (θ : Subst σ)
    (p : Term σ) (seen : Finset (I ⊕ Nat)) := decide
  (found hash base d θ .certain p = seen ∧ found hash base d θ .possible p ⊆ found hash base d θ .certain p)

theorem collect_exact (hash : Head σ → Fin n) (base : Entries I (Term σ)) (nd : (base.map Prod.fst).Nodup)
    (d : Delta I (Term σ)) (θ : Subst σ) (p fallback : Term σ) (seen : Finset (I ⊕ Nat)) :
    collect hash base d θ p seen = ConstraintMultisetRewriting.FirstOrderLicence.collect θ
      (value (materialize base d) fallback) (ids (materialize base d)) p seen := by
  simp only [collect,ConstraintMultisetRewriting.FirstOrderLicence.collect,certain_exact hash base nd d θ p fallback,
    potential_exact hash base nd d θ p fallback]

theorem check_entailed (hash : Head σ → Fin n) (base : Entries I (Term σ)) (nd : (base.map Prod.fst).Nodup)
    (d : Delta I (Term σ)) (θ : Subst σ) (p : Check (Term σ)) (fallback : Term σ)
    (problem : EquationStore (Term σ)) (solved : unifyTotal problem = some θ) :
    check hash base d θ p = true ↔ (FirstOrder.action σ).Entails problem
      (fun ans => Check.Holds (FirstOrder.action σ) ans (value (materialize base d) fallback) (ids (materialize base d)) p) := by
  rw [check_exact hash base nd d θ p fallback]
  exact ConstraintMultisetRewriting.FirstOrderLicence.check_correct solved _ _ p

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixGuards
