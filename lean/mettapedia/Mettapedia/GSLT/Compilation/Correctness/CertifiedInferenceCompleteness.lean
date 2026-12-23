module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceForest

/-!
# Recovering an actual telescope derivation

The premise order and every chosen assumption are part of the proof.
A bounded search recovers the exact dependent tree if and only if it
fits the bound, each declaration assignment is among the offers and
each primitive condition passes its local test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Family

open Mettapedia.TypeTheory.JudgmentDerivation (Algebra Derivation interpret)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (slots)
open Mettapedia.TypeTheory.TelescopeJudgment (Var)

variable (f : Family) (offers : Offers)

def Available {q : f.system.Judgment} : f.system.Rule q → Prop
  | .inl v => v.idx < q.hyps.length
  | .inr ⟨i,d⟩ => ∃ args ∈ offers i.val, f.Represents q i d args

def Supported {q : f.system.Judgment} : f.system.Rule q → Prop
  | .inl v => v.idx < q.hyps.length
  | .inr ⟨i,d⟩ => ∃ args, f.Represents q i d args

def bounded : Algebra f.system where
  Carrier _ := Nat → Prop
  conclude := fun {_} r sub n => 0 < n ∧ f.Available offers r ∧ ∀ j, sub j (n-1)

def supported : Algebra f.system where
  Carrier _ := Prop
  conclude := fun {_} r sub => f.Supported r ∧ ∀ j, sub j

abbrev Fits {q : f.system.Judgment} (d : Derivation f.system q) (n : Nat) : Prop :=
  interpret (f.bounded offers) d n

abbrev FiniteSupport {q : f.system.Judgment} (d : Derivation f.system q) : Prop :=
  interpret f.supported d

theorem node {q : f.system.Judgment} (n : Nat) (r : f.system.Rule q)
    (ds : ∀ i, Derivation f.system (f.system.hypothesis r i)) :
    f.Reached offers (n+1) (q := q) (.node r ds) ↔
      f.Available offers r ∧ ∀ i, f.Reached offers n (ds i) := by
  constructor
  · rintro ⟨p,small,checked⟩
    cases p with
    | hyp i =>
      rw [replay] at checked
      obtain ⟨v,present,eq⟩ := Option.bind_eq_some_iff.mp checked
      cases Option.some.inj eq
      have index := variable_index present
      have bound := variable_bound (Option.isSome_of_eq_some present)
      rw [← index] at bound
      exact ⟨bound,fun v => nomatch v⟩
    | rule i args kids =>
      rw [replay] at checked
      split at checked
      · rename_i h
        obtain ⟨inst,read,tail⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨children,seen,eq⟩ := Option.bind_eq_some_iff.mp tail
        cases Option.some.inj eq
        obtain ⟨here,rest⟩ := (show args ∈ offers i ∧ ∀ k ∈ kids, Eligible offers n k from small)
        exact ⟨⟨args,here,(f.activate_iff ..).mp read⟩,
          (f.unpack_reached offers n _).mp ⟨kids,children,rest,seen,rfl⟩⟩
      · contradiction
  · rintro ⟨atRoot,all⟩
    cases r with
    | inl v =>
      refine ⟨.hyp v.idx,by simp [Eligible],?_⟩
      rw [replay]
      refine Option.bind_eq_some_iff.mpr ⟨v,read_index (α := f.J) v,?_⟩
      apply congrArg some
      congr 1
      funext i
      nomatch i
    | inr z =>
      obtain ⟨i,inst⟩ := z
      obtain ⟨args,here,representation⟩ := atRoot
      let rule : f.system.Rule q := .inr ⟨i,inst⟩
      let goals := fun j : Fin (slots (f.rules.get i)).length => f.system.hypothesis rule j
      obtain ⟨ps,children,small,seen,eq⟩ :=
        (f.unpack_reached offers n (goals := goals) ds).mpr all
      refine ⟨.rule i.val args ps,⟨here,small⟩,?_⟩
      rw [replay,dite_eq_left i.isLt]
      refine Option.bind_eq_some_iff.mpr ⟨inst,(f.activate_iff ..).mpr representation,?_⟩
      exact Option.bind_eq_some_iff.mpr ⟨children,seen,congrArg (fun fn => some
        (Derivation.node (S := f.system) rule fn)) eq⟩

theorem exact_recovery {q : f.system.Judgment} (d : Derivation f.system q) (n : Nat) :
    f.Reached offers n d ↔ f.Fits offers d n := by
  induction d generalizing n with
  | node r ds ih =>
    cases n with
    | zero =>
      constructor
      · rintro ⟨p,h,_⟩
        contradiction
      · intro h
        exact (Nat.not_lt_zero _ h.1).elim
    | succ n =>
      rw [node]
      change _ ↔ 0 < n+1 ∧ f.Available offers r ∧ ∀ i, f.Fits offers (ds i) n
      rw [and_iff_right (Nat.zero_lt_succ n)]
      exact and_congr_right (fun _ => forall_congr' (fun i => ih i n))

theorem search_exact {q : f.system.Judgment} (d : Derivation f.system q) (n : Nat) :
    (∃ p ∈ f.search offers n q, f.replay q p = some d) ↔ f.Fits offers d n :=
  (f.reached_iff offers n d).symm.trans (f.exact_recovery offers d n)

theorem fits_supported {q : f.system.Judgment} {d : Derivation f.system q}
    {n : Nat} (fits : f.Fits offers d n) : f.FiniteSupport d := by
  induction d generalizing n with
  | node r ds ih =>
    obtain ⟨_,root,child⟩ := fits
    refine ⟨?_,fun i => ih i (child i)⟩
    cases r with
    | inl => exact root
    | inr =>
      obtain ⟨args,_,valid⟩ := root
      exact ⟨args,valid⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Family
