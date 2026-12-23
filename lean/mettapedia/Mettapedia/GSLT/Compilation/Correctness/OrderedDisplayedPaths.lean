module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIndexedScopes
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementTyping

/-!
# Reindexing a displayed section over a selected movement proof

An equation record is licensed by the original movement checker.
Closure under substitution and homogeneous applications is explicit.
A displayed section can then be evaluated at the two typed endpoints,
even if its two values lie in different fibres. This supplies a
partial action with a replayable origin. It cannot change an arbitrary
unrelated value at the first endpoint.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open FormationSensitive (Judgment ContextFormation)
open Motion (Theory Sequent)

variable {T : Theory} {n m : Nat} {Γ : Context n} {Δ : Context m}
  {A B x y z u : Term n} {hs : List (Call T.judgments n)}

abbrev At (T : Theory) (Γ : Context n) (x A : Term n) :=
  Judgment (rules T.entry) Γ x A

abbrev eqn (T : Theory) (Γ : Context n) (hs : List (Call T.judgments n))
    (A x y : Term n) : Motion.Query T :=
  ⟨_,Γ,hs,.equation A x y⟩

/-- The extra closure operations are part of the proof. Only a
`citation` is a primitive movement record. -/
inductive Path (T : Theory) :
    {n : Nat} → Context n → List (Call T.judgments n) → Term n → Term n → Term n → Type where
  | citation {n : Nat} {Γ : Context n} {hs : List (Call T.judgments n)} {A x y : Term n}
      (proofs : Receipts (T.declarations ++ (eqn T Γ hs A x y).requirements))
      (record : Motion.Record T)
      (accepted : Motion.accept T (eqn T Γ hs A x y) proofs record) :
      Path T Γ hs A x y
  | refl {n : Nat} {Γ : Context n} {hs : List (Call T.judgments n)} {A x : Term n}
      (typed : At T Γ x A) : Path T Γ hs A x x
  | reverse {n : Nat} {Γ : Context n} {hs : List (Call T.judgments n)} {A x y : Term n}
      (p : Path T Γ hs A x y) : Path T Γ hs A y x
  | trans {n : Nat} {Γ : Context n} {hs : List (Call T.judgments n)} {A x y z : Term n}
      (p : Path T Γ hs A x y) (q : Path T Γ hs A y z) : Path T Γ hs A x z
  | map {n : Nat} {Γ : Context n} {hs : List (Call T.judgments n)} {A B x y : Term n}
      (p : Path T Γ hs A x y) (f : Term (n+1))
      (typed : At T (Γ.snoc A) f (rename wk B)) :
      Path T Γ hs B (inst0 x f) (inst0 y f)
  | change {n m : Nat} {Γ : Context n} {hs : List (Call T.judgments n)} {A x y : Term n}
      {Δ : Context m} (p : Path T Γ hs A x y) (σ : Assignment n m)
      (formed : ContextFormation (rules T.entry) Δ) (typed : FormationSensitive.CtxMor (rules T.entry) Γ Δ σ) :
      Path T Δ (hs.map (Call.atSub σ)) (subst σ A) (subst σ x) (subst σ y)

theorem at_inst {t F : Term (n+1)} (f : At T (Γ.snoc A) t F)
    (a : At T Γ x A) : At T Γ (inst0 x t) (inst0 x F) :=
  ⟨a.context,f.typing.instantiate a.typing⟩

theorem at_map {t : Term (n+1)} (f : At T (Γ.snoc A) t (rename wk B))
    (a : At T Γ x A) : At T Γ (inst0 x t) B := by
  have ok := at_inst f a
  rwa [inst0_rename_wk] at ok

theorem Path.typed (p : Path T Γ hs A x y) : At T Γ x A ∧ At T Γ y A := by
  induction p with
  | @citation n Γ hs A x y proofs record valid =>
    have ok := ((Motion.accept_iff T _).mp ⟨proofs,record,valid⟩).2.1
    simp only [Valid,eqn,Sequent.requirements,Motion.Goal.requirements,List.mem_append,
      List.mem_cons,or_imp,forall_and,Check.answer,DependentFormation.answers_iff] at ok
    exact ⟨ok.2.2.1 _ rfl,ok.2.2.2.1 _ rfl⟩
  | refl ok => exact ⟨ok,ok⟩
  | reverse _ ih => exact ih.symm
  | trans _ _ ih jh => exact ⟨ih.1,jh.2⟩
  | map _ _ f ih => exact ⟨at_map f ih.1,at_map f ih.2⟩
  | change _ _ formed action ih =>
    exact ⟨ih.1.substitute formed action,ih.2.substitute formed action⟩

def Path.origins {n : Nat} {Γ : Context n} {hs : List (Call T.judgments n)} {A x y : Term n}
    (p : Path T Γ hs A x y) : List (Motion.Record T) :=
  match p with
  | .citation _ log _ => [log]
  | .refl _ => []
  | .reverse p => p.origins.reverse
  | .trans p q => p.origins ++ q.origins
  | .map p _ _ | .change p _ _ _ => p.origins

theorem Path.licensed (p : Path T Γ hs A x y)
    (log : Motion.Record T) (mem : log ∈ p.origins) :
    ∃ (n : Nat) (Γ : Context n) (hs : List (Call T.judgments n)) (A x y : Term n), ∃ proofs,
      Motion.accept T (eqn T Γ hs A x y) proofs log := by
  induction p with
  | citation h r valid =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_,_,_,_,_,_,h,valid⟩
  | refl => cases mem
  | reverse _ ih => exact ih (List.mem_reverse.mp mem)
  | trans _ _ ih jh => exact (List.mem_append.mp mem).elim ih jh
  | map _ _ _ ih | change _ _ _ _ ih => exact ih mem

#print axioms Path.typed
#print axioms Path.licensed

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport
