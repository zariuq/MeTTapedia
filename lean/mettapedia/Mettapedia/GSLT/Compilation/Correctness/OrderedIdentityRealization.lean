module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIdentityOperations
public import Mettapedia.GSLT.Compilation.Correctness.OrderedDisplayedSections

/-!
# Partial interpretation of selected movement evidence

Only an explicitly supplied proof can realize a primitive record.
Reversal, composition, open application and substitution build their
terms from the indicated children. A realization checks the supplied
terms against the actual identity types after substitution. Distinct
records are available to the assignment even at identical endpoints.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Identity
open Motion (Theory)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId

namespace Path

variable {T : Theory} {n m k : Nat} {Γ : Context n} {Δ : Context m}
  {A x y : Term n} {hs : List (Call T.judgments n)}

/-- Assign terms to primitive records. A missing assignment leaves
the interpretation undefined. -/
abbrev Choices (T : Theory) (m : Nat) := Motion.Record T → Option (Term m)

def interpret (read : Choices T m) {n : Nat} {Γ : Context n}
    {hs : List (Call T.judgments n)} {A x y : Term n}
    (p : Path T Γ hs A x y) (σ : Assignment n m) : Option (Term m) :=
  match p with
  | .citation _ log _ => read log
  | @Path.refl _ _ _ _ _ a _ => some (.refl (subst σ a))
  | @Path.reverse _ _ _ _ B a b r =>
    (interpret read r σ).map (Family.reverse (subst σ B) (subst σ a) (subst σ b))
  | @Path.trans _ _ _ _ B a b c l r => do
    return Family.concat (subst σ B) (subst σ a) (subst σ b) (subst σ c)
      (← interpret read l σ) (← interpret read r σ)
  | @Path.map _ _ _ _ B C a b r f _ =>
    (interpret read r σ).map (Family.apply (subst σ B) (subst σ C)
      (subst (liftSub σ) f) (subst σ a) (subst σ b))
  | .change r τ _ _ => interpret read r (fun i => subst σ (τ i))

/-- The extra type checks are local. Only a primitive record needs
a supplied identity proof. At an application, only the operation
under the fresh variable and the new type are checked afresh. -/
def Supported (Δ : Context m) (read : Choices T m) {n : Nat} {Γ : Context n}
    {hs : List (Call T.judgments n)} {A x y : Term n}
    (p : Path T Γ hs A x y) (σ : Assignment n m) : Prop :=
  match p with
  | @Path.citation _ _ _ _ B a b _ log _ =>
    Has Δ (subst σ B) (.head U) ∧ Has Δ (subst σ a) (subst σ B) ∧ Has Δ (subst σ b) (subst σ B) ∧
    ∀ d, read log = some d → Has Δ d (.id (subst σ B) (subst σ a) (subst σ b))
  | @Path.refl _ _ _ _ B a _ =>
    Has Δ (subst σ B) (.head U) ∧ Has Δ (subst σ a) (subst σ B)
  | .reverse r => Supported Δ read r σ
  | .trans l r => Supported Δ read l σ ∧ Supported Δ read r σ
  | @Path.map _ _ _ _ B C _ _ r f _ =>
    Supported Δ read r σ ∧ Has Δ (subst σ C) (.head U) ∧
    Has (Δ.snoc (subst σ B)) (subst (liftSub σ) f) (rename wk (subst σ C))
  | .change r τ _ _ => Supported Δ read r (fun i => subst σ (τ i))

variable {read : Choices T m} {σ : Assignment n m} {p : Path T Γ hs A x y} {d : Term m}

theorem defined (p : Path T Γ hs A x y) (read : Choices T m) (σ : Assignment n m) :
    (p.interpret read σ).isSome ↔ ∀ log ∈ p.origins, (read log).isSome := by
  induction p with
  | citation => simp [interpret,origins]
  | refl => simp [interpret,origins]
  | reverse _ ih => simp [interpret,origins,ih]
  | trans p q ih jh =>
    simp only [interpret,bind,pure,origins,List.mem_append,or_imp,forall_and,← ih σ,← jh σ]
    cases interpret read p σ <;> cases interpret read q σ <;> simp
  | map _ _ _ ih => simp [interpret,origins,ih]
  | change _ _ _ _ ih => exact ih _

theorem interpret_change (p : Path T Γ hs A x y) (read : Choices T m)
    (σ : Assignment n m) (τ : Assignment m k) :
    (p.interpret read σ).map (subst τ) =
      p.interpret (fun log => (read log).map (subst τ)) (fun i => subst τ (σ i)) := by
  induction p with
  | citation => rfl
  | refl => simp [interpret,subst,subst_comp]
  | reverse _ ih =>
    simp only [interpret,← ih σ,Option.map_map,Function.comp_def,Family.reverse_subst,subst_comp]
  | trans p q ih jh =>
    simp only [interpret,← ih σ,← jh σ]
    cases interpret read p σ <;> cases interpret read q σ <;>
      simp [Family.concat_subst,subst_comp]
  | map _ _ _ ih =>
    simp only [interpret,← ih σ,Option.map_map,Function.comp_def,Family.apply_subst,
      subst_comp,liftSub_comp_apply]
  | change _ ρ _ _ ih =>
    rw [interpret,interpret,ih]
    simp only [subst_comp]

theorem realized (ready : p.Supported Δ read σ) (seen : p.interpret read σ = some d) :
    Has Δ (subst σ A) (.head U) ∧ Has Δ (subst σ x) (subst σ A) ∧
    Has Δ (subst σ y) (subst σ A) ∧ Has Δ d (.id (subst σ A) (subst σ x) (subst σ y)) := by
  induction p generalizing d with
  | citation =>
    obtain ⟨index,left,right,select⟩ := ready
    exact ⟨index,left,right,select _ seen⟩
  | refl =>
    obtain ⟨index,one⟩ := ready
    cases Option.some.inj seen
    exact ⟨index,one,one,.reflIntro one⟩
  | reverse _ ih =>
    obtain ⟨_,atChild,rfl⟩ := Option.map_eq_some_iff.mp seen
    obtain ⟨index,left,right,proof⟩ := ih ready atChild
    exact ⟨index,right,left,Family.reverse_typed index left right proof⟩
  | trans a b ih jh =>
    rw [interpret] at seen
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at seen
    obtain ⟨_,ha,_,hb,rfl⟩ := seen
    obtain ⟨index,left,mid,first⟩ := ih ready.1 ha
    obtain ⟨_,_,right,last⟩ := jh ready.2 hb
    exact ⟨index,left,right,Family.concat_typed index left mid right first last⟩
  | map _ _ _ ih =>
    obtain ⟨earlier,result,f⟩ := ready
    obtain ⟨_,atChild,rfl⟩ := Option.map_eq_some_iff.mp seen
    obtain ⟨index,left,right,proof⟩ := ih earlier atChild
    rw [subst_inst0,subst_inst0]
    exact ⟨result,Family.open_term f left,Family.open_term f right,
      Family.apply_typed index result f left right proof⟩
  | change _ _ _ _ ih =>
    simp only [subst_comp]
    exact ih ready seen

end Path

#print axioms Path.defined
#print axioms Path.realized
#print axioms Path.interpret_change

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport
