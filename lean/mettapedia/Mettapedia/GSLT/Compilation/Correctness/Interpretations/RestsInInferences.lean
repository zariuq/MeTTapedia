module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OpenConditions
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.InequalityExamples
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.Compilation.Correctness.DependentMovementReading
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

/-!
# A rest of a collection in an inference

In `J({P, ...rest})` the variable `rest` stands for a collection of the same kind and sort. The written collection is
built member by member and ends in this variable. So the instance at a listed collection is the listed collection with
the instances of the written members in front (`subst_rest`). This needs nothing new in the premises, in `/=` or after
`not`: at the instance the argument is a listed collection like any other.

What is new is that the listed members can be taken from any place. A bag forgets the order of its members and a set
also their repetition, and a claim holds in each way to write its collections (`Program.other_spelling`). Therefore an
inference with `J({P, ...rest})` below the line proves `J` of a bag for each way to take an instance of `P` out of it
(`Program.rest_of_bag`), and `J` of a set for each way to cover it by `P` and a rest, where the rest may contain `P`
again (`Program.rest_of_set`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open DependentJudgments
open DependentJudgments.ConstructorNames (collLit collCons collSplice subst_collLit)

/-! ### The instance at a listed collection -/

variable {m n : Nat}

theorem splice_listed (k : CollType) (A : Term n) (xs ys : List (Term n)) :
    collSplice k A xs (collLit k A ys) = collLit k A (xs ++ ys) := (List.foldr_append ..).symm

theorem subst_splice (σ : Assignment m n) (k : CollType) (A : Term m) (xs : List (Term m)) (rest : Term m) :
    subst σ (collSplice k A xs rest) = collSplice k (subst σ A) (xs.map (subst σ)) (subst σ rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change subst σ (collCons k A x (collSplice k A xs rest)) = _
    simp only [collCons, subst, ih, List.map_cons]
    rfl

/-- **The instance at a listed collection is the listed collection** with the written members in front. -/
theorem subst_rest {σ : Assignment m n} {k : CollType} {A : Term m} {xs : List (Term m)} {rest : Term m}
    {ys : List (Term n)} (listed : subst σ rest = collLit k (subst σ A) ys) :
    subst σ (collSplice k A xs rest) = collLit k (subst σ A) (xs.map (subst σ) ++ ys) := by
  rw [subst_splice, listed, splice_listed]

/-! ### Claims in another spelling -/

namespace IndCompiler.Contextual.Program

open Motion (Goal Typed InstanceAt)
open Motion.Display (Related)

variable {P : Program} {known : P.Claim → Prop} {Γ : Context n} {hs ks : List (Call P.root.judgments n)}

/-- **A claim holds in each way to write it**: if its fields display those of another claim, with the same hypotheses
in any order, then the other claim is derived with it. -/
theorem other_spelling {g h : Goal P.root.judgments n} {pairs : List (Term n × Term n)}
    (facts : ∀ q, q ∈ hs ↔ q ∈ ks) (fields : Motion.fields g h = some pairs)
    (shown : ∀ p ∈ pairs, Related P.root p.1 p.2) {typed : Typed P.root ⟨n, Γ, hs, g⟩}
    (typed' : Typed P.root ⟨n, Γ, ks, h⟩) (derived : P.system.Derives known ⟨⟨n, Γ, hs, g⟩, typed⟩) :
    P.system.Derives known ⟨⟨n, Γ, ks, h⟩, typed'⟩ := by
  obtain ⟨fuel, agrees⟩ := Motion.Display.agrees_complete P.root (Γ := Γ) facts fields shown
  refine .infer (ps := [⟨⟨n, Γ, hs, g⟩, typed⟩]) (.inr ⟨.inr (.inr (.inl fuel, ⟨⟨n, Γ, hs, g⟩, typed⟩)), ?_, rfl⟩) ?_
  · simp only [allows, agrees, Bool.and_true, beq_self_eq_true]
  · intro y mem
    obtain rfl := List.mem_singleton.mp mem
    exact derived

/-- For declared judgments the arguments are compared one by one. -/
theorem other_arguments {c d : Call P.root.judgments n} (same : c.index = d.index)
    (shown : ∀ p ∈ (forward c.values).zip (forward d.values), Related P.root p.1 p.2)
    {typed : Typed P.root ⟨n, Γ, hs, .judgment c⟩} (typed' : Typed P.root ⟨n, Γ, hs, .judgment d⟩)
    (derived : P.system.Derives known ⟨⟨n, Γ, hs, .judgment c⟩, typed⟩) :
    P.system.Derives known ⟨⟨n, Γ, hs, .judgment d⟩, typed'⟩ :=
  other_spelling (fun _ => Iff.rfl) (by simp only [Motion.fields, same, ite_eq_left]) shown typed' derived

/-- **An inference about `{P, ...rest}` applies to a bag for each way to take the written members out of it.** -/
theorem rest_of_bag (T : Motion.Theory) {σ : Assignment m n} {A : Term m} {xs : List (Term m)} {rest : Term m}
    {ys zs : List (Term n)} (listed : subst σ rest = collLit .hashBag (subst σ A) ys)
    (taken : zs.Perm (xs.map (subst σ) ++ ys)) :
    Related T (subst σ (collSplice .hashBag A xs rest)) (collLit .hashBag (subst σ A) zs) := by
  rw [subst_rest listed]
  exact .bag _ taken.symm

/-- For a set the rest may contain a written member again. -/
theorem rest_of_set (T : Motion.Theory) {σ : Assignment m n} {A : Term m} {xs : List (Term m)} {rest : Term m}
    {ys zs : List (Term n)} (listed : subst σ rest = collLit .hashSet (subst σ A) ys)
    (covered : ∀ z, z ∈ zs ↔ z ∈ xs.map (subst σ) ∨ z ∈ ys) :
    Related T (subst σ (collSplice .hashSet A xs rest)) (collLit .hashSet (subst σ A) zs) := by
  rw [subst_rest listed]
  exact .set _ fun z => (List.mem_append.trans (covered z).symm)

end IndCompiler.Contextual.Program

/-! ### Examples -/

namespace IndCompiler.Contextual.RestExamples

open InequalityExamples
open Motion.Display (Related)

/-- The bag `{B, A, Zero}` is an instance of `{A, ...rest}`. -/
theorem taken_from_the_middle :
    Related InequalityExamples.theory (subst (filling .hashBag [b, zero]) (bag a (.var 0)))
    (collLit .hashBag proc [b, a, zero]) :=
  Program.rest_of_bag _ (xs := [a]) rfl (.swap a b [zero])

/-- The set `{A}` is an instance of `{A, ...rest}` also when the rest is `{A}`. -/
theorem again_in_the_rest :
    Related InequalityExamples.theory (subst (filling .hashSet [a]) (set a (.var 0))) (collLit .hashSet proc [a]) :=
  Program.rest_of_set _ (xs := [a]) rfl fun z => by simp [subst, a]

/-- In a list the written member stands first: `[B, A]` is not the instance of `[A, ...rest]` at `[B]`. -/
theorem first_in_a_list :
    ¬ Related InequalityExamples.theory (subst (filling .vec [b]) (sequence a (.var 0))) (collLit .vec proc [b, a]) :=
  Motion.Display.differ_sound (by kernel_reflexivity)

end IndCompiler.Contextual.RestExamples

end Mettapedia.GSLT.Compilation.Correctness
