module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputationPresheaf

/-!
# Contextual lists of results with a common type

Record the result type once and type-check every occurrence. The
canonical source representative has only native returns and binary
choice. Its existence says nothing about recovery of the original
program, or about equivalence at an effect-sensitive observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedComputation

open _root_.CategoryTheory Opposite FormationSensitiveContextual
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers

variable {H O S I : Type} {R : Rules H} {sig : OperationSignature H O}

structure Answers (Γ : Context R) where
  type : Tm H Γ.arity
  rows : List (Tm H Γ.arity)
  live : rows ≠ []
  typed : ∀ x ∈ rows, FormationSensitive.Typing R Γ.raw x type

namespace Answers

variable {Γ Δ Θ : Context R}

@[ext] theorem ext {x y : Answers Γ} (type : x.type = y.type) (rows : x.rows = y.rows) :
    x = y := by
  cases x
  cases y
  congr

def reindex (a : Answers Γ) (f : Δ ⟶ Γ) : Answers Δ where
  type := subst f.substitution a.type
  rows := a.rows.map (subst f.substitution)
  live empty := a.live (List.map_eq_nil_iff.mp empty)
  typed := by
    intro x h
    obtain ⟨y, mem, rfl⟩ := List.mem_map.mp h
    exact (a.typed _ mem).substitute f.typed

def batches (R : Rules H) : (Context R)ᵒᵖ ⥤ Type where
  obj Γ := Answers Γ.unop
  map f := TypeCat.ofHom (fun a => a.reindex f.unop)
  map_id Γ := by
    apply ConcreteCategory.hom_ext
    intro a
    refine ext (subst_ids _) ?_
    change a.rows.map (subst ids) = a.rows
    simp [show subst (Head := H) (ids (n := Γ.unop.arity)) = id from funext subst_ids]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    refine ext (subst_subComp _ _ _).symm ?_
    change a.rows.map (subst (subComp g.unop.substitution f.unop.substitution)) =
      (a.rows.map (subst f.unop.substitution)).map (subst g.unop.substitution)
    rw [List.map_map]
    exact congrArg (fun k => a.rows.map k) (funext fun _ => (subst_subComp ..).symm)

def listCode {n : ℕ} (x : Tm H n) : List (Tm H n) → Code H O n
  | [] => .returnValue x
  | y :: ys => .choose (.returnValue x) (listCode y ys)

theorem listCode_substitute {n m : ℕ} (x : Tm H n) (xs : List (Tm H n)) (σ : Sub H n m) :
    (listCode (O := O) x xs).substitute σ = listCode (subst σ x) (xs.map (subst σ)) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => rw [listCode, Code.substitute, ih, List.map_cons]; rfl

theorem listCode_typed {n : ℕ} (ctx : Ctx H n) (x : Tm H n)
    (xs : List (Tm H n)) (A : Tm H n)
    (check : ∀ t ∈ x :: xs, FormationSensitive.Typing R ctx t A) :
    Typing R sig ctx (listCode x xs) A := by
  induction xs generalizing x with
  | nil => exact .returnValue (check x (by simp))
  | cons y ys ih =>
    exact .choose (.returnValue (check x (by simp)))
      (ih y (fun t h => check t (List.mem_cons_of_mem _ h)))

def reify (sig : OperationSignature H O) : Answers Γ → Admitted sig Γ
  | ⟨_,[],no,_⟩ => False.elim (no rfl)
  | ⟨A,x :: xs,_,check⟩ => ⟨listCode x xs,A,listCode_typed Γ.raw x xs A check⟩

def reconstruction (R : Rules H) (sig : OperationSignature H O) :
    batches R ⟶ Admitted.programs R sig where
  app Γ := TypeCat.ofHom (reify sig)
  naturality {X Y} f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨A,_ | ⟨x,xs⟩,live,check⟩
    · contradiction
    · exact Admitted.ext (listCode_substitute _ _ _).symm rfl

variable (handle : Admitted.Handlers H O S I)

/-- Soundness of the actual, nonempty handler runs. -/
def Safe (R : Rules H) (sig : OperationSignature H O)
    (handle : Admitted.Handlers H O S I) : Prop :=
  ∀ Γ (p : Admitted (R := R) sig Γ) s b, ∀ row ∈ Admitted.evaluate R sig handle Γ p s b,
    FormationSensitive.Typing R Γ.raw row.answer p.type

variable (s : S) (b : BranchTrace) (safe : Safe R sig handle)
include safe in
theorem typed_results (p : Admitted sig Γ) (y : Tm H Γ.arity)
    (mem : y ∈ (Admitted.evaluate R sig handle Γ p s b).map WorldResult.answer) :
    FormationSensitive.Typing R Γ.raw y p.type := by
  obtain ⟨row, h, rfl⟩ := List.mem_map.mp mem
  exact safe _ p _ _ row h

def collect (safe : Safe R sig handle) (p : Admitted sig Γ) : Answers Γ where
  type := p.type
  rows := (Admitted.evaluate R sig handle Γ p s b).map WorldResult.answer
  live := fun empty => runWorldsAt_ne_nil _ _ _ (List.map_eq_nil_iff.mp empty)
  typed := typed_results handle s b safe p

def Stable (R : Rules H) (handle : Admitted.Handlers H O S I) : Prop :=
  ∀ Γ Δ : Context R, ∀ f : Γ ⟶ Δ, Admitted.Commutes handle f.substitution

include safe in
theorem collect_reindex (stable : Stable R handle) (p : Admitted sig Γ) (f : Δ ⟶ Γ) :
    collect handle s b safe (Admitted.reindex f p) = (collect handle s b safe p).reindex f := by
  refine ext rfl ?_
  change (runWorldsAt (Code.interpret (handle Δ.arity) ids (p.code.substitute f.substitution)) s b).map
      WorldResult.answer =
    ((runWorldsAt (Code.interpret (handle Γ.arity) ids p.code) s b).map WorldResult.answer).map (subst f.substitution)
  rw [Code.interpret_substitute, subComp_ids_left,
    (Admitted.run_subst_iff handle f.substitution).mpr (stable _ _ f)]
  simp only [List.map_map]
  rfl

def check (safe : Safe R sig handle) (stable : Stable R handle) :
    Admitted.programs R sig ⟶ batches R where
  app Γ := TypeCat.ofHom (collect handle s b safe)
  naturality {X Y} f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact collect_reindex handle s b safe stable x f.unop

theorem listCode_run {n : ℕ} (x : Tm H n) (xs : List (Tm H n)) :
    (runWorldsAt (Code.interpret (handle n) ids (listCode x xs)) s b).map WorldResult.answer =
      x :: xs := by
  induction xs generalizing x b with
  | nil => simp [listCode,Code.interpret,runWorldsAt]
  | cons y ys ih =>
    rw [listCode, Code.interpret, runWorldsAt, List.map_append, ih]
    simp [Code.interpret,runWorldsAt]

theorem collect_reify (safe : Safe R sig handle) (a : Answers Γ) :
    collect handle s b safe (reify sig a) = a := by
  obtain ⟨A,_ | ⟨x,xs⟩,live,proofs⟩ := a
  · contradiction
  · exact ext (x := collect handle s b safe (reify sig ⟨A,x::xs,live,proofs⟩))
      rfl (listCode_run handle s b x xs)

theorem reconstruction_check (safe : Safe R sig handle) (stable : Stable R handle) :
    reconstruction R sig ≫ check handle s b safe stable = 𝟙 (batches R) := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  exact collect_reify handle s b safe x

include s b in
theorem quote_injective (safe : Safe R sig handle) :
    Function.Injective (reify (Γ := Γ) sig) := by
  intro x y h
  rw [← collect_reify handle s b safe x, ← collect_reify handle s b safe y,h]

/-- Two differently associated choice trees have the same ordered
native outcomes, even when the repeated occurrence is observable. -/
theorem not_injective (safe : Safe R sig handle) (p : Admitted sig Γ) :
    ¬ Function.Injective (collect handle s b safe (Γ := Γ)) := by
  intro inj
  let a := collect handle s b safe p
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ a.live
  have one : Typing R sig Γ.raw (.returnValue x) a.type := .returnValue (a.typed _ hx)
  let r : Code H O Γ.arity := .returnValue x
  let left : Admitted sig Γ := ⟨.choose (.choose r r) r,a.type,.choose (.choose one one) one⟩
  let right : Admitted sig Γ := ⟨.choose r (.choose r r),a.type,.choose one (.choose one one)⟩
  have same : collect handle s b safe left = collect handle s b safe right := by
    refine ext rfl ?_
    rfl
  have e := congrArg Admitted.code (inj same)
  cases e

end Answers
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedComputation
