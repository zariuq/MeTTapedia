module

public import Mettapedia.Languages.OpenTheory.ReverseTranslation

/-! # Beta contraction in an open HOL binder context

Removing an interior binder shifts every outer reference down. Entering a
lambda first weakens the replacement to avoid capturing its open variables.
-/


@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArena.OpenBinding
open Mettapedia.Languages.OpenTheory

def substitute (depth : Nat) (replacement : DBTerm) : DBTerm → DBTerm
  | .bound i => if i < depth then .bound i else if i = depth then replacement else .bound (i-1)
  | .const c t => .const c t
  | .free x => .free x
  | .app f x => .app (substitute depth replacement f) (substitute depth replacement x)
  | .abs t b => .abs t (substitute (depth+1) (ReverseTranslation.shiftLoose 0 replacement) b)

private theorem read_splice (before : List Ty) (d : Ty) (after : List Ty) (i : Nat) :
    (before ++ d :: after)[i]? =
      if i < before.length then (before ++ after)[i]?
      else if i = before.length then some d else (before ++ after)[i-1]? := by
  induction before generalizing i with
  | nil => cases i <;> simp
  | cons a rest ih =>
    cases i with
    | zero => simp
    | succ i =>
      cases i with
      | zero => cases rest <;> simp
      | succ i => simpa [Nat.succ_lt_succ_iff] using ih (i+1)

theorem substitute_infer (body replacement : DBTerm) (before after : List Ty) (domain : Ty)
    (arg : replacement.inferType (before ++ after) = some domain) :
    (substitute before.length replacement body).inferType (before ++ after) =
      body.inferType (before ++ domain :: after) := by
  induction body generalizing replacement before with
  | const => simp [substitute]
  | free => simp [substitute]
  | bound i =>
    by_cases small : i < before.length
    · simp [substitute,small,read_splice before domain after i]
    · by_cases eq : i = before.length
      · simp [substitute,eq,arg]
      · simp [substitute,small,eq,read_splice before domain after i]
  | app f a ihf iha => simp only [substitute,DBTerm.inferType.eq_4,ihf _ _ arg,iha _ _ arg]
  | abs t b ih =>
    have lifted : (ReverseTranslation.shiftLoose 0 replacement).inferType ((t::before) ++ after) =
        some domain := (ReverseTranslation.inferType_shiftLoose_zero t replacement _).trans arg
    simpa only [substitute,DBTerm.inferType.eq_5,List.length_cons,List.cons_append] using
      congrArg (fun o => do return Ty.function t (← o)) (ih _ (t::before) lifted)

theorem closed_agreement (replacement body : DBTerm) (depth : Nat)
    (closed : DBTerm.LooseBelow 0 replacement) (inScope : DBTerm.LooseBelow (depth+1) body) :
    substitute depth replacement body = DBTerm.instantiateAt replacement depth body := by
  induction body generalizing depth with
  | const => simp [substitute,DBTerm.instantiateAt]
  | free => simp [substitute,DBTerm.instantiateAt]
  | bound i =>
    change i < depth+1 at inScope
    by_cases h : i = depth
    · simp [substitute,h]
    · have lt : i < depth := by omega
      simp [substitute,DBTerm.instantiateAt,h,lt]
  | app f x ihf ihx =>
    simp [substitute,DBTerm.instantiateAt,ihf _ inScope.1, ihx _ inScope.2]
  | abs t b ih =>
    simp [substitute,DBTerm.instantiateAt,ReverseTranslation.shiftLoose_of_closed closed,ih _ inScope]

/-- At every ambient depth, a well-typed redex has a well-typed contraction of
the same type. This includes replacements which mention enclosing binders. -/
theorem root_typed {Γ : List Ty} {domain result : Ty} {body arg : DBTerm}
    (typed : (DBTerm.app (.abs domain body) arg).inferType Γ = some result) :
    (substitute 0 arg body).inferType Γ = some result := by
  obtain ⟨argType, fn, atype⟩ := DBTerm.inferType_app_eq_some_iff.mp typed
  obtain ⟨codomain,bt,eq⟩ := DBTerm.inferType_abs_eq_some_iff.mp fn
  obtain ⟨rfl,rfl⟩ := Ty.function_inj eq
  exact (substitute_infer body arg [] Γ _ atype).trans bt

end Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArena.OpenBinding
