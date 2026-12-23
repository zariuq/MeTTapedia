module

public import Mettapedia.Languages.MeTTa.PeTTa.OperandMachine

/-!
# Capturing the names read by a PeTTa operand

Each distinct variable supplies one argument, independent of the number of
occurrences or the size of the caller's environment. An absent binding
supplies the free variable itself. This keeps the code stable when an edit
changes which of these names have a value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.BoundOperands

open OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst atomFreeVars)

def support (a : Atom) := (atomFreeVars a).dedup

def capture (σ : Subst) (xs : List String) : Subst :=
  xs.map fun x => (x,applySubst σ (.var x))

theorem capture_names (σ : Subst) (xs : List String) : names (capture σ xs) = xs := by
  simp [names,capture,Function.comp_def]

theorem capture_lookup (σ : Subst) {x : String} {xs : List String} (mem : x ∈ xs) :
    (capture σ xs).lookup x = some (applySubst σ (.var x)) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases h : y = x
    · subst y; simp [capture,Subst.lookup]
    · have h' := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm h))
      simpa [capture,Subst.lookup,h] using h'

mutual
  theorem agrees (σ τ : Subst) : ∀ a : Atom,
      (∀ x ∈ atomFreeVars a, applySubst σ (.var x) = applySubst τ (.var x)) →
      applySubst σ a = applySubst τ a
    | .var x,h => h x (by simp [atomFreeVars])
    | .grounded _,_ | .symbol _,_ => by simp [applySubst]
    | .expression es,h => by
      rw [applySubst,applySubst,agrees_fields σ τ es (by simpa [atomFreeVars] using h)]

  theorem agrees_fields (σ τ : Subst) : ∀ es : List Atom,
      (∀ x ∈ atomFreeVars.atomFreeVarsList es, applySubst σ (.var x) = applySubst τ (.var x)) →
      applySubst.applySubstList σ es = applySubst.applySubstList τ es
    | [],_ => by simp [applySubst.applySubstList]
    | a :: es,h => by
      rw [atomFreeVars.atomFreeVarsList] at h
      rw [applySubst.applySubstList,applySubst.applySubstList,
        agrees σ τ a fun x mem => h x (List.mem_append_left _ mem),
        agrees_fields σ τ es fun x mem => h x (List.mem_append_right _ mem)]
end

theorem projected (σ : Subst) (a : Atom) :
    applySubst (capture σ (support a)) a = applySubst σ a := by
  apply agrees
  intro x mem
  rw [applySubst,capture_lookup σ (by simpa [support] using mem)]
  rfl

def specialize (σ : Subst) (a : Atom) := run (capture σ (support a)) a

theorem specialize_eq (σ : Subst) (a : Atom) : specialize σ a = some (applySubst σ a) := by
  rw [specialize,run_eq,projected]

theorem payload_once (σ : Subst) (a : Atom) :
    (names (capture σ (support a))).Nodup ∧
    (values (capture σ (support a))).length = (support a).length := by
  rw [capture_names]
  exact ⟨List.nodup_dedup _,by simp [values,capture]⟩

theorem same_program (σ τ : Subst) (a : Atom) :
    compile (names (capture σ (support a))) a = compile (names (capture τ (support a))) a := by
  rw [capture_names,capture_names]

theorem edit (σ τ : Subst) (a : Atom)
    (same : ∀ x ∈ support a, applySubst σ (.var x) = applySubst τ (.var x)) :
    capture σ (support a) = capture τ (support a) := by
  apply List.map_congr_left
  intro x mem
  simp only [same x mem]

theorem reuse (σ τ : Subst) (a : Atom)
    (same : ∀ x ∈ support a, applySubst σ (.var x) = applySubst τ (.var x)) :
    specialize σ a = specialize τ a := by
  rw [specialize,specialize,edit σ τ a same]

end Mettapedia.Languages.MeTTa.PeTTa.BoundOperands
