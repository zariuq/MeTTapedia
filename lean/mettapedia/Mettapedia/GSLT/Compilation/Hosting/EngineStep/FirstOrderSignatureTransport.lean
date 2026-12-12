module

public import Mathlib.Logic.Function.Basic
public import TCalcSpec.FirstOrder

/-!
# First-order comparisons under an injective signature map

Constructor identities can change without altering a first-order equation
walk. Variables, substitutions, the occurs check, and the fuel bound follow
the same execution. This is the first-order route of the paper guard check.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.FirstOrderSignatureTransport

open TCalcSpec.Theory

variable {α β : Type}

mutual

def mapSymbols (ρ : α → β) : FOTerm α → FOTerm β
  | .var v => .var v
  | .app h fields => .app (ρ h) (mapFields ρ fields)

def mapFields (ρ : α → β) : List (FOTerm α) → List (FOTerm β)
  | [] => []
  | t :: ts => mapSymbols ρ t :: mapFields ρ ts

end

def mapEquation (ρ : α → β) (e : FOTerm α × FOTerm α) : FOTerm β × FOTerm β :=
  (mapSymbols ρ e.1, mapSymbols ρ e.2)

def mapSolution (ρ : α → β) (σ : FOSubst α) : FOSubst β :=
  fun v => mapSymbols ρ (σ v)

private theorem renameHead [DecidableEq α] [DecidableEq β] (ρ : α → β) (inj : Function.Injective ρ)
    (a b : α) : (ρ a == ρ b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simpa only [beq_iff_eq] using inj.eq_iff

mutual

theorem renameBeq [DecidableEq α] [DecidableEq β] (ρ : α → β) (inj : Function.Injective ρ) :
    ∀ a b, foBeq (mapSymbols ρ a) (mapSymbols ρ b) = foBeq a b
  | .app ah as, .app bh bs => by
      simp only [mapSymbols, foBeq, renameHead ρ inj, renameFieldsBeq ρ inj as bs]
  | .var _, .var _ | .var _, .app _ _ | .app _ _, .var _ => rfl

private theorem renameFieldsBeq [DecidableEq α] [DecidableEq β] (ρ : α → β) (inj : Function.Injective ρ) :
    ∀ as bs, foBeqList (mapFields ρ as) (mapFields ρ bs) = foBeqList as bs
  | a :: as, b :: bs => by
      simp only [mapFields, foBeqList, renameBeq ρ inj a b, renameFieldsBeq ρ inj as bs]
  | [], [] | [], _ :: _ | _ :: _, [] => rfl

end

theorem mapSymbols_injective [DecidableEq α] [DecidableEq β] (ρ : α → β) (inj : Function.Injective ρ) :
    Function.Injective (mapSymbols ρ) := by
  intro a b eq
  rw [← foBeq_iff, ← renameBeq ρ inj, eq]
  exact (foBeq_iff _ _).mpr rfl

mutual

private theorem renameOccurs (ρ : α → β) (v : Nat) : ∀ t,
    occursFO v (mapSymbols ρ t) = occursFO v t
  | .app _ fields => renameOccursList ρ v fields
  | .var _ => rfl

private theorem renameOccursList (ρ : α → β) (v : Nat) : ∀ fields,
    occursFOList v (mapFields ρ fields) = occursFOList v fields
  | [] => rfl
  | t :: ts => by simp only [mapFields, occursFOList, renameOccurs ρ v t, renameOccursList ρ v ts]

end

mutual

private theorem renameApply (ρ : α → β) (σ : FOSubst α) : ∀ t,
    mapSymbols ρ (applySub σ t) = applySub (mapSolution ρ σ) (mapSymbols ρ t)
  | .app h fields => congrArg (FOTerm.app (ρ h)) (renameApplyList ρ σ fields)
  | .var _ => rfl

private theorem renameApplyList (ρ : α → β) (σ : FOSubst α) : ∀ fields,
    mapFields ρ (applySubList σ fields) = applySubList (mapSolution ρ σ) (mapFields ρ fields)
  | [] => rfl
  | t :: ts => by
      simp only [applySubList, mapFields, renameApply ρ σ t, renameApplyList ρ σ ts]

end

private theorem renameSingle (ρ : α → β) (v : Nat) (t : FOTerm α) :
    mapSolution ρ (singleSub v t) = singleSub v (mapSymbols ρ t) := by
  funext x
  simp only [mapSolution, singleSub]
  split <;> rfl

private theorem renameComposition (ρ : α → β) (σ τ : FOSubst α) :
    mapSolution ρ (compSub σ τ) = compSub (mapSolution ρ σ) (mapSolution ρ τ) :=
  funext (fun x => renameApply ρ σ (τ x))

private theorem renameEqs (ρ : α → β) (σ : FOSubst α) (eqs : List (FOTerm α × FOTerm α)) :
    (applyEqs σ eqs).map (mapEquation ρ) = applyEqs (mapSolution ρ σ) (eqs.map (mapEquation ρ)) := by
  simp only [applyEqs, List.map_map]
  apply List.map_congr_left
  rintro ⟨a, b⟩ _
  simp [mapEquation, renameApply]

private theorem renameZip (ρ : α → β) : ∀ as bs,
    zipArgs? (mapFields ρ as) (mapFields ρ bs) = (zipArgs? as bs).map (List.map (mapEquation ρ))
  | a :: as, b :: bs => by
      simp [mapFields, zipArgs?, renameZip ρ as bs, Option.map_map, Function.comp_def, mapEquation]
  | [], [] | [], _ :: _ | _ :: _, [] => rfl

private theorem renameTest [DecidableEq α] [DecidableEq β] (ρ : α → β) (inj : Function.Injective ρ)
    (a b : FOTerm α) : (mapSymbols ρ a == mapSymbols ρ b) = (a == b) := renameBeq ρ inj a b

private theorem substMove (ρ : α → β) (v : Nat) (t : FOTerm α) (eqs : List (FOTerm α × FOTerm α)) :
    applyEqs (singleSub v (mapSymbols ρ t)) (eqs.map (mapEquation ρ)) =
      (applyEqs (singleSub v t) eqs).map (mapEquation ρ) := by
  rw [renameEqs, renameSingle]

theorem unifyFO_rename [DecidableEq α] [DecidableEq β] (ρ : α → β) (inj : Function.Injective ρ) :
    ∀ fuel eqs, unifyFOAux fuel (eqs.map (mapEquation ρ)) = (unifyFOAux fuel eqs).map (mapSolution ρ)
  | 0, _ | _ + 1, [] => rfl
  | fuel + 1, (a, b) :: rest => by
      simp only [List.map_cons, mapEquation, unifyFOAux, renameTest ρ inj]
      split
      · exact unifyFO_rename ρ inj fuel rest
      · cases a with
        | var x =>
            simp only [mapSymbols, renameOccurs]
            split
            · rfl
            · rw [substMove, unifyFO_rename ρ inj, Option.map_map, Option.map_map]
              congr 1
              funext σ
              rw [Function.comp_apply, Function.comp_apply, renameComposition, renameSingle]
        | app f as =>
            cases b with
            | var x =>
                change (if occursFO x (mapSymbols ρ (.app f as)) then none else _) = Option.map (mapSolution ρ) _
                simp only [renameOccurs]
                split
                · rfl
                · have moved := substMove ρ x (.app f as) rest
                  simp only [mapSymbols] at moved
                  rw [moved, unifyFO_rename ρ inj, Option.map_map, Option.map_map]
                  congr 1
                  funext σ
                  simp only [Function.comp_apply, renameComposition, renameSingle, mapSymbols]
            | app g bs =>
                simp only [mapSymbols, renameHead ρ inj, renameZip]
                split
                · cases zipArgs? as bs with
                  | none => rfl
                  | some pairs =>
                      change unifyFOAux fuel (pairs.map (mapEquation ρ) ++ rest.map (mapEquation ρ)) = _
                      rw [← List.map_append, unifyFO_rename ρ inj]
                · rfl

theorem refutedFO_rename [DecidableEq α] [DecidableEq β] (ρ : α → β) (inj : Function.Injective ρ) :
    ∀ fuel eqs, refutedFOAux fuel (eqs.map (mapEquation ρ)) = refutedFOAux fuel eqs
  | 0, _ | _ + 1, [] => rfl
  | fuel + 1, (a, b) :: rest => by
      simp only [List.map_cons, mapEquation, refutedFOAux, renameTest ρ inj]
      split
      · exact refutedFO_rename ρ inj fuel rest
      · cases a with
        | var x =>
            simp only [mapSymbols, renameOccurs]
            split
            · rfl
            · rw [substMove, refutedFO_rename ρ inj]
        | app f as =>
            cases b with
            | var x =>
                change (if occursFO x (mapSymbols ρ (.app f as)) then true else _) = _
                simp only [renameOccurs]
                split
                · rfl
                · have moved := substMove ρ x (.app f as) rest
                  simp only [mapSymbols] at moved
                  rw [moved, refutedFO_rename ρ inj]
            | app g bs =>
                simp only [mapSymbols, renameHead ρ inj, renameZip]
                split
                · cases zipArgs? as bs with
                  | none => rfl
                  | some pairs =>
                      change refutedFOAux fuel (pairs.map (mapEquation ρ) ++ rest.map (mapEquation ρ)) = _
                      rw [← List.map_append, refutedFO_rename ρ inj]
                · rfl

theorem separatedFO_rename [DecidableEq α] [DecidableEq β] (ρ : α → β) (inj : Function.Injective ρ)
    (σ : FOSubst α) (apart : List (FOTerm α × FOTerm α)) :
    separatedFO (mapSolution ρ σ) (apart.map (mapEquation ρ)) = separatedFO σ apart := by
  simp only [separatedFO, List.all_map, Function.comp_def]
  congr 1
  funext e
  rcases e with ⟨a, b⟩
  simp [mapEquation, ← renameApply, (mapSymbols_injective ρ inj).eq_iff]

mutual

theorem vars_rename (ρ : α → β) : ∀ t acc, foVars (mapSymbols ρ t) acc = foVars t acc
  | .app _ fields, acc => varsList_rename ρ fields acc
  | .var _, _ => rfl

private theorem varsList_rename (ρ : α → β) : ∀ fields acc, foVarsList (mapFields ρ fields) acc = foVarsList fields acc
  | [], _ => rfl
  | t :: ts, acc => by simp only [mapFields, foVarsList, vars_rename ρ t acc, varsList_rename ρ ts]

end

#print axioms unifyFO_rename
#print axioms refutedFO_rename

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.FirstOrderSignatureTransport
