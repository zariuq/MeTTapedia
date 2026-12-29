module

public import Mettapedia.OSLF.Syntax.ProcInputs

/-!
# An interpretation of the named process syntax

A quotation sees the lexical environment as it stood before delivery.
The process under a drop must be a quotation. A fresh scope introduces
one variable. All receivers, including joins, use the same operation
on their ordered input declarations.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ProcMigration

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene

variable {Γ Δ : Ctx psig}

def output (n : N Γ) (d : D Γ) : P Γ := .op .send (.cons n (.cons d .nil))
def quotation (p : P Γ) : P Γ := .op .quote (.cons p .nil)
def dropped (p : P Γ) : P Γ := .op .drop (.cons p .nil)
def restrict (p : P (PSrt.dat :: Γ)) : P Γ := .op .fresh (.cons p .nil)

def Scope.emit (v : Scope Γ) (n : Name) (d : Data) : Option (P Γ) := do
  let c ← v.active.name n
  let x ← v.active.value d
  return output c x

def Scope.input (v : Scope Γ) (kind : InputKind) (cs : List JoinClause)
    (body : Option (P (locals (joinClausesVars cs).length Γ))) : Option (P Γ) :=
  listen (m := (joinClausesVars cs).length) kind (testsOf cs) (v.active.channels cs) body

def isQuote : Proc → Bool
  | .quote _ => true
  | _ => false

mutual
def Scope.process : {Γ : Ctx psig} → Scope Γ → Proc → Option (P Γ)
  | _,_,.nil => some (.op .nil .nil)
  | _,v,.par ps => (v.processes ps).map parallel
  | _,v,.send n d => v.emit n d
  | _,v,.recv n q p =>
    let cs := [JoinClause.mk n q]
    v.input .recv cs ((v.under (joinClausesVars cs)).process p)
  | _,v,.contract n q p =>
    let cs := [JoinClause.mk n q]
    v.input .contract cs ((v.under (joinClausesVars cs)).process p)
  | _,v,.join cs p => v.input .join cs ((v.under (joinClausesVars cs)).process p)
  | _,v,.pjoin cs p => v.input .pjoin cs ((v.under (joinClausesVars cs)).process p)
  | _,v,.join2 n q m r p =>
    let cs := [JoinClause.mk n q,JoinClause.mk m r]
    v.input .join2 cs ((v.under (joinClausesVars cs)).process p)
  | _,v,.pjoin2 n q m r p =>
    let cs := [JoinClause.mk n q,JoinClause.mk m r]
    v.input .pjoin2 cs ((v.under (joinClausesVars cs)).process p)
  | _,v,.quote p => (v.seal.process p).map quotation
  | _,v,.drop p => if isQuote p then (v.process p).map dropped else none
  | _,v,.fresh x p => ((v.push x).process p).map restrict
termination_by structural _ _ p => p

def Scope.processes : {Γ : Ctx psig} → Scope Γ → List Proc → Option (List (P Γ))
  | _,_,[] => some []
  | _,v,p :: ps => do
    let a ← v.process p
    let rest ← v.processes ps
    return a :: rest
termination_by structural _ _ ps => ps
end

abbrev closed := Scope.empty []

/-- The order agrees with the existing named variable lookup. -/
def Scope.translate : (xs : List ℕ) → Scope (ctxOf xs)
  | [] => closed
  | x :: xs => (Scope.translate xs).push x

theorem Scope.emit_map (v : Scope Γ) (σ : Sub psig Γ Δ) (n : Name) (d : Data) :
    (v.map σ).emit n d = (v.emit n d).map (bind σ) := by
  simp only [emit,map,Valuation.name_map,Valuation.value_map]
  cases v.active.name n <;> cases v.active.value d <;> rfl

theorem Scope.input_map (v : Scope Γ) (σ : Sub psig Γ Δ)
    (kind : InputKind) (cs : List JoinClause)
    (body : Option (P (locals (joinClausesVars cs).length Γ))) :
    (v.map σ).input kind cs (body.map (bind (liftSub σ
      (List.replicate (joinClausesVars cs).length PSrt.dat)))) =
    (v.input kind cs body).map (bind σ) := by
  simp only [input,map,Valuation.channels_map]
  exact listen_bind σ _ _ _ _

mutual
theorem Scope.process_map : ∀ {Γ Δ} (v : Scope Γ) (σ : Sub psig Γ Δ) (p : Proc),
    (v.map σ).process p = (v.process p).map (bind σ)
  | _,_,_,_,.nil => rfl
  | _,_,v,σ,.send n d => v.emit_map σ n d
  | _,_,v,σ,.par ps => by
    rw [process,process,processes_map]
    cases v.processes ps with
    | none => rfl
    | some vs => exact congrArg some (parallel_bind σ vs).symm
  | _,_,v,σ,.recv n q p | _,_,v,σ,.contract n q p
  | _,_,v,σ,.join _ p | _,_,v,σ,.pjoin _ p
  | _,_,v,σ,.join2 _ _ _ _ p | _,_,v,σ,.pjoin2 _ _ _ _ p => by
    simp only [process]
    rw [← map_under,process_map,input_map]
  | _,_,v,σ,.quote p => by
    have eq : (v.map σ).seal = v.seal.map σ := rfl
    rw [process,process,eq,process_map]
    cases v.seal.process p <;> rfl
  | _,_,v,σ,.drop p => by
    rw [process,process,process_map]
    split <;> cases v.process p <;> rfl
  | _,_,v,σ,.fresh x p => by
    rw [process,process,← map_push,process_map]
    cases (v.push x).process p <;> rfl
termination_by structural _ _ _ _ p => p

theorem Scope.processes_map : ∀ {Γ Δ} (v : Scope Γ) (σ : Sub psig Γ Δ) (ps : List Proc),
    (v.map σ).processes ps = (v.processes ps).map (List.map (bind σ))
  | _,_,_,_,[] => rfl
  | _,_,v,σ,p :: ps => by
    rw [processes,processes,process_map,processes_map]
    cases v.process p <;> cases v.processes ps <;> rfl
termination_by structural _ _ _ _ ps => ps
end

end Mettapedia.OSLF.Binding.ProcMigration
