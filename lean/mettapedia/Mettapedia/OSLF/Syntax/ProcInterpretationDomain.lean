module

public import Mettapedia.OSLF.Syntax.ProcInterpretation

/-!
# Exact domain of the named-to-intrinsic translation

A lexical context supplies both uses of each declared variable.
In such a context translation succeeds exactly on the processes
accepted by the existing well-formedness predicate.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ProcMigration

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene

variable {Γ : Ctx psig} {xs : List ℕ} {u : Valuation Γ} {v : Scope Γ}

def Valuation.Defines (u : Valuation Γ) (xs : List ℕ) : Prop :=
  ∀ x, (u.data x).isSome = xs.contains x ∧ (u.channel x).isSome = xs.contains x

structure Scope.Defines (v : Scope Γ) (xs : List ℕ) : Prop where
  active : v.active.Defines xs
  quoted : v.quoted.Defines xs

theorem Valuation.Defines.push (h : u.Defines xs) (i : ℕ) : (u.push i).Defines (i :: xs) := by
  intro x
  by_cases eq : i = x
  · subst i; simp [Valuation.push]
  · simp [Valuation.push,eq, (h x).1,(h x).2,Ne.symm eq]

theorem Scope.Defines.push (h : v.Defines xs) (i : ℕ) : (v.push i).Defines (i :: xs) :=
  ⟨h.active.push i,h.quoted.push i⟩

theorem Scope.Defines.under (h : v.Defines xs) (ys : List ℕ) :
    (v.under ys).Defines (ys ++ xs) := by
  induction ys with
  | nil => exact h
  | cons y ys ih => exact ih.push y

theorem Scope.Defines.seal (h : v.Defines xs) : v.seal.Defines xs :=
  ⟨h.quoted,h.quoted⟩

theorem closed_defines : closed.Defines [] := ⟨fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩

theorem name_ok (h : u.Defines xs) (n : Name) : (u.name n).isSome = nameWF xs n := by
  cases n with
  | var x => exact (h x).2
  | _ => rfl

mutual
theorem value_ok (h : u.Defines xs) : ∀ d : Data, (u.value d).isSome = dataWF xs d
  | .atom _ => rfl
  | .var x => (h x).1
  | .name n => by rw [Valuation.value,Option.isSome_map,name_ok h]; rfl
  | .tuple ds => by rw [Valuation.value,Option.isSome_map,values_ok h]; rfl
termination_by structural d => d

theorem values_ok (h : u.Defines xs) : ∀ ds : List Data, (u.values ds).isSome = dataListWF xs ds
  | [] => rfl
  | d :: ds => by
    rw [Valuation.values,dataListWF,← value_ok h,← values_ok h]
    cases u.value d <;> cases u.values ds <;> rfl
termination_by structural ds => ds
end

mutual
theorem patterns_ok : ∀ ps : List Pat, patListWF ps
  | [] => rfl
  | p :: ps => by rw [patListWF,pattern_ok p,patterns_ok ps]; rfl
termination_by structural ps => ps

theorem pattern_ok : ∀ p : Pat, patWF p
  | .tuple ps => patterns_ok ps
  | .atom _ | .wild | .bind _ => rfl
termination_by structural p => p
end

theorem channels_ok (h : u.Defines xs) (cs : List JoinClause) :
    (u.channels cs).isSome = joinClausesWF xs cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [Valuation.channels,joinClausesWF,joinClauseWF,pattern_ok,Bool.and_true,← name_ok h,← ih]
    cases u.name c.channel <;> cases u.channels cs <;> rfl

theorem input_ok (v : Scope Γ) (kind : InputKind) (cs : List JoinClause)
    (b : Option (P (locals (joinClausesVars cs).length Γ))) :
    (v.input kind cs b).isSome = ((v.active.channels cs).isSome && b.isSome) := by
  rw [Scope.input,listen]
  cases h : v.active.channels cs with
  | none => rfl
  | some ns =>
    cases b with
    | none => rfl
    | some body =>
      have form : (testsOf cs).length = (prepareInput body ns).1 ∧
          ((testsOf cs).flatMap patVars).length = (joinClausesVars cs).length := by
        rw [prepare_width,v.active.channels_width h]
        exact ⟨test_count cs,test_width cs⟩
      simp only [Option.bind_eq_bind,Option.bind_some,buildInput,dite_eq_left form]
      rfl

mutual
theorem process_ok : ∀ {Γ} {v : Scope Γ} {xs : List ℕ}, v.Defines xs →
    ∀ p : Proc, (v.process p).isSome = procWF xs p
  | _,_,_,_,.nil => rfl
  | _,v,xs,h,.send n d => by
    rw [Scope.process,Scope.emit,procWF,← name_ok h.active,← value_ok h.active]
    cases v.active.name n <;> cases v.active.value d <;> rfl
  | _,v,xs,h,.par ps => by
    rw [Scope.process,Option.isSome_map,processes_ok h,procWF]
  | _,v,xs,h,.recv _ _ p | _,v,xs,h,.contract _ _ p
  | _,v,xs,h,.join _ p | _,v,xs,h,.pjoin _ p
  | _,v,xs,h,.join2 _ _ _ _ p | _,v,xs,h,.pjoin2 _ _ _ _ p => by
    simp only [Scope.process]
    rw [input_ok,channels_ok h.active,process_ok (h.under _) p]
    simp only [procWF,joinBodyCtx,joinClausesWF,joinClauseWF,joinClausesVars,joinClauseVars,
      Bool.and_true,List.append_nil,List.append_assoc,Bool.and_assoc]
  | _,_,_,h,.quote p => by rw [Scope.process,Option.isSome_map,process_ok h.seal,procWF]
  | _,_,_,h,.fresh x p => by rw [Scope.process,Option.isSome_map,process_ok (h.push x),procWF]
  | _,_,_,h,.drop p => by
    rw [Scope.process]
    cases p <;> try rfl
    rw [isQuote,ite_eq_left rfl,Option.isSome_map,process_ok h,procWF,procWF]
termination_by structural _ _ _ _ p => p

theorem processes_ok : ∀ {Γ} {v : Scope Γ} {xs : List ℕ}, v.Defines xs →
    ∀ ps : List Proc, (v.processes ps).isSome = procListWF xs ps
  | _,_,_,_,[] => rfl
  | _,v,xs,h,p::ps => by
    rw [Scope.processes,procListWF,← process_ok h p,← processes_ok h ps]
    cases v.process p <;> cases v.processes ps <;> rfl
termination_by structural _ _ _ _ ps => ps
end

theorem translate_defines (xs : List ℕ) : (Scope.translate xs).Defines xs := by
  induction xs with
  | nil => exact closed_defines
  | cons x xs ih => exact ih.push x

theorem translate_iff (xs : List ℕ) (p : Proc) :
    ((Scope.translate xs).process p).isSome ↔ procWF xs p :=
  iff_of_eq (congrArg (· = true) (process_ok (translate_defines xs) p))

end Mettapedia.OSLF.Binding.ProcMigration
