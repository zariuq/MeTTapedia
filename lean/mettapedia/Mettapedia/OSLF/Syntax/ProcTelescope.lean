module

public import Mettapedia.OSLF.Syntax.ProcSupport

/-!
# Compile once, then supply the message

The interface contains one slot per distinct use, in order of first
occurrence. All values in a slot have its declared sort. Substituting
under binders is the ordinary simultaneous operation of the signature.
A single template works for every assignment, even open assignments,
without reinspecting the named body at delivery.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ProcMigration

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene


open FiniteAssignment

variable {Γ : Ctx psig}

def fromInputs (e : Values psig inputSort Γ) : Scope Γ where
  active := ⟨fun x => e (.datum,x),fun x => e (.channel,x)⟩
  quoted := ⟨fun x => e (.quotedDatum,x),fun x => e (.quotedChannel,x)⟩

theorem get_fromInputs (e : Values psig inputSort Γ) (i : Request) :
    (fromInputs e).get i = e i := by
  obtain ⟨k,x⟩ := i; cases k <;> rfl

def requests (p : Proc) := (uses p).eraseDups

theorem requested {p : Proc} {i : Request} : i ∈ requests p ↔ i ∈ uses p :=
  List.mem_eraseDups

def parameters (ks : List Request) : Scope (ks.map inputSort) :=
  fromInputs (formalInputs psig inputSort ks)

/-- Both fields are independent of the eventual assignment. An ill-shaped
body (for example a drop of a non-quotation) can fail at this point. -/
structure OpenProcess where
  inputs : List Request
  term : Option (P (inputs.map inputSort))

def compileBody (p : Proc) : OpenProcess :=
  ⟨requests p,(parameters (requests p)).process p⟩

def OpenProcess.apply (b : OpenProcess) (v : Scope Γ) : Option (P Γ) := do
  let t ← b.term
  let σ ← supply (sort := inputSort) v.get b.inputs
  return bind σ t

theorem OpenProcess.domain (b : OpenProcess) (v : Scope Γ) :
    (b.apply v).isSome ↔ b.term.isSome ∧ ∀ i ∈ b.inputs, (v.get i).isSome := by
  rw [← supply_iff (S := psig) (sort := inputSort) v.get]
  unfold OpenProcess.apply
  cases b.term <;> cases supply (S := psig) (sort := inputSort) v.get b.inputs <;> simp

theorem parameters_filled (v : Scope Γ) (ks : List Request)
    {σ : Sub psig (ks.map inputSort) Γ}
    (given : supply (S := psig) (sort := inputSort) v.get ks = some σ) :
    ∀ i ∈ ks, ((parameters ks).map σ).get i = v.get i := by
  intro i hi
  rw [Scope.get_map,parameters,get_fromInputs,recovers _ _ given,ite_eq_left hi]

/-- Every valuation is interpreted by filling the same telescope. No
successful translation or well-formedness of the target is assumed. -/
theorem apply_exact (p : Proc) (v : Scope Γ) : (compileBody p).apply v = v.process p := by
  unfold OpenProcess.apply compileBody
  dsimp only
  cases given : supply (S := psig) (sort := inputSort) v.get (requests p) with
  | none =>
    have absent : v.process p = none := by
      cases h : v.process p with
      | none => rfl
      | some t =>
        have needs := (reads_process p).needs (v := v) (by rw [h]; rfl)
        have filled := (supply_iff (S := psig) (sort := inputSort) v.get (requests p)).mpr
          (fun i hi => needs i (requested.mp hi))
        rw [given] at filled
        contradiction
    rw [absent]
    cases (parameters (requests p)).process p <;> rfl
  | some σ =>
    have agree := (reads_process p).same (v := (parameters (requests p)).map σ) (w := v)
      (fun i hi => parameters_filled v _ given i (requested.mpr hi))
    rw [Scope.process_map] at agree
    rw [← agree]
    cases (parameters (requests p)).process p <;> rfl

theorem Scope.Defines.presence {v : Scope Γ} {xs : List ℕ} (h : v.Defines xs) (i : Request) :
    (v.get i).isSome ↔ i.2 ∈ xs := by
  obtain ⟨k,x⟩ := i
  have via {α : Type} {value : Option α} (eq : value.isSome = xs.contains x) :
      value.isSome ↔ x ∈ xs := by rw [eq,List.contains_iff_mem]
  cases k
  · exact via (h.active x).1
  · exact via (h.active x).2
  · exact via (h.quoted x).1
  · exact via (h.quoted x).2

theorem scope_criterion (xs : List ℕ) (p : Proc) :
    procWF xs p ↔ (compileBody p).term.isSome ∧ ∀ i ∈ requests p, i.2 ∈ xs := by
  have avail := translate_defines xs
  rw [← translate_iff,← apply_exact,OpenProcess.domain]
  exact and_congr_right (fun _ => forall_congr' (fun i =>
    forall_congr' (fun _ => avail.presence i)))

theorem template_domain (p : Proc) :
    (compileBody p).term.isSome ↔ ∃ xs : List ℕ, procWF xs p := by
  constructor
  · intro h
    exact ⟨(requests p).map Prod.snd,(scope_criterion _ p).mpr
      ⟨h,fun i hi => List.mem_map.mpr ⟨i,hi,rfl⟩⟩⟩
  · rintro ⟨xs,h⟩
    exact ((scope_criterion xs p).mp h).1

def OpenProcess.deliver (b : OpenProcess) (s : Subst) := b.apply (closed.after s)

theorem substitution_exact (p : Proc) (v : Scope Γ) (s : Subst) :
    (compileBody p).apply (v.after s) = v.process (substProc s p) := by
  rw [apply_exact,process_subst]

theorem deliver_exact (p : Proc) (s : Subst) :
    (compileBody p).deliver s = (checkedSubstProc s p).bind closed.process := by
  rw [OpenProcess.deliver,apply_exact,checked_delivery]

theorem deliver_domain (p : Proc) (s : Subst) :
    ((compileBody p).deliver s).isSome = (checkedSubstProc s p).isSome := by
  rw [OpenProcess.deliver,apply_exact,delivery_domain]
  dsimp only [checkedSubstProc]
  cases procWF [] (substProc s p) <;> rfl

end Mettapedia.OSLF.Binding.ProcMigration
