module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedNameExchange

/-! # Exact first-order freshness on the finite support of a firing
The semantic definition quantifies over independently chosen substitutions
for the existing state and the rule. In a nontrivial free term algebra this
is equivalent to a finite test: every *used* local opens to a different
variable outside the state's support. Nothing is required of unused locals.
A compound opening can align as a term without being a fresh opening. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FreshOpeningAdmission
open Mettapedia.Logic.LP
open FiniteOpeningObservation (FO)
open OneFrame (frames Terms)
variable {σ : LPSignature} [DecidableEq σ.vars] {O : Type} {P : Program (Terms (Term σ))}
abbrev World := FiniteOpeningObservation.World
abbrev Event (σ : LPSignature) (O : Type) (P : Program (Terms (Term σ))) := NominalFiringRuns.Event (FO σ) O P

def locals (f : Event σ O P) := Scope.termsUnknowns f.rule.terms

/-- Decompose quantification over terms into constraints on the finite
support; the assignment still acts on compound opening images. -/
theorem coordinates (s : World σ O) (f : Event σ O P) :
    f.Fresh (frames (FO σ)) s ↔ ∀ state rule_ : Subst σ, ∃ combined : Subst σ,
      (∀ a ∈ Scope.stateUnknowns s, combined a = state a) ∧
      (∀ x ∈ locals f, combined.applyTerm (f.opening x) = rule_ x) := by
  constructor
  · intro fresh state rule_
    obtain ⟨σ',old,new_⟩ := fresh PUnit.unit state rule_
    refine ⟨σ',?_,?_⟩
    · intro a ha
      obtain ⟨t,mentioned,occurs⟩ := (Scope.unknowns_iff_stateUnknowns s a).mpr ha
      have eq := old t mentioned
      change σ'.applyTerm ((Subst.id _).applyTerm t) = state.applyTerm t at eq
      rw [Subst.applyTerm_id] at eq
      exact Scope.agree_of_applyTerm_eq t eq a occurs
    · intro a ha
      obtain ⟨t,member,occurs⟩ := Scope.mem_termsUnknowns.mp ha
      have eq := new_ t member
      change σ'.applyTerm (f.opening.applyTerm t) = rule_.applyTerm t at eq
      rw [← Subst.applyTerm_comp] at eq
      exact Scope.agree_of_applyTerm_eq t eq a occurs
  · intro h _ state rule_
    obtain ⟨σ',old,new_⟩ := h state rule_
    refine ⟨σ',?_,?_⟩
    · intro t mentioned
      change σ'.applyTerm ((Subst.id _).applyTerm t) = state.applyTerm t
      rw [Subst.applyTerm_id]
      exact Subst.applyTerm_congr (fun a occurs => old a ((Scope.unknowns_iff_stateUnknowns s a).mp ⟨t,mentioned,occurs⟩))
    · intro t member
      change σ'.applyTerm (f.opening.applyTerm t) = rule_.applyTerm t
      rw [← Subst.applyTerm_comp]
      exact Subst.applyTerm_congr (fun a occurs => new_ a (Scope.mem_termsUnknowns.mpr ⟨t,member,occurs⟩))

def name? : Term σ → Option σ.vars
  | .var a => some a
  | _ => none

omit [DecidableEq σ.vars] in
theorem variable_exact (t : Term σ) (a : σ.vars) : name? t = some a ↔ t = .var a := by
  cases t <;> simp [name?]

def accepts (state used : Finset σ.vars) (θ : Subst σ) : Bool :=
  decide (∀ x ∈ used, (name? (θ x)).isSome) &&
    decide (∀ x ∈ used, ∀ y ∈ state, name? (θ x) ≠ some y) &&
    decide (∀ x ∈ used, ∀ y ∈ used, name? (θ x) = name? (θ y) → x = y)

theorem accepts_exact (state used : Finset σ.vars) (θ : Subst σ) :
    accepts state used θ = true ↔ ∀ x ∈ used, ∃ a, θ x = .var a ∧ a ∉ state ∧ ∀ y ∈ used, θ y = .var a → y = x := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨shape,apart⟩,inj⟩ x hx
    obtain ⟨a,ok⟩ := Option.isSome_iff_exists.mp (shape x hx)
    exact ⟨a,(variable_exact ..).mp ok,fun h => apart x hx a h ok,
      fun y hy eq => inj y hy x hx (((variable_exact ..).mpr eq).trans ok.symm)⟩
  · intro each
    refine ⟨⟨fun x hx => ?_,fun x hx a ha eq => ?_⟩,fun x hx y hy eq => ?_⟩
    · obtain ⟨a,eq,_⟩ := each x hx; simp [eq,name?]
    · obtain ⟨b,hb,out,_⟩ := each x hx
      rw [hb] at eq; cases eq; exact out ha
    · obtain ⟨a,xa,_,unique⟩ := each y hy
      exact unique x hx ((variable_exact ..).mp (eq.trans ((variable_exact ..).mpr xa)))

theorem sound (s : World σ O) (f : Event σ O P) (accept : accepts (Scope.stateUnknowns s) (locals f) f.opening = true) :
    f.Fresh (frames (FO σ)) s := by
  classical
  have good := (accepts_exact ..).mp accept
  apply (coordinates ..).mpr
  intro state rule_
  let pre (a : σ.vars) := ∃ x ∈ locals f, f.opening x = .var a
  let combine : Subst σ := fun a => if hit : pre a then rule_ hit.choose else state a
  refine ⟨combine,?_,?_⟩
  · intro a member
    have denied : ¬pre a := by
      rintro ⟨x,inside,xa⟩
      obtain ⟨b,xb,fresh,_⟩ := good x inside
      rw [xa] at xb; cases xb; exact fresh member
    simp [combine,denied]
  · intro x member
    obtain ⟨a,xa,_,unique⟩ := good x member
    have hit : pre a := ⟨x,member,xa⟩
    have same := unique hit.choose hit.choose_spec.1 hit.choose_spec.2
    rw [xa]; change combine a = rule_ x; simp [combine,hit,same]

theorem complete [Nontrivial (Term σ)] (s : World σ O) (f : Event σ O P)
    (fresh : f.Fresh (frames (FO σ)) s) : accepts (Scope.stateUnknowns s) (locals f) f.opening = true := by
  have any := (coordinates ..).mp fresh
  obtain ⟨undo,_,roundtrip⟩ := any (Subst.id _) (Subst.id _)
  apply (accepts_exact ..).mpr
  intro x hx
  have back := roundtrip x hx
  change undo.applyTerm (f.opening x) = .var x at back
  cases h : f.opening x with
  | const _ => rw [h] at back; cases back
  | app _ _ => rw [h] at back; cases back
  | var a =>
    refine ⟨a,rfl,?_,?_⟩
    · intro member
      obtain ⟨u,v,diff⟩ := exists_pair_ne (Term σ)
      obtain ⟨common,state,rule_⟩ := any (fun _ => u) (fun _ => v)
      have left := state a member
      have right := rule_ x hx; rw [h] at right
      exact diff (left.symm.trans right)
    · intro y hy ya
      have right := roundtrip y hy
      rw [ya] at right; rw [h] at back
      exact Term.var.inj (right.symm.trans back)

theorem exact_fresh [Nontrivial (Term σ)] (s : World σ O) (f : Event σ O P) :
    accepts (Scope.stateUnknowns s) (locals f) f.opening = true ↔ f.Fresh (frames (FO σ)) s :=
  ⟨sound s f,complete s f⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FreshOpeningAdmission
