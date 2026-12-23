module

public import Mettapedia.GSLT.Compilation.Correctness.DependentConditions

/-!
# Typing a curried abstraction at a rule instance

Substitution can put a lambda in function position whose body is another
unannotated lambda. Inference of the inner lambda alone has no domain.
Read the argument types from the application and propagate the expected
result backwards. Replay checks the original term, including all arguments.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ApplicationFormation

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments
open _root_.Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Standard (decoder choices)
open FormationSensitiveElaboration (check synth align)

variable (e : Entry)

/-- A partial application of an unannotated lambda can return a family
whose later domains still mention the actual argument. Generalize the
expected result over that argument. Weakening under each binder keeps
a local variable distinct from the argument being abstracted. -/
def abstractAt {n m : Nat} (ρ : Ren n m) (i : Fin m) (x t : Tower.Tm n) : Tower.Tm m :=
  if t = x then .var i else
  match t with
  | .var j => .var (ρ j)
  | .const c => .const c
  | .head h => .head h
  | .pi a b => .pi (abstractAt ρ i x a) (abstractAt (liftRen ρ) i.succ (rename wk x) b)
  | .sigma a b => .sigma (abstractAt ρ i x a) (abstractAt (liftRen ρ) i.succ (rename wk x) b)
  | .id a u v => .id (abstractAt ρ i x a) (abstractAt ρ i x u) (abstractAt ρ i x v)
  | .lam b => .lam (abstractAt (liftRen ρ) i.succ (rename wk x) b)
  | .app f a => .app (abstractAt ρ i x f) (abstractAt ρ i x a)
  | .pair a b => .pair (abstractAt ρ i x a) (abstractAt ρ i x b)
  | .fst p => .fst (abstractAt ρ i x p)
  | .snd p => .snd (abstractAt ρ i x p)
  | .refl a => .refl (abstractAt ρ i x a)
termination_by structural t

private theorem restore {n m : Nat} (ρ : Ren n m) (σ : Sub Tower.Head m n) (i : Fin m)
    (x t : Tower.Tm n) (left : ∀ j, σ (ρ j) = .var j) (hit : σ i = x) :
    subst σ (abstractAt ρ i x t) = t := by
  have lifted {k l} (u : Ren k l) (v : Sub Tower.Head l k) (h : ∀ j, v (u j) = .var j) :
      ∀ j, liftSub v (liftRen u j) = .var j := by
    intro j
    cases j using Fin.cases with
    | zero => rfl
    | succ r =>
      change rename wk (v (u r)) = _
      rw [h]; rfl
  induction t generalizing m <;> rw [abstractAt] <;> split
  all_goals first
    | rename_i eq; exact hit.trans eq.symm
    | rfl
    | apply left
    | simp only [subst]; congr 1 <;> first
      | apply_assumption <;> assumption
      | apply_assumption <;> first
        | exact lifted ρ σ left
        | exact congrArg (rename wk) hit

theorem inst_abstract {n : Nat} (x t : Tower.Tm n) :
    inst0 x (abstractAt wk 0 x t) = t :=
  restore wk (subst0 x) 0 x t (fun _ => rfl) rfl


mutual

/-- Synthesis of a partial application may itself require checking an
argument containing an applied abstraction. The declaration supplies
the argument type at every successive port. -/
def inferAt : Nat → {n : Nat} → Tower.Ctx n → Tower.Tm n →
    Option (FormationSensitiveElaboration.Inferred Tower.Head decoder.Code n)
  | 0,_,_,_ => none
  | k+1,_,Γ,t => do
    if let some ok := synth (rules e) choices (k+1) Γ t then return ok
    let .app f x := t | none
    let h ← inferAt k Γ f
    let ft := choices.normalize k h.type
    let .pi u v := ft | none
    let fn ← align (rules e) choices k Γ f h.type ft h.evidence
    let arg ← checkAt k Γ x u
    return ⟨inst0 x v,.appElim u v fn arg⟩

def checkAt : Nat → {n : Nat} → Tower.Ctx n → Tower.Tm n → Tower.Tm n →
    Option (FormationSensitiveElaboration.Code Tower.Head decoder.Code n)
  | 0,_,_,_,_ => none
  | k+1,_,Γ,t,a => do
    if let some ok := check (rules e) choices (k+1) Γ t a then return ok
    match t with
    | .app f x =>
      if let some h := inferAt k Γ f then
        let functionType := choices.normalize k h.type
        let .pi u v := functionType | none
        let fn ← align (rules e) choices k Γ f h.type functionType h.evidence
        let arg ← checkAt k Γ x u
        align (rules e) choices k Γ t (inst0 x v) a (.appElim u v fn arg)
      else
        let arg ← inferAt k Γ x
        let attempt := fun body => do
          let fn ← checkAt k Γ f (.pi arg.type body)
          align (rules e) choices k Γ t (inst0 x body) a (.appElim arg.type body fn arg.evidence)
        let fixed := rename wk a
        if let some ok := attempt fixed then return ok
        let family := abstractAt wk 0 x a
        guard (family != fixed)
        attempt family
    | .lam b =>
      let funType := choices.normalize k a
      let .pi u v := funType | none
      let formed ← synth (rules e) choices k Γ funType
      let .head level := formed.type | none
      let body ← checkAt k (Γ.snoc u) b v
      align (rules e) choices k Γ t funType a (.lamIntro level formed.evidence body)
    | _ => none

end

def field (fuel : Nat) : (q : Check) → Option q.Proof
  | .scope Γ => FormationSensitiveElaboration.context (rules e) choices fuel Γ
  | .field Γ t a => do
    return ⟨← FormationSensitiveElaboration.context (rules e) choices fuel Γ,← checkAt e fuel Γ t a⟩

/-- Store the typed evidence at creation time. A request for its
ith field must not run type inference again. -/
def prepare (fuel : Nat) : (qs : List Check) → Option (Receipts qs)
  | [] => some (fun i => Fin.elim0 i)
  | q :: qs => do
    let head ← field e fuel q
    let rest ← prepare fuel qs
    return fun i => Fin.cases (motive := fun j => ((q :: qs).get j).Proof) head rest i

def issue (fuel : Nat) (qs : List Check) : Option (Receipts qs) := do
  let proof ← prepare e fuel qs
  if replay e qs proof then some proof else none

theorem issued {fuel : Nat} {qs : List Check} {h : Receipts qs}
    (ok : issue e fuel qs = some h) : Valid e qs := by
  obtain ⟨p,_,checked⟩ := Option.bind_eq_some_iff.mp ok
  split at checked
  · exact (replay_iff e qs).mp ⟨p,by assumption⟩
  · contradiction

#print axioms inst_abstract

end Mettapedia.GSLT.Compilation.Correctness.ApplicationFormation
