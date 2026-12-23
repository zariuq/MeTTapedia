module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedScopedChanges

/-!
# Capture avoidance and substitution of ordered proof trees

Each field uses the lift at its own capture depth. Substitution acts
on a stored result exactly as it acts on that binding when it is
encountered again. It commutes with every selected rule image,
including the proof and term of every nested call.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open ContextSubstitution (Assignment substitute lift)

def Term.scoped (n : Nat) (u : Term) := u.value.isWellScopedAt (n+u.depth)

def within (n : Nat) (bs : Fields) : Bool := bs.all fun b => b.2.scoped n

mutual
def Proof.scoped (n : Nat) : Proof → Bool
  | .rule _ bs ws => within n bs && allWithin n ws
  | .base z => within n z
  | .step d y ms z => d.scoped n && y.scoped n && within n ms && within n z
  | .group ws => allWithin n ws

def allWithin (n : Nat) : List Proof → Bool
  | [] => true
  | w :: ws => w.scoped n && allWithin n ws
end

def Application.scoped (n : Nat) (a : Application) :=
  a.start.isWellScopedAt (n+a.depth) && a.proof.scoped n && a.finish.isWellScopedAt (n+a.depth)

namespace Change

def Respects (f : Change) (n m : Nat) :=
  ∀ d (x : Pattern), x.isWellScopedAt (n+d) → (f.term d x).isWellScopedAt (m+d)

variable {f : Change} {n m : Nat}

theorem Respects.within (h : f.Respects n m) {bs : Fields} (valid : within n bs) :
    within m (f.fields bs) := by
  rw [Scoped.within,List.all_eq_true] at valid ⊢
  intro t hit
  obtain ⟨u,mem,rfl⟩ := List.mem_map.mp hit
  exact h _ _ (valid u mem)

mutual
theorem Respects.proof (h : f.Respects n m) : ∀ w : Proof, w.scoped n → (f.proof w).scoped m
  | .rule ..,ok => by
    simp only [Proof.scoped,Change.proof,Bool.and_eq_true] at ok ⊢
    exact ⟨h.within ok.1,Respects.proofs h _ _ _ ok.2⟩
  | .base ..,ok => h.within ok
  | .step ..,ok => by
    simp only [Proof.scoped,Change.proof,Bool.and_eq_true] at ok ⊢
    exact ⟨⟨⟨Respects.proof h _ ok.1.1.1,h _ _ ok.1.1.2⟩,h.within ok.1.2⟩,h.within ok.2⟩
  | .group ..,ok => Respects.proofs h _ _ _ ok

theorem Respects.proofs (h : f.Respects n m) : ∀ k j ws,
    allWithin n ws → allWithin m (f.proofs k j ws)
  | _,_,[],_ => rfl
  | k,j,w :: ws,ok => by
    rw [allWithin,Bool.and_eq_true] at ok
    rw [Change.proofs]
    split
    · rw [allWithin,Bool.and_eq_true]
      exact ⟨Respects.proof h _ ok.1,Respects.proofs h _ _ _ ok.2⟩
    · exact Respects.proofs h _ _ _ ok.2
end

theorem Respects.act (h : f.Respects n m) {a : Application} (ok : a.scoped n) :
    (f.act a).scoped m := by
  simp only [Application.scoped,Change.act,Bool.and_eq_true] at ok ⊢
  exact ⟨⟨h _ _ ok.1.1,h.proof _ ok.1.2⟩,h _ _ ok.2⟩

theorem assignment (σ : Context n m) : (assign σ.val).Respects n m :=
  fun d _ ok => ContextSubstitution.substitute_wellScoped (σ.property.lift d) ok

theorem interpretation (p : Layout) : (send p).Respects n n :=
  fun _ _ ok => p.image.plan.natural.scopedAt ok

theorem local_index (σ : Assignment) (d i : Nat) (localIndex : i < d) :
    (assign σ).term d (.bvar i) = .bvar i := by
  simp [assign,substitute,lift,localIndex]

theorem ambient (σ : Assignment) (d i : Nat) :
    (assign σ).term d (.bvar (d+i)) = Substitution.liftBVars 0 d (σ i) := by
  simp [assign,substitute,lift]

theorem assign_id : assign Pattern.bvar = identity := by
  unfold assign identity
  simp [show substitute Pattern.bvar = id from funext ContextSubstitution.substitute_id]

theorem assign_comp (σ τ : Assignment) :
    (assign σ).comp (assign τ) = assign (fun i => substitute τ (σ i)) := by
  have eq : (fun d => substitute (lift d τ) ∘ substitute (lift d σ)) =
      fun d => substitute (lift d (fun i => substitute τ (σ i))) := by
    funext d x
    rw [Function.comp_apply,ContextSubstitution.substitute_comp,ContextSubstitution.lift_comp]
  unfold comp assign
  rw [eq]
  rfl

theorem send_comp (p q : Layout) : (send p).comp (send q) = send (p.comp q) := rfl

theorem natural (p : Layout) (σ : Assignment) :
    (assign σ).comp (send p) = (send p).comp (assign (p.image.plan.term ∘ σ)) := by
  have eq : (fun d => p.image.plan.term ∘ substitute (lift d σ)) =
      fun d => substitute (lift d (p.image.plan.term ∘ σ)) ∘ p.image.plan.term := by
    funext d x
    exact p.image.binder σ d x
  have all (n : Nat) : Layout.rank (fun _ => true) n = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [Layout.rank,ih]
  simp [comp,assign,send,eq]
  funext i j
  simp [Layout.both,all]

theorem commute (p : Layout) (σ : Assignment) (a : Application) :
    (send p).act ((assign σ).act a) =
      (assign (p.image.plan.term ∘ σ)).act ((send p).act a) := by
  rw [← act_comp,natural,act_comp]

end Change

def Application.specialize (a : Application) (σ : Assignment) := ((Change.assign σ).act a).erase

theorem specialize (p : Layout) (σ : Assignment) (a : Application) :
    p.send (a.specialize σ) =
      ((Change.send p).act a).specialize (p.image.plan.term ∘ σ) := by
  rw [Application.specialize,← Change.send_erase,Change.commute]
  rfl

#print axioms Change.Respects.act
#print axioms Change.assign_comp
#print axioms Change.natural
#print axioms specialize

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped
