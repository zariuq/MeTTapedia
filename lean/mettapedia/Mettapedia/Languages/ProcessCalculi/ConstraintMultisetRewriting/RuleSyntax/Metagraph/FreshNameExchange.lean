module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Scope.Renaming
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Scope.Isolation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Examples

/-! # Two independent firings that publish fresh first-order unknowns

The addresses are *not* permuted. Switching the order of the two calls
sends the allocator's first name to the other destination. The existing
scope action on terms relates the resulting states; inspecting the raw
identifier separates them. The program has no guards or shared tells.
This is not a swap licence for arbitrary effects under restriction. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FreshNameExchange
open Mettapedia.Logic.LP
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Controls (atoms action)
open Examples (Tm X E)
open MeTTaCalculus.OccurrenceCommits (fire)
abbrev names (v : Nat) : Term atoms := .var v

def mint : Rule Tm := ⟨PUnit.unit,⟨[],[],[],[],[names 0]⟩,[]⟩
def program : Program Tm := {mint}
def event (o v : Nat) : Firing Nat E program PUnit.unit :=
  ⟨mint,⟨PUnit.unit,rfl⟩,PUnit.unit,fun _ => names v,⟨[],[],[o]⟩,[]⟩

def store (live : Finset Nat) (read : Nat → Term atoms) : State Tm Nat := ⟨PUnit.unit,[],live,read⟩
def put (read : Nat → Term atoms) (o v : Nat) := Function.update read o (names v)

private theorem fresh (live : Finset Nat) (read : Nat → Term atoms) (o v : Nat)
    (unused : ∀ i ∈ live, read i ≠ names v) : (event o v).Fresh X (store live read) := by
  intro _ g h
  refine ⟨fun i => if i = v then h 0 else g i,?_,?_⟩
  · rintro t (empty | empty | ⟨i,hi,rfl⟩)
    · cases empty
    · cases empty
    · have diff := unused i hi
      change Subst.applyTerm (fun j => if j = v then h 0 else g j) ((Subst.id atoms).applyTerm (read i)) =
        g.applyTerm (read i)
      rw [Subst.applyTerm_id]
      cases he : read i with
      | const _ => rfl
      | var z =>
        have nz : z ≠ v := by rintro rfl; exact diff he
        simp [Subst.applyTerm,nz]
      | app f _ => exact nomatch f
  · intro t hmem
    have same : t = names 0 := by simpa [event,mint,Rule.terms] using hmem
    subst t; change (if v = v then h 0 else g v) = h 0
    simp

theorem commit (live : Finset Nat) (read : Nat → Term atoms) (o v : Nat)
    (address : o ∉ live) (unused : ∀ i ∈ live, read i ≠ names v) :
    RuleDomains.Fires (E := E) (.roots program) X (store live read)
      (store (insert o live) (put read o v)) (fun _ => true,fun _ _ _ => true) := by
  apply (RuleDomains.roots_exact ..).mpr
  refine ⟨event o v,(admits_iff (event o v)).mpr ⟨fresh live read o v unused,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [event,mint]
  · refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [event,store,Selection.commit,address]
  · exact ⟨PUnit.unit,Subst.id atoms,fun _ h => nomatch h⟩
  · intro c hm; cases hm
  · intro c hm; cases hm
  · have labs : (event o v).row X (store live read) = read := by
      funext i; exact Subst.applyTerm_id _
    change (⟨PUnit.unit,[],fire live ((event o v).selection.commit (T := Unit)),
      relabel ((event o v).row X (store live read)) [o] [names v]⟩ : State Tm Nat) = _
    rw [labs]
    simp [event,store,fire,Selection.commit,put,relabel]
    funext j; by_cases eq : j = o <;> simp [eq]

abbrev issue := RuleDomains.Fires (O := Nat) (E := E) (.roots program) X
abbrev allow : (.roots program : RuleDomains.Source PUnit Tm).Permissions Nat :=
  (fun _ => true,fun _ _ _ => true)

theorem exchange (live : Finset Nat) (read : Nat → Term atoms) (left right a b : Nat)
    (lr : left ≠ right) (ab : a ≠ b) (lf : left ∉ live) (rf : right ∉ live)
    (privateA : ∀ i ∈ live, read i ≠ names a) (privateB : ∀ i ∈ live, read i ≠ names b) :
    let source := store live read
    let l := store (insert left live) (put read left a)
    let r := store (insert right live) (put read right a)
    let first := store (insert right (insert left live)) (put (put read left a) right b)
    let second := store (insert left (insert right live)) (put (put read right a) left b)
    issue source l allow ∧ issue l first allow ∧ issue source r allow ∧ issue r second allow ∧
      Scope.Congruent (Scope.renameState (Scope.permutation (sig := atoms) (Equiv.swap a b)) first) second ∧ first.label left ≠ second.label left := by
  dsimp only
  have freeB (o : Nat) : ∀ i ∈ insert o live, put read o a i ≠ names b := by
    intro i hi; by_cases eq : i = o
    · subst i; simpa [put] using ab
    · simpa [put,Function.update_of_ne eq] using privateB i (by simpa [eq] using hi)
  refine ⟨commit _ _ _ _ lf privateA,
    commit _ _ _ _ (by simp [Ne.symm lr,rf]) (freeB left),
    commit _ _ _ _ rf privateA,
    commit _ _ _ _ (by simp [lr,lf]) (freeB right),?_,?_⟩
  · have fixed (i : Nat) (hi : i ∈ live) : (Scope.permSubst (sig := atoms) (Equiv.swap a b)).applyTerm (read i) = read i := by
      cases h : read i with
      | const _ => rfl
      | app f _ => exact nomatch f
      | var v =>
        have va : v ≠ a := by rintro rfl; exact privateA i hi h
        have vb : v ≠ b := by rintro rfl; exact privateB i hi h
        change Term.var (Equiv.swap a b v) = Term.var v
        rw [Equiv.swap_apply_of_ne_of_ne va vb]
    refine ⟨fun _ => Iff.rfl,Finset.insert_comm ..,?_⟩
    intro i hi
    change i ∈ insert right (insert left live) at hi
    change (Scope.permSubst (sig := atoms) (Equiv.swap a b)).applyTerm (put (put read left a) right b i) = put (put read right a) left b i
    by_cases il : i = left
    · subst i; simp [put,lr,names,Scope.permSubst]
    · by_cases ir : i = right
      · subst i; simp [put,il,names,Scope.permSubst]
      · simpa [put,il,ir] using fixed i (by simpa [il,ir] using hi)
  · simpa [store,put,lr] using ab

/-- Reusing a live name is rejected by the ordinary opening condition,
even when the output address is genuinely new. -/
theorem reused_name_refused (v : Nat) :
    ¬ (event 1 v).Admits X (store {0} (fun _ => names v)) := by
  intro admitted
  obtain ⟨combine,old,opened⟩ := admitted.1.1 PUnit.unit
    (fun _ => Term.const 0) (fun _ => Term.const 1)
  have oldValue := old (names v) (Or.inr (Or.inr ⟨0,Finset.mem_singleton_self _,rfl⟩))
  have newValue := opened (names 0) (by simp [event,mint,Rule.terms])
  change (combine v : Term atoms) = .const 0 at oldValue
  change (combine v : Term atoms) = .const 1 at newValue
  have bad := oldValue.symm.trans newValue
  cases bad

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FreshNameExchange
