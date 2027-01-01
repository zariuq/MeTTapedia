module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecordReadback
public import Mettapedia.Languages.Lean.Spec.Versions.MinorSelection

/-!
# Recovering a saved specialization from any recursor

Each signature and right side includes all the motives. A copied
family's motive contains the saved arguments under its index binders.
Even if the ordinary public block is unchanged, changing one of these
arguments outside its alpha class changes every signature and every
right side, including those for constructors without fields.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record

open Lean4Lean (VLevel)

variable {a b : Term} {xs ys : List Term}

theorem decorated_lift (t : Term) (n k : Nat) :
    decorations (t.liftN n k) = decorations t := by
  rw [decorations,Term.alpha,Term.compare_lift,Term.marks_lift]
  rfl

theorem decorated_level (t : Term) (ls : List VLevel) :
    decorations (t.instL ls) = decorations t := by
  have stable (e : Term) : ∀ k, (Term.map (VLevel.inst ls) (fun _ i => .bvar i) k e).marks =
      e.marks := by
    induction e <;> simp [Term.map,Term.marks, *]
  rw [decorations,Term.alpha,Term.compare_instL]
  exact stable _ _

theorem decorated_indep (k : Nat) (xs : List Term) :
    (Term.indepTel k xs).map decorations = xs.map decorations := by
  induction xs generalizing k <;> simp [Term.indepTel,decorated_lift, *]

private theorem application (len : xs.length = ys.length)
    (same : decorations (a.appN xs) = decorations (b.appN ys)) :
    decorations a = decorations b ∧ xs.map decorations = ys.map decorations := by
  induction xs generalizing a b ys with
  | nil => cases ys <;> first | exact ⟨same,rfl⟩ | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [Term.appN,Term.appN] at same
      obtain ⟨both,rest⟩ := ih (Nat.succ.inj len) same
      obtain ⟨head,arg⟩ := Term.Marks.app.inj both
      exact ⟨head,by rw [List.map_cons,List.map_cons,show decorations x = decorations y from arg,rest]⟩

private theorem product (len : xs.length = ys.length)
    (same : decorations (Term.forallTel xs a) = decorations (Term.forallTel ys b)) :
    decorations a = decorations b := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | exact same | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      exact ih (Nat.succ.inj len) (Term.Marks.forallE.inj same).2.2

private theorem restore_terms (plain : xs.map Term.erase = ys.map Term.erase)
    (same : xs.map decorations = ys.map decorations) :
    xs.map Term.alpha = ys.map Term.alpha := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨p,q⟩ := List.cons.inj plain
      obtain ⟨c,d⟩ := List.cons.inj same
      rw [List.map_cons,List.map_cons,term_exact.mpr ⟨p,c⟩,ih q d]

private theorem pi_append (xs ys : List Term) (t : Term) :
    Term.forallTel (xs ++ ys) t = Term.forallTel xs (Term.forallTel ys t) := by
  induction xs <;> simp [Term.forallTel, *]

private theorem lambda_append (xs ys : List Term) (t : Term) :
    Term.lamTel (xs ++ ys) t = Term.lamTel xs (Term.lamTel ys t) := by
  induction xs <;> simp [Term.lamTel, *]

namespace Plan

variable {p q : Plan} {j : Nat} {C : Container}

private theorem applied_prefix (here : p.block.containerOf j = some C)
    (there : q.block.containerOf j = some C)
    (len : (p.stored j).length = (q.stored j).length) (n : Nat)
    (same : decorations (applied p.block p.stored j n none (Term.bvarsFrom 0 n)) =
      decorations (applied q.block q.stored j n none (Term.bvarsFrom 0 n))) :
    (p.stored j).map decorations = (q.stored j).map decorations := by
  simp only [applied,here,there] at same
  have both := (application (by simp [len]) same).2
  rw [List.map_append,List.map_append] at both
  simpa [Function.comp_def,decorated_lift] using List.append_cancel_right both

theorem Supplied.length (left : Supplied p) :
    p.front.length = p.block.nparams + p.block.ntypes + p.block.nminors := by
  rw [← List.length_map (f := Term.erase),left.front,Recursors.Policy.prefix_length]

private theorem motive_member (left : Supplied p) (right : Supplied q)
    (same : p.block = q.block) (inside : j < p.block.ntypes)
    (front : p.front.map Term.alpha = q.front.map Term.alpha) :
    decorations (p.motive j) = decorations (q.motive j) := by
  have all := congrArg (List.map Term.marks) front
  rw [List.map_map,List.map_map] at all
  change p.front.map decorations = q.front.map decorations at all
  have lp : (p.localTypes p.sites.parameters).length = p.block.params.length := by
    rw [← List.length_map (f := Term.erase),erase_locals,left.sites.parameters,List.length_map]
  have lq : (q.localTypes q.sites.parameters).length = q.block.params.length := by
    rw [← List.length_map (f := Term.erase),erase_locals,right.sites.parameters,List.length_map]
  simp only [Plan.front,List.map_append,decorated_indep] at all
  have first := List.append_inj_left all (by simp [lp,lq,same])
  have motives := List.append_inj_right first (by simp [lp,lq,same])
  rw [List.map_map,List.map_map,← same] at motives
  exact List.map_inj_left.mp motives j (List.mem_range.mpr inside)

theorem saved_of_front (left : Supplied p) (right : Supplied q)
    (same : p.block = q.block) (here : p.block.containerOf j = some C)
    (front : p.front.map Term.alpha = q.front.map Term.alpha) :
    (p.stored j).map Term.alpha = (q.stored j).map Term.alpha := by
  have inside : j < p.block.ntypes := by
    apply Nat.lt_of_not_ge
    intro outside
    rw [InductDecl.containerOf,List.getElem?_eq_none outside] at here
    contradiction
  have there : q.block.containerOf j = some C := by rw [← same,here]
  have plain := (left.saved here).trans (right.saved there).symm
  have len := congrArg List.length plain
  simp only [List.length_map] at len
  have lengths := congrArg List.length (left.indices inside)
  have lengths' := congrArg List.length (right.indices (same ▸ inside))
  simp only [List.length_map,← same] at lengths lengths'
  have size := lengths.trans lengths'.symm
  have both := motive_member left right same inside front
  unfold motive at both
  have subject := (Term.Marks.forallE.inj (product size both)).2.1
  change decorations (p.level _) = decorations (q.level _) at subject
  rw [level,level,decorated_level,decorated_level,← size] at subject
  exact restore_terms plain (applied_prefix here there len _ subject)

theorem signature_front (left : Supplied p) (right : Supplied q) (same : p.block = q.block)
    {i k : Nat} (agree : (p.signature i).alpha = (q.signature k).alpha) :
    p.front.map Term.alpha = q.front.map Term.alpha := by
  simp only [signature,pi_append,Term.alpha,Term.compare_forallTel] at agree
  exact ((Term.forallTel_inj (by simp [left.length,right.length,same])).mp agree).1

theorem rhs_front (left : Supplied p) (right : Supplied q) (same : p.block = q.block)
    {i k m n : Nat} {c d : Constructor} (agree : (p.rhs m i c).alpha = (q.rhs n k d).alpha) :
    p.front.map Term.alpha = q.front.map Term.alpha := by
  simp only [rhs,binders,lambda_append,Term.alpha,Term.compare_lamTel] at agree
  exact ((Term.lamTel_inj (by simp [left.length,right.length,same])).mp agree).1

/-- This conclusion does not need injectivity of computational keys,
nor that the policies have the same elimination strength. -/
theorem changed_argument (left : Supplied p) (right : Supplied q)
    (same : p.block = q.block) (here : p.block.containerOf j = some C)
    (different : (p.stored j).map Term.alpha ≠ (q.stored j).map Term.alpha) :
    (∀ risk i, check (p.publicAt risk i) (q.publicAt risk i) = false) ∧
    (∀ m i c, (p.rhs m i c).alpha ≠ (q.rhs m i c).alpha) := by
  have diff : p.front.map Term.alpha ≠ q.front.map Term.alpha :=
    fun h => different (saved_of_front left right same here h)
  constructor
  · intro risk i
    apply Bool.eq_false_iff.mpr
    intro yes
    exact diff (signature_front (i := i) (k := i) left right same (check_parts.mp yes).2.1)
  · intro m i c yes
    exact diff (rhs_front left right same yes)

end Plan
end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record
