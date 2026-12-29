module

public import Mettapedia.Languages.Lean.Spec.RecursiveCalls

/-!
# Applying the chosen method to a constructor

After the constructor fields have been supplied, each outstanding
induction hypothesis takes its recursive call at the type proved for
that very occurrence. The result depends on the fields and indices,
and is independent of the proofs of the hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.MethodApplication

open Expr Lean4Lean Revision
open Recursors (Policy)
open RecursorApplication (Installed)
open MethodConclusion (methods amount object result ihs body)
open RecursivePremise (fields types types_length hypotheses)
open RecursiveCalls (binders boundFields target ret output)
open MotiveTyping (params variableAt)

variable {t : Theory} {r : Layout.Request} {d : InductDecl} {p : Policy}
    {Γ xs args : List Expr} {i j k n m : Nat} {c : Constructor} {fs : List Field}

theorem shift_independent (xs : List Expr) (m k i : Nat) :
    liftTel m (k+i) (indepTel i xs) =
      indepTel i (xs.map (fun x => x.liftN m k)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [indepTel_cons,List.map_cons,indepTel_cons,liftTel_cons,
      liftN_liftN_comm x i m 0 k (Nat.zero_le _),Nat.add_assoc k i,ih]

theorem inst_independent (xs : List Expr) (x : Expr) (k : Nat) :
    instTel x k (indepTel (k+1) xs) = indepTel k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons a xs ih =>
    rw [indepTel_cons,instTel_cons,inst_liftN_gap _ _ _ _ _ (by omega) (by omega),
      ih,indepTel_cons]

theorem supply {J : Block.Judgment} {U : Nat}
    (ok : List.Forall₂ (J.HasType U Γ) args xs) :
    J.ArgsWF U Γ args (indepTel 0 xs) := by
  induction ok with
  | nil => trivial
  | cons first _ ih =>
    rw [indepTel_cons,liftN_zero,Block.Judgment.ArgsWF,inst_independent]
    exact ⟨first,ih⟩

theorem independent_result (x : Expr) (args : List Expr) :
    (x.liftN args.length).substArgs args = x := by
  have plug := substAll_eq_substArgs args 0 (x.liftN args.length)
  rw [liftN_zero] at plug
  have gap := ProductFormation.fillGap x args.reverse 0
  rw [List.length_reverse] at gap
  exact plug.symm.trans gap

def calls (d : InductDecl) (p : Policy) (c : Constructor) :=
  (InductDecl.recFields c.fields).map (p.recursiveField d true c.fields.length)

theorem arguments (stage : Installed t r p) (entry : (i,c) ∈ r.d.ctors) :
    (familyJ t r.safety).ArgsWF (p.arity r.d) (binders r.d p c).reverse (calls r.d p c)
      (liftTel r.d.nminors c.fields.length (ihs r.d p c)) := by
  unfold ihs
  rw [show c.fields.length = c.fields.length+0 from rfl,shift_independent]
  apply supply
  unfold calls hypotheses
  rw [List.map_map]
  generalize equal : InductDecl.recFields c.fields = positions
  have retained : ∀ a ∈ positions, a ∈ InductDecl.recFields c.fields := fun _ h => equal.symm ▸ h
  clear equal
  induction positions with
  | nil => exact .nil
  | cons a pos ih =>
    exact .cons (RecursiveCalls.call stage entry (retained a List.mem_cons_self))
      (ih fun _ found => retained _ (List.mem_cons_of_mem _ found))

theorem lifted (d : InductDecl) (p : Policy) (i k : Nat) (c : Constructor) :
    body d p i k c = (body d p i 0 c).liftN k := by
  have value : object d p d.ntypes k i c = (object d p d.ntypes 0 i c).liftN k := by
    rw [← MethodConclusion.move_object,← MethodConclusion.move_object,liftN_zero]
  have args : result d p d.ntypes k c = (result d p d.ntypes 0 c).map (·.liftN k) := by
    simp only [result,liftN_zero,List.map_map,Function.comp_def]
  rw [body,body,liftN,liftN_appN,value,args,variableAt,variableAt,liftN_bvar,
    ite_eq_right (Nat.not_lt_zero _),
    show 0+c.fields.length+(d.ntypes-1-i)+k = k+c.fields.length+(d.ntypes-1-i) by omega]

theorem after_methods (d : InductDecl) (p : Policy) (i : Nat) (c : Constructor) :
    (body d p i 0 c).liftN d.nminors c.fields.length = output d p i c := by
  have value :
      (object d p d.ntypes 0 i c).liftN d.nminors c.fields.length = target d p i c := by
    rw [← RecursiveCalls.target_eq,← MethodConclusion.move_object,← MethodConclusion.move_object,
      liftN_zero,liftN_zero,liftN_liftN_merge _ _ _ _ _ (by omega) (by omega)]
  have args : (result d p d.ntypes 0 c).map (·.liftN d.nminors c.fields.length) = ret d p c := by
    simp only [result,ret,List.map_map,Function.comp_def,liftN_zero,
      liftN_liftN_merge _ d.ntypes d.nminors c.fields.length c.fields.length (by omega) (by omega)]
  rw [body,output,liftN,liftN_appN,value,args,variableAt,variableAt,liftN_bvar,
    ite_eq_right (by omega),show 0+c.fields.length+(d.ntypes-1-i)+d.nminors =
      c.fields.length+d.nminors+(d.ntypes-1-i) by omega]

theorem filled (d : InductDecl) (p : Policy) (i : Nat) (c : Constructor) :
    ((body d p i (ihs d p c).length c).liftN d.nminors (c.fields.length + (ihs d p c).length)).substArgs
      (calls d p c) = output d p i c := by
  have size : (ihs d p c).length = (calls d p c).length := by
    simp [ihs,calls,hypotheses]
  rw [lifted,liftN_liftN_comm _ _ _ _ _ (Nat.zero_le _),size,independent_result,after_methods]


theorem position (hit : d.ctors[m]? = some (i,c)) (p : Policy) :
    LocalTyLookup ((p.prefixTel d).reverse.map .cdecl) (d.nminors-1-m)
      ((p.minor d i c).liftN d.nminors) := by
  let table := d.ctors.map (fun (j,c) => p.minor d j c)
  have read : table[m]? = some (p.minor d i c) := by
    unfold table
    rw [List.getElem?_map,hit,Option.map_some]
  have found := TelescopeMovement.member [] ((p.motives d).reverse ++ params d p) read
  have size : table.length = d.nminors := List.length_map ..
  rw [size,List.nil_append,List.length_nil,Nat.zero_add,Nat.zero_add] at found
  rw [Policy.prefixTel,List.reverse_append,List.reverse_append]
  exact found

theorem at_fields (stage : Installed t r p) (hit : r.d.ctors[m]? = some (i,c)) :
    let nf := c.fields.length
    let fn := appN (.bvar (nf+(r.d.nminors-1-m))) (bvarsFrom 0 nf)
    familyJ t r.safety (p.arity r.d) (binders r.d p c).reverse fn fn
      ((forallTel (ihs r.d p c) (body r.d p i (ihs r.d p c).length c)).liftN r.d.nminors nf) := by
  have fn := Derives.bvar (t := t) (U := p.arity r.d) (safety := r.safety) (position hit p)
  rw [MethodConclusion.form,TelescopeMovement.lift_products,Nat.zero_add,fields,
    TelescopeSegments.merge _ _ _ _ _ (by omega) (by omega),length_liftTel,types_length] at fn
  have applied := Derives.openTel stage.closed fn
  rw [← List.map_append,length_liftTel,types_length,liftN_bvar,ite_eq_right (Nat.not_lt_zero _),
    Nat.add_comm (r.d.nminors-1-m)] at applied
  rw [binders,List.reverse_append]
  exact applied

def rhs (d : InductDecl) (p : Policy) (m : Nat) (c : Constructor) :=
  appN (.bvar (c.fields.length + (d.nminors - 1 - m)))
    (bvarsFrom 0 c.fields.length ++ calls d p c)

theorem right (stage : Installed t r p) (hit : r.d.ctors[m]? = some (i,c)) :
    familyJ t r.safety (p.arity r.d) (binders r.d p c).reverse
      (rhs r.d p m c) (rhs r.d p m c) (output r.d p i c) := by
  have fn := at_fields stage hit
  dsimp only at fn
  rw [TelescopeMovement.lift_products] at fn
  have all := TelescopeMovement.apply_arguments fn (arguments stage (List.mem_of_getElem? hit))
  rw [filled] at all
  rw [rhs,appN_append]
  exact all

end Mettapedia.Languages.Lean.Spec.MethodApplication
