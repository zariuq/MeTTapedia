module

public import Mettapedia.Languages.Lean.Spec.RecursorApplication

/-!
# Typing the recursive calls of a computation equation

Only the family signature and its earlier theory are available.
In particular the equation to be justified is never used to type a
recursive call. The same application lemma handles the left side of
the equation and every recursive field of the chosen constructor.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RecursiveCalls

open Expr Lean4Lean Revision
open Recursors (Policy)
open RecursorApplication (Installed locals)
open MethodConclusion (methods amount object result)
open RecursivePremise (fields types fields_length)
open TelescopeSegments (under raised subject total)
open MotiveTyping (indices base params variableAt)

variable {t : Theory} {r : Layout.Request} {d : InductDecl} {p : Policy}
    {Γ xs args : List Expr} {i j k n m : Nat} {c : Constructor} {fs : List Field}

/-- All the local names between the parameters and the fields. -/
def between (d : InductDecl) (p : Policy) :=
  (methods d p).reverse ++ (p.motives d).reverse

theorem width (d : InductDecl) (p : Policy) : (between d p).length = d.ntypes + d.nminors := by
  rw [between,List.length_append,List.length_reverse,List.length_reverse,
    amount,MotiveTyping.amount,Nat.add_comm]

theorem before (d : InductDecl) (p : Policy) :
    (p.prefixTel d).reverse = between d p ++ params d p := by
  rw [Policy.prefixTel,List.reverse_append,List.reverse_append,← List.append_assoc]
  rfl

def boundFields (d : InductDecl) (p : Policy) (fs : List Field) :=
  fields d p (d.ntypes + d.nminors) fs

def binders (d : InductDecl) (p : Policy) (c : Constructor) :=
  p.prefixTel d ++ boundFields d p c.fields

theorem scope (d : InductDecl) (p : Policy) (c : Constructor) :
    (binders d p c).reverse = locals d p (boundFields d p c.fields).reverse :=
  List.reverse_append

theorem domains (stage : Installed t r p) (entry : (i,c) ∈ r.d.ctors) :
    (familyJ t r.safety).TelWF (p.arity r.d) [] (binders r.d p c) := by
  rw [binders,FamilyDomains.split,List.append_nil,before]
  have ok := RecursivePremise.at_fields stage.toData entry p (between r.d p)
  rw [width] at ok
  exact ⟨MethodConclusion.binders stage.toData p,ok⟩

def target (d : InductDecl) (p : Policy) (i : Nat) (c : Constructor) :=
  p.liftLevels d (d.ctorApp i c (c.fields.length+d.nminors+d.ntypes) (bvarsFrom 0 c.fields.length))

def ret (d : InductDecl) (p : Policy) (c : Constructor) :=
  c.ret.map fun e => (p.liftLevels d e).liftN (d.ntypes+d.nminors) c.fields.length

def output (d : InductDecl) (p : Policy) (i : Nat) (c : Constructor) :=
  ((variableAt d i (c.fields.length+d.nminors)).appN (ret d p c)).app (target d p i c)

def lhs (d : InductDecl) (p : Policy) (i : Nat) (c : Constructor) :=
  ((p.head d i c.fields.length).appN (ret d p c)).app (target d p i c)

theorem target_eq (d : InductDecl) (p : Policy) (i : Nat) (c : Constructor) :
    object d p (d.ntypes+d.nminors) 0 i c = target d p i c := by
  rw [object,target,show 0 + c.fields.length + (d.ntypes + d.nminors) =
    c.fields.length + d.nminors + d.ntypes by omega]

theorem ret_eq (d : InductDecl) (p : Policy) (c : Constructor) :
    result d p (d.ntypes+d.nminors) 0 c = ret d p c := by
  simp only [result,ret,List.map_map,Function.comp_def,liftN_zero]

theorem left (stage : Installed t r p) (entry : (i,c) ∈ r.d.ctors) :
    let call := lhs r.d p i c
    familyJ t r.safety (p.arity r.d) (binders r.d p c).reverse call call (output r.d p i c) := by
  have actual := MethodConclusion.return_indices stage.toData entry p (between r.d p) []
  have obj := MethodConclusion.constructor stage.toData entry p (between r.d p) []
  simp only [MethodConclusion.locals,List.nil_append,List.length_nil,Nat.zero_add,
    width,target_eq,ret_eq,← before] at actual obj
  have call := stage.cite (Γ := (boundFields r.d p c.fields).reverse)
    (args := ret r.d p c) (x := target r.d p i c) (InductDecl.lt_ntypes_of_mem_ctors entry)
  rw [List.length_reverse,boundFields,fields_length] at call
  rw [scope]
  exact call actual obj

theorem field (stage : Installed t r p) (entry : (k,c) ∈ r.d.ctors)
    (hit : (i,xs,j,args) ∈ InductDecl.recFields c.fields) :
    let d := r.d
    let nf := c.fields.length
    let n := d.ntypes + d.nminors
    let as := raised n nf i xs.length (args.map (p.liftLevels d))
    let obj := subject nf i xs.length
    let call := ((p.head d j (xs.length + nf)).appN as).app obj
    let result := ((variableAt d j (xs.length + nf + d.nminors)).appN as).app obj
    let tel := under n nf i (xs.map (p.liftLevels d))
    familyJ t r.safety (p.arity d) (binders d p c).reverse
      (lamTel tel call) (lamTel tel call) (forallTel tel result) := by
  have data := RecursivePremise.recover stage.closed (stage.constructor entry).1 hit p
    (between r.d p)
  unfold total at data
  rw [width,← before] at data
  let d := r.d
  let nf := c.fields.length
  let n := d.ntypes + d.nminors
  let tel := under n nf i (xs.map (p.liftLevels d))
  let vars := tel.reverse ++ (boundFields d p c.fields).reverse
  have size : vars.length = xs.length+nf := by
    simp [vars,tel,under,boundFields,fields_length,nf]
  have use := stage.cite (Γ := vars) (args := raised n nf i xs.length (args.map (p.liftLevels d)))
    (x := subject nf i xs.length) data.bound
  rw [size] at use
  have ready := use
    (by simpa only [vars,locals,tel,n,boundFields,fields,List.append_assoc] using data.indicesTyped)
    (by simpa only [vars,locals,tel,n,boundFields,fields,List.append_assoc] using data.element)
  dsimp only
  rw [scope]
  apply TelescopeMovement.abstract_terms
  · exact data.domains
  · simpa only [locals,vars,List.append_assoc,tel,n,nf,d,boundFields,fields] using ready


/-- Inserting the method variables under the constructor fields
commutes with the two insertions of a recursive field. -/
theorem through_field (x : Expr) (n i nf k m : Nat) (ok : i ≤ nf) :
    (((x.liftN n (k+i)).liftN (nf-i) k).liftN m (nf+k)) =
      (x.liftN (n+m) (k+i)).liftN (nf-i) k := by
  have move := liftN_liftN_comm (x.liftN n (k+i)) (nf-i) m k (k+i) (by omega)
  rw [show k+i+(nf-i) = nf+k by omega] at move
  rw [move,liftN_liftN_merge _ n m _ _ (by omega) (by omega)]

theorem through_domains (xs : List Expr) (n i nf k m : Nat) (ok : i ≤ nf) :
    liftTel m (nf+k) (liftTel (nf-i) k (liftTel n (k+i) xs)) =
      liftTel (nf-i) k (liftTel (n+m) (k+i) xs) := by
  induction xs generalizing k with
  | nil => rfl
  | cons A xs ih =>
    simp only [liftTel_cons,through_field A _ _ _ _ _ ok]
    rw [show k+i+1=k+1+i by omega]
    exact congrArg (List.cons _) (ih (k+1))

theorem through_subject (nf i arity m : Nat) (ok : i < nf) :
    (subject nf i arity).liftN m (nf+arity) = subject nf i arity := by
  rw [subject,liftN_appN,liftN_bvar_lt (by omega)]
  apply congrArg (appN _)
  apply List.ext_getElem
  · simp
  intro j left right
  have small : j < arity := by simpa using right
  rw [List.getElem_map,MotiveTyping.position small,liftN_bvar_lt (by omega)]

theorem promise (d : InductDecl) (p : Policy) (nf : Nat)
    (xs args : List Expr) (j : Nat) (ok : i < nf) :
    (p.recursiveField d false nf (i,xs,j,args)).liftN d.nminors nf =
    let n := d.ntypes + d.nminors
    let tel := under n nf i (xs.map (p.liftLevels d))
    let obj := subject nf i xs.length
    let as := raised n nf i xs.length (args.map (p.liftLevels d))
    forallTel tel (((variableAt d j (xs.length + nf + d.nminors)).appN as).app obj) := by
  let values := xs.map (p.liftLevels d)
  let objs := args.map (p.liftLevels d)
  simp only [Policy.recursiveField,Bool.false_eq_true,ite_false,List.length_map]
  change (forallTel (under d.ntypes nf i values)
    (((variableAt d j (xs.length+nf)).appN
      (raised d.ntypes nf i xs.length objs)).app (subject nf i xs.length))).liftN d.nminors nf = _
  rw [TelescopeMovement.lift_products]
  have slide := through_domains values d.ntypes i nf 0 d.nminors (Nat.le_of_lt ok)
  simp only [Nat.zero_add,Nat.add_zero] at slide
  have length : (under d.ntypes nf i values).length = xs.length := by simp [values,under]
  rw [length,liftN,through_subject _ _ _ _ ok,liftN_appN]
  have moved : (raised d.ntypes nf i xs.length objs).map (fun a => a.liftN d.nminors (nf+xs.length)) =
      raised (d.ntypes+d.nminors) nf i xs.length objs := by
    simp only [raised,List.map_map,Function.comp_def,through_field _ _ _ _ _ _ (Nat.le_of_lt ok)]
  rw [moved,variableAt,liftN_bvar,ite_eq_right (by omega),
    show xs.length + nf + (d.ntypes - 1 - j) + d.nminors =
      xs.length + nf + d.nminors + (d.ntypes - 1 - j) by omega]
  unfold under
  rw [slide]
  rfl

theorem call (stage : Installed t r p) (entry : (k,c) ∈ r.d.ctors)
    {pos : Nat × List Expr × Nat × List Expr} (hit : pos ∈ InductDecl.recFields c.fields) :
    let nf := c.fields.length
    let arg := p.recursiveField r.d true nf pos
    familyJ t r.safety (p.arity r.d) (binders r.d p c).reverse arg arg
      ((p.recursiveField r.d false nf pos).liftN r.d.nminors nf) := by
  obtain ⟨i,xs,j,args⟩ := pos
  have ok := (InductDecl.mem_recFields hit).choose
  dsimp only
  rw [promise _ _ _ _ _ _ ok]
  simpa only [Policy.recursiveField,ite_true,List.length_map,under,raised,subject] using field stage entry hit

end Mettapedia.Languages.Lean.Spec.RecursiveCalls
