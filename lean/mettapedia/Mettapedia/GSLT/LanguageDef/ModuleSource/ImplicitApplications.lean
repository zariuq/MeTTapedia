module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ApplicationContexts
public import Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionLiteralKinds
public import Mettapedia.OSLF.MeTTaIL.BinderReading

/-!
# When the application reader preserves every operand

A constructor context without a formal application uses the implicit
capture convention. A supplied scope specification has already stated
its argument sites. These two source classes give the same result
before and after resolving applications.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualApplications

open Mettapedia.OSLF.MeTTaIL Syntax

/-- A pattern of constructors, variables and binding operations, without
an application of a formal to an argument spine. -/
inductive Unapplied : Pattern → Prop where
  | free (x : String) : Unapplied (.fvar x)
  | bound (i : Nat) : Unapplied (.bvar i)
  | app (op : String) (xs : List Pattern) (regular : op ≠ Pattern.evalHead)
      (each : ∀ x ∈ xs, Unapplied x) : Unapplied (.apply op xs)
  | lam (name : Option String) {x : Pattern} (h : Unapplied x) : Unapplied (.lambda name x)
  | group (n : Nat) (names : List String) {x : Pattern} (h : Unapplied x) : Unapplied (.multiLambda n names x)
  | subst {x y : Pattern} (h : Unapplied x) (k : Unapplied y) : Unapplied (.subst x y)
  | collection (k : CollType) (xs : List Pattern) (more : Option String)
      (each : ∀ x ∈ xs, Unapplied x) : Unapplied (.collection k xs more)

mutual
/-- Decide the syntax condition on a supplied tree. Constructor labels
are disjoint from the application operation by `literalHead_ordinary`. -/
def Unapplied.test : Pattern → Bool
  | .fvar _ | .bvar _ => true
  | .apply op args => op != Pattern.evalHead && Unapplied.testList args
  | .lambda _ t | .multiLambda _ _ t => Unapplied.test t
  | .subst t u => Unapplied.test t && Unapplied.test u
  | .collection _ args _ => Unapplied.testList args
termination_by structural p => p

def Unapplied.testList : List Pattern → Bool
  | [] => true
  | p :: ps => Unapplied.test p && Unapplied.testList ps
termination_by structural ps => ps
end

private theorem tested (args : List Pattern) : Unapplied.testList args = args.all Unapplied.test := by
  induction args <;> simp_all [Unapplied.testList]

@[simp] theorem Unapplied.test_iff (p : Pattern) : Unapplied.test p ↔ Unapplied p := by
  induction p using Pattern.inductionOn with
  | hbvar i => exact ⟨fun _ => .bound i, fun _ => rfl⟩
  | hfvar x => exact ⟨fun _ => .free x, fun _ => rfl⟩
  | happly op xs ih =>
    simp only [test,Bool.and_eq_true,bne_iff_ne,tested,List.all_eq_true]
    constructor
    · exact fun ⟨ok,all⟩ => .app _ _ ok (fun x mem => (ih x mem).mp (all x mem))
    · intro h
      cases h with
      | app _ _ ok all => exact ⟨ok,fun x mem => (ih x mem).mpr (all x mem)⟩
  | hlambda a t ih =>
    rw [test,ih]
    constructor
    · exact .lam a
    · intro h; cases h with | lam _ k => exact k
  | hmultiLambda n ns t ih =>
    rw [test,ih]
    constructor
    · exact .group n ns
    · intro h; cases h with | group _ _ k => exact k
  | hsubst t u left right =>
    rw [test,Bool.and_eq_true,left,right]
    constructor
    · exact fun h => .subst h.1 h.2
    · intro h; cases h with | subst l r => exact ⟨l,r⟩
  | hcollection k xs more ih =>
    rw [test,tested,List.all_eq_true]
    constructor
    · exact fun all => .collection k xs more (fun x mem => (ih x mem).mp (all x mem))
    · intro h
      cases h with
      | collection _ _ _ all => exact fun x mem => (ih x mem).mpr (all x mem)

private theorem list_fixed (locals : List String) (site : RulePatternSite) (addr : List Nat)
    (xs : List Pattern) (all : ∀ x ∈ xs, ∀ path, term locals site path x = pure x) :
    ∀ i, terms locals site addr i xs = pure xs := by
  induction xs with
  | nil => intro i; rfl
  | cons x xs ih =>
    intro i
    simp only [terms,all x List.mem_cons_self,ih (fun y mem => all y (List.mem_cons_of_mem _ mem)),
      pure_bind]

theorem Unapplied.fixed {p : Pattern} (plain : Unapplied p) (locals : List String)
    (site : RulePatternSite) : ∀ path, term locals site path p = pure p := by
  induction plain with
  | free | bound => intro path; rfl
  | lam _ _ ih | group _ _ _ ih => intro path; simp only [term,ih,pure_bind]
  | app op xs regular _ ih =>
    intro path
    simp [term,regular,list_fixed locals site path xs ih]
  | subst _ _ left right => intro path; simp only [term,left,right,pure_bind]
  | collection k xs more _ ih => intro path; simp only [term,list_fixed locals site path xs ih,pure_bind]

theorem unapplied {r : RewriteRule} (empty : r.premises = []) (bare : r.bindings = none)
    (left : Unapplied r.left) (right : Unapplied r.right) : lower r = .ok r := by
  have kept : (collect .rewrite r).run [] = .ok (r,[]) := by
    simp only [collect,empty,List.zipIdx_nil,List.mapM_nil,left.fixed,right.fixed,pure_bind]
    rfl
  simp [lower,lowerAt,addressed,bare,kept,validOperands,bind,Except.bind,pure,Except.pure]

theorem supplied {r : RewriteRule} {d : RuleBindingSpec}
    (stated : r.bindings = some d) (checked : validOperands r) : lower r = .ok r := by
  simp [lower,lowerAt,addressed,stated,checked,bind,Except.bind,pure,Except.pure]

theorem quiet {l : LanguageDef.Source} (empty : l.equations = [])
    (premises : ∀ r ∈ l.rewrites, r.premises = [])
    (ordinary : ∀ r ∈ l.rewrites, lower r = .ok r) :
    language l = .ok l := by
  have clear : conflictingSubject l = none := by
    have clean : l.rewrites.findSome? (fun r =>
        (CoreReduction.freshnessConflict .rewrite r).map (r.name,·)) = none :=
      List.findSome?_eq_none_iff.mpr fun r h => by simp [CoreReduction.freshnessConflict,premises r h]
    simp [conflictingSubject,empty,clean]
  have same : l.rewrites.mapM lower = .ok l.rewrites := by
    generalize h : l.rewrites = xs at ordinary ⊢
    clear h premises
    induction xs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.mapM_cons, ordinary r List.mem_cons_self]
      simp only [bind,Except.bind,ih (fun q mem => ordinary q (List.mem_cons_of_mem r mem))]
      rfl
  simp [language,clear,same,empty,bind,Except.bind,pure,Except.pure]
  cases l; simp_all

mutual
private theorem closed_arguments (b : RuleBindingSpec) (d : Nat) (scope : Option TypeExpr) :
    ∀ x : Pattern, x.isGroundAt d → inside b scope x = []
  | .bvar _,_ => rfl
  | .fvar _,h => nomatch h
  | .apply op args,h => by
    have clean := closed_fields b d [] args h
    cases args with
    | nil => rfl
    | cons a xs =>
      cases a with
      | fvar => simp [Pattern.isGroundAt,Pattern.isGroundListAt] at h
      | _ => exact clean
  | .lambda _ t,h => closed_arguments b (d+1) _ t h
  | .multiLambda n _ t,h => closed_arguments b (d+n) _ t h
  | .subst t u,h => by
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
    exact (congrArg₂ List.append (closed_arguments b (d+1) scope t p)
      (closed_arguments b d none u q))
  | .collection k xs rest,h => by
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
    cases rest with
    | some _ => contradiction
    | none => simp only [inside,closed_fields b d _ xs p,Option.toList_none,List.map_nil,List.append_nil]
termination_by structural x => x

private theorem closed_fields (b : RuleBindingSpec) (d : Nat) (args : List TypeExpr) :
    ∀ xs : List Pattern, Pattern.isGroundListAt d xs → insideList b args xs = []
  | [],_ => rfl
  | x :: xs,h => by
    obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp h
    exact congrArg₂ List.append (closed_arguments b d _ x a) (closed_fields b d _ xs c)
termination_by structural xs => xs
end

private theorem ground_list (depth : Nat) (xs : List Pattern) :
    Pattern.isGroundListAt depth xs = xs.all (·.isGroundAt depth) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [Pattern.isGroundListAt,List.all_cons,ih]

theorem closed_operands {r original : RewriteRule} {d : RuleBindingSpec}
    (stated : r.bindings = some d) (closed : RuleBinding.admittedFor original d) : validOperands r := by
  simp only [validOperands,stated,Option.all_some]
  apply List.all_eq_true.mpr
  intro o member
  have found := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp closed).2 o member)).2
  cases dep : RuleBinding.dependencies? d o.name <;>
    cases site : RuleBinding.occurrenceDepthAtSite? original o.site o.path <;>
      simp only [dep,site,Bool.false_eq_true] at found
  rename_i types n
  have good : Pattern.isGroundListAt n o.arguments :=
    (ground_list n _).trans (Bool.and_eq_true_iff.mp found).2
  simp [operands,closed_fields d n _ _ good]

open CoreReduction
open CollectionLiteralKinds

namespace Unapplied

variable {p : Pattern}

private theorem spine {xs : List Pattern} {f : Pattern → Pattern}
    (each : ∀ x ∈ xs, Unapplied (f x)) : ∀ x ∈ xs.map f, Unapplied x := by
  intro x mem
  obtain ⟨y,h,rfl⟩ := List.mem_map.mp mem
  exact each y h

theorem names (ok : Unapplied p) (bs : List (Option String)) : Unapplied (bindNames bs p) := by
  induction ok generalizing bs with
  | free => rw [bindNames]; split; exact .bound _; exact .free _
  | bound => exact .bound _
  | app op args h _ ih =>
    rw [bindNames,bindNamesList_eq_map]
    exact .app _ _ h (spine fun x mem => ih x mem _)
  | lam _ _ ih => exact .lam _ (ih _)
  | group _ _ _ ih => exact .group _ _ (ih _)
  | subst _ _ left right => exact .subst (left _) (right _)
  | collection _ _ _ _ ih =>
    rw [bindNames,bindNamesList_eq_map]
    exact .collection _ _ _ (spine fun x mem => ih x mem _)

theorem substitute (ok : Unapplied p) : Unapplied (explicitSubst p) := by
  induction ok with
  | free => exact .free _
  | bound => exact .bound _
  | app op args h _ ih =>
    simp only [explicitSubst,applicationOf,beq_eq_false_iff_ne.mpr h,
      Bool.false_eq_true,↓reduceIte,explicitSubstList_eq_map]
    exact .app _ _ h (spine ih)
  | lam _ _ ih => exact .lam _ ih
  | group _ _ _ ih => exact .group _ _ ih
  | subst _ _ left right => exact .subst left right
  | collection _ _ _ _ ih =>
    rw [explicitSubst,explicitSubstList_eq_map]
    exact .collection _ _ _ (spine ih)

theorem kinds (ok : Unapplied p) (l : LanguageDef.Source) (ty : Option TypeExpr) :
    Unapplied (rekind l ty p) := by
  induction ok generalizing ty with
  | free => exact .free _
  | bound => exact .bound _
  | app op args regular _ ih =>
    rw [rekind]
    apply app _ _ regular
    generalize paramsOf l op = ps
    clear * - l args ps ih
    induction args generalizing ps with
    | nil => simp [rekindArguments]
    | cons x xs rec =>
      intro y mem
      rw [rekindArguments,List.mem_cons] at mem
      rcases mem with rfl | m
      · exact ih x List.mem_cons_self _
      exact rec (fun t h => ih t (List.mem_cons_of_mem _ h)) _ _ m
  | lam _ _ ih => exact .lam _ (ih _)
  | group _ _ _ ih => exact .group _ _ (ih _)
  | subst _ _ left right => exact .subst (left _) (right _)
  | collection _ _ _ _ ih =>
    rw [rekind]
    split <;> rw [rekindList_eq_map] <;> exact .collection _ _ _ (spine fun x mem => ih x mem _)

private theorem wrapped (d : Nat) (ok : Unapplied p) : Unapplied (wrapBinders d p) := by
  induction d with
  | zero => exact ok
  | succ _ ih => exact .lam _ ih

private theorem named (ns : List String) (ok : Unapplied p) : Unapplied (nestBinders ns p) := by
  induction ns with
  | nil => exact ok
  | cons _ _ ih => exact .lam _ ih

theorem eta (ok : Unapplied p) (l : LanguageDef.Source) (expanded : List (String × Nat)) (d : Nat) :
    Unapplied (etaLong l expanded d p) := by
  induction ok generalizing d with
  | free => exact wrapped _ (.free _)
  | bound => exact .bound _
  | lam _ _ ih => exact .lam _ (ih _)
  | group k ns _ ih =>
    rw [etaLong]
    split
    · exact named _ (ih _)
    · exact .group _ _ (ih _)
  | subst _ _ left right => exact .subst (left _) (right _)
  | collection _ _ _ _ ih =>
    rw [etaLong,BinderReading.etaList_eq_map]
    exact .collection _ _ _ (spine fun x mem => ih x mem _)
  | app op args regular _ ih =>
    simp only [etaLong,beq_eq_false_iff_ne.mpr regular,Bool.false_eq_true,↓reduceIte]
    apply app _ _ regular
    generalize paramsOf l op = ps
    clear * - l expanded args ps ih
    induction args generalizing ps with
    | nil => simp [etaArguments]
    | cons x xs rec =>
      have tail := rec (fun t h => ih t (List.mem_cons_of_mem _ h))
      have head := ih x List.mem_cons_self
      cases ps with
      | nil =>
        intro y mem
        rw [etaArguments] at mem
        rcases List.mem_cons.mp mem with rfl | m
        · exact head _
        · exact tail _ _ m
      | cons q qs =>
        by_cases fill : BinderReading.FillsCollection q x
        · obtain ⟨n,k,t,original,ys,rest,rfl,rfl⟩ := fill
          rw [BinderReading.etaArguments_fillsCollection]
          intro y mem
          rcases List.mem_cons.mp mem with rfl | m
          · cases head 0 with
            | collection _ _ _ h => exact .collection _ _ _ h
          · exact tail _ _ m
        · rw [BinderReading.etaArguments_of_not_fillsCollection _ _ _ _ fill]
          intro y mem
          rcases List.mem_cons.mp mem with rfl | m
          · exact head _
          · exact tail _ _ m

end Unapplied

/-- A clause has no unresolved application: its operands are written
with constructors and binders only, or all argument sites are stated
in its scope declaration. -/
inductive Resolved (r : RewriteRule) : Prop where
  | implicit (bare : r.bindings = none) (left : Unapplied r.left) (right : Unapplied r.right)
  | declared {d : RuleBindingSpec} (stated : r.bindings = some d) (closed : RuleBinding.admittedFor r d)

theorem Resolved.fixed {r : RewriteRule} (h : Resolved r) (empty : r.premises = []) :
    lower r = .ok r := by
  cases h with
  | implicit bare left right => exact unapplied empty bare left right
  | declared stated closed => exact supplied stated (closed_operands stated closed)

theorem Resolved.represented {r : RewriteRule} (h : Resolved r) (empty : r.premises = [])
    (l : LanguageDef.Source) :
    let s := rekindRule l (explicitSubstRule (bindNamesRule (etaLongRule l r)))
    lower s = .ok s := by
  cases h with
  | implicit bare left right =>
    refine unapplied (r := rekindRule l (explicitSubstRule (bindNamesRule (etaLongRule l r)))) ?_ bare ?_ ?_
    · simp [rekindRule,explicitSubstRule,bindNamesRule,etaLongRule,empty]
    · exact (((left.eta l _ 0).names []).substitute).kinds l _
    · exact (((right.eta l _ 0).names []).substitute).kinds l _
  | declared stated closed =>
    apply supplied (by exact stated)
    exact closed_operands (by exact stated) closed

#print axioms Resolved.represented
#print axioms Unapplied.fixed
#print axioms quiet
#print axioms closed_operands

end Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualApplications
