module

public import Mettapedia.Languages.Lean.Spec.NestedSoundness
public import Mettapedia.Languages.Lean.Spec.SafeFragment

/-!
# Preservation for public nested declarations

Installing the restored public records preserves old judgments and
the environment invariants of ordinary blocks. All the displayed
constants and rules are usable at arbitrary well-scoped levels.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

open Block

variable {E : Env} {eqs : Equation → Prop} {ext : Bool} {pg : ProjGuardPolicy}
  {fuel : Nat} {src d : InductDecl} {p : Expansion}

theorem Staged.typeInfos_closed {J JT : Judgment} {old}
    (h : Staged J old JT d) (closed : J.Closed) :
    ∀ ci ∈ typeInfos d false, ci.type.ClosedN 0 := by
  intro ci member
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp member
  have declared := (h.declared t ht).2.2.2
  rw [InductDecl.container_of_take ht] at declared
  obtain ⟨_,typed⟩ := declared
  exact (closed (Γ := []) trivial typed).1

namespace Fresh

variable (fresh : Fresh E d)
include fresh

theorem headers_le : E.LE (headers E d) := by
  rw [headers_eq]
  exact Env.LE.foldl_extend
    (fun ci h => fresh.unused ci (typeInfos_sublist d false ci h)) (typeInfos_nodup fresh.distinct)

theorem le : E.LE (published E d) := by
  rw [published_eq]
  exact Env.LE.foldl_extend fresh.unused fresh.distinct

theorem lookup {ci : ConstInfo} (member : ci ∈ blockInfos d false) :
    (published E d).lookup ci.name = some ci := by
  rw [published_eq]
  exact Env.lookup_foldl_extend_of_mem fresh.distinct member

/-- All public records and computation equations are installed, in
particular those needed when this block is used as a container later. -/
theorem installed (eqs : Equation → Prop) :
    InEnvOf (published E d) (equations eqs d) .safe d := by
  constructor
  · intro c member
    obtain ⟨ci,hi,name,arity,type⟩ := blockInfos_cover d false c member
    exact ⟨ci,name ▸ fresh.lookup hi,blockInfos_allowed d false ci hi,arity,type⟩
  · intro df member
    have mem : { df with isUnsafe := false } ∈ blockEqns d false :=
      List.mem_map.mpr ⟨df,List.mem_append_left _ member,rfl⟩
    exact ⟨false,Or.inr mem,blockEqns_allowed d false _ mem⟩

theorem constructors (listed : CtorsListed E) (present : CtorsPresent E) :
    CtorsListed (published E d) ∧ CtorsPresent (published E d) := by
  rw [published_eq]
  refine ⟨listed.addBlock fresh.unused fresh.distinct,?_⟩
  intro n ci look c mem
  rcases Env.lookup_foldl_extend look with ⟨h,rfl⟩ | h
  · obtain ⟨cj,hj,rfl,back⟩ := blockInfos_ctorPresent d false h mem
    exact ⟨cj,Env.lookup_foldl_extend_of_mem fresh.distinct hj,back⟩
  · obtain ⟨cj,hj,back⟩ := present h c mem
    exact ⟨cj,(Env.LE.foldl_extend fresh.unused fresh.distinct).lookup hj,back⟩

theorem quotient (old : QuotInv (E, eqs)) :
    QuotInv (published E d, equations eqs d) := by
  rw [published_eq]
  refine old.transfer (Env.LE.foldl_extend fresh.unused fresh.distinct) ?_
    (Env.quotInit_foldl_extend _ _) (fun _ h => .inl h)
    (fun h => Or.resolve_right h (quotEqn_not_mem_blockEqns fresh.ordinary))
  intro n hn
  apply Env.lookup_foldl_extend_of_not_mem
  intro member
  obtain ⟨ci,hi,rfl⟩ := List.mem_map.mp member
  exact Bool.false_ne_true ((fresh.ordinary _ hi).symm.trans hn)

/-- The intermediate environment for validating the public equations
contains the new records and only the old equations. -/
theorem records_safe (old : SafeClosed E eqs) : SafeClosed (published E d) eqs := by
  rw [published_eq]
  refine old.extend (Env.LE.foldl_extend fresh.unused fresh.distinct).lookup
    (New := (· ∈ blockInfos d false)) ?_ ?_ ?_ (fun h _ => .inl h)
  · intro n ci lookup
    exact (Env.lookup_foldl_extend lookup).elim (fun h => .inr h.1) Or.inl
  · intro ci v member _ someValue
    rw [blockInfos_noDelta d false ci member] at someValue
    cases someValue
  · intro ci I member parent
    obtain ⟨ti,hti,rfl,_⟩ := blockInfos_ctorsListed d false member parent
    have declared := typeInfos_sublist d false ti hti
    exact ⟨ti,Env.lookup_foldl_extend_of_mem fresh.distinct declared,
      (blockInfos_isUnsafe declared).trans (blockInfos_isUnsafe member).symm⟩

end Fresh

namespace Checked

variable (h : Checked ext pg E eqs fuel src p)
include h

theorem together :
    WF (typedJ ext pg (headers E (restore p)) eqs .safe) (InEnvOf E eqs .safe)
      (typedJ ext pg (headers E (restore p)) eqs .safe) (restore p) :=
  h.staged.together fun _ _ _ _ _ j =>
    TypedDefEq.envMono h.names.headers_le.lookup (fun _ e => e) j

theorem «scoped» (closed : EnvClosed E eqs) : (restore p).Scoped := by
  have ht : EnvClosed (headers E (restore p)) eqs := by
    rw [headers_eq]
    exact closed.foldl_extend (h.staged.typeInfos_closed (typedJ_closed closed))
      (fun ci m => blockInfos_noDelta _ false _ (typeInfos_sublist _ false ci m))
  exact h.together.scoped (typedJ_closed ht) (typedJ_closed ht)

theorem closed (old : EnvClosed E eqs) :
    EnvClosed (published E (restore p)) (equations eqs (restore p)) := by
  rw [published_eq]
  have scope := h.scoped old
  have recs := old.foldl_extend (scope.blockInfos_closed false) (blockInfos_noDelta _ _)
  exact ⟨recs.type_closed,recs.value_closed,fun {df} rule =>
    Or.elim rule (fun e => old.eqn_closed e) (scope.blockEqns_closed false df)⟩

/-- Safety of the new equations is obtained from the two independent
typing derivations in the intermediate environment. -/
theorem safe (old : SafeClosed E eqs) :
    SafeClosed (published E (restore p)) (equations eqs (restore p)) := by
  have intermediate := h.names.records_safe old
  refine ⟨intermediate.value,?_,intermediate.ctor⟩
  intro df rule allowed
  rcases rule with inherited | member
  · exact intermediate.eqn inherited allowed
  · have typed := h.output.rules df member
    exact ⟨(termConsts_of_typedDefEq intermediate.terms typed.lhs (fun _ m => nomatch m)).1,
      (termConsts_of_typedDefEq intermediate.terms typed.rhs (fun _ m => nomatch m)).1⟩

theorem preserves {U : Nat} {s : Lean.DefinitionSafety} {Γ : List LocalDecl} {x y T : Expr}
    (old : TypedDefEq ext pg E eqs U s Γ x y T) :
    TypedDefEq ext pg (published E (restore p)) (equations eqs (restore p)) U s Γ x y T :=
  old.envMono h.names.le.lookup (fun _ e => .inl e)

variable {U : Nat} {ls : List VLevel} (levels : ∀ l ∈ ls, l.WF U) (Γ : List LocalDecl)
include levels

/-- Every public constant, including every auxiliary recursor, is
available at every valid level instantiation. -/
theorem constant {ci : ConstInfo} (member : ci ∈ blockInfos (restore p) false)
    (arity : ls.length = ci.uvars) :
    TypedHasType ext pg (published E (restore p)) (equations eqs (restore p))
      U .safe Γ (.const ci.name ls) (ci.type.instL ls) :=
  .constDF (h.names.lookup member) (blockInfos_allowed _ false ci member)
    (h.output.records ci member).1 levels levels arity (forall₂_equiv_refl _)

/-- Every generated computation equation is now licensed in conversion. -/
theorem equation {df : Equation} (member : df ∈ blockEqns (restore p) false)
    (arity : ls.length = df.uvars) :
    TypedDefEq ext pg (published E (restore p)) (equations eqs (restore p))
      U .safe Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) := by
  have typed := h.output.rules df member
  exact .extra (Or.inr member) (blockEqns_allowed _ false _ member)
    typed.scopeL typed.scopeR typed.scopeT levels arity

end Checked

#print axioms Fresh.installed
#print axioms Fresh.constructors
#print axioms Fresh.quotient
#print axioms Checked.closed
#print axioms Checked.safe
#print axioms Checked.preserves
#print axioms Checked.constant
#print axioms Checked.equation

end Mettapedia.Languages.Lean.Spec.Nested
