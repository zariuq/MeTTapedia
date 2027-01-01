module

public import Mettapedia.Languages.Lean.Spec.NestedKeys
public import Mettapedia.Languages.Lean.Spec.NestedSoundness
public import Mettapedia.Languages.Lean.Spec.SafeFragment

/-!
# Preservation for public nested declarations

Installing the restored public records preserves old judgments and
the environment invariants of ordinary blocks. All the displayed
constants and rules are usable at arbitrary well-scoped levels.

The public block is laid out as Lean's kernel asks (`Checked.laidOut`):
the condition on the layout refuses no block that is computed from a
source declaration.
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
  rw [published_eq]
  exact inEnvOf_installed eqs fresh.distinct

/-- Every safe type former still belongs to a block that is present. -/
theorem blocksInstalled (old : BlocksInstalled E eqs) :
    BlocksInstalled (published E d) (equations eqs d) := by
  rw [published_eq]
  exact old.addBlock fresh.unused fresh.distinct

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

/-! ## The public block is laid out -/

/-- The containers of the public block are the saved applications, in the order of the copies. -/
theorem restored_containers (p : Expansion) (few : p.copies.length ≤ p.auxiliary.ntypes) :
    ((restore p).types.drop (restore p).norig).map (·.container) =
      p.copies.map fun c => some c.container := by
  have total : p.originals + p.copies.length = p.auxiliary.types.length :=
    Nat.sub_add_cancel few
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_drop, originals, type_at, List.getElem?_map, Option.map_map]
  by_cases inside : i < p.copies.length
  · have there : p.originals + i < p.auxiliary.types.length := by omega
    rw [List.getElem?_eq_getElem there, List.getElem?_eq_getElem inside]
    simp [restoreType, Expansion.containerAt, Expansion.copyAt, List.getElem?_eq_getElem inside,
      Nat.not_lt_of_ge (Nat.le_add_right _ _)]
  · rw [List.getElem?_eq_none (by omega : p.auxiliary.types.length ≤ p.originals + i),
      List.getElem?_eq_none (Nat.le_of_not_lt inside)]
    rfl

/-- The type formers of the source declaration are the declared ones of the public block. -/
theorem Shape.typeNames (h : Shape src p) : (restore p).typeNames = src.typeNames := by
  have names := congrArg (List.map Prod.fst) h.declared
  rw [List.map_map, List.map_map] at names
  change (p.auxiliary.types.take src.ntypes).map InductiveType.name =
    src.types.map InductiveType.name at names
  have cut : p.originals = src.ntypes := h.originals
  have every : src.types.take src.norig = src.types := by
    rw [h.source.1]
    exact List.take_length
  rw [public_names, publicNames, cut, names, InductDecl.typeNames, every]

/-- Groups of applications to installed type formers are groups of containers, one for each block
that is present. -/
private theorem groups_present {inEnv : InductDecl → Prop} :
    ∀ {gs : List (Container × List Name)},
      (∀ g ∈ gs, ∃ c, inEnv c ∧ c.uvars = g.1.levels.length ∧ c.nparams = g.1.args.length ∧
        c.typeNames = g.2) →
      ∃ hs : List (InductDecl × List VLevel × List Expr),
        (∀ h ∈ hs, inEnv h.1 ∧ h.2.1.length = h.1.uvars ∧ h.2.2.length = h.1.nparams) ∧
          (gs.flatMap fun g => family g.1 g.2).map some = hs.flatMap groupContainers
  | [], _ => ⟨[], fun _ h => (nomatch h), rfl⟩
  | g :: gs, all => by
    obtain ⟨c, present, levels, args, names⟩ := all g List.mem_cons_self
    obtain ⟨hs, sound, same⟩ := groups_present fun g hg => all g (List.mem_cons_of_mem _ hg)
    refine ⟨(c, g.1.levels, g.1.args) :: hs, ?_, ?_⟩
    · intro h member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨present, levels.symm, args.symm⟩
      · exact sound h later
    · rw [List.flatMap_cons, List.map_append, same, List.flatMap_cons, ← names]
      simp [family, groupContainers, InductDecl.typeNames, Function.comp_def]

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

/-- **The public block of a nested declaration is laid out as Lean's kernel asks**: the parameters
are written in the type of the first type former, and the copies come in whole groups, none twice,
each with a type of the declaration among its arguments. The condition on the environment holds in
every environment that is admitted from the empty one (`TypedEnvExt.blocksInstalled_of_empty`) and
after every public nested declaration (`Fresh.blocksInstalled`). -/
theorem laidOut (installed : BlocksInstalled E eqs) :
    LaidOut (InEnvOf E eqs .safe) (restore p) := by
  have copied := restored_containers p (Nat.le_of_lt h.shape.positive)
  have saved : (p.copies.map fun c => some c.container) =
      (p.copies.map Copy.container).map some := by
    rw [List.map_map]
    rfl
  obtain ⟨eqL, -, generated⟩ := h.generated
  obtain ⟨distinct, -, active⟩ := expand_keys generated
  obtain ⟨gs, known, grouped⟩ := expand_groups generated
  refine ⟨?_, ?_, ?_, ?_, h.publicUniform⟩
  · obtain ⟨t, ht, Δ, B, hmatch, written⟩ := parametersB_iff.mp h.written
    refine ⟨restoreType p 0 t, ?_, Δ, B, hmatch, written⟩
    rw [Option.mem_def, List.head?_eq_getElem?] at ht ⊢
    rw [type_at, ht]
    rfl
  · have present : ∀ g ∈ gs, ∃ c, InEnvOf E eqs .safe c ∧ c.uvars = g.1.levels.length ∧
        c.nparams = g.1.args.length ∧ c.typeNames = g.2 := by
      intro g hg
      obtain ⟨here, n, U, T, np, ni, nn, ctors, recFlag, reflFlag, unsafeFlag, look⟩ := known g hg
      -- the application of the group is one of the copies
      have member : g.1 ∈ p.copies.map Copy.container := by
        rw [grouped]
        exact List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨g.1.name, here, rfl⟩⟩
      -- its numbers of levels and arguments are those of the installed record
      obtain ⟨c, hc, same⟩ := List.mem_map.mp member
      obtain ⟨rs, ds, trace⟩ := expand_trace generated
      rw [trace.copies] at hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      obtain ⟨T', nn', all', recFlag', reflFlag', unsafeFlag', look', -⟩ :=
        (trace.installed d hd).header
      rw [same, look] at look'
      simp only [Option.some.injEq, ConstInfo.inductInfo.injEq] at look'
      obtain ⟨-, rfl, -, rfl, -⟩ := look'
      -- the record is safe, as the container of a checked type former
      have auxiliary : some g.1 ∈ ((restore p).types.drop (restore p).norig).map (·.container) := by
        rw [copied, saved]
        exact List.mem_map_of_mem member
      obtain ⟨t, ht, applied⟩ := List.mem_map.mp auxiliary
      have checked := (h.staged.applied t ht).2.2.2
      rw [applied] at checked
      obtain ⟨-, -, c, k, tk, inside, hk, at_k, name, -⟩ := checked
      have declared : (tk.name, c.uvars, tk.type) ∈
          c.typeConstants ++ c.ctorConstants ++ c.recConstants :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem
          (f := fun t : InductiveType => (t.name, c.uvars, t.type))
          (List.mem_of_getElem? (i := k) (by rw [List.getElem?_take_of_lt hk]; exact at_k))))
      obtain ⟨ci, found, allowed, -⟩ := inside.1 _ declared
      change E.lookup tk.name = some ci at found
      rw [name, look] at found
      obtain rfl := Option.some.inj found
      cases unsafeFlag with
      | true => exact nomatch allowed.1 rfl
      | false => exact installed look
    obtain ⟨hs, sound, whole⟩ := groups_present present
    exact ⟨hs, sound, by rw [copied, saved, grouped, whole]⟩
  · rw [copied, saved]
    exact List.Pairwise.map _ (fun _ _ ne eq => ne (Option.some.inj eq)) distinct
  · intro t ht C hC
    have member : some C ∈ ((restore p).types.drop (restore p).norig).map (·.container) :=
      List.mem_map.mpr ⟨t, ht, hC⟩
    rw [copied] at member
    obtain ⟨c, hc, same⟩ := List.mem_map.mp member
    obtain rfl := Option.some.inj same
    rw [h.shape.typeNames]
    exact List.any_eq_true.mpr (active c hc)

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
#print axioms Checked.laidOut
#print axioms Checked.closed
#print axioms Checked.safe
#print axioms Checked.preserves
#print axioms Checked.constant
#print axioms Checked.equation

end Mettapedia.Languages.Lean.Spec.Nested
