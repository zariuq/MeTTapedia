module

public import Mettapedia.Languages.Lean.Spec.RecursorReadback
public import Mettapedia.Languages.Lean.Spec.SafeFragment
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionCheck

/-!
# The public boundary of a marked inductive family

A negative input to a field may be checked in a marked declaration.
The recursive classification still accounts for every argument of the
motive. Marking covers every record and every equation of the group.
Consequently admission preserves exactly the lookups and reductions
available to ordinary and partial code.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.MarkedFamilies

open _root_.Lean (DefinitionSafety)
open Block Layout Layout.Request

variable {d : InductDecl} {J : Judgment} {Γ xs is : List Expr}
    {f : Field} {j : Nat} {s : DefinitionSafety} {r : Request}
    {p : AxiomPolicy} {t : Theory} {v : Revision}

/-- A raw failure rules out public admission for every fuel and every
supplied recursor. The result is independent of the mark, before checking
any of the caller's prior equation witnesses. -/
theorem raw_guard (bad : ¬ RawUniform r.d) (p : AxiomPolicy)
    (pg : ProjGuardPolicy) (E : Env) (t : Theory) (eqL : List Equation) (fuel : Nat)
    (prior : List Request) :
    Layout.verify .v436 pg p E eqL fuel r = false ∧
    Core.checkBlock p t eqL fuel r prior = false := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro ok
    simp only [Layout.verify,Bool.and_eq_true] at ok
    exact bad (Check.checkB_uniform ok.1.2)
  · simp [Core.checkBlock,Core.checkFamily,laidOutB,bad]

/-- The ordinary judgment cannot assign a recursive comparison
telescope containing a negative domain. -/
theorem ordinary_input (role : f.kind = .recursive xs j is)
    (negative : ∃ a ∈ xs, a.mentions d.typeNames = true) :
    ¬ FieldWF J d Γ f false := by
  intro valid
  have shape := valid.2.2.2
  rw [role] at shape
  obtain ⟨a,m,hit⟩ := negative
  exact Bool.false_ne_true ((shape.2.2.2.1 a m).symm.trans hit)

/-- The type equality for a marked recursive field includes its
entire telescope. Every argument and index is checked in its own
context even if a binder domain mentions the mutual group. -/
theorem recursive_input (role : f.kind = .recursive xs j is)
    (valid : FieldWF J d Γ f true) :
    j < d.ntypes ∧ J.TelWF d.uvars Γ xs ∧
    J.ArgsWF d.uvars (xs.reverse ++ Γ) is
      (Expr.liftTel (Γ.length - d.nparams + xs.length) 0 (d.indicesOf j)) ∧
    Nested.uniform d Γ.length f.dom = true ∧
    (∀ i ∈ is, i.mentions d.typeNames = false) ∧
    J d.uvars Γ f.type
      (Expr.forallTel xs (d.typeApp j (Γ.length - d.nparams + xs.length) is)) (.sort f.level) := by
  have shape := valid.2.2.2
  rw [role] at shape
  obtain ⟨inside,args,indices,uniform,clear,target⟩ := shape
  exact ⟨inside,args,indices,uniform.1,clear,target⟩

/-- All records, including the recursors supplied separately, inherit the mark. -/
theorem records {ci : ConstInfo} (profile : Matches v r) (member : ci ∈ r.records) :
    ci.isUnsafe = r.isUnsafe := by
  obtain ⟨q,recursors⟩ := RecursorFormation.policy profile
  rw [Request.records,profile.1,recursors] at member
  rcases List.mem_append.mp member with base | recursor
  · exact blockInfos_isUnsafe (List.mem_append_left _ base)
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp recursor
    rfl

theorem computations {df : Equation} (member : df ∈ r.computations) :
    df.isUnsafe = r.isUnsafe := by
  unfold Request.computations at member
  split at member
  · unfold Recursors.Policy.equations at member
    split at member
    · obtain ⟨⟨⟨_,_⟩,_⟩,_,rfl⟩ := List.mem_map.mp member
      rfl
    · contradiction
  · contradiction

theorem access {ci : ConstInfo} (profile : Matches v r) (marked : r.isUnsafe)
    (member : ci ∈ r.records) : constAllowed s ci ↔ s = .unsafe :=
  ⟨fun h => h.1 ((records profile member).trans marked),by
    rintro rfl
    exact ⟨fun _ => rfl,fun _ e => nomatch e⟩⟩

theorem reduction {df : Equation} (marked : r.isUnsafe) (member : df ∈ r.computations) :
    eqAllowed s df ↔ s = .unsafe :=
  ⟨fun h => h ((computations member).trans marked),fun h _ => h⟩

theorem lookups {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {index : Permissions}
    (checked : Verified v pg p E eqs r index) (marked : r.isUnsafe) (client : s ≠ .unsafe)
    (n : _root_.Lean.Name) (ci : ConstInfo) :
    ((r.after E).lookup n = some ci ∧ constAllowed s ci) ↔
      (E.lookup n = some ci ∧ constAllowed s ci) := by
  constructor
  · rintro ⟨hit,allowed⟩
    rcases Env.lookup_foldl_extend hit with ⟨member,_⟩ | prior
    · exact (client ((access checked.matchesProfile marked member).mp allowed)).elim
    · exact ⟨prior,allowed⟩
  · rintro ⟨hit,allowed⟩
    exact ⟨checked.grows.lookup hit,allowed⟩

theorem earlier_rules {old : Equation → Prop} (d : InductDecl) (client : s ≠ .unsafe)
    (df : Equation) :
    ((old df ∨ df ∈ blockEqns d true) ∧ eqAllowed s df) ↔ (old df ∧ eqAllowed s df) := by
  constructor
  · rintro ⟨previous | fresh,allowed⟩
    · exact ⟨previous,allowed⟩
    · exact (client (allowed (blockEqns_isUnsafe _ _ _ fresh))).elim
  · exact fun h => ⟨.inl h.1,h.2⟩

/-- Formation with arbitrary constructor telescopes suffices. The resulting
theory is valid and keeps exactly the previously usable constants and
equations for both unmarked safety classes. No check of a synthesized
recursor or of a computation rule is assumed. -/
theorem revised (valid : t.Valid) (basis : FamilyBasis.Basis p t r)
    (marked : r.isUnsafe) :
    Step p t (addFamily t r) ∧ RawUniform r.d ∧
    (∃ q : Recursors.Policy,
      r.recs = (List.range r.d.ntypes).map (q.record r.d true) ∧
      RecursorReadback.Typed (t.append r.base) (t.append r.records) r q) ∧
    ∀ s : DefinitionSafety, s ≠ .unsafe →
      (∀ n ci, ((addFamily t r).env.lookup n = some ci ∧ constAllowed s ci) ↔
        (t.env.lookup n = some ci ∧ constAllowed s ci)) ∧
      (∀ df, ((addFamily t r).equations df ∧ eqAllowed s df) ↔
        (t.equations df ∧ eqAllowed s df)) := by
  have family := basis.family valid
  have step := basis.step valid
  obtain ⟨q,rows,typed⟩ := RecursorReadback.reconstruct valid.hidden valid.active
    (agrees_iff.mpr basis.shape) basis.fresh basis.distinct basis.formed
  rw [marked] at rows
  refine ⟨step,basis.laid.uniform,⟨q,rows,typed⟩,?_⟩
  intro s client
  refine ⟨lookups (family.verified valid) marked client,fun df => ?_⟩
  rw [family_equations valid family (step.preserves valid).2]
  constructor
  · rintro ⟨previous | fresh,allowed⟩
    · exact ⟨previous,allowed⟩
    · obtain ⟨entry,active,rfl⟩ := List.mem_map.mp fresh
      exact (client ((reduction marked (Request.member active)).mp allowed)).elim
  · exact fun h => ⟨.inl h.1,h.2⟩

end Mettapedia.Languages.Lean.Spec.Revision.MarkedFamilies
