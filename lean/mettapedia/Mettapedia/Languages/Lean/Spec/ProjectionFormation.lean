module

public import Mettapedia.Languages.Lean.Spec.ProjectionBeta
public import Mettapedia.Languages.Lean.Spec.ProjectionObligations
public import Mettapedia.Languages.Lean.Spec.Versions.Features
import all Lean.Level

/-!
# Forming dependent fields after supplying a constructor's parameters

A constructor is checked once in its own telescope. At a receiver
we need types in the ambient context, with earlier slots filled by
projections of that receiver. Derive those types in order. Substitution
at a slot is justified by the projection just constructed there.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ProjectionFormation

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)
open Expr FieldGuard ProjectionWalk

variable {E : Env} {eqs : Equation → Prop} {safety : DefinitionSafety}
    {Γ Δ Ξ : List LocalDecl} {k i n : Nat} {s t a b x y v z : Expr}
    {owner : Name} {r : Check.StructRec} {levels ls us : List VLevel}
    {params indices : List Expr} {l : VLevel}

theorem specialize (I : InstCtx Γ (.cdecl a) v k Δ Ξ) (us : List VLevel) :
    InstCtx (Γ.map (LocalDecl.instL us)) (.cdecl (a.instL us)) (v.instL us) k
      (Δ.map (LocalDecl.instL us)) (Ξ.map (LocalDecl.instL us)) := by
  induction I with
  | zero => exact .zero
  | @succ i D D' d _ ih =>
    have commute : LocalDecl.instL us (LocalDecl.inst v i d) =
        LocalDecl.inst (v.instL us) i (LocalDecl.instL us d) := by
      cases d <;> simp [LocalDecl.instL, LocalDecl.inst, instL_inst]
    rw [List.map_cons,List.map_cons,commute]
    exact .succ ih

theorem substitute (closed : EnvClosed E eqs) (arg : Instances E eqs safety Γ v v a)
    (I : InstCtx Γ (.cdecl a) v k Δ Ξ) (p : Instances E eqs safety Δ x y t) :
    Instances E eqs safety Ξ (x.inst v k) (y.inst v k) (t.inst v k) := by
  intro U us wf
  rw [instL_inst,instL_inst,instL_inst]
  exact TypedDefEq.instN closed (d₀ := .cdecl (a.instL us)) (arg U us wf) (p U us wf)
    (specialize I us)

/-- Formation of a prefix of products. There is one universe for
each domain, in declaration order. The codomain after the last slot
may be an arbitrary expression. -/
inductive Domains (E : Env) (eqs : Equation → Prop) (safety : DefinitionSafety) :
    List LocalDecl → Expr → List VLevel → Prop
  | stop {Γ t : _} : Domains E eqs safety Γ t []
  | next {Γ a b u us : _} :
    Instances E eqs safety Γ a a (.sort u) →
    Domains E eqs safety (.cdecl a :: Γ) b us →
    Domains E eqs safety Γ (.forallE a b) (u :: us)

theorem Domains.plug (closed : EnvClosed E eqs) (arg : Instances E eqs safety Γ v v a)
    (formed : Domains E eqs safety Δ s levels) (I : InstCtx Γ (.cdecl a) v k Δ Ξ) :
    Domains E eqs safety Ξ (s.inst v k) levels := by
  induction formed generalizing Ξ k with
  | stop => exact .stop
  | next sort _ ih =>
    exact .next (substitute closed arg I sort) (ih (InstCtx.succ I))

theorem Domains.apply (closed : EnvClosed E eqs)
    (formed : Domains E eqs safety Γ s (us ++ levels))
    (steps : Through (ProjectionBeta.arguments E eqs safety Γ) k s params t)
    (arity : us.length = params.length) :
    Domains E eqs safety Γ t levels := by
  induction steps generalizing us with
  | stop =>
    obtain rfl := List.eq_nil_of_length_eq_zero arity
    exact formed
  | enter typed _ ih =>
    cases us with
    | nil => cases arity
    | cons l us =>
      cases formed with
      | next _ rest =>
        exact ih (rest.plug closed typed .zero) (Nat.succ.inj arity)

theorem parameters (steps : Through (ProjectionBeta.arguments E eqs safety Γ) k s params t) :
    Parameters s params t := by
  induction steps with
  | stop => exact .start
  | enter _ _ ih => exact .apply ih


/-- The permission for every field is obtained from the declaration
rather than the certificate for a particular receiver. -/
theorem marked {block : InductDecl} {ty : InductiveType} {f : Features}
    {ctor : Constructor} (valid : Features.Permitted block ty f)
    (proj : f.projections = true) (own : ctor ∈ ty.ctors) (ls : List VLevel) :
    ∀ u ∈ ctor.fields.map (fun entry => entry.level.inst ls), Pointwise (ty.level.inst ls) u := by
  intro u hit
  obtain ⟨entry,mem,rfl⟩ := List.mem_map.mp hit
  exact valid.field_stable proj own mem ls

theorem positive (large : ∀ ρ, 0 < l.eval ρ) (levels : List VLevel) :
    ∀ u ∈ levels, Pointwise l u := by
  intro u _ ρ impossible
  exact (Nat.ne_of_gt (large ρ) impossible).elim

/-- All field types can be constructed at the receiver. The induction
first projects the current slot, which supplies the typed argument
needed for the remaining domains. -/
theorem selectable (closed : EnvClosed E eqs)
    (record : Check.structRec? E owner = some r)
    (np : params.length = r.nP) (ni : indices.length = r.nI)
    (ti : ls.length = r.indU) (ci : ls.length = r.ctorU)
    (ctorScope : r.ctorTy.LevelWF r.ctorU)
    (typed : Instances E eqs safety Γ
      ((Expr.const owner ls).appN (params ++ indices))
      ((Expr.const owner ls).appN (params ++ indices)) (.sort (r.lT.inst ls)))
    (obj : Instances E eqs safety Γ x x ((Expr.const owner ls).appN (params ++ indices)))
    (args : Parameters (r.ctorTy.instL ls) params s)
    (formed : Domains E eqs safety Γ s levels)
    (bound : ∀ u ∈ levels, Pointwise (r.lT.inst ls) u)
    (size : levels.length = r.nF) (within : n < r.nF) :
    ∃ t, Reads (Allowed E eqs safety Γ (r.lT.inst ls)) owner x params n (r.ctorTy.instL ls) t := by
  let P := Allowed E eqs safety Γ (r.lT.inst ls)
  have go : ∀ (ls' : List VLevel) (j : Nat) (z : Expr),
      Domains E eqs safety Γ z ls' → (∀ u ∈ ls', Pointwise (r.lT.inst ls) u) →
      j + ls'.length = r.nF → j ≤ n →
      (∀ i t, Select P owner x j i z t → Select P owner x 0 i s t) →
      ∃ t, Select P owner x 0 n s t := by
    intro fields
    induction fields with
    | nil =>
      intro j z _ _ len past
      simp only [List.length_nil] at len
      omega
    | cons u fields ih =>
      intro j z all right len past extend
      cases all with
      | @next _ a b _ _ domain rest =>
        have ok : P a := allowed_iff.mpr ⟨u,right _ List.mem_cons_self,domain⟩
        have current := extend _ _ (.here ok)
        by_cases wanted : j = n
        · exact ⟨_, wanted ▸ current⟩
        have field := project (n := j) record (by omega) np ni ti ci ctorScope typed obj
          ⟨s,args,current⟩
        have further := rest.plug closed field .zero
        refine ih (j+1) _ further (fun u hit => right u (List.mem_cons_of_mem _ hit))
          (by simp only [List.length_cons] at len; omega) (by omega) ?_
        exact fun _ _ tail => extend _ _ (.later (fun _ => ok) tail)
  obtain ⟨t,choice⟩ := go levels 0 s formed bound (by simpa using size) (Nat.zero_le _)
    (fun _ _ h => h)
  exact ⟨t,s,args,choice⟩


theorem lift_context (I : LiftCtx n k Γ Δ) (us : List VLevel) :
    LiftCtx n k (Γ.map (LocalDecl.instL us)) (Δ.map (LocalDecl.instL us)) := by
  induction I with
  | zero ds count =>
    rw [List.map_append]
    exact .zero _ (by simpa only [List.length_map])
  | @succ i D D' d _ ih =>
    have commute : LocalDecl.instL us (LocalDecl.liftN n i d) =
        LocalDecl.liftN n i (LocalDecl.instL us d) := by
      cases d <;> simp [LocalDecl.instL, LocalDecl.liftN, instL_liftN]
    rw [List.map_cons,List.map_cons,commute]
    exact .succ ih

theorem weaken (closed : EnvClosed E eqs) (p : Instances E eqs safety Γ x y t)
    (I : LiftCtx n k Γ Δ) :
    Instances E eqs safety Δ (x.liftN n k) (y.liftN n k) (t.liftN n k) := by
  intro U us wf
  rw [instL_liftN,instL_liftN,instL_liftN]
  exact TypedDefEq.weakN closed (p U us wf) (lift_context I us)

theorem Domains.lift (closed : EnvClosed E eqs) (formed : Domains E eqs safety Γ s levels)
    (I : LiftCtx n k Γ Δ) : Domains E eqs safety Δ (s.liftN n k) levels := by
  induction formed generalizing Δ k with
  | stop => exact .stop
  | next sorted _ ih =>
    exact .next (weaken closed sorted I) (ih (LiftCtx.succ I))

theorem at_levels (p : Instances E eqs safety Γ x y t) (ls : List VLevel) :
    Instances E eqs safety (Γ.map (LocalDecl.instL ls)) (x.instL ls) (y.instL ls) (t.instL ls) := by
  intro U us wf
  have good : ∀ l ∈ ls.map (VLevel.inst us), l.WF U := by
    intro l hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
    exact VLevel.WF.inst wf
  have compose : LocalDecl.instL us ∘ LocalDecl.instL ls =
      LocalDecl.instL (ls.map (VLevel.inst us)) := by
    funext decl
    cases decl <;> simp [LocalDecl.instL,instL_instL]
  rw [List.map_map, compose, instL_instL, instL_instL, instL_instL]
  exact p U _ good

theorem Domains.at_levels (formed : Domains E eqs safety Γ s levels) (ls : List VLevel) :
    Domains E eqs safety (Γ.map (LocalDecl.instL ls)) (s.instL ls)
      (levels.map (VLevel.inst ls)) := by
  induction formed with
  | stop => exact .stop
  | next sorted _ ih =>
    exact .next (ProjectionFormation.at_levels sorted ls) ih

/-- Only the closed telescope of the actual constructor is needed.
Use it under any binders, at arbitrary universe arguments, and then
apply typed parameters. No uniqueness of typing is assumed. -/
theorem restore (closed : EnvClosed E eqs)
    (record : Check.structRec? E owner = some r)
    (source : Domains E eqs safety [] r.ctorTy (us ++ levels))
    (steps : Through (ProjectionBeta.arguments E eqs safety Γ) 0 (r.ctorTy.instL ls) params s)
    (count : us.length = params.length) :
    Domains E eqs safety Γ s (levels.map (VLevel.inst ls)) := by
  obtain ⟨_,_,_,_,_,_,ctor,_,_⟩ := Check.structRec?_sound record
  have scopeTy : r.ctorTy.ClosedN 0 := closed.type_closed ctor
  have lifted := (source.at_levels ls).lift closed (LiftCtx.zero Γ rfl)
  rw [(scopeTy.instL ls).liftN_eq (Nat.zero_le _),List.map_nil,List.append_nil,
    List.map_append] at lifted
  exact lifted.apply closed steps (by rw [List.length_map,count])


/-- In a block checked with the earlier policy, either the family
is uniformly propositional, or every declared field is bounded.
This includes levels that can become zero in a later specialization. -/
theorem legacy {J JT : Block.Judgment} {inEnv : InductDecl → Prop}
    {d : InductDecl} {ty : InductiveType} {dc : Nat × Constructor}
    (checked : Block.WF J inEnv JT d) (own : ty ∈ d.types) (ctor : dc ∈ d.ctors)
    (data : ¬ ty.level ≈ .zero) (ls : List VLevel) :
    ∀ u ∈ dc.2.fields.map (fun entry => entry.level.inst ls), Pointwise (ty.level.inst ls) u := by
  intro u hit
  obtain ⟨entry,mem,rfl⟩ := List.mem_map.mp hit
  exact (Pointwise.of_le ((checked.field_bound own ctor mem).resolve_left data)).inst ls

/-- A constructor telescope in the empty context is enough to
supply the field types at any typed receiver. The selection that
gave the answer can have inspected fewer domains. Its result must
agree with the type derived here. -/
theorem license {P : Expr → Prop} (closed : EnvClosed E eqs)
    (record : Check.structRec? E owner = some r)
    (np : params.length = r.nP) (ni : indices.length = r.nI)
    (ti : ls.length = r.indU) (ci : ls.length = r.ctorU)
    (ctorScope : r.ctorTy.LevelWF r.ctorU)
    (typed : Instances E eqs safety Γ
      ((Expr.const owner ls).appN (params ++ indices))
      ((Expr.const owner ls).appN (params ++ indices)) (.sort (r.lT.inst ls)))
    (obj : Instances E eqs safety Γ x y ((Expr.const owner ls).appN (params ++ indices)))
    (source : Domains E eqs safety [] r.ctorTy (us ++ levels))
    (steps : Through (ProjectionBeta.arguments E eqs safety Γ) 0 (r.ctorTy.instL ls) params s)
    (count : us.length = params.length) (size : levels.length = r.nF)
    (bound : ∀ u ∈ levels.map (VLevel.inst ls), Pointwise (r.lT.inst ls) u)
    (within : n < r.nF) (read : Reads P owner x params n (r.ctorTy.instL ls) t) :
    Reads (Allowed E eqs safety Γ (r.lT.inst ls)) owner x params n (r.ctorTy.instL ls) t := by
  have formed := restore closed record source steps count
  have receiver : Instances E eqs safety Γ x x ((Expr.const owner ls).appN (params ++ indices)) :=
    fun U vs wf => .trans (obj U vs wf) (.symm (obj U vs wf))
  obtain ⟨_,result⟩ := selectable closed record np ni ti ci ctorScope typed receiver (parameters steps)
    formed bound (by rw [List.length_map,size]) within
  rw [read.unique result]
  exact result

end Mettapedia.Languages.Lean.Spec.ProjectionFormation
