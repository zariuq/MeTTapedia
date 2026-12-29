module

public import Mettapedia.Languages.Lean.Spec.ProjectionShapes
public import Mettapedia.Languages.Lean.Spec.AdmissionControls

/-!
# Interpreting the equality recursor's computation rule by finite graphs

The fully applied recursor has six arguments. Its observable result is
bounded by the fourth, the minor premise. On a reflexive call a singleton
graph at the actual dependent telescope attains that bound. The graph
does not identify the two endpoints of an arbitrary equality assumption.
It makes no reduction decision for a neutral major premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.EqualityShapes

open NatShapeLattice ProjectionShapes
open Lean4Lean (VLevel recName)
open _root_.Lean (Name)

def minor : Fin 6 := ⟨3,by decide⟩

/-- Adjoin a finite-graph interpretation of Eq.rec at exactly its
two universe arguments. All other symbols keep their given meaning. -/
inductive WithRec (C : Constant) : TShape → Name → List VLevel → Prop where
  | old {m c ls} : c ≠ recName eqName → C m c ls → WithRec C m c ls
  | recursor {v u m} : Graph C (eqRecType.instL [v,u]) minor m →
      WithRec C m (recName eqName) [v,u]

variable {C : Constant} {ρ : Valuation} {v u : VLevel}

theorem lower (closed : Lower C) : Lower (WithRec C) := by
  intro m n c ls le h
  cases h with
  | old ne h => exact .old ne (closed le h)
  | recursor h => exact .recursor (h.lower le)

theorem directed (closed : Lower C) (join : Directed C) : Directed (WithRec C) := by
  intro m n c ls left right
  cases left with
  | old ne a =>
    cases right with
    | old _ b =>
      obtain ⟨ok,eq⟩ := join a b
      exact ⟨ok,eq.imp_right (.old ne)⟩
    | recursor => exact (ne rfl).elim
  | recursor a =>
    cases right with
    | old ne => exact (ne rfl).elim
    | recursor b =>
      obtain ⟨ok,both⟩ := a.directed closed join (fun _ obs => leading closed obs) b
      exact ⟨ok,Or.inr (.recursor both)⟩

theorem before {m : TShape} {e : Expr} (free : e.mentions [recName eqName] = false)
    (obs : LE_InterpWith (WithRec C) ρ m e) : LE_InterpWith C ρ m e := by
  refine restrict (c := recName eqName) ?_ free obs
  intro x c ls ne assigned
  cases assigned with
  | old _ h => exact h
  | recursor => exact (ne rfl).elim

theorem recursor_bound {m : TShape}
    (seen : LE_InterpWith (WithRec C) ρ m (.const (recName eqName) [v,u])) : Returns minor m := by
  cases seen with
  | bot low => exact (Returns.bottom _).lower low
  | const h =>
    cases h with
    | old ne => exact (ne rfl).elim
    | recursor graph => exact graph.bound

/-- The order [v,u] is the result universe followed by the domain universe. -/
def motive (v u : VLevel) := eqMotiveTy.instL [v,u]

def minorTy (u : VLevel) : Expr :=
  .app (.app (.bvar 0) (.bvar 1)) (.app (.app (.const eqReflName [u]) (.bvar 2)) (.bvar 1))

def inputs (u : VLevel) : List Expr :=
  [.bvar 3,.bvar 2,.bvar 1,.bvar 0,.bvar 2,
    .app (.app (.const eqReflName [u]) (.bvar 3)) (.bvar 2)]

def redex (v u : VLevel) := (Expr.const (recName eqName) [v,u]).appN (inputs u)

def response (u : VLevel) : Expr :=
  .app (.app (.bvar 1) (.bvar 2)) (.app (.app (.const eqReflName [u]) (.bvar 3)) (.bvar 2))

theorem motive_closed (v u : VLevel) : (motive v u).ClosedN 2 := by
  simp [motive,eqMotiveTy,Expr.instL,Expr.ClosedN]

theorem motive_free (v u : VLevel) : (motive v u).mentions [recName eqName] = false := by
  rw [motive,Expr.mentions_instL]
  decide

theorem minor_closed (u : VLevel) : (minorTy u).ClosedN 3 := by
  simp [minorTy,Expr.ClosedN]

theorem minor_free (u : VLevel) : (minorTy u).mentions [recName eqName] = false := by
  simp [minorTy,Expr.mentions]
  decide

variable {α a x X p P z Z m : TShape}

theorem major_bound (inert : ∀ s ls, ¬ C s eqReflName ls)
    (seen : LE_InterpWith C ((ρ.push x).push p) Z (minorTy u)) :
    Z ≤ TShape.app (TShape.app p x) TShape.bot := by
  obtain ⟨h,q,fn,major,le⟩ := app_inv seen
  obtain ⟨r,y,obs,arg,small⟩ := app_inv fn
  have hr : r ≤ p := LE_InterpWith.bvar_iff.mp obs
  have hy : y ≤ x := LE_InterpWith.bvar_iff.mp arg
  have proof : q ≤ TShape.bot := LE_InterpWith.appN_const_bot
    (c := eqReflName) (ls := [u]) (fun s => inert s _) [.bvar 2,.bvar 1] major
  exact TShape.le_trans le (TShape.app_mono
    (TShape.le_trans small (TShape.app_mono hr hy)) proof)

theorem reflexive_point (inert : ∀ s ls, ¬ C s eqReflName ls)
    (ha : LE_InterpWith C ρ a (.sort u)) (hα : α.HasType a)
    (hX : LE_InterpWith C (ρ.push α) X (.bvar 0)) (hx : x.HasType X)
    (hP : LE_InterpWith C ((ρ.push α).push x) P (motive v u)) (hp : p.HasType P)
    (hZ : LE_InterpWith C (((ρ.push α).push x).push p) Z (minorTy u)) (hz : z.HasType Z) :
    Point C Valuation.nil (eqRecType.instL [v,u]) [α,x,p,z,x,TShape.bot] z := by
  have ha' : LE_InterpWith C Valuation.nil a (.sort u) := .sort (LE_InterpWith.sort_le ha)
  have hX' : X ≤ α := LE_InterpWith.bvar_iff.mp hX
  have hP' : LE_InterpWith C ((Valuation.nil.push α).push x) P (motive v u) :=
    LE_InterpWith.closed_eq (motive_closed _ _) (by
      intro i hi; cases i with | zero => rfl | succ i => cases i <;> first | rfl | omega) hP
  have hZ' : LE_InterpWith C (((Valuation.nil.push α).push x).push p) Z (minorTy u) :=
    LE_InterpWith.closed_eq (minor_closed _) (by
      intro i hi; match i with | 0 | 1 | 2 => rfl | _+3 => omega) hZ
  have bot : TShape.bot.HasType TShape.bot :=
    TShape.HasType.bot_iff.mpr (TShape.HasType.bot_iff.mpr TShape.HasType.sort_type)
  have output := major_bound inert hZ
  refine .arg ha' hα (.arg (.bvar hX') hx (.arg hP' hp (.arg hZ' hz
    (.arg (.bvar hX') hx (.arg (.bot (TShape.le_refl _)) bot (.answer ?_ hz))))))
  exact .app (.app (.bvar (TShape.le_refl _)) (.bvar (TShape.le_refl _)) (TShape.le_refl _))
    (.bvar (TShape.le_refl _)) output

/-- The selected graph is available at the given primitive and yields
the actual minor. A use below extra binders does not have to change the
rank of the graph or assume that the endpoint has a unique type. -/
theorem introduce (closed : Lower C)
    (inert : ∀ s ls, ¬ C s eqReflName ls)
    (ha : LE_InterpWith (WithRec C) ρ a (.sort u)) (hα : α.HasType a)
    (hX : LE_InterpWith (WithRec C) (ρ.push α) X (.bvar 0)) (hx : x.HasType X)
    (hP : LE_InterpWith (WithRec C) ((ρ.push α).push x) P (motive v u)) (hp : p.HasType P)
    (hZ : LE_InterpWith (WithRec C) (((ρ.push α).push x).push p) Z (minorTy u)) (hz : z.HasType Z) :
    LE_InterpWith (WithRec C) ((((ρ.push α).push x).push p).push z) z (redex v u) := by
  have point := reflexive_point inert (before (by rfl) ha) hα (before (by rfl) hX) hx
    (before (motive_free v u) hP) hp (before (minor_free u) hZ) hz
  obtain ⟨f,graph,upper⟩ := point.select (slot := minor) closed rfl (TShape.le_refl _)
  have args : List.Forall₂
      (LE_InterpWith (WithRec C) ((((ρ.push α).push x).push p).push z))
      [α,x,p,z,x,TShape.bot] (inputs u) :=
    .cons (.bvar (TShape.le_refl _))
      (.cons (.bvar (TShape.le_refl _))
        (.cons (.bvar (TShape.le_refl _))
          (.cons (.bvar (TShape.le_refl _))
            (.cons (.bvar (TShape.le_refl _)) (.cons (.bot (TShape.le_refl _)) .nil)))))
  exact spine (lower closed) (.const (.recursor graph)) args upper

theorem eliminate (closed : Lower C)
    (seen : LE_InterpWith (WithRec C) ρ m (redex v u)) :
    LE_InterpWith (WithRec C) ρ m (.bvar 0) :=
  read_bound (slot := minor) (args := inputs u) (F := .const (recName eqName) [v,u])
    (lower closed) rfl (fun _ obs => recursor_bound obs) seen

theorem opened (closed : Lower C) (inert : ∀ s ls, ¬ C s eqReflName ls)
    (ha : LE_InterpWith (WithRec C) ρ a (.sort u)) (hα : α.HasType a)
    (hX : LE_InterpWith (WithRec C) (ρ.push α) X (.bvar 0)) (hx : x.HasType X)
    (hP : LE_InterpWith (WithRec C) ((ρ.push α).push x) P (motive v u)) (hp : p.HasType P)
    (hZ : LE_InterpWith (WithRec C) (((ρ.push α).push x).push p) Z (minorTy u)) (hz : z.HasType Z) :
    EquationAt (WithRec C) ((((ρ.push α).push x).push p).push z)
      (redex v u) (.bvar 0) (response u) := by
  have visible := introduce closed inert ha hα hX hx hP hp hZ hz
  intro m
  have le : LE_InterpWith (WithRec C) ((((ρ.push α).push x).push p).push z)
      m (.bvar 0) → m ≤ z := LE_InterpWith.bvar_iff.mp
  exact ⟨⟨eliminate closed,fun h => visible.mono (lower closed) (le h)⟩,
    fun h => ⟨z,Z,le (eliminate closed h),visible,hZ.weak,hz⟩⟩

/-- Finite-shape soundness of the installed computation equation at
all universe instances. Both directions and the dependent type
refer to the original declaration, including the argument to Eq.refl. -/
theorem iota (closed : Lower C) (joined : Directed C)
    (inert : ∀ s ls, ¬ C s eqReflName ls) (ρ : Valuation) (v u : VLevel) :
    EquationAt (WithRec C) ρ (eqIotaEqn.lhs.instL [v,u]) (eqIotaEqn.rhs.instL [v,u])
      (eqIotaEqn.type.instL [v,u]) := by
  have lo := lower closed
  have jo := directed closed joined
  refine EquationAt.abstractOne lo jo fun ha hα =>
    EquationAt.abstractOne lo jo fun hX hx =>
      EquationAt.abstractOne lo jo fun hP hp =>
        EquationAt.abstractOne lo jo fun hZ hz => ?_
  exact opened (v := v) (u := u) closed inert ha hα hX hx hP hp hZ hz

theorem unchanged {e : Expr} (free : e.mentions [recName eqName] = false) :
    LE_InterpWith (WithRec C) ρ m e ↔ LE_InterpWith C ρ m e :=
  ⟨before free,restrict (c := recName eqName) (fun _ _ _ ne h => .old ne h) free⟩

theorem preserves {left right ty : Expr}
    (l : left.mentions [recName eqName] = false)
    (r : right.mentions [recName eqName] = false)
    (t : ty.mentions [recName eqName] = false)
    (old : EquationAt C ρ left right ty) :
    EquationAt (WithRec C) ρ left right ty := by
  intro obs
  refine ⟨(unchanged l).trans ((old obs).1.trans (unchanged r).symm),fun read => ?_⟩
  obtain ⟨f,a,le,hf,ha,ok⟩ := (old obs).2 (before l read)
  exact ⟨f,a,le,(unchanged l).mpr hf,(unchanged t).mpr ha,ok⟩

/-- The typed dominating observation required at the constant itself.
The declaration contains no recursive occurrence of its own head. -/
theorem constant_typed
    (seen : LE_InterpWith (WithRec C) ρ m (.const (recName eqName) [v,u])) :
    LE_InterpWith.InterpTypedWith (WithRec C) ρ m
      (.const (recName eqName) [v,u]) (eqRecType.instL [v,u]) := by
  cases seen with
  | bot low => exact LE_InterpWith.InterpTypedWith.bot low
  | const h =>
    cases h with
    | old ne => exact (ne rfl).elim
    | recursor graph =>
      obtain ⟨f,t,le,tf,decl,bound⟩ := graph
      have free : (eqRecType.instL [v,u]).mentions [recName eqName] = false := by
        rw [Expr.mentions_instL]
        decide
      have closed : (eqRecType.instL [v,u]).ClosedN 0 :=
        Expr.ClosedN.instL (by decide : eqRecType.ClosedN 0) _
      refine ⟨f,t,le,.const (.recursor ⟨f,t,TShape.le_refl _,tf,decl,bound⟩),?_,tf⟩
      exact (unchanged free).mpr ((LE_InterpWith.closed_iff closed).mp decl)

open NatWeakHead

/-- The existing finite interpretation of Nat, its constructors
and its recursor. -/
abbrev naturals := NatConstPred fun l a => LE_Interp0 Valuation.nil a (natRecType.instL [l])

theorem nat_lower : Lower naturals :=
  fun _ _ _ _ le h => NatConstPred.mono le h

theorem nat_directed : Directed naturals := by
  intro _ _ _ _ h g
  exact NatConstPred.compat_join
    (RecTy := fun l a => LE_Interp0 Valuation.nil a (natRecType.instL [l]))
    (fun _ _ _ hx hy => LE_Interp0.compat_join (Valuation.LE.refl _) hx hy)
    (fun _ _ obs => LE_Interp0.natRecType_isPiAt4 obs) h g

theorem nat_has_no_refl (s : TShape) (ls : List VLevel) :
    ¬ naturals s eqReflName ls := by
  intro h
  generalize eq : eqReflName = c at h
  cases h <;> rw [← nameEqB_iff] at eq <;> contradiction

theorem natural_equation {E : Equation} (l : VLevel)
    (free : E.lhs.mentions [recName eqName] = false ∧
      E.rhs.mentions [recName eqName] = false ∧ E.type.mentions [recName eqName] = false)
    (valid : ∀ {ρ m}, (LE_Interp ρ m (E.lhs.instL [l]) ↔ LE_Interp ρ m (E.rhs.instL [l])) ∧
      (LE_Interp ρ m (E.lhs.instL [l]) → InterpTyped ρ m (E.lhs.instL [l]) (E.type.instL [l]))) :
    EquationAt (WithRec naturals) ρ (E.lhs.instL [l]) (E.rhs.instL [l]) (E.type.instL [l]) := by
  apply preserves <;> try rw [Expr.mentions_instL]
  · exact free.1
  · exact free.2.1
  · exact free.2.2
  intro m
  unfold naturals LE_InterpWith.InterpTypedWith
  simp only [LE_InterpWith.iff_LE_InterpGen]
  exact valid

/-- A single interpretation validates all three actual equations, every
universe instantiation, and any ambient valuation. -/
theorem nat_and_equality (ρ : Valuation) (v u l : VLevel) :
    EquationAt (WithRec naturals) ρ (eqIotaEqn.lhs.instL [v,u]) (eqIotaEqn.rhs.instL [v,u])
        (eqIotaEqn.type.instL [v,u]) ∧
    EquationAt (WithRec naturals) ρ (natRecZeroEq.lhs.instL [l]) (natRecZeroEq.rhs.instL [l])
        (natRecZeroEq.type.instL [l]) ∧
    EquationAt (WithRec naturals) ρ (natRecSuccEq.lhs.instL [l]) (natRecSuccEq.rhs.instL [l])
        (natRecSuccEq.type.instL [l]) :=
  ⟨iota nat_lower nat_directed nat_has_no_refl ρ v u,
    natural_equation (E := natRecZeroEq) l (by decide) natRecZeroEq_sound,
    natural_equation (E := natRecSuccEq) l (by decide) natRecSuccEq_sound⟩

/-- Under all six declarations, the two endpoints have different
indices. No proof of convertibility is among the premises. -/
def neutral (v u : VLevel) : Expr :=
  (Expr.const (recName eqName) [v,u]).appN
    [.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 1,.bvar 0]

def context (v u : VLevel) : List LocalDecl :=
  [.cdecl (.app (.app (.app (.const eqName [u]) (.bvar 4)) (.bvar 3)) (.bvar 0)),
   .cdecl (.bvar 3),.cdecl (minorTy u),.cdecl (motive v u),.cdecl (.bvar 0),.cdecl (.sort u)]

/-- A partially observed second endpoint can support the very same
singleton as the first. This is a fact about the order on observations.
It does not establish a typed equation between the endpoints. -/
theorem neutral_at (closed : Lower C)
    (point : Point C Valuation.nil (eqRecType.instL [v,u]) [α,x,p,z,x,TShape.bot] z)
    {y proof : TShape} (extendsPoint : x ≤ y) :
    let σ := (((((ρ.push α).push x).push p).push z).push y).push proof
    LE_InterpWith (WithRec C) σ m (neutral v u) ↔ m ≤ z := by
  let σ := (((((ρ.push α).push x).push p).push z).push y).push proof
  let args : List Expr := [.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 1,.bvar 0]
  have top := lower closed
  constructor
  · intro obs
    have read : LE_InterpWith (WithRec C) σ m (.bvar 2) :=
      read_bound (slot := minor) (args := args) (F := .const (recName eqName) [v,u])
        top rfl (fun _ h => recursor_bound h) obs
    exact LE_InterpWith.bvar_iff.mp read
  · intro small
    obtain ⟨f,graph,upper⟩ := point.select (slot := minor) closed rfl (TShape.le_refl _)
    have inputs : List.Forall₂ (LE_InterpWith (WithRec C) σ)
        [α,x,p,z,x,TShape.bot] args :=
      .cons (.bvar (TShape.le_refl _))
        (.cons (.bvar (TShape.le_refl _))
          (.cons (.bvar (TShape.le_refl _))
            (.cons (.bvar (TShape.le_refl _))
              (.cons (.bvar extendsPoint) (.cons (.bot (TShape.le_refl _)) .nil)))))
    exact spine top (.const (.recursor graph)) inputs (TShape.le_trans small upper)

namespace Controls

abbrev U : VLevel := .succ .zero
abbrev V : VLevel := .succ U

theorem concrete :
    ∃ σ, LE_InterpWith.FitsWith (WithRec naturals) (context V U) σ ∧
      ∀ m, LE_InterpWith (WithRec naturals) σ m (neutral V U) ↔
        LE_InterpWith (WithRec naturals) σ m (.sort .zero) := by
  let b := TShape.bot
  let r := TShape.sort false
  let σ := (Valuation.nil.push b).push b
  have bb : b.HasType b :=
    TShape.HasType.bot_iff.mpr (TShape.HasType.bot_iff.mpr TShape.HasType.sort_type)
  have tail : Point naturals σ (motive V U) [b,b] TShape.type :=
    .arg (.bot (TShape.le_refl _)) bb
      (.arg (.bot (TShape.le_refl _)) bb
        (.answer (.sort (by change TShape.type ≤ TShape.sort (vlevelNonZero V)
                            rw [vlevelNonZero_succ]; exact TShape.le_refl _))
          TShape.HasType.sort_type))
  obtain ⟨p,P,hP,hp,output,_⟩ := tail.realize nat_lower
  have hZ : LE_InterpWith naturals (σ.push p) TShape.type (minorTy U) :=
    .app (.app (.bvar (TShape.le_refl _)) (.bvar (TShape.le_refl _)) (TShape.le_refl _))
      (.bot (TShape.le_refl _)) output
  have hr : r.HasType TShape.type := TShape.HasType.sort_type
  have point : Point naturals Valuation.nil (eqRecType.instL [V,U]) [b,b,p,r,b,b] r :=
    reflexive_point nat_has_no_refl
      (.bot (TShape.le_refl _)) bb (.bot (TShape.le_refl _)) bb hP hp hZ hr
  refine ⟨((((σ.push p).push r).push b).push b),?_,?_⟩
  · have code := (unchanged (motive_free V U)).mpr hP
    have value := (unchanged (minor_free U)).mpr hZ
    unfold context
    exact .cdecl (.cdecl (.cdecl (.cdecl (.cdecl (.cdecl .nil
      (.bot (TShape.le_refl _)) bb) (.bot (TShape.le_refl _)) bb) code hp) value hr)
      (.bot (TShape.le_refl _)) bb) (.bot (TShape.le_refl _)) bb
  · intro m
    have bound := neutral_at (ρ := Valuation.nil) (proof := b) (m := m)
      nat_lower point (TShape.le_refl _)
    refine bound.trans ⟨fun le => .sort (by rw [vlevelNonZero_zero]; exact le),fun obs => ?_⟩
    simpa only [vlevelNonZero_zero] using LE_InterpWith.sort_le obs

/-- A non-bottom observation on the neutral term is genuinely due
to the new operation. Removing Eq.rec loses it. -/
theorem positive_difference :
    ∃ σ, LE_InterpWith.FitsWith (WithRec naturals) (context V U) σ ∧
      LE_InterpWith (WithRec naturals) σ (TShape.sort false) (neutral V U) ∧
      ¬ LE_InterpWith naturals σ (TShape.sort false) (neutral V U) := by
  obtain ⟨σ,fits,same⟩ := concrete
  refine ⟨σ,fits,(same _).mpr (.sort (by rw [vlevelNonZero_zero]; exact TShape.le_refl _)),?_⟩
  have absent (m : TShape) : ¬ naturals m (recName eqName) [V,U] := by
    intro h
    generalize nm : recName eqName = c at h
    generalize levels : [V,U] = ls at h
    cases h <;> cases levels
  intro seen
  exact TShape.sort_not_le_bot _ (LE_InterpWith.appN_const_bot absent
    [.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 1,.bvar 0] seen)

end Controls

end Mettapedia.Languages.Lean.Spec.EqualityShapes
