module

public import Mettapedia.Languages.Lean.Spec.ProductApplications
public import Mettapedia.Languages.Lean.Spec.NestedPreservation

/-!
# Discharging local family variables in the header environment

A declared type former becomes its freshly introduced constant
applied to the common parameters. An auxiliary type former becomes
its previously checked container application. Neither case needs
a constructor or equation of the block being admitted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ProductFormation

open Lean4Lean (VLevel)
open _root_.Lean (Name)

variable {E F : Env} {eqs more : Equation → Prop} {U V i : Nat} {Γ Δ : List LocalDecl}
    {d : LocalDecl} {u : VLevel} {e x y A B C D : Expr} {ls : List VLevel}

open Expr

def signature (t : InductiveType) := forallTel t.indices (.sort t.level)

def meaning (d : InductDecl) (t : InductiveType) :=
  match t.container with
  | none => appN (.const t.name (VLevel.params d.uvars)) (bvarsFrom 0 d.nparams)
  | some C => appN (.const C.name C.levels) C.args

def parameters (d : InductDecl) := d.types.reverse.map signature
def values (d : InductDecl) := d.types.reverse.map (meaning d)
def locals (d : InductDecl) := independent (parameters d)

variable {decl : InductDecl} {t : InductiveType} {old : InductDecl → Prop}

structure Headers (E : Env) (eqs : Equation → Prop) (decl : InductDecl) : Prop where
  unused : Nested.Fresh E decl
  closed : EnvClosed (Nested.headers E decl) eqs
  levels : ∀ ci ∈ Block.typeInfos decl false, ci.type.LevelWF ci.uvars
  auxiliary : ∀ t ∈ decl.types.drop decl.norig, t.container.isSome

theorem Headers.declared (heads : Headers E eqs decl)
    (member : t ∈ decl.types) (ordinary : t.container = none)
    (formed : Judges E eqs decl.uvars [] t.type (forallTel (decl.params ++ t.indices) (.sort t.level))
      (.sort u)) :
    Judges (Nested.headers E decl) eqs decl.uvars (decl.params.reverse.map .cdecl)
      (meaning decl t) (meaning decl t) (signature t) := by
  let ci := Block.typeInfo decl false t
  have inside : ci ∈ Block.typeInfos decl false := by
    have split : t ∈ decl.types.take decl.norig ++ decl.types.drop decl.norig := by simpa
    rcases List.mem_append.mp split with early | late
    · exact List.mem_map_of_mem early
    · have extra := heads.auxiliary _ late
      simp [ordinary] at extra
  have present : (Nested.headers E decl).lookup t.name = some ci := by
    rw [Nested.headers_eq]
    exact Env.lookup_foldl_extend_of_mem (Block.typeInfos_nodup heads.unused.distinct) inside
  have ok : constAllowed .safe ci :=
    Block.blockInfos_allowed decl false ci (Block.typeInfos_sublist decl false ci inside)
  have wf : t.type.LevelWF decl.uvars := heads.levels ci inside
  have params : ∀ l ∈ VLevel.params decl.uvars, l.WF decl.uvars := fun _ h => VLevel.params_wf h
  have name : Judges (Nested.headers E decl) eqs decl.uvars []
      (.const t.name (VLevel.params decl.uvars)) (.const t.name (VLevel.params decl.uvars))
      (t.type.instL (VLevel.params decl.uvars)) :=
    .constDF present ok (heads.levels ci inside) params params (by simp [ci,Block.typeInfo,ConstInfo.uvars])
      (forall₂_equiv_refl _)
  rw [wf.instL_params] at name
  rw [forallTel_append] at formed
  have converted := TypedDefEq.defeqDF
    (formed.envMono heads.unused.headers_le.lookup (fun _ known => known)) name
  have applied := appliedToLocals heads.closed converted
  simp only [meaning,ordinary,signature,InductDecl.nparams]
  simpa only [List.append_nil,liftN] using applied

theorem Headers.typed (heads : Headers E eqs decl)
    (member : t ∈ decl.types) (formed : Block.TypeWF (Local E eqs) old decl t) :
    Judges (Nested.headers E decl) eqs decl.uvars (decl.params.reverse.map .cdecl)
      (meaning decl t) (meaning decl t) (signature t) := by
  have source := formed.2.2.2
  cases kind : t.container with
  | none =>
    rw [kind] at source
    obtain ⟨_,result⟩ := source
    exact heads.declared member kind result
  | some container =>
    rw [kind] at source
    simp only [meaning,kind]
    exact TypedDefEq.envMono heads.unused.headers_le.lookup (fun _ known => known) source.2.1

theorem Headers.filling (heads : Headers E eqs decl)
    (formed : ∀ t ∈ decl.types, Block.TypeWF (Local E eqs) old decl t) :
    Filling (Nested.headers E decl) eqs decl.uvars decl.params.reverse (locals decl) (values decl) := by
  apply simultaneous
  suffices ∀ ts : List InductiveType, (∀ t ∈ ts, t ∈ decl.types) →
      List.Forall₂ (fun A x => Judges (Nested.headers E decl) eqs decl.uvars
        (decl.params.reverse.map .cdecl) x x A) (ts.map signature) (ts.map (meaning decl)) from
    this decl.types.reverse (fun _ h => List.mem_reverse.mp h)
  intro ts
  induction ts with
  | nil => exact fun _ => .nil
  | cons t ts ih =>
    intro subset
    have member := subset t List.mem_cons_self
    exact .cons (heads.typed member (formed t member)) (ih (fun _ h => subset _ (.tail _ h)))

theorem at_family (decl : InductDecl) (i : Nat) (bound : i < decl.ntypes) :
    (values decl)[decl.ntypes-1-i]? = some (decl.typeApp i 0 []) := by
  have size : i < decl.types.length := bound
  rw [values, List.getElem?_map, List.getElem?_reverse (by
    simp only [InductDecl.ntypes];omega)]
  rw [show decl.types.length - 1 - (decl.ntypes - 1 - i) = i by
    simp only [InductDecl.ntypes];omega]
  simp only [InductDecl.typeApp,InductDecl.containerOf,InductDecl.typeName,
    List.getElem?_eq_getElem size,Option.bind_some,Option.map_some,Option.getD_some,
    meaning]
  cases decl.types[i].container <;> simp [liftN_zero]

end Mettapedia.Languages.Lean.Spec.ProductFormation
