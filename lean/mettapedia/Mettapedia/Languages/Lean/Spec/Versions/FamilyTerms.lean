module

public import Mettapedia.Languages.Lean.Spec.Versions.ContextAction
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionFamily
public import Mettapedia.Languages.Lean.Spec.UniverseScope
public import Mettapedia.Languages.Lean.Spec.ProductPositions

/-!
# Typing the result of a constructor before admitting the block

The available names are the earlier library plus the public type
formers. No constructor, eliminator or computation equation from the
current block is available. The auxiliary rows of nested declarations
use the original container at its specialized arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision
open Lean4Lean Expr Block Layout
open _root_.Lean (DefinitionSafety Name)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {f g A B : Expr} {xs : List Expr} {u : VLevel}

theorem Derives.atFresh (closed : EnvClosed t.visible t.equations)
    (fn : Derives t U s Γ f g (.forallE A B)) :
    Derives t U s (.cdecl A :: Γ) (.app f.lift (.bvar 0)) (.app g.lift (.bvar 0)) B := by
  have move := fn.weak closed (.cdecl A)
  have applied := Derives.appDF (A := A.lift) (B := B.liftN 1 1) move (.bvar .zeroC)
  rwa [inst_self_lift B 0] at applied

/-- Open a dependent product at its own variables, in declaration order. -/
theorem Derives.openTel (closed : EnvClosed t.visible t.equations)
    (fn : Derives t U s Γ f g (forallTel xs B)) :
    Derives t U s (xs.reverse.map .cdecl ++ Γ)
      ((f.liftN xs.length).appN (bvarsFrom 0 xs.length))
      ((g.liftN xs.length).appN (bvarsFrom 0 xs.length)) B := by
  induction xs generalizing Γ f g with
  | nil => simpa only [List.length_nil,List.reverse_nil,List.map_nil,List.nil_append,
      bvarsFrom_zero,appN_nil,liftN_zero,forallTel_nil] using fn
  | cons a xs ih =>
    have step := Derives.atFresh closed (A := a) (B := forallTel xs B) fn
    have result := ih step
    have lift (x : Expr) :
        (Expr.app x.lift (.bvar 0)).liftN xs.length =
          .app (x.liftN (xs.length+1)) (.bvar xs.length) := by
      change Expr.app ((x.liftN 1).liftN xs.length) ((Expr.bvar 0).liftN xs.length) = _
      rw [liftN_liftN_merge x 1 xs.length 0 0 (Nat.le_refl _) (by decide),liftN_bvar]
      simp [Nat.add_comm]
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.singleton_append,List.length_cons,bvarsFrom_succ,Nat.zero_add,appN_cons,lift]
      using result

theorem inst_domains (x : Expr) (k : Nat) (args : List Expr) (u : VLevel) :
    (forallTel args (.sort u)).inst x k = forallTel (instTel x k args) (.sort u) := by
  induction args generalizing k with
  | nil => rfl
  | cons _ _ ih => rw [forallTel_cons,inst,instTel_cons,forallTel_cons,ih]

theorem Derives.atIndices {ctx args : List Expr}
    (fn : Derives t U s (ctx.map .cdecl) f g (forallTel xs (.sort u)))
    (typed : Judgment.ArgsWF (familyJ t s) U ctx args xs) :
    Derives t U s (ctx.map .cdecl) (f.appN args) (g.appN args) (.sort u) := by
  induction args generalizing xs f g with
  | nil => cases xs with
    | nil => exact fn
    | cons => exact False.elim typed
  | cons x args ih =>
    cases xs with
    | nil => exact False.elim typed
    | cons A xs =>
      rw [forallTel_cons] at fn
      rw [Judgment.ArgsWF] at typed
      have step := Derives.appDF fn typed.1
      rw [inst_domains] at step
      exact ih step typed.2

/-- The order of the declaration phases is part of the hypothesis.
Both the older and revised verifiers establish it below. -/
structure HeaderStage (t : Theory) (r : Request) : Prop where
  closed : EnvClosed t.visible t.equations
  present : ∀ ci ∈ typeInfos r.d r.isUnsafe, t.visible.lookup ci.name = some ci
  formed : ∃ old, Block.WF (familyJ t r.safety) old (familyJ t r.safety) r.d r.isUnsafe

namespace HeaderStage

variable {r : Request} {policy : AxiomPolicy}

theorem subset {v : Revision} (matchesProfile : Request.Matches v r) :
    (typeInfos r.d r.isUnsafe).Sublist r.records := by
  refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
  rw [matchesProfile.1]
  exact List.sublist_append_left _ _

theorem ofCurrent (checked : Family policy t r) (previous : t.Valid) :
    HeaderStage (t.append (typeInfos r.d r.isUnsafe)) r := by
  have sub := subset checked.shape
  have fresh (ci) (m : ci ∈ typeInfos r.d r.isUnsafe) := checked.fresh ci (sub.subset m)
  have distinct := checked.distinct.sublist (sub.map ConstInfo.name)
  have more := Theory.grows_append fresh distinct
  have typed := checked.formed.typeInfos_closed (previous.familyClosed _) r.isUnsafe
  have ok := previous.append fresh distinct fun ci m =>
    ⟨typed ci m,fun _ val => by
      rw [blockInfos_noDelta _ _ ci (typeInfos_sublist _ _ ci m)] at val
      contradiction⟩
  refine ⟨ok.hidden,?_,_,checked.formed.together (fun _ _ _ _ _ h => Derives.weakenTheory more h)⟩
  intro ci m
  have read := Env.lookup_foldl_extend_of_mem (E := t.env) distinct m
  rw [Theory.visible,ok.revision]
  have clear : ci.hideProof = ci := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl
  exact (Env.lookup_hideProofs read).trans (congrArg some clear)

theorem ofEarlier {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {index : Permissions}
    (checked : Verified .v436 pg policy E eqs r index) (previous : EnvClosed E eqs) :
    HeaderStage (.legacy pg ((typeInfos r.d r.isUnsafe).foldl Env.extend E) eqs) r := by
  have sub := subset checked.matchesProfile
  have fresh (ci) (m : ci ∈ typeInfos r.d r.isUnsafe) := checked.fresh ci (sub.subset m)
  have distinct := checked.distinct.sublist (sub.map ConstInfo.name)
  have more := Env.LE.foldl_extend fresh distinct
  have joint := checked.formed.together
    (fun _ _ _ _ _ h => TypedDefEq.ofView (Env.View.of_le more) (fun _ => id) h)
  refine ⟨?_,fun _ m => Env.lookup_foldl_extend_of_mem distinct m,
    Resident index .v436 E eqs r.safety,?_⟩
  · rw [Theory.legacy_equations]
    exact previous.foldl_extend (checked.formed.typeInfos_closed (typedJ_closed previous) r.isUnsafe)
      (fun ci m => blockInfos_noDelta _ _ ci (typeInfos_sublist _ _ ci m))
  · exact Block.WF.mono (fun _ _ _ _ _ j => Derives.ofEarlier j) (fun _ => id)
      (fun _ _ _ _ _ j => Derives.ofEarlier j) joint

open ProductFormation (family_shift family_appended shift_telescope)

/-- The complete set of family names before any constructor of this
declaration is available. -/
theorem scope (stage : HeaderStage t r) : r.d.Scoped := by
  obtain ⟨_,wf⟩ := stage.formed
  have bounded : (familyJ t r.safety).Closed :=
    fun ctx j => typedJ_closed stage.closed ctx
      (Derives.forget (fun _ => stage.closed) j)
  exact wf.scoped bounded bounded

theorem constructor (stage : HeaderStage t r) {i : Nat} {c : Constructor}
    (member : (i,c) ∈ r.d.ctors) : CtorWF (familyJ t r.safety) r.d i c r.isUnsafe := by
  obtain ⟨_,wf⟩ := stage.formed
  exact wf.2.2.2.2 _ member

/-- All public names use exactly their declared number of universes.
The bound follows from the actual judgment on the type former. -/
theorem named (stage : HeaderStage t r) {ty : InductiveType}
    (member : ty ∈ r.d.types) (ordinary : ty.container = none) :
    Derives t r.d.uvars r.safety []
      (.const ty.name (VLevel.params r.d.uvars)) (.const ty.name (VLevel.params r.d.uvars))
      (forallTel (r.d.params ++ ty.indices) (.sort ty.level)) := by
  obtain ⟨_,wf⟩ := stage.formed
  have inside : ty ∈ r.d.types.take r.d.norig := by
    have split : ty ∈ r.d.types.take r.d.norig ++ r.d.types.drop r.d.norig := by simpa
    rcases List.mem_append.mp split with early | late
    · exact early
    · have extra := wf.2.1 ty late
      simp [ordinary] at extra
  have shown := (wf.2.2.2.1 ty member).2.2.2
  rw [ordinary] at shown
  obtain ⟨w,shape⟩ := shown
  change Derives t _ _ [] _ _ _ at shape
  have levels := (shape.forget (fun _ => stage.closed)).closedLevels.1
  let ci := typeInfo r.d r.isUnsafe ty
  have known : ci ∈ typeInfos r.d r.isUnsafe := List.mem_map_of_mem inside
  have read : t.visible.lookup ty.name = some ci := stage.present ci known
  have allowed : constAllowed r.safety ci :=
    Block.blockInfos_allowed _ _ ci (typeInfos_sublist _ _ _ known)
  have ps : ∀ l ∈ VLevel.params r.d.uvars, l.WF r.d.uvars := fun _ h => VLevel.params_wf h
  have atLevels : Derives t r.d.uvars r.safety []
      (.const ty.name (VLevel.params r.d.uvars)) (.const ty.name (VLevel.params r.d.uvars))
      (ty.type.instL (VLevel.params r.d.uvars)) :=
    .constDF read allowed levels ps ps (by simp [ci,typeInfo,ConstInfo.uvars]) (forall₂_equiv_refl _)
  rw [levels.instL_params] at atLevels
  exact .defeqDF shape atLevels

theorem at_parameters (stage : HeaderStage t r) {i : Nat} {ty : InductiveType}
    (member : r.d.types[i]? = some ty) :
    familyJ t r.safety r.d.uvars r.d.params.reverse
      (r.d.typeApp i 0 []) (r.d.typeApp i 0 []) (forallTel ty.indices (.sort ty.level)) := by
  have mem := List.mem_of_getElem? member
  cases kind : ty.container with
  | none =>
    have fn := stage.named mem kind
    rw [forallTel_append] at fn
    have filled := fn.openTel stage.closed
    simp only [familyJ,InductDecl.typeApp,InductDecl.containerOf,InductDecl.typeName,member,
      Option.bind_some,kind,Option.map_some,Option.getD_some,List.append_nil,InductDecl.nparams]
    simpa only [liftN,List.append_nil] using filled
  | some C =>
    obtain ⟨_,wf⟩ := stage.formed
    have tyOk := (wf.2.2.2.1 ty mem).2.2.2
    rw [kind] at tyOk
    simp only [InductDecl.typeApp,InductDecl.containerOf,member,Option.bind_some,kind,
      List.append_nil,liftN_zero]
    rw [show C.args.map (fun x => x) = C.args from List.map_id _]
    exact tyOk.2.1

theorem at_result (stage : HeaderStage t r) {i : Nat} {ty : InductiveType}
    {c : Constructor} (member : r.d.types[i]? = some ty) (here : c ∈ ty.ctors) :
    familyJ t r.safety r.d.uvars ((c.fields.map Field.type).reverse ++ r.d.params.reverse)
      (r.d.typeApp i c.fields.length c.ret) (r.d.typeApp i c.fields.length c.ret)
      (.sort ty.level) := by
  have fn := stage.at_parameters member
  unfold familyJ at fn
  let fields := (c.fields.map Field.type).reverse
  have shift : LiftCtx c.fields.length 0 (r.d.params.reverse.map .cdecl)
      ((fields ++ r.d.params.reverse).map .cdecl) := by
    rw [List.map_append]
    exact .zero _ (by simp [fields])
  have lifted := fn.weakN stage.closed shift
  rw [family_shift,shift_telescope] at lifted
  have ctor := stage.constructor (InductDecl.mem_ctors.mpr ⟨ty,member,here⟩)
  have args := ctor.2.1
  rw [InductDecl.indicesOf,member] at args
  have result := Derives.atIndices lifted args
  rw [family_appended] at result
  exact result

end HeaderStage
end Mettapedia.Languages.Lean.Spec.Revision
