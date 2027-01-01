module

public import Mettapedia.Languages.Lean.Spec.MotiveTyping

/-!
# A block's data before any of its recursors

The types and their constructors suffice for typing the methods.
The construction below makes this intermediate theory directly from
the formation judgment. It does not require the recursors to have
been checked. Auxiliary constructors still use the earlier container.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ConstructorStage

open Expr Lean4Lean Revision Block
open Revision.Layout (Request data Formation)
open ConstructorTelescopes (displayed)
open _root_.Lean (DefinitionSafety)
open ProductFormation (arguments_shift)

variable {t u : Theory} {r : Request} {cs ds : List ConstInfo} {s : DefinitionSafety}
    {v : Revision} {previous : InductDecl → Prop}
    {i : Nat} {ty : InductiveType} {c : Constructor} {d : InductDecl}

structure Data (t : Theory) (r : Request) : Prop extends HeaderStage t r where
  available : ∀ ci ∈ data r.d r.isUnsafe, t.visible.lookup ci.name = some ci

theorem included {ci : ConstInfo} {flag : Bool} (mem : ci ∈ data d flag) : ci ∈ blockInfos d flag :=
  List.mem_append_left _ mem

theorem exposed {d : InductDecl} (unsafeFlag : Bool) :
    ∀ ci ∈ data d unsafeFlag, ci.hideProof = ci := by
  intro ci hit
  rcases List.mem_append.mp hit with first | second
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp first
    rfl
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp second
    rfl

theorem subtheory (sub : cs.Sublist ds)
    (fresh : ∀ ci ∈ ds, t.env.lookup ci.name = none)
    (distinct : (ds.map ConstInfo.name).Nodup) :
    Grows (t.append cs) (t.append ds) := by
  have more := Theory.grows_append fresh distinct
  refine ⟨rfl,rfl,?_,fun _ _ h => h,fun _ _ h => h⟩
  refine ⟨?_,by simp only [Theory.append,Env.quotInit_foldl_extend,imp_self]⟩
  intro name ci hit
  rcases Env.lookup_foldl_extend (E := t.env) (added := cs) hit with ⟨mem,eq⟩ | prior
  · rw [← eq]
    exact Env.lookup_foldl_extend_of_mem distinct (sub.subset mem)
  · exact more.names.lookup prior

theorem append_closed
    (closed : EnvClosed t.visible t.equations)
    (active : ∀ ⦃o df⦄, t.registered o df → t.enabled df o)
    (fresh : ∀ ci ∈ cs, t.env.lookup ci.name = none)
    (distinct : (cs.map ConstInfo.name).Nodup)
    (publicRow : ∀ ci ∈ cs, ci.hideProof = ci)
    (bounded : ∀ ci ∈ cs, ci.type.ClosedN 0)
    (fixed : ∀ ci ∈ cs, ci.deltaValue? = none) :
    EnvClosed (t.append cs).visible (t.append cs).equations := by
  have same : (t.append cs).equations = t.equations := by
    funext df
    exact propext ⟨fun ⟨o,h,_⟩ => ⟨o,h,active h⟩,(Theory.grows_append fresh distinct).laws⟩
  rw [same,FamilyAssignment.same_view t cs publicRow]
  exact closed.foldl_extend bounded fixed

theorem current (closed : EnvClosed t.visible t.equations)
    (active : ∀ ⦃o df⦄, t.registered o df → t.enabled df o)
    (base : r.base = data r.d r.isUnsafe)
    (fresh : ∀ ci ∈ r.base, t.env.lookup ci.name = none)
    (distinct : (r.base.map ConstInfo.name).Nodup)
    (form : Formation v (familyJ t r.safety) previous
      (familyJ (t.append (typeInfos r.d r.isUnsafe)) r.safety) r.d r.isUnsafe) :
    Data (t.append r.base) r := by
  let heads := typeInfos r.d r.isUnsafe
  have sub : heads.Sublist r.base := by rw [base]; exact List.sublist_append_left _ _
  have freshH (ci) (m : ci ∈ heads) := fresh ci (sub.subset m)
  have distinctH := distinct.sublist (sub.map ConstInfo.name)
  have more := Theory.grows_append freshH distinctH
  have keep := subtheory sub fresh distinct
  have joint := form.together (fun _ _ _ _ _ j => Derives.weakenTheory more j)
  have pub (ci) (m : ci ∈ r.base) := exposed r.isUnsafe ci (d := r.d) (base ▸ m)
  have includedBase (ci) (m : ci ∈ r.base) : ci ∈ blockInfos r.d r.isUnsafe :=
    List.mem_append_left _ (base ▸ m : ci ∈ data r.d r.isUnsafe)
  have fixed (ci) (m : ci ∈ r.base) := blockInfos_noDelta _ _ ci (includedBase ci m)
  have headOK := append_closed closed active freshH distinctH
    (fun ci m => pub ci (sub.subset m))
    (form.typeInfos_closed (fun ctx h => typedJ_closed closed ctx
      (Derives.forget (fun _ => closed) h)) r.isUnsafe)
    (fun ci m => fixed ci (sub.subset m))
  have read (ci) (hit : ci ∈ r.base) : (t.append r.base).visible.lookup ci.name = some ci := by
    rw [FamilyAssignment.same_view t r.base pub]
    exact Env.lookup_foldl_extend_of_mem distinct hit
  have hs : HeaderStage (t.append heads) r := by
    refine ⟨headOK,?_,_,joint⟩
    intro ci hit
    rw [FamilyAssignment.same_view t heads (fun ci m => pub ci (sub.subset m))]
    exact Env.lookup_foldl_extend_of_mem distinctH hit
  have bounded (ci) (m : ci ∈ r.base) :=
    hs.scope.blockInfos_closed r.isUnsafe ci (includedBase ci m)
  have full := append_closed closed active fresh distinct pub bounded fixed
  exact ⟨⟨full,fun ci m => read ci (sub.subset m),previous,
    joint.mono (fun _ _ _ _ _ h => Derives.weakenTheory keep h) (fun _ => id)
      (fun _ _ _ _ _ h => Derives.weakenTheory keep h)⟩,
    fun ci m => read ci (base.symm ▸ m)⟩

theorem Data.grow (stage : Data t r) (more : Grows t u)
    (closed : EnvClosed u.visible u.equations) : Data u r := by
  obtain ⟨old,formed⟩ := stage.formed
  exact ⟨⟨closed,fun ci m => more.visible.lookup (stage.present ci m),old,
    formed.mono (fun _ _ _ _ _ h => Derives.weakenTheory more h) (fun _ => id)
      (fun _ _ _ _ _ h => Derives.weakenTheory more h)⟩,
    fun ci m => more.visible.lookup (stage.available ci m)⟩


theorem Data.public_index (stage : Data t r)
    (member : r.d.types[i]? = some ty) (ordinary : r.d.containerOf i = none) : i < r.d.norig := by
  obtain ⟨_,wf⟩ := stage.formed
  apply Nat.lt_of_not_ge
  intro late
  have found : (r.d.types.drop r.d.norig)[i-r.d.norig]? = some ty := by
    rw [List.getElem?_drop,Nat.add_sub_of_le late,member]
  have yes := wf.2.1 ty (List.mem_of_getElem? found)
  simp [InductDecl.containerOf,member] at ordinary
  rw [ordinary] at yes
  cases yes

/-- Only the public case needs the newly added constructor name.
In particular no auxiliary names are smuggled into the environment. -/
theorem Data.published (stage : Data t r)
    (member : r.d.types[i]? = some ty) (here : c ∈ ty.ctors)
    (ordinary : r.d.containerOf i = none) :
    familyJ t r.safety r.d.uvars r.d.params.reverse (r.d.ctorApp i c 0 [])
      (r.d.ctorApp i c 0 []) (displayed r.d i c) := by
  let ci := ctorInfo r.d r.isUnsafe i c
  have mem : ci ∈ data r.d r.isUnsafe := by
    apply List.mem_append_right
    refine List.mem_map.mpr ⟨(i,c),List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
    · exact InductDecl.mem_ctors.mpr ⟨ty,member,here⟩
    · exact decide_eq_true (stage.public_index member ordinary)
  have read : t.visible.lookup c.name = some ci := stage.available ci mem
  have permit : constAllowed r.safety ci := blockInfos_allowed _ _ ci (included mem)
  obtain ⟨_,display⟩ := ConstructorTelescopes.public_type stage.toHeaderStage member here ordinary
  have wf := (display.forget (fun _ => stage.closed)).closedLevels.1
  have good : ∀ l ∈ VLevel.params r.d.uvars, l.WF r.d.uvars := fun _ h => VLevel.params_wf h
  have ctor : Derives t r.d.uvars r.safety [] (.const c.name (VLevel.params r.d.uvars))
      (.const c.name (VLevel.params r.d.uvars)) ((r.d.ctorType i c).instL (VLevel.params r.d.uvars)) :=
    .constDF read permit wf good good VLevel.params_length (forall₂_equiv_refl _)
  rw [wf.instL_params] at ctor
  have filled := (Derives.defeqDF display ctor).openTel stage.closed
  simpa only [familyJ,InductDecl.ctorApp,ordinary,List.append_nil,InductDecl.nparams,liftN] using filled

theorem Data.applied (stage : Data t r) (member : r.d.types[i]? = some ty) (here : c ∈ ty.ctors) :
    let obj := r.d.ctorApp i c 0 []
    familyJ t r.safety r.d.uvars r.d.params.reverse obj obj
      (forallTel (c.fields.map Field.type) (r.d.typeApp i c.fields.length c.ret)) := by
  cases h : r.d.containerOf i with
  | none =>
    exact Derives.defeqDF (ConstructorTelescopes.comparison stage.toHeaderStage member here).2.symm
      (stage.published member here h)
  | some C =>
    have wf := (stage.constructor (InductDecl.mem_ctors.mpr ⟨ty,member,here⟩)).2.2.2
    rw [h] at wf
    exact wf

theorem enter (d : InductDecl) (i : Nat) (c : Constructor) (k : Nat) (as : List Expr) :
    d.ctorApp i c k as = ((d.ctorApp i c 0 []).liftN k).appN as := by
  unfold InductDecl.ctorApp
  cases d.containerOf i <;>
    simp only [List.append_nil,appN_append,liftN_appN,liftN,arguments_shift,
      List.map_map,Function.comp_def,liftN_zero]

theorem Data.at_fields (stage : Data t r) (member : r.d.types[i]? = some ty) (here : c ∈ ty.ctors) :
    let obj := r.d.ctorApp i c c.fields.length (bvarsFrom 0 c.fields.length)
    familyJ t r.safety r.d.uvars ((c.fields.map Field.type).reverse ++ r.d.params.reverse) obj obj
      (r.d.typeApp i c.fields.length c.ret) := by
  have found := Derives.openTel stage.closed (stage.applied member here)
  rw [List.length_map,← List.map_append] at found
  rw [enter]
  exact found

end Mettapedia.Languages.Lean.Spec.ConstructorStage
