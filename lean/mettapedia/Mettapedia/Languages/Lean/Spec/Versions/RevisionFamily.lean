module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionState

/-!
# Admitting an inductive family in a revised history

The three typing environments are the original one, the environment
after the type formers, and the environment after the constructors.
Each premise uses the permission-sensitive judgment. The earlier
signature checks are consequences, including typing each recursor
before it is present. The computation rules are checked later, with
all the recursors present but their equations still unavailable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open Theory Layout Block
open _root_.Lean (DefinitionSafety Name)

variable {t : Theory} {r : Request} {cs : List ConstInfo} {policy : AxiomPolicy}

def familyJ (t : Theory) (s : DefinitionSafety) : Block.Judgment :=
  fun U Γ e e' A => Derives t U s (Γ.map .cdecl) e e' A

theorem Theory.Valid.familyClosed (ok : Valid t) (s : DefinitionSafety) :
    (familyJ t s).Closed := by
  intro U Γ x y A tel ty
  exact typedJ_closed ok.hidden tel (Derives.forget (fun _ => ok.hidden) ty)

private theorem visible_signature (E : Env)
    (showing : ∀ ci ∈ cs, ci.hideProof = ci) :
    (cs.foldl Env.extend E).hideProofs = cs.foldl Env.extend E.hideProofs := by
  induction cs generalizing E with
  | nil => rfl
  | cons ci cs ih =>
    rw [List.foldl_cons,List.foldl_cons,ih _ (fun x m => showing x (List.mem_cons_of_mem _ m))]
    have head : (E.extend ci).hideProofs = E.hideProofs.extend ci := by
      simp only [Env.hideProofs,Env.extend,Env.mk.injEq]
      constructor
      · funext n
        split <;> simp [showing ci List.mem_cons_self]
      · exact True.intro
    rw [head]

private theorem equations_append (ok : Valid t)
    (more : Grows t (t.append cs)) : (t.append cs).equations = t.equations := by
  funext df
  exact propext ⟨fun ⟨p,h,_⟩ => ⟨p,h,ok.active h⟩,more.laws⟩

private theorem toTyped {s : DefinitionSafety} (ok : Valid t)
    (more : Grows t (t.append cs)) (later : Valid (t.append cs))
    (showing : ∀ ci ∈ cs, ci.hideProof = ci) :
    ∀ U Γ e e' A, familyJ (t.append cs) s U Γ e e' A →
      typedJ true t.guard (cs.foldl Env.extend (t.visible)) t.equations s U Γ e e' A := by
  intro U Γ e e' A h
  have erased := Derives.forget (fun _ => later.hidden) h
  have view : (t.append cs).visible = cs.foldl Env.extend t.visible := by
    simp only [Theory.visible,Theory.append,ok.revision,Revision.visible,visible_signature _ showing]
  rw [equations_append ok more,view,← more.guard] at erased
  exact erased

/-- A nested container is present with the signatures it actually
published, its original flags and all of its enabled equations. -/
def Available (t : Theory) (s : DefinitionSafety) (d : InductDecl) : Prop :=
  ∃ r : Request, r.d = d ∧ Request.Matches .v438 r ∧
    (∀ ci ∈ r.records, t.visible.lookup ci.name = some ci ∧ constAllowed s ci) ∧
    r.known t.index ∧ (∀ df ∈ r.published t.index, t.equations df ∧ eqAllowed s df) ∧
    ∀ ⦃n f⦄, r.lookup n = some f → t.index n = some f

theorem Available.resident {s : DefinitionSafety} {d : InductDecl} (h : Available t s d) :
    Resident t.index .v438 t.visible t.equations s d := by
  obtain ⟨entry,name,shape,records,known,laws,_⟩ := h
  exact ⟨entry,name,shape,records,known,laws⟩

theorem Available.grow {s : DefinitionSafety} {d : InductDecl} {u : Theory}
    (h : Available t s d) (more : Grows t u) : Available u s d := by
  obtain ⟨entry,name,shape,records,known,laws,permissions⟩ := h
  obtain ⟨checked,same⟩ := Request.stable known more.features
  refine ⟨entry,name,shape,fun ci m => ⟨more.visible.lookup (records ci m).1,(records ci m).2⟩,
    checked,?_,fun _ _ old => more.features (permissions old)⟩
  rw [Request.published,same]
  exact fun df m => ⟨more.laws (laws df m).1,(laws df m).2⟩

/-- All auxiliary flag choices are justified by the earlier index. The auxiliary
type formers come in whole groups of families that are available. -/
structure Family (policy : AxiomPolicy) (t : Theory) (r : Request) : Prop where
  shape : Request.Matches .v438 r
  inherited : r.Inherited t.index
  known : r.known (r.extend t.index)
  permitted : r.isUnsafe = true → policy.allowUnsafe = true
  fresh : ∀ ci ∈ r.records, t.env.lookup ci.name = none
  distinct : (r.records.map ConstInfo.name).Nodup
  reserved : ∀ ci ∈ r.records, isQuotFamily ci.name = false
  formed : Formation .v438 (familyJ t r.safety)
    (Available t r.safety)
    (familyJ (t.append (typeInfos r.d r.isUnsafe)) r.safety) r.d r.isUnsafe
  laid : LaidOut (Available t r.safety) r.d
  recursors : ∀ ci ∈ r.recs, ci.type.LevelWF ci.uvars ∧
    ∃ level, Derives (t.append r.base) ci.uvars r.safety [] ci.type ci.type (.sort level)

namespace Family

private theorem sublist (h : Family policy t r) (sub : cs.Sublist r.records)
    (typed : ∀ ci ∈ cs, ci.type.ClosedN 0)
    (none : ∀ ci ∈ cs, ci.deltaValue? = Option.none)
    (ok : Valid t) : Grows t (t.append cs) ∧ Valid (t.append cs) := by
  have fresh (ci) (m : ci ∈ cs) := h.fresh ci (sub.subset m)
  have distinct := h.distinct.sublist (sub.map ConstInfo.name)
  exact ⟨grows_append fresh distinct,ok.append fresh distinct fun ci m =>
    ⟨typed ci m,fun _ val => by rw [none ci m] at val; contradiction⟩⟩

theorem verified (h : Family policy t r) (ok : Valid t) :
    Verified .v438 t.guard policy t.env t.equations r t.index := by
  have base : r.base.Sublist r.records := List.sublist_append_left _ _
  have heads : (typeInfos r.d r.isUnsafe).Sublist r.records := by
    apply List.Sublist.trans _ base
    rw [h.shape.1]
    exact List.sublist_append_left _ _
  have typedHeads := h.formed.typeInfos_closed (ok.familyClosed _) r.isUnsafe
  obtain ⟨headGrowth,headOK⟩ := h.sublist heads typedHeads
    (fun ci m => blockInfos_noDelta _ _ ci (typeInfos_sublist _ _ ci m)) ok
  have joint := h.formed.together (fun _ _ _ _ _ proof => Derives.weakenTheory headGrowth proof)
  have scope := joint.scoped (headOK.familyClosed _) (headOK.familyClosed _)
  have included (ci) (m : ci ∈ r.base) : ci ∈ blockInfos r.d r.isUnsafe := by
    rw [h.shape.1] at m
    exact List.mem_append_left _ m
  obtain ⟨baseGrowth,baseOK⟩ := h.sublist base
    (fun ci m => scope.blockInfos_closed r.isUnsafe ci (included ci m))
    (fun ci m => blockInfos_noDelta _ _ ci (included ci m)) ok
  have headVisible (ci) (m : ci ∈ typeInfos r.d r.isUnsafe) : ci.hideProof = ci := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl
  have baseVisible (ci) (m : ci ∈ r.base) : ci.hideProof = ci := by
    rw [h.shape.1] at m
    rcases List.mem_append.mp m with a | b
    · exact headVisible _ a
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
      rfl
  refine ⟨h.shape,h.permitted,h.fresh,h.distinct,h.reserved,?_,?_,?_⟩
  · have wf := h.formed.mono
      (J' := typedJ true t.guard t.visible t.equations r.safety)
      (newer := Resident t.index .v438 t.visible t.equations r.safety)
      (fun _ _ _ _ _ j => Derives.forget (fun _ => ok.hidden) j) (fun _ h => h.resident)
      (toTyped ok headGrowth headOK headVisible)
    rw [Theory.visible,ok.revision] at wf
    exact wf
  · have laid := h.laid.mono fun _ present => present.resident
    rw [Theory.visible,ok.revision] at laid
    exact laid
  · intro ci m
    obtain ⟨scope,level,deriv⟩ := h.recursors ci m
    have result := toTyped (s := r.safety) ok baseGrowth baseOK baseVisible
      ci.uvars [] _ _ _ deriv
    rw [Theory.visible,ok.revision] at result
    exact ⟨scope,level,result⟩

end Family

def signature (t : Theory) (r : Request) : Theory :=
  { t with env := r.after t.env, index := r.extend t.index }

def incoming (t : Theory) (r : Request) (o : Origin) (df : Equation) : Prop :=
  ∃ n, o = .recursor n ∧ (n,df) ∈ r.active (r.extend t.index)

def addFamily (t : Theory) (r : Request) : Theory :=
  (signature t r).contribute (incoming t r)

namespace Family

theorem grows (h : Family policy t r) (ok : Valid t) : Grows t (signature t r) :=
  ⟨rfl,rfl,(h.verified ok).grows,fun _ _ prev => ok.index.keep prev (h.verified ok),
    fun _ _ prev => prev⟩

theorem valid (h : Family policy t r) (ok : Valid t) : Valid (signature t r) := by
  have layout := h.verified ok
  have closed := layout.closed ok.closed
  apply ok.records (h.grows ok) (ok.index.extend layout) _ (fun _ _ prev => prev)
  intro n ci read
  have typed := closed.type_closed read
  rcases Env.lookup_foldl_extend (E := t.env) (added := r.records) read with ⟨member,_⟩ | prior
  · have noValue : ci.deltaValue? = none := by
      rcases List.mem_append.mp member with base | recursor
      · rw [h.shape.1] at base
        exact blockInfos_noDelta _ _ ci (List.mem_append_left _ base)
      · obtain ⟨_,_,_,_,eq⟩ := h.shape.2
        rw [eq] at recursor
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp recursor
        rfl
    exact .inr ⟨typed,fun _ eq => by rw [noValue] at eq; contradiction⟩
  · exact .inl prior

theorem activated (ok : Valid t) {n : Name} {df : Equation}
    (mem : (n,df) ∈ r.active (r.extend t.index)) :
    (signature t r).enabled df (.recursor n) :=
  by
    refine ⟨ok.revision,?_⟩
    rw [Theory.allow,Bool.or_eq_true]
    exact .inr (List.mem_filter.mp mem).2

theorem publish (h : Family policy t r) (ok : Valid t)
    (laws : ∀ df ∈ r.computations, RuleTyped (signature t r) df) :
    Grows t (addFamily t r) ∧ Valid (addFamily t r) := by
  refine ⟨(h.grows ok).trans (grows_contribute ..),
    (h.valid ok).contribute (extra := incoming t r) ?_⟩
  rintro p df ⟨n,rfl,m⟩
  exact ⟨laws df (Request.member m),activated ok m⟩

/-- A safe block becomes available as a container with precisely its
own recursor profile, including when that profile omits computation. -/
theorem available (h : Family policy t r) (ok : Valid t)
    (registered : Valid (addFamily t r)) (safe : r.isUnsafe = false) (s : DefinitionSafety) :
    Available (addFamily t r) s r.d := by
  refine ⟨r,rfl,h.shape,?_,h.known,?_,?_⟩
  · intro ci m
    have facts : ci.hideProof = ci ∧ ci.isUnsafe = false ∧ ci.isPartial = false := by
      rcases List.mem_append.mp m with base | recursor
      · rw [h.shape.1] at base
        rcases List.mem_append.mp base with type | ctor
        · obtain ⟨_,_,rfl⟩ := List.mem_map.mp type
          exact ⟨rfl,safe,rfl⟩
        · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ctor
          exact ⟨rfl,safe,rfl⟩
      · obtain ⟨_,_,_,_,eq⟩ := h.shape.2
        rw [eq] at recursor
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp recursor
        exact ⟨rfl,safe,rfl⟩
    constructor
    · rw [Theory.visible,registered.revision]
      exact (Env.lookup_hideProofs ((h.verified ok).present m)).trans (congrArg some facts.1)
    · simp [constAllowed,facts.2.1,facts.2.2]
  · intro law published
    obtain ⟨⟨n,df⟩,active,rfl⟩ := List.mem_map.mp published
    have mem : df ∈ r.computations := Request.member active
    have source : (addFamily t r).registered (.recursor n) df := .inr ⟨n,rfl,active⟩
    refine ⟨⟨_,source,registered.active source⟩,?_⟩
    obtain ⟨a,more,explicit,_⟩ := h.shape.2
    rw [Request.computations,explicit] at mem
    obtain ⟨_,_,_,_,eq,_⟩ := Recursors.backed_by_rule _ (q := Recursors.declared a) mem
    rw [eq]
    simp [eqAllowed,safe]
  · intro n f hit
    change r.extend t.index n = some f
    simp [Request.extend,hit]

end Family

end Mettapedia.Languages.Lean.Spec.Revision
