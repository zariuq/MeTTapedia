module

public import Mettapedia.Languages.Lean.ConLecheModel.Upstream.SpecTransfer
public import Mettapedia.Languages.Lean.ConLecheModel.BlockSoundness

/-!
# The blocks of an admitted stream

The specification's checker admits a stream declaration by declaration (`Check.checkDecl_sound`),
each step keeping the environment (`TypedDeclStep.le`). An admitted block is safe under the
standard policy, all its type formers are declared ones, its names are distinct, it is well formed
(`Check.checkB_wf`), and its records are found under their names once added (`admitted_blocks`);
every record of the admitted environment is one of its declarations' (`envs_lookup_mem`).

* **A type former's constructors** among its block's (`ctors_filter_eq`), and the records of a
  declared type former and its constructor among the block's (`typeInfo_mem_blockInfos`,
  `ctorInfo_mem_blockInfos`).
* **A structure-like family of an admitted stream** (`admitted_struct`), whatever its declared
  type is written as: the type former and the
  constructor the environment records are its block's; the constructor's parameters are the
  block's (by the block's well-formedness, `telDefEq_length`) and its result is the family at
  them alone (`argsWF_nil`), and the block's type formers have distinct names.
* **The environment an admitted block extends** (`admitted_block_at`): reached by admission from
  the empty environment, the block fresh and well formed over the core there, and admission
  continuing from it to the stream's environment.
* **An admitted block in a model of the stream** (`admitted_block_model`): the model is a model of
  the environment the block extends, and of it with the block's type formers, both closed, so it
  reads the block's well-formedness.
* **The point of a structure is constructed in every model of an admitted environment**
  (`pointConstructedAt_of_admitted`): the model, restricted to the environment the family's block
  extends, closed there, reads the block's well-formedness (`specBlockInModel_of_wf`); the block,
  stripped, is lean4lean's (`blockWF_core_iff`), so the no-junk theorem applies
  (`constructed_of_specBlock`), and its fit of the block's telescope is a fit of the constructor's
  declared one (`ctor_fit_declared`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel.Upstream

open Lean4Lean (VLevel)

/-! ## A block's records -/

/-- A block's declared type formers are among its type formers. -/
theorem norig_le (D : Spec.InductDecl) : D.norig ≤ D.types.length :=
  (List.takeWhile_sublist _).length_le

theorem exists_type_of_lt_norig {D : Spec.InductDecl} {d : Nat} (hd : d < D.norig) :
    ∃ t, D.types[d]? = some t :=
  ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hd (norig_le D))⟩

theorem typeName_of {D : Spec.InductDecl} {d : Nat} {t : Spec.InductiveType}
    (ht : D.types[d]? = some t) : D.typeName d = t.name := by
  simp only [Spec.InductDecl.typeName, ht, Option.map_some, Option.getD_some]

/-- The constructor records of a type former, among a block's: its constructors. -/
theorem filter_zipIdx_ctors : ∀ (L : List Spec.InductiveType) (s j : Nat) (t : Spec.InductiveType),
    L[j]? = some t →
    ((L.zipIdx s).flatMap fun td : Spec.InductiveType × Nat => td.1.ctors.map (td.2, ·)).filter
      (fun p => p.1 == s + j) = t.ctors.map (s + j, ·)
  | [], _, _, _, h => by simp at h
  | t' :: L, s, j, t, h => by
    have hrest : ∀ i, i ≤ s → ((L.zipIdx (s + 1)).flatMap fun td : Spec.InductiveType × Nat =>
        td.1.ctors.map (td.2, ·)).filter (fun p => p.1 == i) = [] := by
      intro i hi
      rw [List.filter_eq_nil_iff]
      intro p hp
      obtain ⟨td, htd, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hp
      have := (List.mem_zipIdx htd).1
      simp only [beq_iff_eq]
      omega
    rw [List.zipIdx_cons, List.flatMap_cons, List.filter_append]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [Nat.add_zero, hrest s (Nat.le_refl s), List.append_nil, List.filter_eq_self.mpr]
      intro p hp
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hp
      simp
    | succ j =>
      have h1 : (t'.ctors.map ((t', s).2, ·)).filter (fun p => p.1 == s + (j + 1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp hp
        simp
      rw [h1, List.nil_append, show s + (j + 1) = (s + 1) + j by omega]
      exact filter_zipIdx_ctors L (s + 1) j t (by simpa using h)

theorem ctors_filter_eq {D : Spec.InductDecl} {j : Nat} {t : Spec.InductiveType}
    (ht : D.types[j]? = some t) :
    D.ctors.filter (fun p => p.1 == j) = t.ctors.map (j, ·) := by
  have := filter_zipIdx_ctors D.types 0 j t ht
  simp only [Nat.zero_add] at this
  exact this

/-- A structure-like type former's constructor record is among its block's records. -/
theorem ctorInfo_mem_blockInfos {D : Spec.InductDecl} {j : Nat} (hj : j < D.norig)
    {t : Spec.InductiveType} (ht : D.types[j]? = some t) {c : Spec.Constructor}
    (hc : t.ctors = [c]) :
    Spec.Block.ctorInfo D false j c ∈ Spec.Block.blockInfos D false := by
  have hjc : (j, c) ∈ D.ctors := by
    have : (j, c) ∈ D.ctors.filter (fun p => p.1 == j) := by
      rw [ctors_filter_eq ht, hc]; exact List.mem_singleton_self _
    exact List.mem_of_mem_filter this
  simp only [Spec.Block.blockInfos, List.mem_append, List.mem_map]
  exact .inl (.inr ⟨(j, c), List.mem_filter.mpr ⟨hjc, by simpa using hj⟩, rfl⟩)

theorem typeInfo_mem_blockInfos {D : Spec.InductDecl} {j : Nat} (hj : j < D.norig)
    {t : Spec.InductiveType} (ht : D.types[j]? = some t) :
    Spec.Block.typeInfo D false t ∈ Spec.Block.blockInfos D false := by
  have htm : t ∈ D.types.take D.norig :=
    List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj]; exact ht)
  simp only [Spec.Block.blockInfos, List.mem_append, List.mem_map]
  exact .inl (.inl ⟨t, htm, rfl⟩)

/-! ## Admission -/

theorem envs_le {pg : Spec.ProjGuardPolicy} {fuel : Nat} :
    ∀ {ds : List Spec.Check.Decl} {rcis : List Spec.ConstInfo} {q : Bool}
      {eqs : Spec.Equation → Prop} {eqL : List Spec.Equation},
      (∀ df ∈ eqL, eqs df) → Spec.Check.checkDecls false pg .standard fuel rcis q eqL ds = true →
      (Spec.Check.envOf rcis q).LE (Spec.Check.Decl.envs ds (Spec.Check.envOf rcis q, eqs)).1
  | [], _, _, _, _, _, _ => Spec.Env.LE.refl _
  | d :: ds, rcis, q, eqs, eqL, hL, h => by
    rw [Spec.Check.checkDecls, Bool.and_eq_true, Bool.and_eq_true] at h
    have hle := (Spec.Check.checkDecl_sound (arithL := []) hL (fun _ _ _ h => nomatch h) h.1.1
      h.1.2).le
    rw [Spec.Check.Decl.env_envOf] at hle
    rw [Spec.Check.Decl.envs, Spec.Check.Decl.env_envOf]
    exact hle.trans (envs_le (Spec.Check.Decl.eqns_sound hL d) h.2)

/-- **An admitted stream's blocks**: safe, without auxiliary type formers, with distinct names, well
formed, and their records found under their names. -/
theorem admitted_blocks {pg : Spec.ProjGuardPolicy} {fuel : Nat} :
    ∀ {ds : List Spec.Check.Decl} {rcis : List Spec.ConstInfo} {q : Bool}
      {eqs : Spec.Equation → Prop} {eqL : List Spec.Equation},
      (∀ df ∈ eqL, eqs df) → Spec.Check.checkDecls false pg .standard fuel rcis q eqL ds = true →
      ∀ u D, Spec.Check.Decl.inductDecl u D ∈ ds →
        u = false ∧ D.norig = D.types.length ∧
        ((Spec.Block.blockInfos D u).map Spec.ConstInfo.name).Nodup ∧
        (∃ J inEnv JT, Spec.Block.WF J inEnv JT D) ∧
        ∀ ci ∈ Spec.Block.blockInfos D u,
          (Spec.Check.Decl.envs ds (Spec.Check.envOf rcis q, eqs)).1.lookup ci.name = some ci
  | [], _, _, _, _, _, _, _, _, h => nomatch h
  | d :: ds, rcis, q, eqs, eqL, hL, h, u, D, hd => by
    rw [Spec.Check.checkDecls, Bool.and_eq_true, Bool.and_eq_true] at h
    have hle := envs_le (Spec.Check.Decl.eqns_sound hL d) h.2
    rw [Spec.Check.Decl.envs, Spec.Check.Decl.env_envOf]
    rcases List.mem_cons.mp hd with rfl | hd
    · have h1 := h.1.1
      simp only [Spec.Check.checkDecl, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
        Option.isNone_iff_eq_none, Bool.or_eq_true] at h1
      obtain ⟨⟨⟨hu, hn⟩, hnd⟩, hb⟩ := h1
      have hu' : u = false := by
        rcases hu with hu | hu
        · exact hu
        · cases hu
      have hnd' := Spec.nodup_of_namesNodupB hnd
      refine ⟨hu', Spec.Check.checkB_ordinary hb, hnd',
        ⟨_, _, _, Spec.Check.checkB_wf hL hb (fun _ => True)⟩, fun ci hci => ?_⟩
      apply hle.lookup
      rw [← Spec.Check.Decl.env_envOf]
      exact Spec.Env.lookup_foldl_extend_of_mem hnd' hci
    · exact admitted_blocks (Spec.Check.Decl.eqns_sound hL d) h.2 u D hd

/-- A record of an admitted stream's environment is one of its declarations'. -/
theorem envs_lookup_mem :
    ∀ {ds : List Spec.Check.Decl} {rcis : List Spec.ConstInfo} {q : Bool}
      {eqs : Spec.Equation → Prop} {n : Lean.Name} {ci : Spec.ConstInfo},
      (Spec.Check.Decl.envs ds (Spec.Check.envOf rcis q, eqs)).1.lookup n = some ci →
      ci ∈ rcis ∨ ∃ d ∈ ds, ci ∈ d.infos
  | [], _, _, _, _, _, h => .inl (envOf_lookup_mem h).1
  | d :: ds, rcis, q, eqs, n, ci, h => by
    rw [Spec.Check.Decl.envs, Spec.Check.Decl.env_envOf] at h
    rcases envs_lookup_mem h with h | ⟨d', hd', h'⟩
    · rcases List.mem_append.mp h with h | h
      · exact .inr ⟨d, List.mem_cons_self, List.mem_reverse.mp h⟩
      · exact .inl h
    · exact .inr ⟨d', List.mem_cons_of_mem _ hd', h'⟩

theorem argsWF_nil {J : Spec.Block.Judgment} {U : Nat} {Γ : List Spec.Expr} :
    ∀ {as : List Spec.Expr}, Spec.Block.Judgment.ArgsWF J U Γ as [] → as = []
  | [], _ => rfl
  | _ :: _, h => h.elim

/-- **A structure-like family of an admitted stream**: its block, without auxiliary type formers, the
type former and the constructor the environment records, the constructor's parameters the block's
and its result the family at them alone. -/
theorem admitted_struct {pg : Spec.ProjGuardPolicy} {fuel : Nat} {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    {tn ctorNm : Lean.Name} {indU nP nN ctorU nF : Nat} {allNms : List Lean.Name}
    {isRec isRefl uInd uCtor : Bool} {T : Spec.Expr} {Δ : List Spec.Expr} {B : Spec.Expr}
    (h1 : (admitted ds).1.lookup tn =
      some (.inductInfo tn indU T nP 0 nN allNms [ctorNm] isRec isRefl uInd))
    (h2 : (admitted ds).1.lookup ctorNm =
      some (.ctorInfo ctorNm ctorU (Spec.Expr.forallTel Δ B) tn 0 nP nF uCtor)) :
    ∃ (D : Spec.InductDecl) (j : Nat) (t : Spec.InductiveType) (c : Spec.Constructor),
      Spec.Check.Decl.inductDecl false D ∈ ds ∧ j < D.norig ∧ D.types[j]? = some t ∧
      t.ctors = [c] ∧ t.name = tn ∧ c.name = ctorNm ∧ t.type = T ∧
      D.norig = D.types.length ∧ D.uvars = indU ∧ D.uvars = ctorU ∧ D.nparams = nP ∧
      t.indices = [] ∧
      c.fields.length = nF ∧ D.ctorType j c = Spec.Expr.forallTel Δ B ∧
      c.params.length = nP ∧ c.ret = [] ∧
      ((D.types.take D.norig).map fun t => name t.name).Nodup := by
  rcases envs_lookup_mem h1 with h | ⟨d, hd, hci⟩
  · exact nomatch h
  cases d with
  | inductDecl u D =>
    obtain ⟨rfl, hord, hnd, ⟨J, inEnv, JT, hwf⟩, hfound⟩ :=
      admitted_blocks (fun _ h => nomatch h) hcheck u D hd
    -- the record is a type former's
    obtain ⟨t, htmem, hteq⟩ : ∃ t ∈ D.types.take D.norig, Spec.Block.typeInfo D false t =
        .inductInfo tn indU T nP 0 nN allNms [ctorNm] isRec isRefl uInd := by
      simp only [Spec.Check.Decl.infos, Spec.Block.blockInfos, List.mem_append, List.mem_map] at hci
      rcases hci with (⟨t, ht, he⟩ | ⟨p, -, he⟩) | ⟨d', -, he⟩
      · exact ⟨t, ht, he⟩
      · simp [Spec.Block.ctorInfo] at he
      · simp [Spec.Block.recInfo] at he
    simp only [Spec.Block.typeInfo, Spec.ConstInfo.inductInfo.injEq] at hteq
    obtain ⟨htn, hU, hty, hnP, hnI, -, -, hctors, -, -, -⟩ := hteq
    obtain ⟨c, hc, hcn⟩ : ∃ c, t.ctors = [c] ∧ c.name = ctorNm := by
      cases hcs : t.ctors with
      | nil => rw [hcs] at hctors; simp at hctors
      | cons c rest =>
        rw [hcs] at hctors
        simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at hctors
        exact ⟨c, by rw [hctors.2], hctors.1⟩
    obtain ⟨j, hj, ht⟩ : ∃ j, j < D.norig ∧ D.types[j]? = some t := by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp htmem
      rw [List.getElem?_take] at hi
      split at hi
      · exact ⟨i, ‹_›, hi⟩
      · cases hi
    have hjc : (j, c) ∈ D.ctors := by
      have : (j, c) ∈ D.ctors.filter (fun p => p.1 == j) := by
        rw [ctors_filter_eq ht, hc]; exact List.mem_singleton_self _
      exact List.mem_of_mem_filter this
    -- the constructor's record
    have hl2 := hfound _ (ctorInfo_mem_blockInfos hj ht hc)
    rw [show (Spec.Block.ctorInfo D false j c).name = ctorNm from hcn, h2] at hl2
    simp only [Spec.Block.ctorInfo, Option.some.injEq, Spec.ConstInfo.ctorInfo.injEq] at hl2
    obtain ⟨-, hU', hct, -, -, -, hnF, -⟩ := hl2
    -- the constructor's well-formedness
    obtain ⟨-, -, -, -, hcwf⟩ := hwf
    obtain ⟨-, hargs, -, hcont⟩ := hcwf (j, c) hjc
    have hidx : D.indicesOf j = [] := by
      have : t.indices = [] := List.length_eq_zero_iff.mp hnI
      simp only [Spec.InductDecl.indicesOf, ht, this]
    rw [hidx] at hargs
    have hret : c.ret = [] := argsWF_nil hargs
    have hcon : D.containerOf j = none := by
      simp only [Spec.InductDecl.containerOf, ht, Option.bind_some]
      exact container_of_declared htmem
    simp only [hcon] at hcont
    have hps : c.params.length = D.nparams := telDefEq_length hcont.1
    refine ⟨D, j, t, c, hd, hj, ht, hc, htn, hcn, hty, hord, hU, hU'.symm, hnP, ?_, hnF.symm,
      hct.symm, hps.trans hnP, hret, ?_⟩
    · exact List.length_eq_zero_iff.mp hnI
    · have h := Spec.Block.typeInfos_nodup hnd
      have hmap : (Spec.Block.typeInfos D false).map Spec.ConstInfo.name =
          (D.types.take D.norig).map (·.name) := by
        simp only [Spec.Block.typeInfos, List.map_map]; rfl
      rw [hmap] at h
      have := h.map (f := name) fun _ _ h => name_injective h
      rw [List.map_map] at this
      exact this
  | axiomDecl | defnDecl | thmDecl | opaqueDecl =>
    simp [Spec.Check.Decl.infos] at hci
  | quotDecl => simp [Spec.Check.Decl.infos, Spec.quotInfos] at hci
  | mutualDecl U s defs => simp [Spec.Check.Decl.infos, Spec.Check.mutualRecords] at hci

/-! ## The environment an admitted block extends -/

/-- **The environment an admitted block extends**: reached by admission from the empty
environment, the block's names fresh there and distinct, the block well formed over the core
there (`Check.checkB_wf`), and admission continuing from it to the stream's environment. -/
theorem admitted_block_at {pg : Spec.ProjGuardPolicy} {fuel : Nat} :
    ∀ {ds : List Spec.Check.Decl} {rcis : List Spec.ConstInfo} {q : Bool}
      {eqs : Spec.Equation → Prop} {eqL : List Spec.Equation},
      (∀ df ∈ eqL, eqs df) →
      Spec.TypedEnvExt false pg .standard (Spec.Env.empty, fun _ => False)
        (Spec.Check.envOf rcis q, eqs) →
      Spec.Check.checkDecls false pg .standard fuel rcis q eqL ds = true →
      ∀ D, Spec.Check.Decl.inductDecl false D ∈ ds →
      ∃ (E₀ : Spec.Env) (eqs₀ : Spec.Equation → Prop),
        Spec.TypedEnvExt false pg .standard (Spec.Env.empty, fun _ => False) (E₀, eqs₀) ∧
        (∀ ci ∈ Spec.Block.blockInfos D false, E₀.lookup ci.name = none) ∧
        ((Spec.Block.blockInfos D false).map Spec.ConstInfo.name).Nodup ∧
        Spec.Block.WF (Spec.typedJ false pg E₀ eqs₀ .safe) (Spec.Block.InEnvOf E₀ eqs₀ .safe)
          (Spec.typedJ false pg ((Spec.Block.typeInfos D false).foldl Spec.Env.extend E₀) eqs₀
            .safe) D ∧
        Spec.TypedEnvExt false pg .standard (E₀, eqs₀)
          (Spec.Check.Decl.envs ds (Spec.Check.envOf rcis q, eqs))
  | [], _, _, _, _, _, _, _, _, h => nomatch h
  | d :: ds, rcis, q, eqs, eqL, hL, hext, h, D, hd => by
    rw [Spec.Check.checkDecls, Bool.and_eq_true, Bool.and_eq_true] at h
    have hstep := Spec.Check.checkDecl_sound (arithL := []) hL (fun _ _ _ h => nomatch h) h.1.1 h.1.2
    rw [Spec.Check.Decl.env_envOf] at hstep
    have hrest := Spec.Check.checkDecls_sound (Spec.Check.Decl.eqns_sound hL d) h.2
    rw [Spec.Check.Decl.envs, Spec.Check.Decl.env_envOf]
    rcases List.mem_cons.mp hd with rfl | hd
    · have h1 := h.1.1
      simp only [Spec.Check.checkDecl, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
        Option.isNone_iff_eq_none, Bool.or_eq_true] at h1
      obtain ⟨⟨⟨-, hn⟩, hnd⟩, hb⟩ := h1
      rw [Spec.Check.extendN_eq] at hb
      have hwf := Spec.Check.checkB_wf hL hb (Spec.Block.InEnvOf (Spec.Check.envOf rcis q) eqs .safe)
      refine ⟨_, _, hext, fun ci hci => (hn ci hci).2, Spec.nodup_of_namesNodupB hnd,
        by simpa using hwf, Spec.Check.typedEnvExt_cons hstep hrest⟩
    · exact admitted_block_at (Spec.Check.Decl.eqns_sound hL d) (.step hext hstep) h.2 D hd

/-! ## An admitted block in a model of the stream -/

/-- **What a model of an admitted stream reads of an admitted block**: the block is well formed over
the environment it extends, the model is a model of that environment and of it with the block's
type formers, both closed, the block's records are found in the stream's environment, and the
block, stripped, has no `let` and no projection. -/
theorem admitted_block_model {V : Type _} [ConLeche.SetTheory V] {pg : Spec.ProjGuardPolicy}
    {fuel : Nat} {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    {M : SModel V} (hM : M.Models (admitted ds).1 (admitted ds).2 .safe)
    {D : Spec.InductDecl} (hd : Spec.Check.Decl.inductDecl false D ∈ ds) :
    ∃ (E₀ ET : Spec.Env) (eqs₀ : Spec.Equation → Prop) (inEnv : Spec.InductDecl → Prop),
      Spec.Block.WF (Spec.typedJ false pg E₀ eqs₀ .safe) inEnv
        (Spec.typedJ false pg ET eqs₀ .safe) D ∧
      M.Models E₀ eqs₀ .safe ∧ Spec.EnvClosed E₀ eqs₀ ∧ M.Models ET eqs₀ .safe ∧
      Spec.EnvClosed ET eqs₀ ∧ blockNoLetProj D.strip = true ∧
      ∀ ci ∈ Spec.Block.blockInfos D false, (admitted ds).1.lookup ci.name = some ci := by
  -- the environment the block extends, and the stream's
  obtain ⟨E₀, eqs₀, hext₀, hfresh, hnodup, hwf, hfin⟩ :=
    admitted_block_at (pg := pg) (fuel := fuel) (rcis := []) (q := false) (eqs := fun _ => False)
      (eqL := []) (fun _ h => nomatch h) (.refl _) hcheck D hd
  obtain ⟨-, -, -, -, hfound⟩ := admitted_blocks (fun _ h => nomatch h) hcheck false D hd
  have hextF : Spec.TypedEnvExt false pg .standard (Spec.Env.empty, fun _ => False)
      ((admitted ds).1, (admitted ds).2) :=
    Spec.Check.checkDecls_sound (fun _ h => nomatch h) hcheck
  have hEF : Spec.EnvClosed (admitted ds).1 (admitted ds).2 :=
    Spec.TypedEnvExt.envClosed_of_empty hextF
  have hle₀ : E₀.LE (admitted ds).1 := hfin.le
  have heqs₀ : ∀ {df}, eqs₀ df → (admitted ds).2 df := fun h => hfin.eqs_mono h
  have hE₀ : Spec.EnvClosed E₀ eqs₀ := Spec.TypedEnvExt.envClosed_of_empty hext₀
  -- the environment with the block's type formers
  have hleT : ((Spec.Block.typeInfos D false).foldl Spec.Env.extend E₀).LE (admitted ds).1 := by
    refine ⟨fun {c ci} hl => ?_, fun hq => hle₀.quotInit ?_⟩
    · rcases Spec.Env.lookup_foldl_extend hl with ⟨hm, rfl⟩ | hl
      · exact hfound ci (Spec.Block.typeInfos_sublist D false ci hm)
      · exact hle₀.lookup hl
    · rwa [Spec.Env.quotInit_foldl_extend] at hq
  -- the block, stripped, is lean4lean's
  obtain ⟨venv, he⟩ := Spec.TypedEnvExt.erasure_safe_of_empty (policy := .standard) rfl hext₀
  obtain ⟨v, hv, -⟩ := (Spec.blockWF_core_iff (isUnsafe := false) he
    (fun ci hci => hfresh ci (Spec.Block.typeInfos_sublist D false ci hci))
    (Spec.Block.typeInfos_nodup hnodup)).mp hwf
  exact ⟨E₀, _, eqs₀, _, hwf, hM.mono hle₀ heqs₀, hE₀, hM.mono hleT heqs₀,
    Spec.EnvClosed.foldl_extend hE₀
      (fun ci hci => hEF.type_closed (hfound ci (Spec.Block.typeInfos_sublist D false ci hci)))
      (fun ci hci => Spec.Block.blockInfos_noDelta D false ci
        (Spec.Block.typeInfos_sublist D false ci hci)),
    by rw [hv]; exact blockNoLetProj_ofV v, hfound⟩

/-! ## The point of a structure is constructed, in every model -/

section Point

open ConLeche.SetTheory ConLeche.SetModel
open ConLeche.SetTheory.Tower (TeleS FitsS)

universe u

variable {V : Type u} [ConLeche.SetTheory V]

/-- **In every model of an admitted environment, the point of a structure-like family is
constructed**: where the point is a member of the family at parameters, it is the constructor
applied to the parameters and to fields fitting the constructor's declared telescope. The block
of the family, stripped, is lean4lean's (`blockWF_core_iff`), it has its interface in the model
(`specBlockInModel_of_wf`, the block's well-formedness read in the model at the environment it
extends), so the point is constructed along the block's telescope (`constructed_of_specBlock`),
which is a fit of the constructor's declared telescope (`ctor_fit_declared`). -/
theorem pointConstructedAt_of_admitted {pg : Spec.ProjGuardPolicy} {fuel : Nat}
    {ds : List Spec.Check.Decl}
    (hcheck : Spec.Check.checkDecls false pg .standard fuel [] false [] ds = true)
    {M : SModel V} (hM : M.Models (admitted ds).1 (admitted ds).2 .safe) :
    PointConstructedAt M (admitted ds).1 false := by
  intro tn ctorNm indU nP nI nN ctorU nF allNms isRec isRefl uInd uCtor T Δ B h1 h2 hΔ hix _
    ls hls us ps is hps his hx
  have hnI : nI = 0 := by simpa using hix
  subst hnI
  obtain rfl : is = [] := List.eq_nil_of_length_eq_zero his
  have hns : (ls.map (VLevel.eval us)).length = ctorU := by rw [List.length_map]; exact hls
  generalize ls.map (VLevel.eval us) = ns at hns hx ⊢
  obtain ⟨D, j, t, c, hd, hj, ht, hc, rfl, rfl, -, -, rfl, rfl, rfl, hti, rfl, hct, hps', -, -⟩ :=
    admitted_struct hcheck h1 h2
  -- the constructor's declared telescope
  have hlenΔ : Δ.length = (c.params ++ c.fields.map (·.dom)).length := by simp [hΔ, hps']
  obtain ⟨rfl, -⟩ := forallTel_inj_of_length hlenΔ (hct.symm.trans rfl)
  -- the block's well-formedness, read in the model
  obtain ⟨E₀, ET, eqs₀, inEnv, hwf, hM₀, hE₀, hMT₀, hET₀, hP, hfound⟩ :=
    admitted_block_model hcheck hM hd
  -- the stripped block in the model
  have hwfS := Spec.Block.WF.strip_iff.mpr hwf
  have hrecS : ∀ ci ∈ Spec.Block.blockInfos D.strip false,
      (admitted ds).1.lookup ci.name = some ci := by
    rw [Spec.Block.blockInfos_strip D false]; exact hfound
  have hnsS : ns.length = D.strip.uvars := by simpa using hns
  have hB := specBlockInModel_of_wf hwfS hM₀ hE₀ hMT₀ hET₀ hM hrecS hnsS
  -- the family's type former and constructor in the stripped block
  have htm : t ∈ D.types.take D.norig :=
    List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj]; exact ht)
  have htc : t.container = none := container_of_declared htm
  have hts : t.strip = t := by unfold Spec.InductiveType.strip; rw [htc]
  have htS : D.strip.types[j]? = some t := by
    rw [Spec.InductDecl.types_strip, List.getElem?_map, ht, Option.map_some, hts]
  have hcontS : D.strip.containerOf j = none := by
    simp [Spec.InductDecl.containerOf, htS, htc]
  have hjS : j < D.strip.norig := by rw [Spec.InductDecl.norig_strip]; exact hj
  have hpsS : ps.length = D.strip.nparams := by simpa [Spec.InductDecl.nparams] using hps
  -- the parameters fit the block's telescope: the family there holds the point, so is no point
  have hne : appList (M.const t.name ns) (ps ++ []) ≠ pt := fun h => not_mem_self _ (h ▸ hx)
  obtain ⟨hpsF, -⟩ := params_fit_of_mem hwfS hM₀ hE₀ hM hrecS hjS htS hnsS hpsS
    (by simp [hti]) hne hx
  -- the point is constructed along the block's telescope
  have hjN : j < D.strip.ntypes := by
    rw [Spec.InductDecl.ntypes_strip]; exact Nat.lt_of_lt_of_le hj (norig_le D)
  have hidx : D.strip.indicesOf j = [] := by simp [Spec.InductDecl.indicesOf, htS, hti]
  have hxT : (pt : V) ∈ˢ M.evalS ns (([] : List V).reverse ++ ps.reverse)
      (D.strip.typeApp j ([] : List V).length (Spec.Expr.bvarsFrom 0 ([] : List V).length)) := by
    rw [evalS_typeApp_declared M hcontS hnsS hpsS [] (Spec.Expr.bvarsFrom 0 ([] : List V).length)]
    have hname : D.strip.typeName j = t.name := by
      simp [Spec.InductDecl.typeName, htS]
    simpa [hname, Spec.Expr.bvarsFrom] using hx
  obtain ⟨c', fs, hdc', hfs, -, hpt⟩ := constructed_of_specBlock hP hB hnsS hjN hpsF
    (by rw [hidx]; trivial) hxT
  -- it is the family's constructor
  obtain ⟨t', ht', hc'⟩ := D.mem_ctors_strip.mp hdc'
  rw [ht] at ht'
  cases ht'
  rw [hts, hc] at hc'
  obtain rfl : c' = c := List.mem_singleton.mp hc'
  refine ⟨fs, ctor_fit_declared hwfS hM₀ hE₀ hMT₀ hET₀ hdc' hcontS hpsF hfs, ?_⟩
  rw [hpt, evalS_ctorApp_declared M hcontS hnsS hpsS (by rw [FitsS.length hfs]; simp)]

end Point

end Mettapedia.Languages.Lean.ConLecheModel.Upstream
