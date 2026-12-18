module

public import Mettapedia.Languages.Lean.ConLecheModel.Telescopes
public import Lean4Lean.Theory.Typing.InductiveLemmas

/-!
# Every value of an inductive type former is constructed, in every set model of its block

Read in a set model, a block's recursor at the motives "is a constructed value", into `Prop`,
takes every value of a type former, at parameters and indices fitting their telescopes, to a
proof that it is one of the type former's constructors applied to fields, with the constructor's
result indices (`constructed_of_mem`). Every minor premise is the proof `pt`: a constructor's
typing, read in the model, says that its result is a constructed value (`ctor_fits`), and the
inductive hypotheses of recursive fields are not needed (`pt_mem_minorType`). The recursor is
taken with its motives in `Prop` (`recLevels`), whether or not the block eliminates into every
universe. Nothing is assumed of the type former: it may have indices, siblings in a mutual block,
recursive constructors, or be an auxiliary type former of a nested block.

A structure-like type former's values are its constructor applied (`built_of_mem`), the step
towards its η rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open Lean4Lean
open ConLeche ConLeche.SetTheory ConLeche.SetModel
open ConLeche.SetTheory.Tower (TeleS FitsS)

universe u

variable {V : Type u} [SetTheory V]

/-- A model of an environment is a model of every environment below it. -/
theorem VModel.Models.mono {M : VModel V} {env env' : VEnv} (hle : env ≤ env')
    (hm : M.Models env') : M.Models env :=
  ⟨fun h => hm.const_mem (hle.constants h), fun h => hm.defeq_eq (hle.defeqs h)⟩

/-! ## Variables and spines -/

section Spines

variable (M : VModel V) (ns : List Nat)

/-- The variables `k + n - 1, …, k` denote the `n` values bound past the first `k`. -/
theorem eval_bvarsFrom_shift (δ ρ : List V) : ∀ n : Nat,
    (VExpr.bvarsFrom δ.length n).map (M.eval ns (δ ++ ρ)) =
      (VExpr.bvarsFrom 0 n).map (M.eval ns ρ)
  | 0 => rfl
  | n + 1 => by
    simp only [VExpr.bvarsFrom_succ, List.map_cons, Nat.zero_add]
    rw [eval_bvarsFrom_shift δ ρ n]
    congr 1
    simp only [VModel.eval, List.getD]
    rw [List.getElem?_append_right (by omega)]
    simp

/-- The variables `n - 1, …, 0` denote the `n` values bound last, outermost first. -/
theorem eval_bvarsFrom_self : ∀ (xs ρ : List V),
    (VExpr.bvarsFrom 0 xs.length).map (M.eval ns (xs.reverse ++ ρ)) = xs
  | [], _ => rfl
  | x :: xs, ρ => by
    simp only [List.length_cons, VExpr.bvarsFrom_succ, List.map_cons, Nat.zero_add,
      List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [eval_bvarsFrom_self xs (x :: ρ)]
    congr 1
    simp only [VModel.eval, List.getD]
    rw [List.getElem?_append_right (by simp)]
    simp

end Spines

/-! ## The block's terms read in a model -/

section BlockTerms

variable (M : VModel V) (ns : List Nat) (decl : VInductDecl)

/-- **A type former applied to the parameters and indices** reads as its value applied to the
parameters' and the indices' values, whatever binders lie between. -/
theorem eval_typeApp (j : Nat) (δ δ' ρ : List V) (is is' : List VExpr)
    (his : is.map (M.eval ns (δ ++ ρ)) = is'.map (M.eval ns (δ' ++ ρ))) :
    M.eval ns (δ ++ ρ) (decl.typeApp j δ.length is) =
      M.eval ns (δ' ++ ρ) (decl.typeApp j δ'.length is') := by
  unfold VInductDecl.typeApp
  split
  · rename_i C _
    rw [eval_appN, eval_appN, List.map_append, List.map_append, his, List.map_map, List.map_map]
    have hargs : C.args.map (M.eval ns (δ ++ ρ) ∘ fun x => x.liftN δ.length) =
        C.args.map (M.eval ns (δ' ++ ρ) ∘ fun x => x.liftN δ'.length) := by
      apply List.map_congr_left
      intro a _
      have h1 := VModel.eval_liftN M ns δ ρ a []
      have h2 := VModel.eval_liftN M ns δ' ρ a []
      simp only [List.nil_append, List.length_nil] at h1 h2
      simp only [Function.comp_def, h1, h2]
    rw [hargs]
    rfl
  · rw [eval_appN, eval_appN, List.map_append, List.map_append, his,
      eval_bvarsFrom_shift, eval_bvarsFrom_shift]
    rfl

/-- **A constructor applied to the parameters and fields** reads as its value applied to the
parameters' and the fields' values, whatever binders lie between. -/
theorem eval_ctorApp (d : Nat) (c : VConstructor) (δ δ' ρ : List V) (fs fs' : List VExpr)
    (hfs : fs.map (M.eval ns (δ ++ ρ)) = fs'.map (M.eval ns (δ' ++ ρ))) :
    M.eval ns (δ ++ ρ) (decl.ctorApp d c δ.length fs) =
      M.eval ns (δ' ++ ρ) (decl.ctorApp d c δ'.length fs') := by
  unfold VInductDecl.ctorApp
  split
  · rename_i C _
    rw [eval_appN, eval_appN, List.map_append, List.map_append, hfs, List.map_map, List.map_map]
    have hargs : C.args.map (M.eval ns (δ ++ ρ) ∘ fun x => x.liftN δ.length) =
        C.args.map (M.eval ns (δ' ++ ρ) ∘ fun x => x.liftN δ'.length) := by
      apply List.map_congr_left
      intro a _
      have h1 := VModel.eval_liftN M ns δ ρ a []
      have h2 := VModel.eval_liftN M ns δ' ρ a []
      simp only [List.nil_append, List.length_nil] at h1 h2
      simp only [Function.comp_def, h1, h2]
    rw [hargs]
    rfl
  · rw [eval_appN, eval_appN, List.map_append, List.map_append, hfs,
      eval_bvarsFrom_shift, eval_bvarsFrom_shift]
    rfl

/-- The universe arguments of the block's constants inside a recursor read, at the recursor's
level values `l :: ns`, as `ns`. -/
theorem blockLevels_eval (hlarge : decl.largeElim = true) (l : Nat) (hns : ns.length = decl.uvars) :
    decl.blockLevels.map (VLevel.eval (l :: ns)) = ns := by
  apply List.ext_getElem
  · simp [VInductDecl.blockLevels, hlarge, hns]
  · intro i h1 h2
    simp [VInductDecl.blockLevels, hlarge, VLevel.eval, List.getD, h2]

/-- **A term of the block read in the recursors' universe context**, at `l :: ns`, reads as the
term at `ns`. -/
theorem eval_toRec (hlarge : decl.largeElim = true) (l : Nat) (hns : ns.length = decl.uvars)
    (ρ : List V) (e : VExpr) : M.eval (l :: ns) ρ (decl.toRec e) = M.eval ns ρ e := by
  rw [VInductDecl.toRec, VModel.eval_instL, blockLevels_eval ns decl hlarge l hns]

theorem fitsS_toRec (hlarge : decl.largeElim = true) (l : Nat) (hns : ns.length = decl.uvars)
    (Δ : List VExpr) (ρ as : List V) :
    FitsS (tele M (l :: ns) (Δ.map decl.toRec) ρ) as ↔ FitsS (tele M ns Δ ρ) as := by
  have := fitsS_instL M (l :: ns) decl.blockLevels Δ ρ as
  rw [blockLevels_eval ns decl hlarge l hns] at this
  exact this

end BlockTerms

/-! ## The block's environments are ordered -/

section Ordered

open VEnv VInductDecl

/-- **The type formers of a well-formed block are well formed** in its environment. -/
theorem wf_typeConstants {env : VEnv} {decl : VInductDecl} (hdecl : decl.WF env) :
    ∀ c ∈ decl.typeConstants, c.2.WF env := by
  intro c hc
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
  have htm : t ∈ decl.types := List.mem_of_mem_take ht
  obtain ⟨_, _, _, hk⟩ := hdecl.2.2.2.1 t htm
  rw [container_of_take ht] at hk
  obtain ⟨v, hty⟩ := hk
  exact ⟨v, hty.hasType.1⟩

/-- **The constructors of a well-formed block are well formed** with its type formers declared. -/
theorem wf_ctorConstants {env envT : VEnv} {decl : VInductDecl} (hdecl : decl.WF env)
    (hT : env.addConstList decl.typeConstants = some envT) :
    ∀ c ∈ decl.ctorConstants, c.2.WF envT := by
  intro c hc
  obtain ⟨⟨d, ctor⟩, hm, rfl⟩ := List.mem_map.1 hc
  obtain ⟨hdc, hlt⟩ := List.mem_filter.1 hm
  obtain ⟨-, -, -, hk⟩ := hdecl.2.2.2.2 envT hT (d, ctor) hdc
  have hcont : decl.containerOf d = none := by
    have hd : d < decl.ntypes := by
      simp only [ctors, List.mem_flatMap, List.mem_map] at hdc
      obtain ⟨⟨t, d'⟩, hm', c', _, he⟩ := hdc
      cases he; simpa [ntypes] using (List.mem_zipIdx hm').2.1
    have hlt' : d < decl.norig := by simpa using hlt
    have hd2 : d < decl.types.length := hd
    unfold containerOf
    rw [List.getElem?_eq_getElem hd]
    have hmem : decl.types[d] ∈ decl.types.take decl.norig := by
      have hlt2 : d < (decl.types.take decl.norig).length := by simp [List.length_take]; omega
      have := List.getElem_mem hlt2
      rwa [List.getElem_take] at this
    exact container_of_take hmem
  dsimp only at hk
  rw [hcont] at hk
  exact hk.2

/-- **The recursors of a well-formed block are well formed** with its type formers and
constructors declared. -/
theorem wf_recConstants {env envT envC : VEnv} {decl : VInductDecl} (hdecl : decl.WF env)
    (hT : env.addConstList decl.typeConstants = some envT) (henvT : envT.Ordered)
    (hC : envT.addConstList decl.ctorConstants = some envC) (henvC : envC.Ordered) :
    ∀ c ∈ decl.recConstants, c.2.WF envC := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  have hd' : d < decl.types.length := by simpa [ntypes] using List.mem_range.1 hd
  exact recType_isType hT henvT hC henvC hdecl (List.getElem?_eq_getElem hd')

/-- **The computation rules of a well-formed block are well formed** with its records declared. -/
theorem wf_iotaRules {env envT envC envR : VEnv} {decl : VInductDecl} (hdecl : decl.WF env)
    (hT : env.addConstList decl.typeConstants = some envT) (henvT : envT.Ordered)
    (hC : envT.addConstList decl.ctorConstants = some envC) (henvC : envC.Ordered)
    (hR : envC.addConstList decl.recConstants = some envR) (henvR : envR.Ordered) :
    ∀ df ∈ decl.iotaRules, df.WF envR := by
  intro df hdf
  obtain ⟨m, hm, rfl⟩ := List.mem_mapIdx.1 hdf
  exact iotaRule_WF hT henvT hC henvC hR henvR hdecl (List.getElem?_eq_getElem hm)

/-- **The stages of a well-formed block are ordered**: with its type formers, constructors,
recursors and computation rules declared. -/
theorem stages_ordered {env envT envC envR : VEnv} {decl : VInductDecl} (henv : env.Ordered)
    (hdecl : decl.WF env) (hT : env.addConstList decl.typeConstants = some envT)
    (hC : envT.addConstList decl.ctorConstants = some envC)
    (hR : envC.addConstList decl.recConstants = some envR) :
    envT.Ordered ∧ envC.Ordered ∧ envR.Ordered ∧
      (decl.iotaRules.foldl VEnv.addDefEq envR).Ordered := by
  have henvT : envT.Ordered := addConstList_ordered henv (wf_typeConstants hdecl) hT
  have henvC : envC.Ordered := addConstList_ordered henvT (wf_ctorConstants hdecl hT) hC
  have henvR : envR.Ordered :=
    addConstList_ordered henvC (wf_recConstants hdecl hT henvT hC henvC) hR
  exact ⟨henvT, henvC, henvR,
    foldl_addDefEq_ordered henvR (wf_iotaRules hdecl hT henvT hC henvC hR henvR)⟩

end Ordered

/-! ## The constructors' typing, read in a model -/

section Ctors

open VEnv VInductDecl

variable {M : VModel V} {ns : List Nat} {env envT envC envR : VEnv} {decl : VInductDecl}

/-- The environment of a block with its computation rules declared. -/
abbrev iotaEnv (decl : VInductDecl) (envR : VEnv) : VEnv := decl.iotaRules.foldl VEnv.addDefEq envR

theorem iotaEnv_le_of_stages (hT : env.addConstList decl.typeConstants = some envT)
    (hC : envT.addConstList decl.ctorConstants = some envC)
    (hR : envC.addConstList decl.recConstants = some envR) :
    env ≤ envT ∧ envT ≤ iotaEnv decl envR ∧ envC ≤ iotaEnv decl envR ∧ envR ≤ iotaEnv decl envR :=
  ⟨addConstList_le hT,
    ((addConstList_le hC).trans (addConstList_le hR)).trans foldl_addDefEq_le,
    (addConstList_le hR).trans foldl_addDefEq_le, foldl_addDefEq_le⟩

/-- **Parameters fitting the block's telescope** satisfy its context, a context of types. -/
theorem params_sat (hdecl : decl.WF env)
    (hT : env.addConstList decl.typeConstants = some envT)
    (hC : envT.addConstList decl.ctorConstants = some envC)
    (hR : envC.addConstList decl.recConstants = some envR)
    {ps : List V} (hps : FitsS (tele M ns decl.params []) ps) :
    OnCtx decl.params.reverse ((iotaEnv decl envR).IsType decl.uvars) ∧
      M.CtxSat ns decl.params.reverse ps.reverse := by
  obtain ⟨hleT, hleTI, -, -⟩ := iotaEnv_le_of_stages hT hC hR
  have hP := (hdecl.2.2.1).mono (hleT.trans hleTI)
  refine ⟨by simpa using TelWF.onCtx hP trivial, ?_⟩
  simpa using ctxSat_of_fitsS M ns VModel.CtxSat.nil hps

/-- **A constructor's typing, read in a model of its block**: at parameters and fields fitting
their telescopes, the indices of its result fit its type former's index telescope, and the
constructor applied to them is a member of the type former applied to its result. -/
theorem ctor_fits (henv : env.Ordered) (hdecl : decl.WF env)
    (hT : env.addConstList decl.typeConstants = some envT)
    (hC : envT.addConstList decl.ctorConstants = some envC)
    (hR : envC.addConstList decl.recConstants = some envR)
    (hm : M.Models (iotaEnv decl envR)) {j : Nat} {c' : VConstructor} (hdc : (j, c') ∈ decl.ctors)
    {ps fs : List V} (hps : FitsS (tele M ns decl.params []) ps)
    (hfs : FitsS (tele M ns (c'.fields.map (·.type)) ps.reverse) fs) :
    FitsS (tele M ns (decl.indicesOf j) ps.reverse)
        (c'.ret.map (M.eval ns (fs.reverse ++ ps.reverse))) ∧
      M.eval ns (fs.reverse ++ ps.reverse)
          (decl.ctorApp j c' c'.fields.length (VExpr.bvarsFrom 0 c'.fields.length)) ∈ˢ
        M.eval ns (fs.reverse ++ ps.reverse) (decl.typeApp j c'.fields.length c'.ret) := by
  obtain ⟨henvT, henvC, -, henvI⟩ := stages_ordered henv hdecl hT hC hR
  obtain ⟨-, hleTI, hleCI, -⟩ := iotaEnv_le_of_stages hT hC hR
  obtain ⟨hΓP, hsP⟩ := params_sat hdecl hT hC hR hps
  obtain ⟨hfwf, hret, -, -⟩ := hdecl.2.2.2.2 envT hT (j, c') hdc
  have hF := (TelWF.ofFields hfwf).mono hleTI
  have hΓF := TelWF.onCtx hF hΓP
  have hsF := ctxSat_of_fitsS M ns hsP hfs
  have hlen : fs.reverse.length = c'.fields.length := by
    simpa using fitsS_tele_length M ns hfs
  refine ⟨?_, ?_⟩
  · have h := ArgsWF.fitsS henvI hm hΓF hsF (hret.mono hleTI)
    rw [← hlen] at h
    exact (fitsS_liftTel M ns fs.reverse (decl.indicesOf j) 0 [] ps.reverse _ rfl).mp h
  · exact (VModel.IsDefEq.sound_of_ordered henvI hm hΓF
      ((ctorApp_hasType hT hC henvC hdecl hdc).mono hleCI) hsF).2

end Ctors

/-! ## The recursors' level values, with the motives in `Prop` -/

section RecLevels

variable (M : VModel V) (ns : List Nat) (decl : VInductDecl)

/-- **The level values of a recursor with its motives in `Prop`**: the motives' universe `0`
first when the recursors eliminate into every universe, then the block's level values. -/
def recLevels (decl : VInductDecl) (ns : List Nat) : List Nat :=
  if decl.largeElim then 0 :: ns else ns

theorem recLevels_length (hns : ns.length = decl.uvars) :
    (recLevels decl ns).length = decl.recUvars := by
  unfold recLevels VInductDecl.recUvars
  split <;> simp [hns]

/-- The universe arguments of the block's constants inside a recursor read, at the recursor's
level values with the motives in `Prop`, as `ns`. -/
theorem blockLevels_eval_recLevels (hns : ns.length = decl.uvars) :
    decl.blockLevels.map (VLevel.eval (recLevels decl ns)) = ns := by
  unfold recLevels
  split
  · rename_i hlarge
    exact blockLevels_eval ns decl hlarge 0 hns
  · rename_i hlarge
    apply List.ext_getElem
    · simp [VInductDecl.blockLevels, hlarge, hns, VLevel.params]
    · intro i h1 h2
      simp [VInductDecl.blockLevels, hlarge, VLevel.params, VLevel.eval, List.getD, h2]

theorem eval_toRec_recLevels (hns : ns.length = decl.uvars) (ρ : List V) (e : VExpr) :
    M.eval (recLevels decl ns) ρ (decl.toRec e) = M.eval ns ρ e := by
  rw [VInductDecl.toRec, VModel.eval_instL, blockLevels_eval_recLevels ns decl hns]

theorem fitsS_toRec_recLevels (hns : ns.length = decl.uvars) (Δ : List VExpr) (ρ as : List V) :
    FitsS (tele M (recLevels decl ns) (Δ.map decl.toRec) ρ) as ↔ FitsS (tele M ns Δ ρ) as := by
  have := fitsS_instL M (recLevels decl ns) decl.blockLevels Δ ρ as
  rw [blockLevels_eval_recLevels ns decl hns] at this
  exact this

/-- The motives' sort, at the recursor's level values with the motives in `Prop`, is `Prop`. -/
theorem eval_elimSort (ρ : List V) :
    M.eval (recLevels decl ns) ρ decl.elimSort = univ 0 := by
  unfold recLevels VInductDecl.elimSort
  split <;> rfl

end RecLevels

/-! ## The semantic interface of a block in a model -/

section Interface

open VEnv VInductDecl

variable {M : VModel V} {ns : List Nat}

/-- **A block read in a model**, at the universe values `ns`: what the argument that every value
of a type former is a constructed value needs, and nothing about any syntax of typing.

* `rec_mem`: the recursor of each type former is a member of what its type denotes, at the
  recursor's level values with the motives in `Prop` (`recLevels`): the recursor's clause of a
  model, as con-leche's `ModelOf` states it and lean4lean's `VModel.Models` gives it.
* `ctor_fits`: at parameters and fields that fit their telescopes, each constructor's result
  indices fit its type former's index telescope, and the constructor applied to the parameters
  and the fields is a member of its type former applied to them: the reading of the
  constructor's typing, as a model gives it. -/
structure BlockInModel (M : VModel V) (ns : List Nat) (decl : VInductDecl) : Prop where
  rec_mem : ∀ d < decl.ntypes,
    M.const (decl.recNameOf d) (recLevels decl ns) ∈ˢ M.eval (recLevels decl ns) [] (decl.recType d)
  ctor_fits : ∀ {j : Nat} {c' : VConstructor}, (j, c') ∈ decl.ctors →
    ∀ {ps fs : List V}, FitsS (tele M ns decl.params []) ps →
      FitsS (tele M ns (c'.fields.map (·.type)) ps.reverse) fs →
      FitsS (tele M ns (decl.indicesOf j) ps.reverse)
          (c'.ret.map (M.eval ns (fs.reverse ++ ps.reverse))) ∧
        M.eval ns (fs.reverse ++ ps.reverse)
            (decl.ctorApp j c' c'.fields.length (VExpr.bvarsFrom 0 c'.fields.length)) ∈ˢ
          M.eval ns (fs.reverse ++ ps.reverse) (decl.typeApp j c'.fields.length c'.ret)

/-- **A lean4lean block in a model of its environment** gives the interface: the recursors'
clauses are the model's memberships, and the constructors' readings come from their typing
(`ctor_fits`). -/
theorem BlockInModel.of_models {env envT envC envR : VEnv} {decl : VInductDecl}
    (henv : env.Ordered) (hdecl : decl.WF env)
    (hT : env.addConstList decl.typeConstants = some envT)
    (hC : envT.addConstList decl.ctorConstants = some envC)
    (hR : envC.addConstList decl.recConstants = some envR)
    (hm : M.Models (iotaEnv decl envR)) (hns : ns.length = decl.uvars) :
    BlockInModel M ns decl where
  rec_mem d hd := by
    have hrecC : (iotaEnv decl envR).constants (decl.recNameOf d) =
        some ⟨decl.recUvars, decl.recType d⟩ :=
      foldl_addDefEq_le.constants
        (addConstList_mem hR _ (List.mem_map.2 ⟨d, List.mem_range.2 hd, rfl⟩))
    exact hm.const_mem hrecC (recLevels decl ns) (recLevels_length ns decl hns)
  ctor_fits hdc _ _ hps hfs := ConLecheModel.ctor_fits henv hdecl hT hC hR hm hdc hps hfs

end Interface

/-! ## Motives into `Prop` -/

section Motives

open VEnv VInductDecl

variable {M : VModel V} {ns : List Nat} {decl : VInductDecl}

/-- The binders of the `j`-th motive: its type former's indices, then a value of it. -/
def motiveBinders (decl : VInductDecl) (j : Nat) : List VExpr :=
  (decl.indicesOf j).map decl.toRec ++
    [decl.toRec (decl.typeApp j (decl.indicesOf j).length
      (VExpr.bvarsFrom 0 (decl.indicesOf j).length))]

theorem motiveType_eq (j : Nat) :
    decl.motiveType j = VExpr.forallTel (motiveBinders decl j) decl.elimSort := by
  simp [motiveType, motiveBinders, VExpr.forallTel_append]

/-- **The motive "`Q` holds"**, into `Prop`, over the binders of the `j`-th motive. -/
noncomputable def propMotive (M : VModel V) (ns : List Nat) (decl : VInductDecl) (ρ : List V)
    (j : Nat) (Q : List V → Prop) : V :=
  lamTele (tele M ns (motiveBinders decl j) ρ) fun as => truthVal (Q as)

theorem propMotive_mem (ρ : List V) (j : Nat) (Q : List V → Prop) :
    propMotive M (recLevels decl ns) decl ρ j Q ∈ˢ
      M.eval (recLevels decl ns) ρ (decl.motiveType j) := by
  rw [motiveType_eq, eval_forallTel]
  refine lamTele_mem _ (fun as _ => ?_) (fun as _ => ?_)
  · rw [eval_elimSort]; exact truthVal_mem_univ_all _ _
  · rw [eval_elimSort]; exact IsTy_of_mem_univ (univ_mem_univ _)

theorem appList_propMotive {ρ : List V} {j : Nat} {Q : List V → Prop} {as : List V}
    (h : FitsS (tele M ns (motiveBinders decl j) ρ) as) :
    appList (propMotive M ns decl ρ j Q) as = truthVal (Q as) :=
  appList_lamTele _ h

/-- The type of a minor premise: over its fields and the inductive hypotheses of its recursive
fields, the motive at the constructor's result. -/
theorem minorType_eq_forallTel (j : Nat) (c' : VConstructor) :
    decl.minorType j c' = VExpr.forallTel (decl.minorBinders c')
      (.app (VExpr.appN
          (.bvar ((recFields c'.fields).length + c'.fields.length + (decl.ntypes - 1 - j)))
          (c'.ret.map fun e => ((decl.toRec e).liftN decl.ntypes c'.fields.length).liftN
            (recFields c'.fields).length))
        (decl.toRec (decl.ctorApp j c'
          ((recFields c'.fields).length + c'.fields.length + decl.ntypes)
          (VExpr.bvarsFrom (recFields c'.fields).length c'.fields.length)))) := by
  simp only [minorType, minorBinders, VExpr.forallTel_append, List.map_map, Function.comp_def]

end Motives

/-! ## Every minor premise holds at motives into `Prop` -/

section Minors

open VEnv VInductDecl

variable {M : VModel V} {ns : List Nat} {env envT envC envR : VEnv} {decl : VInductDecl}

/-- **The proof `pt` is a minor premise** of every constructor, at the motives "`Q j` holds",
when `Q` holds of every constructed value: the result's indices and the constructor applied to
the fields. The inductive hypotheses of recursive fields are not needed. -/
theorem pt_mem_minorType (hB : BlockInModel M ns decl) (hns : ns.length = decl.uvars) {j : Nat}
    {c' : VConstructor} (hdc : (j, c') ∈ decl.ctors) (hj : j < decl.ntypes)
    {ps : List V} (hps : FitsS (tele M ns decl.params []) ps) (Q : Nat → List V → Prop)
    (hQ : ∀ fs, FitsS (tele M ns (c'.fields.map (·.type)) ps.reverse) fs →
      Q j (c'.ret.map (M.eval ns (fs.reverse ++ ps.reverse)) ++
        [M.eval ns (fs.reverse ++ ps.reverse)
          (decl.ctorApp j c' c'.fields.length (VExpr.bvarsFrom 0 c'.fields.length))])) :
    (pt : V) ∈ˢ M.eval (recLevels decl ns)
      (((List.range decl.ntypes).map fun i =>
          propMotive M (recLevels decl ns) decl ps.reverse i (Q i)).reverse ++ ps.reverse)
      (decl.minorType j c') := by
  obtain ⟨ms, hms⟩ : ∃ ms : List V, ms = (List.range decl.ntypes).map fun i =>
      propMotive M (recLevels decl ns) decl ps.reverse i (Q i) := ⟨_, rfl⟩
  rw [← hms]
  have hmsl : ms.reverse.length = decl.ntypes := by simp [hms]
  -- the fields' telescope, past the motives, is the constructor's
  have hfit : ∀ fs, FitsS (tele M (recLevels decl ns)
      (VExpr.liftTel decl.ntypes 0 (c'.fields.map fun f => decl.toRec f.type))
      (ms.reverse ++ ps.reverse)) fs ↔
      FitsS (tele M ns (c'.fields.map (·.type)) ps.reverse) fs := by
    intro fs
    rw [← hmsl]
    have h1 := fitsS_liftTel M (recLevels decl ns) ms.reverse
      (c'.fields.map fun f => decl.toRec f.type) 0 [] ps.reverse fs rfl
    simp only [List.nil_append] at h1
    rw [h1, show (c'.fields.map fun f => decl.toRec f.type) =
      (c'.fields.map (·.type)).map decl.toRec by simp [Function.comp_def]]
    exact fitsS_toRec_recLevels M ns decl hns (c'.fields.map (·.type)) ps.reverse fs
  -- a fit of the minor premise's binders is fields, then inductive hypotheses
  have hsplit : ∀ as, FitsS (tele M (recLevels decl ns) (decl.minorBinders c')
      (ms.reverse ++ ps.reverse)) as → ∃ fs hs, as = fs ++ hs ∧
      FitsS (tele M ns (c'.fields.map (·.type)) ps.reverse) fs ∧
      hs.length = (recFields c'.fields).length := by
    intro as has
    have hlen := fitsS_tele_length M (recLevels decl ns) has
    simp only [minorBinders, List.length_append, VExpr.length_liftTel, VExpr.length_indepTel,
      List.length_map] at hlen
    have hl1 : (as.take c'.fields.length).length =
        (VExpr.liftTel decl.ntypes 0 (c'.fields.map fun f => decl.toRec f.type)).length := by
      simp only [List.length_take, VExpr.length_liftTel, List.length_map]
      omega
    unfold minorBinders at has
    rw [← List.take_append_drop c'.fields.length as] at has
    obtain ⟨h1, h2⟩ := fitsS_append_left M (recLevels decl ns) _ hl1 has
    refine ⟨_, _, (List.take_append_drop _ _).symm, (hfit _).mp h1, ?_⟩
    have := fitsS_tele_length M (recLevels decl ns) h2
    simpa using this
  -- the body, at fitting fields and any inductive hypotheses, is the truth value of `Q j` at
  -- the constructed value
  have hbody : ∀ fs hs : List V, FitsS (tele M ns (c'.fields.map (·.type)) ps.reverse) fs →
      hs.length = (recFields c'.fields).length →
      M.eval (recLevels decl ns) (hs.reverse ++ (fs.reverse ++ (ms.reverse ++ ps.reverse)))
        (.app (VExpr.appN
            (.bvar ((recFields c'.fields).length + c'.fields.length + (decl.ntypes - 1 - j)))
            (c'.ret.map fun e => ((decl.toRec e).liftN decl.ntypes c'.fields.length).liftN
              (recFields c'.fields).length))
          (decl.toRec (decl.ctorApp j c'
            ((recFields c'.fields).length + c'.fields.length + decl.ntypes)
            (VExpr.bvarsFrom (recFields c'.fields).length c'.fields.length)))) =
        truthVal (Q j (c'.ret.map (M.eval ns (fs.reverse ++ ps.reverse)) ++
          [M.eval ns (fs.reverse ++ ps.reverse)
            (decl.ctorApp j c' c'.fields.length (VExpr.bvarsFrom 0 c'.fields.length))])) := by
    intro fs hs hfs hhs
    have hfl : fs.reverse.length = c'.fields.length := by
      simpa using fitsS_tele_length M ns hfs
    have hhl : hs.reverse.length = (recFields c'.fields).length := by simpa using hhs
    obtain ⟨hidx, hctor⟩ := hB.ctor_fits hdc hps hfs
    -- the motive variable
    have hvar : M.eval (recLevels decl ns)
        (hs.reverse ++ (fs.reverse ++ (ms.reverse ++ ps.reverse)))
        (.bvar ((recFields c'.fields).length + c'.fields.length + (decl.ntypes - 1 - j))) =
        propMotive M (recLevels decl ns) decl ps.reverse j (Q j) := by
      have hmsl' : ms.length = decl.ntypes := by simp [hms]
      have hi : decl.ntypes - 1 - (decl.ntypes - 1 - j) = j := by omega
      have hget : (hs.reverse ++ (fs.reverse ++ (ms.reverse ++ ps.reverse)))[
          (recFields c'.fields).length + c'.fields.length + (decl.ntypes - 1 - j)]? =
          some (propMotive M (recLevels decl ns) decl ps.reverse j (Q j)) := by
        rw [show (recFields c'.fields).length + c'.fields.length + (decl.ntypes - 1 - j) =
            hs.reverse.length + (fs.reverse.length + (decl.ntypes - 1 - j)) by omega,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_left (by omega), List.getElem?_reverse (by omega), hmsl', hi, hms,
          List.getElem?_map, List.getElem?_range hj]
        rfl
      simp only [VModel.eval, List.getD, hget, Option.getD_some]
    -- the indices of the result
    have hrets : (c'.ret.map fun e => ((decl.toRec e).liftN decl.ntypes c'.fields.length).liftN
          (recFields c'.fields).length).map
        (M.eval (recLevels decl ns) (hs.reverse ++ (fs.reverse ++ (ms.reverse ++ ps.reverse)))) =
        c'.ret.map (M.eval ns (fs.reverse ++ ps.reverse)) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro e _
      simp only [Function.comp_def]
      have h1 := VModel.eval_liftN M (recLevels decl ns) hs.reverse
        (fs.reverse ++ (ms.reverse ++ ps.reverse))
        ((decl.toRec e).liftN decl.ntypes c'.fields.length) []
      simp only [List.nil_append, List.length_nil] at h1
      rw [← hhl, h1, ← hfl, ← hmsl, ← List.append_assoc, VModel.eval_liftN,
        eval_toRec_recLevels M ns decl hns]
    -- the constructed value
    have hcv : M.eval (recLevels decl ns)
        (hs.reverse ++ (fs.reverse ++ (ms.reverse ++ ps.reverse)))
        (decl.toRec (decl.ctorApp j c'
          ((recFields c'.fields).length + c'.fields.length + decl.ntypes)
          (VExpr.bvarsFrom (recFields c'.fields).length c'.fields.length))) =
        M.eval ns (fs.reverse ++ ps.reverse)
          (decl.ctorApp j c' c'.fields.length (VExpr.bvarsFrom 0 c'.fields.length)) := by
      rw [eval_toRec_recLevels M ns decl hns]
      have hl : (hs.reverse ++ fs.reverse ++ ms.reverse).length =
          (recFields c'.fields).length + c'.fields.length + decl.ntypes := by
        simp only [List.length_append, hhl, hfl, hmsl]
      have he : hs.reverse ++ (fs.reverse ++ (ms.reverse ++ ps.reverse)) =
          (hs.reverse ++ fs.reverse ++ ms.reverse) ++ ps.reverse := by simp
      have hargs : (VExpr.bvarsFrom (recFields c'.fields).length c'.fields.length).map
          (M.eval ns ((hs.reverse ++ fs.reverse ++ ms.reverse) ++ ps.reverse)) =
          (VExpr.bvarsFrom 0 c'.fields.length).map (M.eval ns (fs.reverse ++ ps.reverse)) := by
        rw [← he, ← hhl, eval_bvarsFrom_shift M ns hs.reverse, ← hfl, List.length_reverse,
          eval_bvarsFrom_self M ns fs, eval_bvarsFrom_self M ns fs]
      have key := eval_ctorApp M ns decl j c' (hs.reverse ++ fs.reverse ++ ms.reverse) fs.reverse
        ps.reverse _ _ hargs
      rw [hl, hfl] at key
      rw [he, key]
    -- the motive at its fitting arguments
    have hfitm : FitsS (tele M (recLevels decl ns) (motiveBinders decl j) ps.reverse)
        (c'.ret.map (M.eval ns (fs.reverse ++ ps.reverse)) ++
          [M.eval ns (fs.reverse ++ ps.reverse)
            (decl.ctorApp j c' c'.fields.length (VExpr.bvarsFrom 0 c'.fields.length))]) := by
      unfold motiveBinders
      apply fitsS_append
      · exact (fitsS_toRec_recLevels M ns decl hns _ _ _).mpr hidx
      · refine ⟨?_, trivial⟩
        rw [eval_toRec_recLevels M ns decl hns]
        have hil : (c'.ret.map (M.eval ns (fs.reverse ++ ps.reverse))).reverse.length =
            (decl.indicesOf j).length := by
          simpa using fitsS_tele_length M ns hidx
        rw [← hil]
        rw [eval_typeApp M ns decl j _ fs.reverse ps.reverse _ c'.ret]
        · rw [hfl]; exact hctor
        · have := eval_bvarsFrom_self M ns (c'.ret.map (M.eval ns (fs.reverse ++ ps.reverse)))
            ps.reverse
          simpa using this
    simp only [VModel.eval]
    rw [eval_appN, hvar, hrets, hcv, ← appList_propMotive (Q := Q j) hfitm, appList_append]
    rfl
  rw [minorType_eq_forallTel, eval_forallTel]
  refine (pt_mem_piTele_iff _ fun as has => ?_).mpr fun as has => ?_
  · obtain ⟨fs, hs, rfl, hfs, hhs⟩ := hsplit as has
    rw [List.reverse_append, List.append_assoc, hbody fs hs hfs hhs]
    exact IsTy_truthVal _
  · obtain ⟨fs, hs, rfl, hfs, hhs⟩ := hsplit as has
    rw [List.reverse_append, List.append_assoc, hbody fs hs hfs hhs]
    exact pt_mem_truthVal (hQ fs hfs)

end Minors

/-! ## Every value of a type former is constructed -/

section Range

open VEnv VInductDecl

variable {M : VModel V} {ns : List Nat} {env envT envC envR : VEnv} {decl : VInductDecl}

theorem forall₂_map_map {α β γ : Type _} {R : β → γ → Prop} (f : α → β) (g : α → γ) :
    ∀ l : List α, (∀ a ∈ l, R (f a) (g a)) → List.Forall₂ R (l.map f) (l.map g)
  | [], _ => .nil
  | a :: l, h => .cons (h a List.mem_cons_self)
      (forall₂_map_map f g l fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem lt_ntypes_of_mem_ctors {j : Nat} {c' : VConstructor} (hdc : (j, c') ∈ decl.ctors) :
    j < decl.ntypes := by
  simp only [ctors, List.mem_flatMap, List.mem_map] at hdc
  obtain ⟨⟨t, d'⟩, hm', c'', _, he⟩ := hdc
  cases he
  simpa [ntypes] using (List.mem_zipIdx hm').2.1

/-- **"Is a constructed value"**, of the `j`-th type former at the parameters `ps`: indices and
a value that are a constructor's result indices and the constructor applied, at fields fitting
its telescope. -/
def Constructed (M : VModel V) (ns : List Nat) (decl : VInductDecl) (ps : List V) (j : Nat)
    (vs : List V) : Prop :=
  ∃ c fs, (j, c) ∈ decl.ctors ∧ FitsS (tele M ns (c.fields.map (·.type)) ps.reverse) fs ∧
    vs = c.ret.map (M.eval ns (fs.reverse ++ ps.reverse)) ++
      [M.eval ns (fs.reverse ++ ps.reverse)
        (decl.ctorApp j c c.fields.length (VExpr.bvarsFrom 0 c.fields.length))]

/-- **Every value of a type former of a block is a constructed value**, for a block read in a
model (`BlockInModel`), at parameters and indices fitting their telescopes: it is a constructor of
the type former applied to fields fitting their telescope, and the indices are the constructor's
result indices. The recursor at the motive "is a constructed value", into `Prop`, takes the value
to a proof of it; only the recursor's membership and the constructors' readings are used. -/
theorem constructed_of_blockInModel (hB : BlockInModel M ns decl)
    (hns : ns.length = decl.uvars) {d : Nat}
    (hd : d < decl.ntypes) {ps : List V} (hps : FitsS (tele M ns decl.params []) ps)
    {is : List V} (his : FitsS (tele M ns (decl.indicesOf d) ps.reverse) is) {x : V}
    (hx : x ∈ˢ M.eval ns (is.reverse ++ ps.reverse)
      (decl.typeApp d is.length (VExpr.bvarsFrom 0 is.length))) :
    ∃ c fs, (d, c) ∈ decl.ctors ∧ FitsS (tele M ns (c.fields.map (·.type)) ps.reverse) fs ∧
      is = c.ret.map (M.eval ns (fs.reverse ++ ps.reverse)) ∧
      x = M.eval ns (fs.reverse ++ ps.reverse)
        (decl.ctorApp d c c.fields.length (VExpr.bvarsFrom 0 c.fields.length)) := by
  have hil : is.length = (decl.indicesOf d).length := fitsS_tele_length M ns his
  -- the motives "is a constructed value", and the proof `pt` of every minor premise
  obtain ⟨ms, hms⟩ : ∃ ms : List V, ms = (List.range decl.ntypes).map fun i =>
      propMotive M (recLevels decl ns) decl ps.reverse i (Constructed M ns decl ps i) := ⟨_, rfl⟩
  obtain ⟨mins, hmins⟩ : ∃ mins : List V, mins = decl.ctors.map fun _ => (pt : V) := ⟨_, rfl⟩
  have hmsl : ms.reverse.length = decl.ntypes := by simp [hms]
  have hminl : mins.reverse.length = decl.nminors := by simp [hmins, nminors]
  have hfP : FitsS (tele M (recLevels decl ns) (decl.params.map decl.toRec) []) ps :=
    (fitsS_toRec_recLevels M ns decl hns _ _ _).mpr hps
  have hfM : FitsS (tele M (recLevels decl ns) decl.motives ps.reverse) ms := by
    unfold motives
    refine (fitsS_indepTel M (recLevels decl ns) _ 0 [] ps.reverse ms rfl).mpr ?_
    rw [hms]
    exact forall₂_map_map _ _ _ fun i _ => propMotive_mem _ i _
  have hfN : FitsS (tele M (recLevels decl ns) decl.minors (ms.reverse ++ ps.reverse)) mins := by
    unfold minors
    refine (fitsS_indepTel M (recLevels decl ns) _ 0 [] (ms.reverse ++ ps.reverse) mins
      rfl).mpr ?_
    rw [hmins]
    refine forall₂_map_map _ _ _ fun p hp => ?_
    obtain ⟨j, c'⟩ := p
    rw [hms]
    exact pt_mem_minorType hB hns hp (lt_ntypes_of_mem_ctors hp) hps
      (Constructed M ns decl ps) fun fs hfs => ⟨c', fs, hp, hfs, rfl⟩
  have hfI : FitsS (tele M (recLevels decl ns)
      (VExpr.liftTel (decl.ntypes + decl.nminors) 0 ((decl.indicesOf d).map decl.toRec))
      (mins.reverse ++ (ms.reverse ++ ps.reverse))) is := by
    have h1 := fitsS_liftTel M (recLevels decl ns) (mins.reverse ++ ms.reverse)
      ((decl.indicesOf d).map decl.toRec) 0 [] ps.reverse is rfl
    rw [List.length_append, hminl, hmsl, Nat.add_comm] at h1
    simp only [List.nil_append, List.append_assoc] at h1
    exact h1.mpr ((fitsS_toRec_recLevels M ns decl hns _ _ _).mpr his)
  have he : is.reverse ++ (mins.reverse ++ (ms.reverse ++ ps.reverse)) =
      (is.reverse ++ mins.reverse ++ ms.reverse) ++ ps.reverse := by simp
  have hfx : x ∈ˢ M.eval (recLevels decl ns) (is.reverse ++ (mins.reverse ++ (ms.reverse ++
      ps.reverse))) (decl.toRec (decl.typeApp d
        (((decl.indicesOf d).map decl.toRec).length + decl.nminors + decl.ntypes)
        (VExpr.bvarsFrom 0 ((decl.indicesOf d).map decl.toRec).length))) := by
    have hl : (is.reverse ++ mins.reverse ++ ms.reverse).length =
        ((decl.indicesOf d).map decl.toRec).length + decl.nminors + decl.ntypes := by
      simp only [List.length_append, List.length_reverse, List.length_map, hil]
      rw [← hminl, ← hmsl, List.length_reverse, List.length_reverse]
    have hargs : (VExpr.bvarsFrom 0 ((decl.indicesOf d).map decl.toRec).length).map
        (M.eval ns ((is.reverse ++ mins.reverse ++ ms.reverse) ++ ps.reverse)) =
        (VExpr.bvarsFrom 0 is.length).map (M.eval ns (is.reverse ++ ps.reverse)) := by
      rw [List.length_map, ← hil, ← he, eval_bvarsFrom_self M ns is,
        eval_bvarsFrom_self M ns is]
    have key := eval_typeApp M ns decl d (is.reverse ++ mins.reverse ++ ms.reverse) is.reverse
      ps.reverse _ _ hargs
    rw [hl, List.length_reverse] at key
    rw [eval_toRec_recLevels M ns decl hns, he, key]
    exact hx
  -- the recursor at these arguments
  have hrec := hB.rec_mem d hd
  have hrt : decl.recType d = VExpr.forallTel (decl.params.map decl.toRec)
      (VExpr.forallTel decl.motives (VExpr.forallTel decl.minors
        (VExpr.forallTel (VExpr.liftTel (decl.ntypes + decl.nminors) 0
            ((decl.indicesOf d).map decl.toRec))
          (.forallE (decl.toRec (decl.typeApp d
              (((decl.indicesOf d).map decl.toRec).length + decl.nminors + decl.ntypes)
              (VExpr.bvarsFrom 0 ((decl.indicesOf d).map decl.toRec).length)))
            (.app (VExpr.appN (.bvar (1 + ((decl.indicesOf d).map decl.toRec).length +
                decl.nminors + (decl.ntypes - 1 - d)))
              (VExpr.bvarsFrom 1 ((decl.indicesOf d).map decl.toRec).length)) (.bvar 0)))))) :=
    rfl
  rw [hrt, eval_forallTel] at hrec
  have h1 := appList_mem _ hrec hfP
  rw [List.append_nil, eval_forallTel] at h1
  have h2 := appList_mem _ h1 hfM
  rw [eval_forallTel] at h2
  have h3 := appList_mem _ h2 hfN
  rw [eval_forallTel] at h3
  have h4 := appList_mem _ h3 hfI
  simp only [VModel.eval] at h4
  have h5 := app_mem_piV h4 hfx
  -- the motive of `d` at the indices and the value
  have hvar : M.eval (recLevels decl ns)
      (x :: (is.reverse ++ (mins.reverse ++ (ms.reverse ++ ps.reverse))))
      (.bvar (1 + ((decl.indicesOf d).map decl.toRec).length + decl.nminors +
        (decl.ntypes - 1 - d))) =
      propMotive M (recLevels decl ns) decl ps.reverse d (Constructed M ns decl ps d) := by
    have hi : decl.ntypes - 1 - (decl.ntypes - 1 - d) = d := by omega
    have hmsl' : ms.length = decl.ntypes := by simp [hms]
    have hisl : is.reverse.length = ((decl.indicesOf d).map decl.toRec).length := by
      simp [hil]
    have hget : (x :: (is.reverse ++ (mins.reverse ++ (ms.reverse ++ ps.reverse))))[
        1 + ((decl.indicesOf d).map decl.toRec).length + decl.nminors +
          (decl.ntypes - 1 - d)]? =
        some (propMotive M (recLevels decl ns) decl ps.reverse d (Constructed M ns decl ps d)) := by
      rw [show 1 + ((decl.indicesOf d).map decl.toRec).length + decl.nminors +
          (decl.ntypes - 1 - d) =
          (is.reverse.length + (mins.reverse.length + (decl.ntypes - 1 - d))) + 1 by omega,
        List.getElem?_cons_succ, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by omega), List.getElem?_reverse (by omega), hmsl', hi, hms,
        List.getElem?_map, List.getElem?_range hd]
      rfl
    simp only [VModel.eval, List.getD, hget, Option.getD_some]
  have hargs : (VExpr.bvarsFrom 1 ((decl.indicesOf d).map decl.toRec).length).map
      (M.eval (recLevels decl ns) (x :: (is.reverse ++ (mins.reverse ++ (ms.reverse ++
        ps.reverse))))) = is := by
    rw [List.length_map, ← hil]
    have := eval_bvarsFrom_shift M (recLevels decl ns) [x]
      (is.reverse ++ (mins.reverse ++ (ms.reverse ++ ps.reverse))) is.length
    simp only [List.length_singleton, List.singleton_append] at this
    rw [this, eval_bvarsFrom_self]
  have hfitx : FitsS (tele M (recLevels decl ns) (motiveBinders decl d) ps.reverse)
      (is ++ [x]) := by
    unfold motiveBinders
    apply fitsS_append
    · exact (fitsS_toRec_recLevels M ns decl hns _ _ _).mpr his
    · refine ⟨?_, trivial⟩
      rw [eval_toRec_recLevels M ns decl hns, ← hil]
      exact hx
  rw [eval_appN, hvar, hargs, show (x :: (is.reverse ++ (mins.reverse ++ (ms.reverse ++
      ps.reverse)))).getD 0 SetTheory.empty = x from rfl] at h5
  have h6 : app (appList (propMotive M (recLevels decl ns) decl ps.reverse d
      (Constructed M ns decl ps d)) is) x = truthVal (Constructed M ns decl ps d (is ++ [x])) := by
    rw [← appList_propMotive hfitx, appList_append]
    rfl
  rw [h6] at h5
  obtain ⟨⟨c, fs, hdc, hfs, hvs⟩, -⟩ := mem_truthVal.mp h5
  obtain ⟨h7, h8⟩ := List.append_inj' hvs rfl
  exact ⟨c, fs, hdc, hfs, h7, List.singleton_inj.mp h8⟩

/-- **Every value of a type former of a lean4lean block is a constructed value**, in a model of
the block's environment: `constructed_of_blockInModel` through `BlockInModel.of_models`. -/
theorem constructed_of_mem (henv : env.Ordered) (hdecl : decl.WF env)
    (hT : env.addConstList decl.typeConstants = some envT)
    (hC : envT.addConstList decl.ctorConstants = some envC)
    (hR : envC.addConstList decl.recConstants = some envR)
    (hm : M.Models (iotaEnv decl envR)) (hns : ns.length = decl.uvars) {d : Nat}
    (hd : d < decl.ntypes) {ps : List V} (hps : FitsS (tele M ns decl.params []) ps)
    {is : List V} (his : FitsS (tele M ns (decl.indicesOf d) ps.reverse) is) {x : V}
    (hx : x ∈ˢ M.eval ns (is.reverse ++ ps.reverse)
      (decl.typeApp d is.length (VExpr.bvarsFrom 0 is.length))) :
    ∃ c fs, (d, c) ∈ decl.ctors ∧ FitsS (tele M ns (c.fields.map (·.type)) ps.reverse) fs ∧
      is = c.ret.map (M.eval ns (fs.reverse ++ ps.reverse)) ∧
      x = M.eval ns (fs.reverse ++ ps.reverse)
        (decl.ctorApp d c c.fields.length (VExpr.bvarsFrom 0 c.fields.length)) :=
  constructed_of_blockInModel (BlockInModel.of_models henv hdecl hT hC hR hm hns) hns hd hps his
    hx

/-- **Every value of a structure-like type former is its constructor applied**: the case of
`constructed_of_mem` without indices and with one constructor. -/
theorem built_of_mem (henv : env.Ordered) (hdecl : decl.WF env)
    (hT : env.addConstList decl.typeConstants = some envT)
    (hC : envT.addConstList decl.ctorConstants = some envC)
    (hR : envC.addConstList decl.recConstants = some envR)
    (hm : M.Models (iotaEnv decl envR)) {d : Nat} {c : VConstructor}
    (hsc : decl.structCtor d = some c) (hns : ns.length = decl.uvars) {ps : List V}
    (hps : FitsS (tele M ns decl.params []) ps)
    {x : V} (hx : x ∈ˢ M.eval ns ps.reverse (decl.typeApp d 0 [])) :
    ∃ fs, FitsS (tele M ns (c.fields.map (·.type)) ps.reverse) fs ∧
      x = M.eval ns (fs.reverse ++ ps.reverse)
        (decl.ctorApp d c c.fields.length (VExpr.bvarsFrom 0 c.fields.length)) := by
  obtain ⟨hsl, -⟩ := structCtor_spec hsc
  obtain ⟨hdn, t, ht, hti, htc⟩ := structLike_spec hsl
  have hdt : d < decl.ntypes := by
    have : decl.norig ≤ decl.ntypes := by
      unfold norig ntypes; exact (List.takeWhile_sublist _).length_le
    omega
  have hI0 : decl.indicesOf d = [] := by simp [indicesOf, ht, hti]
  obtain ⟨c', fs, hdc, hfs, -, rfl⟩ := constructed_of_mem henv hdecl hT hC hR hm hns hdt hps
    (is := []) (by rw [hI0]; exact fitsS_tele_nil M ns) (by simpa using hx)
  have hc' : c' = c := by
    have := mem_ctors_type hdc ht
    rw [htc] at this
    simpa using this
  subst hc'
  exact ⟨fs, hfs, rfl⟩

end Range

end Mettapedia.Languages.Lean.ConLecheModel
