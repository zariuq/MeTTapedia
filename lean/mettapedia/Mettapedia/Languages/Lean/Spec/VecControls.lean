module

public import Mettapedia.Languages.Lean.Spec.BlockCheck
public import Mettapedia.Languages.Lean.Spec.BlockImage

/-!
# A block with literals: `Vec`

`inductive Vec (α : Type) : Nat → Type | nil : Vec α 0 | cons : α → Vec α n → Vec α (n + 1)`, as
Lean elaborates it (`vecDecl`). Its indices `0` and `n + 1` are
`@OfNat.ofNat Nat 0 (instOfNatNat 0)` and
`@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat 1 (instOfNatNat 1))`,
which hold raw literals; so do the constructor types and the computation rules the block
installs. Neither the block nor its stripped form lies in the image of `ofV` (`vecDecl_not_image`).

* **The signature** (`vecSig`). `Nat` and `outParam` are declared as in the Prelude. The other
  constants the indices mention (`OfNat`, `OfNat.ofNat`, `instOfNatNat`, `Add`, `instAddNat`,
  `HAdd`, `HAdd.hAdd`, `instHAdd`) are axioms with their Prelude types: the block's check reads
  the types of the constants it mentions and the definition of `outParam` (`outParam_sort`),
  nothing else. The signature is admitted from the empty environment (`vecSig_admitted`), and
  none of its records or equations holds a literal (`vecSig_noLit`, `natEqs_noLit`).
* **Admitted with the extensions** (`admit_vec`): the block passes the check over the
  specification's judgment (`vec_wf`), and its computation rules, which hold the literals of its
  indices, are among the equations it installs (`vec_iota`).
* **Refused without them** (`vec_core_refused`): in every environment whose records and
  equations hold no literal, the core check refuses the block, since the core judgment introduces
  no literal (`TypedDefEq.noLit_core`); in particular in the signature
  (`vec_core_refused_sig`).
* **Inference** types the literals but does not convert `outParam Type` to `Type`, which
  `HAdd.hAdd Nat Nat Nat` asks for. At no fuel does it type the index `n + 1`
  (`natSuccIdx_not_inferred`), which has type `Nat` (`natSuccIdx_typed`); so at no fuel does the
  check by inference admit the block (`vec_checkB_refused`).
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.VecControls

open Lean4Lean Block

/-! ## The signature -/

/-- `outParam (Type l)`: the sort `Type l`, marked as an output of instance resolution. -/
def outParamType (l : VLevel) : Expr :=
  .app (.const `outParam [.succ (.succ l)]) (.sort (.succ l))

/-- `outParam.{u} (α : Sort u) : Sort u := α`. -/
def outParamInfo : ConstInfo :=
  .defnInfo `outParam 1 (.forallE (.sort (.param 0)) (.sort (.param 0)))
    (.lam (.sort (.param 0)) (.bvar 0)) .safe

/-- `OfNat.{u} : Type u → Nat → Type u`. -/
def ofNatInfo : ConstInfo :=
  .axiomInfo `OfNat 1
    (.forallE (.sort (.succ (.param 0))) (.forallE (.const natName []) (.sort (.succ (.param 0)))))
    false

/-- `OfNat.ofNat.{u} : {α : Type u} → (x : Nat) → [OfNat α x] → α`. -/
def ofNatOfNatInfo : ConstInfo :=
  .axiomInfo `OfNat.ofNat 1
    (.forallE (.sort (.succ (.param 0))) (.forallE (.const natName [])
      (.forallE (.app (.app (.const `OfNat [.param 0]) (.bvar 1)) (.bvar 0)) (.bvar 2))))
    false

/-- `instOfNatNat : (n : Nat) → OfNat Nat n`. -/
def instOfNatNatInfo : ConstInfo :=
  .axiomInfo `instOfNatNat 0
    (.forallE (.const natName [])
      (.app (.app (.const `OfNat [.zero]) (.const natName [])) (.bvar 0)))
    false

/-- `Add.{u} : Type u → Type u`. -/
def addInfo : ConstInfo :=
  .axiomInfo `Add 1 (.forallE (.sort (.succ (.param 0))) (.sort (.succ (.param 0)))) false

/-- `instAddNat : Add Nat`. -/
def instAddNatInfo : ConstInfo :=
  .axiomInfo `instAddNat 0 (.app (.const `Add [.zero]) (.const natName [])) false

/-- `HAdd.{u, v, w} : Type u → Type v → outParam (Type w) → Type (max (max u v) w)`. -/
def hAddInfo : ConstInfo :=
  .axiomInfo `HAdd 3
    (.forallE (.sort (.succ (.param 0))) (.forallE (.sort (.succ (.param 1)))
      (.forallE (outParamType (.param 2))
        (.sort (.succ (.max (.max (.param 0) (.param 1)) (.param 2)))))))
    false

/-- `HAdd α β γ`, over the variables `α`, `β`, `γ` bound in that order. -/
def hAddApp : Expr :=
  .app (.app (.app (.const `HAdd [.param 0, .param 1, .param 2]) (.bvar 2)) (.bvar 1)) (.bvar 0)

/-- The type of `HAdd.hAdd.{u, v, w}`:
`{α : Type u} → {β : Type v} → {γ : outParam (Type w)} → [HAdd α β γ] → α → β → γ`. -/
def hAddHAddTy : Expr :=
  .forallE (.sort (.succ (.param 0))) (.forallE (.sort (.succ (.param 1)))
    (.forallE (outParamType (.param 2))
      (.forallE hAddApp (.forallE (.bvar 3) (.forallE (.bvar 3) (.bvar 3))))))

def hAddHAddInfo : ConstInfo := .axiomInfo `HAdd.hAdd 3 hAddHAddTy false

/-- The type of `instHAdd.{u}`: `{α : Type u} → [Add α] → HAdd α α α`. -/
def instHAddTy : Expr :=
  .forallE (.sort (.succ (.param 0))) (.forallE (.app (.const `Add [.param 0]) (.bvar 0))
    (.app (.app (.app (.const `HAdd [.param 0, .param 0, .param 0]) (.bvar 1)) (.bvar 1))
      (.bvar 1)))

def instHAddInfo : ConstInfo := .axiomInfo `instHAdd 1 instHAddTy false

/-- The signature's declarations after `Nat`, in order. -/
def sigInfos : List ConstInfo :=
  [outParamInfo, ofNatInfo, ofNatOfNatInfo, instOfNatNatInfo, addInfo, instAddNatInfo, hAddInfo,
    hAddHAddInfo, instHAddInfo]

/-- `Nat` and the first `k` declarations of the signature. -/
def sigEnv (k : Nat) : Env := (sigInfos.take k).foldl Env.extend natEnvI

/-- **The signature**: `Nat` and the nine declarations. -/
def vecSig : Env := sigEnv 9

theorem sigEnv_eq (k : Nat) :
    sigEnv k = Env.ofInfos (blockInfos natDecl false ++ sigInfos.take k) := by
  rw [sigEnv, natEnvI, ← List.foldl_append, Env.foldl_extend_empty]

theorem vecSig_eq : vecSig = Env.ofInfos (blockInfos natDecl false ++ sigInfos.take 9) :=
  sigEnv_eq 9

theorem sigEnv_succ {k : Nat} {ci : ConstInfo} (hk : sigInfos[k]? = some ci) :
    sigEnv (k + 1) = (sigEnv k).extend ci := by
  simp only [sigEnv, List.take_add_one, hk, Option.toList_some, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

theorem sig_notQuot : ∀ ci ∈ sigInfos, isQuotFamily ci.name = false := by
  simp [sigInfos, outParamInfo, ofNatInfo, ofNatOfNatInfo, instOfNatNatInfo, addInfo,
    instAddNatInfo, hAddInfo, hAddHAddInfo, instHAddInfo, ConstInfo.name, isQuotFamily, quotName,
    quotMkName, quotLiftName, quotIndName]

theorem sig_levelWF : ∀ ci ∈ sigInfos, ci.type.LevelWF ci.uvars := by decide +kernel

theorem sigEnv_lookup_outParam {k : Nat}
    (hnd : namesNodupB ((sigInfos.take k).map ConstInfo.name) = true)
    (hm : outParamInfo ∈ sigInfos.take k) :
    (sigEnv k).lookup `outParam = some outParamInfo :=
  Env.lookup_foldl_extend_of_mem (nodup_of_namesNodupB hnd) hm

/-- **`outParam (Type l)` is `Type l`**, by unfolding `outParam` and a β-step. -/
theorem outParam_sort {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl} {l : VLevel}
    (hE : E.lookup `outParam = some outParamInfo) (hl : l.WF U) :
    TypedDefEq ext pg E eqs U safety Γ (outParamType l) (.sort (.succ l))
      (.sort (.succ (.succ l))) := by
  have hls : ∀ l' ∈ [VLevel.succ (.succ l)], l'.WF U := by
    intro l' h
    rw [List.mem_singleton] at h
    subst h
    exact hl
  have hδ : TypedDefEq ext pg E eqs U safety Γ (.const `outParam [.succ (.succ l)])
      (.lam (.sort (.succ (.succ l))) (.bvar 0))
      (.forallE (.sort (.succ (.succ l))) (.sort (.succ (.succ l)))) :=
    .delta hE ⟨(fun h => nomatch h), (fun h => nomatch h)⟩ rfl (by decide) (by decide) hls rfl
  have ha : TypedDefEq ext pg E eqs U safety Γ (.sort (.succ l)) (.sort (.succ l))
      (.sort (.succ (.succ l))) := .sortDF hl hl rfl
  have hb : TypedDefEq ext pg E eqs U safety (.cdecl (.sort (.succ (.succ l))) :: Γ) (.bvar 0)
      (.bvar 0) (.sort (.succ (.succ l))) := .bvar .zeroC
  exact (TypedDefEq.appDF hδ ha).trans (TypedDefEq.beta hb ha)

/-! ### The signature is admitted -/

/-- An axiom of the signature is admitted once its type is a type. -/
theorem sigStep_axiom {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    (hpol : policy.allowedAxioms = none) {k : Nat} {nm : Name} {U : Nat} {ty : Expr}
    (hk : sigInfos[k]? = some (.axiomInfo nm U ty false))
    (hfresh : ((sigEnv k).lookup nm).isNone = true)
    (hty : ∃ u, TypedHasType ext pg (sigEnv k) natEqs U .safe [] ty (.sort u)) :
    TypedDeclStep ext pg policy (sigEnv k, natEqs) (sigEnv (k + 1), natEqs) := by
  obtain ⟨u, hu⟩ := hty
  have hm := List.mem_of_getElem? hk
  rw [sigEnv_succ hk]
  exact .addAxiom nm U ty false u (Option.isNone_iff_eq_none.mp hfresh)
    ⟨sig_notQuot _ hm, (fun h => nomatch h), by rw [hpol]; trivial⟩
    (fun h => by rw [hpol] at h; cases h) (sig_levelWF _ hm) hu

theorem sigStep_outParam (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep ext pg policy (sigEnv 0, natEqs) (sigEnv 1, natEqs) := by
  rw [sigEnv_succ (k := 0) (ci := outParamInfo) rfl]
  exact .addDef `outParam 1 _ _ .safe (.imax (.succ (.param 0)) (.succ (.param 0)))
    (Option.isNone_iff_eq_none.mp (by rw [sigEnv_eq]; decide +kernel))
    (sig_notQuot _ List.mem_cons_self) (fun h => nomatch h) (fun h => nomatch h)
    (by decide) (by decide)
    (infer_sound (fuel := 12) (by rw [sigEnv_eq]; cases ext <;> decide +kernel))
    (infer_sound (fuel := 12) (by rw [sigEnv_eq]; cases ext <;> decide +kernel))

/-- `HAdd.hAdd`'s type is a type: its result `γ` is a type through `outParam_sort`. -/
theorem hAddHAddTy_typed (ext : Bool) (pg : ProjGuardPolicy) :
    ∃ u, TypedHasType ext pg (sigEnv 7) natEqs 3 .safe [] hAddHAddTy (.sort u) := by
  have hO : (sigEnv 7).lookup `outParam = some outParamInfo :=
    sigEnv_lookup_outParam (by decide +kernel) List.mem_cons_self
  have h6 : TypedHasType ext pg (sigEnv 7) natEqs 3 .safe
      ([.bvar 3, .bvar 3, hAddApp, outParamType (.param 2), .sort (.succ (.param 1)),
        .sort (.succ (.param 0))].map .cdecl) (.bvar 3) (.sort (.succ (.param 2))) :=
    .defeqDF (outParam_sort hO (by decide))
      (infer_sound (fuel := 12) (by rw [sigEnv_eq]; cases ext <;> decide +kernel))
  obtain ⟨_, h5⟩ := forallE_of_inferSort (fuel := 12)
    (by rw [sigEnv_eq]; cases ext <;> decide +kernel) h6
  obtain ⟨_, h4⟩ := forallE_of_inferSort (fuel := 12)
    (by rw [sigEnv_eq]; cases ext <;> decide +kernel) h5
  obtain ⟨_, h3⟩ := forallE_of_inferSort (fuel := 12)
    (by rw [sigEnv_eq]; cases ext <;> decide +kernel) h4
  obtain ⟨_, h2⟩ := forallE_of_inferSort (fuel := 12)
    (by rw [sigEnv_eq]; cases ext <;> decide +kernel) h3
  obtain ⟨_, h1⟩ := forallE_of_inferSort (fuel := 12)
    (by rw [sigEnv_eq]; cases ext <;> decide +kernel) h2
  exact forallE_of_inferSort (Γ := []) (fuel := 12)
    (by rw [sigEnv_eq]; cases ext <;> decide +kernel) h1

/-- `instHAdd`'s type is a type: `α` fills `HAdd`'s `outParam` slot through `outParam_sort`. -/
theorem instHAddTy_typed (ext : Bool) (pg : ProjGuardPolicy) :
    ∃ u, TypedHasType ext pg (sigEnv 8) natEqs 1 .safe [] instHAddTy (.sort u) := by
  have hO : (sigEnv 8).lookup `outParam = some outParamInfo :=
    sigEnv_lookup_outParam (by decide +kernel) List.mem_cons_self
  have hF : TypedHasType ext pg (sigEnv 8) natEqs 1 .safe
      ([.app (.const `Add [.param 0]) (.bvar 0), .sort (.succ (.param 0))].map .cdecl)
      (.app (.app (.const `HAdd [.param 0, .param 0, .param 0]) (.bvar 1)) (.bvar 1))
      (.forallE (outParamType (.param 0))
        (.sort (.succ (.max (.max (.param 0) (.param 0)) (.param 0))))) :=
    infer_sound (fuel := 12) (by rw [sigEnv_eq]; cases ext <;> decide +kernel)
  have hγ : TypedHasType ext pg (sigEnv 8) natEqs 1 .safe
      ([.app (.const `Add [.param 0]) (.bvar 0), .sort (.succ (.param 0))].map .cdecl)
      (.bvar 1) (outParamType (.param 0)) :=
    .defeqDF (.symm (outParam_sort hO (by decide)))
      (infer_sound (fuel := 12) (by rw [sigEnv_eq]; cases ext <;> decide +kernel))
  have hB := TypedDefEq.appDF hF hγ
  obtain ⟨_, h1⟩ := forallE_of_inferSort (fuel := 12)
    (by rw [sigEnv_eq]; cases ext <;> decide +kernel) hB
  exact forallE_of_inferSort (Γ := []) (fuel := 12)
    (by rw [sigEnv_eq]; cases ext <;> decide +kernel) h1

/-- **The signature is admitted** from the empty environment, under a policy that admits every
safe axiom. -/
theorem vecSig_admitted (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy)
    (hpol : policy.allowedAxioms = none) :
    TypedEnvExt ext pg policy (Env.empty, fun _ => False) (vecSig, natEqs) :=
  .step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.refl _)
    (admit_nat ext pg policy))
    (sigStep_outParam ext pg policy))
    (sigStep_axiom (k := 1) hpol rfl (by rw [sigEnv_eq]; decide +kernel)
      (isType_of_inferSort (Γ := []) (fuel := 12)
        (by rw [sigEnv_eq]; cases ext <;> decide +kernel))))
    (sigStep_axiom (k := 2) hpol rfl (by rw [sigEnv_eq]; decide +kernel)
      (isType_of_inferSort (Γ := []) (fuel := 12)
        (by rw [sigEnv_eq]; cases ext <;> decide +kernel))))
    (sigStep_axiom (k := 3) hpol rfl (by rw [sigEnv_eq]; decide +kernel)
      (isType_of_inferSort (Γ := []) (fuel := 12)
        (by rw [sigEnv_eq]; cases ext <;> decide +kernel))))
    (sigStep_axiom (k := 4) hpol rfl (by rw [sigEnv_eq]; decide +kernel)
      (isType_of_inferSort (Γ := []) (fuel := 12)
        (by rw [sigEnv_eq]; cases ext <;> decide +kernel))))
    (sigStep_axiom (k := 5) hpol rfl (by rw [sigEnv_eq]; decide +kernel)
      (isType_of_inferSort (Γ := []) (fuel := 12)
        (by rw [sigEnv_eq]; cases ext <;> decide +kernel))))
    (sigStep_axiom (k := 6) hpol rfl (by rw [sigEnv_eq]; decide +kernel)
      (isType_of_inferSort (Γ := []) (fuel := 12)
        (by rw [sigEnv_eq]; cases ext <;> decide +kernel))))
    (sigStep_axiom (k := 7) hpol rfl (by rw [sigEnv_eq]; decide +kernel)
      (hAddHAddTy_typed ext pg)))
    (sigStep_axiom (k := 8) hpol rfl (by rw [sigEnv_eq]; decide +kernel)
      (instHAddTy_typed ext pg))

/-- No record of the signature holds a literal. -/
theorem vecSig_noLit : ∀ c ci, vecSig.lookup c = some ci → ci.noLit = true := by
  intro c ci h
  have hall : (blockInfos natDecl false ++ sigInfos.take 9).all ConstInfo.noLit = true := by
    decide +kernel
  rw [vecSig, sigEnv, natEnvI, ← List.foldl_append] at h
  rcases Env.lookup_foldl_extend h with ⟨hm, -⟩ | h'
  · exact List.all_eq_true.mp hall ci hm
  · cases h'

/-- No equation of `Nat`'s holds a literal. -/
theorem natEqs_noLit : ∀ df, natEqs df → df.noLit = true := by
  rintro df (h | h)
  · exact (h : False).elim
  · exact List.all_eq_true.mp
      (by decide +kernel : (blockEqns natDecl false).all Equation.noLit = true)
      df h

/-! ## The block -/

/-- `0 : Nat`, as elaborated: `@OfNat.ofNat Nat 0 (instOfNatNat 0)`. -/
def natZeroIdx : Expr :=
  .app (.app (.app (.const `OfNat.ofNat [.zero]) (.const natName [])) (.lit (.natVal 0)))
    (.app (.const `instOfNatNat []) (.lit (.natVal 0)))

/-- `Vec.nil : {α : Type} → Vec α 0`. -/
def nilCtor : Constructor := ⟨`Vec.nil, [.sort (.succ .zero)], [], [natZeroIdx]⟩

/-- `Vec.cons : {α : Type} → {n : Nat} → α → Vec α n → Vec α (n + 1)`. -/
def consCtor : Constructor :=
  ⟨`Vec.cons, [.sort (.succ .zero)],
    [⟨.const natName [], .const natName [], .succ .zero, .nonrecursive⟩,
     ⟨.bvar 1, .bvar 1, .succ .zero, .nonrecursive⟩,
     ⟨.app (.app (.const `Vec []) (.bvar 2)) (.bvar 1),
      .app (.app (.const `Vec []) (.bvar 2)) (.bvar 1), .succ .zero, .recursive [] 0 [.bvar 1]⟩],
    [natSuccIdx 2]⟩

/-- **`inductive Vec (α : Type) : Nat → Type`**, as elaborated. -/
def vecDecl : InductDecl where
  uvars := 0
  params := [.sort (.succ .zero)]
  types := [{ name := `Vec,
              type := .forallE (.sort (.succ .zero))
                (.forallE (.const natName []) (.sort (.succ .zero))),
              indices := [.const natName []],
              level := .succ .zero,
              ctors := [nilCtor, consCtor] }]

theorem vecDecl_ctors : vecDecl.ctors = [(0, nilCtor), (0, consCtor)] := rfl

/-- `Vec.cons`'s type is the elaborated one, with the literal in its index. -/
theorem vecDecl_ctorType_cons : vecDecl.ctorType 0 consCtor = vecConsType := rfl

/-- The block lies outside the image of `ofV`, and stripping it changes nothing. -/
theorem vecDecl_not_image : InductDecl.toV vecDecl = none ∧ vecDecl.strip = vecDecl :=
  ⟨rfl, rfl⟩

theorem vec_names : (blockInfos vecDecl false).map ConstInfo.name =
    [`Vec, `Vec.nil, `Vec.cons, recName `Vec] := rfl

theorem vec_nodup : ((blockInfos vecDecl false).map ConstInfo.name).Nodup :=
  nodup_of_namesNodupB (by decide +kernel)

theorem vec_fresh : ∀ ci ∈ blockInfos vecDecl false, vecSig.lookup ci.name = none := by
  have h : (blockInfos vecDecl false).all (fun ci => (vecSig.lookup ci.name).isNone) = true := by
    rw [vecSig_eq]; decide +kernel
  exact fun ci hci => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp h ci hci)

theorem vec_notQuot : ∀ ci ∈ blockInfos vecDecl false, isQuotFamily ci.name = false := by
  intro ci hci
  have hn : ci.name ∈ [`Vec, `Vec.nil, `Vec.cons, recName `Vec] := by
    rw [← vec_names]; exact List.mem_map_of_mem hci
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with h | h | h | h <;> rw [h] <;>
    simp [recName, isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]

/-- The signature extended by `Vec`'s type former. -/
def vecEnvT : Env := (typeInfos vecDecl false).foldl Env.extend vecSig

theorem vecEnvT_eq : vecEnvT =
    Env.ofInfos (blockInfos natDecl false ++ sigInfos.take 9 ++ typeInfos vecDecl false) := by
  rw [vecEnvT, vecSig, sigEnv, natEnvI, ← List.foldl_append, ← List.foldl_append,
    Env.foldl_extend_empty, List.append_assoc]

theorem vecEnvT_lookup_outParam : vecEnvT.lookup `outParam = some outParamInfo := by
  have hn : `outParam ∉ (typeInfos vecDecl false).map ConstInfo.name :=
    not_mem_of_any_nameEqB (by decide +kernel)
  rw [vecEnvT, Env.lookup_foldl_extend_of_not_mem hn]
  exact sigEnv_lookup_outParam (by decide +kernel) List.mem_cons_self

/-- The context of `Vec.cons`'s result: `α`, `n`, `a : α`, `v : Vec α n`, innermost first. -/
def consCtx : List Expr :=
  [.app (.app (.const `Vec []) (.bvar 2)) (.bvar 1), .bvar 1, .const natName [],
    .sort (.succ .zero)]

/-- **`n + 1 : Nat`**: `Nat` fills `HAdd.hAdd`'s `outParam` slot through `outParam_sort`. -/
theorem natSuccIdx_typed (pg : ProjGuardPolicy) :
    TypedHasType true pg vecEnvT natEqs 0 .safe (consCtx.map .cdecl) (natSuccIdx 2)
      (.const natName []) := by
  have hF : TypedHasType true pg vecEnvT natEqs 0 .safe (consCtx.map .cdecl)
      (.app (.app (.const `HAdd.hAdd [.zero, .zero, .zero]) (.const natName []))
        (.const natName []))
      (.forallE (outParamType .zero)
        (.forallE (.app (.app (.app (.const `HAdd [.zero, .zero, .zero]) (.const natName []))
            (.const natName [])) (.bvar 0))
          (.forallE (.const natName []) (.forallE (.const natName []) (.bvar 3))))) :=
    infer_sound (fuel := 12) (by rw [vecEnvT_eq]; decide +kernel)
  have hγ : TypedHasType true pg vecEnvT natEqs 0 .safe (consCtx.map .cdecl)
      (.const natName []) (outParamType .zero) :=
    .defeqDF (.symm (outParam_sort vecEnvT_lookup_outParam (by decide)))
      (infer_sound (fuel := 12) (by rw [vecEnvT_eq]; decide +kernel))
  have hI : TypedHasType true pg vecEnvT natEqs 0 .safe (consCtx.map .cdecl)
      (.app (.app (.const `instHAdd [.zero]) (.const natName [])) (.const `instAddNat []))
      (.app (.app (.app (.const `HAdd [.zero, .zero, .zero]) (.const natName []))
        (.const natName [])) (.const natName [])) :=
    infer_sound (fuel := 12) (by rw [vecEnvT_eq]; decide +kernel)
  have hn : TypedHasType true pg vecEnvT natEqs 0 .safe (consCtx.map .cdecl) (.bvar 2)
      (.const natName []) :=
    infer_sound (fuel := 12) (by rw [vecEnvT_eq]; decide +kernel)
  have h1 : TypedHasType true pg vecEnvT natEqs 0 .safe (consCtx.map .cdecl)
      (.app (.app (.app (.const `OfNat.ofNat [.zero]) (.const natName [])) (.lit (.natVal 1)))
        (.app (.const `instOfNatNat []) (.lit (.natVal 1))))
      (.const natName []) :=
    infer_sound (fuel := 12) (by rw [vecEnvT_eq]; decide +kernel)
  have h := TypedDefEq.appDF (TypedDefEq.appDF (TypedDefEq.appDF (TypedDefEq.appDF hF hγ) hI) hn) h1
  exact h

/-- `Vec.cons`'s type is a type. -/
theorem vecConsType_typed (pg : ProjGuardPolicy) :
    ∃ u, TypedHasType true pg vecEnvT natEqs 0 .safe [] vecConsType (.sort u) := by
  have hV : TypedHasType true pg vecEnvT natEqs 0 .safe (consCtx.map .cdecl)
      (.app (.const `Vec []) (.bvar 3)) (.forallE (.const natName []) (.sort (.succ .zero))) :=
    infer_sound (fuel := 12) (by rw [vecEnvT_eq]; decide +kernel)
  have h4 := TypedDefEq.appDF hV (natSuccIdx_typed pg)
  obtain ⟨_, h3⟩ := forallE_of_inferSort (fuel := 12)
    (by rw [vecEnvT_eq]; decide +kernel) h4
  obtain ⟨_, h2⟩ := forallE_of_inferSort (fuel := 12)
    (by rw [vecEnvT_eq]; decide +kernel) h3
  obtain ⟨_, h1⟩ := forallE_of_inferSort (fuel := 12)
    (by rw [vecEnvT_eq]; decide +kernel) h2
  exact forallE_of_inferSort (Γ := []) (fuel := 12) (by rw [vecEnvT_eq]; decide +kernel) h1

/-! ## Admitted with the extensions -/

/-- **`Vec` passes the block check** over the specification's judgment, with the extensions. -/
theorem vec_wf (pg : ProjGuardPolicy) :
    Block.WF (typedJ true pg vecSig natEqs .safe) (InEnvOf vecSig natEqs .safe)
      (typedJ true pg vecEnvT natEqs .safe) vecDecl := by
  have hS1 : ∀ (E : Env) (Γ : List Expr), ∃ u,
      typedJ true pg E natEqs .safe 0 Γ (.sort (.succ .zero)) (.sort (.succ .zero)) (.sort u) :=
    fun _ _ => ⟨_, TypedDefEq.sortDF succ_zero_wf succ_zero_wf succ_zero_equiv⟩
  refine ⟨by decide, fun t ht => ?_, ⟨hS1 _ _, trivial⟩, fun t ht => ?_, fun dc hdc => ?_⟩
  · rw [show vecDecl.types.drop vecDecl.norig = [] from rfl] at ht
    cases ht
  · simp only [vecDecl, List.mem_singleton] at ht
    subst ht
    exact ⟨succ_zero_wf, succ_zero_equiv,
      ⟨isType_of_inferSort (fuel := 12) (by rw [vecSig_eq]; decide +kernel), trivial⟩,
      isType_of_inferSort (fuel := 12) (by rw [vecSig_eq]; decide +kernel)⟩
  · rw [vecDecl_ctors] at hdc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hdc
    rcases hdc with rfl | rfl
    · exact ⟨trivial, ⟨infer_sound (fuel := 12) (by rw [vecEnvT_eq]; decide +kernel), trivial⟩,
        by decide +kernel, ⟨hS1 _ _, trivial⟩,
        isType_of_inferSort (fuel := 12) (by rw [vecEnvT_eq]; decide +kernel)⟩
    · exact ⟨⟨⟨succ_zero_wf, infer_sound (fuel := 12) (by rw [vecEnvT_eq]; decide +kernel),
          Or.inr (VLevel.le_refl _),
          ⟨_, infer_sound (fuel := 12) (by rw [vecEnvT_eq]; decide +kernel), by decide +kernel⟩⟩,
        ⟨succ_zero_wf, infer_sound (fuel := 12) (by rw [vecEnvT_eq]; decide +kernel),
          Or.inr (VLevel.le_refl _),
          ⟨_, infer_sound (fuel := 12) (by rw [vecEnvT_eq]; decide +kernel), by decide +kernel⟩⟩,
        ⟨succ_zero_wf, infer_sound (fuel := 12) (by rw [vecEnvT_eq]; decide +kernel),
          Or.inr (VLevel.le_refl _), by decide, trivial,
          ⟨infer_sound (fuel := 12) (by rw [vecEnvT_eq]; decide +kernel), trivial⟩,
          (fun _ h => nomatch h), by decide +kernel,
          infer_sound (fuel := 12) (by rw [vecEnvT_eq]; decide +kernel)⟩, trivial⟩,
        ⟨natSuccIdx_typed pg, trivial⟩, by decide +kernel, ⟨hS1 _ _, trivial⟩,
        vecConsType_typed pg⟩

/-- **`Vec` is admitted with the extensions**, in the signature, under every policy. -/
theorem admit_vec (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep true pg policy (vecSig, natEqs)
      ((blockInfos vecDecl false).foldl Env.extend vecSig,
        fun df => natEqs df ∨ df ∈ blockEqns vecDecl false) :=
  .addInductive false vecDecl (fun h => nomatch h) vec_notQuot vec_fresh vec_nodup (vec_wf pg)
    (.ordinary rfl rfl (by decide +kernel))

/-- **`Vec`'s computation rules are among the equations it installs**, and each holds a literal:
the index of its constructor's result. -/
theorem vec_iota : vecDecl.iotaRules.length = 2 ∧
    ∀ df ∈ vecDecl.iotaRules, df ∈ blockEqns vecDecl false ∧ df.lhs.noLit = false := by
  have h : vecDecl.iotaRules.all (fun df => df.lhs.noLit == false) = true := by decide +kernel
  refine ⟨by decide +kernel, fun df hdf =>
    ⟨by rw [blockEqns_false]; exact List.mem_append_left _ hdf, ?_⟩⟩
  simpa using List.all_eq_true.mp h df hdf

/-! ## Refused without the extensions -/

/-- **`Vec` is refused by the core check** in every environment whose records and equations hold
no literal: `Vec.nil`'s index `0` would be typed there. -/
theorem vec_core_refused {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {s : DefinitionSafety} (inEnv : InductDecl → Prop)
    (hE : ∀ c ci, E.lookup c = some ci → ci.noLit = true)
    (heqs : ∀ df, eqs df → df.noLit = true) :
    ¬ Block.WF (typedJ false pg E eqs s) inEnv
      (typedJ false pg ((typeInfos vecDecl false).foldl Env.extend E) eqs s) vecDecl := by
  intro hwf
  have hET : ∀ c ci, ((typeInfos vecDecl false).foldl Env.extend E).lookup c = some ci →
      ci.noLit = true := by
    intro c ci h
    rcases Env.lookup_foldl_extend h with ⟨hm, -⟩ | h'
    · exact List.all_eq_true.mp
        (by decide +kernel : (typeInfos vecDecl false).all ConstInfo.noLit = true) ci hm
    · exact hE c ci h'
  obtain ⟨-, -, -, -, hc⟩ := hwf
  obtain ⟨-, ⟨hnil, -⟩, -⟩ := hc (0, nilCtor) (by rw [vecDecl_ctors]; simp)
  have h := (TypedDefEq.noLit_core hET heqs hnil rfl).1
  exact absurd h (by decide)

/-- **`Vec` is refused by the core check in the signature** that admits it with the
extensions. -/
theorem vec_core_refused_sig (pg : ProjGuardPolicy) :
    ¬ Block.WF (typedJ false pg vecSig natEqs .safe) (InEnvOf vecSig natEqs .safe)
      (typedJ false pg vecEnvT natEqs .safe) vecDecl :=
  vec_core_refused _ vecSig_noLit natEqs_noLit

/-! ## What inference lacks -/

/-- `@HAdd.hAdd Nat Nat Nat`, the head of the index `n + 1`. -/
def hAddNat : Expr :=
  .app (.app (.app (.const `HAdd.hAdd [.zero, .zero, .zero]) (.const natName []))
    (.const natName [])) (.const natName [])

/-- Inference types `@HAdd.hAdd Nat Nat Nat` at no fuel: its third argument's slot is an
`outParam Type`, and the type inference computes for `Nat` is `Type`, equal to it only by
unfolding `outParam`. Fuel beyond the term's depth changes nothing. -/
theorem hAddNat_not_inferred : ∀ fuel,
    infer true vecEnvT 0 .safe fuel (consCtx.map .cdecl) hAddNat = none
  | 0 | 1 | 2 | 3 => by rw [vecEnvT_eq]; decide +kernel
  | n + 4 => by
    rw [show infer true vecEnvT 0 .safe (n + 4) (consCtx.map .cdecl) hAddNat =
      infer true vecEnvT 0 .safe 4 (consCtx.map .cdecl) hAddNat from rfl, vecEnvT_eq]
    decide +kernel

/-- **Inference types the index `n + 1` at no fuel**, though it has type `Nat`
(`natSuccIdx_typed`). -/
theorem natSuccIdx_not_inferred (fuel : Nat) :
    infer true vecEnvT 0 .safe fuel (consCtx.map .cdecl) (natSuccIdx 2) = none :=
  infer_app_none (infer_app_none (infer_app_none hAddNat_not_inferred _) _) _ fuel

/-- **The check by inference refuses `Vec` at every fuel**, which the specification admits
(`admit_vec`): a passing check would type `Vec.cons`'s index by inference. -/
theorem vec_checkB_refused (fuel : Nat) :
    Block.checkB true vecSig vecEnvT .safe fuel vecDecl = false := by
  cases hc : Block.checkB true vecSig vecEnvT .safe fuel vecDecl with
  | false => rfl
  | true =>
    unfold Block.checkB at hc
    split at hc
    · next cs csT hb =>
      rw [Bool.and_eq_true] at hc
      have hwf := Block.blockClaims_wf hb (J := Judgment.ofList cs)
        (JT := fun U Γ e e' A => checkClaim true vecEnvT .safe fuel (U, Γ, e, e', A) = true)
        (fun ⟨_, _, _, _, _⟩ h => h) (fun ⟨_, _, _, _, _⟩ h => List.all_eq_true.mp hc.2 _ h)
        (fun _ => True)
      obtain ⟨-, -, -, -, hct⟩ := hwf
      obtain ⟨-, ⟨h, -⟩, -⟩ := hct (0, consCtor) (by rw [vecDecl_ctors]; simp)
      simp only [Judgment.HasType, checkClaim, Bool.and_eq_true, decide_eq_true_eq] at h
      have hi : infer true vecEnvT 0 .safe fuel (consCtx.map .cdecl) (natSuccIdx 2) =
          some (.const natName []) := h.2
      rw [natSuccIdx_not_inferred] at hi
      cases hi
    · cases hc

end Mettapedia.Languages.Lean.Spec.VecControls
