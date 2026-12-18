module

public import Mettapedia.Languages.Lean.Spec.AdmissionControls

/-!
# Literals in a block: what the core check reads

A block is the specification's: its terms may carry literals, which have no lean4lean erasure.
Where a literal sits decides what the core check (the extensions off) says.

* **In a part no construction reads, a literal changes nothing.** The declared type of an
  auxiliary type former and the parameter binders of its constructors are read neither by the
  check nor by the records and equations a block installs (`Block.WF.strip_iff`,
  `Block.blockInfos_strip`). `auxLitDecl`, `inductive T | mk` with an auxiliary type former over
  `Bool` whose declared type and one of whose constructors' parameter binders are
  `(fun _ : Nat => Type) 1` (`litType`), passes the core check after `Bool`
  (`auxLitDecl_core_wf`) and is admitted there (`admit_auxLit`); it installs exactly the records
  and equations of the same block without the literal (`auxLitDecl_records`,
  `auxLitDecl_eqns`), every record's type a lean4lean term (`auxLitDecl_records_images`).
* **In an installed part, a literal is refused by the core check.** `litTypeDecl`, a declared
  type former of type `litType`, is refused by the core check in every environment that has an
  erasure (`litTypeDecl_core_refused`): the check over the core judgment holds only of blocks whose
  stripped form lies in the image of `ofV` (`blockWF_core_iff`), and `litTypeDecl` is its own stripped form
  and has no erasure (`litTypeDecl_toV`).
* Lean's kernel checks a block's types as terms of its own expressions, literals included: the
  constructor of an indexed family whose result index is `n + 1`, as elaborated, contains the raw
  numeral `1` (`vecConsType`), which has no erasure (`vecConsType_toV`).
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean
open Block

/-- `(fun _ : Nat => Type) 1`: a type, with the extensions, that mentions the literal `1`. -/
def litType : Expr := .app (.lam (.const natName []) (.sort (.succ .zero))) (.lit (.natVal 1))

theorem litType_toV : toV litType = none := rfl

/-! ## A literal where no construction reads it -/

/-- `inductive T | mk`, with an auxiliary type former `T.aux` whose container is `Bool` and whose
declared type is `aux`, and whose constructor `Bool.false` has the parameter binders `ps`. -/
def auxBlock (aux : Expr) (ps : List Expr) : InductDecl where
  uvars := 0
  params := []
  types := [{ name := `T, type := .sort (.succ .zero), indices := [], level := .succ .zero,
              ctors := [⟨`T.mk, [], [], []⟩] },
            { name := `T.aux, type := aux, indices := [], level := .succ .zero,
              ctors := [⟨`Bool.false, ps, [], []⟩, ⟨`Bool.true, [], [], []⟩],
              container := some ⟨`Bool, [], []⟩ }]

/-- The block with the literal in the declared type of its auxiliary type former and in a
parameter binder of one of its constructors. -/
abbrev auxLitDecl : InductDecl := auxBlock litType [litType]

/-- The same block without the literal. -/
abbrev auxDecl : InductDecl := auxBlock (.sort (.succ .zero)) []

theorem auxLitDecl_toV : InductDecl.toV auxLitDecl = none := rfl

/-- The names it installs: `T`, `T.mk`, and the recursors `T.rec` and `T.rec_1`. -/
theorem auxLitDecl_names :
    (blockInfos auxLitDecl false).map ConstInfo.name = [`T, `T.mk, `T.rec, .str `T s!"rec_{1}"] :=
  rfl

theorem auxLitDecl_nodup : ((blockInfos auxLitDecl false).map ConstInfo.name).Nodup := by
  rw [auxLitDecl_names]
  simp
  constructor <;> (simp only [String.ext_iff, String.toList_append]; decide)

theorem auxLitDecl_fresh : ∀ ci ∈ blockInfos auxLitDecl false, boolEnv.lookup ci.name = none := by
  intro ci hci
  have hn : ci.name ∈ [`T, `T.mk, `T.rec, .str `T s!"rec_{1}"] := by
    rw [← auxLitDecl_names]; exact List.mem_map_of_mem hci
  rw [boolEnv, Env.lookup_foldl_extend_of_not_mem]
  · rfl
  · rw [twoCtor_names]
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
    rcases hn with h | h | h | h <;> rw [h] <;> simp [recName]

theorem bool_nodup : ((blockInfos boolDecl false).map ConstInfo.name).Nodup := by
  rw [twoCtor_names]; exact bool_names_nodup

/-- `Bool`'s constructors, as `Bool`'s environment records them. -/
theorem boolEnv_lookup_ctor (c : Constructor) (hc : c ∈ [⟨`Bool.false, [], [], []⟩, ⟨`Bool.true, [], [], []⟩]) :
    boolEnv.lookup c.name = some (ctorInfo boolDecl false 0 c) ∧
      ctorInfo boolDecl false 0 c ∈ blockInfos boolDecl false := by
  have hm : ctorInfo boolDecl false 0 c ∈ blockInfos boolDecl false :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
      (f := fun p : Nat × Constructor => ctorInfo boolDecl false p.1 p.2) (a := (0, c))
      (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
        rcases hc with rfl | rfl <;> simp [twoCtorDecl, InductDecl.ctors, InductDecl.norig])))
  exact ⟨Env.lookup_foldl_extend_of_mem (E := Env.empty) bool_nodup hm, hm⟩

/-- **The block with the literal where no construction reads it passes the core check** after
`Bool`. -/
theorem auxLitDecl_core_wf (pg : ProjGuardPolicy) :
    Block.WF (typedJ false pg boolEnv boolEqs .safe) (InEnvOf boolEnv boolEqs .safe)
      (typedJ false pg ((typeInfos auxLitDecl false).foldl Env.extend boolEnv) boolEqs .safe)
      auxLitDecl := by
  have hfT : ∀ ci ∈ typeInfos auxLitDecl false, boolEnv.lookup ci.name = none :=
    fun ci hci => auxLitDecl_fresh ci (typeInfos_sublist _ _ ci hci)
  have hndT : ((typeInfos auxLitDecl false).map ConstInfo.name).Nodup :=
    Block.typeInfos_nodup auxLitDecl_nodup
  have hle := Env.LE.foldl_extend hfT hndT
  refine ⟨by decide, fun ty hty => ?_, trivial, fun ty hty => ?_, fun dc hdc => ?_⟩
  · simp only [auxBlock, InductDecl.norig, List.takeWhile_cons, List.takeWhile_nil] at hty
    simp at hty
    subst hty
    rfl
  · simp only [auxBlock, List.mem_cons, List.mem_nil_iff, or_false] at hty
    rcases hty with rfl | rfl
    · exact ⟨succ_zero_wf, succ_zero_equiv, trivial,
        ⟨_, TypedDefEq.sortDF succ_zero_wf succ_zero_wf succ_zero_equiv⟩⟩
    · refine ⟨succ_zero_wf, succ_zero_equiv, trivial, ⟨(fun _ h => nomatch h), ?_,
        ⟨boolDecl, 0, _, boolEnv_inEnvOf, by decide, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
      exact TypedDefEq.constDF (ls := []) (ls' := []) boolEnv_lookup_Bool
        ⟨(fun h => nomatch h), (fun h => nomatch h)⟩ succ_zero_wf (fun _ h => nomatch h)
        (fun _ h => nomatch h) rfl .nil
  · simp only [auxBlock, InductDecl.ctors, List.zipIdx_cons, List.zipIdx_nil,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hdc
    rcases hdc with rfl | rfl | rfl
    · have hmem : typeInfo auxLitDecl false
          { name := `T, type := .sort (.succ .zero), indices := [], level := .succ .zero,
            ctors := [⟨`T.mk, [], [], []⟩] } ∈ typeInfos auxLitDecl false :=
        List.mem_singleton_self _
      refine ⟨trivial, trivial, (fun _ h => nomatch h), trivial, ⟨.succ .zero, ?_⟩⟩
      exact TypedDefEq.constDF (ls := []) (ls' := []) (Env.lookup_extend_self _ _)
        (blockInfos_allowed _ false _ (typeInfos_sublist _ false _ hmem)) succ_zero_wf
        (fun _ h => nomatch h) (fun _ h => nomatch h) rfl .nil
    all_goals
      refine ⟨trivial, trivial, (fun _ h => nomatch h), ?_⟩
      first
      | obtain ⟨hl, hm⟩ := boolEnv_lookup_ctor ⟨`Bool.false, [], [], []⟩ (by simp)
        exact TypedDefEq.constDF (ls := []) (ls' := []) (hle.lookup hl)
          (blockInfos_allowed _ false _ hm) (fun _ h => nomatch h) (fun _ h => nomatch h)
          (fun _ h => nomatch h) rfl .nil
      | obtain ⟨hl, hm⟩ := boolEnv_lookup_ctor ⟨`Bool.true, [], [], []⟩ (by simp)
        exact TypedDefEq.constDF (ls := []) (ls' := []) (hle.lookup hl)
          (blockInfos_allowed _ false _ hm) (fun _ h => nomatch h) (fun _ h => nomatch h)
          (fun _ h => nomatch h) rfl .nil

/-- **It is admitted after `Bool`**, with the extensions off. -/
theorem admit_auxLit (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep false pg policy (boolEnv, boolEqs)
      ((blockInfos auxLitDecl false).foldl Env.extend boolEnv,
        fun df => boolEqs df ∨ df ∈ blockEqns auxLitDecl false) :=
  .addInductive false auxLitDecl (fun h => nomatch h)
    (fun ci hci => by
      have hn : ci.name ∈ [`T, `T.mk, `T.rec, .str `T s!"rec_{1}"] := by
        rw [← auxLitDecl_names]; exact List.mem_map_of_mem hci
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
      rcases hn with h | h | h | h <;> rw [h] <;>
        simp [isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName])
    auxLitDecl_fresh auxLitDecl_nodup (auxLitDecl_core_wf pg)

/-- **It installs the records of the block without the literal.** -/
theorem auxLitDecl_records : blockInfos auxLitDecl false = blockInfos auxDecl false := rfl

/-- **And its equations.** -/
theorem auxLitDecl_eqns : blockEqns auxLitDecl false = blockEqns auxDecl false := rfl

/-- **The type of every record it installs is a lean4lean term.** -/
theorem auxLitDecl_records_images :
    ∀ ci ∈ blockInfos auxLitDecl false, ∃ v : VExpr, ci.type = ofV v := by
  intro ci hci
  rw [← blockInfos_strip, show auxLitDecl.strip = InductDecl.ofV auxLitDecl.strip.eraseV from rfl]
    at hci
  obtain ⟨v, hv, -⟩ := blockInfos_consts_ofV _ false ci hci
  exact ⟨v, hv⟩

/-! ## A literal where the block installs it -/

/-- `inductive T : (fun _ : Nat => Type) 1 | mk`: the literal in the type of a declared type former,
which the block installs. -/
def litTypeDecl : InductDecl where
  uvars := 0
  params := []
  types := [{ name := `T, type := litType, indices := [], level := .succ .zero,
              ctors := [⟨`T.mk, [], [], []⟩] }]

theorem litTypeDecl_toV : InductDecl.toV litTypeDecl = none := rfl

/-- **The core check refuses a literal where the block installs it**, in every environment that
has an erasure. -/
theorem litTypeDecl_core_refused {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {venv : VEnv} (he : IsErasure E eqs .safe venv)
    (hfresh : ∀ ci ∈ typeInfos litTypeDecl false, E.lookup ci.name = none) :
    ¬ Block.WF (typedJ false pg E eqs .safe) (InEnvOf E eqs .safe)
      (typedJ false pg ((typeInfos litTypeDecl false).foldl Env.extend E) eqs .safe)
      litTypeDecl := by
  intro h
  obtain ⟨v, hv, -⟩ := (blockWF_core_iff (isUnsafe := false) he hfresh (by decide)).mp h
  have h1 : InductDecl.toV litTypeDecl.strip = some v := by rw [hv]; exact InductDecl.toV_ofV v
  have h2 : InductDecl.toV litTypeDecl.strip = none := rfl
  rw [h2] at h1
  cases h1

/-! ## A constructor type the kernel accepts with a literal -/

/-- `n + 1` over `Nat`, as elaborated, at the bound variable `n`:
`@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat 1 (instOfNatNat 1))`. -/
def natSuccIdx (n : Nat) : Expr :=
  .app (.app (.app (.app (.app (.app (.const `HAdd.hAdd [.zero, .zero, .zero]) (.const natName []))
    (.const natName [])) (.const natName []))
    (.app (.app (.const `instHAdd [.zero]) (.const natName [])) (.const `instAddNat [])))
    (.bvar n))
    (.app (.app (.app (.const `OfNat.ofNat [.zero]) (.const natName [])) (.lit (.natVal 1)))
      (.app (.const `instOfNatNat []) (.lit (.natVal 1))))

/-- The constructor `Vec.cons` of `inductive Vec (α : Type) : Nat → Type`, as elaborated:
`{α : Type} → {n : Nat} → α → Vec α n → Vec α (n + 1)`. -/
def vecConsType : Expr :=
  .forallE (.sort (.succ .zero))
    (.forallE (.const natName [])
      (.forallE (.bvar 1)
        (.forallE (.app (.app (.const `Vec []) (.bvar 2)) (.bvar 1))
          (.app (.app (.const `Vec []) (.bvar 3)) (natSuccIdx 2)))))

/-- The elaborated constructor type has no erasure: it contains raw numerals. -/
theorem vecConsType_toV : toV vecConsType = none := rfl

end Mettapedia.Languages.Lean.Spec
