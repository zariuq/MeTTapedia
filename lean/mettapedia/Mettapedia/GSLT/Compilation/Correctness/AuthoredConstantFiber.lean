module

public import Mettapedia.GSLT.Compilation.Correctness.ConstantFiberCollections

-- Expose core Prelude and List.filterM/Impl internals so `decide +kernel` reduces
-- `SharedJudgments.read` on concrete LBNF module trees in `module` mode.
import all Init.Prelude
import all Init.Data.List.Control
import all Init.Data.List.Impl

/-!
# Single-decoder constant-fiber projection from live `SharedJudgments.Reading`

Projects a constant-fiber `DependentJudgments.Language` directly from the single live
`SharedJudgments.Reading files` into a `FamilyFormation.ElaboratedFamily` over
`ParametricDecode.Declarations`, running the exact same `FamilyFormation.programOf` /
`FamilyFormation.DerivesOf` engine with zero duplicate decoding and zero duplicate elaboration.

## Scope

* `r : SharedJudgments.Reading files` already carries `r.found : SharedJudgments.read files = .ok r`.
* `ConstantFiberLanguage r.language` is a purely syntactic, computable check on `r.language`:
  every non-collection registered profile is either a 0-ary `Type`-sorted base sort or a
  monomorphic first-order constructor over base sorts and `CollRegistered` collections; every
  judgment telescope is constant-fiber; and every inference has a constant-fiber telescope,
  splice-free first-order conclusion mentioning all formal parameters, and constant-fiber
  `Condition` premises (`claim`, `fresh`, `assuming`).
* `DeclaredOnly (CollRegistered r.language) P.decls q` restricts queries to declared splice-free
  first-order judgments over registered collections and ambient contexts of registered first-order
  sorts, over `emptyFrame P.decls`.
* The main theorem `authored_constantFiber_sharedEndpoint_iff` shows that the single
  `FamilyFormation` engine agrees with the live `SharedJudgments.Reading` evaluator (`program`,
  `Derives`, `check`, `accepts`) on constant-fiber languages through the live projection
  `projectConstantFiber`. It does **not** relate packages decoded by the separate legacy
  `ParametricAssembly` decoder to this projection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredConstantFiber

open Mettapedia.OSLF
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.BindingSignatureEmbedding
open Mettapedia.GSLT.Compilation.Correctness.ParametricSource
  (objects constructors relations arities ParameterTerms)
open Mettapedia.GSLT.Compilation.Correctness.HypotheticalJudgments (JudgmentAt HypotheticalPremise)
open Mettapedia.GSLT.Compilation.Correctness.PremiseValues (Item)
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
  (Declaration Call Request Inference Condition)
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames
  (collTyName collNilName collConsName collTy collNil collCons collLit
   collTyProfile collNilProfile collConsProfile collOf? collOf?_eq_some
   unfoldCollLit unfoldCollLit_eq)
open Mettapedia.GSLT.Compilation.Correctness.ConstantFiberCollections
  (DJLanguage Sig ConstantFiberFoldNames cfFoldTypes baseSchemes emptyFrame canonicalInterpretation
   CollRegistered FirstOrderSortExpr FirstOrderSort SpliceFreeTerm SpliceFreeArgs
   SpliceFreePattern SpliceFreePatternArgs FormalFrame embedFold embedFoldArgs embedPattern
   embedPatternArgs FormalOccurs ArgsFormalOccurs DeclaredOnlyCall DeclaredOnly
   DeclaredOnlyPatternCall judgmentFieldSorts JudgmentAligned RegisteredConstantFiber
   ctorFieldSorts ctorResultSort translateCall translateRequest embedPatternCall
   ConditionMatches RuleAlignedOf ConstantFiberAlignedOf constantFiber_sharedEndpointOf_iff)

/-! ## Section 1: `SortInstantiation` identity on `Empty` parameters -/

section EmptySortInstantiation

private theorem sigMor_ext {S T : Binding.Signature} {F G : SigMor S T}
    (hs : F.sortMap = G.sortMap)
    (ho : ∀ (t : S.Srt) (op : S.Op t), HEq (F.opMap op) (G.opMap op)) : F = G := by
  rcases F with ⟨sm1, om1, ca1⟩
  rcases G with ⟨sm2, om2, ca2⟩
  simp only at hs ho
  subst hs
  have hom : @om1 = @om2 := by
    funext t op
    exact eq_of_heq (ho t op)
  subst hom
  rfl

private theorem op_heq {H : Sorts} {cs : Schemes H Constructor}
    {t₁ t₂ : Ty H Empty} (ht : t₁ = t₂)
    {o₁ o₂ : Constructor.Operator cs Empty} (ho : o₁ = o₂)
    {h₁ : o₁.result = t₁} {h₂ : o₂.result = t₂} :
    HEq (⟨o₁, h₁⟩ : (Constructor.signature cs Empty).Op t₁)
        (⟨o₂, h₂⟩ : (Constructor.signature cs Empty).Op t₂) := by
  subst ht; subst ho; rfl

private theorem operator_change_param {H : Sorts} {cs : Schemes H Constructor}
    (o : Constructor.Operator cs Empty) : o.change Ty.param = o := by
  cases o <;> simp [Constructor.Operator.change]

private theorem ctorChange_param_eq_ident {H : Sorts} (cs : Schemes H Constructor) :
    Constructor.change cs (Ty.param (H := H) (V := Empty)) =
      SigMor.ident (Constructor.signature cs Empty) := by
  apply sigMor_ext
  · funext s; exact Ty.subst_id s
  · intro t ⟨o, ho⟩
    exact op_heq (Ty.subst_id t) (operator_change_param o)

private theorem mapDeclaration_ident {S : Binding.Signature} {V : Type}
    (decl : V → MetaArity S) :
    (SigMor.ident S).toDerived.mapDeclaration decl = decl := by
  funext v
  rcases h : decl v with ⟨bs, t⟩
  simp [DerivedSigMor.mapDeclaration, h]

private theorem withFamily_ident {S : Binding.Signature} {V : Type}
    (decl : V → MetaArity S) :
    HEq ((SigMor.ident S).withFamily decl)
      (SigMor.ident (ContextualFamily.signature S decl)) := by
  have hD : (SigMor.ident S).toDerived.mapDeclaration decl = decl := mapDeclaration_ident decl
  have op_inl_heq : ∀ {d₁ d₂ : V → MetaArity S} (hd : d₁ = d₂) {t : S.Srt} (x : S.Op t),
      HEq (Sum.inl x : (ContextualFamily.signature S d₂).Op t)
          (Sum.inl x : (ContextualFamily.signature S d₁).Op t) := by
    intro d₁ d₂ hd t x; subst hd; rfl
  have op_inr_heq : ∀ {d₁ d₂ : V → MetaArity S} (hd : d₁ = d₂) (v : V),
      HEq (Sum.inr (ContextualFamily.Operator.mk v) : (ContextualFamily.signature S d₂).Op (d₂ v).2)
          (Sum.inr (ContextualFamily.Operator.mk v) : (ContextualFamily.signature S d₁).Op (d₁ v).2) := by
    intro d₁ d₂ hd v; subst hd; rfl
  have aux : ∀ (decl' : V → MetaArity S) (h : decl' = decl)
      (F : SigMor (ContextualFamily.signature S decl) (ContextualFamily.signature S decl')),
      F.sortMap = id →
      (∀ t (op : (ContextualFamily.signature S decl).Op t), HEq (F.opMap op) op) →
      HEq F (SigMor.ident (ContextualFamily.signature S decl)) := by
    intro decl' h F hs ho
    subst h
    exact heq_of_eq (sigMor_ext hs ho)
  refine aux _ hD _ rfl ?_
  intro t op
  cases op with
  | inl o => exact op_inl_heq hD.symm o
  | inr m => rcases m with ⟨v⟩; exact op_inr_heq hD.symm v

private theorem var_zero_heq {A : Type} {Γ₁ Γ₂ : List A} (h : Γ₁ = Γ₂) {s : A} :
    HEq (Var.zero : Var (s :: Γ₁) s) (Var.zero : Var (s :: Γ₂) s) := by
  subst h; rfl

private theorem var_succ_heq {A : Type} {Γ₁ Γ₂ : List A} (h : Γ₁ = Γ₂) {a s : A}
    {v₁ : Var Γ₁ s} {v₂ : Var Γ₂ s} (hv : HEq v₁ v₂) :
    HEq (Var.succ v₁ : Var (a :: Γ₁) s) (Var.succ v₂ : Var (a :: Γ₂) s) := by
  subst h; cases eq_of_heq hv; rfl

private theorem castArgsArity_heq {T : Binding.Signature} {as bs : List (MetaArity T)}
    {Γ : Ctx T} (h : as = bs) (args : Args T as Γ) :
    HEq (castArgsArity h args) args := by
  subst h; rfl

private theorem mapVar_id_eq {A : Type} {Γ : List A} {s : A} (v : Var Γ s) :
    HEq (mapVar (id : A → A) s v) v := by
  induction v with
  | zero => exact var_zero_heq (List.map_id _)
  | succ _ ih => exact var_succ_heq (List.map_id _) ih

private theorem change_empty_frame {H : Sorts} (cs : Schemes H Constructor) (rs : Schemes H Relation)
    (B : Frame (Constructor.signature cs Empty)) (σ : Empty → Ty H Empty) :
    (SortInstantiation.change cs rs σ).frame B = B := by
  have hσ : σ = Ty.param := funext fun x => x.elim
  subst hσ
  change Frame.mk B.Names ((Constructor.change cs Ty.param).toDerived.mapDeclaration B.arity) = B
  rw [ctorChange_param_eq_ident cs, mapDeclaration_ident B.arity]

private theorem atContext_empty_heq {H : Sorts} {cs : Schemes H Constructor} {rs : Schemes H Relation}
    {B : Frame (Constructor.signature cs Empty)} (σ : Empty → Ty H Empty)
    {Γ : List (Ty H Empty)} (j : JudgmentAt (SortInstantiation.arities cs rs Empty) B Γ) :
    HEq (SortInstantiation.atContext (cs := cs) (rs := rs) σ j) j := by
  have hσ : σ = Ty.param := funext fun x => x.elim
  subst hσ
  have hStrict : ∀ (F : SigMor (Constructor.signature cs Empty) (Constructor.signature cs Empty))
      (hd : Occurrence rs Empty → Occurrence rs Empty)
      (carries : ∀ o, mapArities F.sortMap (SortInstantiation.arities cs rs Empty o) =
        SortInstantiation.arities cs rs Empty (hd o)),
      F = SigMor.ident (Constructor.signature cs Empty) →
      hd = id →
      HEq (JudgmentAt.mk
            ((TheoryMaps.JudgmentMap.strict F hd carries).judgment (SortInstantiation.contextual j)).head
            ((TheoryMaps.JudgmentMap.strict F hd carries).judgment (SortInstantiation.contextual j)).arguments)
          j := by
    intro F hd carries hFeq hHdeq
    subst hFeq; subst hHdeq
    rw [TheoryMaps.JudgmentMap.strict_judgment]
    have hD : (SigMor.ident (Constructor.signature cs Empty)).toDerived.mapDeclaration B.arity = B.arity :=
      mapDeclaration_ident B.arity
    have hW := withFamily_ident B.arity
    have hAux : ∀ (decl' : B.Names → MetaArity (Constructor.signature cs Empty))
        (hDeq : decl' = B.arity)
        (G : SigMor (ContextualFamily.signature (Constructor.signature cs Empty) B.arity)
          (ContextualFamily.signature (Constructor.signature cs Empty) decl'))
        (hG : HEq G (SigMor.ident (ContextualFamily.signature (Constructor.signature cs Empty) B.arity)))
        (hSm : G.sortMap = id)
        (car : mapArities G.sortMap (SortInstantiation.arities cs rs Empty j.head) =
          SortInstantiation.arities cs rs Empty j.head),
        HEq (JudgmentAt.mk (arity := SortInstantiation.arities cs rs Empty)
              (F := Frame.mk B.Names decl') (Γ := Γ.map G.sortMap)
              j.head
              (castArgsArity (T := ContextualFamily.signature (Constructor.signature cs Empty) decl') car
                (Binding.mapArgs G (mapVar G.sortMap) j.arguments))) j := by
      intro decl' hDeq G hG hSm car
      subst hDeq
      cases eq_of_heq hG
      have hGid : Γ.map id = Γ := List.map_id Γ
      have hSub : ∀ (Γ' : List (Ty H Empty)) (hEq : Γ' = Γ)
          (ν : VarMap (id : Ty H Empty → Ty H Empty) Γ Γ')
          (hν : ∀ s (v : Var Γ s), HEq (ν s v) v),
          HEq (JudgmentAt.mk (arity := SortInstantiation.arities cs rs Empty) (F := B) (Γ := Γ')
                j.head
                (castArgsArity (T := ContextualFamily.signature (Constructor.signature cs Empty) B.arity) car
                  (Binding.mapArgs (SigMor.ident _) ν j.arguments))) j := by
        intro Γ' hEq ν hν
        subst hEq
        have hνId : ν = fun _ v => v := by
          funext s v; exact eq_of_heq (hν s v)
        subst hνId
        rw [Binding.mapArgs_ident, Binding.renameArgs_id]
        have hCastEq :
            castArgsArity (T := ContextualFamily.signature (Constructor.signature cs Empty) B.arity)
              car
              (castArgsArity (T := ContextualFamily.signature (Constructor.signature cs Empty) B.arity)
                (Binding.mapArities_id (SortInstantiation.arities cs rs Empty j.head)).symm
                j.arguments) = j.arguments := by
          apply eq_of_heq
          exact (castArgsArity_heq car _).trans (castArgsArity_heq _ j.arguments)
        rw [hCastEq]
      exact hSub _ hGid (mapVar id) (fun _ v => mapVar_id_eq v)
    exact hAux _ hD _ hW rfl (carries j.head)
  exact hStrict (Constructor.change cs Ty.param) (Occurrence.subst Ty.param)
    (fun o => (Occurrence.arity_subst Relation.fields Ty.param o).symm)
    (ctorChange_param_eq_ident cs) (funext Occurrence.subst_id)

private theorem atContext_empty {H : Sorts} {cs : Schemes H Constructor} {rs : Schemes H Relation}
    {B : Frame (Constructor.signature cs Empty)} (σ : Empty → Ty H Empty)
    (j : JudgmentAt (SortInstantiation.arities cs rs Empty) B []) :
    (change_empty_frame cs rs B σ) ▸ SortInstantiation.atContext (cs := cs) (rs := rs) σ j = j := by
  apply eq_of_heq
  have hCast : ∀ {F₁ F₂ : Frame (Constructor.signature cs Empty)} (h : F₁ = F₂)
      (x : JudgmentAt (SortInstantiation.arities cs rs Empty) F₁ []),
      HEq (h ▸ x : JudgmentAt (SortInstantiation.arities cs rs Empty) F₂ []) x := by
    intro F₁ F₂ h x; subst h; rfl
  exact (hCast (change_empty_frame cs rs B σ) _).trans (atContext_empty_heq σ j)

private theorem under_empty {H : Sorts} {cs : Schemes H Constructor} {rs : Schemes H Relation}
    {B : Frame (Constructor.signature cs Empty)} (σ : Empty → Ty H Empty)
    (hp : HypotheticalPremise (SortInstantiation.arities cs rs Empty) B []) :
    (change_empty_frame cs rs B σ) ▸ SortInstantiation.under (cs := cs) (rs := rs) σ hp = hp := by
  have hσ : σ = Ty.param := funext fun x => x.elim
  subst hσ
  have hTyId : Ty.subst (H := H) (V := Empty) Ty.param = id := funext Ty.subst_id
  have hCast : ∀ {F₁ F₂ : Frame (Constructor.signature cs Empty)} (h : F₁ = F₂)
      (x : HypotheticalPremise (SortInstantiation.arities cs rs Empty) F₁ []),
      HEq (h ▸ x : HypotheticalPremise (SortInstantiation.arities cs rs Empty) F₂ []) x := by
    intro F₁ F₂ h x; subst h; rfl
  apply eq_of_heq
  refine (hCast (change_empty_frame cs rs B Ty.param) _).trans ?_
  rcases hp with ⟨bs, hs, goal⟩
  have hBs : bs.map (Ty.subst Ty.param) = bs := by rw [hTyId, List.map_id]
  have hF : (SortInstantiation.change cs rs Ty.param).frame B = B :=
    change_empty_frame cs rs B Ty.param
  have hScope : ∀ (j : JudgmentAt (SortInstantiation.arities cs rs Empty) B (bs ++ [])),
      HEq ((List.map_append (f := Ty.subst Ty.param) (l₁ := bs) (l₂ := [])) ▸
        SortInstantiation.atContext (cs := cs) (rs := rs) Ty.param j) j := by
    intro j
    have hEqRec : ∀ {xs ys : List (Ty H Empty)} (e : xs = ys)
        (k : JudgmentAt (SortInstantiation.arities cs rs Empty)
          ((SortInstantiation.change cs rs Ty.param).frame B) xs),
        HEq (e ▸ k : JudgmentAt (SortInstantiation.arities cs rs Empty)
          ((SortInstantiation.change cs rs Ty.param).frame B) ys) k := by
      intro xs ys e k; subst e; rfl
    exact (hEqRec _ _).trans (atContext_empty_heq Ty.param j)
  have hMk : ∀ (F' : Frame (Constructor.signature cs Empty)) (hFeq : F' = B)
      (bs' : List (Ty H Empty)) (hBseq : bs' = bs)
      (hs' : List (JudgmentAt (SortInstantiation.arities cs rs Empty) F' (bs' ++ [])))
      (g' : JudgmentAt (SortInstantiation.arities cs rs Empty) F' (bs' ++ []))
      (hHs : HEq hs' hs) (hG : HEq g' goal),
      HEq (HypotheticalPremise.mk (arity := SortInstantiation.arities cs rs Empty)
            (F := F') (Γ := []) bs' hs' g')
          (HypotheticalPremise.mk (arity := SortInstantiation.arities cs rs Empty)
            (F := B) (Γ := []) bs hs goal) := by
    intro F' hFeq bs' hBseq hs' g' hHs hG
    subst hFeq; subst hBseq
    cases eq_of_heq hHs; cases eq_of_heq hG; rfl
  refine hMk _ hF _ hBs _ _ ?_ (hScope goal)
  have hList : ∀ (F' : Frame (Constructor.signature cs Empty)) (hFeq : F' = B)
      (bs' : List (Ty H Empty)) (hBseq : bs' = bs)
      (f : JudgmentAt (SortInstantiation.arities cs rs Empty) B (bs ++ []) →
           JudgmentAt (SortInstantiation.arities cs rs Empty) F' (bs' ++ [])),
      (∀ x, HEq (f x) x) → HEq (hs.map f) hs := by
    intro F' hFeq bs' hBseq f hf
    subst hFeq; subst hBseq
    have hfId : f = id := funext fun x => eq_of_heq (hf x)
    rw [hfId, List.map_id]
  exact hList _ hF _ hBs _ hScope

end EmptySortInstantiation

/-! ## Section 2: Computable constant-fiber sort, context, constructor, and judgment projection -/

section SignatureProjection

/-- Decidable equality on `DependentSignatures.Profile Tower.Head`. -/
def profileEq (p q : DependentSignatures.Profile Tower.Head) : Bool :=
  if h : p.arity = q.arity then
    decide ((h ▸ p.arguments) = q.arguments ∧ (h ▸ p.result) = q.result)
  else false

theorem profileEq_iff (p q : DependentSignatures.Profile Tower.Head) :
    profileEq p q = true ↔ p = q := by
  rcases p with ⟨a1, g1, r1⟩
  rcases q with ⟨a2, g2, r2⟩
  simp only [profileEq]
  split
  · rename_i h; subst h; simp
  · rename_i h; simp [h]

def hasProfileB (L : DJLanguage) (nm : DeclName)
    (p : DependentSignatures.Profile Tower.Head) : Bool :=
  (DependentJudgments.program L.entry).profiles.any fun e => e.1 == nm && profileEq e.2 p

theorem hasProfileB_iff (L : DJLanguage) (nm : DeclName)
    (p : DependentSignatures.Profile Tower.Head) :
    hasProfileB L nm p = true ↔ (nm, p) ∈ (DependentJudgments.program L.entry).profiles := by
  simp only [hasProfileB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, profileEq_iff]
  constructor
  · rintro ⟨⟨n', p'⟩, hMem, rfl, rfl⟩; exact hMem
  · intro hMem; exact ⟨(nm, p), hMem, rfl, rfl⟩

/-- Computable check for `CollRegistered L k`. -/
def collRegisteredB (L : DJLanguage) (k : CollType) : Bool :=
  hasProfileB L (collTyName k) (collTyProfile k) &&
  hasProfileB L (collNilName k) (collNilProfile k) &&
  hasProfileB L (collConsName k) (collConsProfile k)

theorem collRegisteredB_iff (L : DJLanguage) (k : CollType) :
    collRegisteredB L k = true ↔ CollRegistered L k := by
  simp only [collRegisteredB, CollRegistered, Bool.and_eq_true, hasProfileB_iff, and_assoc]

def isCollReservedName (nm : DeclName) : Bool :=
  (collOf? collTyName nm).isSome || (collOf? collNilName nm).isSome || (collOf? collConsName nm).isSome

theorem not_collReserved_ne_nil {nm : DeclName} (h : isCollReservedName nm = false)
    (k : CollType) : nm ≠ collNilName k := by
  intro heq; subst heq
  simp [isCollReservedName] at h

theorem not_collReserved_ne_cons {nm : DeclName} (h : isCollReservedName nm = false)
    (k : CollType) : nm ≠ collConsName k := by
  intro heq; subst heq
  simp [isCollReservedName] at h

def isBaseSortProfile (e : DeclName × DependentSignatures.Profile Tower.Head) : Bool :=
  profileEq e.2 ⟨0, .nil, .head (.sort Tower.zero)⟩ && !isCollReservedName e.1

/-- Base 0-ary `Type`-sorted declaration names in `L`. -/
def sortDecls (L : DJLanguage) : List DeclName :=
  ((DependentJudgments.program L.entry).profiles.filter isBaseSortProfile).map Prod.fst

private theorem sortDecls_mem (L : DJLanguage) (i : Fin (sortDecls L).length) :
    ((sortDecls L).get i, ⟨0, .nil, .head (.sort Tower.zero)⟩) ∈
      (DependentJudgments.program L.entry).profiles := by
  have hIn : (sortDecls L).get i ∈ sortDecls L := List.get_mem _ i
  obtain ⟨⟨nm, p⟩, hFilt, hEq⟩ := List.mem_map.mp hIn
  obtain ⟨hMem, hBase⟩ := List.mem_filter.mp hFilt
  simp only [isBaseSortProfile, Bool.and_eq_true, profileEq_iff] at hBase
  dsimp only at hEq; subst hEq
  rw [← hBase.1]; exact hMem

/-- Kernel-reducible string rendering of a `DeclName` (uses only `Init.Prelude`). -/
def declNameTag : DeclName → String
  | .anonymous => ""
  | .str .anonymous s => s
  | .str p s => declNameTag p ++ "." ++ s
  | .num p n => declNameTag p ++ "." ++ String.ofList (List.replicate n 'n')

/-- Kernel-reducible field name tag for argument index `i`. -/
def mkFieldName (i : Nat) : String :=
  String.ofList ('a' :: List.replicate i 'x')

/-- Injective string tag for each base sort index (uses human-readable `declNameTag` when
distinct, falling back to distinct unary tags otherwise). -/
def sortTag (entries : List DeclName) (i : Fin entries.length) : String :=
  if (entries.map declNameTag).Nodup then declNameTag (entries.get i)
  else String.ofList (List.replicate i.val 's')

theorem sortTag_injective (entries : List DeclName) :
    Function.Injective (sortTag entries) := by
  intro i j h
  unfold sortTag at h
  split at h
  · rename_i hNodup
    have hInj := List.nodup_iff_injective_get.mp hNodup
    have hEq : (⟨i.val, by simp⟩ : Fin (entries.map declNameTag).length) = ⟨j.val, by simp⟩ :=
      hInj (by simpa [List.get_eq_getElem] using h)
    exact Fin.ext (by simpa using congrArg Fin.val hEq)
  · have hLen := congrArg String.length h
    exact Fin.ext (by simpa using hLen)

def findSortByTag (entries : List DeclName) (s : String) : Option (Fin entries.length) :=
  (List.finRange entries.length).find? fun i => sortTag entries i == s

theorem findSortByTag_of_tag (entries : List DeclName) (i : Fin entries.length) :
    findSortByTag entries (sortTag entries i) = some i := by
  cases h : findSortByTag entries (sortTag entries i) with
  | none =>
      have hAll := List.find?_eq_none.mp h i (List.mem_finRange i)
      simp at hAll
  | some j =>
      have hSome := List.find?_some h
      have hEq : sortTag entries j = sortTag entries i := beq_iff_eq.mp hSome
      exact congrArg some (sortTag_injective entries hEq)

/-- Projected `Sorts` table for `L`. -/
def projectedSorts (L : DJLanguage) : Sorts :=
  fun s => (findSortByTag (sortDecls L) s).map fun _ => 0

def sortAt (L : DJLanguage) (i : Fin (sortDecls L).length) : Ty (projectedSorts L) Empty :=
  Ty.con (sortTag (sortDecls L) i) [] (by simp [projectedSorts, findSortByTag_of_tag])

def sortNameOf (L : DJLanguage) : Ty (projectedSorts L) Empty → DeclName
  | ⟨.con s [], _⟩ =>
      match findSortByTag (sortDecls L) s with
      | some i => (sortDecls L).get i
      | none => .anonymous
  | _ => .anonymous

/-- Lift a closed `Ty H Empty` into `Ty H (Parameter [])`. -/
def liftEmptyTy {H : Sorts} (s : Ty H Empty) : Ty H (Parameter []) :=
  s.subst Empty.elim

theorem subst_liftEmptyTy {H : Sorts} (argFn : Parameter [] → Ty H Empty) (s : Ty H Empty) :
    (liftEmptyTy s).subst argFn = s := by
  rw [liftEmptyTy, Ty.subst_comp]
  have : (fun x : Empty => (Empty.elim x : Ty H (Parameter [])).subst argFn) = Ty.param :=
    funext fun x => x.elim
  rw [this, Ty.subst_id]

/-- Decode a closed constant-fiber type term `Tower.Tm n` into `Ty (projectedSorts L) Empty`. -/
def readSortAt (L : DJLanguage) {n : Nat} : Tower.Tm n → Option (Ty (projectedSorts L) Empty)
  | .const nm =>
      ((List.finRange (sortDecls L).length).find? fun i => (sortDecls L).get i == nm).map (sortAt L)
  | .app (.const c) a =>
      match collOf? collTyName c with
      | some k =>
          if collRegisteredB L k then
            (readSortAt L a).map (Ty.collection k)
          else none
      | none => none
  | _ => none

theorem readSortAt_spec {L : DJLanguage} {cs : Schemes (projectedSorts L) Constructor}
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) Empty)}
    (N : ConstantFiberFoldNames (projectedSorts L) Empty cs B)
    (hSortName : N.sortName = sortNameOf L)
    {n : Nat} {t : Tower.Tm n} {s : Ty (projectedSorts L) Empty}
    (hRead : readSortAt L t = some s) :
    FirstOrderSort (CollRegistered L) s ∧ t = liftClosed (cfFoldTypes N s) := by
  induction t generalizing s with
  | const nm =>
      simp only [readSortAt, Option.map_eq_some_iff] at hRead
      obtain ⟨i, hiFind, rfl⟩ := hRead
      have hSome := List.find?_some hiFind
      have hNm : (sortDecls L).get i = nm := beq_iff_eq.mp hSome
      refine ⟨rfl, ?_⟩
      have hFold : cfFoldTypes N (sortAt L i) = .const (N.sortName (sortAt L i)) := by
        unfold cfFoldTypes; rfl
      rw [hFold, hSortName]
      change Tm.const nm = Tm.const (sortNameOf L (sortAt L i))
      simp only [sortAt, Ty.con, List.map_nil, sortNameOf, findSortByTag_of_tag, hNm]
  | app f a _ iha =>
      cases f with
      | const c =>
          simp only [readSortAt] at hRead
          cases hc : collOf? collTyName c with
          | none => rw [hc] at hRead; cases hRead
          | some k =>
              rw [hc] at hRead
              by_cases hReg : collRegisteredB L k = true
              · simp only [hReg, ite_true, Option.map_eq_some_iff] at hRead
                obtain ⟨s', hs', rfl⟩ := hRead
                obtain ⟨hFO', hEq'⟩ := iha hs'
                refine ⟨⟨(collRegisteredB_iff L k).mp hReg, hFO'⟩, ?_⟩
                have hCeq := collOf?_eq_some hc
                subst hCeq
                simp only [Ty.collection, cfFoldTypes, collTy, liftClosed,
                  Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.rename]
                exact congrArg (Tm.app (.const (collTyName k))) hEq'
              · simp [hReg] at hRead
      | _ => simp [readSortAt] at hRead
  | _ => simp [readSortAt] at hRead

/-- Decode a constant-fiber `Tower.Ctx k` into a forward-ordered list of `k` sorts. -/
def readConstantCtx (L : DJLanguage) :
    {k : Nat} → Tower.Ctx k → Option (List (Ty (projectedSorts L) Empty))
  | 0, .nil => some []
  | _ + 1, .snoc Γ A =>
      match readConstantCtx L Γ, readSortAt L A with
      | some rest, some a => some (rest ++ [a])
      | _, _ => none

theorem readConstantCtx_len (L : DJLanguage) {k : Nat} {Γ : Tower.Ctx k}
    {xs : List (Ty (projectedSorts L) Empty)} (hRead : readConstantCtx L Γ = some xs) :
    xs.length = k := by
  induction Γ generalizing xs with
  | nil => cases hRead; rfl
  | snoc Γ A ih =>
      simp only [readConstantCtx] at hRead
      cases h1 : readConstantCtx L Γ with
      | none => rw [h1] at hRead; cases hRead
      | some rest =>
          rw [h1] at hRead
          cases h2 : readSortAt L A with
          | none => rw [h2] at hRead; cases hRead
          | some a =>
              rw [h2] at hRead; cases hRead
              simp [ih h1]

theorem readConstantCtx_spec {L : DJLanguage} {cs : Schemes (projectedSorts L) Constructor}
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) Empty)}
    (N : ConstantFiberFoldNames (projectedSorts L) Empty cs B)
    (hSortName : N.sortName = sortNameOf L)
    {k : Nat} {Γ : Tower.Ctx k} {xs : List (Ty (projectedSorts L) Empty)}
    (hRead : readConstantCtx L Γ = some xs) :
    xs.length = k ∧
    (∀ s ∈ xs, FirstOrderSort (CollRegistered L) s) ∧
    HEq Γ (ClosedOperators.typeContext (cfFoldTypes N) xs.reverse) := by
  induction Γ generalizing xs with
  | nil =>
      cases hRead
      exact ⟨rfl, (fun _ h => by cases h), HEq.rfl⟩
  | @snoc n Γ A ih =>
      simp only [readConstantCtx] at hRead
      cases hRest : readConstantCtx L Γ with
      | none => rw [hRest] at hRead; cases hRead
      | some rest =>
          rw [hRest] at hRead
          cases hA : readSortAt L A with
          | none => rw [hA] at hRead; cases hRead
          | some a =>
              rw [hA] at hRead; cases hRead
              obtain ⟨hLen, hFOs, hHeq⟩ := ih hRest
              obtain ⟨hAFO, hAEq⟩ := readSortAt_spec N hSortName hA
              refine ⟨by simp [hLen], ?_, ?_⟩
              · intro s hs
                rcases List.mem_append.mp hs with h1 | h2
                · exact hFOs s h1
                · simp only [List.mem_singleton] at h2; subst h2; exact hAFO
              · have hRevEq : (rest ++ [a]).reverse = a :: rest.reverse := by simp
                rw [hRevEq]
                simp only [ClosedOperators.typeContext]
                have hRevLen : rest.reverse.length = n := by simp [hLen]
                have hAux : ∀ {m : Nat} {Δ : Tower.Ctx m} (hM : m = rest.reverse.length)
                    (hD : HEq Δ (ClosedOperators.typeContext (cfFoldTypes N) rest.reverse))
                    (A' : Tower.Tm m) (hA' : A' = liftClosed (cfFoldTypes N a)),
                    HEq (Ctx.snoc Δ A')
                      (Ctx.snoc (ClosedOperators.typeContext (cfFoldTypes N) rest.reverse)
                        (liftClosed (cfFoldTypes N a))) := by
                  intro m Δ hM hD A' hA'
                  subst hM; cases eq_of_heq hD; subst hA'; rfl
                exact hAux hRevLen.symm hHeq A hAEq

/-- Decode one non-sort, non-collection registered profile as a monomorphic constant-fiber constructor. -/
def readCtorProfile (L : DJLanguage)
    (e : DeclName × DependentSignatures.Profile Tower.Head) :
    Option (DeclName × Scheme (projectedSorts L) Constructor) :=
  if isCollReservedName e.1 || isBaseSortProfile e then none
  else
    match readConstantCtx L e.2.arguments, readSortAt L e.2.result with
    | some argSorts, some resSort =>
        let fields : List (Parametric.Field (Ty (projectedSorts L) (Parameter []))) :=
          argSorts.zipIdx.map fun (s, i) => ⟨mkFieldName i, [], liftEmptyTy s⟩
        some (e.1, ⟨[], .nil, ⟨declNameTag e.1, fields, liftEmptyTy resSort, []⟩⟩)
    | _, _ => none

def isAllowedCollectionProfile (e : DeclName × DependentSignatures.Profile Tower.Head) : Bool :=
  match collOf? collTyName e.1 with
  | some k => profileEq e.2 (collTyProfile k)
  | none =>
    match collOf? collNilName e.1 with
    | some k => profileEq e.2 (collNilProfile k)
    | none =>
      match collOf? collConsName e.1 with
      | some k => profileEq e.2 (collConsProfile k)
      | none => false

/-- Every profile in a constant-fiber language is a registered collection profile, a 0-ary `Type`
base sort, or a monomorphic constant-fiber constructor (refuses dependent type families). -/
def isConstantFiberProfile (L : DJLanguage)
    (e : DeclName × DependentSignatures.Profile Tower.Head) : Bool :=
  isAllowedCollectionProfile e || isBaseSortProfile e || (readCtorProfile L e).isSome

def ctorDecls (L : DJLanguage) : List (DeclName × Scheme (projectedSorts L) Constructor) :=
  (DependentJudgments.program L.entry).profiles.filterMap (readCtorProfile L)

def projectedConstructors (L : DJLanguage) : List (Scheme (projectedSorts L) Constructor) :=
  (ctorDecls L).map Prod.snd

/-- Decode one live `DependentJudgments.Declaration` into a monomorphic `Scheme` for `Judgment`. -/
def readJudgmentDecl (L : DJLanguage) (jd : DependentJudgments.Declaration) :
    Option (Scheme (projectedSorts L) ParametricDecode.Judgment) :=
  match readConstantCtx L jd.telescope with
  | some fieldSorts =>
      let fields : List (Parametric.Field (Ty (projectedSorts L) (Parameter []))) :=
        fieldSorts.zipIdx.map fun (s, i) => ⟨mkFieldName i, [], liftEmptyTy s⟩
      some ⟨[], .nil, ⟨⟨jd.header.name, fields, []⟩, .ordinary⟩⟩
  | none => none

private theorem filterMap_fst_nodup {α β : Type} {f : DeclName × α → Option (DeclName × β)}
    (hf : ∀ x y, f x = some y → y.1 = x.1) {xs : List (DeclName × α)}
    (hNodup : (xs.map Prod.fst).Nodup) :
    ((xs.filterMap f).map Prod.fst).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
      obtain ⟨hNotMem, hRest⟩ := List.nodup_cons.mp hNodup
      simp only [List.filterMap_cons]
      cases hfx : f x with
      | none => exact ih hRest
      | some y =>
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hRest⟩
          intro hMem
          obtain ⟨z, hzMem, hzEq⟩ := List.mem_map.mp hMem
          obtain ⟨w, hwMem, hfw⟩ := List.mem_filterMap.mp hzMem
          have hy := hf x y hfx
          have hz := hf w z hfw
          exact hNotMem (List.mem_map.mpr ⟨w, hwMem, by rw [← hz, hzEq, hy]⟩)

private theorem readCtorProfile_eq_some {L : DJLanguage}
    {e : DeclName × DependentSignatures.Profile Tower.Head}
    {y : DeclName × Scheme (projectedSorts L) Constructor}
    (h : readCtorProfile L e = some y) :
    isCollReservedName e.1 = false ∧
    ∃ argSorts resSort,
      readConstantCtx L e.2.arguments = some argSorts ∧
      readSortAt L e.2.result = some resSort ∧
      y = (e.1, ⟨[], .nil, ⟨declNameTag e.1,
        argSorts.zipIdx.map fun (s, i) => ⟨mkFieldName i, [], liftEmptyTy s⟩,
        liftEmptyTy resSort, []⟩⟩) := by
  unfold readCtorProfile at h
  split at h
  · cases h
  · rename_i hNot
    have hNotRes : isCollReservedName e.1 = false := by
      cases hc : isCollReservedName e.1 <;> simp [hc] at hNot ⊢
    cases h1 : readConstantCtx L e.2.arguments with
    | none => rw [h1] at h; cases h
    | some argSorts =>
        cases h2 : readSortAt L e.2.result with
        | none => rw [h1, h2] at h; cases h
        | some resSort =>
            rw [h1, h2] at h
            have hEq := Option.some.inj h
            exact ⟨hNotRes, argSorts, resSort, rfl, rfl, hEq.symm⟩

private theorem ctorDecls_nodup (L : DJLanguage) : ((ctorDecls L).map Prod.fst).Nodup :=
  filterMap_fst_nodup (fun _ _ h => by
    obtain ⟨_, _, _, _, _, rfl⟩ := readCtorProfile_eq_some h; rfl) L.entry.registration.unique

/-- Projected `ParametricDecode.Declarations` (constructors & judgments; `rules := []`). -/
def projectedDecls (L : DJLanguage) (js : List (Scheme (projectedSorts L) ParametricDecode.Judgment)) :
    ParametricDecode.Declarations (projectedSorts L) :=
  ⟨projectedConstructors L, js, []⟩

/-- Canonical `ConstantFiberFoldNames` mapping projected sorts and constructors back to their
exact live `DeclName`s in `L`. -/
def projectedFoldNames (L : DJLanguage)
    (js : List (Scheme (projectedSorts L) ParametricDecode.Judgment)) :
    ConstantFiberFoldNames (projectedSorts L) Empty (baseSchemes (projectedDecls L js))
      (emptyFrame (projectedDecls L js)) where
  sortName := sortNameOf L
  ctorName := fun o => ((ctorDecls L).get
    ⟨o.index.val, by simpa [projectedDecls, projectedConstructors] using o.index.isLt⟩).1
  structName := fun _ => Lean.Name.mkSimple "__gslt_struct"
  atomName := Empty.elim
  ctor_ne_nil := fun o k => by
    have hMem := List.get_mem (ctorDecls L)
      ⟨o.index.val, by simpa [projectedDecls, projectedConstructors] using o.index.isLt⟩
    obtain ⟨e, _, hRead⟩ := List.mem_filterMap.mp hMem
    obtain ⟨hNotRes, _, _, _, _, hEq⟩ := readCtorProfile_eq_some hRead
    rw [hEq]
    exact not_collReserved_ne_nil hNotRes k
  ctor_ne_cons := fun o k => by
    have hMem := List.get_mem (ctorDecls L)
      ⟨o.index.val, by simpa [projectedDecls, projectedConstructors] using o.index.isLt⟩
    obtain ⟨e, _, hRead⟩ := List.mem_filterMap.mp hMem
    obtain ⟨hNotRes, _, _, _, _, hEq⟩ := readCtorProfile_eq_some hRead
    rw [hEq]
    exact not_collReserved_ne_cons hNotRes k
  struct_ne_nil := fun _ k => by cases k <;> intro h <;> cases h
  struct_ne_cons := fun _ k => by cases k <;> intro h <;> cases h
  atom_ne_nil := fun a => a.elim
  atom_ne_cons := fun a => a.elim

private theorem projectedCtor_mono (L : DJLanguage)
    (js : List (Scheme (projectedSorts L) ParametricDecode.Judgment))
    (c : Fin (projectedDecls L js).constructors.length) :
    ((projectedDecls L js).constructors.get c).names = [] := by
  have hMem : ((projectedDecls L js).constructors.get c) ∈ projectedConstructors L :=
    List.get_mem _ c
  obtain ⟨y, hyMem, hyEq⟩ := List.mem_map.mp hMem
  obtain ⟨e, _, hRead⟩ := List.mem_filterMap.mp hyMem
  obtain ⟨_, _, _, _, _, rfl⟩ := readCtorProfile_eq_some hRead
  rw [← hyEq]

theorem projectedFoldNames_ctorInj (L : DJLanguage)
    (js : List (Scheme (projectedSorts L) ParametricDecode.Judgment)) :
    Function.Injective (projectedFoldNames L js).ctorName := by
  intro ⟨c1, a1⟩ ⟨c2, a2⟩ hEq
  have hInj := List.nodup_iff_injective_get.mp (ctorDecls_nodup L)
  have hFin : (⟨c1.val, by simpa [projectedDecls, projectedConstructors] using c1.isLt⟩ :
      Fin ((ctorDecls L).map Prod.fst).length) =
      ⟨c2.val, by simpa [projectedDecls, projectedConstructors] using c2.isLt⟩ :=
    hInj (by simpa [projectedFoldNames, List.get_eq_getElem] using hEq)
  have hC : c1 = c2 := Fin.ext (by simpa using congrArg Fin.val hFin)
  subst hC
  congr 1
  funext ⟨nm, hm⟩
  have hEmp : ((baseSchemes (projectedDecls L js)).entry c1).names = [] :=
    projectedCtor_mono L js c1
  rw [hEmp] at hm
  cases hm

private theorem fields_map_snd_zipIdx {H : Sorts} (argSorts : List (Ty H Empty))
    (argFn : Parameter [] → Ty H Empty) :
    (((argSorts.zipIdx.map fun (s, i) => (⟨mkFieldName i, [], liftEmptyTy s⟩ : Parametric.Field (Ty H (Parameter [])))).map
      (Parametric.Field.map (Ty.subst argFn))).map Parametric.Field.arity).map Prod.snd = argSorts := by
  have hAux : ∀ (k : Nat) (xs : List (Ty H Empty)),
      ((((xs.zipIdx k).map (fun (s, i) => (⟨mkFieldName i, [], liftEmptyTy s⟩ : Parametric.Field (Ty H (Parameter []))))).map
        (Parametric.Field.map (Ty.subst argFn))).map Parametric.Field.arity).map Prod.snd = xs := by
    intro k xs
    induction xs generalizing k with
    | nil => rfl
    | cons s rest ih =>
        simp only [List.zipIdx_cons, List.map_cons, Parametric.Field.map, Parametric.Field.arity,
          subst_liftEmptyTy, ih (k + 1)]
  exact hAux 0 argSorts

theorem projected_registered (L : DJLanguage)
    (js : List (Scheme (projectedSorts L) ParametricDecode.Judgment)) :
    RegisteredConstantFiber (CollRegistered L) (projectedDecls L js) L (projectedFoldNames L js) where
  sort_registered := fun s hFO => by
    rcases s with ⟨expr, valid⟩
    cases expr with
    | con nm args =>
        simp only [FirstOrderSort, FirstOrderSortExpr] at hFO
        have hArgsNil : args = [] := hFO
        subst hArgsNil
        left
        refine ⟨nm, rfl, ?_⟩
        simp only [SortExpr.formed, List.length_nil, projectedSorts] at valid
        cases hF : findSortByTag (sortDecls L) nm with
        | none => simp [hF] at valid
        | some i =>
            have hNmEq : (projectedFoldNames L js).sortName ⟨.con nm [], valid⟩ = (sortDecls L).get i := by
              simp [projectedFoldNames, sortNameOf, hF]
            rw [hNmEq]
            exact sortDecls_mem L i
    | collection k a => exact Or.inr ⟨k, a, rfl⟩
    | arrow _ _ => exact False.elim hFO
    | multiBinder _ => exact False.elim hFO
    | param v => exact v.elim
  coll_registered := fun _ hk => hk
  ctor_mono := projectedCtor_mono L js
  ctor_firstOrder := fun c f hf => by
    have hMem : ((projectedDecls L js).constructors.get c) ∈ projectedConstructors L :=
      List.get_mem _ c
    obtain ⟨y, hyMem, hyEq⟩ := List.mem_map.mp hMem
    obtain ⟨e, _, hRead⟩ := List.mem_filterMap.mp hyMem
    obtain ⟨_, argSorts, resSort, _, _, hYeq⟩ := readCtorProfile_eq_some hRead
    have hScEq : (projectedDecls L js).constructors.get c =
        ⟨[], .nil, ⟨declNameTag e.1, argSorts.zipIdx.map fun (s, i) => ⟨mkFieldName i, [], liftEmptyTy s⟩,
          liftEmptyTy resSort, []⟩⟩ := hyEq.symm.trans (congrArg Prod.snd hYeq)
    have hAux : ∀ (sc : Scheme (projectedSorts L) Constructor)
        (hSc : sc = ⟨[], .nil, ⟨declNameTag e.1,
          argSorts.zipIdx.map fun (s, i) => ⟨mkFieldName i, [], liftEmptyTy s⟩,
          liftEmptyTy resSort, []⟩⟩)
        (fld : Parametric.Field (Ty (projectedSorts L) (Parameter sc.names))),
        fld ∈ sc.body.fields → fld.binders = [] := by
      intro sc hSc fld hIn; subst hSc
      obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hIn; rfl
    exact hAux _ hScEq f hf
  ctor_registered := fun c argFn => by
    have hIdxLt : c.val < (ctorDecls L).length := by
      simpa [projectedDecls, projectedConstructors] using c.isLt
    have hGetMem := List.get_mem (ctorDecls L) ⟨c.val, hIdxLt⟩
    obtain ⟨e, heMem, hRead⟩ := List.mem_filterMap.mp hGetMem
    obtain ⟨_, argSorts, resSort, hArgs, hRes, hEqPair⟩ := readCtorProfile_eq_some hRead
    have hNmEq : (projectedFoldNames L js).ctorName ⟨c, argFn⟩ = e.1 := by
      change ((ctorDecls L).get ⟨c.val, hIdxLt⟩).1 = e.1
      rw [hEqPair]
    have hBodyEq : ((projectedDecls L js).constructors.get c) =
        ⟨[], .nil, ⟨declNameTag e.1, argSorts.zipIdx.map fun (s, i) => ⟨mkFieldName i, [], liftEmptyTy s⟩,
          liftEmptyTy resSort, []⟩⟩ := by
      have hG : (projectedDecls L js).constructors.get c = ((ctorDecls L).get ⟨c.val, hIdxLt⟩).2 := by
        change (List.map Prod.snd (ctorDecls L))[c.val] = ((ctorDecls L)[c.val]).2
        simp only [List.getElem_map]
      exact hG.trans (congrArg Prod.snd hEqPair)
    have hFieldEq : ctorFieldSorts (d := projectedDecls L js) c argFn = argSorts := by
      simp only [ctorFieldSorts, Occurrence.arity, Occurrence.fields,
        CollectionSplices.extend, baseSchemes, Schemes.ofList]
      change ((List.map Parametric.Field.arity (List.map (Parametric.Field.map (Ty.subst argFn))
        ((projectedDecls L js).constructors.get c).body.fields)).map Prod.snd) = argSorts
      have hAux : ∀ (sc : Scheme (projectedSorts L) Constructor)
          (hSc : sc = ⟨[], .nil, ⟨declNameTag e.1,
            argSorts.zipIdx.map fun (s, i) => ⟨mkFieldName i, [], liftEmptyTy s⟩,
            liftEmptyTy resSort, []⟩⟩)
          (af : Parameter sc.names → Ty (projectedSorts L) Empty),
          (((sc.body.fields.map (Parametric.Field.map (Ty.subst af))).map Parametric.Field.arity).map Prod.snd) = argSorts := by
        intro sc hSc af; subst hSc; exact fields_map_snd_zipIdx argSorts af
      exact hAux _ hBodyEq argFn
    have hResEq : ctorResultSort (d := projectedDecls L js) c argFn = resSort := by
      simp only [ctorResultSort, Constructor.resultAt, CollectionSplices.extend, baseSchemes, Schemes.ofList]
      change (((projectedDecls L js).constructors.get c).body.result).subst argFn = resSort
      have hAux : ∀ (sc : Scheme (projectedSorts L) Constructor)
          (hSc : sc = ⟨[], .nil, ⟨declNameTag e.1,
            argSorts.zipIdx.map fun (s, i) => ⟨mkFieldName i, [], liftEmptyTy s⟩,
            liftEmptyTy resSort, []⟩⟩)
          (af : Parameter sc.names → Ty (projectedSorts L) Empty),
          sc.body.result.subst af = resSort := by
        intro sc hSc af; subst hSc; exact subst_liftEmptyTy af resSort
      exact hAux _ hBodyEq argFn
    obtain ⟨hLen, _, hCtxHeq⟩ := readConstantCtx_spec (projectedFoldNames L js) rfl hArgs
    obtain ⟨_, hResTmEq⟩ := readSortAt_spec (projectedFoldNames L js) rfl hRes
    have hProfEq : e.2 =
        ⟨(ctorFieldSorts (d := projectedDecls L js) c argFn).reverse.length,
         ClosedOperators.typeContext (cfFoldTypes (projectedFoldNames L js))
           (ctorFieldSorts (d := projectedDecls L js) c argFn).reverse,
         liftClosed (cfFoldTypes (projectedFoldNames L js)
           (ctorResultSort (d := projectedDecls L js) c argFn))⟩ := by
      rw [hFieldEq, hResEq]
      rcases e with ⟨nm, ⟨ar, argsCtx, resTm⟩⟩
      simp only at hLen hCtxHeq hResTmEq ⊢
      have hArEq : ar = argSorts.reverse.length := by simp [hLen]
      subst hArEq
      cases eq_of_heq hCtxHeq
      cases hResTmEq
      rfl
    rw [hNmEq, ← hProfEq]
    exact heMem
  ctor_fields_fo := fun c argFn s hs => by
    have hIdxLt : c.val < (ctorDecls L).length := by
      simpa [projectedDecls, projectedConstructors] using c.isLt
    have hGetMem := List.get_mem (ctorDecls L) ⟨c.val, hIdxLt⟩
    obtain ⟨e, _, hRead⟩ := List.mem_filterMap.mp hGetMem
    obtain ⟨_, argSorts, resSort, hArgs, _, hEqPair⟩ := readCtorProfile_eq_some hRead
    have hBodyEq : ((projectedDecls L js).constructors.get c) =
        ⟨[], .nil, ⟨declNameTag e.1, argSorts.zipIdx.map fun (s, i) => ⟨mkFieldName i, [], liftEmptyTy s⟩,
          liftEmptyTy resSort, []⟩⟩ := by
      have hG : (projectedDecls L js).constructors.get c = ((ctorDecls L).get ⟨c.val, hIdxLt⟩).2 := by
        change (List.map Prod.snd (ctorDecls L))[c.val] = ((ctorDecls L)[c.val]).2
        simp only [List.getElem_map]
      exact hG.trans (congrArg Prod.snd hEqPair)
    have hFieldEq : ctorFieldSorts (d := projectedDecls L js) c argFn = argSorts := by
      simp only [ctorFieldSorts, Occurrence.arity, Occurrence.fields,
        CollectionSplices.extend, baseSchemes, Schemes.ofList]
      change ((List.map Parametric.Field.arity (List.map (Parametric.Field.map (Ty.subst argFn))
        ((projectedDecls L js).constructors.get c).body.fields)).map Prod.snd) = argSorts
      have hAux : ∀ (sc : Scheme (projectedSorts L) Constructor)
          (hSc : sc = ⟨[], .nil, ⟨declNameTag e.1,
            argSorts.zipIdx.map fun (s, i) => ⟨mkFieldName i, [], liftEmptyTy s⟩,
            liftEmptyTy resSort, []⟩⟩)
          (af : Parameter sc.names → Ty (projectedSorts L) Empty),
          (((sc.body.fields.map (Parametric.Field.map (Ty.subst af))).map Parametric.Field.arity).map Prod.snd) = argSorts := by
        intro sc hSc af; subst hSc; exact fields_map_snd_zipIdx argSorts af
      exact hAux _ hBodyEq argFn
    rw [hFieldEq] at hs
    exact (readConstantCtx_spec (projectedFoldNames L js) rfl hArgs).2.1 s hs

theorem projected_judgmentsAligned (L : DJLanguage)
    {js : List (Scheme (projectedSorts L) ParametricDecode.Judgment)}
    (hJs : L.judgments.mapM (readJudgmentDecl L) = some js) :
    JudgmentAligned (CollRegistered L) (projectedDecls L js) L (projectedFoldNames L js) := by
  have hRel := List.mapM_eq_some_iff_forall₂.mp hJs
  have hLen : L.judgments.length = js.length := hRel.length_eq
  have hAt : ∀ (j : Fin js.length),
      readJudgmentDecl L (L.judgments.get ⟨j.val, hLen.symm ▸ j.isLt⟩) = some (js.get j) := by
    intro j
    exact (List.forall₂_iff_get.mp hRel).2 j.val (hLen.symm ▸ j.isLt) j.isLt
  have hMono : ∀ (j : Fin js.length), (js.get j).names = [] := by
    intro j
    have hR := hAt j
    unfold readJudgmentDecl at hR
    cases hCtx : readConstantCtx L (L.judgments.get ⟨j.val, hLen.symm ▸ j.isLt⟩).telescope with
    | none => rw [hCtx] at hR; cases hR
    | some fieldSorts =>
        rw [hCtx] at hR
        have hEq := Option.some.inj hR
        rw [← hEq]
  have hFieldAt : ∀ (j : Fin js.length)
      (argFn : Parameter ((relations (projectedDecls L js)).entry (.inl j)).names → Ty (projectedSorts L) Empty),
      ∃ fieldSorts, readConstantCtx L (L.judgments.get ⟨j.val, hLen.symm ▸ j.isLt⟩).telescope = some fieldSorts ∧
        judgmentFieldSorts (d := projectedDecls L js) j argFn = fieldSorts := by
    intro j argFn
    have hR := hAt j
    unfold readJudgmentDecl at hR
    cases hCtx : readConstantCtx L (L.judgments.get ⟨j.val, hLen.symm ▸ j.isLt⟩).telescope with
    | none => rw [hCtx] at hR; cases hR
    | some fieldSorts =>
        rw [hCtx] at hR
        have hEq := Option.some.inj hR
        refine ⟨fieldSorts, rfl, ?_⟩
        simp only [judgmentFieldSorts, ParametricSource.arities, SortInstantiation.arities,
          Occurrence.arity, Occurrence.fields, ParametricSource.relations,
          Relation.fields, projectedDecls]
        change (((((js.get j).body.form.inputs ++ (js.get j).body.form.outputs).map
          (Parametric.Field.map (Ty.subst argFn))).map Parametric.Field.arity).map Prod.snd) = fieldSorts
        have hAux : ∀ (sc : Scheme (projectedSorts L) ParametricDecode.Judgment)
            (hSc : sc = ⟨[], .nil, ⟨⟨(L.judgments.get ⟨j.val, hLen.symm ▸ j.isLt⟩).header.name,
              fieldSorts.zipIdx.map fun (s, i) => ⟨mkFieldName i, [], liftEmptyTy s⟩, []⟩, .ordinary⟩⟩)
            (af : Parameter sc.names → Ty (projectedSorts L) Empty),
            (((((sc.body.form.inputs ++ sc.body.form.outputs).map
              (Parametric.Field.map (Ty.subst af))).map Parametric.Field.arity).map Prod.snd)) = fieldSorts := by
          intro sc hSc af
          subst hSc
          simpa [List.append_nil] using fields_map_snd_zipIdx fieldSorts af
        exact hAux (js.get j) hEq.symm argFn
  exact {
    judgments_len := hLen
    judgment_mono := hMono
    judgment_fields_fo := fun j argFn s hs => by
      obtain ⟨fieldSorts, hCtx, hEq⟩ := hFieldAt j argFn
      rw [hEq] at hs
      exact (readConstantCtx_spec (projectedFoldNames L js) rfl hCtx).2.1 s hs
    judgment_count := fun j argFn => by
      obtain ⟨fieldSorts, hCtx, hEq⟩ := hFieldAt j argFn
      rw [hEq]
      have hSpec := readConstantCtx_len L hCtx
      simpa using hSpec.symm
    judgment_telescope := fun j argFn => by
      obtain ⟨fieldSorts, hCtx, hEq⟩ := hFieldAt j argFn
      rw [hEq]
      exact (readConstantCtx_spec (projectedFoldNames L js) rfl hCtx).2.2
  }

end SignatureProjection

/-! ## Section 3: Exact pattern, call, and condition readback -/

section PatternReadback

/-- Structural size of a `Tower.Tm n` supplying sufficient fuel for `readbackTermFuel`. -/
def tmSize {n : Nat} : Tower.Tm n → Nat
  | .var _ | .const _ | .head _ => 1
  | .app f x => tmSize f + tmSize x + 1
  | .lam b => tmSize b + 1
  | .pi a b | .sigma a b | .pair a b => tmSize a + tmSize b + 1
  | .fst a | .snd a | .refl a => tmSize a + 1
  | .id a x y => tmSize a + tmSize x + tmSize y + 1

/-- Peel a left-nested application spine `xs.foldl Tm.app hd`. -/
def unfoldApps {n : Nat} : Tower.Tm n → Tower.Tm n × List (Tower.Tm n)
  | .app f x => let (hd, xs) := unfoldApps f; (hd, xs ++ [x])
  | t => (t, [])

theorem unfoldApps_eq {n : Nat} (t : Tower.Tm n) :
    (unfoldApps t).2.foldl Tm.app (unfoldApps t).1 = t := by
  induction t with
  | app f x ihf _ =>
      rcases h : unfoldApps f with ⟨hd, xs⟩
      rw [h] at ihf
      simp only [unfoldApps, h, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact congrArg (fun u => Tm.app u x) ihf
  | _ => rfl

/-- Construct a typed de Bruijn variable at index `i` in `Γ`. -/
def varAt {S : Binding.Signature} :
    (Γ : List S.Srt) → (i : Fin Γ.length) → Binding.Var Γ (Γ.get i)
  | [], i => nomatch i
  | _ :: _, ⟨0, _⟩ => .zero
  | _ :: Γ, ⟨k + 1, h⟩ => .succ (varAt Γ ⟨k, Nat.lt_of_succ_lt_succ h⟩)

theorem varIdx_varAt {S : Binding.Signature} (Γ : List S.Srt) (i : Fin Γ.length) :
    (Binding.varIdx (S := S) (Γ := Γ) (varAt Γ i)).val = i.val := by
  induction Γ with
  | nil => exact nomatch i
  | cons _ Γ ih =>
      refine Fin.cases rfl (fun j => ?_) i
      simp only [Fin.val_succ]
      exact congrArg Nat.succ (ih j)

def emptyCtorArgFn (L : DJLanguage)
    (js : List (Scheme (projectedSorts L) ParametricDecode.Judgment))
    (c : Fin (projectedDecls L js).constructors.length) :
    Parameter ((baseSchemes (projectedDecls L js)).entry c).names → Ty (projectedSorts L) Empty :=
  fun x => False.elim (by
    have h := projectedCtor_mono L js c
    have hm : x.val ∈ ((projectedDecls L js).constructors.get c).names := x.property
    rw [h] at hm
    cases hm)

private theorem ty_collection_eq_of_expr {H : Sorts} {k : CollType} {a : SortExpr Empty}
    {hValid : (SortExpr.collection k a).formed H (fun _ => true)}
    {a' : Ty H Empty} (hEq : a' = ⟨a, by simpa [SortExpr.formed] using hValid⟩) :
    Ty.collection k a' = ⟨.collection k a, hValid⟩ := by
  subst hEq; rfl

-- Fuel-indexed structural readback inverting `embedPattern` and `embedPatternArgs`.
def readbackArgsWith (L : DJLanguage)
    (js : List (Scheme (projectedSorts L) ParametricDecode.Judgment))
    {m : Nat} (paramSorts : Fin m → Ty (projectedSorts L) Empty)
    (Γ : List (Ty (projectedSorts L) Empty))
    (step : (s : Ty (projectedSorts L) Empty) → Tower.Tm (m + (Γ ++ []).length) →
      Option (Item (FormalFrame (projectedDecls L js) m paramSorts) (Γ ++ []) s)) :
    (ps : List (MetaArity (Sig (baseSchemes (projectedDecls L js))
      (FormalFrame (projectedDecls L js) m paramSorts)))) →
    List (Tower.Tm (m + (Γ ++ []).length)) →
    Option (Args (Sig (baseSchemes (projectedDecls L js))
      (FormalFrame (projectedDecls L js) m paramSorts)) ps (Γ ++ []))
  | [], [] => some .nil
  | ([], s0) :: restPs, x :: restXs =>
      match step s0 x, readbackArgsWith L js paramSorts Γ step restPs restXs with
      | some u, some us => some (.cons u us)
      | _, _ => none
  | _, _ => none

theorem readbackArgsWith_spec (L : DJLanguage)
    (js : List (Scheme (projectedSorts L) ParametricDecode.Judgment))
    {m : Nat} (paramSorts : Fin m → Ty (projectedSorts L) Empty)
    (Γ : List (Ty (projectedSorts L) Empty))
    (step : (s : Ty (projectedSorts L) Empty) → Tower.Tm (m + (Γ ++ []).length) →
      Option (Item (FormalFrame (projectedDecls L js) m paramSorts) (Γ ++ []) s))
    (hStep : ∀ {s : Ty (projectedSorts L) Empty} {t : Tower.Tm (m + (Γ ++ []).length)}
      {p : Item (FormalFrame (projectedDecls L js) m paramSorts) (Γ ++ []) s},
      step s t = some p → SpliceFreePattern p ∧ embedPattern (projectedFoldNames L js) p = t) :
    ∀ {ps : List (MetaArity (Sig (baseSchemes (projectedDecls L js))
        (FormalFrame (projectedDecls L js) m paramSorts)))}
      {xs : List (Tower.Tm (m + (Γ ++ []).length))}
      {args : Args (Sig (baseSchemes (projectedDecls L js))
        (FormalFrame (projectedDecls L js) m paramSorts)) ps (Γ ++ [])},
      readbackArgsWith L js paramSorts Γ step ps xs = some args →
      SpliceFreePatternArgs args ∧ embedPatternArgs (projectedFoldNames L js) args = xs
  | [], [], _, h => by
      simp only [readbackArgsWith, Option.some.injEq] at h; subst h; exact ⟨trivial, rfl⟩
  | ([], s0) :: restPs, x :: restXs, args, hRead => by
      unfold readbackArgsWith at hRead
      cases h1 : step s0 x with
      | none => simp [h1] at hRead
      | some u =>
          cases h2 : readbackArgsWith L js paramSorts Γ step restPs restXs with
          | none => simp [h1, h2] at hRead
          | some us =>
              simp only [h1, h2, Option.some.injEq] at hRead
              subst hRead
              obtain ⟨hU_sf, hU_eq⟩ := hStep h1
              obtain ⟨hUs_sf, hUs_eq⟩ := readbackArgsWith_spec L js paramSorts Γ step hStep h2
              exact ⟨⟨rfl, hU_sf, hUs_sf⟩, by simp [embedPatternArgs, ConstantFiberCollections.lamN, hU_eq, hUs_eq]⟩
  | [], _ :: _, _, h => by simp [readbackArgsWith] at h
  | (_ :: _, _) :: _, _, _, h => by simp [readbackArgsWith] at h
  | ([], _) :: _, [], _, h => by simp [readbackArgsWith] at h

def readbackNonVarWith (L : DJLanguage)
    (js : List (Scheme (projectedSorts L) ParametricDecode.Judgment))
    {m : Nat} (paramSorts : Fin m → Ty (projectedSorts L) Empty)
    (Γ : List (Ty (projectedSorts L) Empty))
    (step : (s : Ty (projectedSorts L) Empty) → Tower.Tm (m + (Γ ++ []).length) →
      Option (Item (FormalFrame (projectedDecls L js) m paramSorts) (Γ ++ []) s))
    (s : Ty (projectedSorts L) Empty) (t : Tower.Tm (m + (Γ ++ []).length)) :
    Option (Item (FormalFrame (projectedDecls L js) m paramSorts) (Γ ++ []) s) :=
  match unfoldCollLit t with
  | some (k, A, xs) =>
      match s with
      | ⟨.collection k' aExpr, hValid⟩ =>
          if hk : k = k' then
            match readSortAt L A with
            | some aTy =>
                let aExpected : Ty (projectedSorts L) Empty :=
                  ⟨aExpr, by simpa [SortExpr.formed] using hValid⟩
                if _ha : aTy = aExpected then
                  match readbackArgsWith L js paramSorts Γ step
                      (List.replicate xs.length ([], aExpected)) xs with
                  | some args =>
                      have hRes : (Constructor.Operator.collection
                          (cs := CollectionSplices.extend (baseSchemes (projectedDecls L js)))
                          k aExpected xs.length).result = ⟨.collection k' aExpr, hValid⟩ := by
                        subst hk; exact ty_collection_eq_of_expr rfl
                      some (Term.op (.inl ⟨.collection k aExpected xs.length, hRes⟩) args)
                  | none => none
                else none
            | none => none
          else none
      | _ => none
  | none =>
      match unfoldApps t with
      | (.const nm, xs) =>
          match (List.finRange (projectedDecls L js).constructors.length).find?
              (fun c => (projectedFoldNames L js).ctorName ⟨c, emptyCtorArgFn L js c⟩ == nm) with
          | some c =>
              let argFn := emptyCtorArgFn L js c
              if hRes : ctorResultSort (d := projectedDecls L js) c argFn = s then
                let occ : Occurrence (CollectionSplices.extend (baseSchemes (projectedDecls L js))) Empty :=
                  ⟨.inl c, argFn⟩
                match readbackArgsWith L js paramSorts Γ step
                    (Occurrence.arity Constructor.fields occ) xs with
                | some args =>
                    some (Term.op (.inl ⟨.declared occ, hRes⟩) args)
                | none => none
              else none
          | none => none
      | _ => none

theorem readbackNonVarWith_spec (L : DJLanguage)
    (js : List (Scheme (projectedSorts L) ParametricDecode.Judgment))
    {m : Nat} (paramSorts : Fin m → Ty (projectedSorts L) Empty)
    (Γ : List (Ty (projectedSorts L) Empty))
    (step : (s : Ty (projectedSorts L) Empty) → Tower.Tm (m + (Γ ++ []).length) →
      Option (Item (FormalFrame (projectedDecls L js) m paramSorts) (Γ ++ []) s))
    (hStep : ∀ {s : Ty (projectedSorts L) Empty} {t : Tower.Tm (m + (Γ ++ []).length)}
      {p : Item (FormalFrame (projectedDecls L js) m paramSorts) (Γ ++ []) s},
      step s t = some p → SpliceFreePattern p ∧ embedPattern (projectedFoldNames L js) p = t)
    {s : Ty (projectedSorts L) Empty} {t : Tower.Tm (m + (Γ ++ []).length)}
    {p : Item (FormalFrame (projectedDecls L js) m paramSorts) (Γ ++ []) s}
    (hRead : readbackNonVarWith L js paramSorts Γ step s t = some p) :
    SpliceFreePattern p ∧ embedPattern (projectedFoldNames L js) p = t := by
  unfold readbackNonVarWith at hRead
  cases hColl : unfoldCollLit t with
  | some res =>
      rcases res with ⟨k, A, xs⟩
      rw [hColl] at hRead
      cases s with
      | mk sExpr hValid =>
          cases sExpr with
          | collection k' aExpr =>
              dsimp only at hRead
              split at hRead
              · rename_i hk
                cases hSortA : readSortAt L A with
                | none => rw [hSortA] at hRead; cases hRead
                | some aTy =>
                    rw [hSortA] at hRead
                    dsimp only at hRead
                    split at hRead
                    · rename_i ha
                      cases hArgs : readbackArgsWith L js paramSorts Γ step
                          (List.replicate xs.length ([], ⟨aExpr, by simpa [SortExpr.formed] using hValid⟩)) xs with
                      | none => simp [hArgs] at hRead
                      | some args =>
                          simp only [hArgs, Option.some.injEq] at hRead
                          subst hRead
                          obtain ⟨hArgsSF, hArgsEq⟩ := readbackArgsWith_spec L js paramSorts Γ step hStep hArgs
                          refine ⟨hArgsSF, ?_⟩
                          have hAEq : A = liftClosed (cfFoldTypes (projectedFoldNames L js)
                              ⟨aExpr, by simpa [SortExpr.formed] using hValid⟩) := by
                            have := (readSortAt_spec (projectedFoldNames L js) rfl hSortA).2
                            rwa [ha] at this
                          simp only [embedPattern, ← hAEq]
                          exact (congrArg (collLit k A) hArgsEq).trans (unfoldCollLit_eq hColl).symm
                    · cases hRead
              · cases hRead
          | _ => cases hRead
  | none =>
      rw [hColl] at hRead
      cases hApp : unfoldApps t with
      | mk hd xs =>
          rw [hApp] at hRead
          cases hd with
          | const nm =>
              dsimp only at hRead
              cases hFind : (List.finRange (projectedDecls L js).constructors.length).find?
                  (fun c => (projectedFoldNames L js).ctorName ⟨c, emptyCtorArgFn L js c⟩ == nm) with
              | none => rw [hFind] at hRead; cases hRead
              | some c =>
                  rw [hFind] at hRead
                  dsimp only at hRead
                  split at hRead
                  · rename_i hRes
                    cases hArgs : readbackArgsWith L js paramSorts Γ step
                        (Occurrence.arity Constructor.fields
                          (⟨.inl c, emptyCtorArgFn L js c⟩ :
                            Occurrence (CollectionSplices.extend (baseSchemes (projectedDecls L js))) Empty)) xs with
                    | none => simp [hArgs] at hRead
                    | some args =>
                        simp only [hArgs, Option.some.injEq] at hRead
                        subst hRead
                        obtain ⟨hArgsSF, hArgsEq⟩ := readbackArgsWith_spec L js paramSorts Γ step hStep hArgs
                        refine ⟨hArgsSF, ?_⟩
                        have hSome := List.find?_some hFind
                        have hNmEq : (projectedFoldNames L js).ctorName ⟨c, emptyCtorArgFn L js c⟩ = nm :=
                          beq_iff_eq.mp hSome
                        simp only [embedPattern, hNmEq]
                        have hUnf := unfoldApps_eq t
                        rw [hApp] at hUnf
                        exact (congrArg (List.foldl Tm.app (.const nm)) hArgsEq).trans hUnf
                  · cases hRead
          | _ => cases hRead

def readbackTermFuel (L : DJLanguage)
    (js : List (Scheme (projectedSorts L) ParametricDecode.Judgment))
    {m : Nat} (paramSorts : Fin m → Ty (projectedSorts L) Empty)
    (Γ : List (Ty (projectedSorts L) Empty)) :
    Nat → (s : Ty (projectedSorts L) Empty) → Tower.Tm (m + (Γ ++ []).length) →
    Option (Item (FormalFrame (projectedDecls L js) m paramSorts) (Γ ++ []) s)
  | 0, _, _ => none
  | _ + 1, s, .var i =>
      if hLt : i.val < (Γ ++ []).length then
        if hS : (Γ ++ []).get ⟨i.val, hLt⟩ = s then
          some (.var (hS ▸ varAt (S := Sig (baseSchemes (projectedDecls L js))
            (FormalFrame (projectedDecls L js) m paramSorts)) (Γ ++ []) ⟨i.val, hLt⟩))
        else none
      else
        let j : Fin m := (⟨i.val - (Γ ++ []).length, by omega⟩ : Fin m).rev
        if hS : paramSorts j = s then
          some (hS ▸ Term.op (.inr (.mk j)) .nil)
        else none
  | fuel + 1, s, t =>
      readbackNonVarWith L js paramSorts Γ (readbackTermFuel L js paramSorts Γ fuel) s t

private theorem op_key_mk {S : Binding.Signature} {K : Type} {d : K → MetaArity S} (k : K) :
    (ContextualFamily.Operator.mk (S := S) (declaration := d) k).key = k := rfl

theorem readbackTermFuel_spec (L : DJLanguage)
    (js : List (Scheme (projectedSorts L) ParametricDecode.Judgment))
    {m : Nat} (paramSorts : Fin m → Ty (projectedSorts L) Empty)
    (Γ : List (Ty (projectedSorts L) Empty)) :
    ∀ (fuel : Nat) {s : Ty (projectedSorts L) Empty} {t : Tower.Tm (m + (Γ ++ []).length)}
      {p : Item (FormalFrame (projectedDecls L js) m paramSorts) (Γ ++ []) s},
      readbackTermFuel L js paramSorts Γ fuel s t = some p →
      SpliceFreePattern p ∧ embedPattern (projectedFoldNames L js) p = t
  | 0, _, _, _, h => by simp [readbackTermFuel] at h
  | fuel + 1, s, t, p, hRead => by
      cases t with
      | var i =>
          unfold readbackTermFuel at hRead
          split at hRead
          · rename_i hLt
            split at hRead
            · rename_i hS
              simp only [Option.some.injEq] at hRead
              subst hRead; subst hS
              refine ⟨trivial, ?_⟩
              simp only [embedPattern, Tm.var.injEq]
              exact Fin.ext (varIdx_varAt (Γ ++ []) ⟨i.val, hLt⟩)
            · cases hRead
          · rename_i hNotLt
            dsimp only at hRead
            split at hRead
            · rename_i hS
              simp only [Option.some.injEq] at hRead
              subst hRead; subst hS
              refine ⟨trivial, ?_⟩
              simp only [embedPattern, Tm.var.injEq]
              apply Fin.ext
              have hi := i.isLt
              simp only [op_key_mk, Fin.rev_rev, List.length_append, List.length_nil,
                Nat.add_zero] at hi hNotLt ⊢
              omega
            · cases hRead
      | const _ | head _ | app _ _ | lam _ | pi _ _ | sigma _ _ | pair _ _
      | fst _ | snd _ | id _ _ _ | refl _ =>
          exact readbackNonVarWith_spec L js paramSorts Γ (readbackTermFuel L js paramSorts Γ fuel)
            (fun h => readbackTermFuel_spec L js paramSorts Γ fuel h)
            (by simpa [readbackTermFuel] using hRead)

def listMaxFuel {n : Nat} (xs : List (Tower.Tm n)) : Nat :=
  xs.foldl (fun acc t => max acc (tmSize t)) 0 + 1

private theorem call_eq_of_index_forward {ds : DependentJudgments.Signature} {n : Nat}
    {c₁ c₂ : Call ds n} (hI : c₁.index = c₂.index)
    (hF : DependentJudgments.forward c₁.values = DependentJudgments.forward c₂.values) :
    c₁ = c₂ := by
  rcases c₁ with ⟨i₁, v₁⟩
  rcases c₂ with ⟨i₂, v₂⟩
  simp only at hI; subst hI
  congr 1; funext slot
  have hGet := congrArg (fun xs => xs[slot.rev.val]?) hF
  simp only [DependentJudgments.forward, List.getElem?_ofFn, slot.rev.isLt, dite_true,
    Option.some.injEq] at hGet
  rw [Fin.eta, Fin.rev_rev] at hGet
  exact hGet

def emptyRelArgFn (L : DJLanguage)
    {js : List (Scheme (projectedSorts L) ParametricDecode.Judgment)}
    (hJ : JudgmentAligned (CollRegistered L) (projectedDecls L js) L (projectedFoldNames L js))
    (idx : Fin (projectedDecls L js).judgments.length) :
    Parameter ((relations (projectedDecls L js)).entry (.inl idx)).names → Ty (projectedSorts L) Empty :=
  fun ⟨v, hv⟩ => False.elim (by
    have hEmp : ((relations (projectedDecls L js)).entry (.inl idx)).names = [] := hJ.judgment_mono idx
    change v ∈ ((relations (projectedDecls L js)).entry (.inl idx)).names at hv
    rw [hEmp] at hv; cases hv)

/-- Read back a live `DependentJudgments.Call` into a declared-only schematic pattern call. -/
def readbackCall (L : DJLanguage)
    {js : List (Scheme (projectedSorts L) ParametricDecode.Judgment)}
    (hJ : JudgmentAligned (CollRegistered L) (projectedDecls L js) L (projectedFoldNames L js))
    {m : Nat} (paramSorts : Fin m → Ty (projectedSorts L) Empty)
    (Γ : List (Ty (projectedSorts L) Empty))
    (q : Call L.judgments (m + (Γ ++ []).length)) :
    Option (JudgmentAt (arities (projectedDecls L js) Empty)
      (FormalFrame (projectedDecls L js) m paramSorts) (Γ ++ [])) :=
  let idx : Fin (projectedDecls L js).judgments.length :=
    ⟨q.index.val, hJ.judgments_len ▸ q.index.isLt⟩
  let argFn := emptyRelArgFn L hJ idx
  let vals := DependentJudgments.forward q.values
  match readbackArgsWith L js paramSorts Γ (readbackTermFuel L js paramSorts Γ (listMaxFuel vals))
      (arities (projectedDecls L js) Empty ⟨.inl idx, argFn⟩) vals with
  | some args => some ⟨⟨.inl idx, argFn⟩, args⟩
  | none => none

theorem readbackCall_spec (L : DJLanguage)
    {js : List (Scheme (projectedSorts L) ParametricDecode.Judgment)}
    (hJ : JudgmentAligned (CollRegistered L) (projectedDecls L js) L (projectedFoldNames L js))
    {m : Nat} (paramSorts : Fin m → Ty (projectedSorts L) Empty)
    (Γ : List (Ty (projectedSorts L) Empty))
    {q : Call L.judgments (m + (Γ ++ []).length)}
    {pat : JudgmentAt (arities (projectedDecls L js) Empty)
      (FormalFrame (projectedDecls L js) m paramSorts) (Γ ++ [])}
    (hRead : readbackCall L hJ paramSorts Γ q = some pat) :
    ∃ (hDecl : DeclaredOnlyPatternCall pat), embedPatternCall hJ pat hDecl = q := by
  unfold readbackCall at hRead
  dsimp only at hRead
  cases hArgs : readbackArgsWith L js paramSorts Γ
      (readbackTermFuel L js paramSorts Γ (listMaxFuel (DependentJudgments.forward q.values)))
      _ (DependentJudgments.forward q.values) with
  | none => rw [hArgs] at hRead; cases hRead
  | some args =>
      rw [hArgs] at hRead; cases hRead
      obtain ⟨hSF, hFwd⟩ := readbackArgsWith_spec L js paramSorts Γ
        (readbackTermFuel L js paramSorts Γ (listMaxFuel (DependentJudgments.forward q.values)))
        (fun h => readbackTermFuel_spec L js paramSorts Γ _ h) hArgs
      refine ⟨⟨⟨⟨q.index.val, hJ.judgments_len ▸ q.index.isLt⟩, rfl⟩, hSF⟩, ?_⟩
      apply call_eq_of_index_forward
      · exact Fin.ext rfl
      · exact (ConstantFiberCollections.embedPatternCall_forward (Γ := Γ ++ []) hJ _ _).trans hFwd

/-- Read back a live `DependentJudgments.Condition` tree into the flattened list of
`HypotheticalPremise`s matching `ConditionMatches`. -/
def readbackCondition (L : DJLanguage)
    {js : List (Scheme (projectedSorts L) ParametricDecode.Judgment)}
    (hJ : JudgmentAligned (CollRegistered L) (projectedDecls L js) L (projectedFoldNames L js))
    {m : Nat} (paramSorts : Fin m → Ty (projectedSorts L) Empty) :
    {n : Nat} → (c : Condition L.judgments n) →
    (Γ : List (Ty (projectedSorts L) Empty)) → (hN : m + (Γ ++ []).length = n) →
    List (JudgmentAt (arities (projectedDecls L js) Empty)
      (FormalFrame (projectedDecls L js) m paramSorts) (Γ ++ [])) →
    Option (List (HypotheticalPremise (arities (projectedDecls L js) Empty)
      (FormalFrame (projectedDecls L js) m paramSorts) []))
  | _, .claim q, Γ, hN, lHs =>
      match readbackCall L hJ paramSorts Γ (hN.symm ▸ q) with
      | some g => some [⟨Γ, lHs, g⟩]
      | none => none
  | _, .fresh _ dom k body, Γ, hN, lHs =>
      match readSortAt L dom with
      | some a =>
          have hN' : m + ((a :: Γ) ++ []).length = _ := by simp [← hN]
          match (List.ofFn fun i : Fin k =>
              readbackCondition L hJ paramSorts (body i) (a :: Γ) hN' (lHs.map (·.weaken [a]))).mapM id with
          | some chunks => some chunks.flatten
          | none => none
      | none => none
  | _, .assuming fact k body, Γ, hN, lHs =>
      match readbackCall L hJ paramSorts Γ (hN.symm ▸ fact) with
      | some f =>
          match (List.ofFn fun i : Fin k =>
              readbackCondition L hJ paramSorts (body i) Γ hN (f :: lHs)).mapM id with
          | some chunks => some chunks.flatten
          | none => none
      | none => none

theorem readbackCondition_spec (L : DJLanguage)
    {js : List (Scheme (projectedSorts L) ParametricDecode.Judgment)}
    (hJ : JudgmentAligned (CollRegistered L) (projectedDecls L js) L (projectedFoldNames L js))
    {m : Nat} (paramSorts : Fin m → Ty (projectedSorts L) Empty)
    {n : Nat} (c : Condition L.judgments n) :
    ∀ {Γ : List (Ty (projectedSorts L) Empty)} (hN : m + (Γ ++ []).length = n)
      (_hΓFO : ∀ s ∈ Γ, FirstOrderSort (CollRegistered L) s)
      {lHs : List (JudgmentAt (arities (projectedDecls L js) Empty)
        (FormalFrame (projectedDecls L js) m paramSorts) (Γ ++ []))}
      (_hLHs : ∀ h ∈ lHs, DeclaredOnlyPatternCall h)
      {ps : List (HypotheticalPremise (arities (projectedDecls L js) Empty)
        (FormalFrame (projectedDecls L js) m paramSorts) [])},
      readbackCondition L hJ paramSorts c Γ hN lHs = some ps →
      ConditionMatches hJ lHs (cast (congrArg (Condition L.judgments) hN.symm) c) ps := by
  induction c with
  | claim q =>
      intro Γ hN hΓFO lHs hLHs ps hRead
      subst hN
      simp only [readbackCondition] at hRead
      cases hG : readbackCall L hJ paramSorts Γ q with
      | none => simp [hG] at hRead
      | some g =>
          simp only [hG, Option.some.injEq] at hRead
          subst hRead
          obtain ⟨hDeclG, hEqG⟩ := readbackCall_spec L hJ paramSorts Γ hG
          rw [← hEqG]
          exact .claim hΓFO hLHs hDeclG
  | fresh hint dom k body ih =>
      intro Γ hN hΓFO lHs hLHs ps hRead
      subst hN
      simp only [readbackCondition] at hRead
      cases hA : readSortAt L dom with
      | none => simp [hA] at hRead
      | some a =>
          simp only [hA] at hRead
          cases hCh : (List.ofFn fun i : Fin k =>
              readbackCondition L hJ paramSorts (body i) (a :: Γ) (by simp)
                (lHs.map (·.weaken [a]))).mapM id with
          | none => simp [hCh] at hRead
          | some chunks =>
              simp only [hCh, Option.some.injEq] at hRead
              subst hRead
              obtain ⟨hAFO, hAEq⟩ := readSortAt_spec (projectedFoldNames L js) rfl hA
              have hRel := List.mapM_eq_some_iff_forall₂.mp hCh
              have hLen : chunks.length = k := by
                have := hRel.length_eq; simpa using this.symm
              let chunksFn : Fin k → List (HypotheticalPremise (arities (projectedDecls L js) Empty)
                  (FormalFrame (projectedDecls L js) m paramSorts) []) :=
                fun i => chunks.get ⟨i.val, hLen.symm ▸ i.isLt⟩
              have hOfFn : List.ofFn chunksFn = chunks := by
                apply List.ext_getElem (by simp [hLen])
                intro i hi1 hi2; simp [chunksFn]
              rw [← hOfFn, hAEq]
              refine .fresh hint a hAFO k body chunksFn fun i => ?_
              have hAtI : readbackCondition L hJ paramSorts (body i) (a :: Γ) (by simp)
                  (lHs.map (·.weaken [a])) = some (chunksFn i) := by
                have hG := (List.forall₂_iff_get.mp hRel).2 i.val (by simp) (hLen.symm ▸ i.isLt)
                simpa [chunksFn] using hG
              exact ih i (Γ := a :: Γ) (by simp)
                (fun s hs => (List.mem_cons.mp hs).elim (· ▸ hAFO) (hΓFO s))
                (fun h hm => by
                  obtain ⟨h0, hh0, rfl⟩ := List.mem_map.mp hm
                  exact ConstantFiberCollections.declaredOnlyPatternCall_weaken (hLHs h0 hh0))
                hAtI
  | assuming fact k body ih =>
      intro Γ hN hΓFO lHs hLHs ps hRead
      subst hN
      simp only [readbackCondition] at hRead
      cases hF : readbackCall L hJ paramSorts Γ fact with
      | none => simp [hF] at hRead
      | some f =>
          simp only [hF] at hRead
          cases hCh : (List.ofFn fun i : Fin k =>
              readbackCondition L hJ paramSorts (body i) Γ rfl (f :: lHs)).mapM id with
          | none => simp [hCh] at hRead
          | some chunks =>
              simp only [hCh, Option.some.injEq] at hRead
              subst hRead
              obtain ⟨hDeclF, hEqF⟩ := readbackCall_spec L hJ paramSorts Γ hF
              have hRel := List.mapM_eq_some_iff_forall₂.mp hCh
              have hLen : chunks.length = k := by
                have := hRel.length_eq; simpa using this.symm
              let chunksFn : Fin k → List (HypotheticalPremise (arities (projectedDecls L js) Empty)
                  (FormalFrame (projectedDecls L js) m paramSorts) []) :=
                fun i => chunks.get ⟨i.val, hLen.symm ▸ i.isLt⟩
              have hOfFn : List.ofFn chunksFn = chunks := by
                apply List.ext_getElem (by simp [hLen])
                intro i hi1 hi2; simp [chunksFn]
              rw [← hOfFn, ← hEqF]
              refine .assuming hDeclF k body chunksFn fun i => ?_
              have hAtI : readbackCondition L hJ paramSorts (body i) Γ rfl (f :: lHs) =
                  some (chunksFn i) := by
                have hG := (List.forall₂_iff_get.mp hRel).2 i.val (by simp) (hLen.symm ▸ i.isLt)
                simpa [chunksFn] using hG
              exact ih i rfl hΓFO
                (fun h hm => (List.mem_cons.mp hm).elim (· ▸ hDeclF) (hLHs h))
                hAtI

-- Computable check for `FormalOccurs` / `ArgsFormalOccurs`.
mutual
def hasFormalOccurs {H : Sorts} {d : ParametricDecode.Declarations H} {m : Nat}
    {paramSorts : Fin m → Ty H Empty} {Γ : List (Ty H Empty)} (j : Fin m) :
    {s : Ty H Empty} → Item (FormalFrame d m paramSorts) Γ s → Bool
  | _, .var _ => false
  | _, .op (.inl ⟨.collection _ _ _, _⟩) args => hasArgsFormalOccurs j args
  | _, .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) args => hasArgsFormalOccurs j args
  | _, .op (.inl ⟨.declared ⟨.inl _, _⟩, _⟩) args => hasArgsFormalOccurs j args
  | _, .op (.inl ⟨.lambda _ _, _⟩) _ => false
  | _, .op (.inl ⟨.multiLambda _ _ _, _⟩) _ => false
  | _, .op (.inl ⟨.substitute _ _, _⟩) _ => false
  | _, .op (.inr op) _ => op.key == j

def hasArgsFormalOccurs {H : Sorts} {d : ParametricDecode.Declarations H} {m : Nat}
    {paramSorts : Fin m → Ty H Empty} {Γ : List (Ty H Empty)} (j : Fin m) :
    {ps : List (MetaArity (Sig (baseSchemes d) (FormalFrame d m paramSorts)))} →
    Args (Sig (baseSchemes d) (FormalFrame d m paramSorts)) ps Γ → Bool
  | _, .nil => false
  | _, .cons (bs := []) body rest => hasFormalOccurs j body || hasArgsFormalOccurs j rest
  | _, .cons (bs := _ :: _) _ rest => hasArgsFormalOccurs j rest
end

mutual
theorem hasFormalOccurs_sound {H : Sorts} {d : ParametricDecode.Declarations H} {m : Nat}
    {paramSorts : Fin m → Ty H Empty} {Γ : List (Ty H Empty)} (j : Fin m) :
    {s : Ty H Empty} → (p : Item (FormalFrame d m paramSorts) Γ s) →
    hasFormalOccurs j p = true → FormalOccurs j p
  | _, .var _, h => by simp [hasFormalOccurs] at h
  | _, .op (.inl ⟨.collection _ _ _, _⟩) args, h => hasArgsFormalOccurs_sound j args h
  | _, .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) args, h => hasArgsFormalOccurs_sound j args h
  | _, .op (.inl ⟨.declared ⟨.inl _, _⟩, _⟩) args, h => hasArgsFormalOccurs_sound j args h
  | _, .op (.inl ⟨.lambda _ _, _⟩) _, h => by simp [hasFormalOccurs] at h
  | _, .op (.inl ⟨.multiLambda _ _ _, _⟩) _, h => by simp [hasFormalOccurs] at h
  | _, .op (.inl ⟨.substitute _ _, _⟩) _, h => by simp [hasFormalOccurs] at h
  | _, .op (.inr op) _, h => by simpa [hasFormalOccurs, FormalOccurs] using h

theorem hasArgsFormalOccurs_sound {H : Sorts} {d : ParametricDecode.Declarations H} {m : Nat}
    {paramSorts : Fin m → Ty H Empty} {Γ : List (Ty H Empty)} (j : Fin m) :
    {ps : List (MetaArity (Sig (baseSchemes d) (FormalFrame d m paramSorts)))} →
    (args : Args (Sig (baseSchemes d) (FormalFrame d m paramSorts)) ps Γ) →
    hasArgsFormalOccurs j args = true → ArgsFormalOccurs j args
  | _, .nil, h => by simp [hasArgsFormalOccurs] at h
  | _, .cons (bs := []) body rest, h => by
      simp only [hasArgsFormalOccurs, Bool.or_eq_true] at h
      exact h.elim (fun hb => Or.inl (hasFormalOccurs_sound j body hb))
        (fun hr => Or.inr (hasArgsFormalOccurs_sound j rest hr))
  | _, .cons (bs := _ :: _) _ rest, h => hasArgsFormalOccurs_sound j rest h
end

end PatternReadback

/-! ## Section 4: Purely syntactic `ConstantFiberLanguage`, `projectConstantFiber`, and main theorem -/

section LiveProjection

/-- Data-only decoded rule returned by the computable recognizer `readbackRule?`. -/
structure RawRule (L : DJLanguage)
    (js : List (Scheme (projectedSorts L) ParametricDecode.Judgment))
    (inst : Inference L.judgments) where
  paramList : List (Ty (projectedSorts L) Empty)
  paramLen : paramList.length = inst.size
  concl : JudgmentAt (arities (projectedDecls L js) Empty)
    (FormalFrame (projectedDecls L js) inst.size (fun j => paramList.get ⟨j.val, paramLen.symm ▸ j.isLt⟩)) []
  chunks : List (List (HypotheticalPremise (arities (projectedDecls L js) Empty)
    (FormalFrame (projectedDecls L js) inst.size (fun j => paramList.get ⟨j.val, paramLen.symm ▸ j.isLt⟩)) []))

def readbackRule? (L : DJLanguage)
    {js : List (Scheme (projectedSorts L) ParametricDecode.Judgment)}
    (hJ : JudgmentAligned (CollRegistered L) (projectedDecls L js) L (projectedFoldNames L js))
    (inst : Inference L.judgments) : Option (RawRule L js inst) :=
  match hCtx : readConstantCtx L inst.telescope with
  | none => none
  | some paramList =>
      have hLen : paramList.length = inst.size := readConstantCtx_len L hCtx
      let paramSorts : Fin inst.size → Ty (projectedSorts L) Empty :=
        fun j => paramList.get ⟨j.val, hLen.symm ▸ j.isLt⟩
      match readbackCall L hJ paramSorts [] inst.conclusion with
      | none => none
      | some concl =>
          if (List.finRange inst.size).all (fun j => hasArgsFormalOccurs j concl.arguments) then
            match inst.premises.mapM (fun c => readbackCondition L hJ paramSorts c [] rfl []) with
            | some chunks => some ⟨paramList, hLen, concl, chunks⟩
            | none => none
          else none

/-- Computable constant-fiber recognizer on `L : DependentJudgments.Language`. -/
def recognizeConstantFiber (L : DJLanguage) : Bool :=
  if !(DependentJudgments.program L.entry).profiles.all (isConstantFiberProfile L) then false
  else
    match hJs : L.judgments.mapM (readJudgmentDecl L) with
    | none => false
    | some _js =>
        let hJ := projected_judgmentsAligned L hJs
        L.instructions.all fun inst => (readbackRule? L hJ inst).isSome

/-- Purely syntactic, computable predicate characterizing constant-fiber `DependentJudgments.Language`s:
all registered profiles are collection profiles, 0-ary `Type`-sorted base sorts, or monomorphic
first-order constructors; all judgments have constant-fiber telescopes; and all inferences have
constant-fiber telescopes, splice-free first-order conclusions mentioning all formal parameters,
and constant-fiber `Condition` premises. -/
abbrev ConstantFiberLanguage (L : DJLanguage) : Prop :=
  recognizeConstantFiber L = true

/-- Live ONE-decoder constant-fiber projection package for a `DependentJudgments.Language`. -/
structure ProjectedPackage (L : DJLanguage) where
  sorts : Sorts
  decls : ParametricDecode.Declarations sorts
  family : FamilyFormation.ElaboratedFamily (baseSchemes decls) (relations decls)
  names : ConstantFiberFoldNames sorts Empty (baseSchemes decls) (emptyFrame decls)
  judgments : JudgmentAligned (CollRegistered L) decls L names
  aligned : ConstantFiberAlignedOf (CollRegistered L) decls family L names
  aligned_judgments : aligned.judgments = judgments

/-- Construct the single-decoder `ProjectedPackage L` directly from `L` and `ConstantFiberLanguage L`. -/
def projectConstantFiber (L : DJLanguage) (hCF : ConstantFiberLanguage L) :
    ProjectedPackage L :=
  match hJs : L.judgments.mapM (readJudgmentDecl L) with
  | none => False.elim (by
      unfold ConstantFiberLanguage recognizeConstantFiber at hCF
      split at hCF
      · cases hCF
      · split at hCF
        · cases hCF
        · rename_i _js hJs'
          rw [hJs] at hJs'; cases hJs')
  | some js =>
      let hJ := projected_judgmentsAligned L hJs
      have hRulesAll : ∀ inst ∈ L.instructions, (readbackRule? L hJ inst).isSome = true := by
        unfold ConstantFiberLanguage recognizeConstantFiber at hCF
        split at hCF
        · cases hCF
        · split at hCF
          · cases hCF
          · rename_i js' hJs'
            have hEq : js' = js := Option.some.inj (hJs'.symm.trans hJs)
            subst hEq
            exact List.all_eq_true.mp hCF
      let rawAt : (idx : DependentJudgments.Index L) → RawRule L js (L.instructions.get idx) :=
        fun idx =>
          match hR : readbackRule? L hJ (L.instructions.get idx) with
          | some rr => rr
          | none => False.elim (by
              have hMem := hRulesAll (L.instructions.get idx) (List.get_mem L.instructions idx)
              rw [List.get_eq_getElem] at hR
              simp [hR] at hMem)
      have hRawEq : ∀ idx, readbackRule? L hJ (L.instructions.get idx) = some (rawAt idx) := by
        intro idx
        dsimp only [rawAt]
        split
        · rename_i rr hR; exact hR
        · rename_i hN
          exfalso
          have hMem := hRulesAll (L.instructions.get idx) (List.get_mem L.instructions idx)
          rw [List.get_eq_getElem] at hN
          simp [hN] at hMem
      let paramSortsAt : (idx : DependentJudgments.Index L) →
          Fin (L.instructions.get idx).size → Ty (projectedSorts L) Empty :=
        fun idx j => (rawAt idx).paramList.get ⟨j.val, (rawAt idx).paramLen.symm ▸ j.isLt⟩
      let fam : FamilyFormation.ElaboratedFamily (baseSchemes (projectedDecls L js))
          (relations (projectedDecls L js)) := {
        Site := DependentJudgments.Index L
        Parameters := fun _ => Empty
        frame := fun idx => FormalFrame (projectedDecls L js) (L.instructions.get idx).size (paramSortsAt idx)
        premises := fun idx => (rawAt idx).chunks.flatten.map ParametricSource.Condition.claim
        conclusion := fun idx => (rawAt idx).concl
      }
      have hAligned : ConstantFiberAlignedOf (CollRegistered L) (projectedDecls L js) fam L
          (projectedFoldNames L js) := {
        registered := projected_registered L js
        ctorInj := projectedFoldNames_ctorInj L js
        judgments := hJ
        siteIndex := id
        rules := fun idx => by
          have hRR := hRawEq idx
          unfold readbackRule? at hRR
          split at hRR
          · cases hRR
          · rename_i paramList hCtx
            dsimp only at hRR
            split at hRR
            · cases hRR
            · rename_i concl hConcl
              split at hRR
              · rename_i hOccAll
                split at hRR
                · rename_i chunks hChunks
                  have hRaw : rawAt idx = ⟨paramList, readConstantCtx_len L hCtx, concl, chunks⟩ :=
                    (Option.some.inj hRR).symm
                  have hCtxSpec := readConstantCtx_spec (projectedFoldNames L js) rfl hCtx
                  have hParamListEq : List.ofFn (paramSortsAt idx) = paramList := by
                    apply List.ext_getElem
                    · simp [hCtxSpec.1]
                    · intro i hi1 hi2
                      simp only [List.getElem_ofFn, paramSortsAt]
                      have hPL : (rawAt idx).paramList = paramList := congrArg RawRule.paramList hRaw
                      simp only [List.get_eq_getElem]
                      cases hPL
                      rfl
                  have hParamFO : ∀ j, FirstOrderSort (CollRegistered L) (paramSortsAt idx j) := by
                    intro j
                    have hMem : paramSortsAt idx j ∈ paramList := by
                      rw [← hParamListEq]; exact List.mem_ofFn.mpr ⟨j, rfl⟩
                    exact hCtxSpec.2.1 _ hMem
                  have hTelEq : HEq (L.instructions.get idx).telescope
                      (ClosedOperators.typeContext (cfFoldTypes (projectedFoldNames L js))
                        (List.ofFn (paramSortsAt idx)).reverse) := by
                    rw [hParamListEq]; exact hCtxSpec.2.2
                  refine {
                    canonicalSite := idx
                    canonicalIdx := rfl
                    canonicalEmpty := id
                    paramSorts := paramSortsAt idx
                    paramSorts_fo := hParamFO
                    telescope_eq := hTelEq
                    frame_eq := fun s hIdx σ => by
                      change s = idx at hIdx; subst hIdx; dsimp only [FamilyFormation.ArgumentsOf, fam] at σ ⊢
                      exact change_empty_frame (constructors (projectedDecls L js))
                        (relations (projectedDecls L js))
                        (FormalFrame (projectedDecls L js) (L.instructions.get s).size (paramSortsAt s)) σ
                    conclusion_aligned := fun s hIdx σ => by
                      change s = idx at hIdx; subst hIdx; dsimp only [FamilyFormation.ArgumentsOf, fam] at σ ⊢
                      obtain ⟨hConclDecl0, hConclEq0⟩ := readbackCall_spec L hJ
                        (fun j => paramList.get ⟨j.val, (readConstantCtx_len L hCtx).symm ▸ j.isLt⟩) [] hConcl
                      have hAt : (change_empty_frame (constructors (projectedDecls L js))
                            (relations (projectedDecls L js))
                            (FormalFrame (projectedDecls L js) (L.instructions.get s).size (paramSortsAt s)) σ) ▸
                          SortInstantiation.atContext σ (rawAt s).concl = (rawAt s).concl :=
                        atContext_empty σ (rawAt s).concl
                      rw [hAt]
                      dsimp only [paramSortsAt]
                      generalize rawAt s = r0 at hRaw ⊢
                      subst hRaw
                      refine ⟨hConclDecl0, fun j => ?_, hConclEq0.symm⟩
                      exact hasArgsFormalOccurs_sound j concl.arguments
                        (List.all_eq_true.mp hOccAll j (List.mem_finRange j))
                    premises_aligned := fun s hIdx σ => by
                      change s = idx at hIdx; subst hIdx; dsimp only [FamilyFormation.ArgumentsOf, fam] at σ ⊢
                      refine ⟨(rawAt s).chunks.flatten, (rawAt s).chunks, rfl, ?_, ?_⟩
                      · have hId : (fun hp : HypotheticalPremise (arities (projectedDecls L js) Empty)
                            (FormalFrame (projectedDecls L js) (L.instructions.get s).size (paramSortsAt s)) [] =>
                            (change_empty_frame (constructors (projectedDecls L js))
                              (relations (projectedDecls L js))
                              (FormalFrame (projectedDecls L js) (L.instructions.get s).size (paramSortsAt s)) σ) ▸
                              SortInstantiation.under σ hp) = id :=
                          funext (under_empty σ)
                        rw [hId, List.map_id]
                      · dsimp only [paramSortsAt]
                        generalize rawAt s = r0 at hRaw ⊢
                        subst hRaw
                        have hRel := List.mapM_eq_some_iff_forall₂.mp hChunks
                        exact List.Forall₂.imp (fun c ch hReadC =>
                          readbackCondition_spec L hJ _ c rfl (fun _ h => by cases h) (fun _ h => by cases h) hReadC) hRel
                  }
                · cases hRR
              · cases hRR
      }
      ProjectedPackage.mk (projectedSorts L) (projectedDecls L js) fam (projectedFoldNames L js) hJ hAligned rfl

/-- **Single-decoder constant-fiber endpoint equivalence:**
for any authored module accepted by the live reader (`r : SharedJudgments.Reading files`, which
carries `r.found : SharedJudgments.read files = .ok r`) whose compiled `r.language` is formed and
constant-fiber (`ConstantFiberLanguage r.language`), the single `FamilyFormation` engine
(`FamilyFormation.programOf P.family`, `FamilyFormation.DerivesOf P.family`) on the live
projection `P := projectConstantFiber r.language hCF` agrees identically with all four live
evaluator endpoints (`r.program`, `r.Derives`, `r.check`, `r.accepts`) on every `DeclaredOnly`
query over `emptyFrame P.decls`.

Scope notes:
* `DeclaredOnly (CollRegistered r.language) P.decls q` is an explicit scope restriction.
* This theorem relates the single `FamilyFormation` engine via the live projection to the live
  reader; it does **not** relate packages decoded by the separate legacy `ParametricAssembly`
  decoder to this projection. -/
theorem authored_constantFiber_sharedEndpoint_iff
    {files : ModuleGrammar.Files Atom}
    (r : SharedJudgments.Reading files)
    (hFormed : r.Formed)
    (hCF : ConstantFiberLanguage r.language) :
    let P := projectConstantFiber r.language hCF
    ∀ (q : FamilyFormation.Request P.decls (emptyFrame P.decls))
      (hDecl : DeclaredOnly (CollRegistered r.language) P.decls q),
      ((FamilyFormation.programOf P.family (emptyFrame P.decls)
            (canonicalInterpretation P.decls)).leastModel q () ↔
        r.program.leastModel (translateRequest P.judgments q hDecl) ()) ∧
      (FamilyFormation.DerivesOf P.family (emptyFrame P.decls)
            (canonicalInterpretation P.decls) q ↔
        r.Derives (translateRequest P.judgments q hDecl)) ∧
      (FamilyFormation.DerivesOf P.family (emptyFrame P.decls)
            (canonicalInterpretation P.decls) q ↔
        ∃ moves, r.check (translateRequest P.judgments q hDecl) moves) ∧
      (FamilyFormation.DerivesOf P.family (emptyFrame P.decls)
            (canonicalInterpretation P.decls) q ↔
        ∃ e moves, r.accepts e (translateRequest P.judgments q hDecl) moves) := by
  intro P q hDecl
  have hRes := constantFiber_sharedEndpointOf_iff P.aligned hFormed q hDecl
  rw [P.aligned_judgments] at hRes
  exact hRes

end LiveProjection

/-! ## Section 5: Positive, negative, and dependent-separation controls -/

namespace Controls

def mkTok (s : String) : Atom := Judgments.Decode.Controls.ident s
def mkList (xs : List Atom) : Atom := Judgments.Decode.Controls.listOf xs
def mkNode (tag : String) (args : List Atom) : Atom := Judgments.Decode.Controls.nodeOf tag args

/-! ### Control A: Constant-fiber `HashSet` collection module through `SharedJudgments.read` -/

def bTypes : Atom :=
  mkNode "BTypes" [mkList [mkNode "SRow" [mkTok "Nat"]]]

def bTerms : Atom :=
  mkNode "BTerms" [mkList [
    mkNode "TDecl" [mkTok "Zero", mkList [], mkList [], mkTok "Nat"],
    mkNode "TDecl" [mkTok "Bad", mkList [], mkList [], mkTok "Nat"]
  ]]

def tyNat : Atom := mkNode "TyBase" [mkTok "Nat"]
def tySetNat : Atom := mkNode "TyColl" [mkTok "HashSet", tyNat]

def bJudgments : Atom :=
  mkNode "BJudgments" [mkList [
    mkNode "JInputs" [mkTok "ok", mkList [tyNat]],
    mkNode "JInputs" [mkTok "allOk", mkList [tySetNat]]
  ]]

def patZeroA : Atom := mkNode "PConst" [mkTok "Zero"]
def patVarXA : Atom := mkNode "PVar" [mkTok "x"]
def patEmptySetA : Atom := mkNode "PSetEmpty" []
def patSingleSetXA : Atom := mkNode "PSet" [mkList [mkNode "EElem" [patVarXA]]]

def callOkZeroA : Atom := mkNode "JApply" [mkTok "ok", mkList [mkNode "CArg" [patZeroA]]]
def callOkXA : Atom := mkNode "JApply" [mkTok "ok", mkList [mkNode "CArg" [patVarXA]]]
def callAllOkEmptyA : Atom := mkNode "JApply" [mkTok "allOk", mkList [mkNode "CArg" [patEmptySetA]]]
def callAllOkSingleXA : Atom := mkNode "JApply" [mkTok "allOk", mkList [mkNode "CArg" [patSingleSetXA]]]

def bInferences : Atom :=
  mkNode "BInferences" [mkList [
    mkNode "IConclusion" [mkTok "okZero", mkList [], callOkZeroA],
    mkNode "IConclusion" [mkTok "allOkEmpty", mkList [], callAllOkEmptyA],
    mkNode "IConditional" [
      mkTok "allOkSingle",
      mkList [mkNode "CBinding" [mkTok "x", tyNat]],
      mkList [mkNode "JPCall" [callOkXA]],
      callAllOkSingleXA
    ]
  ]]

/-- Concrete authored constant-fiber collection module (`Nat`, `Zero`, `Bad`, `ok(Nat)`,
`allOk(HashSet[Nat])`, `okZero`, `allOkEmpty`, `allOkSingle`). -/
def sampleFiles : ModuleGrammar.Files Atom where
  library := []
  main := mkNode "MFile" [
    mkList [],
    mkTok "SampleColl",
    mkList [
      mkNode "MTheory" [
        mkTok "Core",
        mkList [],
        mkNode "MBlocks" [bTypes, mkList [bTerms, bJudgments, bInferences]]
      ]
    ],
    mkNode "MEntry" [mkNode "MPathOne" [mkTok "Core"], mkList []]
  ]

theorem sampleFiles_live_isOk :
    (SharedJudgments.read sampleFiles).isOk = true := by decide +kernel

def sampleReading : SharedJudgments.Reading sampleFiles :=
  match h : SharedJudgments.read sampleFiles with
  | .ok r => r
  | .error _ => False.elim (by have hk := sampleFiles_live_isOk; rw [h] at hk; cases hk)

theorem sampleReading_core :
    (DependentJudgments.propose sampleReading.language.entry 16
      sampleReading.language.declarations).isSome = true ∧
    ConstantFiberLanguage sampleReading.language ∧
    sampleReading.language.instructions.length = 3 := by
  decide +kernel

theorem sampleReading_formed : sampleReading.Formed := by
  cases h : DependentJudgments.propose sampleReading.language.entry 16
      sampleReading.language.declarations with
  | none => exfalso; have hk := sampleReading_core.1; simp [h] at hk
  | some cert => exact DependentJudgments.accepted h

/-- Computable witness that `sampleReading.language` satisfies `ConstantFiberLanguage`. -/
theorem sampleReading_constantFiber : ConstantFiberLanguage sampleReading.language :=
  sampleReading_core.2.1

/-- Concrete instantiation of `authored_constantFiber_sharedEndpoint_iff` on `sampleFiles`,
with positive (`ok(Zero)`) and negative (`ok(Bad)`) derivation controls on both sides. -/
def samplePkg : ProjectedPackage sampleReading.language :=
  projectConstantFiber sampleReading.language sampleReading_constantFiber

theorem sampleILen3 : sampleReading.language.instructions.length = 3 := sampleReading_core.2.2
def sampleIdx0 : DependentJudgments.Index sampleReading.language :=
  ⟨0, sampleILen3.symm ▸ Nat.zero_lt_succ 2⟩
def sampleIdx1 : DependentJudgments.Index sampleReading.language :=
  ⟨1, sampleILen3.symm ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
def sampleIdx2 : DependentJudgments.Index sampleReading.language :=
  ⟨2, sampleILen3.symm ▸ Nat.lt_succ_self 2⟩

theorem samplePkg_dims :
    samplePkg.decls.constructors.length = 2 ∧
    samplePkg.decls.judgments.length = 2 ∧
    (sampleReading.language.instructions.get sampleIdx0).size = 0 := by
  decide +kernel

theorem samplePkg_clen : samplePkg.decls.constructors.length = 2 := samplePkg_dims.1
theorem samplePkg_jlen : samplePkg.decls.judgments.length = 2 := samplePkg_dims.2.1
theorem sampleSz0 : (sampleReading.language.instructions.get sampleIdx0).size = 0 := samplePkg_dims.2.2

def sampleC0 : Fin samplePkg.decls.constructors.length :=
  ⟨0, samplePkg_clen.symm ▸ Nat.zero_lt_succ 1⟩
def sampleC1 : Fin samplePkg.decls.constructors.length :=
  ⟨1, samplePkg_clen.symm ▸ Nat.lt_succ_self 1⟩
def sampleJ0 : Fin samplePkg.decls.judgments.length :=
  ⟨0, samplePkg_jlen.symm ▸ Nat.zero_lt_succ 1⟩

theorem sampleJ0_names : ((relations samplePkg.decls).entry (.inl sampleJ0)).names = [] :=
  samplePkg.judgments.judgment_mono sampleJ0

theorem sampleC0_names : ((baseSchemes samplePkg.decls).entry sampleC0).names = [] :=
  samplePkg.aligned.registered.ctor_mono sampleC0

theorem sampleC1_names : ((baseSchemes samplePkg.decls).entry sampleC1).names = [] :=
  samplePkg.aligned.registered.ctor_mono sampleC1

def sampleAfJ0 : Parameter ((relations samplePkg.decls).entry (.inl sampleJ0)).names →
    Ty samplePkg.sorts Empty :=
  fun ⟨v, hv⟩ => False.elim (by
    change v ∈ ((relations samplePkg.decls).entry (.inl sampleJ0)).names at hv
    rw [sampleJ0_names] at hv; cases hv)

def sampleAfC0 : Parameter ((baseSchemes samplePkg.decls).entry sampleC0).names →
    Ty samplePkg.sorts Empty :=
  fun ⟨v, hv⟩ => False.elim (by
    change v ∈ ((baseSchemes samplePkg.decls).entry sampleC0).names at hv
    rw [sampleC0_names] at hv; cases hv)

def sampleAfC1 : Parameter ((baseSchemes samplePkg.decls).entry sampleC1).names →
    Ty samplePkg.sorts Empty :=
  fun ⟨v, hv⟩ => False.elim (by
    change v ∈ ((baseSchemes samplePkg.decls).entry sampleC1).names at hv
    rw [sampleC1_names] at hv; cases hv)

private theorem list_metaArity_eq_singleton {H : Sorts} {V : Type}
    {xs : List (List (Ty H V) × Ty H V)} {t : Ty H V}
    (h : xs.map (fun p => (p.1.map Ty.expr, p.2.expr)) = [([], t.expr)]) :
    xs = [([], t)] := by
  cases xs with
  | nil => simp at h
  | cons p rest =>
      cases rest with
      | cons _ _ => simp at h
      | nil =>
          rcases p with ⟨bs, s⟩
          cases bs with
          | cons _ _ => simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h; cases h.1.1
          | nil =>
              simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true, true_and] at h
              cases s; cases t; simp only at h; subst h; rfl

def sampleσ0 : DependentJudgments.Assignment (sampleReading.language.instructions.get sampleIdx0).size 0 :=
  fun i => False.elim (Nat.not_lt_zero i.val (sampleSz0 ▸ i.isLt))
def sampleInst0 :=
  DependentJudgments.instantiate (sampleReading.language.instructions.get sampleIdx0) .nil [] sampleσ0

theorem sampleArityChecks :
    (Constructor.Operator.declared (cs := constructors samplePkg.decls)
      ⟨.inl sampleC0, sampleAfC0⟩).arity.isEmpty = true ∧
    (Constructor.Operator.declared (cs := constructors samplePkg.decls)
      ⟨.inl sampleC1, sampleAfC1⟩).arity.isEmpty = true ∧
    (arities samplePkg.decls Empty ⟨.inl sampleJ0, sampleAfJ0⟩).map (fun p => (p.1.map Ty.expr, p.2.expr)) =
      [([], (ctorResultSort (d := samplePkg.decls) sampleC0 sampleAfC0).expr)] ∧
    (arities samplePkg.decls Empty ⟨.inl sampleJ0, sampleAfJ0⟩).map (fun p => (p.1.map Ty.expr, p.2.expr)) =
      [([], (ctorResultSort (d := samplePkg.decls) sampleC1 sampleAfC1).expr)] := by
  decide +kernel

theorem sampleC0Ar : (Constructor.Operator.declared (cs := constructors samplePkg.decls)
    ⟨.inl sampleC0, sampleAfC0⟩).arity = [] :=
  List.isEmpty_iff.mp sampleArityChecks.1
theorem sampleC1Ar : (Constructor.Operator.declared (cs := constructors samplePkg.decls)
    ⟨.inl sampleC1, sampleAfC1⟩).arity = [] :=
  List.isEmpty_iff.mp sampleArityChecks.2.1
theorem sampleJ0Ar0 : arities samplePkg.decls Empty ⟨.inl sampleJ0, sampleAfJ0⟩ =
    [([], ctorResultSort (d := samplePkg.decls) sampleC0 sampleAfC0)] :=
  list_metaArity_eq_singleton sampleArityChecks.2.2.1
theorem sampleJ0Ar1 : arities samplePkg.decls Empty ⟨.inl sampleJ0, sampleAfJ0⟩ =
    [([], ctorResultSort (d := samplePkg.decls) sampleC1 sampleAfC1)] :=
  list_metaArity_eq_singleton sampleArityChecks.2.2.2

theorem sampleRuleChecks :
    (sampleReading.language.instructions.get sampleIdx0).conclusion.index.val = 0 ∧
    (sampleReading.language.instructions.get sampleIdx1).conclusion.index.val = 1 ∧
    (sampleReading.language.instructions.get sampleIdx2).conclusion.index.val = 1 ∧
    DependentJudgments.forward
      ((sampleReading.language.instructions.get sampleIdx0).conclusion.atSub sampleσ0).values =
      [.const (Lean.Name.mkSimple "Zero")] ∧
    samplePkg.names.ctorName ⟨sampleC0, sampleAfC0⟩ = Lean.Name.mkSimple "Zero" ∧
    samplePkg.names.ctorName ⟨sampleC1, sampleAfC1⟩ = Lean.Name.mkSimple "Bad" ∧
    (DependentJudgments.propose sampleReading.language.entry 4 sampleInst0.obligations.checks).isSome = true ∧
    sampleInst0.obligations.children = [] := by
  decide +kernel

theorem sampleInst0Valid :
    DependentJudgments.Valid sampleReading.language.entry sampleInst0.obligations.checks := by
  cases hP : DependentJudgments.propose sampleReading.language.entry 4 sampleInst0.obligations.checks with
  | none => exfalso; have hk := sampleRuleChecks.2.2.2.2.2.2.1; simp [hP] at hk
  | some _ => exact DependentJudgments.proposed _ 4 _ hP

private theorem sample_controls_of
    {files : ModuleGrammar.Files Atom}
    (r : SharedJudgments.Reading files)
    (hFormed : r.Formed)
    (P : ProjectedPackage r.language)
    (c0 c1 : Fin P.decls.constructors.length)
    (j0 : Fin P.decls.judgments.length)
    (hj0Val : j0.val = 0)
    (afJ0 : Parameter ((relations P.decls).entry (.inl j0)).names → Ty P.sorts Empty)
    (afC0 : Parameter ((baseSchemes P.decls).entry c0).names → Ty P.sorts Empty)
    (afC1 : Parameter ((baseSchemes P.decls).entry c1).names → Ty P.sorts Empty)
    (hC0Ar : (Constructor.Operator.declared (cs := constructors P.decls) ⟨.inl c0, afC0⟩).arity = [])
    (hC1Ar : (Constructor.Operator.declared (cs := constructors P.decls) ⟨.inl c1, afC1⟩).arity = [])
    (hJ0Ar0 : arities P.decls Empty ⟨.inl j0, afJ0⟩ = [([], ctorResultSort (d := P.decls) c0 afC0)])
    (hJ0Ar1 : arities P.decls Empty ⟨.inl j0, afJ0⟩ = [([], ctorResultSort (d := P.decls) c1 afC1)])
    (hILen3 : r.language.instructions.length = 3)
    (idx0 idx1 idx2 : DependentJudgments.Index r.language)
    (hIdx0Val : idx0.val = 0)
    (hIdx1Val : idx1.val = 1)
    (hIdx2Val : idx2.val = 2)
    (hSz0 : (r.language.instructions.get idx0).size = 0)
    (σ0 : DependentJudgments.Assignment (r.language.instructions.get idx0).size 0)
    (hRule0Idx : (r.language.instructions.get idx0).conclusion.index.val = 0)
    (hRule1Idx : (r.language.instructions.get idx1).conclusion.index.val = 1)
    (hRule2Idx : (r.language.instructions.get idx2).conclusion.index.val = 1)
    (hRule0Fwd : DependentJudgments.forward
      ((r.language.instructions.get idx0).conclusion.atSub σ0).values =
      [.const (Lean.Name.mkSimple "Zero")])
    (hCtor0Name : P.names.ctorName ⟨c0, afC0⟩ = Lean.Name.mkSimple "Zero")
    (hCtor1Name : P.names.ctorName ⟨c1, afC1⟩ = Lean.Name.mkSimple "Bad")
    (hInst0Valid : DependentJudgments.Valid r.language.entry
      (DependentJudgments.instantiate (r.language.instructions.get idx0) .nil [] σ0).obligations.checks)
    (hInst0NoCh : (DependentJudgments.instantiate (r.language.instructions.get idx0) .nil [] σ0).obligations.children = []) :
    (∀ (q : FamilyFormation.Request P.decls (emptyFrame P.decls))
       (hDecl : DeclaredOnly (CollRegistered r.language) P.decls q),
        (FamilyFormation.DerivesOf P.family (emptyFrame P.decls)
            (canonicalInterpretation P.decls) q ↔
          r.Derives (translateRequest P.judgments q hDecl)) ∧
        (FamilyFormation.DerivesOf P.family (emptyFrame P.decls)
            (canonicalInterpretation P.decls) q ↔
          ∃ moves, r.check (translateRequest P.judgments q hDecl) moves)) ∧
    (∃ (qPos : FamilyFormation.Request P.decls (emptyFrame P.decls))
       (hPosDecl : DeclaredOnly (CollRegistered r.language) P.decls qPos),
        FamilyFormation.DerivesOf P.family (emptyFrame P.decls)
          (canonicalInterpretation P.decls) qPos ∧
        r.Derives (translateRequest P.judgments qPos hPosDecl)) ∧
    (∃ (qNeg : FamilyFormation.Request P.decls (emptyFrame P.decls))
       (hNegDecl : DeclaredOnly (CollRegistered r.language) P.decls qNeg),
        ¬ FamilyFormation.DerivesOf P.family (emptyFrame P.decls)
            (canonicalInterpretation P.decls) qNeg ∧
        ¬ r.Derives (translateRequest P.judgments qNeg hNegDecl)) := by
  have hIff : ∀ (q : FamilyFormation.Request P.decls (emptyFrame P.decls))
      (hDecl : DeclaredOnly (CollRegistered r.language) P.decls q),
      ((FamilyFormation.programOf P.family (emptyFrame P.decls)
            (canonicalInterpretation P.decls)).leastModel q () ↔
        r.program.leastModel (translateRequest P.judgments q hDecl) ()) ∧
      (FamilyFormation.DerivesOf P.family (emptyFrame P.decls)
            (canonicalInterpretation P.decls) q ↔
        r.Derives (translateRequest P.judgments q hDecl)) ∧
      (FamilyFormation.DerivesOf P.family (emptyFrame P.decls)
            (canonicalInterpretation P.decls) q ↔
        ∃ moves, r.check (translateRequest P.judgments q hDecl) moves) ∧
      (FamilyFormation.DerivesOf P.family (emptyFrame P.decls)
            (canonicalInterpretation P.decls) q ↔
        ∃ e moves, r.accepts e (translateRequest P.judgments q hDecl) moves) := by
    intro q hDecl
    have hRes := constantFiber_sharedEndpointOf_iff P.aligned hFormed q hDecl
    rw [P.aligned_judgments] at hRes
    exact hRes
  let tZero : Item (emptyFrame P.decls) [] (ctorResultSort (d := P.decls) c0 afC0) :=
    Term.op (.inl ⟨.declared ⟨.inl c0, afC0⟩, rfl⟩)
      (castArgsArity (T := Sig (baseSchemes P.decls) (emptyFrame P.decls)) hC0Ar.symm .nil)
  let tBad : Item (emptyFrame P.decls) [] (ctorResultSort (d := P.decls) c1 afC1) :=
    Term.op (.inl ⟨.declared ⟨.inl c1, afC1⟩, rfl⟩)
      (castArgsArity (T := Sig (baseSchemes P.decls) (emptyFrame P.decls)) hC1Ar.symm .nil)
  let qPos : FamilyFormation.Request P.decls (emptyFrame P.decls) :=
    ⟨[], [], ⟨⟨.inl j0, afJ0⟩,
      castArgsArity (T := Sig (baseSchemes P.decls) (emptyFrame P.decls)) hJ0Ar0.symm
        (.cons (bs := []) tZero .nil)⟩⟩
  let qNeg : FamilyFormation.Request P.decls (emptyFrame P.decls) :=
    ⟨[], [], ⟨⟨.inl j0, afJ0⟩,
      castArgsArity (T := Sig (baseSchemes P.decls) (emptyFrame P.decls)) hJ0Ar1.symm
        (.cons (bs := []) tBad .nil)⟩⟩
  have castSF : ∀ {ps₁ ps₂ : List (MetaArity (Sig (baseSchemes P.decls) (emptyFrame P.decls)))}
      (h : ps₁ = ps₂)
      (args : Args (Sig (baseSchemes P.decls) (emptyFrame P.decls)) ps₁ []),
      SpliceFreeArgs args →
      SpliceFreeArgs (castArgsArity (T := Sig (baseSchemes P.decls) (emptyFrame P.decls)) h args) := by
    intro ps₁ ps₂ h args hSF; subst h; exact hSF
  have castEmbed : ∀ {ps₁ ps₂ : List (MetaArity (Sig (baseSchemes P.decls) (emptyFrame P.decls)))}
      (h : ps₁ = ps₂)
      (args : Args (Sig (baseSchemes P.decls) (emptyFrame P.decls)) ps₁ []),
      embedFoldArgs P.names
        (castArgsArity (T := Sig (baseSchemes P.decls) (emptyFrame P.decls)) h args) =
      embedFoldArgs P.names args := by
    intro ps₁ ps₂ h args; subst h; rfl
  have hPosDecl : DeclaredOnly (CollRegistered r.language) P.decls qPos :=
    ⟨(fun _ h => by cases h),
     ⟨⟨j0, rfl⟩, castSF hJ0Ar0.symm _ ⟨rfl, castSF hC0Ar.symm _ trivial, trivial⟩⟩,
     (fun _ h => by cases h)⟩
  have hNegDecl : DeclaredOnly (CollRegistered r.language) P.decls qNeg :=
    ⟨(fun _ h => by cases h),
     ⟨⟨j0, rfl⟩, castSF hJ0Ar1.symm _ ⟨rfl, castSF hC1Ar.symm _ trivial, trivial⟩⟩,
     (fun _ h => by cases h)⟩
  have hPosLive : r.Derives (translateRequest P.judgments qPos hPosDecl) := by
    have hResEq : (DependentJudgments.instantiate (r.language.instructions.get idx0) .nil [] σ0).result =
        translateRequest P.judgments qPos hPosDecl := by
      have hGoal : translateCall P.judgments qPos.conclusion hPosDecl.2.1 =
          (r.language.instructions.get idx0).conclusion.atSub σ0 := by
        apply call_eq_of_index_forward
        · rw [ConstantFiberCollections.translateCall_index P.judgments qPos.conclusion hPosDecl.2.1 rfl]
          exact Fin.ext (hj0Val.trans hRule0Idx.symm)
        · rw [ConstantFiberCollections.translateCall_forward P.judgments qPos.conclusion hPosDecl.2.1,
            hRule0Fwd]
          dsimp only [qPos, tZero]
          rw [castEmbed]
          simp only [embedFoldArgs, embedFold, castEmbed, List.foldl_nil, abstract, hCtor0Name]
      exact (congrArg (DependentJudgments.Request.mk 0 .nil []) hGoal).symm
    rw [← hResEq]
    exact DependentJudgments.OpenProof.rule idx0 .nil [] σ0 hInst0Valid
      (fun c hc => by rw [hInst0NoCh] at hc; cases hc)
  have hFwdNeg0 : DependentJudgments.forward (translateRequest P.judgments qNeg hNegDecl).goal.values =
      [.const (Lean.Name.mkSimple "Bad")] := by
    change DependentJudgments.forward (translateCall P.judgments qNeg.conclusion hNegDecl.2.1).values = _
    rw [ConstantFiberCollections.translateCall_forward P.judgments qNeg.conclusion hNegDecl.2.1]
    dsimp only [qNeg, tBad]
    rw [castEmbed]
    simp only [embedFoldArgs, embedFold, castEmbed, List.foldl_nil, abstract, hCtor1Name]
    rfl
  have hGoalIdxNeg0 : (translateRequest P.judgments qNeg hNegDecl).goal.index.val = 0 := by
    change (translateCall P.judgments qNeg.conclusion hNegDecl.2.1).index.val = 0
    rw [ConstantFiberCollections.translateCall_index P.judgments qNeg.conclusion hNegDecl.2.1 rfl]
    exact hj0Val
  have hNegLive : ¬ r.Derives (translateRequest P.judgments qNeg hNegDecl) := by
    intro hDer
    generalize hReq : translateRequest P.judgments qNeg hNegDecl = req at hDer
    cases hDer with
    | premise _ h => cases h
    | @hypothesis n Γ hs j hMem _ =>
        have hDepth : 0 = n := by
          have := congrArg DependentJudgments.Request.depth hReq
          simpa [translateRequest, qNeg] using this
        subst hDepth
        have hNoH : hs = [] := by
          have hHeq : HEq (translateRequest P.judgments qNeg hNegDecl).assumptions hs := by
            rw [hReq]
          exact (eq_of_heq hHeq).symm
        rw [hNoH] at hMem; cases hMem
    | @rule idx n Γ hs σ _ _ =>
        have hDepth : 0 = n := by
          have := congrArg DependentJudgments.Request.depth hReq
          simpa [translateRequest, DependentJudgments.instantiate, qNeg] using this
        subst hDepth
        have hGoalEq : (translateRequest P.judgments qNeg hNegDecl).goal =
            (r.language.instructions.get idx).conclusion.atSub σ := by
          have hHeq : HEq (translateRequest P.judgments qNeg hNegDecl).goal
              ((r.language.instructions.get idx).conclusion.atSub σ) := by
            rw [hReq]; rfl
          exact eq_of_heq hHeq
        have hGoalIdx : ((r.language.instructions.get idx).conclusion.atSub σ).index.val = 0 := by
          rw [← hGoalEq]; exact hGoalIdxNeg0
        have hIdxEq : idx = idx0 := by
          have h0 : idx.val < 3 := hILen3 ▸ idx.isLt
          have h1 : (r.language.instructions.get idx).conclusion.index.val = 0 := by
            simpa [DependentJudgments.Call.atSub] using hGoalIdx
          match hV : idx.val, h0 with
          | 0, _ => exact Fin.ext (hV.trans hIdx0Val.symm)
          | 1, _ =>
              have : idx = idx1 := Fin.ext (hV.trans hIdx1Val.symm)
              rw [this, hRule1Idx] at h1; cases h1
          | 2, _ =>
              have : idx = idx2 := Fin.ext (hV.trans hIdx2Val.symm)
              rw [this, hRule2Idx] at h1; cases h1
        have hFwdEq : DependentJudgments.forward
            ((r.language.instructions.get idx).conclusion.atSub σ).values =
            [.const (Lean.Name.mkSimple "Bad")] := by
          rw [← hGoalEq]; exact hFwdNeg0
        have hFwdRule0 : DependentJudgments.forward
            ((r.language.instructions.get idx).conclusion.atSub σ).values =
            [.const (Lean.Name.mkSimple "Zero")] := by
          subst hIdxEq
          have hEqσ : σ = σ0 := funext fun i =>
            False.elim (Nat.not_lt_zero i.val (hSz0 ▸ i.isLt))
          rw [hEqσ]
          exact hRule0Fwd
        have hContra : ([.const (Lean.Name.mkSimple "Zero")] : List (Tower.Tm 0)) =
            [.const (Lean.Name.mkSimple "Bad")] := hFwdRule0.symm.trans hFwdEq
        simp only [List.cons.injEq, Tm.const.injEq, and_true] at hContra
        exact (by decide : Lean.Name.mkSimple "Zero" ≠ Lean.Name.mkSimple "Bad") hContra
  refine ⟨fun q hDecl => ⟨(hIff q hDecl).2.1, (hIff q hDecl).2.2.1⟩,
    ⟨qPos, hPosDecl, (hIff qPos hPosDecl).2.1.mpr hPosLive, hPosLive⟩,
    ⟨qNeg, hNegDecl, fun h => hNegLive ((hIff qNeg hNegDecl).2.1.mp h), hNegLive⟩⟩

theorem sampleFiles_endpoint_and_controls :
    let P := projectConstantFiber sampleReading.language sampleReading_constantFiber
    (∀ (q : FamilyFormation.Request P.decls (emptyFrame P.decls))
       (hDecl : DeclaredOnly (CollRegistered sampleReading.language) P.decls q),
        (FamilyFormation.DerivesOf P.family (emptyFrame P.decls)
            (canonicalInterpretation P.decls) q ↔
          sampleReading.Derives (translateRequest P.judgments q hDecl)) ∧
        (FamilyFormation.DerivesOf P.family (emptyFrame P.decls)
            (canonicalInterpretation P.decls) q ↔
          ∃ moves, sampleReading.check (translateRequest P.judgments q hDecl) moves)) ∧
    (∃ (qPos : FamilyFormation.Request P.decls (emptyFrame P.decls))
       (hPosDecl : DeclaredOnly (CollRegistered sampleReading.language) P.decls qPos),
        FamilyFormation.DerivesOf P.family (emptyFrame P.decls)
          (canonicalInterpretation P.decls) qPos ∧
        sampleReading.Derives (translateRequest P.judgments qPos hPosDecl)) ∧
    (∃ (qNeg : FamilyFormation.Request P.decls (emptyFrame P.decls))
       (hNegDecl : DeclaredOnly (CollRegistered sampleReading.language) P.decls qNeg),
        ¬ FamilyFormation.DerivesOf P.family (emptyFrame P.decls)
            (canonicalInterpretation P.decls) qNeg ∧
        ¬ sampleReading.Derives (translateRequest P.judgments qNeg hNegDecl)) :=
  sample_controls_of sampleReading sampleReading_formed samplePkg
    sampleC0 sampleC1 sampleJ0 rfl sampleAfJ0 sampleAfC0 sampleAfC1
    sampleC0Ar sampleC1Ar sampleJ0Ar0 sampleJ0Ar1
    sampleILen3 sampleIdx0 sampleIdx1 sampleIdx2 rfl rfl rfl sampleSz0 sampleσ0
    sampleRuleChecks.1 sampleRuleChecks.2.1 sampleRuleChecks.2.2.1
    sampleRuleChecks.2.2.2.1 sampleRuleChecks.2.2.2.2.1 sampleRuleChecks.2.2.2.2.2.1
    sampleInst0Valid sampleRuleChecks.2.2.2.2.2.2.2

/-! ### Control B: Negative separation control — genuine dependent-index language refused -/

def depOp (name : String) (fields : List Atom) (res : Atom) : Atom :=
  mkNode "ORow" [mkTok name, mkList fields, res]

def depBinder (name : String) (ty : Atom) : Atom :=
  mkNode "OPSimple" [mkNode "IBinder" [mkTok name, ty]]

def itName (s : String) : Atom := mkNode "ITName" [mkTok s]
def itApp (f x : Atom) : Atom := mkNode "ITApp" [f, x]

def depBOperations : Atom :=
  mkNode "BOperations" [mkTok "Operations", mkList [
    depOp "U" [] (itName "Type"),
    depOp "El" [depBinder "a" (itName "U")] (itName "Type"),
    depOp "Nat" [] (itName "U"),
    depOp "Zero" [] (itApp (itName "El") (itName "Nat"))
  ]]

def depBJudgments : Atom :=
  mkNode "BJudgments" [mkList [
    mkNode "JTelescope" [mkTok "closed", mkList [
      depBinder "a" (itName "U"),
      depBinder "x" (itApp (itName "El") (itName "a"))
    ]]
  ]]

def depBInferences : Atom :=
  mkNode "BInferences" [mkList [
    mkNode "IConclusion" [mkTok "ClosedZero", mkList [],
      mkNode "JApply" [mkTok "closed", mkList [
        mkNode "CArg" [mkNode "PConst" [mkTok "Nat"]],
        mkNode "CArg" [mkNode "PConst" [mkTok "Zero"]]
      ]]]
  ]]

/-- Genuine dependent-index module (`U : Type`, `El (a : U) : Type`, `Nat : U`, `Zero : El Nat`,
dependent judgment `closed[a : U, x : El a]`, and `ClosedZero : closed(Nat, Zero)`). -/
def depFiles : ModuleGrammar.Files Atom where
  library := []
  main := mkNode "MFile" [
    mkList [],
    mkTok "DepIndexControl",
    mkList [
      mkNode "MTheory" [
        mkTok "Core",
        mkList [],
        mkNode "MBlocks" [depBOperations, mkList [depBJudgments, depBInferences]]
      ]
    ],
    mkNode "MEntry" [mkNode "MPathOne" [mkTok "Core"], mkList []]
  ]

theorem depFiles_live_isOk :
    (SharedJudgments.read depFiles).isOk = true := by decide +kernel

def depReading : SharedJudgments.Reading depFiles :=
  match h : SharedJudgments.read depFiles with
  | .ok r => r
  | .error _ => False.elim (by have hk := depFiles_live_isOk; rw [h] at hk; cases hk)

theorem depReading_facts :
    (DependentJudgments.propose depReading.language.entry 8
      depReading.language.declarations).isSome = true ∧
    ¬ ConstantFiberLanguage depReading.language := by
  decide +kernel

/-- `depReading` is a well-formed live dependent language. -/
theorem depReading_formed : depReading.Formed := by
  cases h : DependentJudgments.propose depReading.language.entry 8
      depReading.language.declarations with
  | none => exfalso; have hk := depReading_facts.1; simp [h] at hk
  | some cert => exact DependentJudgments.accepted h

/-- Negative separation control: the genuine dependent-index language (`U`, `El (a : U)`,
`closed[a : U, x : El a]`) is refused by `ConstantFiberLanguage`. -/
theorem depReading_not_constantFiber : ¬ ConstantFiberLanguage depReading.language :=
  depReading_facts.2

end Controls

#print axioms authored_constantFiber_sharedEndpoint_iff
#print axioms Controls.sampleFiles_endpoint_and_controls
#print axioms Controls.depReading_formed
#print axioms Controls.depReading_not_constantFiber

end Mettapedia.GSLT.Compilation.Correctness.AuthoredConstantFiber
