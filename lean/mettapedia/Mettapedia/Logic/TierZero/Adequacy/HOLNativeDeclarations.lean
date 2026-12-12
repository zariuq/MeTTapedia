module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationMachine

/-! Soundness of conservative graph declarations against registered HOL. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarations

open Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.Languages.OpenTheory.SignatureFormation
open Mettapedia.Languages.HOLLight.DefinitionAdapters
open HOLNativeTermGraph HOLNativeSignature HOLNativeInference HOLNativePreservation
open HOLNativeHosted (licensedSince licensedGraph segment_iff new_constant_licensed)

/-! ## 5. Globally Injective Fresh-Slot Update & Registry-Transport Theorems -/

/-- Update an injective symbol assignment `f : Nat → α` at fresh slot `k` to `v`
while preserving global injectivity on `Nat` and leaving every slot `< k` unchanged. -/
noncomputable def updateFresh {α : Type*} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  open Classical in
  if h : ∃ j, f j = v then
    f ∘ Equiv.swap k (Classical.choose h)
  else
    Function.update f k v

theorem updateFresh_self {α : Type*} (f : Nat → α) (k : Nat) (v : α) :
    updateFresh f k v k = v := by
  classical
  unfold updateFresh
  split
  · rename_i h
    simp [Equiv.swap_apply_left, Classical.choose_spec h]
  · simp

theorem updateFresh_of_lt {α : Type*} {f : Nat → α} {k : Nat} {v : α}
    (fresh : ∀ i < k, f i ≠ v) {i : Nat} (hi : i < k) :
    updateFresh f k v i = f i := by
  classical
  unfold updateFresh
  split
  · rename_i h
    have hkj : k ≤ Classical.choose h := by
      by_contra hlt
      exact fresh _ (Nat.lt_of_not_ge hlt) (Classical.choose_spec h)
    have hne1 : i ≠ k := Nat.ne_of_lt hi
    have hne2 : i ≠ Classical.choose h := Nat.ne_of_lt (lt_of_lt_of_le hi hkj)
    simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  · simp [Nat.ne_of_lt hi]

theorem updateFresh_injective {α : Type*} {f : Nat → α} (hf : Function.Injective f)
    (k : Nat) (v : α) : Function.Injective (updateFresh f k v) := by
  classical
  unfold updateFresh
  split
  · exact hf.comp (Equiv.swap k _).injective
  · rename_i hnone
    intro x y hxy
    by_cases hx : x = k <;> by_cases hy : y = k
    · exact hx.trans hy.symm
    · simp [Function.update, hx, hy] at hxy
      exact False.elim (hnone ⟨y, hxy.symm⟩)
    · simp [Function.update, hx, hy] at hxy
      exact False.elim (hnone ⟨x, hxy⟩)
    · simp [Function.update, hx, hy] at hxy
      exact hf hxy

/-- Correspondence between a native `DeclTable` and an independent HOL Light
`TheoryContext`, relating numeric IDs to globally injective `TypeOp`/`Const` maps
and keeping the type and constant namespaces synchronized. -/
structure TableSync (dt : DeclTable) (ctx : TheoryContext) (g : Graph)
    (ops : Id → TypeOp) (consts : Id → Const) (τ : Id → Ty) : Prop where
  aligned : dt.aligned = true
  schemesLive : ∀ (i s : Id), dt.registry.schemes[i]? = some s → s < g.types.size
  opInjective : Function.Injective ops
  constInjective : Function.Injective consts
  interprets : Interprets dt.registry ctx.signature ops consts τ
  typeNames_ok : ∀ (i : Id) (n : Name), dt.typeNames[i]? = some n →
    DefinitionAdapters.operatorName (ops i) = n
  constNames_ok : ∀ (i : Id) (n : Name), dt.constNames[i]? = some n →
    DefinitionAdapters.constantName (consts i) = n
  typeNames_cover : ∀ n, DefinedSymbolName.typeOperator n ∈ ctx.names →
    ∃ (i : Id), dt.typeNames[i]? = some n
  constNames_cover : ∀ n, DefinedSymbolName.constant n ∈ ctx.names →
    ∃ (i : Id), dt.constNames[i]? = some n

theorem TableSync.typeNameFresh_not_mem {dt ctx g ops consts τ}
    (sync : TableSync dt ctx g ops consts τ) {n : Name}
    (fresh : dt.typeNameFresh n = true) :
    DefinedSymbolName.typeOperator n ∉ ctx.names := by
  intro hmem
  obtain ⟨i, hi⟩ := sync.typeNames_cover n hmem
  simp only [DeclTable.typeNameFresh, Bool.not_eq_true'] at fresh
  have hnotmem : n ∉ dt.typeNames := by simpa [Array.contains_iff_mem] using fresh
  exact hnotmem (Array.mem_of_getElem? hi)

theorem TableSync.constNameFresh_not_mem {dt ctx g ops consts τ}
    (sync : TableSync dt ctx g ops consts τ) {n : Name}
    (fresh : dt.constNameFresh n = true) :
    DefinedSymbolName.constant n ∉ ctx.names := by
  intro hmem
  obtain ⟨i, hi⟩ := sync.constNames_cover n hmem
  simp only [DeclTable.constNameFresh, Bool.not_eq_true'] at fresh
  have hnotmem : n ∉ dt.constNames := by simpa [Array.contains_iff_mem] using fresh
  exact hnotmem (Array.mem_of_getElem? hi)

theorem TableSync.const_fresh_slot {dt ctx g ops consts τ}
    (sync : TableSync dt ctx g ops consts τ) {n : Name} {p : ConstProvenance}
    (fresh : dt.constNameFresh n = true) :
    ∀ i < dt.registry.schemes.size, consts i ≠ Const.mk n p := by
  intro i hi heq
  have hsz : dt.constNames.size = dt.registry.schemes.size := by
    simpa [DeclTable.aligned] using (Bool.and_eq_true_iff.mp sync.aligned).2
  have hget : dt.constNames[i]? = some dt.constNames[i] := Array.getElem?_eq_getElem (hsz ▸ hi)
  have hname := sync.constNames_ok i _ hget
  rw [heq] at hname
  have hn : n = dt.constNames[i] := hname
  simp only [DeclTable.constNameFresh, Bool.not_eq_true'] at fresh
  have hnotmem : n ∉ dt.constNames := by simpa [Array.contains_iff_mem] using fresh
  exact hnotmem (hn ▸ Array.mem_of_getElem? hget)

theorem TableSync.op_fresh_slot {dt ctx g ops consts τ}
    (sync : TableSync dt ctx g ops consts τ) {n : Name} {p : TypeOpProvenance}
    (fresh : dt.typeNameFresh n = true) :
    ∀ i < dt.registry.arities.size, ops i ≠ TypeOp.mk n p := by
  intro i hi heq
  have hsz : dt.typeNames.size = dt.registry.arities.size := by
    simpa [DeclTable.aligned] using (Bool.and_eq_true_iff.mp sync.aligned).1
  have hget : dt.typeNames[i]? = some dt.typeNames[i] := Array.getElem?_eq_getElem (hsz ▸ hi)
  have hname := sync.typeNames_ok i _ hget
  rw [heq] at hname
  have hn : n = dt.typeNames[i] := hname
  simp only [DeclTable.typeNameFresh, Bool.not_eq_true'] at fresh
  have hnotmem : n ∉ dt.typeNames := by simpa [Array.contains_iff_mem] using fresh
  exact hnotmem (hn ▸ Array.mem_of_getElem? hget)

/-- Semantic licensing invariant preserved across arbitrary sequences of fixed-world
steps, constant definitions, and two-output type definitions. -/
structure GraphLicensed (reg : Registry) (sig : SignatureFormation.Signature)
    (g : Graph) (ops : Id → TypeOp) (consts : Id → Const) (τ : Id → Ty) : Prop where
  types : ∀ (i : Id) (row : TyKey), g.types[i]? = some row → typeLicensed reg row = true
  consts : ∀ (i : Id) (row : TermNode) (c a : Id), g.terms[i]? = some row → row.key = .const c a →
    c < reg.schemes.size ∧ ConstantInstance sig (consts c) (τ a)

theorem GraphLicensed.of_licensedSince {reg : Registry} {sig : SignatureFormation.Signature}
    {g : Graph} {ops : Id → TypeOp} {consts : Id → Const} {τ : Id → Ty}
    (auth : Interprets reg sig ops consts τ) (model : TypeModel g ops τ)
    (lic : licensedSince reg 0 0 g = true) :
    GraphLicensed reg sig g ops consts τ where
  types := by
    intro i row hget
    have hlt := (Array.getElem?_eq_some_iff.mp hget).1
    have hok := ((segment_iff ..).mp (Bool.and_eq_true_iff.mp lic).1).2 i (Nat.zero_le _) hlt
    simpa [hget] using hok
  consts := by
    intro i row c a hget hk
    have hlt := (Array.getElem?_eq_some_iff.mp hget).1
    have hok := ((segment_iff ..).mp (Bool.and_eq_true_iff.mp lic).2).2 i (Nat.zero_le _) hlt
    simp only [hget, Option.any_some, termLicensed, hk, Option.any_eq_true] at hok
    obtain ⟨_, hfound, _⟩ := hok
    exact ⟨(Array.getElem?_eq_some_iff.mp hfound).1,
      new_constant_licensed auth model lic (Nat.zero_le i) hget hk⟩

/-- Every graph-licensed type retains the exact same `Ty` meaning when `ops` is
updated only at indices `≥ reg.arities.size`. -/
theorem type_agreement_updated {reg : Registry} {sig : SignatureFormation.Signature} {g h : Graph}
    {ops ops' : Id → TypeOp} {consts : Id → Const} {τ τ' : Id → Ty}
    (ext : Extends g h) (older : TypeOrder g)
    (lic : GraphLicensed reg sig g ops consts τ)
    (agreeOps : ∀ i < reg.arities.size, ops' i = ops i)
    (m1 : TypeModel g ops τ) (m2 : TypeModel h ops' τ')
    {i : Id} (hlt : i < g.types.size) :
    τ' i = τ i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hget : g.types[i]? = some g.types[i] := Array.getElem?_eq_getElem hlt
    cases hrow : g.types[i] with
    | var n =>
      rw [hrow] at hget
      rw [m2 i _ (ext.types hget), m1 i _ hget]
    | op sym args =>
      rw [hrow] at hget
      have htyLic := lic.types i _ hget
      simp only [typeLicensed, beq_iff_eq] at htyLic
      have hsymLt := (Array.getElem?_eq_some_iff.mp htyLic).1
      rw [m2 i _ (ext.types hget), m1 i _ hget]
      dsimp only
      rw [agreeOps sym hsymLt]
      apply congrArg (Ty.op (ops sym))
      apply List.map_congr_left
      intro j hj
      have hji := older i sym args hget j hj
      exact ih j hji (lt_trans hji hlt)

private theorem plainRun_const_ty {g : Graph} {n : Nat} {a b : Array Summary}
    (run : HOLNativeTermGraph.SummaryChecker.plainRun g n a = some b)
    (prev : ∀ i, i < a.size → ∀ row c ty, g.terms[i]? = some row → row.key = .const c ty → ty < g.types.size) :
    ∀ i, i < b.size → ∀ row c ty, g.terms[i]? = some row → row.key = .const c ty → ty < g.types.size := by
  induction n generalizing a with
  | zero => cases run; exact prev
  | succ n ih =>
    obtain ⟨mid, hstep, hrest⟩ := Option.bind_eq_some_iff.mp run
    apply ih hrest
    intro i hi row c ty hget hk
    obtain ⟨node, hnode, htail⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨s, hform, htail⟩ := Option.bind_eq_some_iff.mp htail
    obtain ⟨_, _, hdone⟩ := Option.bind_eq_some_iff.mp htail
    cases Option.some.inj hdone
    by_cases hold : i < a.size
    · exact prev i hold row c ty hget hk
    · have heq : i = a.size := by simp at hi; omega
      subst heq
      have hne := Option.some.inj (hnode.symm.trans hget)
      subst hne
      simp only [HOLNativeTermGraph.SummaryChecker.rowSummary, hk] at hform
      split at hform
      · assumption
      · contradiction

theorem checkTerms_const_ty {g : Graph} {cs : Array Summary}
    (hchk : checkTerms g = some cs) {i c ty : Id} {row : TermNode}
    (hget : g.terms[i]? = some row) (hk : row.key = .const c ty) : ty < g.types.size := by
  unfold checkTerms at hchk
  obtain ⟨_, _, h1⟩ := Option.bind_eq_some_iff.mp hchk
  obtain ⟨rows, hrun, h2⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨_, hsz, hret⟩ := Option.bind_eq_some_iff.mp h2
  cases Option.some.inj hret
  have hlt : i < cs.size := by
    have hs : cs.size = g.terms.size := HOLNativeTermGraph.SummaryChecker.guard_true hsz
    rw [hs]
    exact (Array.getElem?_eq_some_iff.mp hget).1
  exact plainRun_const_ty hrun (fun _ h => by simp at h) i hlt row c ty hget hk

theorem GraphLicensed.extend {reg reg' : Registry} {sig sig' : SignatureFormation.Signature}
    {g h : Graph} {ops ops' : Id → TypeOp} {consts consts' : Id → Const} {τ τ' : Id → Ty}
    (ext : Extends g h) (older : TypeOrder g)
    (oldLic : GraphLicensed reg sig g ops consts τ)
    (checkedG : ∃ cs, checkTerms g = some cs)
    (m1 : TypeModel g ops τ) (m2 : TypeModel h ops' τ')
    (auth' : Interprets reg' sig' ops' consts' τ')
    (incSig : sig.Includes sig')
    (schemesLe : reg.schemes.size ≤ reg'.schemes.size)
    (agreeOps : ∀ i < reg.arities.size, ops' i = ops i)
    (agreeConsts : ∀ i < reg.schemes.size, consts' i = consts i)
    (monoTy : ∀ k, typeLicensed reg k = true → typeLicensed reg' k = true)
    (newLic : licensedSince reg' g.types.size g.terms.size h = true) :
    GraphLicensed reg' sig' h ops' consts' τ' where
  types := by
    intro i row hget
    by_cases hold : i < g.types.size
    · have hg : g.types[i]? = some g.types[i] := Array.getElem?_eq_getElem hold
      have heq : g.types[i] = row := Option.some.inj ((ext.types hg).symm.trans hget)
      subst heq
      exact monoTy _ (oldLic.types i _ hg)
    · have hlt := (Array.getElem?_eq_some_iff.mp hget).1
      have hok := ((segment_iff ..).mp (Bool.and_eq_true_iff.mp newLic).1).2 i
        (Nat.le_of_not_gt hold) hlt
      simpa [hget] using hok
  consts := by
    intro i row c a hget hk
    by_cases hold : i < g.terms.size
    · have hg : g.terms[i]? = some g.terms[i] := Array.getElem?_eq_getElem hold
      have heq : g.terms[i] = row := Option.some.inj ((ext.terms hg).symm.trans hget)
      subst heq
      obtain ⟨hclt, hinst⟩ := oldLic.consts i _ c a hg hk
      obtain ⟨cs, hchk⟩ := checkedG
      have haLt : a < g.types.size := checkTerms_const_ty hchk hg hk
      have htauEq := type_agreement_updated ext older oldLic agreeOps m1 m2 haLt
      refine ⟨lt_of_lt_of_le hclt schemesLe, ?_⟩
      rw [agreeConsts c hclt, htauEq]
      exact hinst.mono incSig
    · have hlt := (Array.getElem?_eq_some_iff.mp hget).1
      have hok := ((segment_iff ..).mp (Bool.and_eq_true_iff.mp newLic).2).2 i
        (Nat.le_of_not_gt hold) hlt
      simp only [hget, Option.any_some, termLicensed, hk, Option.any_eq_true] at hok
      obtain ⟨_, hfound, _⟩ := hok
      exact ⟨(Array.getElem?_eq_some_iff.mp hfound).1,
        new_constant_licensed auth' m2 newLic (Nat.le_of_not_gt hold) hget hk⟩

/-- Every previously licensed located term retains the exact same `Located` meaning when
`ops` and `consts` are updated only at fresh indices `≥ reg.arities.size` / `≥ reg.schemes.size`. -/
theorem located_transport {reg : Registry} {sig : SignatureFormation.Signature} {g h : Graph}
    {ops ops' : Id → TypeOp} {consts consts' : Id → Const} {τ τ' : Id → Ty}
    (ext : Extends g h) (older : TypeOrder g)
    (lic : GraphLicensed reg sig g ops consts τ)
    (agreeOps : ∀ i < reg.arities.size, ops' i = ops i)
    (agreeConsts : ∀ i < reg.schemes.size, consts' i = consts i)
    (m1 : TypeModel g ops τ) (m2 : TypeModel h ops' τ')
    {ctx : List Id} {i : Id} {t : DBTerm} (loc : Located τ consts g ctx i t) :
    Located τ' consts' h ctx i t := by
  have htyOk : ∀ j, j < g.types.size → τ' j = τ j := fun j hj =>
    type_agreement_updated ext older lic agreeOps m1 m2 hj
  induction loc with
  | const hkey live =>
    rename_i idx c ty ctx'
    obtain ⟨n, hget, hk⟩ := Option.map_eq_some_iff.mp hkey
    have hcLt := (lic.consts idx n c ty hget hk).1
    have hnew := Located.const (τ := τ') (κ := consts') (ctx := ctx') (ext.key hkey)
      (lt_of_lt_of_le live ext.types_size_le)
    simpa [agreeConsts c hcLt, htyOk ty live] using hnew
  | free hkey live =>
    rename_i idx name ty ctx'
    have hnew := Located.free (τ := τ') (κ := consts') (ctx := ctx') (ext.key hkey)
      (lt_of_lt_of_le live ext.types_size_le)
    simpa [htyOk ty live] using hnew
  | bound hkey slot => exact .bound (ext.key hkey) slot
  | app hkey _ _ ihf iha => exact .app (ext.key hkey) ihf iha
  | lam hkey live _ ihb =>
    have hnew := Located.lam (ext.key hkey) (lt_of_lt_of_le live ext.types_size_le) ihb
    simpa [htyOk _ live] using hnew

/-- Closed `TermAt` transport across fresh symbol-table and graph extensions. -/
theorem closed_termAt_transport {reg : Registry} {sig : SignatureFormation.Signature} {g h : Graph}
    {ops ops' : Id → TypeOp} {consts consts' : Id → Const} {τ τ' : Id → Ty}
    (ext : Extends g h) (checked : ∃ cs, checkTerms g = some cs)
    (lic : GraphLicensed reg sig g ops consts τ)
    (agreeOps : ∀ i < reg.arities.size, ops' i = ops i)
    (agreeConsts : ∀ i < reg.schemes.size, consts' i = consts i)
    (m1 : TypeModel g ops τ) (m2 : TypeModel h ops' τ')
    (arrow : ops g.ops.fnOp = TypeOp.function)
    {i : Id} {t : DBTerm} (closed : closedB g i = true) (atT : TermAt τ consts g i t) :
    TermAt τ' consts' h i t := by
  obtain ⟨cs, hchk⟩ := checked
  have older := (checkTerms_spec hchk).2.1
  obtain ⟨row, hget, _⟩ := (Option.any_eq_true _ _).mp closed
  obtain ⟨t', hloc, _⟩ := checkTerms_closed hchk hget closed ops τ consts m1 arrow
  have heq : t' = t := hloc.raw.unique atT
  subst heq
  exact (located_transport ext older lic agreeOps agreeConsts m1 m2 hloc).raw

/-- Every type and constant annotation inside a graph-licensed `Located` term is
formed in the interpreted signature. -/
theorem located_annotationsFormed {reg : Registry} {sig : SignatureFormation.Signature}
    {g : Graph} {ops : Id → TypeOp} {consts : Id → Const} {τ : Id → Ty}
    (auth : Interprets reg sig ops consts τ) (model : TypeModel g ops τ)
    (older : TypeOrder g) (lic : GraphLicensed reg sig g ops consts τ)
    {ctx : List Id} {i : Id} {t : DBTerm} (loc : Located τ consts g ctx i t) :
    AnnotationsFormed sig t := by
  have htyFormed : ∀ j, j < g.types.size → TypeFormed sig (τ j) := fun j hj =>
    licensed_types auth model older lic.types (Array.getElem?_eq_getElem hj)
  induction loc with
  | const hkey live =>
    rename_i idx c ty _
    obtain ⟨n, hget, hk⟩ := Option.map_eq_some_iff.mp hkey
    exact .constant (htyFormed ty live) (lic.consts idx n c ty hget hk).2
  | free _ live => exact .free (htyFormed _ live)
  | bound => exact .bound _
  | app _ _ _ ihf iha => exact .app ihf iha
  | lam _ live _ ihb => exact .abs (htyFormed _ live) ihb

/-- Transport a closed `Represents` handle across fresh symbol-table and graph extensions. -/
theorem represents_transport {reg : Registry} {sig : SignatureFormation.Signature}
    {g h : Graph} {grants : Array Id} {w w' : Symbols} {p : Parts} {th : Theorem}
    (ext : Extends g h) (checked : ∃ cs, checkTerms g = some cs)
    (lic : GraphLicensed reg sig g w.operator w.constant w.type)
    (agreeOps : ∀ i < reg.arities.size, w'.operator i = w.operator i)
    (agreeConsts : ∀ i < reg.schemes.size, w'.constant i = w.constant i)
    (dec1 : DecodesTypes w g) (dec2 : DecodesTypes w' h)
    (closedConcl : closedB g p.conclusion = true)
    (closedHyps : ∀ i ∈ p.hypotheses, closedB g i = true)
    (closedGrants : ∀ k ∈ p.grants, ∀ j, grants[k]? = some j → closedB g j = true)
    (live : LiveParts w g grants p)
    (rep : Represents w g grants p th) :
    Represents w' h grants p th := by
  have m1 : TypeModel g w.operator w.type := dec1.model
  have m2 : TypeModel h w'.operator w'.type := dec2.model
  have ht : ∀ {i : Id} {t : CanonicalTerm}, closedB g i = true → HasTerm w g i t → HasTerm w' h i t :=
    fun hc h => closed_termAt_transport ext checked lic agreeOps agreeConsts m1 m2 dec1.fnName hc h
  refine ⟨ht closedConcl rep.conclusion, ?_, ?_⟩
  · intro x
    rw [rep.hypotheses]
    constructor
    · rintro ⟨i, hi, hx⟩; exact ⟨i, hi, ht (closedHyps i hi) hx⟩
    · rintro ⟨i, hi, hx⟩
      obtain ⟨y, hy⟩ := live.hypotheses i hi
      have hxy : y = x := term_unique (ht (closedHyps i hi) hy) hx
      exact ⟨i, hi, hxy ▸ hy⟩
  · intro s
    rw [rep.support]
    constructor
    · rintro ⟨k, hk, hhyp, j, hj, hterm⟩
      exact ⟨k, hk, hhyp, j, hj, ht (closedGrants k hk j hj) hterm⟩
    · rintro ⟨k, hk, hhyp, j, hj, hterm⟩
      obtain ⟨s', hs'⟩ := live.support k hk
      obtain ⟨hhyp', j', hj', hterm'⟩ := hs'
      cases Option.some.inj (hj'.symm.trans hj)
      have hsame : s' = s := Sequent.ext (hhyp'.trans hhyp.symm)
        (term_unique (ht (closedGrants k hk j hj) hterm') hterm)
      exact ⟨k, hk, hsame ▸ ⟨hhyp', j, hj, hterm'⟩⟩

/-! ## 6. Independent Soundness of Native Constant and Two-Output Type Definitions -/

private theorem array_getElem?_push_lt {α : Type*} {xs : Array α} {x : α} {i : Nat}
    (h : i < xs.size) : (xs.push x)[i]? = xs[i]? := by
  simp [Array.getElem?_push_lt h, Array.getElem?_eq_getElem h]

private theorem array_getElem?_push_push_lt {α : Type*} {xs : Array α} {a b : α} {i : Nat}
    (h : i < xs.size) : ((xs.push a).push b)[i]? = xs[i]? := by
  rw [array_getElem?_push_lt (by rw [Array.size_push]; exact Nat.lt_succ_of_lt h),
    array_getElem?_push_lt h]

private theorem array_getElem?_push_push_mid {α : Type*} (xs : Array α) (a b : α) :
    ((xs.push a).push b)[xs.size]? = some a := by
  rw [array_getElem?_push_lt (by rw [Array.size_push]; exact Nat.lt_succ_self _)]
  exact Array.getElem?_push_size

private theorem array_getElem?_push_push_last {α : Type*} (xs : Array α) (a b : α) :
    ((xs.push a).push b)[xs.size + 1]? = some b := by
  have h : xs.size + 1 = (xs.push a).size := (Array.size_push (xs := xs) (v := a)).symm
  rw [h]
  exact Array.getElem?_push_size

private theorem eq_succ_of_bounds {i n : Nat} (h1 : ¬ i < n) (h2 : i ≠ n) (h3 : i < n + 2) :
    i = n + 1 := by
  omega

private theorem map_of_forall₂_var {g : Graph} {w : Symbols} (dec : DecodesTypes w g)
    {ns : List Name} {ids : List Id}
    (h : List.Forall₂ (fun n i => g.types[i]? = some (.var n)) ns ids) :
    ids.map w.type = ns.map Ty.var := by
  induction h with
  | nil => rfl
  | cons hhd _ ih => simp [dec.varType _ _ hhd, ih]

private theorem realizes_restrict {s1 s2 : SignatureFormation.Signature}
    (inc : s1.Includes s2) {witnesses : InstanceWitnesses}
    (realizes : ∀ c a, ConstantInstance s2 c a → constantInstanceB s2 witnesses c a = true) :
    ∀ c a, ConstantInstance s1 c a → constantInstanceB s1 witnesses c a = true := by
  intro c a hinst
  have h2 := realizes c a (hinst.mono inc)
  obtain ⟨schema, _, hfound, _⟩ := hinst
  have hfound2 := inc.2 c schema hfound
  simpa [constantInstanceB, hfound, hfound2] using h2

private theorem closedB_later {g h : Graph} {i : Id} (ext : Extends g h)
    (hc : closedB g i = true) : closedB h i = true := by
  obtain ⟨row, hget, hneed⟩ := (Option.any_eq_true _ _).mp hc
  exact (Option.any_eq_true _ _).mpr ⟨row, ext.terms hget, hneed⟩

private theorem checked_node_ty_live {g : Graph} {cs : Array Summary}
    (hchk : checkTerms g = some cs) {i : Id} {row : TermNode}
    (hget : g.terms[i]? = some row) : row.ty < g.types.size := by
  obtain ⟨_, _, hsz, htab⟩ := checkTerms_spec hchk
  have hlt : i < cs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hget).1
  have hentry := htab i cs[i] (Array.getElem?_eq_getElem hlt)
  obtain ⟨n, hn, hty, _⟩ := hentry.record
  have heq := Option.some.inj (hn.symm.trans hget)
  subst heq
  simpa [hty] using hentry.live

private theorem plainRun_app_closed {g : Graph} {n : Nat} {a b : Array Summary}
    (prior : HOLNativeTermGraph.SummaryChecker.Good g a)
    (run : HOLNativeTermGraph.SummaryChecker.plainRun g n a = some b)
    (prev : ∀ i, i < a.size → ∀ row f x, g.terms[i]? = some row → row.key = .app f x →
      closedB g f = true → closedB g x = true → closedB g i = true) :
    ∀ i, i < b.size → ∀ row f x, g.terms[i]? = some row → row.key = .app f x →
      closedB g f = true → closedB g x = true → closedB g i = true := by
  induction n generalizing a with
  | zero => cases run; exact prev
  | succ n ih =>
    obtain ⟨mid, hstep, hrest⟩ := Option.bind_eq_some_iff.mp run
    apply ih (HOLNativeTermGraph.SummaryChecker.plainStep_good prior hstep) hrest
    intro i hi row f x hget hk hcf hcx
    obtain ⟨node, hnode, htail⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨s, hform, htail⟩ := Option.bind_eq_some_iff.mp htail
    obtain ⟨_, hvalid, hdone⟩ := Option.bind_eq_some_iff.mp htail
    cases Option.some.inj hdone
    by_cases hold : i < a.size
    · exact prev i hold row f x hget hk hcf hcx
    · have heq : i = a.size := by simp at hi; omega
      subst heq
      have hne := Option.some.inj (hnode.symm.trans hget)
      subst hne
      have hok : HOLNativeTermGraph.SummaryChecker.rowOK g node s :=
        HOLNativeTermGraph.SummaryChecker.guard_true hvalid
      simp only [HOLNativeTermGraph.SummaryChecker.rowSummary, hk] at hform
      obtain ⟨l, lf, t1⟩ := Option.bind_eq_some_iff.mp hform
      obtain ⟨r, rx, t2⟩ := Option.bind_eq_some_iff.mp t1
      obtain ⟨tkey, _, t3⟩ := Option.bind_eq_some_iff.mp t2
      split at t3 <;> try contradiction
      obtain ⟨_, _, hret⟩ := Option.bind_eq_some_iff.mp t3
      cases Option.some.inj hret
      obtain ⟨nf, hnf, _, hneedF⟩ := (prior f l lf).record
      obtain ⟨nx, hnx, _, hneedX⟩ := (prior x r rx).record
      have hzf : l.demands = ∅ :=
        (need_zero_iff l.demands).mp (by simpa [closedB, hnf, hneedF] using hcf)
      have hzx : r.demands = ∅ :=
        (need_zero_iff r.demands).mp (by simpa [closedB, hnx, hneedX] using hcx)
      have hzero : node.need = 0 := by
        simpa [hzf, hzx, need] using hok.2.1
      simp [closedB, hget, hzero]

private theorem checkTerms_app_closed {g : Graph} {cs : Array Summary}
    (hchk : checkTerms g = some cs) {i f x : Id} {row : TermNode}
    (hget : g.terms[i]? = some row) (hk : row.key = .app f x)
    (hcf : closedB g f = true) (hcx : closedB g x = true) :
    closedB g i = true := by
  unfold checkTerms at hchk
  obtain ⟨_, _, h1⟩ := Option.bind_eq_some_iff.mp hchk
  obtain ⟨rows, hrun, h2⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨_, hsz, hret⟩ := Option.bind_eq_some_iff.mp h2
  cases Option.some.inj hret
  have hlt : i < cs.size := by
    have hs : cs.size = g.terms.size := HOLNativeTermGraph.SummaryChecker.guard_true hsz
    rw [hs]
    exact (Array.getElem?_eq_some_iff.mp hget).1
  exact plainRun_app_closed (fun _ _ h => by simp at h) hrun (fun _ h => by simp at h)
    i hlt row f x hget hk hcf hcx

private theorem mkEq_termAt_and_closed {w : Symbols} {g out gFinal : Graph} {l r res : Id}
    {xl xr : CanonicalTerm}
    (ran : mkEq g l r = some (out, res))
    (ext : Extends out gFinal)
    (hchk : ∃ cs, checkTerms gFinal = some cs)
    (dec : DecodesTypes w gFinal)
    (hl : TermAt w.type w.constant gFinal l xl.term)
    (hr : TermAt w.type w.constant gFinal r xr.term) :
    TermAt w.type w.constant gFinal res (CanonicalTerm.equalityDB xl.ty xl.term xr.term) ∧
      closedB gFinal res = true := by
  unfold mkEq at ran
  obtain ⟨ty, ls, phaseRight⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨ty', rs, phaseCheck⟩ := Option.bind_eq_some_iff.mp phaseRight
  obtain ⟨_, same, phaseBool⟩ := Option.bind_eq_some_iff.mp phaseCheck
  have eqt : ty' = ty := HOLNativeTermGraph.SummaryChecker.guard_true same
  subst ty'
  let gb := (boolTy g).1
  let b := (boolTy g).2
  have extB : Extends g gb := putType_extends g _
  have boolRow : gb.types[b]? = some (.op g.ops.boolOp []) := putType_read g _
  rw [show boolTy g = (gb, b) from rfl] at phaseBool
  obtain ⟨⟨g1, f⟩, arrow, phaseHeadTy⟩ := Option.bind_eq_some_iff.mp phaseBool
  obtain ⟨⟨g2, ft⟩, headTy, phaseConst⟩ := Option.bind_eq_some_iff.mp phaseHeadTy
  obtain ⟨⟨g3, e⟩, head, phaseApp⟩ := Option.bind_eq_some_iff.mp phaseConst
  obtain ⟨⟨g4, h⟩, part, whole⟩ := Option.bind_eq_some_iff.mp phaseApp
  have extF : Extends gb g1 := mkType_extends arrow
  have extFT : Extends g1 g2 := mkType_extends headTy
  obtain ⟨extC, keyC⟩ := mkConst_result head
  obtain ⟨extL, keyL⟩ := mkApp_result part
  obtain ⟨extR, keyR⟩ := mkApp_result whole
  have toFin4 : Extends g4 gFinal := extR.trans ext
  have toFin3 : Extends g3 gFinal := extL.trans toFin4
  have toFin2 : Extends g2 gFinal := extC.trans toFin3
  have toFin1 : Extends g1 gFinal := extFT.trans toFin2
  have toFinB : Extends gb gFinal := extF.trans toFin1
  have toFin : Extends g gFinal := extB.trans toFinB
  obtain ⟨_, hclEL, _⟩ := Option.bind_eq_some_iff.mp part
  have hclL3 : closedB g3 l = true :=
    (Bool.and_eq_true_iff.mp (HOLNativeTermGraph.SummaryChecker.guard_true hclEL)).2
  obtain ⟨_, hclHR, _⟩ := Option.bind_eq_some_iff.mp whole
  have hclH4 : closedB g4 h = true :=
    (Bool.and_eq_true_iff.mp (HOLNativeTermGraph.SummaryChecker.guard_true hclHR)).1
  have hclR4 : closedB g4 r = true :=
    (Bool.and_eq_true_iff.mp (HOLNativeTermGraph.SummaryChecker.guard_true hclHR)).2
  obtain ⟨nL, hnL, htyL⟩ := Option.map_eq_some_iff.mp ls
  obtain ⟨cs, hchk'⟩ := hchk
  obtain ⟨tL, hLocL, hInfL⟩ := checkTerms_closed hchk' (toFin.terms hnL)
    (closedB_later toFin3 hclL3) w.operator w.type w.constant dec.model dec.fnName
  have hEqL : tL = xl.term := hLocL.raw.unique hl
  have hTyEq : w.type ty = xl.ty := by
    rw [← htyL]
    exact Option.some.inj (hInfL.symm.trans (hEqL ▸ xl.checked))
  have bty : w.type b = Ty.bool := by
    have e := dec.applyOp _ _ _ (toFinB.types boolRow)
    simpa [toFin.ops, dec.boolName, Ty.bool] using e
  have fty : w.type f = Ty.function xl.ty Ty.bool := by
    have e := dec.applyOp _ _ _ (toFin1.types (mkType_result arrow))
    change w.type f = Ty.op (w.operator gb.ops.fnOp) [w.type ty, w.type b] at e
    simpa [toFinB.ops, dec.fnName, hTyEq, bty, Ty.function] using e
  have headEq : w.type ft = Ty.equality xl.ty := by
    have e := dec.applyOp _ _ _ (toFin2.types (mkType_result headTy))
    simpa [toFin1.ops, dec.fnName, hTyEq, fty, Ty.equality, Ty.function] using e
  have actual : TermAt w.type w.constant gFinal e (.const Const.equality (Ty.equality xl.ty)) := by
    have raw := TermAt.const (τ := w.type) (κ := w.constant) (toFin3.key keyC)
    simpa [toFin2.ops, dec.equality, headEq] using raw
  have hTerm : TermAt w.type w.constant gFinal res
      (CanonicalTerm.equalityDB xl.ty xl.term xr.term) :=
    .app (ext.key keyR) (.app (toFin4.key keyL) actual hl) hr
  obtain ⟨nRes, hnRes, hkRes⟩ := Option.map_eq_some_iff.mp (ext.key keyR)
  have hClosed : closedB gFinal res = true :=
    checkTerms_app_closed hchk' hnRes hkRes
      (closedB_later toFin4 hclH4) (closedB_later toFin4 hclR4)
  exact ⟨hTerm, hClosed⟩

/-- Independent soundness of graph-native conservative constant installation:
recovers the named `SourceTerm` and `InstanceWitnesses`, proves admission by
`DefinitionAdapters.admitConstantInTheory`, acceptance by
`ProofExecution.Registered.Command.check`, derivability in `TheoryDerives`,
exact `Represents` for the zero-grant defining equation, synchronized `TableSync` /
`DecodesTypes` / `GraphLicensed`, and transport of every prior closed theorem handle. -/
theorem installConstant_sound
    {dt : DeclTable} {ctx : TheoryContext} {g : Graph} {c : Cache g} {grants : Array Id}
    {ops : Id → TypeOp} {consts : Id → Const}
    {name : Name} {bodyNamed : Id} {origin : Origin}
    {out : ConstantInstallResult dt c}
    (hInstall : installConstant dt c name bodyNamed origin = some out)
    (dec : DecodesTypes (c.symbols ops consts) g)
    (sync : TableSync dt ctx g ops consts (c.symbols ops consts).type)
    (lic : GraphLicensed dt.registry ctx.signature g ops consts (c.symbols ops consts).type)
    (policy : AxiomPolicy) [DecidablePred policy] (regCache : Array Theorem) :
    ∃ (witnesses : InstanceWitnesses) (bodySource : SourceTerm)
      (res : ContextConstantDefinitionResult),
      let consts' := updateFresh consts out.constId res.output.constant
      let w' := out.cache.symbols ops consts'
      NamedAt (c.symbols ops consts).type consts g bodyNamed bodySource ∧
      admitConstantInTheory ctx witnesses name bodySource = some res ∧
      ProofExecution.Registered.Command.check policy ctx regCache
        (.constant origin name bodySource witnesses) =
          some ⟨res.context, [res.output.definitionTheorem]⟩ ∧
      TheoryDerives policy res.context res.output.definitionTheorem ∧
      Represents w' out.graph grants out.parts res.output.definitionTheorem ∧
      TableSync out.declTable res.context out.graph ops consts' w'.type ∧
      DecodesTypes w' out.graph ∧
      GraphLicensed out.declTable.registry res.context.signature out.graph ops consts' w'.type ∧
      (∀ p th,
        closedB g p.conclusion = true →
        (∀ i ∈ p.hypotheses, closedB g i = true) →
        (∀ k ∈ p.grants, ∀ j, grants[k]? = some j → closedB g j = true) →
        LiveParts (c.symbols ops consts) g grants p →
        Represents (c.symbols ops consts) g grants p th →
        Represents w' out.graph grants p th) := by
  unfold installConstant at hInstall
  obtain ⟨_, hGuard0, hInstall⟩ := Option.bind_eq_some_iff.mp hInstall
  have hG0 : (((dt.aligned && dt.constNameFresh name) &&
      decide (g.ops.boolOp < dt.registry.arities.size)) &&
      decide (g.ops.fnOp < dt.registry.arities.size)) &&
      decide (g.ops.eqConst < dt.registry.schemes.size) = true :=
    HOLNativeTermGraph.SummaryChecker.guard_true hGuard0
  have hEqLt : g.ops.eqConst < dt.registry.schemes.size :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hG0).2
  have hFresh : dt.constNameFresh name = true :=
    (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hG0).1).1).1).2
  obtain ⟨bodyNode, hBodyNamed, hInstall⟩ := Option.bind_eq_some_iff.mp hInstall
  obtain ⟨bodyRow, hBodyRow, hInstall⟩ := Option.bind_eq_some_iff.mp hInstall
  obtain ⟨_, hGuard1, hInstall⟩ := Option.bind_eq_some_iff.mp hInstall
  have hG1 := Bool.and_eq_true_iff.mp (HOLNativeTermGraph.SummaryChecker.guard_true hGuard1)
  have hClosedBody : closedB g bodyNode.term = true := hG1.1
  have hNoFree : termHasNoFreeVars g bodyNode.term = true := hG1.2
  obtain ⟨bodyTvs, hBodyTvs, hInstall⟩ := Option.bind_eq_some_iff.mp hInstall
  obtain ⟨tyTvs, hTyTvs, hInstall⟩ := Option.bind_eq_some_iff.mp hInstall
  obtain ⟨_, hGuard2, hInstall⟩ := Option.bind_eq_some_iff.mp hInstall
  have hTvsSub : bodyTvs.all (fun v => tyTvs.contains v) = true :=
    HOLNativeTermGraph.SummaryChecker.guard_true hGuard2
  obtain ⟨⟨⟨g1, cTermId⟩, h1⟩, _, hInstall⟩ := Option.bind_eq_some_iff.mp hInstall
  obtain ⟨⟨⟨g2, eqId⟩, h2⟩, _, hInstall⟩ := Option.bind_eq_some_iff.mp hInstall
  obtain ⟨c2, hc2, hInstall⟩ := Option.bind_eq_some_iff.mp hInstall
  split at hInstall
  · rename_i hlic
    have hOutEq := Option.some.inj hInstall
    subst hOutEq
    -- Recover named source term and canonical body term
    let w := c.symbols ops consts
    have hSpec := checkTerms_spec c.checked
    have hOlder : TypeOrder g := hSpec.2.1
    have hFaithful : FaithfulTypes g w.type :=
      dec.model.injective_on_rows hSpec.1 hOlder sync.opInjective
    have hWf : NamedWF g w.type consts := c.names w.type consts hFaithful
    obtain ⟨bodySource, hNamedAt, hTermAt⟩ := hWf bodyNamed bodyNode hBodyNamed
    obtain ⟨bodyDB, hLoc, hInfer⟩ :=
      checkTerms_closed c.checked hBodyRow hClosedBody ops w.type consts dec.model dec.fnName
    have hDBEq : bodyDB = bodySource.toDB [] := hLoc.raw.unique hTermAt
    let bodyCanon : CanonicalTerm := ⟨bodySource.toDB [], w.type bodyRow.ty, hDBEq ▸ hInfer⟩
    have hSourceCheck : bodySource.check = some bodyCanon :=
      (SourceTerm.check_eq_some_iff bodySource bodyCanon).mpr rfl
    have hBodyLoc : Located w.type consts g [] bodyNode.term bodyCanon.term := by
      simpa [bodyCanon, ← hDBEq] using hLoc
    have hAnnBody : AnnotationsFormed ctx.signature bodyCanon.term :=
      located_annotationsFormed sync.interprets dec.model hOlder lic hBodyLoc
    have hBodyTyLive : bodyRow.ty < g.types.size := checked_node_ty_live c.checked hBodyRow
    have hTyFormed : TypeFormed ctx.signature bodyCanon.ty :=
      licensed_types sync.interprets dec.model hOlder lic.types (Array.getElem?_eq_getElem hBodyTyLive)
    have hNoFreeSem : bodyCanon.term.HasNoFreeVariables :=
      termHasNoFreeVars_sound hNoFree hBodyLoc.raw
    have hBodyTvsEq : bodyTvs.toFinset = bodyCanon.term.typeVariables :=
      collectTypeVarsInTerm_exact dec.model hBodyLoc.raw hBodyTvs
    have hTyTvsEq : tyTvs.toFinset = bodyCanon.ty.typeVariables :=
      collectTypeVarsInType_exact dec.model hTyTvs
    have hTvSubset : bodyCanon.term.typeVariables ⊆ bodyCanon.ty.typeVariables := by
      intro v hv
      rw [← hBodyTvsEq, List.mem_toFinset] at hv
      have hcont := List.all_eq_true.mp hTvsSub v hv
      rw [← hTyTvsEq, List.mem_toFinset]
      exact List.contains_iff_mem.mp hcont
    have hNameFreshCtx : DefinedSymbolName.constant name ∉ ctx.names :=
      sync.constNameFresh_not_mem hFresh
    -- Step 1: admit constant with initial witnesses to obtain `res` and `ctx.signature.Includes res.context.signature`
    obtain ⟨w0, hr0⟩ := exists_instanceWitnesses ctx.signature
    have hCheckSrc0 : checkSource ctx.signature w0 bodySource = some bodyCanon := by
      simp [checkSource, hSourceCheck, annotationsFormedB_complete ctx.signature w0 hr0 hAnnBody]
    have hAdm0IsSome : (admitConstantInTheory ctx w0 name bodySource).isSome = true := by
      rw [admitConstantInTheory_isSome_iff]
      exact ⟨bodyCanon, hCheckSrc0, hTyFormed, hNameFreshCtx, bodyCanon, hSourceCheck,
        hNoFreeSem, hTvSubset⟩
    obtain ⟨res, hAdm0⟩ := Option.isSome_iff_exists.mp hAdm0IsSome
    have hRes0 := admitConstantInTheory_result hAdm0
    have hInc : ctx.signature.Includes res.context.signature := hRes0.2.2.1
    -- Step 2: upgrade witnesses to realize `res.context.signature` (and hence also `ctx.signature`)
    obtain ⟨witnesses, hRealizes⟩ := exists_instanceWitnesses res.context.signature
    have hRealizesCtx := realizes_restrict hInc hRealizes
    have hCheckSrc : checkSource ctx.signature witnesses bodySource = some bodyCanon := by
      simp [checkSource, hSourceCheck,
        annotationsFormedB_complete ctx.signature witnesses hRealizesCtx hAnnBody]
    have hAdmIsSome : (admitConstantInTheory ctx witnesses name bodySource).isSome = true := by
      rw [admitConstantInTheory_isSome_iff]
      exact ⟨bodyCanon, hCheckSrc, hTyFormed, hNameFreshCtx, bodyCanon, hSourceCheck,
        hNoFreeSem, hTvSubset⟩
    obtain ⟨res', hAdm'⟩ := Option.isSome_iff_exists.mp hAdmIsSome
    have hResSame : res' = res := admitConstantInTheory_unique hAdm' hAdm0
    subst res'
    have hRes := admitConstantInTheory_result hAdm'
    have hDefEq : res.definition = bodyCanon :=
      Option.some.inj (hRes.1.symm.trans hCheckSrc)
    obtain ⟨defCheck, eqCanon, hSrcChk2, _, _, hConstProv, hEqSem, hPartsRes⟩ :=
      checkConstantDefinition_result hRes.2.2.2.2.1
    have hDefCheckEq : defCheck = bodyCanon :=
      Option.some.inj (hSrcChk2.symm.trans hSourceCheck)
    -- Construct updated symbol assignment & DecodesTypes
    let constId := dt.registry.schemes.size
    let consts' := updateFresh consts constId res.output.constant
    let w' := c2.symbols ops consts'
    have hConstFreshSlot : ∀ i < constId, consts i ≠ res.output.constant := by
      rw [hConstProv]
      exact sync.const_fresh_slot hFresh
    have hAgreeConsts : ∀ i < dt.registry.schemes.size, consts' i = consts i :=
      fun i hi => updateFresh_of_lt hConstFreshSlot hi
    have hConstAtNew : consts' constId = res.output.constant :=
      updateFresh_self consts constId res.output.constant
    have hConstInj' : Function.Injective consts' :=
      updateFresh_injective sync.constInjective constId res.output.constant
    have hExt : Extends g g2 := ((intern_mkConst h1).trans (intern_mkEq h2)).grows
    have hDec' : DecodesTypes w' g2 := by
      apply c2.decodes ops consts' sync.opInjective
      · rw [← hExt.ops]; exact dec.boolName
      · rw [← hExt.ops]; exact dec.fnName
      · rw [← hExt.ops, hAgreeConsts g.ops.eqConst hEqLt]; exact dec.equality
    -- Type agreement on old graph types
    have hTyAgree : ∀ i < g.types.size, w'.type i = w.type i := fun i hi =>
      type_agreement_updated hExt hOlder lic (fun _ _ => rfl) dec.model hDec'.model hi
    -- Prove updated TableSync
    let dt' := dt.addConstant name bodyRow.ty
    have hAlignedOld := Bool.and_eq_true_iff.mp sync.aligned
    have hSync' : TableSync dt' res.context g2 ops consts' w'.type := by
      refine ⟨?_, ?_, sync.opInjective, hConstInj', ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · simp [DeclTable.aligned, dt', DeclTable.addConstant, beq_iff_eq] at hAlignedOld ⊢
        exact ⟨hAlignedOld.1, hAlignedOld.2⟩
      · intro i s hget
        by_cases hold : i < dt.registry.schemes.size
        · simp only [dt', DeclTable.addConstant, array_getElem?_push_lt hold] at hget
          exact lt_of_lt_of_le (sync.schemesLive i s hget) hExt.types_size_le
        · have hi : i = dt.registry.schemes.size := by
            have hlt : i < dt.registry.schemes.size + 1 := by
              simpa [dt', DeclTable.addConstant, Array.size_push] using
                (Array.getElem?_eq_some_iff.mp hget).1
            exact Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hold) hlt
          subst hi
          simp [dt', DeclTable.addConstant] at hget
          subst hget
          exact lt_of_lt_of_le hBodyTyLive hExt.types_size_le
      · intro i a hget
        exact hInc.1 (ops i) a (sync.interprets.arity i a hget)
      · intro i s hget
        by_cases hold : i < dt.registry.schemes.size
        · simp only [dt', DeclTable.addConstant, array_getElem?_push_lt hold] at hget
          rw [hAgreeConsts i hold, hTyAgree s (sync.schemesLive i s hget)]
          exact hInc.2 (consts i) (w.type s) (sync.interprets.schema i s hget)
        · have hi : i = dt.registry.schemes.size := by
            have hlt : i < dt.registry.schemes.size + 1 := by
              simpa [dt', DeclTable.addConstant, Array.size_push] using
                (Array.getElem?_eq_some_iff.mp hget).1
            exact Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hold) hlt
          subst hi
          simp [dt', DeclTable.addConstant] at hget
          subst hget
          rw [hConstAtNew, hTyAgree bodyRow.ty hBodyTyLive]
          simpa [bodyCanon, hDefEq] using hRes.2.2.2.2.2.1
      · exact sync.typeNames_ok
      · intro i n hget
        have hcsz : dt.constNames.size = dt.registry.schemes.size := by
          simpa [beq_iff_eq] using hAlignedOld.2
        by_cases hold : i < dt.constNames.size
        · simp only [dt', DeclTable.addConstant, array_getElem?_push_lt hold] at hget
          rw [hAgreeConsts i (hcsz ▸ hold)]
          exact sync.constNames_ok i n hget
        · have hi : i = dt.constNames.size := by
            have hlt : i < dt.constNames.size + 1 := by
              simpa [dt', DeclTable.addConstant, Array.size_push] using
                (Array.getElem?_eq_some_iff.mp hget).1
            exact Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hold) hlt
          subst hi
          simp [dt', DeclTable.addConstant] at hget
          subst hget
          rw [hcsz, hConstAtNew, hConstProv]
          rfl
      · intro n hn
        rw [hRes.2.2.2.1] at hn
        rcases Finset.mem_insert.mp hn with hcontra | hold
        · cases hcontra
        · exact sync.typeNames_cover n hold
      · intro n hn
        rw [hRes.2.2.2.1] at hn
        rcases Finset.mem_insert.mp hn with hnew | hold
        · cases hnew
          exact ⟨dt.constNames.size, by simp [dt', DeclTable.addConstant]⟩
        · obtain ⟨i, hi⟩ := sync.constNames_cover n hold
          have hlt := (Array.getElem?_eq_some_iff.mp hi).1
          exact ⟨i, by simp [dt', DeclTable.addConstant, array_getElem?_push_lt hlt, hi]⟩
    -- Prove updated GraphLicensed
    have hLic' : GraphLicensed dt'.registry res.context.signature g2 ops consts' w'.type :=
      GraphLicensed.extend hExt hOlder lic ⟨c.rows, c.checked⟩ dec.model hDec'.model
        hSync'.interprets hInc (by simp [dt', DeclTable.addConstant])
        (fun _ _ => rfl) hAgreeConsts
        (fun k hk => typeLicensed_mono_schemes bodyRow.ty hk) hlic
    -- Prove Represents w' g2 grants ⟨[], eqId, []⟩ res.output.definitionTheorem
    obtain ⟨ext1, keyC⟩ := mkConst_result h1
    have ext12 : Extends g1 g2 := (intern_mkEq h2).grows
    let cTerm : CanonicalTerm := CanonicalTerm.constant res.output.constant bodyCanon.ty
    have hConstAt : TermAt w'.type w'.constant g2 cTermId cTerm.term := by
      have raw := TermAt.const (τ := w'.type) (κ := w'.constant) (ext12.key keyC)
      change TermAt w'.type consts' g2 cTermId (DBTerm.const (consts' constId) (w'.type bodyRow.ty)) at raw
      rw [hConstAtNew, hTyAgree bodyRow.ty hBodyTyLive] at raw
      exact raw
    have hBodyAt2 : TermAt w'.type w'.constant g2 bodyNode.term bodyCanon.term :=
      (located_transport hExt hOlder lic (fun _ _ => rfl) hAgreeConsts dec.model hDec'.model hBodyLoc).raw
    obtain ⟨hEqAt, hEqClosed⟩ :=
      mkEq_termAt_and_closed h2 (Extends.refl g2) ⟨c2.rows, c2.checked⟩ hDec' hConstAt hBodyAt2
    have hConclTermEq : res.output.definitionTheorem.sequent.concl.term =
        CanonicalTerm.equalityDB cTerm.ty cTerm.term bodyCanon.term := by
      have heq1 : res.output.definitionTheorem.sequent.concl = eqCanon := hPartsRes.2.2
      rw [heq1, hEqSem.2, hDefCheckEq]
    have hConclHasTerm : HasTerm w' g2 eqId res.output.definitionTheorem.sequent.concl := by
      simpa [HasTerm, hConclTermEq] using hEqAt
    have hRepDef : Represents w' g2 grants ⟨[], eqId, []⟩ res.output.definitionTheorem := by
      refine ⟨hConclHasTerm, ?_, ?_⟩
      · intro x; simp [hRes.2.2.2.2.2.2.2]
      · intro s; simp [hRes.2.2.2.2.2.2.1]
    -- Prove TheoremFormed res.context.signature res.output.definitionTheorem
    have hOlder2 : TypeOrder g2 := (checkTerms_spec c2.checked).2.1
    obtain ⟨nEq, hnEq, _⟩ := (Option.any_eq_true _ _).mp hEqClosed
    obtain ⟨tEq, hLocEq, _⟩ :=
      checkTerms_closed c2.checked hnEq hEqClosed ops w'.type consts' hDec'.model hDec'.fnName
    have hEqTEq : tEq = res.output.definitionTheorem.sequent.concl.term :=
      hLocEq.raw.unique hConclHasTerm
    have hAnnDef : AnnotationsFormed res.context.signature res.output.definitionTheorem.sequent.concl.term :=
      hEqTEq ▸ located_annotationsFormed hSync'.interprets hDec'.model hOlder2 hLic' hLocEq
    have hThmFormed : TheoremFormed res.context.signature res.output.definitionTheorem := by
      refine ⟨⟨hAnnDef, ?_⟩, ?_⟩
      · intro h hh; simp [hRes.2.2.2.2.2.2.2] at hh
      · intro s hs; simp [hRes.2.2.2.2.2.2.1] at hs
    have hThmFormedB : theoremFormedB res.context.signature witnesses res.output.definitionTheorem = true :=
      theoremFormedB_complete res.context.signature witnesses hRealizes hThmFormed
    have hCmdCheck : ProofExecution.Registered.Command.check policy ctx regCache
        (.constant origin name bodySource witnesses) =
          some ⟨res.context, [res.output.definitionTheorem]⟩ := by
      simp [ProofExecution.Registered.Command.check, hAdm', hThmFormedB]
    have hDerives : TheoryDerives policy res.context res.output.definitionTheorem :=
      .constantDefinition hAdm' hThmFormed
    -- Assemble all conclusions
    refine ⟨witnesses, bodySource, res, hNamedAt, hAdm', hCmdCheck, hDerives,
      hRepDef, hSync', hDec', hLic', ?_⟩
    intro p th hcc hch hcg hlp hrp
    exact represents_transport (w := w) (w' := w') hExt ⟨c.rows, c.checked⟩ lic
      (fun _ _ => rfl) hAgreeConsts dec hDec' hcc hch hcg hlp hrp
  · contradiction

private theorem installType_unpack
    {dt : DeclTable} {g : Graph} {c : Cache g}
    {typeName absName repName : Name} {typeParams : List Name}
    {predNamed witnessSlot : Id} {witnessParts : Parts} {origin : Origin}
    {out : TypeInstallResult dt c witnessParts}
    (hInstall : installType dt c typeName absName repName typeParams predNamed witnessSlot
      witnessParts origin = some out)
    {P : Prop}
    (k : ∀ (conclTy predId witId : Id) (predNode : NamedNode) (witRow predRow : TermNode)
        (boolTyId : Id) (predTvs expectedParams : List Name)
        (g2 : Graph) (absCarrierId : Id) (g3 : Graph) (absFnTyId : Id)
        (g4 : Graph) (repFnTyId : Id) (g5 : Graph) (absConstId : Id)
        (g6 : Graph) (repConstId : Id) (g7 : Graph) (varAId : Id)
        (g8 : Graph) (varRId : Id) (g9 : Graph) (repAId : Id)
        (g10 : Graph) (absRepAId : Id) (g11 : Graph) (eq1Id : Id)
        (g12 : Graph) (absRId : Id) (g13 : Graph) (repAbsRId : Id)
        (g14 : Graph) (innerEqId : Id) (g15 : Graph) (pRId : Id)
        (g16 : Graph) (eq2Id : Id) (c16 : Cache g16),
        absName ≠ repName →
        dt.typeNameFresh typeName = true →
        dt.constNameFresh absName = true →
        dt.constNameFresh repName = true →
        witnessParts.hypotheses = [] →
        g.terms[witnessParts.conclusion]? = some ⟨.app predId witId, conclTy, 0⟩ →
        g.named[predNamed]? = some predNode →
        predNode.term = predId →
        closedB g predId = true →
        closedB g witId = true →
        termHasNoFreeVars g predId = true →
        g.terms[witId]? = some witRow →
        g.terms[predId]? = some predRow →
        g.types[predRow.ty]? = some (.op g.ops.fnOp [witRow.ty, boolTyId]) →
        g.types[boolTyId]? = some (.op g.ops.boolOp []) →
        collectTypeVarsInTerm g predId = some predTvs →
        sortedGlobalParams predTvs = some expectedParams →
        typeParams = expectedParams →
        g.ops.boolOp < dt.registry.arities.size →
        g.ops.fnOp < dt.registry.arities.size →
        g.ops.eqConst < dt.registry.schemes.size →
        mkType (internTypeVars g typeParams).1
          (.op dt.registry.arities.size (internTypeVars g typeParams).2) = some (g2, absCarrierId) →
        mkArrow g2 witRow.ty absCarrierId = some (g3, absFnTyId) →
        mkArrow g3 absCarrierId witRow.ty = some (g4, repFnTyId) →
        mkConst g4 dt.registry.schemes.size absFnTyId = some (g5, absConstId) →
        mkConst g5 (dt.registry.schemes.size + 1) repFnTyId = some (g6, repConstId) →
        mkFree g6 (Name.global "a") absCarrierId = some (g7, varAId) →
        mkFree g7 (Name.global "r") witRow.ty = some (g8, varRId) →
        mkApp g8 repConstId varAId = some (g9, repAId) →
        mkApp g9 absConstId repAId = some (g10, absRepAId) →
        mkEq g10 absRepAId varAId = some (g11, eq1Id) →
        mkApp g11 absConstId varRId = some (g12, absRId) →
        mkApp g12 repConstId absRId = some (g13, repAbsRId) →
        mkEq g13 repAbsRId varRId = some (g14, innerEqId) →
        mkApp g14 predId varRId = some (g15, pRId) →
        mkEq g15 pRId innerEqId = some (g16, eq2Id) →
        ∀ (wrote : Interns g g16)
        (hlic : licensedSince (dt.addType typeName absName repName typeParams.length absFnTyId repFnTyId).registry
          g.types.size g.terms.size g16 = true),
        out = ⟨dt.addType typeName absName repName typeParams.length absFnTyId repFnTyId,
          g16, c16, wrote, dt.registry.arities.size, dt.registry.schemes.size, dt.registry.schemes.size + 1,
          absCarrierId, absFnTyId, repFnTyId, eq1Id, eq2Id,
          ⟨[], eq1Id, witnessParts.grants⟩, ⟨[], eq2Id, witnessParts.grants⟩,
          .typeDef typeName absName repName typeParams predNamed witnessSlot
            dt.registry.arities.size dt.registry.schemes.size (dt.registry.schemes.size + 1) eq1Id eq2Id origin,
          hlic, rfl, rfl⟩ → P) : P := by
  unfold installType at hInstall
  obtain ⟨_, hGuard0, h0⟩ := Option.bind_eq_some_iff.mp hInstall; clear hInstall
  have hG0 := HOLNativeTermGraph.SummaryChecker.guard_true hGuard0; clear hGuard0
  have hAbsNeRep : absName ≠ repName := by
    have hne := (Bool.and_eq_true_iff.mp hG0).2
    simpa [bne_iff_ne] using hne
  have hRepFresh : dt.constNameFresh repName = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hG0).1).2
  have hAbsFresh : dt.constNameFresh absName = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hG0).1).1).2
  have hTypeFresh : dt.typeNameFresh typeName = true :=
    (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hG0).1).1).1).2
  clear hG0
  obtain ⟨_, hGuard1, h1⟩ := Option.bind_eq_some_iff.mp h0; clear h0
  have hG1 := Bool.and_eq_true_iff.mp (HOLNativeTermGraph.SummaryChecker.guard_true hGuard1); clear hGuard1
  have hWitHypsEmpty : witnessParts.hypotheses = [] := List.isEmpty_iff.mp hG1.1
  clear hG1
  cases hConclRow : g.terms[witnessParts.conclusion]? with
  | none => rw [hConclRow] at h1; contradiction
  | some conclNode =>
    rcases conclNode with ⟨conclKey, conclTy, conclNeed⟩
    cases conclKey with
    | const _ _ | free _ _ | bound _ _ | lam _ _ => rw [hConclRow] at h1; contradiction
    | app predId witId =>
      cases conclNeed with
      | succ _ => rw [hConclRow] at h1; contradiction
      | zero =>
        rw [hConclRow] at h1; dsimp only at h1
        obtain ⟨predNode, hPredNamed, h2⟩ := Option.bind_eq_some_iff.mp h1; clear h1
        obtain ⟨_, hGuardPredEq, h3⟩ := Option.bind_eq_some_iff.mp h2; clear h2
        have hPredNodeTerm : predNode.term = predId := by
          simpa [beq_iff_eq] using HOLNativeTermGraph.SummaryChecker.guard_true hGuardPredEq
        clear hGuardPredEq
        obtain ⟨_, hGuardClosed, h4⟩ := Option.bind_eq_some_iff.mp h3; clear h3
        have hGC := Bool.and_eq_true_iff.mp (HOLNativeTermGraph.SummaryChecker.guard_true hGuardClosed); clear hGuardClosed
        have hNoFreePred : termHasNoFreeVars g predId = true := hGC.2
        have hClosedPred : closedB g predId = true := (Bool.and_eq_true_iff.mp hGC.1).1
        have hClosedWit : closedB g witId = true := (Bool.and_eq_true_iff.mp hGC.1).2
        clear hGC
        obtain ⟨witRow, hWitRow, h5⟩ := Option.bind_eq_some_iff.mp h4; clear h4
        obtain ⟨predRow, hPredRow, h6⟩ := Option.bind_eq_some_iff.mp h5; clear h5
        cases hPredTy : g.types[predRow.ty]? with
        | none => rw [hPredTy] at h6; dsimp only at h6; contradiction
        | some predTyKey =>
          cases predTyKey with
          | var _ => rw [hPredTy] at h6; dsimp only at h6; contradiction
          | op fnSym fnArgs =>
            cases fnArgs with
            | nil => rw [hPredTy] at h6; dsimp only at h6; contradiction
            | cons domTyId tail1 =>
              cases tail1 with
              | nil => rw [hPredTy] at h6; dsimp only at h6; contradiction
              | cons boolTyId tail2 =>
                cases tail2 with
                | cons _ _ => rw [hPredTy] at h6; dsimp only at h6; contradiction
                | nil =>
                  rw [hPredTy] at h6; dsimp only at h6
                  obtain ⟨_, hGuardFn, h7⟩ := Option.bind_eq_some_iff.mp h6; clear h6
                  have hGFn := Bool.and_eq_true_iff.mp (HOLNativeTermGraph.SummaryChecker.guard_true hGuardFn); clear hGuardFn
                  have hFnSymEq : fnSym = g.ops.fnOp := by simpa [beq_iff_eq] using hGFn.1
                  have hDomTyEq : domTyId = witRow.ty := by simpa [beq_iff_eq] using hGFn.2
                  clear hGFn
                  subst hFnSymEq; subst hDomTyEq
                  cases hBoolTy : g.types[boolTyId]? with
                  | none => rw [hBoolTy] at h7; dsimp only at h7; contradiction
                  | some boolTyKey =>
                    cases boolTyKey with
                    | var _ => rw [hBoolTy] at h7; dsimp only at h7; contradiction
                    | op boolSym boolArgs =>
                      cases boolArgs with
                      | cons _ _ => rw [hBoolTy] at h7; dsimp only at h7; contradiction
                      | nil =>
                        rw [hBoolTy] at h7; dsimp only at h7
                        obtain ⟨_, hGuardBoolSym, h8⟩ := Option.bind_eq_some_iff.mp h7; clear h7
                        have hBoolSymEq : boolSym = g.ops.boolOp := by
                          simpa [beq_iff_eq] using HOLNativeTermGraph.SummaryChecker.guard_true hGuardBoolSym
                        clear hGuardBoolSym
                        subst hBoolSymEq
                        obtain ⟨predTvs, hPredTvs, h9⟩ := Option.bind_eq_some_iff.mp h8; clear h8
                        obtain ⟨expectedParams, hExpParams, h10⟩ := Option.bind_eq_some_iff.mp h9; clear h9
                        obtain ⟨_, hGuardParams, h11⟩ := Option.bind_eq_some_iff.mp h10; clear h10
                        have hParamsEq : typeParams = expectedParams := by
                          simpa [beq_iff_eq] using HOLNativeTermGraph.SummaryChecker.guard_true hGuardParams
                        clear hGuardParams
                        obtain ⟨_, hGuardBounds, h12⟩ := Option.bind_eq_some_iff.mp h11; clear h11
                        have hGB := HOLNativeTermGraph.SummaryChecker.guard_true hGuardBounds; clear hGuardBounds
                        have hEqLt : g.ops.eqConst < dt.registry.schemes.size :=
                          of_decide_eq_true (Bool.and_eq_true_iff.mp hGB).2
                        have hFnLt : g.ops.fnOp < dt.registry.arities.size :=
                          of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hGB).1).2
                        have hBoolLt : g.ops.boolOp < dt.registry.arities.size :=
                          of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hGB).1).1
                        clear hGB
                        obtain ⟨⟨⟨g2, absCarrierId⟩, hm2⟩, _, s2⟩ := Option.bind_eq_some_iff.mp h12; clear h12
                        obtain ⟨⟨⟨g3, absFnTyId⟩, hm3⟩, _, s3⟩ := Option.bind_eq_some_iff.mp s2; clear s2
                        obtain ⟨⟨⟨g4, repFnTyId⟩, hm4⟩, _, s4⟩ := Option.bind_eq_some_iff.mp s3; clear s3
                        obtain ⟨⟨⟨g5, absConstId⟩, hm5⟩, _, s5⟩ := Option.bind_eq_some_iff.mp s4; clear s4
                        obtain ⟨⟨⟨g6, repConstId⟩, hm6⟩, _, s6⟩ := Option.bind_eq_some_iff.mp s5; clear s5
                        obtain ⟨⟨⟨g7, varAId⟩, hm7⟩, _, s7⟩ := Option.bind_eq_some_iff.mp s6; clear s6
                        obtain ⟨⟨⟨g8, varRId⟩, hm8⟩, _, s8⟩ := Option.bind_eq_some_iff.mp s7; clear s7
                        obtain ⟨⟨⟨g9, repAId⟩, hm9⟩, _, s9⟩ := Option.bind_eq_some_iff.mp s8; clear s8
                        obtain ⟨⟨⟨g10, absRepAId⟩, hm10⟩, _, s10⟩ := Option.bind_eq_some_iff.mp s9; clear s9
                        obtain ⟨⟨⟨g11, eq1Id⟩, hm11⟩, _, s11⟩ := Option.bind_eq_some_iff.mp s10; clear s10
                        obtain ⟨⟨⟨g12, absRId⟩, hm12⟩, _, s12⟩ := Option.bind_eq_some_iff.mp s11; clear s11
                        obtain ⟨⟨⟨g13, repAbsRId⟩, hm13⟩, _, s13⟩ := Option.bind_eq_some_iff.mp s12; clear s12
                        obtain ⟨⟨⟨g14, innerEqId⟩, hm14⟩, _, s14⟩ := Option.bind_eq_some_iff.mp s13; clear s13
                        obtain ⟨⟨⟨g15, pRId⟩, hm15⟩, _, s15⟩ := Option.bind_eq_some_iff.mp s14; clear s14
                        obtain ⟨⟨⟨g16, eq2Id⟩, hm16⟩, _, s16⟩ := Option.bind_eq_some_iff.mp s15; clear s15
                        obtain ⟨c16, _, s17⟩ := Option.bind_eq_some_iff.mp s16; clear s16
                        split at s17
                        · rename_i hlic
                          have hOut := Option.some.inj s17.symm
                          exact k conclTy predId witId predNode witRow predRow boolTyId
                            predTvs expectedParams g2 absCarrierId g3 absFnTyId g4 repFnTyId
                            g5 absConstId g6 repConstId g7 varAId g8 varRId g9 repAId g10 absRepAId
                            g11 eq1Id g12 absRId g13 repAbsRId g14 innerEqId g15 pRId g16 eq2Id c16
                            hAbsNeRep hTypeFresh hAbsFresh hRepFresh hWitHypsEmpty hConclRow
                            hPredNamed hPredNodeTerm hClosedPred hClosedWit hNoFreePred hWitRow hPredRow
                            hPredTy hBoolTy hPredTvs hExpParams hParamsEq hBoolLt hFnLt hEqLt
                            hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 hm13 hm14 hm15 hm16 _ hlic hOut
                        · contradiction

/-- Independent soundness of graph-native two-output HOL Light type definition:
recovers the named predicate `SourceTerm`, `TypeOperatorDefinitionRequest`, and
`InstanceWitnesses`, proves admission by `DefinitionAdapters.admitSourceTypeInTheory`,
acceptance by `ProofExecution.Registered.Command.check`, derivability in `TheoryDerives`
for BOTH `abs (rep a) = a` and `P r = (rep (abs r) = r)`, exact `Represents` on both
emitted slots preserving `witnessParts.grants`, synchronized `TableSync` / `DecodesTypes` /
`GraphLicensed`, and transport of every prior closed theorem handle. -/
theorem installType_sound
    {dt : DeclTable} {ctx : TheoryContext} {g : Graph} {c : Cache g} {grants : Array Id}
    {ops : Id → TypeOp} {consts : Id → Const}
    {typeName absName repName : Name} {typeParams : List Name}
    {predNamed witnessSlot : Id} {witnessParts : Parts} {origin : Origin}
    {out : TypeInstallResult dt c witnessParts}
    (hInstall : installType dt c typeName absName repName typeParams predNamed witnessSlot
      witnessParts origin = some out)
    (dec : DecodesTypes (c.symbols ops consts) g)
    (sync : TableSync dt ctx g ops consts (c.symbols ops consts).type)
    (lic : GraphLicensed dt.registry ctx.signature g ops consts (c.symbols ops consts).type)
    (policy : AxiomPolicy) [DecidablePred policy] (regCache : Array Theorem)
    {existenceThm : Theorem}
    (hSlot : regCache[witnessSlot]? = some existenceThm)
    (hExistDerives : TheoryDerives policy ctx existenceThm)
    (hRepWit : Represents (c.symbols ops consts) g grants witnessParts existenceThm)
    (hLiveWit : LiveParts (c.symbols ops consts) g grants witnessParts)
    (hClosedWitGrants : ∀ k ∈ witnessParts.grants, ∀ j, grants[k]? = some j → closedB g j = true) :
    ∃ (witnesses : InstanceWitnesses) (predSource : SourceTerm)
      (res : SourceTypeDefinitionResult),
      let request : TypeOperatorDefinitionRequest :=
        ⟨typeName, absName, repName, typeParams, predSource, existenceThm⟩
      let ops' := updateFresh ops out.opId res.output.typeOperator
      let consts' := updateFresh (updateFresh consts out.absId res.output.abstractionConstant)
        out.repId res.output.representationConstant
      let w' := out.cache.symbols ops' consts'
      NamedAt (c.symbols ops consts).type consts g predNamed predSource ∧
      admitSourceTypeInTheory ctx witnesses request = some res ∧
      ProofExecution.Registered.Command.check policy ctx regCache
        (.typeDefinition origin request witnessSlot witnesses) =
          some ⟨res.context,
            [res.output.abstractionRepresentationTheorem,
             res.output.representationAbstractionTheorem]⟩ ∧
      TheoryDerives policy res.context res.output.abstractionRepresentationTheorem ∧
      TheoryDerives policy res.context res.output.representationAbstractionTheorem ∧
      Represents w' out.graph grants out.absRepParts res.output.abstractionRepresentationTheorem ∧
      Represents w' out.graph grants out.repAbsParts res.output.representationAbstractionTheorem ∧
      TableSync out.declTable res.context out.graph ops' consts' w'.type ∧
      DecodesTypes w' out.graph ∧
      GraphLicensed out.declTable.registry res.context.signature out.graph ops' consts' w'.type ∧
      (∀ p th,
        closedB g p.conclusion = true →
        (∀ i ∈ p.hypotheses, closedB g i = true) →
        (∀ k ∈ p.grants, ∀ j, grants[k]? = some j → closedB g j = true) →
        LiveParts (c.symbols ops consts) g grants p →
        Represents (c.symbols ops consts) g grants p th →
        Represents w' out.graph grants p th) := by
  refine installType_unpack hInstall ?_
  intro conclTy predId witId predNode witRow predRow boolTyId predTvs expectedParams
    g2 absCarrierId g3 absFnTyId g4 repFnTyId g5 absConstId g6 repConstId
    g7 varAId g8 varRId g9 repAId g10 absRepAId g11 eq1Id g12 absRId g13 repAbsRId
    g14 innerEqId g15 pRId g16 eq2Id c16
    hAbsNeRep hTypeFresh hAbsFresh hRepFresh hWitHypsEmpty hConclRow
    hPredNamed hPredNodeTerm hClosedPred hClosedWit hNoFreePred hWitRow hPredRow
    hPredTy hBoolTy hPredTvs hExpParams hParamsEq hBoolLt hFnLt hEqLt
    h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 _wrote hlic hOut
  subst hOut
  let g1 := (internTypeVars g typeParams).1
  let paramIds := (internTypeVars g typeParams).2
  have w1 : Interns g g1 := internTypeVars_interns g typeParams
  -- Recover named predicate and canonical predicate & witness terms
  let w := c.symbols ops consts
  have hSpec := checkTerms_spec c.checked
  have hOlder : TypeOrder g := hSpec.2.1
  have hFaithful : FaithfulTypes g w.type :=
    dec.model.injective_on_rows hSpec.1 hOlder sync.opInjective
  have hWf : NamedWF g w.type consts := c.names w.type consts hFaithful
  obtain ⟨predSource, hNamedAt, hPredTermAt0⟩ := hWf predNamed predNode hPredNamed
  have hPredTermAt : TermAt w.type consts g predId (predSource.toDB []) :=
    hPredNodeTerm ▸ hPredTermAt0
  obtain ⟨predDB, hPredLoc, hPredInfer⟩ :=
    checkTerms_closed c.checked hPredRow hClosedPred ops w.type consts dec.model dec.fnName
  have hPredDBEq : predDB = predSource.toDB [] := hPredLoc.raw.unique hPredTermAt
  let predCanon : CanonicalTerm :=
    ⟨predSource.toDB [], w.type predRow.ty, hPredDBEq ▸ hPredInfer⟩
  have hPredSourceCheck : predSource.check = some predCanon :=
    (SourceTerm.check_eq_some_iff predSource predCanon).mpr rfl
  have hPredLoc' : Located w.type consts g [] predId predCanon.term := by
    simpa [predCanon, ← hPredDBEq] using hPredLoc
  obtain ⟨witDB, hWitLoc, hWitInfer⟩ :=
    checkTerms_closed c.checked hWitRow hClosedWit ops w.type consts dec.model dec.fnName
  let witCanon : CanonicalTerm := ⟨witDB, w.type witRow.ty, hWitInfer⟩
  have hAnnPred : AnnotationsFormed ctx.signature predCanon.term :=
    located_annotationsFormed sync.interprets dec.model hOlder lic hPredLoc'
  have hAnnWit : AnnotationsFormed ctx.signature witCanon.term :=
    located_annotationsFormed sync.interprets dec.model hOlder lic hWitLoc
  have hWitTyLive : witRow.ty < g.types.size := checked_node_ty_live c.checked hWitRow
  have hWitTyFormed : TypeFormed ctx.signature witCanon.ty :=
    licensed_types sync.interprets dec.model hOlder lic.types
      (Array.getElem?_eq_getElem hWitTyLive)
  -- Function operator arity in ctx.signature from predRow.ty licensing
  have hFnArity : ctx.signature.typeOperators TypeOp.function = some 2 := by
    have htyLic := lic.types predRow.ty _ hPredTy
    simp only [typeLicensed, beq_iff_eq] at htyLic
    have har := sync.interprets.arity g.ops.fnOp 2 htyLic
    have hfn : ops g.ops.fnOp = TypeOp.function := dec.fnName
    rw [hfn] at har
    exact har
  -- Decode predCanon.ty = Ty.function witCanon.ty Ty.bool
  have hPredTyVal : predCanon.ty = Ty.function witCanon.ty Ty.bool := by
    have h1 := dec.applyOp predRow.ty g.ops.fnOp [witRow.ty, boolTyId] hPredTy
    have h2 := dec.applyOp boolTyId g.ops.boolOp [] hBoolTy
    simpa [predCanon, witCanon, dec.fnName, dec.boolName, Ty.function, Ty.bool, h2] using h1
  have hDestFn : predCanon.ty.destFunction? = some (witCanon.ty, Ty.bool) := by
    simp [hPredTyVal, Ty.function, Ty.destFunction?, TypeOp.function]
  -- Prove ApplicationSemantics predCanon witCanon existenceThm.sequent.concl
  have hConclAppAt : TermAt w.type consts g witnessParts.conclusion
      (.app predCanon.term witCanon.term) :=
    .app (by simp [keyAt?, hConclRow]) hPredTermAt hWitLoc.raw
  have hConclTermEq : existenceThm.sequent.concl.term =
      .app predCanon.term witCanon.term :=
    hRepWit.conclusion.unique hConclAppAt
  have hAppSem : CanonicalTerm.ApplicationSemantics predCanon witCanon
      existenceThm.sequent.concl :=
    ⟨witCanon.ty, Ty.bool, hDestFn, rfl, hConclTermEq⟩
  have hConclIsBool : existenceThm.sequent.concl.IsBool := by
    have hinf := existenceThm.sequent.concl.checked
    rw [hConclTermEq] at hinf
    simp [DBTerm.inferType, predCanon.checked, witCanon.checked, hDestFn,
      Ty.same_eq_true_iff] at hinf
    exact hinf.symm
  have hExistHypsEmpty : existenceThm.sequent.hyp = ∅ := by
    ext x
    simp [hRepWit.hypotheses, hWitHypsEmpty]
  have hPredNoFree : predCanon.term.HasNoFreeVariables :=
    termHasNoFreeVars_sound hNoFreePred hPredLoc'.raw
  have hPredTvsEq : predTvs.toFinset = predCanon.term.typeVariables :=
    collectTypeVarsInTerm_exact dec.model hPredLoc'.raw hPredTvs
  have hSortedParams : typeParams = DefinitionAdapters.sortedParameters predSource :=
    hParamsEq.trans (sortedGlobalParams_eq_sortedParameters hPredTvsEq hExpParams)
  have hParamsNodup : typeParams.Nodup :=
    hSortedParams ▸ DefinitionAdapters.sortedParameters_nodup predSource
  have hParamsSupport : typeParams.toFinset = predCanon.term.typeVariables :=
    hSortedParams ▸ DefinitionAdapters.sortedParameters_support predSource
  -- Assemble request & check TypeNamesFresh / TypeAdmissible
  let request : TypeOperatorDefinitionRequest :=
    ⟨typeName, absName, repName, typeParams, predSource, existenceThm⟩
  have hNamesFresh : TypeNamesFresh ctx.names request :=
    ⟨sync.typeNameFresh_not_mem hTypeFresh,
     sync.constNameFresh_not_mem hAbsFresh,
     sync.constNameFresh_not_mem hRepFresh,
     hAbsNeRep⟩
  have hTypeAdm : TypeAdmissible ctx.names request :=
    ⟨hNamesFresh,
     ⟨predCanon, witCanon, hAppSem, hPredSourceCheck, hExistHypsEmpty,
      hConclIsBool, hPredNoFree, hParamsNodup, hParamsSupport⟩,
     hSortedParams⟩
  -- Step 1: admit with initial witnesses for ctx.signature
  obtain ⟨w0, hr0⟩ := exists_instanceWitnesses ctx.signature
  have hAdm0IsSome : (admitSourceTypeInTheory ctx w0 request).isSome = true := by
    rw [admitSourceTypeInTheory_isSome_eq,
      admitTypeInTheory_eq_fromApplication ctx w0 request predCanon witCanon hAppSem,
      admitTypeInTheoryFromApplication_isSome_iff]
    exact ⟨annotationsFormedB_complete ctx.signature w0 hr0 hAnnPred,
      annotationsFormedB_complete ctx.signature w0 hr0 hAnnWit,
      hWitTyFormed, hFnArity, hTypeAdm⟩
  obtain ⟨res, hAdm0⟩ := Option.isSome_iff_exists.mp hAdm0IsSome
  have hRes0 := admitSourceTypeInTheory_result hAdm0
  have hInc : ctx.signature.Includes res.context.signature := hRes0.1
  -- Step 2: upgrade witnesses to realize res.context.signature
  obtain ⟨witnesses, hRealizes⟩ := exists_instanceWitnesses res.context.signature
  have hRealizesCtx := realizes_restrict hInc hRealizes
  have hAdmIsSome : (admitSourceTypeInTheory ctx witnesses request).isSome = true := by
    rw [admitSourceTypeInTheory_isSome_eq,
      admitTypeInTheory_eq_fromApplication ctx witnesses request predCanon witCanon hAppSem,
      admitTypeInTheoryFromApplication_isSome_iff]
    exact ⟨annotationsFormedB_complete ctx.signature witnesses hRealizesCtx hAnnPred,
      annotationsFormedB_complete ctx.signature witnesses hRealizesCtx hAnnWit,
      hWitTyFormed, hFnArity, hTypeAdm⟩
  obtain ⟨res', hAdm'⟩ := Option.isSome_iff_exists.mp hAdmIsSome
  have hResSame : res' = res :=
    admitSourceTypeInTheory_unique ctx witnesses w0 request res' res hAdm' hAdm0
  subst res'
  have hRes := admitSourceTypeInTheory_result hAdm'
  have hCoreAdm := hRes.2.1
  have hCoreRes := admitTypeInTheory_result hCoreAdm
  have hCoreFromApp : admitTypeInTheoryFromApplication ctx witnesses request
      predCanon witCanon hAppSem = some res.core := by
    rw [← admitTypeInTheory_eq_fromApplication]
    exact hCoreAdm
  have hCoreShape := admitTypeInTheoryFromApplication_result hCoreFromApp
  have hCoreReg := admitTypeInTheoryFromApplication_registered hCoreFromApp
  have hCoreProv := checkTypeOperatorDefinition_result hCoreShape.2.2.2.2.2.2.1
  have hPt := admitSourceTypeInTheory_pointwise hAdm'
  -- Show res.output symbols agree with res.core.output symbols
  obtain ⟨sp, sw, sa, sb, _, _, _, _, _, hCoreOutEq⟩ := hCoreProv
  have hCoreMeta := makeTypeOperatorDefinition_provenance request sp sw sa sb
  rw [← hCoreOutEq] at hCoreMeta
  have hOpSame : res.output.typeOperator = res.core.output.typeOperator :=
    hPt.1.trans hCoreMeta.1.symm
  have hAbsSame : res.output.abstractionConstant = res.core.output.abstractionConstant := by
    rw [hPt.2.1, hCoreMeta.2.1, ← hCoreMeta.1]
  have hRepSame : res.output.representationConstant = res.core.output.representationConstant := by
    rw [hPt.2.2.1, hCoreMeta.2.2.1, ← hCoreMeta.1]
  -- Build updated symbol assignments ops' and consts'
  let opId := dt.registry.arities.size
  let absId := dt.registry.schemes.size
  let repId := dt.registry.schemes.size + 1
  let ops' := updateFresh ops opId res.output.typeOperator
  let consts1 := updateFresh consts absId res.output.abstractionConstant
  let consts' := updateFresh consts1 repId res.output.representationConstant
  let w' := c16.symbols ops' consts'
  have hOpFreshSlot : ∀ i < opId, ops i ≠ res.output.typeOperator := by
    rw [hPt.1]
    exact sync.op_fresh_slot hTypeFresh
  have hAgreeOps : ∀ i < dt.registry.arities.size, ops' i = ops i :=
    fun i hi => updateFresh_of_lt hOpFreshSlot hi
  have hOpAtNew : ops' opId = res.output.typeOperator :=
    updateFresh_self ops opId res.output.typeOperator
  have hAbsFreshSlot : ∀ i < absId, consts i ≠ res.output.abstractionConstant := by
    rw [hPt.2.1]
    exact sync.const_fresh_slot hAbsFresh
  have hRepFreshSlot0 : ∀ i < absId, consts i ≠ res.output.representationConstant := by
    rw [hPt.2.2.1]
    exact sync.const_fresh_slot hRepFresh
  have hAbsNeRepConst : res.output.abstractionConstant ≠ res.output.representationConstant := by
    rw [hPt.2.1, hPt.2.2.1]
    intro h; cases h
  have hRepFreshSlot1 : ∀ i < repId, consts1 i ≠ res.output.representationConstant := by
    intro i hi
    by_cases hlt : i < absId
    · dsimp only [consts1]
      rw [updateFresh_of_lt hAbsFreshSlot hlt]
      exact hRepFreshSlot0 i hlt
    · have heq : i = absId := Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hlt) hi
      subst heq
      dsimp only [consts1]
      rw [updateFresh_self]
      exact hAbsNeRepConst
  have hAgreeConsts : ∀ i < dt.registry.schemes.size, consts' i = consts i := by
    intro i hi
    dsimp only [consts']
    rw [updateFresh_of_lt hRepFreshSlot1 (Nat.lt_succ_of_lt hi)]
    exact updateFresh_of_lt hAbsFreshSlot hi
  have hAbsAtNew : consts' absId = res.output.abstractionConstant := by
    dsimp only [consts']
    rw [updateFresh_of_lt hRepFreshSlot1 (Nat.lt_succ_self absId)]
    exact updateFresh_self consts absId res.output.abstractionConstant
  have hRepAtNew : consts' repId = res.output.representationConstant :=
    updateFresh_self consts1 repId res.output.representationConstant
  have hOpInj' : Function.Injective ops' :=
    updateFresh_injective sync.opInjective opId res.output.typeOperator
  have hConstInj' : Function.Injective consts' :=
    updateFresh_injective
      (updateFresh_injective sync.constInjective absId res.output.abstractionConstant)
      repId res.output.representationConstant
  -- Graph extension chain from g through g1..g16
  have ext16_15 : Extends g15 g16 := (intern_mkEq h16).grows
  have ext16_14 : Extends g14 g16 := (mkApp_result h15).1.trans ext16_15
  have ext16_13 : Extends g13 g16 := (intern_mkEq h14).grows.trans ext16_14
  have ext16_12 : Extends g12 g16 := (mkApp_result h13).1.trans ext16_13
  have ext16_11 : Extends g11 g16 := (mkApp_result h12).1.trans ext16_12
  have ext16_10 : Extends g10 g16 := (intern_mkEq h11).grows.trans ext16_11
  have ext16_9 : Extends g9 g16 := (mkApp_result h10).1.trans ext16_10
  have ext16_8 : Extends g8 g16 := (mkApp_result h9).1.trans ext16_9
  have ext16_7 : Extends g7 g16 := (mkFree_result h8).1.trans ext16_8
  have ext16_6 : Extends g6 g16 := (mkFree_result h7).1.trans ext16_7
  have ext16_5 : Extends g5 g16 := (mkConst_result h6).1.trans ext16_6
  have ext16_4 : Extends g4 g16 := (mkConst_result h5).1.trans ext16_5
  have ext16_3 : Extends g3 g16 := (mkType_extends h4).trans ext16_4
  have ext16_2 : Extends g2 g16 := (mkType_extends h3).trans ext16_3
  have ext16_1 : Extends g1 g16 := (mkType_extends h2).trans ext16_2
  have hExt : Extends g g16 := w1.grows.trans ext16_1
  have hDec' : DecodesTypes w' g16 := by
    apply c16.decodes ops' consts' hOpInj'
    · rw [← hExt.ops, hAgreeOps g.ops.boolOp hBoolLt]; exact dec.boolName
    · rw [← hExt.ops, hAgreeOps g.ops.fnOp hFnLt]; exact dec.fnName
    · rw [← hExt.ops, hAgreeConsts g.ops.eqConst hEqLt]; exact dec.equality
  have hTyAgree : ∀ i < g.types.size, w'.type i = w.type i := fun i hi =>
    type_agreement_updated hExt hOlder lic hAgreeOps dec.model hDec'.model hi
  -- Decode new type addresses: absCarrierId, absFnTyId, repFnTyId
  have hParamMap : paramIds.map w'.type = typeParams.map Ty.var :=
    map_of_forall₂_var hDec' ((internTypeVars_reads g typeParams).imp (fun _ _ h => ext16_1.types h))
  let carrier : Ty := Ty.op res.output.typeOperator (typeParams.map Ty.var)
  have hCarrierVal : w'.type absCarrierId = carrier := by
    have hr := hDec'.applyOp absCarrierId opId paramIds
      (ext16_2.types (mkType_result h2))
    have hop : w'.operator opId = res.output.typeOperator := hOpAtNew
    rw [hop, hParamMap] at hr
    exact hr
  have hAbsFnTyVal : w'.type absFnTyId = Ty.function witCanon.ty carrier := by
    have hr := hDec'.applyOp absFnTyId g2.ops.fnOp [witRow.ty, absCarrierId]
      (ext16_3.types (mkType_result h3))
    simpa [ext16_2.ops, hDec'.fnName, hTyAgree witRow.ty hWitTyLive,
      hCarrierVal, witCanon, Ty.function] using hr
  have hRepFnTyVal : w'.type repFnTyId = Ty.function carrier witCanon.ty := by
    have hr := hDec'.applyOp repFnTyId g3.ops.fnOp [absCarrierId, witRow.ty]
      (ext16_4.types (mkType_result h4))
    simpa [ext16_3.ops, hDec'.fnName, hTyAgree witRow.ty hWitTyLive,
      hCarrierVal, witCanon, Ty.function] using hr
  -- Prove updated TableSync
  let dt' := dt.addType typeName absName repName typeParams.length absFnTyId repFnTyId
  have hAlignedOld := Bool.and_eq_true_iff.mp sync.aligned
  have hAbsFnLive : absFnTyId < g16.types.size :=
    (Array.getElem?_eq_some_iff.mp (ext16_3.types (mkType_result h3))).1
  have hRepFnLive : repFnTyId < g16.types.size :=
    (Array.getElem?_eq_some_iff.mp (ext16_4.types (mkType_result h4))).1
  have hSync' : TableSync dt' res.context g16 ops' consts' w'.type := by
    refine ⟨?_, ?_, hOpInj', hConstInj', ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simp [DeclTable.aligned, dt', DeclTable.addType, beq_iff_eq] at hAlignedOld ⊢
      exact ⟨hAlignedOld.1, hAlignedOld.2⟩
    · intro i s hget
      by_cases h1lt : i < dt.registry.schemes.size
      · simp only [dt', DeclTable.addType, array_getElem?_push_push_lt h1lt] at hget
        exact lt_of_lt_of_le (sync.schemesLive i s hget) hExt.types_size_le
      · by_cases h2eq : i = dt.registry.schemes.size
        · subst h2eq
          simp only [dt', DeclTable.addType, array_getElem?_push_push_mid] at hget
          cases Option.some.inj hget
          exact hAbsFnLive
        · have h3eq : i = dt.registry.schemes.size + 1 := by
            have hlt : i < dt.registry.schemes.size + 2 := by
              have h0 := (Array.getElem?_eq_some_iff.mp hget).1
              simpa [dt', DeclTable.addType, Array.size_push] using h0
            exact eq_succ_of_bounds h1lt h2eq hlt
          subst h3eq
          simp only [dt', DeclTable.addType, array_getElem?_push_push_last] at hget
          cases Option.some.inj hget
          exact hRepFnLive
    · intro i a hget
      by_cases hold : i < dt.registry.arities.size
      · simp only [dt', DeclTable.addType, array_getElem?_push_lt hold] at hget
        rw [hAgreeOps i hold]
        exact hInc.1 (ops i) a (sync.interprets.arity i a hget)
      · have hi : i = dt.registry.arities.size := by
          have hlt : i < dt.registry.arities.size + 1 := by
            simpa [dt', DeclTable.addType, Array.size_push] using
              (Array.getElem?_eq_some_iff.mp hget).1
          exact Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hold) hlt
        subst hi
        simp only [dt', DeclTable.addType, Array.getElem?_push_size] at hget
        cases Option.some.inj hget
        rw [hOpAtNew, hOpSame]
        exact hCoreReg.1
    · intro i s hget
      by_cases h1lt : i < dt.registry.schemes.size
      · simp only [dt', DeclTable.addType, array_getElem?_push_push_lt h1lt] at hget
        rw [hAgreeConsts i h1lt, hTyAgree s (sync.schemesLive i s hget)]
        exact hInc.2 (consts i) (w.type s) (sync.interprets.schema i s hget)
      · by_cases h2eq : i = dt.registry.schemes.size
        · subst h2eq
          simp only [dt', DeclTable.addType, array_getElem?_push_push_mid] at hget
          cases Option.some.inj hget
          rw [hAbsAtNew, hAbsFnTyVal, hAbsSame]
          simpa [carrier, hOpSame, hCoreShape.2.1] using hCoreReg.2.1
        · have h3eq : i = dt.registry.schemes.size + 1 := by
            have hlt : i < dt.registry.schemes.size + 2 := by
              have h0 := (Array.getElem?_eq_some_iff.mp hget).1
              simpa [dt', DeclTable.addType, Array.size_push] using h0
            exact eq_succ_of_bounds h1lt h2eq hlt
          subst h3eq
          simp only [dt', DeclTable.addType, array_getElem?_push_push_last] at hget
          cases Option.some.inj hget
          rw [hRepAtNew, hRepFnTyVal, hRepSame]
          simpa [carrier, hOpSame, hCoreShape.2.1] using hCoreReg.2.2
    · intro i n hget
      have htsz : dt.typeNames.size = dt.registry.arities.size := by
        simpa [beq_iff_eq] using hAlignedOld.1
      by_cases hold : i < dt.typeNames.size
      · simp only [dt', DeclTable.addType, array_getElem?_push_lt hold] at hget
        rw [hAgreeOps i (htsz ▸ hold)]
        exact sync.typeNames_ok i n hget
      · have hi : i = dt.typeNames.size := by
          have hlt : i < dt.typeNames.size + 1 := by
            simpa [dt', DeclTable.addType, Array.size_push] using
              (Array.getElem?_eq_some_iff.mp hget).1
          exact Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hold) hlt
        subst hi
        simp only [dt', DeclTable.addType, Array.getElem?_push_size] at hget
        cases Option.some.inj hget
        rw [htsz, hOpAtNew, hPt.1]
        rfl
    · intro i n hget
      have hcsz : dt.constNames.size = dt.registry.schemes.size := by
        simpa [beq_iff_eq] using hAlignedOld.2
      by_cases h1lt : i < dt.constNames.size
      · simp only [dt', DeclTable.addType, array_getElem?_push_push_lt h1lt] at hget
        rw [hAgreeConsts i (hcsz ▸ h1lt)]
        exact sync.constNames_ok i n hget
      · by_cases h2eq : i = dt.constNames.size
        · subst h2eq
          simp only [dt', DeclTable.addType, array_getElem?_push_push_mid] at hget
          cases Option.some.inj hget
          rw [hcsz, hAbsAtNew, hPt.2.1]
          rfl
        · have h3eq : i = dt.constNames.size + 1 := by
            have hlt : i < dt.constNames.size + 2 := by
              have h0 := (Array.getElem?_eq_some_iff.mp hget).1
              simpa [dt', DeclTable.addType, Array.size_push] using h0
            exact eq_succ_of_bounds h1lt h2eq hlt
          subst h3eq
          simp only [dt', DeclTable.addType, array_getElem?_push_push_last] at hget
          cases Option.some.inj hget
          rw [hcsz, hRepAtNew, hPt.2.2.1]
          rfl
    · intro n hn
      rw [hCoreRes.2.2.2.2.1] at hn
      simp only [extendTypeNames, Finset.mem_insert] at hn
      rcases hn with hnew | hcontra1 | hcontra2 | hold
      · cases hnew
        exact ⟨dt.typeNames.size, by simp [dt', DeclTable.addType, request]⟩
      · cases hcontra1
      · cases hcontra2
      · obtain ⟨i, hi⟩ := sync.typeNames_cover n hold
        have hlt := (Array.getElem?_eq_some_iff.mp hi).1
        exact ⟨i, by simp [dt', DeclTable.addType, array_getElem?_push_lt hlt, hi]⟩
    · intro n hn
      rw [hCoreRes.2.2.2.2.1] at hn
      simp only [extendTypeNames, Finset.mem_insert] at hn
      rcases hn with hcontra | habs | hrep | hold
      · cases hcontra
      · cases habs
        exact ⟨dt.constNames.size, by simp [dt', DeclTable.addType, request, array_getElem?_push_push_mid]⟩
      · cases hrep
        exact ⟨dt.constNames.size + 1, array_getElem?_push_push_last dt.constNames absName repName⟩
      · obtain ⟨i, hi⟩ := sync.constNames_cover n hold
        have hlt := (Array.getElem?_eq_some_iff.mp hi).1
        exact ⟨i, by simp [dt', DeclTable.addType, array_getElem?_push_push_lt hlt, hi]⟩
  -- Prove updated GraphLicensed
  have hLic' : GraphLicensed dt'.registry res.context.signature g16 ops' consts' w'.type :=
    GraphLicensed.extend hExt hOlder lic ⟨c.rows, c.checked⟩ dec.model hDec'.model
      hSync'.interprets hInc (by simp [dt', DeclTable.addType]; exact Nat.le_add_right _ 2)
      hAgreeOps hAgreeConsts
      (fun k hk =>
        typeLicensed_mono_schemes repFnTyId
          (typeLicensed_mono_schemes absFnTyId
            (typeLicensed_mono_arities typeParams.length hk))) hlic
  -- Build canonical subterms & prove TermAt for eq1Id and eq2Id in g16
  let absC : CanonicalTerm :=
    CanonicalTerm.constant res.output.abstractionConstant (.function witCanon.ty carrier)
  let repC : CanonicalTerm :=
    CanonicalTerm.constant res.output.representationConstant (.function carrier witCanon.ty)
  let varAC : CanonicalTerm := CanonicalTerm.free ⟨Name.global "a", carrier⟩
  let varRC : CanonicalTerm := CanonicalTerm.free ⟨Name.global "r", witCanon.ty⟩
  have hAbsFnDest : absC.ty.destFunction? = some (witCanon.ty, carrier) := by
    simp [absC, CanonicalTerm.constant, Ty.function, Ty.destFunction?, TypeOp.function]
  have hRepFnDest : repC.ty.destFunction? = some (carrier, witCanon.ty) := by
    simp [repC, CanonicalTerm.constant, Ty.function, Ty.destFunction?, TypeOp.function]
  let repAC : CanonicalTerm := CanonicalTerm.applicationOfFunction repC varAC witCanon.ty hRepFnDest
  let absRepAC : CanonicalTerm := CanonicalTerm.applicationOfFunction absC repAC carrier hAbsFnDest
  let absRC : CanonicalTerm := CanonicalTerm.applicationOfFunction absC varRC carrier hAbsFnDest
  let repAbsRC : CanonicalTerm := CanonicalTerm.applicationOfFunction repC absRC witCanon.ty hRepFnDest
  let innerEqC : CanonicalTerm := CanonicalTerm.equalityOfSameType repAbsRC varRC rfl
  let pRC : CanonicalTerm := CanonicalTerm.applicationOfFunction predCanon varRC Ty.bool hDestFn
  have hAbsAt : TermAt w'.type w'.constant g16 absConstId absC.term := by
    have raw := TermAt.const (τ := w'.type) (κ := w'.constant) (ext16_5.key (mkConst_result h5).2)
    change TermAt w'.type consts' g16 absConstId (DBTerm.const (consts' absId) (w'.type absFnTyId)) at raw
    rw [hAbsAtNew, hAbsFnTyVal] at raw
    exact raw
  have hRepAt : TermAt w'.type w'.constant g16 repConstId repC.term := by
    have raw := TermAt.const (τ := w'.type) (κ := w'.constant) (ext16_6.key (mkConst_result h6).2)
    change TermAt w'.type consts' g16 repConstId (DBTerm.const (consts' repId) (w'.type repFnTyId)) at raw
    rw [hRepAtNew, hRepFnTyVal] at raw
    exact raw
  have hVarAAt : TermAt w'.type w'.constant g16 varAId varAC.term := by
    have raw := TermAt.free (τ := w'.type) (κ := w'.constant) (ext16_7.key (mkFree_result h7).2)
    change TermAt w'.type consts' g16 varAId (DBTerm.free ⟨Name.global "a", w'.type absCarrierId⟩) at raw
    rw [hCarrierVal] at raw
    exact raw
  have hVarRAt : TermAt w'.type w'.constant g16 varRId varRC.term := by
    have raw := TermAt.free (τ := w'.type) (κ := w'.constant) (ext16_8.key (mkFree_result h8).2)
    change TermAt w'.type consts' g16 varRId (DBTerm.free ⟨Name.global "r", w'.type witRow.ty⟩) at raw
    rw [hTyAgree witRow.ty hWitTyLive] at raw
    exact raw
  have hRepAAt : TermAt w'.type w'.constant g16 repAId repAC.term :=
    .app (ext16_9.key (mkApp_result h9).2) hRepAt hVarAAt
  have hAbsRepAAt : TermAt w'.type w'.constant g16 absRepAId absRepAC.term :=
    .app (ext16_10.key (mkApp_result h10).2) hAbsAt hRepAAt
  obtain ⟨hEq1At, hEq1Closed⟩ :=
    mkEq_termAt_and_closed h11 ext16_11 ⟨c16.rows, c16.checked⟩ hDec' hAbsRepAAt hVarAAt
  have hAbsRAt : TermAt w'.type w'.constant g16 absRId absRC.term :=
    .app (ext16_12.key (mkApp_result h12).2) hAbsAt hVarRAt
  have hRepAbsRAt : TermAt w'.type w'.constant g16 repAbsRId repAbsRC.term :=
    .app (ext16_13.key (mkApp_result h13).2) hRepAt hAbsRAt
  obtain ⟨hInnerEqAt, _⟩ :=
    mkEq_termAt_and_closed h14 ext16_14 ⟨c16.rows, c16.checked⟩ hDec' hRepAbsRAt hVarRAt
  have hInnerEqAt' : TermAt w'.type w'.constant g16 innerEqId innerEqC.term := hInnerEqAt
  have hPredAt16 : TermAt w'.type w'.constant g16 predId predCanon.term :=
    (located_transport hExt hOlder lic hAgreeOps hAgreeConsts dec.model hDec'.model hPredLoc').raw
  have hPRAt : TermAt w'.type w'.constant g16 pRId pRC.term :=
    .app (ext16_15.key (mkApp_result h15).2) hPredAt16 hVarRAt
  obtain ⟨hEq2At, hEq2Closed⟩ :=
    mkEq_termAt_and_closed h16 (Extends.refl g16) ⟨c16.rows, c16.checked⟩ hDec' hPRAt hInnerEqAt'
  -- Match exact pointwise conclusions from admitSourceTypeInTheory_pointwise
  have hConcl1 : HasTerm w' g16 eq1Id
      res.output.abstractionRepresentationTheorem.sequent.concl := by
    have heq1 := hPt.2.2.2.1
    rw [hCoreShape.2.1] at heq1
    simpa [HasTerm, heq1, carrier, hPt.1, hPt.2.1, hPt.2.2.1,
      absRepAC, repAC, absC, repC, varAC,
      CanonicalTerm.applicationOfFunction, CanonicalTerm.constant,
      CanonicalTerm.free] using hEq1At
  have hConcl2 : HasTerm w' g16 eq2Id
      res.output.representationAbstractionTheorem.sequent.concl := by
    have heq2 := hPt.2.2.2.2
    rw [hCoreShape.1, hCoreShape.2.1] at heq2
    simpa [HasTerm, heq2, carrier, hPt.1, hPt.2.1, hPt.2.2.1,
      pRC, innerEqC, repAbsRC, absRC, absC, repC, varRC,
      CanonicalTerm.equalityOfSameType, CanonicalTerm.applicationOfFunction,
      CanonicalTerm.constant, CanonicalTerm.free] using hEq2At
  -- Transport witnessParts Represents to g16 for exact axiom-support inheritance
  have hWitConclClosed : closedB g witnessParts.conclusion = true := by
    simp [closedB, hConclRow]
  have hRepWit' : Represents w' g16 grants witnessParts existenceThm :=
    represents_transport hExt ⟨c.rows, c.checked⟩ lic hAgreeOps hAgreeConsts
      dec hDec' hWitConclClosed (by simp [hWitHypsEmpty])
      hClosedWitGrants hLiveWit hRepWit
  have hRepAbsRep : Represents w' g16 grants ⟨[], eq1Id, witnessParts.grants⟩
      res.output.abstractionRepresentationTheorem := by
    refine ⟨hConcl1, ?_, ?_⟩
    · intro x; simp [hRes.2.2.2.2.1, request, hExistHypsEmpty]
    · intro s; rw [hRes.2.2.1]; exact hRepWit'.support s
  have hRepRepAbs : Represents w' g16 grants ⟨[], eq2Id, witnessParts.grants⟩
      res.output.representationAbstractionTheorem := by
    refine ⟨hConcl2, ?_, ?_⟩
    · intro x; simp [hRes.2.2.2.2.2, request, hExistHypsEmpty]
    · intro s; rw [hRes.2.2.2.1]; exact hRepWit'.support s
  -- Prove TheoremFormed for both output theorems via located_annotationsFormed
  have hOlder16 : TypeOrder g16 := (checkTerms_spec c16.checked).2.1
  have hExistFormed : TheoremFormed ctx.signature existenceThm :=
    hExistDerives.wellFormed
  obtain ⟨nEq1, hnEq1, _⟩ := (Option.any_eq_true _ _).mp hEq1Closed
  obtain ⟨tEq1, hLocEq1, _⟩ :=
    checkTerms_closed c16.checked hnEq1 hEq1Closed ops' w'.type consts'
      hDec'.model hDec'.fnName
  have hAnn1 : AnnotationsFormed res.context.signature
      res.output.abstractionRepresentationTheorem.sequent.concl.term :=
    (hLocEq1.raw.unique hConcl1) ▸
      located_annotationsFormed hSync'.interprets hDec'.model hOlder16 hLic' hLocEq1
  obtain ⟨nEq2, hnEq2, _⟩ := (Option.any_eq_true _ _).mp hEq2Closed
  obtain ⟨tEq2, hLocEq2, _⟩ :=
    checkTerms_closed c16.checked hnEq2 hEq2Closed ops' w'.type consts'
      hDec'.model hDec'.fnName
  have hAnn2 : AnnotationsFormed res.context.signature
      res.output.representationAbstractionTheorem.sequent.concl.term :=
    (hLocEq2.raw.unique hConcl2) ▸
      located_annotationsFormed hSync'.interprets hDec'.model hOlder16 hLic' hLocEq2
  have hFormed1 : TheoremFormed res.context.signature
      res.output.abstractionRepresentationTheorem := by
    refine ⟨⟨hAnn1, ?_⟩, ?_⟩
    · intro h hh; simp [hRes.2.2.2.2.1, request, hExistHypsEmpty] at hh
    · intro s hs
      rw [hRes.2.2.1] at hs
      exact (hExistFormed.2 s hs).mono hInc
  have hFormed2 : TheoremFormed res.context.signature
      res.output.representationAbstractionTheorem := by
    refine ⟨⟨hAnn2, ?_⟩, ?_⟩
    · intro h hh; simp [hRes.2.2.2.2.2, request, hExistHypsEmpty] at hh
    · intro s hs
      rw [hRes.2.2.2.1] at hs
      exact (hExistFormed.2 s hs).mono hInc
  have hFormed1B := theoremFormedB_complete res.context.signature witnesses hRealizes hFormed1
  have hFormed2B := theoremFormedB_complete res.context.signature witnesses hRealizes hFormed2
  have hCmdCheck : ProofExecution.Registered.Command.check policy ctx regCache
      (.typeDefinition origin request witnessSlot witnesses) =
        some ⟨res.context,
          [res.output.abstractionRepresentationTheorem,
           res.output.representationAbstractionTheorem]⟩ := by
    simp [ProofExecution.Registered.Command.check, hSlot, request, hAdm', hFormed1B, hFormed2B]
  have hDerives1 : TheoryDerives policy res.context
      res.output.abstractionRepresentationTheorem :=
    .typeAbstractionDefinition hAdm' hExistDerives hFormed1
  have hDerives2 : TheoryDerives policy res.context
      res.output.representationAbstractionTheorem :=
    .typeRepresentationDefinition hAdm' hExistDerives hFormed2
  -- Assemble all conclusions
  refine ⟨witnesses, predSource, res, hNamedAt, hAdm', hCmdCheck,
    hDerives1, hDerives2, hRepAbsRep, hRepRepAbs, hSync', hDec', hLic', ?_⟩
  intro p th hcc hch hcg hlp hrp
  exact represents_transport (w := w) (w' := w') hExt ⟨c.rows, c.checked⟩ lic
    hAgreeOps hAgreeConsts dec hDec' hcc hch hcg hlp hrp

#print axioms termHasNoFreeVars_sound
#print axioms collectTypeVarsInType_exact
#print axioms collectTypeVarsInTerm_exact
#print axioms sortedGlobalParams_eq_sortedParameters
#print axioms GraphLicensed.extend
#print axioms represents_transport
#print axioms installConstant_sound
#print axioms installType_sound

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarations
