module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelRules
public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelHelpers

/-!
# Semantic Environment, Store Invariant, and Structural Helper Soundness for `DeduktiKernel.tcalc`

Defines:
* `SymKind`, `RuleRecord` (per-rule ledger separating checked facts from recorded obligations),
  `SymEntry`, `DeduktiEnv`, `DeduktiEnv.toProfile`, `DeduktiEnv.toSig`, `DeduktiEnv.toRules`,
  `DeduktiEnv.toTheory`, and the tight biconditional 9-table store invariant `StoreOk`.
* `PremListInst` / `InferInst` inversion micro-lemmas and `hoSW` binder-template helpers.
* Decoders `toTList?`, `mkTList`, `toTBinds?`, `mkTBinds`, `toTEqns?`, `mkTEqns`, `mkTAppSpine`,
  and exact `Elab` / `toLFTerm?` / `toETerm?` bridge lemmas.
* `struct_sound`: standalone `sderivable_sound_ctx` soundness theorem on the full unmodified
  `DeduktiTheory store` covering every structural helper predicate (`lookup-pv`, `append-list`,
  `zip-eqs`, `same-len`, `pvars-bound`, `subst-pv`, `apply-sub`, `asub-fuel`, `apply-sub-ctx`,
  `apply-sub-eqs`, `split-spine`, `rebuild`, `split-pfx`, `same-const`, `is-non-app-b`,
  `tm-tag`, `whnf-clash`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelStruct

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Theory
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelRules
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelHelpers
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping (Sig Decl sigT lookupType lookupBody lift subst subst0)
open Mettapedia.GSLT.LanguageDef.LFProfile (Profile)
open Mettapedia.GSLT.Dedukti

/-! ## `TCalcSpec.Term` list, binding, equation, option, and spine encodings -/

def optToTerm : Option TTerm → TTerm
  | none => .app "none" []
  | some t => .app "some" [t]

def mkTList : List TTerm → TTerm
  | [] => .app "nil" []
  | x :: xs => .app "cons" [x, mkTList xs]

def toTList? : TTerm → Option (List TTerm)
  | .app "nil" [] => some []
  | .app "cons" [x, xs] => (toTList? xs).map (x :: ·)
  | _ => none

theorem toTList?_mkTList : ∀ xs : List TTerm, toTList? (mkTList xs) = some xs
  | [] => rfl
  | x :: xs => by simp [mkTList, toTList?, toTList?_mkTList xs]

theorem mkTList_of_toTList? {t : TTerm} {xs : List TTerm} (h : toTList? t = some xs) :
    t = mkTList xs := by
  unfold toTList? at h
  split at h
  · cases h; rfl
  · rename_i x rest
    obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [mkTList_of_toTList? hys]; rfl
  · cases h
termination_by sizeOf t

theorem mkTList_inj {xs ys : List TTerm} (h : mkTList xs = mkTList ys) : xs = ys :=
  Option.some.inj ((toTList?_mkTList xs).symm.trans (h ▸ toTList?_mkTList ys))

theorem mkTList_append (xs ys : List TTerm) :
    mkTList (xs ++ ys) =
      match xs with
      | [] => mkTList ys
      | x :: xs' => .app "cons" [x, mkTList (xs' ++ ys)] := by
  cases xs <;> rfl

def mkTBinds : List (TTerm × TTerm) → TTerm
  | [] => .app "cnil" []
  | (k, v) :: rest => .app "cbind" [k, v, mkTBinds rest]

def toTBinds? : TTerm → Option (List (TTerm × TTerm))
  | .app "cnil" [] => some []
  | .app "cbind" [k, v, rest] => (toTBinds? rest).map ((k, v) :: ·)
  | _ => none

theorem toTBinds?_mkTBinds : ∀ bs, toTBinds? (mkTBinds bs) = some bs
  | [] => rfl
  | (k, v) :: rest => by simp [mkTBinds, toTBinds?, toTBinds?_mkTBinds rest]

def lookupBind : List (TTerm × TTerm) → TTerm → Option TTerm
  | [], _ => none
  | (j, v) :: rest, k => if termEqB k j then some v else lookupBind rest k

theorem lookupBind_mem {bs : List (TTerm × TTerm)} {k v : TTerm}
    (h : lookupBind bs k = some v) : (k, v) ∈ bs := by
  induction bs with
  | nil => simp [lookupBind] at h
  | cons p rest ih =>
      rcases p with ⟨j, w⟩
      unfold lookupBind at h
      by_cases hkj : k = j
      · subst hkj
        have ht : termEqB k k = true := (termEqB_iff k k).mpr rfl
        simp [ht] at h; subst h; exact List.mem_cons_self
      · have hf : termEqB k j = false := by
          cases hb : termEqB k j
          · rfl
          · exact (hkj ((termEqB_iff k j).mp hb)).elim
        simp [hf] at h
        exact List.mem_cons_of_mem _ (ih h)

theorem lookupBind_none_iff {bs : List (TTerm × TTerm)} {k : TTerm} :
    lookupBind bs k = none ↔ ∀ v, (k, v) ∉ bs := by
  induction bs with
  | nil => simp [lookupBind]
  | cons p rest ih =>
      rcases p with ⟨j, w⟩
      unfold lookupBind
      by_cases hkj : k = j
      · subst hkj
        have ht : termEqB k k = true := (termEqB_iff k k).mpr rfl
        simp only [ht, ↓reduceIte, reduceCtorEq, false_iff, not_forall, Classical.not_not]
        exact ⟨w, List.mem_cons_self⟩
      · have hf : termEqB k j = false := by
          cases hb : termEqB k j
          · rfl
          · exact (hkj ((termEqB_iff k j).mp hb)).elim
        simp only [hf, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons, Prod.mk.injEq, hkj,
          false_and, false_or]

def mkTEqns : List (TTerm × TTerm) → TTerm
  | [] => .app "nil" []
  | (l, r) :: rest => .app "cons" [.app "eqn" [l, r], mkTEqns rest]

def toTEqns? : TTerm → Option (List (TTerm × TTerm))
  | .app "nil" [] => some []
  | .app "cons" [.app "eqn" [l, r], rest] => (toTEqns? rest).map ((l, r) :: ·)
  | _ => none

theorem toTEqns?_mkTEqns : ∀ es, toTEqns? (mkTEqns es) = some es
  | [] => rfl
  | (l, r) :: rest => by simp [mkTEqns, toTEqns?, toTEqns?_mkTEqns rest]

/-- Left-associated object-term application spine in `TCalcSpec.Term`. -/
def mkTAppSpine (h : TTerm) : List TTerm → TTerm
  | [] => h
  | u :: us => mkTAppSpine (.app "App" [h, u]) us

@[simp] theorem mkTAppSpine_nil (h : TTerm) : mkTAppSpine h [] = h := rfl
@[simp] theorem mkTAppSpine_cons (h u : TTerm) (us : List TTerm) :
    mkTAppSpine h (u :: us) = mkTAppSpine (.app "App" [h, u]) us := rfl

theorem mkTAppSpine_append (h : TTerm) (xs ys : List TTerm) :
    mkTAppSpine h (xs ++ ys) = mkTAppSpine (mkTAppSpine h xs) ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih => exact ih (.app "App" [h, x])

def mkEAppSpine (h : ETerm) : List ETerm → ETerm
  | [] => h
  | u :: us => mkEAppSpine (.app h u) us

@[simp] theorem mkEAppSpine_nil (h : ETerm) : mkEAppSpine h [] = h := rfl
@[simp] theorem mkEAppSpine_cons (h u : ETerm) (us : List ETerm) :
    mkEAppSpine h (u :: us) = mkEAppSpine (.app h u) us := rfl

theorem mkEAppSpine_append (h : ETerm) (xs ys : List ETerm) :
    mkEAppSpine h (xs ++ ys) = mkEAppSpine (mkEAppSpine h xs) ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih => exact ih (.app h x)

theorem erase_mkAppSpine_eq (h : LF.Term) (us : List LF.Term) :
    erase (mkAppSpine h us) = mkEAppSpine (erase h) (us.map erase) := by
  induction us generalizing h with
  | nil => rfl
  | cons u us ih => simpa [erase] using ih (.app h u)

theorem einst_mkEAppSpine (σ : Nat → ETerm) (h : ETerm) (us : List ETerm) :
    einst σ (mkEAppSpine h us) = mkEAppSpine (einst σ h) (us.map (einst σ)) := by
  induction us generalizing h with
  | nil => rfl
  | cons u us ih => simpa [einst, einstantiate] using ih (.app h u)

theorem ereduces_mkEAppSpine {θ : Theory} {h₁ h₂ : ETerm} {xs ys : List ETerm}
    (hh : EReduces θ h₁ h₂) (hxy : List.Forall₂ (EReduces θ) xs ys) :
    EReduces θ (mkEAppSpine h₁ xs) (mkEAppSpine h₂ ys) := by
  induction hxy generalizing h₁ h₂ with
  | nil => exact hh
  | cons hx _ ih => exact ih (EReduces.app hh hx)

theorem erasedConv_mkEAppSpine {θ : Theory} {h₁ h₂ : ETerm} {xs ys : List ETerm}
    (hh : ErasedConv θ h₁ h₂) (hxy : List.Forall₂ (ErasedConv θ) xs ys) :
    ErasedConv θ (mkEAppSpine h₁ xs) (mkEAppSpine h₂ ys) := by
  induction hxy generalizing h₁ h₂ with
  | nil => exact hh
  | cons hx _ ih => exact ih (ErasedConv.app hh hx)

theorem elab_mkTAppSpine_iff {d gs h args e} :
    Elab d gs (mkTAppSpine h args) e ↔
      ∃ eh eargs, Elab d gs h eh ∧ List.Forall₂ (Elab d gs) args eargs ∧
        e = mkAppSpine eh eargs := by
  induction args generalizing h with
  | nil =>
      constructor
      · intro he; exact ⟨e, [], he, .nil, rfl⟩
      · rintro ⟨eh, eargs, hh, hfa, rfl⟩; cases hfa; exact hh
  | cons u us ih =>
      simp only [mkTAppSpine_cons, ih]
      constructor
      · rintro ⟨ehu, eus, hhu, hfa, rfl⟩
        obtain ⟨eh, eu, hh, hu, rfl⟩ := hhu.inv_app
        exact ⟨eh, eu :: eus, hh, .cons hu hfa, rfl⟩
      · rintro ⟨eh, eargs, hh, hfa, rfl⟩
        cases hfa with
        | cons hu hfus => exact ⟨.app eh _, _, .app hh hu, hfus, rfl⟩

theorem toLFTerm?_mkTAppSpine_iff {d gs h args e} :
    toLFTerm? d gs (mkTAppSpine h args) = some e ↔
      ∃ eh eargs, toLFTerm? d gs h = some eh ∧
        List.Forall₂ (fun a ea => toLFTerm? d gs a = some ea) args eargs ∧
        e = mkAppSpine eh eargs := by
  induction args generalizing h with
  | nil =>
      constructor
      · intro he; exact ⟨e, [], he, .nil, rfl⟩
      · rintro ⟨eh, eargs, hh, hfa, rfl⟩; cases hfa; exact hh
  | cons u us ih =>
      simp only [mkTAppSpine_cons, ih]
      constructor
      · rintro ⟨ehu, eus, hhu, hfa, rfl⟩
        simp only [toLFTerm?] at hhu
        cases hf : toLFTerm? d gs h <;> cases hu : toLFTerm? d gs u <;> simp [hf, hu] at hhu
        subst hhu; exact ⟨_, _ :: eus, rfl, List.Forall₂.cons hu hfa, rfl⟩
      · rintro ⟨eh, eargs, hh, hfa, rfl⟩
        cases hfa with
        | cons hu hfus => exact ⟨.app eh _, _, by simp [toLFTerm?, hh, hu], hfus, rfl⟩

theorem toETerm?_mkTAppSpine_iff {d gs h args e} :
    toETerm? d gs (mkTAppSpine h args) = some e ↔
      ∃ eh eargs, toETerm? d gs h = some eh ∧
        List.Forall₂ (fun a ea => toETerm? d gs a = some ea) args eargs ∧
        e = mkEAppSpine eh eargs := by
  induction args generalizing h with
  | nil =>
      constructor
      · intro he; exact ⟨e, [], he, .nil, rfl⟩
      · rintro ⟨eh, eargs, hh, hfa, rfl⟩; cases hfa; exact hh
  | cons u us ih =>
      simp only [mkTAppSpine_cons, ih]
      constructor
      · rintro ⟨ehu, eus, hhu, hfa, rfl⟩
        simp only [toETerm?] at hhu
        cases hf : toETerm? d gs h <;> cases hu : toETerm? d gs u <;> simp [hf, hu] at hhu
        subst hhu; exact ⟨_, _ :: eus, rfl, List.Forall₂.cons hu hfa, rfl⟩
      · rintro ⟨eh, eargs, hh, hfa, rfl⟩
        cases hfa with
        | cons hu hfus => exact ⟨.app eh _, _, by simp [toETerm?, hh, hu], hfus, rfl⟩

theorem noULam_mkTAppSpine {h : TTerm} {args : List TTerm} :
    noULam (mkTAppSpine h args) = true ↔ noULam h = true ∧ ∀ a ∈ args, noULam a = true := by
  induction args generalizing h with
  | nil => simp
  | cons u us ih =>
      simp only [mkTAppSpine_cons, ih, noULam, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp,
        and_assoc]

/-! ## Semantic environment & 9-table store invariant -/

/-- Classification of a declared symbol's `sym-kind` token. -/
inductive SymKind where
  | static
  | defKind
  | injKind
  | thmKind
  | other (raw : TTerm)
  deriving DecidableEq, Repr

def SymKind.toTerm : SymKind → TTerm
  | .static => .app "k-static" []
  | .defKind => .app "k-def" []
  | .injKind => .app "k-inj" []
  | .thmKind => .app "k-thm" []
  | .other raw => raw

def SymKind.ofTerm : TTerm → SymKind
  | .app "k-static" [] => .static
  | .app "k-def" [] => .defKind
  | .app "k-inj" [] => .injKind
  | .app "k-thm" [] => .thmKind
  | raw => .other raw

theorem SymKind.toTerm_ofTerm (t : TTerm) : (SymKind.ofTerm t).toTerm = t := by
  unfold SymKind.ofTerm
  split <;> rfl

/-- Per-rule ledger recording both **checked** facts (discharged by `cr/one`) and **recorded**
    per-document obligations (confluence at non-orthogonal/def-mixing stages, `CancellableN` on
    explicitly marked `k-inj` heads, left-linearity for Church-style conversion lifting, etc.). -/
structure RuleRecord where
  stage                : Nat
  raw                  : TTerm
  pctxRaw              : TTerm
  modTok               : TTerm
  nameTok              : TTerm
  mClosed              : closedAtom modTok = true
  cClosed              : closedAtom nameTok = true
  ps                   : List TTerm
  eps                  : List LF.Term
  psElab               : List.Forall₂ (fun p ep => toLFTerm? 0 [] p = some ep) ps eps
  psNoFv               : ∀ p ∈ ps, noFv p = true
  rhs                  : TTerm
  erhs                 : LF.Term
  rhsElab              : Elab 0 [] rhs erhs
  rhsNoFv              : noFv rhs = true
  rawEq                : raw = .app "rdef" [pctxRaw, .app "sp" [.app "Const" [modTok, nameTok], mkTList ps], rhs]
  isAlgebraic          : algebraic true (mkAppSpine (.con (encConst modTok nameTok)) eps) = true
  rhsVarsBound         : usesOnly (patternVars (mkAppSpine (.con (encConst modTok nameTok)) eps)) 0 erhs = true
  shadowsDef           : Bool
  cancelledStaticHeads : List (String × Nat)
  cancelledInjHeads    : List (String × Nat)
  usedPiInj            : Bool
  hasFunEqHyp          : Bool
  hasCrossSortAssign   : Bool
  emptySub             : Bool

def RuleRecord.headName (r : RuleRecord) : String := encConst r.modTok r.nameTok
def RuleRecord.lhsLF (r : RuleRecord) : LF.Term := mkAppSpine (.con r.headName) r.eps
def RuleRecord.lfRule (r : RuleRecord) : RewriteRule := ⟨r.lhsLF, r.erhs⟩
def RuleRecord.isLeftLinear (r : RuleRecord) : Bool := decide (patternVars r.lhsLF).Nodup
def RuleRecord.hasULam (r : RuleRecord) : Bool := !noULam r.rhs

theorem RuleRecord.headConst_lhs (r : RuleRecord) :
    headConst r.lfRule.lhs = some r.headName :=
  headConst_mkAppSpine (.con r.headName) r.eps

theorem RuleRecord.toETerm?_ps (r : RuleRecord) :
    List.Forall₂ (fun p ep => toETerm? 0 [] p = some (erase ep)) r.ps r.eps := by
  have go : ∀ {ps eps}, List.Forall₂ (fun p ep => toLFTerm? 0 [] p = some ep) ps eps →
      List.Forall₂ (fun p ep => toETerm? 0 [] p = some (erase ep)) ps eps := by
    intro ps eps h
    induction h with
    | nil => exact .nil
    | cons hp _ ih => exact .cons (toETerm?_of_elab (elab_of_toLFTerm? hp)) ih
  exact go r.psElab

theorem RuleRecord.toETerm?_rhs (r : RuleRecord) :
    toETerm? 0 [] r.rhs = some (erase r.erhs) :=
  toETerm?_of_elab r.rhsElab

/-- Semantic entry for one declared constant `(Const modTok nameTok)`. -/
structure SymEntry where
  modTok    : TTerm
  nameTok   : TTerm
  mClosed   : closedAtom modTok = true
  cClosed   : closedAtom nameTok = true
  tyRaw     : TTerm
  tyLF      : LF.Term
  tyElab    : Elab 0 [] tyRaw tyLF
  tyNoPVar  : noPVar tyRaw = true
  tyClosed  : Closed tyLF
  kind      : SymKind
  visRaw    : TTerm
  defRaw    : Option TTerm
  defLF     : Option LF.Term
  defMatch  : match defRaw, defLF with
              | none, none => True
              | some t, some e => Elab 0 [] t e ∧ noPVar t = true ∧ Closed e
              | _, _ => False
  rules     : List RuleRecord
  rulesHead : ∀ r ∈ rules, r.modTok = modTok ∧ r.nameTok = nameTok
  staticClean : kind = .static → defRaw = none ∧ rules = []
  thmClean    : kind = .thmKind → defRaw = none ∧ rules = []
  otherClean  : (∃ raw, kind = .other raw) → defRaw = none ∧ rules = []

def SymEntry.key (e : SymEntry) : TTerm × TTerm := (e.modTok, e.nameTok)
def SymEntry.constName (e : SymEntry) : String := encConst e.modTok e.nameTok
def SymEntry.toDecl (e : SymEntry) : Decl :=
  match e.defLF with
  | none => .const e.constName e.tyLF
  | some b => .defn e.constName e.tyLF b

/-- Full semantic document environment mirroring all 9 store tables of `DeduktiKernel.tcalc`. -/
structure DeduktiEnv where
  profile      : Option TTerm
  loadedMods   : List TTerm
  syms         : List SymEntry
  allRules     : List RuleRecord
  pendingGroup : Option (List RuleRecord)
  nextStage    : Nat
  symsNodup    : (syms.map SymEntry.key).Nodup
  rulesSynced  : ∀ e ∈ syms, ∀ r ∈ e.rules, r ∈ allRules
  allRulesHead : ∀ r ∈ allRules, ∃ e ∈ syms, e.modTok = r.modTok ∧ e.nameTok = r.nameTok ∧ r ∈ e.rules

def DeduktiEnv.empty : DeduktiEnv where
  profile := none
  loadedMods := []
  syms := []
  allRules := []
  pendingGroup := none
  nextStage := 0
  symsNodup := List.nodup_nil
  rulesSynced := fun _ h => nomatch h
  allRulesHead := fun _ h => nomatch h

def DeduktiEnv.toProfile (env : DeduktiEnv) : Profile :=
  DeduktiKernelHelpers.toProfile env.profile

def DeduktiEnv.toSig (env : DeduktiEnv) : Sig :=
  env.syms.map SymEntry.toDecl

def DeduktiEnv.toRules (env : DeduktiEnv) : List RewriteRule :=
  env.allRules.map RuleRecord.lfRule

def DeduktiEnv.toTheory (env : DeduktiEnv) : Theory :=
  Theory.ofSig env.toSig env.toRules

def DeduktiEnv.allLeftLinear (env : DeduktiEnv) : Prop :=
  ∀ r ∈ env.allRules, r.isLeftLinear = true

def DeduktiEnv.allTransparentNoULam (env : DeduktiEnv) : Prop :=
  (∀ e ∈ env.syms, noULam e.tyRaw = true ∧ ∀ b, e.defRaw = some b → noULam b = true) ∧
  (∀ r ∈ env.allRules, noULam r.rhs = true)

def DeduktiEnv.hasNoDefs (env : DeduktiEnv) : Prop :=
  ∀ e ∈ env.syms, e.defRaw = none

def DeduktiEnv.isRuleFree (env : DeduktiEnv) : Prop :=
  env.allRules = []

theorem DeduktiEnv.sym_unique {env : DeduktiEnv} {e₁ e₂ : SymEntry}
    (h1 : e₁ ∈ env.syms) (h2 : e₂ ∈ env.syms)
    (hm : e₁.modTok = e₂.modTok) (hc : e₁.nameTok = e₂.nameTok) : e₁ = e₂ := by
  have go : ∀ (xs : List SymEntry), (xs.map SymEntry.key).Nodup →
      ∀ {a b}, a ∈ xs → b ∈ xs → a.key = b.key → a = b := by
    intro xs hnd
    induction xs with
    | nil => intro _ _ h; cases h
    | cons x rest ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd
        intro a b ha hb hkey
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact (hnd.1 (hkey ▸ List.mem_map.mpr ⟨b, hb', rfl⟩)).elim
        · exact (hnd.1 (hkey.symm ▸ List.mem_map.mpr ⟨a, ha', rfl⟩)).elim
        · exact ih hnd.2 ha' hb' hkey
  exact go env.syms env.symsNodup h1 h2 (Prod.ext hm hc)

theorem DeduktiEnv.constName_eq_iff {e₁ e₂ : SymEntry} :
    e₁.constName = e₂.constName ↔ e₁.key = e₂.key := by
  constructor
  · intro h; obtain ⟨hm, hc⟩ := encConst_inj h; exact Prod.ext hm hc
  · intro h
    have h1 : e₁.modTok = e₂.modTok := congrArg Prod.fst h
    have h2 : e₁.nameTok = e₂.nameTok := congrArg Prod.snd h
    simp [SymEntry.constName, h1, h2]

theorem DeduktiEnv.lookupType_of_mem {env : DeduktiEnv} {e : SymEntry} (he : e ∈ env.syms) :
    sigT env.toSig e.constName = some e.tyLF := by
  have go : ∀ (xs : List SymEntry), (xs.map SymEntry.key).Nodup →
      ∀ {e}, e ∈ xs → lookupType (xs.map SymEntry.toDecl) e.constName = some e.tyLF := by
    intro xs hnd
    induction xs with
    | nil => intro _ h; cases h
    | cons x rest ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · cases hd : e.defLF <;> simp [SymEntry.toDecl, hd, lookupType]
        · have hne : e.constName ≠ x.constName := by
            intro hcn
            have hk := DeduktiEnv.constName_eq_iff.mp hcn
            exact hnd.1 (hk ▸ List.mem_map.mpr ⟨e, he', rfl⟩)
          cases hd : x.defLF <;> simp [SymEntry.toDecl, hd, lookupType, hne, ih hnd.2 he']
  exact go env.syms env.symsNodup he

theorem DeduktiEnv.lookupBody_of_mem {env : DeduktiEnv} {e : SymEntry} (he : e ∈ env.syms) :
    lookupBody env.toSig e.constName = e.defLF := by
  have go : ∀ (xs : List SymEntry), (xs.map SymEntry.key).Nodup →
      ∀ {e}, e ∈ xs → lookupBody (xs.map SymEntry.toDecl) e.constName = e.defLF := by
    intro xs hnd
    induction xs with
    | nil => intro _ h; cases h
    | cons x rest ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · cases h : e.defLF with
          | some b => simp [SymEntry.toDecl, h, lookupBody]
          | none =>
              simp only [List.map_cons, SymEntry.toDecl, h, lookupBody]
              clear ih h he
              induction rest with
              | nil => rfl
              | cons y ys ihy =>
                  simp only [List.map_cons, List.mem_cons, not_or] at hnd ⊢
                  have hne : e.constName ≠ y.constName := fun hcn =>
                    hnd.1.1 (DeduktiEnv.constName_eq_iff.mp hcn)
                  cases hy : y.defLF <;> simp [SymEntry.toDecl, hy, lookupBody, hne]
                  · exact ihy ⟨hnd.1.2, (List.nodup_cons.mp hnd.2).2⟩
                  · exact ihy ⟨hnd.1.2, (List.nodup_cons.mp hnd.2).2⟩
        · have hne : e.constName ≠ x.constName := fun hcn =>
            hnd.1 ((DeduktiEnv.constName_eq_iff.mp hcn) ▸ List.mem_map.mpr ⟨e, he', rfl⟩)
          cases hd : x.defLF <;> simp [SymEntry.toDecl, hd, lookupBody, hne, ih hnd.2 he']
  exact go env.syms env.symsNodup he

theorem DeduktiEnv.mem_of_lookupType {env : DeduktiEnv} {name : String} {T : LF.Term}
    (h : sigT env.toSig name = some T) :
    ∃ e ∈ env.syms, e.constName = name ∧ e.tyLF = T := by
  have go : ∀ xs : List SymEntry, lookupType (xs.map SymEntry.toDecl) name = some T →
      ∃ e ∈ xs, e.constName = name ∧ e.tyLF = T := by
    intro xs h
    induction xs with
    | nil => simp [lookupType] at h
    | cons x rest ih =>
        simp only [List.map_cons] at h
        unfold SymEntry.toDecl at h
        cases hx : x.defLF <;> simp [hx, lookupType] at h
        · split at h
          · rename_i heq; cases h; exact ⟨x, List.mem_cons_self, heq.symm, rfl⟩
          · obtain ⟨e, he, h1, h2⟩ := ih h; exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
        · split at h
          · rename_i heq; cases h; exact ⟨x, List.mem_cons_self, heq.symm, rfl⟩
          · obtain ⟨e, he, h1, h2⟩ := ih h; exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
  exact go env.syms h

theorem DeduktiEnv.mem_of_lookupBody {env : DeduktiEnv} {name : String} {b : LF.Term}
    (h : lookupBody env.toSig name = some b) :
    ∃ e ∈ env.syms, e.constName = name ∧ e.defLF = some b := by
  have go : ∀ xs : List SymEntry, lookupBody (xs.map SymEntry.toDecl) name = some b →
      ∃ e ∈ xs, e.constName = name ∧ e.defLF = some b := by
    intro xs h
    induction xs with
    | nil => simp [lookupBody] at h
    | cons x rest ih =>
        simp only [List.map_cons] at h
        unfold SymEntry.toDecl at h
        cases hx : x.defLF <;> simp [hx, lookupBody] at h
        · obtain ⟨e, he, h1, h2⟩ := ih h; exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
        · split at h
          · rename_i heq; cases h; exact ⟨x, List.mem_cons_self, heq.symm, hx⟩
          · obtain ⟨e, he, h1, h2⟩ := ih h; exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
  exact go env.syms h

/-- **Unconditional structural properties of `env.toTheory`** (zero confluence, zero SR!): -/
theorem DeduktiEnv.headed (env : DeduktiEnv) : env.toTheory.Headed := by
  intro r hr
  obtain ⟨rr, _, rfl⟩ := List.mem_map.mp hr
  exact ⟨rr.headName, rr.headConst_lhs⟩

theorem DeduktiEnv.leftAlgebraic (env : DeduktiEnv) : env.toTheory.LeftAlgebraic := by
  intro r hr
  obtain ⟨rr, _, rfl⟩ := List.mem_map.mp hr
  exact rr.isAlgebraic

theorem DeduktiEnv.closedTypes (env : DeduktiEnv) : env.toTheory.ClosedTypes := by
  intro name T h
  obtain ⟨e, _, _, rfl⟩ := env.mem_of_lookupType h
  exact e.tyClosed

theorem DeduktiEnv.closedBodies (env : DeduktiEnv) : env.toTheory.ClosedBodies := by
  intro name b h
  obtain ⟨e, _, _, hdef⟩ := env.mem_of_lookupBody h
  have hm := e.defMatch
  cases hraw : e.defRaw <;> simp [hraw, hdef] at hm
  exact hm.2.2

theorem DeduktiEnv.body_none_of_hasNoDefs {env : DeduktiEnv} (hnd : env.hasNoDefs)
    (name : String) : env.toTheory.body name = none := by
  cases hb : env.toTheory.body name with
  | none => rfl
  | some b =>
      obtain ⟨e, he, _, hdef⟩ := env.mem_of_lookupBody hb
      have hm := e.defMatch
      rw [hnd e he, hdef] at hm; cases hm

theorem DeduktiEnv.static_not_defines {env : DeduktiEnv} {e : SymEntry}
    (he : e ∈ env.syms) (hst : e.kind = .static) : ¬ env.toTheory.Defines e.constName := by
  obtain ⟨hdef, hrules⟩ := e.staticClean hst
  rintro (hb | ⟨r, hr, hhc⟩)
  · have := env.lookupBody_of_mem he
    change env.toTheory.body e.constName = e.defLF at this
    rw [this] at hb
    have hm := e.defMatch
    rw [hdef] at hm
    cases hd : e.defLF
    · exact hb hd
    · rw [hd] at hm; cases hm
  · obtain ⟨rr, hrr, rfl⟩ := List.mem_map.mp hr
    rw [rr.headConst_lhs] at hhc
    have hname : rr.headName = e.constName := Option.some.inj hhc
    obtain ⟨hm, hc⟩ := encConst_inj hname
    obtain ⟨e', he', hm', hc', hmem'⟩ := env.allRulesHead rr hrr
    have heq : e' = e := env.sym_unique he' he (hm'.trans hm) (hc'.trans hc)
    subst heq; rw [hrules] at hmem'; cases hmem'

/-- Tight biconditional invariant matching all 9 `store-map` tables of `DeduktiKernel.tcalc`
    (`last-out` is strictly write-only and never read by any rule). -/
structure StoreOk (env : DeduktiEnv) (store : TTerm → Prop) : Prop where
  profile_iff : ∀ {k p},
    store (.app "profile" [k, p]) ↔ k = .app "cur" [] ∧ env.profile = some p
  loadedMod_iff : ∀ {m v},
    store (.app "loaded-mod" [m, v]) ↔ m ∈ env.loadedMods ∧ v = .app "ok" []
  symTy_iff : ∀ {h T},
    store (.app "sym-ty" [h, T]) ↔
      ∃ e ∈ env.syms, h = .app "Const" [e.modTok, e.nameTok] ∧ T = e.tyRaw
  symKind_iff : ∀ {h k},
    store (.app "sym-kind" [h, k]) ↔
      ∃ e ∈ env.syms, h = .app "Const" [e.modTok, e.nameTok] ∧ k = e.kind.toTerm
  symVis_iff : ∀ {h v},
    store (.app "sym-vis" [h, v]) ↔
      ∃ e ∈ env.syms, h = .app "Const" [e.modTok, e.nameTok] ∧ v = e.visRaw
  symDef_iff : ∀ {h d},
    store (.app "sym-def" [h, d]) ↔
      ∃ e ∈ env.syms, h = .app "Const" [e.modTok, e.nameTok] ∧ d = optToTerm e.defRaw
  symRules_iff : ∀ {h rs},
    store (.app "sym-rules" [h, rs]) ↔
      ∃ e ∈ env.syms, h = .app "Const" [e.modTok, e.nameTok] ∧
        rs = mkTList (e.rules.map RuleRecord.raw)
  checkedGroup_iff : ∀ {k g},
    store (.app "checked-group" [k, g]) ↔
      k = .app "ok" [] ∧ ∃ pg, env.pendingGroup = some pg ∧
        g = mkTList (pg.map RuleRecord.raw)
  lastOut_only : ∀ {k v}, store (.app "last-out" [k, v]) → k = .app "res" []
  only_tables : ∀ {a}, store a →
    ∃ p x y, a = .app p [x, y] ∧
      p ∈ ["profile", "loaded-mod", "sym-ty", "sym-kind", "sym-vis",
           "sym-def", "sym-rules", "checked-group", "last-out"]

theorem StoreOk.not_mem_other {env store} (hs : StoreOk env store) {p : String} {args : List TTerm}
    (hp : p ∉ ["profile", "loaded-mod", "sym-ty", "sym-kind", "sym-vis",
               "sym-def", "sym-rules", "checked-group", "last-out"]) :
    ¬ store (.app p args) := by
  intro ha
  obtain ⟨p', _, _, heq, hmem⟩ := hs.only_tables ha
  have := (TCalcSpec.Term.app.inj heq).1; subst this; exact hp hmem

theorem storeOk_empty : StoreOk DeduktiEnv.empty (fun _ => False) where
  profile_iff := by simp [DeduktiEnv.empty]
  loadedMod_iff := by simp [DeduktiEnv.empty]
  symTy_iff := by simp [DeduktiEnv.empty]
  symKind_iff := by simp [DeduktiEnv.empty]
  symVis_iff := by simp [DeduktiEnv.empty]
  symDef_iff := by simp [DeduktiEnv.empty]
  symRules_iff := by simp [DeduktiEnv.empty]
  checkedGroup_iff := by simp [DeduktiEnv.empty]
  lastOut_only := fun h => h.elim
  only_tables := fun h => h.elim

/-- Well-formedness of the scoped assumption list `Γ`: contains only the 4 declared family heads. -/
def CtxOnlyFamHeads (Γ : List (String × TTerm)) : Prop :=
  ∀ e ∈ Γ,
    (e.1 = "G" ∧ ∃ x T, e.2 = .app "var-ty" [x, T]) ∨
    (e.1 = "E" ∧ ∃ u eq, e.2 = .app "eq-hyp" [u, eq]) ∨
    (e.1 = "HasE" ∧ ∃ u, e.2 = .app "has-e" [u]) ∨
    (e.1 = "M" ∧ ∃ u m, e.2 = .app "cur-mod" [u, m])

theorem ctxOnlyFamHeads_nil : CtxOnlyFamHeads [] := fun _ h => nomatch h

theorem ctxOnlyFamHeads_cons_G {Γ x T} (h : CtxOnlyFamHeads Γ) :
    CtxOnlyFamHeads (("G", .app "var-ty" [x, T]) :: Γ) := by
  intro e he; rcases List.mem_cons.mp he with rfl | h'
  · exact Or.inl ⟨rfl, x, T, rfl⟩
  · exact h e h'

theorem ctxOnlyFamHeads_cons_E {Γ u eq} (h : CtxOnlyFamHeads Γ) :
    CtxOnlyFamHeads (("E", .app "eq-hyp" [u, eq]) :: Γ) := by
  intro e he; rcases List.mem_cons.mp he with rfl | h'
  · exact Or.inr (Or.inl ⟨rfl, u, eq, rfl⟩)
  · exact h e h'

theorem ctxOnlyFamHeads_cons_HasE {Γ u} (h : CtxOnlyFamHeads Γ) :
    CtxOnlyFamHeads (("HasE", .app "has-e" [u]) :: Γ) := by
  intro e he; rcases List.mem_cons.mp he with rfl | h'
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, u, rfl⟩))
  · exact h e h'

theorem ctxOnlyFamHeads_cons_M {Γ u m} (h : CtxOnlyFamHeads Γ) :
    CtxOnlyFamHeads (("M", .app "cur-mod" [u, m]) :: Γ) := by
  intro e he; rcases List.mem_cons.mp he with rfl | h'
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, u, m, rfl⟩))
  · exact h e h'

theorem ctxOnlyFamHeads_reset {Γ fs} (h : CtxOnlyFamHeads Γ) :
    CtxOnlyFamHeads (resetFams fs Γ) := by
  intro e he
  exact h e (List.mem_of_mem_filter he)

theorem CtxOnlyFamHeads.not_mem_other {Γ} (h : CtxOnlyFamHeads Γ) {f p : String}
    {args : List TTerm} (hp : p ∉ ["var-ty", "eq-hyp", "has-e", "cur-mod"]) :
    (f, .app p args) ∉ Γ := by
  intro hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp
  rcases h _ hm with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, _, he⟩ <;>
    exact absurd (TCalcSpec.Term.app.inj he).1 (by simp [hp])

/-! ## `PremListInst` & `hoSW` micro-lemmas -/

theorem inv_prem_nil {st fh wild b τ ps} (h : PremListInst st fh wild b τ [] ps) : ps = [] := by
  cases h; rfl

theorem inv_prem_atom {st fh wild b τ p args rest ps}
    (h : PremListInst st fh wild b τ (.atom p args :: rest) ps) :
    ∃ ps', ps = .req (.app p (args.map (hoSW τ 0))) :: ps' ∧ PremListInst st fh wild b τ rest ps' := by
  cases h with
  | cons hp hrest => cases hp with | atom => exact ⟨_, rfl, hrest⟩

theorem inv_prem_neq {st fh wild b τ a c rest ps}
    (h : PremListInst st fh wild b τ (.neq a c :: rest) ps) :
    hoDiffers 0 plainHOState []
      (hoSW (hoMaskWilds wild τ) 0 a) (hoSW (hoMaskWilds wild τ) 0 c) = true ∧
      PremListInst st fh wild b τ rest ps := by
  cases h with
  | cons hp hrest => cases hp with | neq hne => exact ⟨hne, hrest⟩

theorem dk_neq_loc_app2 {n bound : Nat} {wild : Nat → Bool} {τ : HOSolution}
    (hwf : solWf n bound τ) {i j k : Nat} (hi : i < n) (hj : j < n) (hk : k < n)
    (hwi : wild i = false) (hwj : wild j = false) (hwk : wild k = false)
    {f : String} (hf : f ≠ "@apply")
    (hd : hoDiffers 0 plainHOState []
      (hoSW (hoMaskWilds wild τ) 0 (.loc i))
      (hoSW (hoMaskWilds wild τ) 0 (.app f [.loc j, .loc k])) = true) :
    hoSW τ 0 (.loc i) ≠ hoSW τ 0 (.app f [.loc j, .loc k]) := by
  rw [hoSW_mask_eq_of_noWild 0 (.loc i) (by simp [noWild, hwi]),
      hoSW_mask_eq_of_noWild 0 (.app f [.loc j, .loc k]) (by simp [noWild, noWildList, hwj, hwk])] at hd
  exact hoDiffers_ne_of_ground hd
    (hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta hwf hi))
    (by
      simp only [hoSW, hoSWAppFrom, hf, ↓reduceIte, hoSWList, hoHasUnknown, hoHasUnknownList,
        Bool.or_false, Bool.or_eq_false_iff]
      exact ⟨hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta hwf hj),
             hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta hwf hk)⟩)

theorem dk_neq_app2_app2 {n bound : Nat} {wild : Nat → Bool} {τ : HOSolution}
    (hwf : solWf n bound τ) {i₁ i₂ j₁ j₂ : Nat}
    (hi₁ : i₁ < n) (hi₂ : i₂ < n) (hj₁ : j₁ < n) (hj₂ : j₂ < n)
    (hwi₁ : wild i₁ = false) (hwi₂ : wild i₂ = false)
    (hwj₁ : wild j₁ = false) (hwj₂ : wild j₂ = false)
    {f : String} (hf : f ≠ "@apply")
    (hd : hoDiffers 0 plainHOState []
      (hoSW (hoMaskWilds wild τ) 0 (.app f [.loc i₁, .loc i₂]))
      (hoSW (hoMaskWilds wild τ) 0 (.app f [.loc j₁, .loc j₂])) = true) :
    hoSW τ 0 (.app f [.loc i₁, .loc i₂]) ≠ hoSW τ 0 (.app f [.loc j₁, .loc j₂]) := by
  rw [hoSW_mask_eq_of_noWild 0 (.app f [.loc i₁, .loc i₂]) (by simp [noWild, noWildList, hwi₁, hwi₂]),
      hoSW_mask_eq_of_noWild 0 (.app f [.loc j₁, .loc j₂]) (by simp [noWild, noWildList, hwj₁, hwj₂])] at hd
  exact hoDiffers_ne_of_ground hd
    (by
      simp only [hoSW, hoSWAppFrom, hf, ↓reduceIte, hoSWList, hoHasUnknown, hoHasUnknownList,
        Bool.or_false, Bool.or_eq_false_iff]
      exact ⟨hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta hwf hi₁),
             hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta hwf hi₂)⟩)
    (by
      simp only [hoSW, hoSWAppFrom, hf, ↓reduceIte, hoSWList, hoHasUnknown, hoHasUnknownList,
        Bool.or_false, Bool.or_eq_false_iff]
      exact ⟨hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta hwf hj₁),
             hoHasUnknown_false_of_noMeta _ (solWf_hoSW_loc_noMeta hwf hj₂)⟩)

theorem inv_prem_reset1 {st fh wild b τ fams p args rest ps}
    (h : PremListInst st fh wild b τ (.reset fams [.atom p args] :: rest) ps) :
    ∃ ps', ps = .reset fams (.req (.app p (args.map (hoSW τ 0)))) :: ps' ∧
      PremListInst st fh wild b τ rest ps' := by
  cases h with
  | cons hp hrest =>
      cases hp with
      | reset hb =>
          cases hb with
          | cons ha hnil =>
              cases ha with
              | atom => cases hnil; exact ⟨_, rfl, hrest⟩

theorem inv_prem_with1 {st fh wild b τ fam fargs body rest ps}
    (h : PremListInst st fh wild b τ (.withAssump fam fargs body :: rest) ps) :
    ∃ bi ps', PremListInst st fh wild b τ body bi ∧ PremListInst st fh wild b τ rest ps' ∧
      ps = bi.map (.withAssump fam (.app (fh fam) (fargs.map (hoSW τ 0)))) ++ ps' := by
  cases h with
  | cons hp hrest =>
      cases hp with
      | withAssump hb => exact ⟨_, _, hb, hrest, rfl⟩

theorem inv_prem_fresh_atom {st fh wild b τ x p args rest ps}
    {M : List (String × TTerm) → TTerm → Prop} {Γ : List (String × TTerm)}
    (h : PremListInst st fh wild b τ (.fresh x [.atom p args] :: rest) ps)
    (hhold : ∀ q ∈ ps, PremHoldsCtx M Γ q) :
    (∃ L : List Nat, ∀ k, b ≤ k → k ∉ L →
      M Γ (.app p (args.map (hoSW (updLoc τ x (freshAtom k)) 0)))) ∧
    (∃ ps', PremListInst st fh wild b τ rest ps' ∧ ∀ q ∈ ps', PremHoldsCtx M Γ q) := by
  cases h with
  | cons hp hrest =>
      cases hp with
      | @fresh _ _ _ _ count children opened =>
          have hstep : ∀ k, b ≤ k →
              List.ofFn (children k) =
                [.req (.app p (args.map (hoSW (updLoc τ x (freshAtom k)) 0)))] := by
            intro k hbk
            have ho := opened k hbk
            obtain ⟨ps0, h1, h2⟩ := inv_prem_atom ho
            rw [inv_prem_nil h2] at h1; exact h1
          have hcnt : count = 1 := by
            have := congrArg List.length (hstep b (Nat.le_refl b)); simp at this; exact this
          subst hcnt
          have hall : PremHoldsCtx M Γ (.all fun k => children k ⟨0, by omega⟩) :=
            hhold _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩))
          obtain ⟨L, hL⟩ := hall
          refine ⟨⟨L, fun k hbk hkL => ?_⟩, _, hrest, fun q hq =>
            hhold q (List.mem_append_right _ hq)⟩
          have hck : PremHoldsCtx M Γ (children k 0) := hL k hkL
          have heq := hstep k hbk
          simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at heq
          rw [heq] at hck; exact hck

theorem inv_prem_fresh_with_atom {st fh wild b τ x fam fargs p args rest ps}
    {M : List (String × TTerm) → TTerm → Prop} {Γ : List (String × TTerm)}
    (h : PremListInst st fh wild b τ (.fresh x [.withAssump fam fargs [.atom p args]] :: rest) ps)
    (hhold : ∀ q ∈ ps, PremHoldsCtx M Γ q) :
    (∃ L : List Nat, ∀ k, b ≤ k → k ∉ L →
      M ((fam, .app (fh fam) (fargs.map (hoSW (updLoc τ x (freshAtom k)) 0))) :: Γ)
        (.app p (args.map (hoSW (updLoc τ x (freshAtom k)) 0)))) ∧
    (∃ ps', PremListInst st fh wild b τ rest ps' ∧ ∀ q ∈ ps', PremHoldsCtx M Γ q) := by
  cases h with
  | cons hp hrest =>
      cases hp with
      | @fresh _ _ _ _ count children opened =>
          have hstep : ∀ k, b ≤ k →
              List.ofFn (children k) =
                [.withAssump fam (.app (fh fam) (fargs.map (hoSW (updLoc τ x (freshAtom k)) 0)))
                  (.req (.app p (args.map (hoSW (updLoc τ x (freshAtom k)) 0))))] := by
            intro k hbk
            obtain ⟨bi, ps0, hbi, hnil, h1⟩ := inv_prem_with1 (opened k hbk)
            obtain ⟨bi0, h2, hnil2⟩ := inv_prem_atom hbi
            rw [inv_prem_nil hnil] at h1
            rw [inv_prem_nil hnil2] at h2
            simpa [h2] using h1
          have hcnt : count = 1 := by
            have := congrArg List.length (hstep b (Nat.le_refl b)); simp at this; exact this
          subst hcnt
          have hall : PremHoldsCtx M Γ (.all fun k => children k ⟨0, by omega⟩) :=
            hhold _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩))
          obtain ⟨L, hL⟩ := hall
          refine ⟨⟨L, fun k hbk hkL => ?_⟩, _, hrest, fun q hq =>
            hhold q (List.mem_append_right _ hq)⟩
          have hck : PremHoldsCtx M Γ (children k 0) := hL k hkL
          have heq := hstep k hbk
          simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at heq
          rw [heq] at hck; exact hck

theorem updLoc_vLocal_ne {τ : HOSolution} {x i : Nat} {v : TTerm} (hne : i ≠ x) :
    updLoc τ x v (.vLocal i) = τ (.vLocal i) := by
  unfold updLoc
  have h : (VarKey.vLocal i == VarKey.vLocal x) = false := by
    rw [beq_eq_false_iff_ne]; intro heq; cases heq; exact hne rfl
  simp [h]

theorem updLoc_vLocal_eq {τ : HOSolution} {x : Nat} {v : TTerm} :
    updLoc τ x v (.vLocal x) = some v := by
  unfold updLoc; simp

theorem hoSW_updLoc_ne {τ : HOSolution} {x i : Nat} {v : TTerm} (hne : i ≠ x) :
    hoSW (updLoc τ x v) 0 (.loc i) = hoSW τ 0 (.loc i) := by
  simp only [hoSW, hoSWKey, updLoc_vLocal_ne hne]

theorem hoSW_updLoc_eq {τ : HOSolution} {x : Nat} {v : TTerm} :
    hoSW (updLoc τ x v) 0 (.loc x) = v := by
  simp [hoSW, hoSWKey, updLoc_vLocal_eq, hoLift]

/-- If `(x. ($b x))` instantiates to `.lam bb` where `bb` is not stuck at `"@apply"`,
    then `τ (.vLocal i) = some (.lam bb)`. -/
theorem hoSW_lam_eta_inv {τ : HOSolution} {i : Nat} {bb : TTerm}
    (h : hoSW τ 0 (.lam (.app "@apply" [.loc i, .bvar 0])) = .lam bb)
    (hne : ∀ args, bb ≠ .app "@apply" args) :
    τ (.vLocal i) = some (.lam bb) := by
  cases hτ : τ (.vLocal i) with
  | none =>
      simp only [hoSW, hoSWList, hoSWAppFrom, ↓reduceIte, hoKeyOf, hoSWApply, hτ] at h
      exact (hne _ (TCalcSpec.Term.lam.inj h).symm).elim
  | some v =>
      cases v with
      | lam body =>
          rw [hoSW_eta_lam hτ] at h
          cases TCalcSpec.Term.lam.inj h
          rfl
      | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ =>
          simp only [hoSW, hoSWList, hoSWAppFrom, ↓reduceIte, hoKeyOf, hoSWApply, hτ] at h
          exact (hne _ (TCalcSpec.Term.lam.inj h).symm).elim

theorem hoSW_beta1_updLoc {τ : HOSolution} {i x : Nat} {body v : TTerm}
    (h : τ (.vLocal i) = some (.lam body)) (hne : i ≠ x) :
    hoSW (updLoc τ x v) 0 (.app "@apply" [.loc i, .loc x]) =
      hoSubst (hoBetaMap 0 [v]) body := by
  rw [hoSW_beta1 (by rw [updLoc_vLocal_ne hne]; exact h), hoSW_updLoc_eq]

theorem solWf_namesOf_lam {n bound i : Nat} {τ : HOSolution} {body : TTerm}
    (hwf : solWf n bound τ) (hi : i < n) (h : τ (.vLocal i) = some (.lam body))
    {k : Nat} (hbk : bound ≤ k) : k ∉ namesOf body := by
  obtain ⟨v, hv, _, _, hnb, _, _⟩ := hwf i hi
  rw [h] at hv; cases hv
  intro hm
  have := hnb k hm
  omega

theorem solWf_namesOf {n bound i : Nat} {τ : HOSolution} {v : TTerm}
    (hwf : solWf n bound τ) (hi : i < n) (h : τ (.vLocal i) = some v)
    {k : Nat} (hbk : bound ≤ k) : k ∉ namesOf v := by
  obtain ⟨w, hw, _, _, hnb, _, _⟩ := hwf i hi
  rw [h] at hw; cases hw
  intro hm
  have := hnb k hm
  omega

theorem hoSW_loc_eq {τ : HOSolution} {i : Nat} {v : TTerm} (h : τ (.vLocal i) = some v) :
    hoSW τ 0 (.loc i) = v := by
  simp [hoSW, hoSWKey, h, hoLift]

theorem solWf_namesOf_hoSW {n bound i : Nat} {τ : HOSolution}
    (hwf : solWf n bound τ) (hi : i < n) {k : Nat} (hbk : bound ≤ k) :
    k ∉ namesOf (hoSW τ 0 (.loc i)) := by
  obtain ⟨v, hv, _, _, hnb, _, _⟩ := hwf i hi
  rw [hoSW_loc_eq hv]
  intro hm; have := hnb k hm; omega

/-! ## `instAbove` / `einstAbove` (capture-avoiding `PVar` substitution inside open `gs` contexts) -/

/-- Replace indices `≥ d` by `τ (i - d)` without re-lifting `τ` over `d` (shifting `τ` by `+1`
    each time a local binder is entered). -/
def instAbove (d : Nat) (τ : Nat → LF.Term) : LF.Term → LF.Term
  | .var i => if i < d then .var i else τ (i - d)
  | .srt s => .srt s
  | .con c => .con c
  | .app f u => .app (instAbove d τ f) (instAbove d τ u)
  | .pi a b => .pi (instAbove d τ a) (instAbove (d + 1) (fun m => lift 1 0 (τ m)) b)
  | .lam a b => .lam (instAbove d τ a) (instAbove (d + 1) (fun m => lift 1 0 (τ m)) b)

def einstAbove (d : Nat) (τ : Nat → ETerm) : ETerm → ETerm
  | .var i => if i < d then .var i else τ (i - d)
  | .srt s => .srt s
  | .con c => .con c
  | .app f u => .app (einstAbove d τ f) (einstAbove d τ u)
  | .pi a b => .pi (einstAbove d τ a) (einstAbove (d + 1) (fun m => elift 1 0 (τ m)) b)
  | .lam b => .lam (einstAbove (d + 1) (fun m => elift 1 0 (τ m)) b)

theorem instAbove_zero (τ : Nat → LF.Term) (t : LF.Term) :
    instAbove 0 τ t = inst τ t := by
  have go : ∀ (u : LF.Term) (c : Nat) (ρ : Nat → LF.Term),
      (∀ m, ρ m = lift c 0 (τ m)) → instAbove c ρ u = instantiate τ c u := by
    intro u
    induction u with
    | var i =>
        intro c ρ hρ
        by_cases hi : i < c <;> simp [instAbove, instantiate, hi, hρ]
    | srt _ | con _ => intros; rfl
    | app f a ihf iha => intro c ρ hρ; simp [instAbove, instantiate, ihf c ρ hρ, iha c ρ hρ]
    | pi a b iha ihb =>
        intro c ρ hρ
        simp only [instAbove, instantiate, iha c ρ hρ]
        congr 1; apply ihb; intro m; rw [hρ m, lift_lift_same]; congr 1; omega
    | lam a b iha ihb =>
        intro c ρ hρ
        simp only [instAbove, instantiate, iha c ρ hρ]
        congr 1; apply ihb; intro m; rw [hρ m, lift_lift_same]; congr 1; omega
  exact go t 0 τ (fun m => (lift_zero (τ m) 0).symm)

theorem instAbove_lift_eq_inst (g : Nat) (τ : Nat → LF.Term) (t : LF.Term) :
    instAbove g τ (lift g 0 t) = inst τ t := by
  have go : ∀ (u : LF.Term) (c : Nat) (ρ : Nat → LF.Term),
      (∀ m, ρ m = lift c 0 (τ m)) →
      instAbove (g + c) ρ (lift g c u) = instantiate τ c u := by
    intro u
    induction u with
    | var i =>
        intro c ρ hρ
        by_cases hi : i < c
        · have h1 : i < g + c := by omega
          simp [lift, instAbove, instantiate, hi, h1]
        · have h1 : ¬ i + g < g + c := by omega
          simp only [lift, instAbove, instantiate, hi, h1, ↓reduceIte, hρ]
          congr 2; omega
    | srt _ | con _ => intros; rfl
    | app f a ihf iha => intro c ρ hρ; simp [lift, instAbove, instantiate, ihf c ρ hρ, iha c ρ hρ]
    | pi a b iha ihb =>
        intro c ρ hρ
        simp only [lift, instAbove, instantiate, iha c ρ hρ]
        congr 1
        have heq : g + c + 1 = g + (c + 1) := by omega
        rw [heq]; apply ihb; intro m; rw [hρ m, lift_lift_same]; congr 1; omega
    | lam a b iha ihb =>
        intro c ρ hρ
        simp only [lift, instAbove, instantiate, iha c ρ hρ]
        congr 1
        have heq : g + c + 1 = g + (c + 1) := by omega
        rw [heq]; apply ihb; intro m; rw [hρ m, lift_lift_same]; congr 1; omega
  simpa using go t 0 τ (fun m => (lift_zero (τ m) 0).symm)

theorem einstAbove_elift_eq_einst (g : Nat) (τ : Nat → ETerm) (t : ETerm) :
    einstAbove g τ (elift g 0 t) = einst τ t := by
  have go : ∀ (u : ETerm) (c : Nat) (ρ : Nat → ETerm),
      (∀ m, ρ m = elift c 0 (τ m)) →
      einstAbove (g + c) ρ (elift g c u) = einstantiate τ c u := by
    intro u
    induction u with
    | var i =>
        intro c ρ hρ
        by_cases hi : i < c
        · have h1 : i < g + c := by omega
          simp [elift, einstAbove, einstantiate, hi, h1]
        · have h1 : ¬ i + g < g + c := by omega
          simp only [elift, einstAbove, einstantiate, hi, h1, ↓reduceIte, hρ]
          congr 2; omega
    | srt _ | con _ => intros; rfl
    | app f a ihf iha => intro c ρ hρ; simp [elift, einstAbove, einstantiate, ihf c ρ hρ, iha c ρ hρ]
    | pi a b iha ihb =>
        intro c ρ hρ
        simp only [elift, einstAbove, einstantiate, iha c ρ hρ]
        congr 1
        have heq : g + c + 1 = g + (c + 1) := by omega
        rw [heq]; apply ihb; intro m; rw [hρ m, elift_elift]; congr 1; omega
    | lam b ihb =>
        intro c ρ hρ
        simp only [elift, einstAbove, einstantiate]
        congr 1
        have heq : g + c + 1 = g + (c + 1) := by omega
        rw [heq]; apply ihb; intro m; rw [hρ m, elift_elift]; congr 1; omega
  simpa using go t 0 τ (fun m => (elift_zero (τ m) 0).symm)

theorem toETerm?_cons_gs {d gs k t e} (h : toETerm? d gs t = some e) (hk : k ∉ gs) :
    toETerm? d (k :: gs) t = some (elift 1 d e) := by
  unfold toETerm? at h ⊢
  split at h
  · split at h
    · cases h; simp [*, elift]
    · cases h
  · cases h; rfl
  · cases h; rfl
  · split at h
    · cases h; simp [*, elift]
    · cases h
  · rename_i x
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    have hne : x ≠ k := fun hx => hk (hx ▸ idxOf?_mem hp)
    have hge : ¬ d + p < d := by omega
    simp only [idxOf?_cons_ne hne, hp, Option.map_some, elift, hge, ↓reduceIte]
    rfl
  · split at h
    · cases h
      rename_i j hj
      have hge : ¬ d + gs.length + encTermNat j < d := by omega
      simp only [hj, ↓reduceIte, elift, hge, List.length_cons]
      congr 2; omega
    · cases h
  · rename_i f u
    cases hf : toETerm? d gs f <;> cases hu : toETerm? d gs u <;> simp [hf, hu] at h
    cases h
    simp [toETerm?_cons_gs hf hk, toETerm?_cons_gs hu hk, elift]
  · rename_i a b
    cases ha : toETerm? d gs a <;> cases hb : toETerm? (d + 1) gs b <;> simp [ha, hb] at h
    cases h
    simp [toETerm?_cons_gs ha hk, toETerm?_cons_gs hb hk, elift]
  · rename_i b
    obtain ⟨eb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [toETerm?_cons_gs hb hk, elift]
  · rename_i b
    obtain ⟨eb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [toETerm?_cons_gs hb hk, elift]
  · cases h
termination_by sizeOf t

theorem toETerm?_weaken_nil {d t e} (h : toETerm? d [] t = some e) (gs : List Nat) :
    toETerm? d gs t = some (elift gs.length d e) := by
  unfold toETerm? at h ⊢
  split at h
  · split at h
    · cases h; simp [*, elift]
    · cases h
  · cases h; rfl
  · cases h; rfl
  · split at h
    · cases h; simp [*, elift]
    · cases h
  · simp [idxOf?] at h
  · split at h
    · cases h
      rename_i j hj
      have hge : ¬ d + ([] : List Nat).length + encTermNat j < d := by omega
      simp only [hj, ↓reduceIte, elift, List.length_nil, Nat.add_zero]
      have hge2 : ¬ d + encTermNat j < d := by omega
      simp only [hge2, ↓reduceIte]; congr 2; omega
    · cases h
  · rename_i f u
    cases hf : toETerm? d [] f <;> cases hu : toETerm? d [] u <;> simp [hf, hu] at h
    cases h
    simp [toETerm?_weaken_nil hf gs, toETerm?_weaken_nil hu gs, elift]
  · rename_i a b
    cases ha : toETerm? d [] a <;> cases hb : toETerm? (d + 1) [] b <;> simp [ha, hb] at h
    cases h
    simp [toETerm?_weaken_nil ha gs, toETerm?_weaken_nil hb gs, elift]
  · rename_i b
    obtain ⟨eb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [toETerm?_weaken_nil hb gs, elift]
  · rename_i b
    obtain ⟨eb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [toETerm?_weaken_nil hb gs, elift]
  · cases h
termination_by sizeOf t

/-- Free-variable containment check on domain-erased terms (`eusesOnly`). -/
def eusesOnly (allowed : List Nat) (depth : Nat) : ETerm → Bool
  | .var i => decide (i < depth) || decide (i - depth ∈ allowed)
  | .srt _ | .con _ => true
  | .pi a b => eusesOnly allowed depth a && eusesOnly allowed (depth + 1) b
  | .lam b => eusesOnly allowed (depth + 1) b
  | .app f u => eusesOnly allowed depth f && eusesOnly allowed depth u

theorem einstantiate_congr_of_eusesOnly {allowed : List Nat} {f g : Nat → ETerm}
    (hag : ∀ i ∈ allowed, f i = g i) :
    ∀ (t : ETerm) (d : Nat), eusesOnly allowed d t = true →
      einstantiate f d t = einstantiate g d t
  | .var i, d, hu => by
      by_cases hi : i < d
      · simp [einstantiate, hi]
      · simp only [eusesOnly, hi, decide_false, Bool.false_or, decide_eq_true_eq] at hu
        simp [einstantiate, hi, hag _ hu]
  | .srt _, _, _ | .con _, _, _ => rfl
  | .pi a b, d, hu => by
      simp only [eusesOnly, Bool.and_eq_true] at hu
      simp [einstantiate, einstantiate_congr_of_eusesOnly hag a d hu.1,
        einstantiate_congr_of_eusesOnly hag b (d + 1) hu.2]
  | .lam b, d, hu => by
      simp [einstantiate, einstantiate_congr_of_eusesOnly hag b (d + 1) hu]
  | .app fn a, d, hu => by
      simp only [eusesOnly, Bool.and_eq_true] at hu
      simp [einstantiate, einstantiate_congr_of_eusesOnly hag fn d hu.1,
        einstantiate_congr_of_eusesOnly hag a d hu.2]

theorem eusesOnly_erase_of_usesOnly {allowed : List Nat} :
    ∀ (t : LF.Term) (d : Nat), usesOnly allowed d t = true → eusesOnly allowed d (erase t) = true
  | .var _, _, h => h
  | .srt _, _, _ | .con _, _, _ => rfl
  | .pi a b, d, h => by
      simp only [usesOnly, Bool.and_eq_true] at h
      simp [erase, eusesOnly, eusesOnly_erase_of_usesOnly a d h.1,
        eusesOnly_erase_of_usesOnly b (d + 1) h.2]
  | .lam _ b, d, h => by
      simp only [usesOnly, Bool.and_eq_true] at h
      simp [erase, eusesOnly, eusesOnly_erase_of_usesOnly b (d + 1) h.2]
  | .app f u, d, h => by
      simp only [usesOnly, Bool.and_eq_true] at h
      simp [erase, eusesOnly, eusesOnly_erase_of_usesOnly f d h.1,
        eusesOnly_erase_of_usesOnly u d h.2]

/-! ## Structural helper predicate specifications & `struct_sound` -/

/-- Exact specification of `subst-pv sig t t'` on `toLFTerm?`, `Elab`, `toETerm?`, and `noULam`. -/
def SubstPvSpec (sig t t' : TTerm) : Prop :=
  ∀ bs, toTBinds? sig = some bs →
    (∀ gs e (τ : Nat → LF.Term),
      Elab 0 gs t e →
      (∀ k v, lookupBind bs k = some v → closedAtom k = true → Elab 0 gs v (τ (encTermNat k))) →
      (∀ k, lookupBind bs k = none → closedAtom k = true →
        τ (encTermNat k) = .var (gs.length + encTermNat k)) →
      Elab 0 gs t' (instAbove gs.length τ e)) ∧
    (∀ gs e (τ : Nat → LF.Term),
      toLFTerm? 0 gs t = some e →
      (∀ k v, lookupBind bs k = some v → closedAtom k = true →
        toLFTerm? 0 gs v = some (τ (encTermNat k))) →
      (∀ k, lookupBind bs k = none → closedAtom k = true →
        τ (encTermNat k) = .var (gs.length + encTermNat k)) →
      toLFTerm? 0 gs t' = some (instAbove gs.length τ e))

/-- Reflexive-transitive closure of `SubstPvSpec` for iterated `apply-sub` / `asub-fuel`. -/
inductive IterSubstPv (sub : TTerm) : TTerm → TTerm → Prop where
  | refl (t : TTerm) : IterSubstPv sub t t
  | step {a b c : TTerm} : SubstPvSpec sub a b → IterSubstPv sub b c → IterSubstPv sub a c

theorem SubstPvSpec.toETerm_of_elab {sig t t' bs gs e} {τ : Nat → ETerm}
    (hs : SubstPvSpec sig t t') (hbs : toTBinds? sig = some bs)
    (he : Elab 0 gs t e)
    (hhit : ∀ k v, lookupBind bs k = some v → closedAtom k = true →
      ∃ lv, Elab 0 gs v lv ∧ erase lv = τ (encTermNat k))
    (hmiss : ∀ k, lookupBind bs k = none → closedAtom k = true →
      τ (encTermNat k) = .var (gs.length + encTermNat k)) :
    ∃ e', Elab 0 gs t' e' ∧ erase e' = einstAbove gs.length τ (erase e) := by
  classical
  let τLF : Nat → LF.Term := fun m =>
    if h : ∃ k v, encTermNat k = m ∧ lookupBind bs k = some v ∧ closedAtom k = true then
      let k := h.choose
      let v := h.choose_spec.choose
      have hk := h.choose_spec.choose_spec
      (hhit k v hk.2.1 hk.2.2).choose
    else .var (gs.length + m)
  have h1 : ∀ k v, lookupBind bs k = some v → closedAtom k = true →
      Elab 0 gs v (τLF (encTermNat k)) := by
    intro k v hlk hkc
    have hex : ∃ k' v', encTermNat k' = encTermNat k ∧ lookupBind bs k' = some v' ∧
        closedAtom k' = true := ⟨k, v, rfl, hlk, hkc⟩
    simp only [τLF, hex, ↓reduceDIte]
    have hspec := hex.choose_spec.choose_spec
    have hkeq : hex.choose = k := encTermNat_inj hspec.1
    have hlk' : lookupBind bs k = some hex.choose_spec.choose :=
      @Eq.subst TTerm (fun x => lookupBind bs x = some hex.choose_spec.choose) _ _ hkeq hspec.2.1
    have hveq : hex.choose_spec.choose = v := Option.some.inj (hlk'.symm.trans hlk)
    have h1' := (hhit _ _ hspec.2.1 hspec.2.2).choose_spec.1
    exact @Eq.subst TTerm (fun w => Elab 0 gs w (hhit _ _ hspec.2.1 hspec.2.2).choose) _ _ hveq h1'
  have h2 : ∀ k, lookupBind bs k = none → closedAtom k = true →
      τLF (encTermNat k) = .var (gs.length + encTermNat k) := by
    intro k hlk hkc
    have hne : ¬ ∃ k' v', encTermNat k' = encTermNat k ∧ lookupBind bs k' = some v' ∧
        closedAtom k' = true := by
      rintro ⟨k', v', hke, hlk', _⟩
      have := encTermNat_inj hke; subst this; rw [hlk] at hlk'; cases hlk'
    simp only [τLF, hne, ↓reduceDIte]
  have hel' := (hs bs hbs).1 gs e τLF he h1 h2
  refine ⟨instAbove gs.length τLF e, hel', ?_⟩
  have her : ∀ {d gs u eu} (ρL : Nat → LF.Term) (ρE : Nat → ETerm),
      Elab d gs u eu →
      (∀ k, closedAtom k = true → erase (ρL (encTermNat k)) = ρE (encTermNat k)) →
      erase (instAbove (d + gs.length) ρL eu) = einstAbove (d + gs.length) ρE (erase eu) := by
    intro d gs u eu ρL ρE h
    induction h generalizing ρL ρE with
    | @bvar d' gs' j hj =>
        intro _; have : j < d' + gs'.length := by omega
        simp [instAbove, einstAbove, erase, this]
    | srtType | srtKind | const _ _ => intros; rfl
    | @fv d' gs' x p hp =>
        intro _; have : d' + p < d' + gs'.length := by have := idxOf?_lt hp; omega
        simp [instAbove, einstAbove, erase, this]
    | @pvar d' gs' j hj =>
        intro hag
        have hge : ¬ d' + gs'.length + encTermNat j < d' + gs'.length := by omega
        simp only [instAbove, einstAbove, erase, hge, ↓reduceIte]
        have hsub : d' + gs'.length + encTermNat j - (d' + gs'.length) = encTermNat j := by omega
        rw [hsub]; exact hag j hj
    | app _ _ ihf ihu => intro hag; simp [instAbove, einstAbove, erase, ihf _ _ hag, ihu _ _ hag]
    | @pi d' gs' _ _ _ _ _ _ iha ihb =>
        intro hag
        simp only [instAbove, einstAbove, erase, iha _ _ hag]
        congr 1
        have heq : d' + gs'.length + 1 = (d' + 1) + gs'.length := by omega
        rw [heq]; exact ihb _ _ (fun k hk => by simp [erase_lift, hag k hk])
    | @lam d' gs' _ _ _ _ _ _ _ ihb =>
        intro hag
        simp only [instAbove, einstAbove, erase]
        congr 1
        have heq : d' + gs'.length + 1 = (d' + 1) + gs'.length := by omega
        rw [heq]; exact ihb _ _ (fun k hk => by simp [erase_lift, hag k hk])
    | @ulam d' gs' _ _ _ _ ihb =>
        intro hag
        simp only [instAbove, einstAbove, erase]
        congr 1
        have heq : d' + gs'.length + 1 = (d' + 1) + gs'.length := by omega
        rw [heq]; exact ihb _ _ (fun k hk => by simp [erase_lift, hag k hk])
  simpa using her τLF τ he (fun k hkc => by
    cases hlk : lookupBind bs k with
    | none => rw [h2 k hlk hkc, hmiss k hlk hkc]; rfl
    | some v =>
        have hex : ∃ k' v', encTermNat k' = encTermNat k ∧ lookupBind bs k' = some v' ∧
            closedAtom k' = true := ⟨k, v, rfl, hlk, hkc⟩
        simp only [τLF, hex, ↓reduceDIte]
        have hspec := hex.choose_spec.choose_spec
        have hkeq : hex.choose = k := encTermNat_inj hspec.1
        have he' := (hhit _ _ hspec.2.1 hspec.2.2).choose_spec.2
        exact he'.trans (congrArg (fun x => τ (encTermNat x)) hkeq))

/-- Non-application outer shape (head returned by `split-spine`). -/
def isNonAppTTerm : TTerm → Prop
  | .app "App" [_, _] => False
  | _ => True

/-- Syntactic weak-head normal form predicate (no `.app "App" [.app "Lam" _, _]` or `ULam` redex
    at the head of any application spine). -/
def isWhnfTTerm : TTerm → Prop
  | .app "App" [f, _] =>
      (∀ a b, f ≠ .app "Lam" [a, b]) ∧ (∀ b, f ≠ .app "ULam" [b]) ∧ isWhnfTTerm f
  | _ => True

theorem isWhnfTTerm_mkTAppSpine {h : TTerm} (hn : isNonAppTTerm h)
    (hnl : ∀ a b, h ≠ .app "Lam" [a, b]) (hnu : ∀ b, h ≠ .app "ULam" [b])
    (args : List TTerm) : isWhnfTTerm (mkTAppSpine h args) := by
  induction args using List.reverseRecOn with
  | nil =>
      cases h with
      | app s xs =>
          cases xs with
          | nil => simp [isWhnfTTerm]
          | cons a rest =>
              cases rest with
              | nil => simp [isWhnfTTerm]
              | cons b rest2 =>
                  cases rest2 with
                  | nil =>
                      by_cases hs : s = "App"
                      · subst hs; exact False.elim hn
                      · simp [isWhnfTTerm, hs]
                  | cons _ _ => simp [isWhnfTTerm]
      | _ => trivial
  | append_singleton xs x ih =>
      rw [mkTAppSpine_append]; dsimp only [mkTAppSpine, isWhnfTTerm]
      refine ⟨?_, ?_, ih⟩
      · intro a b heq
        cases xs using List.reverseRecOn with
        | nil => exact hnl a b heq
        | append_singleton ys y =>
            rw [mkTAppSpine_append] at heq; exact absurd (TCalcSpec.Term.app.inj heq).1 (by decide)
      · intro b heq
        cases xs using List.reverseRecOn with
        | nil => exact hnu b heq
        | append_singleton ys y =>
            rw [mkTAppSpine_append] at heq; exact absurd (TCalcSpec.Term.app.inj heq).1 (by decide)

def isLamLikeTTerm : TTerm → Bool
  | .app "Lam" [_, _] => true
  | .app "ULam" [_] => true
  | _ => false

theorem not_isLamLike_of_whnf_app {f u : TTerm} (hw : isWhnfTTerm (.app "App" [f, u])) :
    isLamLikeTTerm f = false := by
  unfold isLamLikeTTerm
  split
  · rename_i a b; exact (hw.1 a b rfl).elim
  · rename_i b; exact (hw.2.1 b rfl).elim
  · rfl

/-- Tag code matching `tm-tag` in `DeduktiKernel.tcalc` (collapsing `Lam` and `ULam` to `t-lam`). -/
def tTermTagMatches (t tag : TTerm) : Prop :=
  ∀ {gs e}, Elab 0 gs t e →
    (tag = .app "t-srt" [] ∧ lfTag e = 0) ∨
    (tag = .app "t-const" [] ∧ lfTag e = 1) ∨
    (tag = .app "t-pi" [] ∧ lfTag e = 2) ∨
    (tag = .app "t-lam" [] ∧ lfTag e = 3) ∨
    (tag = .app "t-app" [] ∧ lfTag e = 4) ∨
    (tag = .app "t-fv" [] ∧ ∃ i, e = .var i ∧ i < gs.length) ∨
    (tag = .app "t-pvar" [] ∧ ∃ i, e = .var i ∧ gs.length ≤ i)

/-- Structural motive covering all 17 helper predicates in Parts 5 and 6. -/
def StructCore (Γ : List (String × TTerm)) : TTerm → Prop
  | .app "lookup-pv" [sig, k, res] =>
      ∀ bs, toTBinds? sig = some bs →
        (res = .app "none" [] ∧ lookupBind bs k = none) ∨
        (∃ v, res = .app "some" [v] ∧ lookupBind bs k = some v)
  | .app "append-list" [xs, ys, zs] =>
      ∀ l1 l2, toTList? xs = some l1 → toTList? ys = some l2 → zs = mkTList (l1 ++ l2)
  | .app "zip-eqs" [xs, ys, acc, out] =>
      ∀ l1 l2 a, toTList? xs = some l1 → toTList? ys = some l2 → toTEqns? acc = some a →
        ∃ o, toTEqns? out = some o ∧ l1.length = l2.length ∧
          (∀ p, p ∈ o ↔ p ∈ a ∨ p ∈ List.zip l1 l2)
  | .app "same-len" [xs, ys, r] =>
      ∀ l1 l2, toTList? xs = some l1 → toTList? ys = some l2 →
        (r = .app "tt" [] ∧ l1.length = l2.length) ∨
        (r = .app "ff" [] ∧ l1.length ≠ l2.length)
  | .app "var-ty" [x, T] => ("G", .app "var-ty" [x, T]) ∈ Γ
  | .app "eq-hyp" [u, eq] => ("E", .app "eq-hyp" [u, eq]) ∈ Γ
  | .app "is-synth-term" [t] => isLamLikeTTerm t = false
  | .app "pvars-bound" [t] =>
      (∀ {gs e} (allowed : List Nat), toLFTerm? 0 gs t = some e →
        (∀ k T, ("G", .app "var-ty" [.app "PVar" [k], T]) ∈ Γ →
          closedAtom k = true → encTermNat k ∈ allowed) →
        usesOnly allowed gs.length e = true) ∧
      (∀ {gs e} (allowed : List Nat), Elab 0 gs t e →
        (∀ k T, ("G", .app "var-ty" [.app "PVar" [k], T]) ∈ Γ →
          closedAtom k = true → encTermNat k ∈ allowed) →
        eusesOnly allowed gs.length (erase e) = true)
  | .app "subst-pv" [sig, t, t'] => SubstPvSpec sig t t'
  | .app "apply-sub" [sub, t, out] => IterSubstPv sub t out
  | .app "asub-fuel" [_, sub, t, out] => IterSubstPv sub t out
  | .app "apply-sub-ctx" [sub, g, g2] =>
      ∀ bs, toTBinds? g = some bs →
        ∃ bs2, toTBinds? g2 = some bs2 ∧
          List.Forall₂ (fun p q => p.1 = q.1 ∧ IterSubstPv sub p.2 q.2) bs bs2
  | .app "apply-sub-eqs" [sub, es, es2] =>
      ∀ l, toTEqns? es = some l →
        ∃ l2, toTEqns? es2 = some l2 ∧
          List.Forall₂ (fun p q => IterSubstPv sub p.1 q.1 ∧ IterSubstPv sub p.2 q.2) l l2
  | .app "split-spine" [t, acc, out] =>
      ∀ a, toTList? acc = some a →
        ∃ h all, out = .app "sp" [h, mkTList all] ∧ isNonAppTTerm h ∧
          mkTAppSpine t a = mkTAppSpine h all
  | .app "rebuild" [h, args, out] =>
      ∀ l, toTList? args = some l → out = mkTAppSpine h l
  | .app "split-pfx" [ps, xs, out] =>
      ∀ lp lx, toTList? ps = some lp → toTList? xs = some lx →
        (out = .app "pfx-no" [] ∧ lx.length < lp.length) ∨
        (∃ pre tail, out = .app "pfx-ok" [mkTList pre, mkTList tail] ∧
          pre.length = lp.length ∧ lx = pre ++ tail)
  | .app "same-const" [h1, h2, r] =>
      (r = .app "tt" [] ∧ ∃ m c, h1 = .app "Const" [m, c] ∧ h2 = .app "Const" [m, c]) ∨
      r = .app "ff" []
  | .app "is-non-app-b" [a, r] =>
      (r = .app "tt" [] ∧ isNonAppTTerm a) ∨
      (r = .app "ff" [] ∧ ∃ f u, a = .app "App" [f, u])
  | .app "tm-tag" [t, tag] => tTermTagMatches t tag
  | .app "whnf-clash" [a, b] =>
      ∀ {gs ea eb}, Elab 0 gs a ea → Elab 0 gs b eb →
        (lfTag ea ≠ lfTag eb) ∨
        (∃ s₁ s₂, ea = .srt s₁ ∧ eb = .srt s₂ ∧ s₁ ≠ s₂) ∨
        (∃ c₁ c₂, ea = .con c₁ ∧ eb = .con c₂ ∧ c₁ ≠ c₂) ∨
        (∃ i j, ea = .var i ∧ eb = .var j ∧ i ≠ j)
  | _ => True

def StructM (Γ : List (String × TTerm)) (j : TTerm) : Prop :=
  CtxOnlyFamHeads Γ → StructCore Γ j

private def isStructHead (h : String) : Bool :=
  h ∈ ["var-ty", "eq-hyp", "lookup-pv", "append-list", "zip-eqs", "same-len", "is-synth-term",
       "pvars-bound", "subst-pv", "apply-sub", "asub-fuel", "apply-sub-ctx", "apply-sub-eqs",
       "split-spine", "rebuild", "split-pfx", "same-const", "is-non-app-b",
       "tm-tag", "whnf-clash"]

theorem hoSW_app_of_ne {τ : HOSolution} {d : Nat} {h : String} {args : List TTerm}
    (hn : h ≠ "@apply") :
    hoSW τ d (.app h args) = .app h (args.map (hoSW τ d)) := by
  simp only [hoSW, hoSWAppFrom, hn, ↓reduceIte]
  congr 1
  induction args with
  | nil => rfl
  | cons x xs ih => simp [hoSWList, ih]

private def ruleHasNonStructHead (r : PaperRule) : Bool :=
  r.kind != .infer ||
    match r.concls with
    | [.app h _] => h != "@apply" && !isStructHead h
    | _ => false

private theorem parts234_non_struct :
    (dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4).all ruleHasNonStructHead = true := by
  decide +kernel

private theorem structCore_of_non_struct {Γ : List (String × TTerm)} {h : String} {args : List TTerm}
    (hn : isStructHead h = false) : StructCore Γ (.app h args) := by
  unfold StructCore
  split <;> (try trivial)
  all_goals
    rename_i heq
    have := (TCalcSpec.Term.app.inj heq).1
    subst this
    simp [isStructHead] at hn

private theorem structM_of_non_struct_rule {store Γ r inst}
    (hr : ruleHasNonStructHead r = true)
    (hi : InferInst store dkFamHead r inst) : StructM Γ inst.concl := by
  obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
  unfold ruleHasNonStructHead at hr
  simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hr
  cases c with
  | app h args =>
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hr
      rw [hceq, hoSW_app_of_ne hr.1]; intro _
      exact structCore_of_non_struct hr.2
  | _ => simp at hr

private theorem store_non_struct {env store a} (hs : StoreOk env store) (ha : store a) :
    ∀ Γ, StructM Γ a := by
  intro Γ _
  obtain ⟨p, x, y, rfl, hmem⟩ := hs.only_tables ha
  apply structCore_of_non_struct
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem assump_non_struct {Γ f j} (hm : (f, j) ∈ Γ) : StructM Γ j := by
  intro hwf
  rcases hwf _ hm with ⟨rfl, x, T, rfl⟩ | ⟨rfl, u, eq, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact hm
  · exact hm
  · exact structCore_of_non_struct (by decide)
  · exact structCore_of_non_struct (by decide)

private theorem substPv_elab_step {τ : HOSolution} {x i1 i2 bound : Nat}
    {sig b1 : TTerm} {bs : List (TTerm × TTerm)} {gs : List Nat} {eb1 : LF.Term}
    {ρ : Nat → LF.Term}
    (hsol : solWf (max (max i1 i2) x + 1) bound τ)
    (hi1x : i1 ≠ x) (hi2x : i2 ≠ x)
    (hb1τ : τ (.vLocal i1) = some (.lam b1))
    (hfresh : ∃ L : List Nat, ∀ k, bound ≤ k → k ∉ L →
      SubstPvSpec sig
        (hoSW (updLoc τ x (freshAtom k)) 0 (.app "@apply" [.loc i1, .loc x]))
        (hoSW (updLoc τ x (freshAtom k)) 0 (.app "@apply" [.loc i2, .loc x])))
    (hbs : toTBinds? sig = some bs)
    (heb1 : Elab 1 gs b1 eb1)
    (hhit : ∀ k v, lookupBind bs k = some v → closedAtom k = true → Elab 0 gs v (ρ (encTermNat k)))
    (hmiss : ∀ k, lookupBind bs k = none → closedAtom k = true →
      ρ (encTermNat k) = .var (gs.length + encTermNat k)) :
    ∃ b2, τ (.vLocal i2) = some (.lam b2) ∧
      Elab 1 gs b2 (instAbove (gs.length + 1) (fun m => lift 1 0 (ρ m)) eb1) := by
  obtain ⟨L, hL⟩ := hfresh
  let k := freshAbove bound (gs ++ L)
  have hbk : bound ≤ k := le_freshAbove _ _
  have hk_not : k ∉ gs ++ L := not_mem_freshAbove _ _
  have hkg : k ∉ gs := fun h => hk_not (List.mem_append_left _ h)
  have hkL : k ∉ L := fun h => hk_not (List.mem_append_right _ h)
  have hsp := hL k hbk hkL bs hbs
  rw [hoSW_beta1_updLoc hb1τ hi1x] at hsp
  have hkb1 : k ∉ namesOf b1 := solWf_namesOf_lam hsol (by omega) hb1τ hbk
  have hel_open : Elab 0 (k :: gs) (hoSubst (hoBetaMap 0 [freshAtom k]) b1) eb1 :=
    (elab_open_zero_iff hkg hkb1).mpr heb1
  have hres := hsp.1 (k :: gs) eb1 (fun m => lift 1 0 (ρ m)) hel_open
    (fun j v hlk hjc => (hhit j v hlk hjc).cons_gs hkg)
    (fun j hlk hjc => by
      rw [hmiss j hlk hjc]
      simp [lift, List.length_cons]; omega)
  have ⟨b2, hb2τ⟩ := lam_of_hoSW_apply_ne rfl (fun args heq => elab_ne_apply (heq ▸ hres))
  rw [updLoc_vLocal_ne hi2x] at hb2τ
  rw [hoSW_beta1_updLoc hb2τ hi2x] at hres
  have hkb2 : k ∉ namesOf b2 := solWf_namesOf_lam hsol (by omega) hb2τ hbk
  exact ⟨b2, hb2τ, (elab_open_zero_iff hkg hkb2).mp (by simpa [List.length_cons] using hres)⟩

private theorem substPv_lf_step {τ : HOSolution} {x i1 i2 bound : Nat}
    {sig b1 : TTerm} {bs : List (TTerm × TTerm)} {gs : List Nat} {eb1 : LF.Term}
    {ρ : Nat → LF.Term}
    (hsol : solWf (max (max i1 i2) x + 1) bound τ)
    (hi1x : i1 ≠ x) (hi2x : i2 ≠ x)
    (hb1τ : τ (.vLocal i1) = some (.lam b1))
    (hfresh : ∃ L : List Nat, ∀ k, bound ≤ k → k ∉ L →
      SubstPvSpec sig
        (hoSW (updLoc τ x (freshAtom k)) 0 (.app "@apply" [.loc i1, .loc x]))
        (hoSW (updLoc τ x (freshAtom k)) 0 (.app "@apply" [.loc i2, .loc x])))
    (hbs : toTBinds? sig = some bs)
    (heb1 : toLFTerm? 1 gs b1 = some eb1)
    (hhit : ∀ k v, lookupBind bs k = some v → closedAtom k = true →
      toLFTerm? 0 gs v = some (ρ (encTermNat k)))
    (hmiss : ∀ k, lookupBind bs k = none → closedAtom k = true →
      ρ (encTermNat k) = .var (gs.length + encTermNat k)) :
    ∃ b2, τ (.vLocal i2) = some (.lam b2) ∧
      toLFTerm? 1 gs b2 = some (instAbove (gs.length + 1) (fun m => lift 1 0 (ρ m)) eb1) := by
  obtain ⟨L, hL⟩ := hfresh
  let k := freshAbove bound (gs ++ L)
  have hbk : bound ≤ k := le_freshAbove _ _
  have hk_not : k ∉ gs ++ L := not_mem_freshAbove _ _
  have hkg : k ∉ gs := fun h => hk_not (List.mem_append_left _ h)
  have hkL : k ∉ L := fun h => hk_not (List.mem_append_right _ h)
  have hsp := hL k hbk hkL bs hbs
  rw [hoSW_beta1_updLoc hb1τ hi1x] at hsp
  have hkb1 : k ∉ namesOf b1 := solWf_namesOf_lam hsol (by omega) hb1τ hbk
  have hopen := (toLFTerm?_open_zero_iff hkg hkb1).mpr heb1
  have hres := hsp.2 (k :: gs) eb1 (fun m => lift 1 0 (ρ m)) hopen
    (fun j v hlk hjc => toLFTerm?_cons_gs (hhit j v hlk hjc) hkg)
    (fun j hlk hjc => by
      rw [hmiss j hlk hjc]
      simp [lift, List.length_cons]; omega)
  have ⟨b2, hb2τ⟩ := lam_of_hoSW_apply_ne rfl (fun args heq =>
    elab_ne_apply (elab_of_toLFTerm? (heq ▸ hres)))
  rw [updLoc_vLocal_ne hi2x] at hb2τ
  rw [hoSW_beta1_updLoc hb2τ hi2x] at hres
  have hkb2 : k ∉ namesOf b2 := solWf_namesOf_lam hsol (by omega) hb2τ hbk
  exact ⟨b2, hb2τ, (toLFTerm?_open_zero_iff hkg hkb2).mp (by simpa [List.length_cons] using hres)⟩

private theorem solWf_sub {n m bound τ} (h : solWf n bound τ) (hmn : m ≤ n) : solWf m bound τ :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hmn)

private theorem struct_part5_list {store Γ r prems concl}
    (hr : r ∈ dkRulesPart5.take 17)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ p ∈ prems, PremHoldsCtx StructM Γ p) : StructM Γ concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart5, List.take_succ_cons, List.take_zero, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls
    dsimp only [List.length] at hsol hpi hceq
    rw [hceq]
    intro hctx
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    dsimp only [StructCore]
  -- 1. pv/nil
  · intro bs hbs; cases hbs; exact Or.inl ⟨rfl, rfl⟩
  -- 2. pv/hit
  · intro bs hbs
    simp only [toTBinds?, Option.map_eq_some_iff] at hbs
    obtain ⟨rs, _, rfl⟩ := hbs
    exact Or.inr ⟨_, rfl, by simp [lookupBind, (termEqB_iff _ _).mpr rfl]⟩
  -- 3. pv/skip
  · obtain ⟨hned, hpi1⟩ := inv_prem_neq hpi
    have hne := hoDiffers_neq_loc_loc hsol (by decide) (by decide) (by decide) (by decide) hned
    obtain ⟨ps', rfl, _⟩ := inv_prem_atom hpi1
    have ih := hprems _ List.mem_cons_self hctx
    intro bs hbs
    simp only [toTBinds?, Option.map_eq_some_iff] at hbs
    obtain ⟨rs, hrs, rfl⟩ := hbs
    have hbf : termEqB (hoSW τ 0 (.loc 0)) (hoSW τ 0 (.loc 1)) = false := by
      cases hb : termEqB _ _
      · rfl
      · exact (hne ((termEqB_iff _ _).mp hb)).elim
    simpa [lookupBind, hbf] using ih rs hrs
  -- 4. app-l/nil
  · intro l1 l2 h1 h2; cases h1; exact (mkTList_of_toTList? h2)
  -- 5. app-l/cons
  · obtain ⟨ps', rfl, _⟩ := inv_prem_atom hpi
    have ih := hprems _ List.mem_cons_self hctx
    intro l1 l2 h1 h2
    simp only [toTList?, Option.map_eq_some_iff] at h1
    obtain ⟨r1, hr1, rfl⟩ := h1
    simp only [List.cons_append, mkTList, ih r1 l2 hr1 h2]
  -- 6. zip/nil
  · intro l1 l2 a h1 h2 ha; cases h1; cases h2
    exact ⟨a, ha, rfl, fun _ => by simp⟩
  -- 7. zip/cons
  · obtain ⟨ps', rfl, _⟩ := inv_prem_atom hpi
    have ih := hprems _ List.mem_cons_self hctx
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at ih
    intro l1 l2 a h1 h2 ha
    simp only [toTList?, Option.map_eq_some_iff] at h1 h2
    obtain ⟨r1, hr1, rfl⟩ := h1; obtain ⟨r2, hr2, rfl⟩ := h2
    have hacc : toTEqns? (.app "cons" [.app "eqn" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3)],
        hoSW τ 0 (.loc 4)]) = some ((hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3)) :: a) := by
      simp [toTEqns?, ha]
    obtain ⟨o, ho, hlen, hmem⟩ := ih r1 r2 _ hr1 hr2 hacc
    refine ⟨o, ho, by simp [hlen], fun p => ?_⟩
    rw [hmem]; simp only [List.mem_cons, List.zip_cons_cons]; tauto
  -- 8. sl/nn
  · intro l1 l2 h1 h2; cases h1; cases h2; exact Or.inl ⟨rfl, rfl⟩
  -- 9. sl/cn
  · intro l1 l2 h1 h2
    simp only [toTList?, Option.map_eq_some_iff] at h1; obtain ⟨_, _, rfl⟩ := h1
    cases h2; exact Or.inr ⟨rfl, by simp⟩
  -- 10. sl/nc
  · intro l1 l2 h1 h2
    cases h1
    simp only [toTList?, Option.map_eq_some_iff] at h2; obtain ⟨_, _, rfl⟩ := h2
    exact Or.inr ⟨rfl, by simp⟩
  -- 11. sl/cc
  · obtain ⟨ps', rfl, _⟩ := inv_prem_atom hpi
    have ih := hprems _ List.mem_cons_self hctx
    intro l1 l2 h1 h2
    simp only [toTList?, Option.map_eq_some_iff] at h1 h2
    obtain ⟨r1, hr1, rfl⟩ := h1; obtain ⟨r2, hr2, rfl⟩ := h2
    rcases ih r1 r2 hr1 hr2 with ⟨hr, hl⟩ | ⟨hr, hl⟩
    · exact Or.inl ⟨hr, by simp [hl]⟩
    · exact Or.inr ⟨hr, by simp [hl]⟩
  -- 12..17. ist/*
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private theorem struct_part5_pvb {store Γ r prems concl}
    (hr : r ∈ (dkRulesPart5.drop 17).take 8)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ p ∈ prems, PremHoldsCtx StructM Γ p) : StructM Γ concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart5, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls
    dsimp only [List.length] at hsol hpi hceq
    rw [hceq]
    intro hctx
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    dsimp only [StructCore]
  -- 18. pvb/srt
  · constructor
    · intro gs e _ he _; rcases (elab_of_toLFTerm? he).inv_srt with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    · intro gs e _ he _; rcases he.inv_srt with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  -- 19. pvb/const
  · constructor
    · intro gs e _ he _; obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? he).inv_const; rfl
    · intro gs e _ he _; obtain ⟨_, _, rfl⟩ := he.inv_const; rfl
  -- 20. pvb/fv
  · have hfv : ∀ {gs e}, Elab 0 gs (.app "fv" [hoSW τ 0 (.loc 0)]) e →
        ∃ p, p < gs.length ∧ e = .var p := by
      intro gs e he
      generalize ht : TCalcSpec.Term.app "fv" [hoSW τ 0 (.loc 0)] = t at he
      cases he with
      | fv hp => exact ⟨_, idxOf?_lt hp, by simp⟩
      | bvar _ => cases ht
      | _ => exact absurd (TCalcSpec.Term.app.inj ht).1 (by decide)
    constructor
    · intro gs e _ he _
      obtain ⟨p, hp, rfl⟩ := hfv (elab_of_toLFTerm? he); simp [usesOnly, hp]
    · intro gs e _ he _
      obtain ⟨p, hp, rfl⟩ := hfv he; simp [erase, eusesOnly, hp]
  -- 21. pvb/pvar
  · obtain ⟨ps', rfl, _⟩ := inv_prem_atom hpi
    have hmem : ("G", .app "var-ty" [.app "PVar" [hoSW τ 0 (.loc 0)], hoSW τ 0 (.loc 1)]) ∈ Γ :=
      hprems _ List.mem_cons_self hctx
    constructor
    · intro gs e allowed he hall
      obtain ⟨hkc, rfl⟩ := (elab_of_toLFTerm? he).inv_pvar
      have hin := hall _ _ hmem hkc
      simp only [Nat.zero_add, usesOnly, Bool.or_eq_true, decide_eq_true_eq]
      right; simpa [Nat.add_sub_cancel_left] using hin
    · intro gs e allowed he hall
      obtain ⟨hkc, rfl⟩ := he.inv_pvar
      have hin := hall _ _ hmem hkc
      simp only [Nat.zero_add, erase, eusesOnly, Bool.or_eq_true, decide_eq_true_eq]
      right; simpa [Nat.add_sub_cancel_left] using hin
  -- 22. pvb/app
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have ih1 := hprems _ List.mem_cons_self hctx
    have ih2 := hprems _ (List.mem_cons_of_mem _ List.mem_cons_self) hctx
    constructor
    · intro gs e allowed he hall
      obtain ⟨ef, eu, hf, hu, rfl⟩ := (elab_of_toLFTerm? he).inv_app
      have hnu := toLFTerm?_noULam he
      simp only [noULam, Bool.and_eq_true] at hnu
      simp [usesOnly, ih1.1 allowed (toLFTerm?_of_elab_noULam hf hnu.1) hall,
        ih2.1 allowed (toLFTerm?_of_elab_noULam hu hnu.2) hall]
    · intro gs e allowed he hall
      obtain ⟨ef, eu, hf, hu, rfl⟩ := he.inv_app
      simp [erase, eusesOnly, ih1.2 allowed hf hall, ih2.2 allowed hu hall]
  -- 23. pvb/pi
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    have ih1 := hprems _ List.mem_cons_self hctx
    obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi1 (fun q hq => hprems q (List.mem_cons_of_mem _ hq))
    constructor
    · intro gs e allowed he hall
      have hel := elab_of_toLFTerm? he
      obtain ⟨bb, ea, eb, hbeq, ha, hb, rfl⟩ := hel.inv_pi
      have hnu := toLFTerm?_noULam he
      rw [hbeq] at hnu; simp only [noULam, Bool.and_eq_true] at hnu
      have hτb := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
      let k := freshAbove bound (gs ++ L)
      have hbk : bound ≤ k := le_freshAbove _ _
      have hk : k ∉ gs ++ L := not_mem_freshAbove _ _
      have hkg : k ∉ gs := fun h => hk (List.mem_append_left _ h)
      have hkL : k ∉ L := fun h => hk (List.mem_append_right _ h)
      have ih2 := hL k hbk hkL hctx
      dsimp only [List.map, StructCore] at ih2
      rw [hoSW_beta1_updLoc hτb (by decide)] at ih2
      have hkb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
      have hbo := (toLFTerm?_open_zero_iff hkg hkb).mpr (toLFTerm?_of_elab_noULam hb hnu.2)
      simp only [usesOnly, ih1.1 allowed (toLFTerm?_of_elab_noULam ha hnu.1) hall, Bool.true_and]
      simpa [List.length_cons] using ih2.1 allowed hbo hall
    · intro gs e allowed he hall
      obtain ⟨bb, ea, eb, hbeq, ha, hb, rfl⟩ := he.inv_pi
      have hτb := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
      let k := freshAbove bound (gs ++ L)
      have hbk : bound ≤ k := le_freshAbove _ _
      have hk : k ∉ gs ++ L := not_mem_freshAbove _ _
      have hkg : k ∉ gs := fun h => hk (List.mem_append_left _ h)
      have hkL : k ∉ L := fun h => hk (List.mem_append_right _ h)
      have ih2 := hL k hbk hkL hctx
      dsimp only [List.map, StructCore] at ih2
      rw [hoSW_beta1_updLoc hτb (by decide)] at ih2
      have hkb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
      have hbo := (elab_open_zero_iff hkg hkb).mpr hb
      simp only [erase, eusesOnly, ih1.2 allowed ha hall, Bool.true_and]
      simpa [List.length_cons] using ih2.2 allowed hbo hall
  -- 24. pvb/lam
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    have ih1 := hprems _ List.mem_cons_self hctx
    obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi1 (fun q hq => hprems q (List.mem_cons_of_mem _ hq))
    constructor
    · intro gs e allowed he hall
      have hel := elab_of_toLFTerm? he
      obtain ⟨bb, ea, eb, hbeq, ha, hb, rfl⟩ := hel.inv_lam
      have hnu := toLFTerm?_noULam he
      rw [hbeq] at hnu; simp only [noULam, Bool.and_eq_true] at hnu
      have hτb := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
      let k := freshAbove bound (gs ++ L)
      have hbk : bound ≤ k := le_freshAbove _ _
      have hk : k ∉ gs ++ L := not_mem_freshAbove _ _
      have hkg : k ∉ gs := fun h => hk (List.mem_append_left _ h)
      have hkL : k ∉ L := fun h => hk (List.mem_append_right _ h)
      have ih2 := hL k hbk hkL hctx
      dsimp only [List.map, StructCore] at ih2
      rw [hoSW_beta1_updLoc hτb (by decide)] at ih2
      have hkb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
      have hbo := (toLFTerm?_open_zero_iff hkg hkb).mpr (toLFTerm?_of_elab_noULam hb hnu.2)
      simp only [usesOnly, ih1.1 allowed (toLFTerm?_of_elab_noULam ha hnu.1) hall, Bool.true_and]
      simpa [List.length_cons] using ih2.1 allowed hbo hall
    · intro gs e allowed he hall
      obtain ⟨bb, ea, eb, hbeq, _, hb, rfl⟩ := he.inv_lam
      have hτb := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
      let k := freshAbove bound (gs ++ L)
      have hbk : bound ≤ k := le_freshAbove _ _
      have hk : k ∉ gs ++ L := not_mem_freshAbove _ _
      have hkg : k ∉ gs := fun h => hk (List.mem_append_left _ h)
      have hkL : k ∉ L := fun h => hk (List.mem_append_right _ h)
      have ih2 := hL k hbk hkL hctx
      dsimp only [List.map, StructCore] at ih2
      rw [hoSW_beta1_updLoc hτb (by decide)] at ih2
      have hkb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
      have hbo := (elab_open_zero_iff hkg hkb).mpr hb
      simpa [erase, eusesOnly, List.length_cons] using ih2.2 allowed hbo hall
  -- 25. pvb/ulam
  · obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi hprems
    constructor
    · intro gs e _ he _; simp [toLFTerm?] at he
    · intro gs e allowed he hall
      obtain ⟨bb, ea, eb, hbeq, hb, rfl⟩ := he.inv_ulam
      have hτb := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
      let k := freshAbove bound (gs ++ L)
      have hbk : bound ≤ k := le_freshAbove _ _
      have hk : k ∉ gs ++ L := not_mem_freshAbove _ _
      have hkg : k ∉ gs := fun h => hk (List.mem_append_left _ h)
      have hkL : k ∉ L := fun h => hk (List.mem_append_right _ h)
      have ih2 := hL k hbk hkL hctx
      dsimp only [List.map, StructCore] at ih2
      rw [hoSW_beta1_updLoc hτb (by decide)] at ih2
      have hkb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
      have hbo := (elab_open_zero_iff hkg hkb).mpr hb
      simpa [erase, eusesOnly, List.length_cons] using ih2.2 allowed hbo hall

private theorem struct_part5_spv {store Γ r prems concl}
    (hr : r ∈ (dkRulesPart5.drop 33).take 10)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ p ∈ prems, PremHoldsCtx StructM Γ p) : StructM Γ concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart5, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls
    dsimp only [List.length] at hsol hpi hceq
    rw [hceq]
    intro hctx
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    dsimp only [StructCore]
  -- 34. spv/srt
  · intro bs _; constructor
    · intro gs e _ he _ _; rcases he.inv_srt with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ <;> [exact hs ▸ .srtType; exact hs ▸ .srtKind]
    · intro gs e _ he _ _; rcases (elab_of_toLFTerm? he).inv_srt with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ <;> simp [toLFTerm?, instAbove, hs]
  -- 35. spv/const
  · intro bs _; constructor
    · intro gs e _ he _ _; obtain ⟨hm, hc, rfl⟩ := he.inv_const; exact .const hm hc
    · intro gs e _ he _ _; obtain ⟨hm, hc, rfl⟩ := (elab_of_toLFTerm? he).inv_const
      simp [toLFTerm?, instAbove, hm, hc]
  -- 36. spv/fv
  · intro bs _; constructor
    · intro gs e _ he _ _
      have hhe := he
      generalize ht : TCalcSpec.Term.app "fv" [hoSW τ 0 (.loc 1)] = t at he
      cases he with
      | fv hp =>
          have hlt : _ < gs.length := idxOf?_lt hp
          simp only [instAbove, Nat.zero_add, hlt, ↓reduceIte]
          rw [← ht]; simpa using hhe
      | bvar _ => cases ht
      | _ => exact absurd (TCalcSpec.Term.app.inj ht).1 (by decide)
    · intro gs e _ he _ _
      have hel := elab_of_toLFTerm? he
      generalize ht : TCalcSpec.Term.app "fv" [hoSW τ 0 (.loc 1)] = t at hel
      cases hel with
      | fv hp =>
          have hlt : _ < gs.length := idxOf?_lt hp
          simp only [instAbove, Nat.zero_add, hlt, ↓reduceIte]
          rw [← ht]; simpa using he
      | bvar _ => cases ht
      | _ => exact absurd (TCalcSpec.Term.app.inj ht).1 (by decide)
  -- 37. spv/pv-hit
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have ih := hprems _ List.mem_cons_self hctx
    intro bs hbs
    rcases ih bs hbs with ⟨hbad, _⟩ | ⟨v, hveq, hlk⟩
    · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
    · have hv : v = hoSW τ 0 (.loc 2) := (List.cons.inj (TCalcSpec.Term.app.inj hveq).2).1.symm
      subst hv
      constructor
      · intro gs e ρ he hhit _
        obtain ⟨hkc, rfl⟩ := he.inv_pvar
        have hge : ¬ 0 + gs.length + encTermNat (hoSW τ 0 (.loc 1)) < gs.length := by omega
        simp only [instAbove, hge, ↓reduceIte]
        have hsub : 0 + gs.length + encTermNat (hoSW τ 0 (.loc 1)) - gs.length =
            encTermNat (hoSW τ 0 (.loc 1)) := by omega
        rw [hsub]; exact hhit _ _ hlk hkc
      · intro gs e ρ he hhit _
        obtain ⟨hkc, rfl⟩ := (elab_of_toLFTerm? he).inv_pvar
        have hge : ¬ 0 + gs.length + encTermNat (hoSW τ 0 (.loc 1)) < gs.length := by omega
        simp only [instAbove, hge, ↓reduceIte]
        have hsub : 0 + gs.length + encTermNat (hoSW τ 0 (.loc 1)) - gs.length =
            encTermNat (hoSW τ 0 (.loc 1)) := by omega
        rw [hsub]; exact hhit _ _ hlk hkc
  -- 38. spv/pv-miss
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have ih := hprems _ List.mem_cons_self hctx
    intro bs hbs
    rcases ih bs hbs with ⟨_, hlk⟩ | ⟨_, hbad, _⟩
    · constructor
      · intro gs e ρ he _ hmiss
        obtain ⟨hkc, rfl⟩ := he.inv_pvar
        have hge : ¬ 0 + gs.length + encTermNat (hoSW τ 0 (.loc 1)) < gs.length := by omega
        simp only [instAbove, hge, ↓reduceIte]
        have hsub : 0 + gs.length + encTermNat (hoSW τ 0 (.loc 1)) - gs.length =
            encTermNat (hoSW τ 0 (.loc 1)) := by omega
        rw [hsub, hmiss _ hlk hkc]; simpa using Elab.pvar (d := 0) (gs := gs) hkc
      · intro gs e ρ he _ hmiss
        obtain ⟨hkc, rfl⟩ := (elab_of_toLFTerm? he).inv_pvar
        have hge : ¬ 0 + gs.length + encTermNat (hoSW τ 0 (.loc 1)) < gs.length := by omega
        simp only [instAbove, hge, ↓reduceIte]
        have hsub : 0 + gs.length + encTermNat (hoSW τ 0 (.loc 1)) - gs.length =
            encTermNat (hoSW τ 0 (.loc 1)) := by omega
        rw [hsub, hmiss _ hlk hkc]; simp [toLFTerm?, hkc]
    · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
  -- 39. spv/app
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have ih1 := hprems _ List.mem_cons_self hctx
    have ih2 := hprems _ (List.mem_cons_of_mem _ List.mem_cons_self) hctx
    intro bs hbs; constructor
    · intro gs e ρ he hhit hmiss
      obtain ⟨ef, eu, hf, hu, rfl⟩ := he.inv_app
      exact .app ((ih1 bs hbs).1 gs ef ρ hf hhit hmiss) ((ih2 bs hbs).1 gs eu ρ hu hhit hmiss)
    · intro gs e ρ he hhit hmiss
      obtain ⟨ef, eu, hf, hu, rfl⟩ := (elab_of_toLFTerm? he).inv_app
      have hnu := toLFTerm?_noULam he
      simp only [noULam, Bool.and_eq_true] at hnu
      simp [toLFTerm?, instAbove,
        (ih1 bs hbs).2 gs ef ρ (toLFTerm?_of_elab_noULam hf hnu.1) hhit hmiss,
        (ih2 bs hbs).2 gs eu ρ (toLFTerm?_of_elab_noULam hu hnu.2) hhit hmiss]
  -- 40. spv/pi
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    have ih1 := hprems _ List.mem_cons_self hctx
    obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi1 (fun q hq => hprems q (List.mem_cons_of_mem _ hq))
    have hfr : ∃ L' : List Nat, ∀ k, bound ≤ k → k ∉ L' →
        SubstPvSpec (hoSW τ 0 (.loc 0))
          (hoSW (updLoc τ 3 (freshAtom k)) 0 (.app "@apply" [.loc 4, .loc 3]))
          (hoSW (updLoc τ 3 (freshAtom k)) 0 (.app "@apply" [.loc 5, .loc 3])) :=
      ⟨L, fun k hbk hkL => by
        have h := hL k hbk hkL hctx
        dsimp only [List.map, StructCore] at h
        rwa [hoSW_updLoc_ne (by decide)] at h⟩
    intro bs hbs; constructor
    · intro gs e ρ he hhit hmiss
      obtain ⟨b1, ea, eb, hbeq, ha, hb, rfl⟩ := he.inv_pi
      have hτ1 := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
      obtain ⟨b2, hτ2, hb2⟩ := substPv_elab_step (solWf_sub hsol (by decide))
        (by decide) (by decide) hτ1 hfr hbs hb hhit hmiss
      rw [hoSW_eta_lam hτ2]
      exact .pi ((ih1 bs hbs).1 gs ea ρ ha hhit hmiss) hb2
    · intro gs e ρ he hhit hmiss
      have hel := elab_of_toLFTerm? he
      obtain ⟨b1, ea, eb, hbeq, ha, hb, rfl⟩ := hel.inv_pi
      have hnu := toLFTerm?_noULam he
      rw [hbeq] at hnu; simp only [noULam, Bool.and_eq_true] at hnu
      have hτ1 := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
      obtain ⟨b2, hτ2, hb2⟩ := substPv_lf_step (solWf_sub hsol (by decide))
        (by decide) (by decide) hτ1 hfr hbs (toLFTerm?_of_elab_noULam hb hnu.2) hhit hmiss
      rw [hoSW_eta_lam hτ2]
      simp [toLFTerm?, instAbove,
        (ih1 bs hbs).2 gs ea ρ (toLFTerm?_of_elab_noULam ha hnu.1) hhit hmiss, hb2]
  -- 41. spv/lam
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    have ih1 := hprems _ List.mem_cons_self hctx
    obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi1 (fun q hq => hprems q (List.mem_cons_of_mem _ hq))
    have hfr : ∃ L' : List Nat, ∀ k, bound ≤ k → k ∉ L' →
        SubstPvSpec (hoSW τ 0 (.loc 0))
          (hoSW (updLoc τ 3 (freshAtom k)) 0 (.app "@apply" [.loc 4, .loc 3]))
          (hoSW (updLoc τ 3 (freshAtom k)) 0 (.app "@apply" [.loc 5, .loc 3])) :=
      ⟨L, fun k hbk hkL => by
        have h := hL k hbk hkL hctx
        dsimp only [List.map, StructCore] at h
        rwa [hoSW_updLoc_ne (by decide)] at h⟩
    intro bs hbs; constructor
    · intro gs e ρ he hhit hmiss
      obtain ⟨b1, ea, eb, hbeq, ha, hb, rfl⟩ := he.inv_lam
      have hτ1 := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
      obtain ⟨b2, hτ2, hb2⟩ := substPv_elab_step (solWf_sub hsol (by decide))
        (by decide) (by decide) hτ1 hfr hbs hb hhit hmiss
      rw [hoSW_eta_lam hτ2]
      exact .lam ((ih1 bs hbs).1 gs ea ρ ha hhit hmiss) hb2
    · intro gs e ρ he hhit hmiss
      have hel := elab_of_toLFTerm? he
      obtain ⟨b1, ea, eb, hbeq, ha, hb, rfl⟩ := hel.inv_lam
      have hnu := toLFTerm?_noULam he
      rw [hbeq] at hnu; simp only [noULam, Bool.and_eq_true] at hnu
      have hτ1 := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
      obtain ⟨b2, hτ2, hb2⟩ := substPv_lf_step (solWf_sub hsol (by decide))
        (by decide) (by decide) hτ1 hfr hbs (toLFTerm?_of_elab_noULam hb hnu.2) hhit hmiss
      rw [hoSW_eta_lam hτ2]
      simp [toLFTerm?, instAbove,
        (ih1 bs hbs).2 gs ea ρ (toLFTerm?_of_elab_noULam ha hnu.1) hhit hmiss, hb2]
  -- 42. spv/ulam
  · obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi hprems
    have hfr : ∃ L' : List Nat, ∀ k, bound ≤ k → k ∉ L' →
        SubstPvSpec (hoSW τ 0 (.loc 1))
          (hoSW (updLoc τ 0 (freshAtom k)) 0 (.app "@apply" [.loc 2, .loc 0]))
          (hoSW (updLoc τ 0 (freshAtom k)) 0 (.app "@apply" [.loc 3, .loc 0])) :=
      ⟨L, fun k hbk hkL => by
        have h := hL k hbk hkL hctx
        dsimp only [List.map, StructCore] at h
        rwa [hoSW_updLoc_ne (by decide)] at h⟩
    intro bs hbs; constructor
    · intro gs e ρ he hhit hmiss
      obtain ⟨b1, ea, eb, hbeq, hb, rfl⟩ := he.inv_ulam
      have hτ1 := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
      obtain ⟨b2, hτ2, hb2⟩ := substPv_elab_step (solWf_sub hsol (by decide))
        (by decide) (by decide) hτ1 hfr hbs hb hhit hmiss
      rw [hoSW_eta_lam hτ2]
      exact .ulam hb2
    · intro gs e _ he _ _; simp [toLFTerm?] at he
  -- 43. spv/plam (unreachable in `Elab`/`toLFTerm?`)
  · intro bs _; constructor
    · intro gs e _ he _ _
      generalize ht : TCalcSpec.Term.app "PatLam" _ = t at he
      cases he with
      | bvar _ => cases ht
      | _ => exact absurd (TCalcSpec.Term.app.inj ht).1 (by decide)
    · intro gs e _ he _ _; simp [toLFTerm?] at he

private theorem struct_part5_asub {store Γ r prems concl}
    (hr : r ∈ (dkRulesPart5.drop 43).take 8)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ p ∈ prems, PremHoldsCtx StructM Γ p) : StructM Γ concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart5, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls
    dsimp only [List.length] at hsol hpi hceq
    rw [hceq]
    intro hctx
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    dsimp only [StructCore]
  -- 44. asub/nil
  · exact .refl _
  -- 45. asub/go
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    exact hprems _ List.mem_cons_self hctx
  -- 46. asub/same
  · exact .refl _
  -- 47. asub/step
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨_, hpi2⟩ := inv_prem_neq hpi1
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi2
    exact .step (hprems _ List.mem_cons_self hctx)
      (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self) hctx)
  -- 48. asc/nil
  · intro bs hbs; cases hbs; exact ⟨[], rfl, .nil⟩
  -- 49. asc/cons
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have ih1 := hprems _ List.mem_cons_self hctx
    have ih2 := hprems _ (List.mem_cons_of_mem _ List.mem_cons_self) hctx
    intro bs hbs
    simp only [toTBinds?, Option.map_eq_some_iff] at hbs
    obtain ⟨rs, hrs, rfl⟩ := hbs
    obtain ⟨rs2, hrs2, hfa⟩ := ih2 rs hrs
    refine ⟨(hoSW τ 0 (.loc 5), hoSW τ 0 (.loc 2)) :: rs2, ?_, .cons ⟨rfl, ih1⟩ hfa⟩
    simp [toTBinds?, hrs2]
  -- 50. ase/nil
  · intro l hl; cases hl; exact ⟨[], rfl, .nil⟩
  -- 51. ase/cons
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have ih1 := hprems _ List.mem_cons_self hctx
    have ih2 := hprems _ (List.mem_cons_of_mem _ List.mem_cons_self) hctx
    have ih3 := hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hctx
    intro l hl
    simp only [toTEqns?, Option.map_eq_some_iff] at hl
    obtain ⟨rs, hrs, rfl⟩ := hl
    obtain ⟨rs2, hrs2, hfa⟩ := ih3 rs hrs
    refine ⟨(hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 4)) :: rs2, ?_, .cons ⟨ih1, ih2⟩ hfa⟩
    simp [toTEqns?, hrs2]

private theorem struct_part6a {store Γ r prems concl}
    (hr : r ∈ dkRulesPart6a.take 15)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ p ∈ prems, PremHoldsCtx StructM Γ p) : StructM Γ concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart6a, List.take_succ_cons, List.take_zero, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls
    dsimp only [List.length] at hsol hpi hceq
    rw [hceq]
    intro hctx
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    dsimp only [StructCore]
  -- sp/app
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have ih := hprems _ List.mem_cons_self hctx
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at ih
    intro a ha
    exact ih (hoSW τ 0 (.loc 1) :: a) (by simp [toTList?, ha])
  -- sp/srt .. sp/fv (8 rules)
  · intro a ha; exact ⟨_, a, by rw [mkTList_of_toTList? ha], by trivial, rfl⟩
  · intro a ha; exact ⟨_, a, by rw [mkTList_of_toTList? ha], by trivial, rfl⟩
  · intro a ha; exact ⟨_, a, by rw [mkTList_of_toTList? ha], by trivial, rfl⟩
  · intro a ha; exact ⟨_, a, by rw [mkTList_of_toTList? ha], by trivial, rfl⟩
  · intro a ha; exact ⟨_, a, by rw [mkTList_of_toTList? ha], by trivial, rfl⟩
  · intro a ha; exact ⟨_, a, by rw [mkTList_of_toTList? ha], by trivial, rfl⟩
  · intro a ha; exact ⟨_, a, by rw [mkTList_of_toTList? ha], by trivial, rfl⟩
  · intro a ha; exact ⟨_, a, by rw [mkTList_of_toTList? ha], by trivial, rfl⟩
  -- rb/nil
  · intro l hl; cases hl; rfl
  -- rb/cons
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have ih := hprems _ List.mem_cons_self hctx
    intro l hl
    simp only [toTList?, Option.map_eq_some_iff] at hl
    obtain ⟨rs, hrs, rfl⟩ := hl
    exact ih rs hrs
  -- pfx/nil
  · intro lp lx hp hx; cases hp
    exact Or.inr ⟨[], lx, by rw [mkTList_of_toTList? hx]; rfl, rfl, rfl⟩
  -- pfx/short
  · intro lp lx hp hx
    simp only [toTList?, Option.map_eq_some_iff] at hp; obtain ⟨_, _, rfl⟩ := hp
    cases hx; exact Or.inl ⟨rfl, by simp⟩
  -- pfx/ok
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have ih := hprems _ List.mem_cons_self hctx
    intro lp lx hp hx
    simp only [toTList?, Option.map_eq_some_iff] at hp hx
    obtain ⟨rp, hrp, rfl⟩ := hp; obtain ⟨rx, hrx, rfl⟩ := hx
    rcases ih rp rx hrp hrx with ⟨hbad, _⟩ | ⟨pre, tail, hok, hlen, heq⟩
    · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
    · have ha := (TCalcSpec.Term.app.inj hok).2
      have hpre := (List.cons.inj ha).1
      have htail := (List.cons.inj (List.cons.inj ha).2).1
      refine Or.inr ⟨hoSW τ 0 (.loc 5) :: pre, tail, ?_, by simp [hlen], by simp [heq]⟩
      simp [mkTList, hpre, htail]
  -- pfx/no
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have ih := hprems _ List.mem_cons_self hctx
    intro lp lx hp hx
    simp only [toTList?, Option.map_eq_some_iff] at hp hx
    obtain ⟨rp, hrp, rfl⟩ := hp; obtain ⟨rx, hrx, rfl⟩ := hx
    rcases ih rp rx hrp hrx with ⟨_, hlt⟩ | ⟨_, _, hbad, _, _⟩
    · exact Or.inl ⟨rfl, by simp; omega⟩
    · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)

private theorem struct_part6b_sc {store Γ r prems concl}
    (hr : r ∈ (dkRulesPart6b.drop 14).take 18)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩) : StructM Γ concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart6b, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls; dsimp only [List.length] at hsol hpi hceq; rw [hceq]; intro hctx
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    dsimp only [StructCore]
  -- sc/const
  · exact Or.inl ⟨rfl, _, _, rfl, rfl⟩
  -- sc/diff .. sc/plam (8 rules)
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  -- ina/srt .. ina/plam (8 rules)
  · exact Or.inl ⟨rfl, trivial⟩
  · exact Or.inl ⟨rfl, trivial⟩
  · exact Or.inl ⟨rfl, trivial⟩
  · exact Or.inl ⟨rfl, trivial⟩
  · exact Or.inl ⟨rfl, trivial⟩
  · exact Or.inl ⟨rfl, trivial⟩
  · exact Or.inl ⟨rfl, trivial⟩
  · exact Or.inl ⟨rfl, trivial⟩
  -- ina/app
  · exact Or.inr ⟨rfl, _, _, rfl⟩

private theorem struct_part6b_wc {store Γ r prems concl}
    (hr : r ∈ (dkRulesPart6b.drop 42).take 14)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ p ∈ prems, PremHoldsCtx StructM Γ p) : StructM Γ concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart6b, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls; dsimp only [List.length] at hsol hpi hceq; rw [hceq]; intro hctx
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    dsimp only [StructCore]
  -- wc/tag
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨hned, _⟩ := inv_prem_neq hpi2
    have hne := hoDiffers_neq_loc_loc hsol (by decide) (by decide) (by decide) (by decide) hned
    have ih1 : tTermTagMatches (hoSW τ 0 (.loc 0)) (hoSW τ 0 (.loc 1)) :=
      hprems _ List.mem_cons_self hctx
    have ih2 : tTermTagMatches (hoSW τ 0 (.loc 2)) (hoSW τ 0 (.loc 3)) :=
      hprems _ (List.mem_cons_of_mem _ List.mem_cons_self) hctx
    intro gs ea eb ha hb
    rcases ih1 ha with ⟨h1, l1⟩ | ⟨h1, l1⟩ | ⟨h1, l1⟩ | ⟨h1, l1⟩ | ⟨h1, l1⟩ | ⟨h1, i, rfl, hi⟩ | ⟨h1, i, rfl, hi⟩ <;>
    rcases ih2 hb with ⟨h2, l2⟩ | ⟨h2, l2⟩ | ⟨h2, l2⟩ | ⟨h2, l2⟩ | ⟨h2, l2⟩ | ⟨h2, j, rfl, hj⟩ | ⟨h2, j, rfl, hj⟩
    all_goals
      first
      | exact (hne (h1.trans h2.symm)).elim
      | exact Or.inl (by simp [lfTag] at *; omega)
      | exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl, by omega⟩))
  -- wc/srt
  · obtain ⟨hned, _⟩ := inv_prem_neq hpi
    have hne := hoDiffers_neq_loc_loc hsol (by decide) (by decide) (by decide) (by decide) hned
    intro gs ea eb ha hb
    rcases ha.inv_srt with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
    rcases hb.inv_srt with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
    · exact (hne (h1.trans h2.symm)).elim
    · exact Or.inr (Or.inl ⟨.type, .kind, rfl, rfl, by decide⟩)
    · exact Or.inr (Or.inl ⟨.kind, .type, rfl, rfl, by decide⟩)
    · exact (hne (h1.trans h2.symm)).elim
  -- wc/const
  · obtain ⟨hned, _⟩ := inv_prem_neq hpi
    have hne := dk_neq_app2_app2 hsol (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hned
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map] at hne
    intro gs ea eb ha hb
    obtain ⟨_, _, rfl⟩ := ha.inv_const
    obtain ⟨_, _, rfl⟩ := hb.inv_const
    refine Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, fun heq => ?_⟩))
    obtain ⟨hm, hc⟩ := encConst_inj heq
    exact hne (by rw [hm, hc])
  -- wc/fv
  · obtain ⟨hned, _⟩ := inv_prem_neq hpi
    have hne := hoDiffers_neq_loc_loc hsol (by decide) (by decide) (by decide) (by decide) hned
    intro gs ea eb ha hb
    have hfv : ∀ {x e}, Elab 0 gs (.app "fv" [x]) e →
        ∃ k p, x = .app "lv" [.name k] ∧ idxOf? k gs = some p ∧ e = .var p := by
      intro x e he
      generalize ht : TCalcSpec.Term.app "fv" [x] = t at he
      cases he with
      | @fv _ _ k p hp =>
          exact ⟨k, p, (List.cons.inj (TCalcSpec.Term.app.inj ht).2).1, hp, by simp⟩
      | bvar _ => cases ht
      | _ => exact absurd (TCalcSpec.Term.app.inj ht).1 (by decide)
    obtain ⟨k1, p1, hx1, hp1, rfl⟩ := hfv ha
    obtain ⟨k2, p2, hx2, hp2, rfl⟩ := hfv hb
    refine Or.inr (Or.inr (Or.inr ⟨p1, p2, rfl, rfl, fun heq => ?_⟩))
    subst heq
    have hk : k1 = k2 := Option.some.inj ((idxOf?_getElem? hp1).symm.trans (idxOf?_getElem? hp2))
    exact hne (by rw [hx1, hx2, hk])
  -- wc/pvar
  · obtain ⟨hned, _⟩ := inv_prem_neq hpi
    have hne := hoDiffers_neq_loc_loc hsol (by decide) (by decide) (by decide) (by decide) hned
    intro gs ea eb ha hb
    obtain ⟨_, rfl⟩ := ha.inv_pvar
    obtain ⟨_, rfl⟩ := hb.inv_pvar
    refine Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl, fun heq => ?_⟩))
    have : encTermNat (hoSW τ 0 (.loc 0)) = encTermNat (hoSW τ 0 (.loc 1)) := by omega
    exact hne (encTermNat_inj this)
  -- tag/srt
  · intro gs e he; rcases he.inv_srt with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Or.inl ⟨rfl, rfl⟩
  -- tag/const
  · intro gs e he; obtain ⟨_, _, rfl⟩ := he.inv_const; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  -- tag/pi
  · intro gs e he; obtain ⟨_, _, _, _, _, _, rfl⟩ := he.inv_pi
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  -- tag/lam
  · intro gs e he; obtain ⟨_, _, _, _, _, _, rfl⟩ := he.inv_lam
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  -- tag/ulam
  · intro gs e he; obtain ⟨_, _, _, _, _, rfl⟩ := he.inv_ulam
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  -- tag/app
  · intro gs e he; obtain ⟨_, _, _, _, rfl⟩ := he.inv_app
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  -- tag/fv
  · intro gs e he
    generalize ht : TCalcSpec.Term.app "fv" _ = t at he
    cases he with
    | fv hp => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, _, by simp, idxOf?_lt hp⟩)))))
    | bvar _ => cases ht
    | _ => exact absurd (TCalcSpec.Term.app.inj ht).1 (by decide)
  -- tag/pvar
  · intro gs e he; obtain ⟨_, rfl⟩ := he.inv_pvar
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, _, rfl, by omega⟩)))))
  -- tag/plam
  · intro gs e he
    generalize ht : TCalcSpec.Term.app "PatLam" _ = t at he
    cases he with
    | bvar _ => cases ht
    | _ => exact absurd (TCalcSpec.Term.app.inj ht).1 (by decide)

private theorem part5_non_struct_gaps :
    ((dkRulesPart5.drop 25).take 8).all ruleHasNonStructHead = true ∧
    (dkRulesPart5.drop 51).all ruleHasNonStructHead = true := by
  decide +kernel

private theorem part6a_non_struct_drop :
    (dkRulesPart6a.drop 15).all ruleHasNonStructHead = true := by
  decide +kernel

private theorem part6b_non_struct_gaps :
    (dkRulesPart6b.take 14).all ruleHasNonStructHead = true ∧
    ((dkRulesPart6b.drop 32).take 10).all ruleHasNonStructHead = true ∧
    (dkRulesPart6b.drop 56).all ruleHasNonStructHead = true := by
  decide +kernel

/-- Standalone soundness of all structural helper predicates in `DeduktiKernel.tcalc`
    under the full unmodified `DeduktiTheory store`. -/
theorem struct_sound {env : DeduktiEnv} {store : TTerm → Prop} (hS : StoreOk env store)
    {Γ : List (String × TTerm)} (hΓ : CtxOnlyFamHeads Γ) {j : TTerm}
    (hd : SDerivable (DeduktiTheory store) Γ j) : StructCore Γ j := by
  refine sderivable_sound_ctx (M := StructM) (fun _ _ _ hm => assump_non_struct hm)
    (fun Γ inst hrule hprems => ?_) hd hΓ
  cases inst with
  | mk prems concl =>
    cases hrule with
    | storeFact hs => exact store_non_struct hS hs Γ
    | inferRule hr hi =>
        rename_i r
        by_cases hns : ruleHasNonStructHead r = true
        · exact structM_of_non_struct_rule hns hi
        · simp only [dkRules, List.mem_append] at hr
          rcases hr with ((((h2 | h3) | h4) | h5) | h6a) | h6b
          · exact (hns (List.all_eq_true.mp parts234_non_struct _
              (List.mem_append_left _ (List.mem_append_left _ h2)))).elim
          · exact (hns (List.all_eq_true.mp parts234_non_struct _
              (List.mem_append_left _ (List.mem_append_right _ h3)))).elim
          · exact (hns (List.all_eq_true.mp parts234_non_struct _
              (List.mem_append_right _ h4))).elim
          · obtain ⟨idx, hidx, hridx⟩ := List.mem_iff_getElem.mp h5
            by_cases h1 : idx < 17
            · exact struct_part5_list (hridx ▸ List.mem_iff_getElem.mpr
                ⟨idx, by simp; omega, by simp [List.getElem_take]⟩) hi hprems
            · by_cases h2 : idx < 25
              · exact struct_part5_pvb (hridx ▸ List.mem_iff_getElem.mpr
                  ⟨idx - 17, by simp; omega, by simp [List.getElem_take, List.getElem_drop]; congr 1; omega⟩) hi hprems
              · by_cases h3 : idx < 33
                · exact (hns (List.all_eq_true.mp part5_non_struct_gaps.1 _
                    (hridx ▸ List.mem_iff_getElem.mpr
                      ⟨idx - 25, by simp; omega, by simp [List.getElem_take, List.getElem_drop]; congr 1; omega⟩))).elim
                · by_cases h4 : idx < 43
                  · exact struct_part5_spv (hridx ▸ List.mem_iff_getElem.mpr
                      ⟨idx - 33, by simp; omega, by simp [List.getElem_take, List.getElem_drop]; congr 1; omega⟩) hi hprems
                  · by_cases h5' : idx < 51
                    · exact struct_part5_asub (hridx ▸ List.mem_iff_getElem.mpr
                        ⟨idx - 43, by simp; omega, by simp [List.getElem_take, List.getElem_drop]; congr 1; omega⟩) hi hprems
                    · exact (hns (List.all_eq_true.mp part5_non_struct_gaps.2 _
                        (hridx ▸ List.mem_iff_getElem.mpr
                          ⟨idx - 51, by simp; omega, by simp [List.getElem_drop]; congr 1; omega⟩))).elim
          · rcases List.mem_append.mp ((List.take_append_drop 15 dkRulesPart6a).symm ▸ h6a) with ht | hd
            · exact struct_part6a ht hi hprems
            · exact (hns (List.all_eq_true.mp part6a_non_struct_drop _ hd)).elim
          · obtain ⟨idx, hidx, hridx⟩ := List.mem_iff_getElem.mp h6b
            by_cases hlt1 : idx < 14
            · exact (hns (List.all_eq_true.mp part6b_non_struct_gaps.1 _
                (hridx ▸ List.mem_iff_getElem.mpr
                  ⟨idx, by simp; omega, by simp [List.getElem_take]⟩))).elim
            · by_cases hlt2 : idx < 32
              · exact struct_part6b_sc (hridx ▸ List.mem_iff_getElem.mpr
                  ⟨idx - 14, by simp; omega, by simp [List.getElem_take, List.getElem_drop]; congr 1; omega⟩) hi
              · by_cases hlt3 : idx < 42
                · exact (hns (List.all_eq_true.mp part6b_non_struct_gaps.2.1 _
                    (hridx ▸ List.mem_iff_getElem.mpr
                      ⟨idx - 32, by simp; omega, by simp [List.getElem_take, List.getElem_drop]; congr 1; omega⟩))).elim
                · by_cases hlt4 : idx < 56
                  · exact struct_part6b_wc (hridx ▸ List.mem_iff_getElem.mpr
                      ⟨idx - 42, by simp; omega, by simp [List.getElem_take, List.getElem_drop]; congr 1; omega⟩) hi hprems
                  · exact (hns (List.all_eq_true.mp part6b_non_struct_gaps.2.2 _
                      (hridx ▸ List.mem_iff_getElem.mpr
                        ⟨idx - 56, by simp; omega, by simp [List.getElem_drop]; congr 1; omega⟩))).elim

private def isStoreOrFamHead (h : String) : Bool :=
  h ∈ ["profile", "loaded-mod", "sym-ty", "sym-kind", "sym-vis",
       "sym-def", "sym-rules", "checked-group",
       "var-ty", "eq-hyp", "has-e", "cur-mod"]

private theorem no_infer_store_or_fam :
    dkRules.all (fun r => r.kind != .infer ||
      match r.concls with
      | [.app h _] => h != "@apply" && !isStoreOrFamHead h
      | _ => false) = true := by
  decide +kernel

/-- Every derivable store-table atom actually resides in `store` (zero `infer` rules conclude
    any store-table head, and `Γ` only holds family heads). -/
theorem derivable_store_head {store : TTerm → Prop} {Γ : List (String × TTerm)}
    (hΓ : CtxOnlyFamHeads Γ) {p : String} {args : List TTerm}
    (hp : p ∈ ["profile", "loaded-mod", "sym-ty", "sym-kind", "sym-vis",
               "sym-def", "sym-rules", "checked-group"])
    (hd : SDerivable (DeduktiTheory store) Γ (.app p args)) : store (.app p args) := by
  generalize hj : TCalcSpec.Term.app p args = j at hd
  cases hd with
  | assumption hm =>
      subst hj
      have hnot : p ∉ ["var-ty", "eq-hyp", "has-e", "cur-mod"] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hΓ.not_mem_other hnot hm).elim
  | rule hr _ =>
      cases hr with
      | storeFact hs => subst hj; exact hs
      | inferRule hrm hi =>
          obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
          rw [← hj] at hceq
          have hall := List.all_eq_true.mp no_infer_store_or_fam _ hrm
          simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall
          cases c with
          | app ch cargs =>
              simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hall
              rw [hoSW_app_of_ne hall.1] at hceq
              have hpeq := (TCalcSpec.Term.app.inj hceq).1
              subst hpeq
              have ht : isStoreOrFamHead p = true := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
              rw [ht] at hall; cases hall.2
          | _ => simp at hall

/-- Every derivable family atom (`var-ty`, `eq-hyp`, `has-e`, `cur-mod`) actually resides in `Γ`. -/
theorem derivable_fam_head {env : DeduktiEnv} {store : TTerm → Prop} (hS : StoreOk env store)
    {Γ : List (String × TTerm)} {p : String} {args : List TTerm}
    (hp : p ∈ ["var-ty", "eq-hyp", "has-e", "cur-mod"])
    (hd : SDerivable (DeduktiTheory store) Γ (.app p args)) :
    ∃ f, (f, .app p args) ∈ Γ := by
  generalize hj : TCalcSpec.Term.app p args = j at hd
  cases hd with
  | assumption hm => subst hj; exact ⟨_, hm⟩
  | rule hr _ =>
      cases hr with
      | storeFact hs =>
          subst hj
          have hnot : p ∉ ["profile", "loaded-mod", "sym-ty", "sym-kind", "sym-vis",
                           "sym-def", "sym-rules", "checked-group", "last-out"] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> decide
          exact (hS.not_mem_other hnot hs).elim
      | inferRule hrm hi =>
          obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
          rw [← hj] at hceq
          have hall := List.all_eq_true.mp no_infer_store_or_fam _ hrm
          simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall
          cases c with
          | app ch cargs =>
              simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hall
              rw [hoSW_app_of_ne hall.1] at hceq
              have hpeq := (TCalcSpec.Term.app.inj hceq).1
              subst hpeq
              have ht : isStoreOrFamHead p = true := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl | rfl <;> rfl
              rw [ht] at hall; cases hall.2
          | _ => simp at hall

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelStruct

