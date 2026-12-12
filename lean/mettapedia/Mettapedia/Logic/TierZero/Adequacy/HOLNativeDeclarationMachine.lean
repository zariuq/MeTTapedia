module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeWorld
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservation
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeReachable
public import Mettapedia.Languages.HOLLight.ProofExecution

/-! # Conservative declaration construction on graph addresses

A constant definition produces a single equality. A type definition checks
a closed existence witness and constructs both representation laws. Each
result carries the graph writes and signature extension used for its issue. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarations

open Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.Languages.OpenTheory.SignatureFormation
open Mettapedia.Languages.HOLLight.DefinitionAdapters
open HOLNativeTermGraph HOLNativeSignature HOLNativeInference HOLNativePreservation
open HOLNativeHosted (licensedSince licensedGraph segment_iff new_constant_licensed)

/-! ### Declaration table and events -/

/-- Native declaration table pairing the numeric `Registry` with namespace freshness
arrays. Existing operator and constant IDs never move when declarations are appended. -/
structure DeclTable where
  registry : Registry
  typeNames : Array Name
  constNames : Array Name

def DeclTable.aligned (dt : DeclTable) : Bool :=
  dt.typeNames.size == dt.registry.arities.size &&
    dt.constNames.size == dt.registry.schemes.size

def DeclTable.typeNameFresh (dt : DeclTable) (name : Name) : Bool :=
  !dt.typeNames.contains name

def DeclTable.constNameFresh (dt : DeclTable) (name : Name) : Bool :=
  !dt.constNames.contains name

def DeclTable.addConstant (dt : DeclTable) (name : Name) (schemaTy : Id) : DeclTable :=
  { registry := { dt.registry with schemes := dt.registry.schemes.push schemaTy }
    typeNames := dt.typeNames
    constNames := dt.constNames.push name }

def DeclTable.addType (dt : DeclTable) (typeName absName repName : Name)
    (arity : Nat) (absTy repTy : Id) : DeclTable :=
  { registry :=
      { arities := dt.registry.arities.push arity
        schemes := (dt.registry.schemes.push absTy).push repTy }
    typeNames := dt.typeNames.push typeName
    constNames := (dt.constNames.push absName).push repName }

/-- Real definition publication provenance, kept strictly separate from `Primitive.axiom`.
`typeDef` publishes two distinct consecutive theorem slots (`absRep` and `repAbs`). -/
inductive DeclEvent where
  | constantDef (name : Name) (bodyNamed constId eqId : Id) (origin : Origin)
  | typeDef (typeName absName repName : Name) (typeParams : List Name)
      (predNamed witnessSlot opId absId repId eq1Id eq2Id : Id) (origin : Origin)
  deriving DecidableEq, Repr

theorem typeLicensed_mono_arities {reg : Registry} {k : TyKey} (a : Nat)
    (ok : typeLicensed reg k = true) :
    typeLicensed { reg with arities := reg.arities.push a } k = true := by
  cases k with
  | var _ => rfl
  | op sym args =>
    simp only [typeLicensed, beq_iff_eq] at ok ⊢
    have lt := (Array.getElem?_eq_some_iff.mp ok).1
    simpa [Array.getElem?_push_lt lt, Array.getElem?_eq_getElem lt] using ok

theorem termLicensed_mono_schemes {reg : Registry} {g : Graph} {row : TermNode} (s : Id)
    (ok : termLicensed reg g row = true) :
    termLicensed { reg with schemes := reg.schemes.push s } g row = true := by
  cases h : row.key with
  | const sym actual =>
    simp only [termLicensed, h, Option.any_eq_true] at ok ⊢
    obtain ⟨schema, found, matched⟩ := ok
    have lt := (Array.getElem?_eq_some_iff.mp found).1
    exact ⟨schema, by simpa [Array.getElem?_push_lt lt, Array.getElem?_eq_getElem lt] using found, matched⟩
  | _ => simp [termLicensed, h]

theorem termLicensed_mono_arities {reg : Registry} {g : Graph} {row : TermNode} (a : Nat)
    (ok : termLicensed reg g row = true) :
    termLicensed { reg with arities := reg.arities.push a } g row = true := by
  cases h : row.key <;> simp [termLicensed, h] at ok ⊢; exact ok

theorem typeLicensed_mono_schemes {reg : Registry} {k : TyKey} (s : Id)
    (ok : typeLicensed reg k = true) :
    typeLicensed { reg with schemes := reg.schemes.push s } k = true := by
  cases k <;> simp [typeLicensed] at ok ⊢; exact ok

/-! ### Checks on the nodes reachable from a declaration -/

def termChildIds (g : Graph) (i : Id) : List Id :=
  match g.terms[i]? with
  | some n => HOLNativeInference.children n.key
  | none => []

def typeChildIds (g : Graph) (i : Id) : List Id :=
  match g.types[i]? with
  | some (.op _ args) => args
  | _ => []

def directTypeRoots (key : TermKey) : List Id :=
  match key with
  | .const _ ty => [ty]
  | .free _ ty => [ty]
  | .bound _ _ => []
  | .app _ _ => []
  | .lam dom _ => [dom]

/-- Pure DAG check that no reachable term node under `root` is a free variable. -/
def termHasNoFreeVars (g : Graph) (root : Id) : Bool :=
  match HOLNativeReachable.compute g.terms.size (termChildIds g) [root] with
  | none => false
  | some live =>
    (List.range g.terms.size).all fun i =>
      if live[i]?.getD false then
        match g.terms[i]? with
        | some ⟨.free _ _, _, _⟩ => false
        | some _ => true
        | none => false
      else true

theorem termHasNoFreeVars_sound {τ : Id → Ty} {κ : Id → Const} {g : Graph} {root : Id} {t : DBTerm}
    (ok : termHasNoFreeVars g root = true) (atRoot : TermAt τ κ g root t) :
    t.HasNoFreeVariables := by
  unfold termHasNoFreeVars at ok
  cases hcomp : HOLNativeReachable.compute g.terms.size (termChildIds g) [root] with
  | none => simp [hcomp] at ok
  | some live =>
    simp only [hcomp, List.all_eq_true] at ok
    obtain ⟨_, hroot, hclosed⟩ := HOLNativeReachable.compute_spec hcomp
    have hmem : HOLNativeReachable.Seen live root := hroot root (by simp)
    clear hcomp hroot
    induction atRoot with
    | const => exact .const
    | bound => exact .bound
    | free r =>
      obtain ⟨n, hget, hkey⟩ := Option.map_eq_some_iff.mp r
      have hlt := (Array.getElem?_eq_some_iff.mp hget).1
      have hok := ok _ (List.mem_range.mpr hlt)
      have hseen : live[_]?.getD false = true := hmem
      obtain ⟨k, ty, need⟩ := n
      dsimp only at hkey
      subst hkey
      simp [hseen, hget] at hok
    | @app _ f a _ _ r _ _ ihf iha =>
      obtain ⟨n, hget, hkey⟩ := Option.map_eq_some_iff.mp r
      have hf := (hclosed _ hmem f (by simp [termChildIds, hget, hkey, HOLNativeInference.children])).2
      have ha := (hclosed _ hmem a (by simp [termChildIds, hget, hkey, HOLNativeInference.children])).2
      exact .app (ihf hf) (iha ha)
    | @lam _ _ b _ r _ ihb =>
      obtain ⟨n, hget, hkey⟩ := Option.map_eq_some_iff.mp r
      have hb := (hclosed _ hmem b (by simp [termChildIds, hget, hkey, HOLNativeInference.children])).2
      exact .abs (ihb hb)

/-- Collect all type-variable names reachable from a list of type roots in `g.types`. -/
def collectTypeVarsFromRoots (g : Graph) (roots : List Id) : Option (List Name) := do
  let live ← HOLNativeReachable.compute g.types.size (typeChildIds g) roots
  return (List.range g.types.size).filterMap fun i =>
    if live[i]?.getD false then
      match g.types[i]? with
      | some (TyKey.var n) => some n
      | _ => none
    else none

def collectTypeVarsInType (g : Graph) (tyRoot : Id) : Option (List Name) :=
  collectTypeVarsFromRoots g [tyRoot]

/-- Collect all type-variable names appearing in displayed annotations of `tmRoot`,
matching `DBTerm.typeVariables` exactly (`const`, `free`, and `lam` domain types). -/
def collectTypeVarsInTerm (g : Graph) (tmRoot : Id) : Option (List Name) := do
  let liveTm ← HOLNativeReachable.compute g.terms.size (termChildIds g) [tmRoot]
  let tyRoots := (List.range g.terms.size).flatMap fun i =>
    if liveTm[i]?.getD false then
      match g.terms[i]? with
      | some n => directTypeRoots n.key
      | none => []
    else []
  collectTypeVarsFromRoots g tyRoots

private theorem typeVariablesList_eq_biUnion (ts : List Ty) :
    Ty.typeVariablesList ts = ts.foldr (fun t acc => t.typeVariables ∪ acc) ∅ := by
  induction ts with
  | nil => rfl
  | cons h t ih => simp [Ty.typeVariablesList, ih]

private theorem mem_typeVariablesList_iff (ts : List Ty) (v : Name) :
    v ∈ Ty.typeVariablesList ts ↔ ∃ t ∈ ts, v ∈ t.typeVariables := by
  induction ts with
  | nil => simp [Ty.typeVariablesList]
  | cons h t ih => simp [Ty.typeVariablesList, ih]

private theorem type_mem_of_seen {g : Graph} {ops : Id → TypeOp} {τ : Id → Ty}
    (model : TypeModel g ops τ)
    {live : Array Bool}
    (closed : ∀ i, HOLNativeReachable.Seen live i → ∀ j ∈ typeChildIds g i, j < i ∧ HOLNativeReachable.Seen live j)
    {i : Id} (seen : HOLNativeReachable.Seen live i) (hlt : i < g.types.size) {v : Name}
    (hv : v ∈ (τ i).typeVariables) :
    ∃ k, k < g.types.size ∧ HOLNativeReachable.Seen live k ∧ g.types[k]? = some (.var v) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hget : g.types[i]? = some g.types[i] := Array.getElem?_eq_getElem hlt
    cases hrow : g.types[i] with
    | var n =>
      rw [hrow] at hget
      rw [model i (.var n) hget] at hv
      simp only [Ty.typeVariables, Finset.mem_singleton] at hv
      subst hv
      exact ⟨i, hlt, seen, hget⟩
    | op sym args =>
      rw [hrow] at hget
      rw [model i (.op sym args) hget] at hv
      simp only [Ty.typeVariables, mem_typeVariablesList_iff, List.mem_map] at hv
      obtain ⟨_, ⟨j, hj, rfl⟩, hvj⟩ := hv
      have hchild : j ∈ typeChildIds g i := by simp [typeChildIds, hget, hj]
      obtain ⟨hji, hseenj⟩ := closed i seen j hchild
      exact ih j hji hseenj (lt_trans hji hlt) hvj

theorem collectTypeVarsFromRoots_exact {g : Graph} {ops : Id → TypeOp} {τ : Id → Ty}
    (model : TypeModel g ops τ) {roots : List Id} {vs : List Name}
    (ok : collectTypeVarsFromRoots g roots = some vs) :
    ∀ v, v ∈ vs ↔ ∃ r ∈ roots, v ∈ (τ r).typeVariables := by
  unfold collectTypeVarsFromRoots at ok
  obtain ⟨live, hcomp, hret⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj hret
  obtain ⟨hlen, hroots, hclosed⟩ := HOLNativeReachable.compute_spec hcomp
  have hleast : ∀ i, HOLNativeReachable.Seen live i →
      ∀ v, v ∈ (τ i).typeVariables → ∃ r ∈ roots, v ∈ (τ r).typeVariables := by
    intro i hi
    apply HOLNativeReachable.compute_least hcomp
      (P := fun k => ∀ v, v ∈ (τ k).typeVariables → ∃ r ∈ roots, v ∈ (τ r).typeVariables)
      (fun r hr v hv => ⟨r, hr, hv⟩)
    · intro k hk j hj v hvj
      cases hget : g.types[k]? with
      | none => simp [typeChildIds, hget] at hj
      | some row =>
        cases row with
        | var _ => simp [typeChildIds, hget] at hj
        | op sym args =>
          have hj' : j ∈ args := by simpa [typeChildIds, hget] using hj
          apply hk v
          rw [model k _ hget]
          simp only [Ty.typeVariables, mem_typeVariablesList_iff, List.mem_map]
          exact ⟨τ j, ⟨j, hj', rfl⟩, hvj⟩
    · exact hi
  intro v
  constructor
  · intro hv
    simp only [List.mem_filterMap, List.mem_range] at hv
    obtain ⟨i, hi, hmatch⟩ := hv
    split at hmatch
    · rename_i hseen
      cases hget : g.types[i]? with
      | none => simp [hget] at hmatch
      | some row =>
        cases row with
        | var n =>
          simp only [hget, Option.some.injEq] at hmatch
          cases hmatch
          apply hleast i hseen _
          rw [model i _ hget]
          simp [Ty.typeVariables]
        | op _ _ => simp [hget] at hmatch
    · cases hmatch
  · rintro ⟨r, hr, hvr⟩
    have hseenr := hroots r hr
    have hrlt : r < g.types.size := by
      by_contra hnot
      have hnone := Array.getElem?_eq_none_iff.mpr (hlen.symm ▸ Nat.le_of_not_gt hnot : live.size ≤ r)
      simp [HOLNativeReachable.Seen, hnone] at hseenr
    obtain ⟨k, hklt, hkseen, hkget⟩ := type_mem_of_seen model hclosed hseenr hrlt hvr
    simp only [List.mem_filterMap, List.mem_range]
    exact ⟨k, hklt, by simp [show live[k]?.getD false = true from hkseen, hkget]⟩

theorem collectTypeVarsInType_exact {g : Graph} {ops : Id → TypeOp} {τ : Id → Ty}
    (model : TypeModel g ops τ) {tyRoot : Id} {vs : List Name}
    (ok : collectTypeVarsInType g tyRoot = some vs) :
    vs.toFinset = (τ tyRoot).typeVariables := by
  ext v
  simp only [List.mem_toFinset]
  simpa using collectTypeVarsFromRoots_exact model ok v

private theorem term_typeVar_to_root {τ : Id → Ty} {κ : Id → Const} {g : Graph}
    {liveTm : Array Bool}
    (closed : ∀ i, HOLNativeReachable.Seen liveTm i → ∀ j ∈ termChildIds g i, j < i ∧ HOLNativeReachable.Seen liveTm j)
    {i : Id} {t : DBTerm} (atT : TermAt τ κ g i t)
    (seen : HOLNativeReachable.Seen liveTm i) {v : Name} (hv : v ∈ t.typeVariables) :
    ∃ k n r, k < g.terms.size ∧ HOLNativeReachable.Seen liveTm k ∧
      g.terms[k]? = some n ∧ r ∈ directTypeRoots n.key ∧ v ∈ (τ r).typeVariables := by
  induction atT with
  | @const idx c ty hkey =>
    obtain ⟨n, hget, hk⟩ := Option.map_eq_some_iff.mp hkey
    exact ⟨idx, n, ty, (Array.getElem?_eq_some_iff.mp hget).1, seen, hget,
      by simp [hk, directTypeRoots], by simpa [DBTerm.typeVariables] using hv⟩
  | @free idx name ty hkey =>
    obtain ⟨n, hget, hk⟩ := Option.map_eq_some_iff.mp hkey
    exact ⟨idx, n, ty, (Array.getElem?_eq_some_iff.mp hget).1, seen, hget,
      by simp [hk, directTypeRoots], by simpa [DBTerm.typeVariables] using hv⟩
  | bound => simp [DBTerm.typeVariables] at hv
  | @app idx f a _ _ hkey _ _ ihf iha =>
    obtain ⟨n, hget, hk⟩ := Option.map_eq_some_iff.mp hkey
    simp only [DBTerm.typeVariables, Finset.mem_union] at hv
    rcases hv with hvf | hva
    · exact ihf (closed idx seen f (by simp [termChildIds, hget, hk, HOLNativeInference.children])).2 hvf
    · exact iha (closed idx seen a (by simp [termChildIds, hget, hk, HOLNativeInference.children])).2 hva
  | @lam idx d b _ hkey _ ihb =>
    obtain ⟨n, hget, hk⟩ := Option.map_eq_some_iff.mp hkey
    simp only [DBTerm.typeVariables, Finset.mem_union] at hv
    rcases hv with hvd | hvb
    · exact ⟨idx, n, d, (Array.getElem?_eq_some_iff.mp hget).1, seen, hget,
        by simp [hk, directTypeRoots], hvd⟩
    · exact ihb (closed idx seen b (by simp [termChildIds, hget, hk, HOLNativeInference.children])).2 hvb

private theorem term_root_to_typeVar {τ : Id → Ty} {κ : Id → Const} {g : Graph}
    {tmRoot : Id} {t : DBTerm} (atRoot : TermAt τ κ g tmRoot t)
    {liveTm : Array Bool}
    (hcomp : HOLNativeReachable.compute g.terms.size (termChildIds g) [tmRoot] = some liveTm) :
    ∀ k, HOLNativeReachable.Seen liveTm k →
      ∀ n, g.terms[k]? = some n → ∀ r ∈ directTypeRoots n.key,
        (τ r).typeVariables ⊆ t.typeVariables := by
  have hsub : ∀ k, HOLNativeReachable.Seen liveTm k → ∃ u, TermAt τ κ g k u ∧ u.typeVariables ⊆ t.typeVariables := by
    intro k hk
    apply HOLNativeReachable.compute_least hcomp
      (P := fun i => ∃ u, TermAt τ κ g i u ∧ u.typeVariables ⊆ t.typeVariables)
      (fun r hr => by
        simp only [List.mem_singleton] at hr
        subst hr
        exact ⟨t, atRoot, Finset.Subset.refl _⟩)
    · intro i ⟨u, hu, husub⟩ j hj
      cases hget : g.terms[i]? with
      | none => simp [termChildIds, hget] at hj
      | some n =>
        have hkey : keyAt? g i = some n.key := by simp [keyAt?, hget]
        cases hu with
        | const hr =>
          have hk := Option.some.inj (hkey.symm.trans hr)
          simp [termChildIds, hget, hk, HOLNativeInference.children] at hj
        | free hr =>
          have hk := Option.some.inj (hkey.symm.trans hr)
          simp [termChildIds, hget, hk, HOLNativeInference.children] at hj
        | bound hr =>
          have hk := Option.some.inj (hkey.symm.trans hr)
          simp [termChildIds, hget, hk, HOLNativeInference.children] at hj
        | app hr hf ha =>
          have hk := Option.some.inj (hkey.symm.trans hr)
          simp only [termChildIds, hget, hk, HOLNativeInference.children, List.mem_cons, List.mem_nil_iff,
            or_false] at hj
          rcases hj with rfl | rfl
          · exact ⟨_, hf, fun v hv => husub (by simp [DBTerm.typeVariables, hv])⟩
          · exact ⟨_, ha, fun v hv => husub (by simp [DBTerm.typeVariables, hv])⟩
        | lam hr hb =>
          have hk := Option.some.inj (hkey.symm.trans hr)
          simp only [termChildIds, hget, hk, HOLNativeInference.children, List.mem_singleton] at hj
          subst hj
          exact ⟨_, hb, fun v hv => husub (by simp [DBTerm.typeVariables, hv])⟩
    · exact hk
  intro k hk n hget r hr
  obtain ⟨u, hu, husub⟩ := hsub k hk
  have hkey : keyAt? g k = some n.key := by simp [keyAt?, hget]
  cases hu with
  | const hc =>
    have hk' := Option.some.inj (hkey.symm.trans hc)
    simp only [hk', directTypeRoots, List.mem_singleton] at hr
    subst hr
    exact Finset.Subset.trans (by simp [DBTerm.typeVariables]) husub
  | free hf =>
    have hk' := Option.some.inj (hkey.symm.trans hf)
    simp only [hk', directTypeRoots, List.mem_singleton] at hr
    subst hr
    exact Finset.Subset.trans (by simp [DBTerm.typeVariables]) husub
  | bound hb =>
    have hk' := Option.some.inj (hkey.symm.trans hb)
    simp [hk', directTypeRoots] at hr
  | app ha _ _ =>
    have hk' := Option.some.inj (hkey.symm.trans ha)
    simp [hk', directTypeRoots] at hr
  | lam hl _ =>
    have hk' := Option.some.inj (hkey.symm.trans hl)
    simp only [hk', directTypeRoots, List.mem_singleton] at hr
    subst hr
    exact Finset.Subset.trans (fun v hv => by simp [DBTerm.typeVariables, hv]) husub

theorem collectTypeVarsInTerm_exact {g : Graph} {ops : Id → TypeOp} {τ : Id → Ty} {κ : Id → Const}
    (model : TypeModel g ops τ) {tmRoot : Id} {t : DBTerm} {vs : List Name}
    (atRoot : TermAt τ κ g tmRoot t)
    (ok : collectTypeVarsInTerm g tmRoot = some vs) :
    vs.toFinset = t.typeVariables := by
  unfold collectTypeVarsInTerm at ok
  obtain ⟨liveTm, hcomp, hty⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, hroot, hclosed⟩ := HOLNativeReachable.compute_spec hcomp
  have hmem := collectTypeVarsFromRoots_exact model hty
  ext v
  simp only [List.mem_toFinset, hmem, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨r, ⟨k, _, hkr⟩, hvr⟩
    split at hkr
    · rename_i hseen
      cases hget : g.terms[k]? with
      | none => simp [hget] at hkr
      | some n =>
        rw [hget] at hkr
        exact term_root_to_typeVar atRoot hcomp k hseen n hget r hkr hvr
    · cases hkr
  · intro hv
    obtain ⟨k, n, r, hklt, hkseen, hkget, hkr, hvr⟩ :=
      term_typeVar_to_root hclosed atRoot (hroot tmRoot (by simp)) hv
    refine ⟨r, ⟨k, hklt, ?_⟩, hvr⟩
    simp [show liveTm[k]?.getD false = true from hkseen, hkget, hkr]

/-- Global-name extraction for HOL Light type parameters, matching
`DefinitionAdapters.sortedParameters_of_global_strings`. -/
def globalTexts? : List Name → Option (List String)
  | [] => some []
  | ⟨[], s⟩ :: rest => do
      let tail ← globalTexts? rest
      return s :: tail
  | _ :: _ => none

def sortedGlobalParams (vs : List Name) : Option (List Name) := do
  let texts ← globalTexts? vs.dedup
  return (texts.mergeSort (· ≤ ·)).map Name.global

private theorem globalTexts?_spec {ns : List Name} {ts : List String}
    (ok : globalTexts? ns = some ts) : ts.map Name.global = ns := by
  induction ns generalizing ts with
  | nil => cases Option.some.inj ok; rfl
  | cons n rest ih =>
    cases n with
    | mk comps comp =>
      cases comps with
      | nil =>
        obtain ⟨tail, htail, hret⟩ := Option.bind_eq_some_iff.mp ok
        cases Option.some.inj hret
        simp [Name.global, ih htail]
      | cons _ _ => simp [globalTexts?] at ok

theorem sortedGlobalParams_eq_sortedParameters {pred : SourceTerm} {vs params : List Name}
    (support : vs.toFinset = (pred.toDB []).typeVariables)
    (ok : sortedGlobalParams vs = some params) :
    params = DefinitionAdapters.sortedParameters pred := by
  unfold sortedGlobalParams at ok
  obtain ⟨ts, hts, hret⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj hret
  have hmap := globalTexts?_spec hts
  have hnodupNs : vs.dedup.Nodup := List.nodup_dedup vs
  have hnodupTs : ts.Nodup := List.Nodup.of_map Name.global (hmap ▸ hnodupNs)
  have hsup : (ts.map Name.global).toFinset = (pred.toDB []).typeVariables := by
    rw [hmap]
    rw [← support]
    ext x
    simp
  exact DefinitionAdapters.sortedParameters_of_global_strings pred ts hnodupTs hsup

/-! ### Constant definition -/

def resultOpt {α : Type*} (action : Option α) : Option {x // action = some x} :=
  match action with
  | none => none
  | some x => some ⟨x, rfl⟩

theorem intern_mkArrow {g out : Graph} {d c i : Id}
    (ok : mkArrow g d c = some (out, i)) : Interns g out :=
  intern_mkType ok

/-- Output of a native conservative constant definition. The issued theorem has
empty hypotheses and empty axiom grants (`grants = []`). -/
structure ConstantInstallResult (dt : DeclTable) {g : Graph} (c : Cache g) where
  declTable : DeclTable
  graph : Graph
  cache : Cache graph
  grows : Interns g graph
  constId : Id
  constTermId : Id
  eqId : Id
  parts : Parts
  event : DeclEvent
  licensed : licensedSince declTable.registry g.types.size g.terms.size graph = true
  parts_eq : parts = ⟨[], eqId, []⟩

/-- Install `name := bodyNamed` natively on graph addresses, returning the updated
`DeclTable`, extended `Cache`, and zero-grant defining equality `c = body`. -/
def installConstant (dt : DeclTable) {g : Graph} (c : Cache g)
    (name : Name) (bodyNamed : Id) (origin : Origin) :
    Option (ConstantInstallResult dt c) := do
  guard (dt.aligned && dt.constNameFresh name &&
    decide (g.ops.boolOp < dt.registry.arities.size) &&
    decide (g.ops.fnOp < dt.registry.arities.size) &&
    decide (g.ops.eqConst < dt.registry.schemes.size))
  let bodyNode ← g.named[bodyNamed]?
  let bodyId := bodyNode.term
  let bodyRow ← g.terms[bodyId]?
  guard (closedB g bodyId && termHasNoFreeVars g bodyId)
  let bodyTvs ← collectTypeVarsInTerm g bodyId
  let tyTvs ← collectTypeVarsInType g bodyRow.ty
  guard (bodyTvs.all (fun v => tyTvs.contains v))
  let constId := dt.registry.schemes.size
  let dt' := dt.addConstant name bodyRow.ty
  let ⟨(g1, cTermId), h1⟩ ← resultOpt (mkConst g constId bodyRow.ty)
  let ⟨(g2, eqId), h2⟩ ← resultOpt (mkEq g1 cTermId bodyId)
  have wrote : Interns g g2 := (intern_mkConst h1).trans (intern_mkEq h2)
  let c2 ← c.extend g2 wrote
  if hlic : licensedSince dt'.registry g.types.size g.terms.size g2 = true then
    return {
        declTable := dt'
        graph := g2
        cache := c2
        grows := wrote
        constId := constId
        constTermId := cTermId
        eqId := eqId
        parts := ⟨[], eqId, []⟩
        event := .constantDef name bodyNamed constId eqId origin
        licensed := hlic
        parts_eq := rfl }
  else none

/-! ### Type definition -/

def internTypeVars (g : Graph) : List Name → Graph × List Id
  | [] => (g, [])
  | n :: rest =>
    let (g1, id) := putType g (.var n)
    let (g2, ids) := internTypeVars g1 rest
    (g2, id :: ids)

theorem internTypeVars_interns (g : Graph) (ns : List Name) :
    Interns g (internTypeVars g ns).1 := by
  induction ns generalizing g with
  | nil => exact .refl
  | cons n rest ih =>
    simp only [internTypeVars]
    exact (Interns.typeRow (.refl (start := g)) (.var n) (fun _ => rfl)).trans (ih _)

private theorem internTypeVars_length (g : Graph) (ns : List Name) :
    (internTypeVars g ns).2.length = ns.length := by
  induction ns generalizing g with
  | nil => rfl
  | cons n rest ih => simp [internTypeVars, ih]

theorem internTypeVars_reads (g : Graph) (ns : List Name) :
    List.Forall₂ (fun n i => (internTypeVars g ns).1.types[i]? = some (.var n))
      ns (internTypeVars g ns).2 := by
  induction ns generalizing g with
  | nil => exact .nil
  | cons n rest ih =>
    simp only [internTypeVars]
    have hfirst : (putType g (.var n)).1.types[(putType g (.var n)).2]? = some (.var n) :=
      putType_read g (.var n)
    have hrest := ih (putType g (.var n)).1
    exact .cons ((internTypeVars_interns _ rest).grows.types hfirst) hrest

/-- Output of a native conservative two-output type definition. Both issued theorem
slots inherit strictly `witnessParts.grants` and have empty hypotheses. -/
structure TypeInstallResult (dt : DeclTable) {g : Graph} (c : Cache g) (witnessParts : Parts) where
  declTable : DeclTable
  graph : Graph
  cache : Cache graph
  grows : Interns g graph
  opId : Id
  absId : Id
  repId : Id
  absCarrierId : Id
  absFnTyId : Id
  repFnTyId : Id
  eq1Id : Id
  eq2Id : Id
  absRepParts : Parts
  repAbsParts : Parts
  event : DeclEvent
  licensed : licensedSince declTable.registry g.types.size g.terms.size graph = true
  absRep_eq : absRepParts = ⟨[], eq1Id, witnessParts.grants⟩
  repAbs_eq : repAbsParts = ⟨[], eq2Id, witnessParts.grants⟩

/-- Install a two-output HOL Light type definition natively on graph addresses:
  1. `abs (rep a) = a`
  2. `P r = (rep (abs r) = r)`
with zero new axioms and zero runtime tree reconstruction. -/
def installType (dt : DeclTable) {g : Graph} (c : Cache g)
    (typeName absName repName : Name) (typeParams : List Name)
    (predNamed witnessSlot : Id) (witnessParts : Parts) (origin : Origin) :
    Option (TypeInstallResult dt c witnessParts) := do
  guard (dt.aligned && dt.typeNameFresh typeName && dt.constNameFresh absName &&
    dt.constNameFresh repName && (absName != repName))
  guard (witnessParts.hypotheses.isEmpty && isBoolean g witnessParts.conclusion)
  let some ⟨.app predId witId, _, 0⟩ := g.terms[witnessParts.conclusion]? | none
  let predNode ← g.named[predNamed]?
  guard (predNode.term == predId)
  guard (closedB g predId && closedB g witId && termHasNoFreeVars g predId)
  let witRow ← g.terms[witId]?
  let predRow ← g.terms[predId]?
  let repTyId := witRow.ty
  let some (.op fnSym [domTyId, boolTyId]) := g.types[predRow.ty]? | none
  guard (fnSym == g.ops.fnOp && domTyId == repTyId)
  let some (.op boolSym []) := g.types[boolTyId]? | none
  guard (boolSym == g.ops.boolOp)
  let predTvs ← collectTypeVarsInTerm g predId
  let expectedParams ← sortedGlobalParams predTvs
  guard (typeParams == expectedParams)
  let opId := dt.registry.arities.size
  let absId := dt.registry.schemes.size
  let repId := dt.registry.schemes.size + 1
  guard (decide (g.ops.boolOp < opId) && decide (g.ops.fnOp < opId) && decide (g.ops.eqConst < absId))
  let g1 := (internTypeVars g typeParams).1
  let paramIds := (internTypeVars g typeParams).2
  have w1 : Interns g g1 := internTypeVars_interns g typeParams
  let ⟨(g2, absCarrierId), h2⟩ ← resultOpt (mkType g1 (.op opId paramIds))
  let ⟨(g3, absFnTyId), h3⟩ ← resultOpt (mkArrow g2 repTyId absCarrierId)
  let ⟨(g4, repFnTyId), h4⟩ ← resultOpt (mkArrow g3 absCarrierId repTyId)
  let dt' := dt.addType typeName absName repName typeParams.length absFnTyId repFnTyId
  let ⟨(g5, absConstId), h5⟩ ← resultOpt (mkConst g4 absId absFnTyId)
  let ⟨(g6, repConstId), h6⟩ ← resultOpt (mkConst g5 repId repFnTyId)
  let ⟨(g7, varAId), h7⟩ ← resultOpt (mkFree g6 (Name.global "a") absCarrierId)
  let ⟨(g8, varRId), h8⟩ ← resultOpt (mkFree g7 (Name.global "r") repTyId)
  let ⟨(g9, repAId), h9⟩ ← resultOpt (mkApp g8 repConstId varAId)
  let ⟨(g10, absRepAId), h10⟩ ← resultOpt (mkApp g9 absConstId repAId)
  let ⟨(g11, eq1Id), h11⟩ ← resultOpt (mkEq g10 absRepAId varAId)
  let ⟨(g12, absRId), h12⟩ ← resultOpt (mkApp g11 absConstId varRId)
  let ⟨(g13, repAbsRId), h13⟩ ← resultOpt (mkApp g12 repConstId absRId)
  let ⟨(g14, innerEqId), h14⟩ ← resultOpt (mkEq g13 repAbsRId varRId)
  let ⟨(g15, pRId), h15⟩ ← resultOpt (mkApp g14 predId varRId)
  let ⟨(g16, eq2Id), h16⟩ ← resultOpt (mkEq g15 pRId innerEqId)
  have wrote : Interns g g16 :=
    w1.trans <| (intern_mkType h2).trans <| (intern_mkArrow h3).trans <|
      (intern_mkArrow h4).trans <| (intern_mkConst h5).trans <| (intern_mkConst h6).trans <|
      (intern_mkFree h7).trans <| (intern_mkFree h8).trans <| (intern_mkApp h9).trans <|
      (intern_mkApp h10).trans <| (intern_mkEq h11).trans <| (intern_mkApp h12).trans <|
      (intern_mkApp h13).trans <| (intern_mkEq h14).trans <| (intern_mkApp h15).trans <|
      intern_mkEq h16
  let c16 ← c.extend g16 wrote
  if hlic : licensedSince dt'.registry g.types.size g.terms.size g16 = true then
    return {
        declTable := dt'
        graph := g16
        cache := c16
        grows := wrote
        opId := opId
        absId := absId
        repId := repId
        absCarrierId := absCarrierId
        absFnTyId := absFnTyId
        repFnTyId := repFnTyId
        eq1Id := eq1Id
        eq2Id := eq2Id
        absRepParts := ⟨[], eq1Id, witnessParts.grants⟩
        repAbsParts := ⟨[], eq2Id, witnessParts.grants⟩
        event := .typeDef typeName absName repName typeParams predNamed witnessSlot
          opId absId repId eq1Id eq2Id origin
        licensed := hlic
        absRep_eq := rfl
        repAbs_eq := rfl }
  else none

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarations
