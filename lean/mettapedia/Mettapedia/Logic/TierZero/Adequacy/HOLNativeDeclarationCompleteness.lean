module

public import Batteries.Tactic.OpenPrivate
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarations
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeMatchTypeCompleteness
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCheckedHealth
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessEquality
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationMachine
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservationCache
import all Mathlib.Data.List.Defs

/-! # Completeness of graph-native conservative HOL declarations

Constructs actual native graph installations (`installConstant` and
`installType`) directly from independently accepted HOL Light declaration
requests (`DefinitionAdapters.admitConstantInTheory` and
`DefinitionAdapters.admitSourceTypeInTheory`), independently represented named
syntax (`NamedAt`), and a represented existence theorem (`Represents`) with no
premise that the native install already succeeded and no cold re-audit oracle.

Also proves graph-native reachability/parameter checker completeness,
closed-graph `checkTerms` preservation across every allocation step, and
inductive preservation of `CoreBuiltins`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationCompleteness

open Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.Languages.OpenTheory.SignatureFormation
open Mettapedia.Languages.HOLLight.DefinitionAdapters
open HOLNativeTermGraph HOLNativeSignature HOLNativeInference HOLNativePreservation
open HOLNativeHosted (licensedSince licensedGraph equalitySchema segment_iff)
open HOLNativeDeclarations HOLNativeCompleteness

open private internTypeVars_length from Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationMachine
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarations (termChildIds typeChildIds directTypeRoots resultOpt)
open private plainRun_later run_add cold_data row_later
  from Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservationCache

/-! ## 1. Core Builtin Authority, Reverse Freshness, Named Uniqueness & Closedness -/

/-- Receiver authority for the three built-in HOL primitives (`->`, `bool`, `=`),
extracted once from `HOLNativeHosted.licensedGraph` and preserved inductively
across fixed-world extensions, constant definitions, and type definitions. -/
structure CoreBuiltins (reg : Registry) (g : Graph) : Prop where
  fnArity : reg.arities[g.ops.fnOp]? = some 2
  boolArity : reg.arities[g.ops.boolOp]? = some 0
  eqSchema : equalitySchema g reg = true

theorem CoreBuiltins.of_licensedGraph {reg : Registry} {g : Graph}
    (ok : licensedGraph reg g = true) : CoreBuiltins reg g := by
  unfold licensedGraph at ok
  have h1 := Bool.and_eq_true_iff.mp ok
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1
  have h4 := Bool.and_eq_true_iff.mp h3.1
  exact ⟨by simpa [beq_iff_eq] using h4.1, by simpa [beq_iff_eq] using h4.2, h2.2⟩

theorem CoreBuiltins.fnOp_lt {reg : Registry} {g : Graph} (b : CoreBuiltins reg g) :
    g.ops.fnOp < reg.arities.size :=
  (Array.getElem?_eq_some_iff.mp b.fnArity).1

theorem CoreBuiltins.boolOp_lt {reg : Registry} {g : Graph} (b : CoreBuiltins reg g) :
    g.ops.boolOp < reg.arities.size :=
  (Array.getElem?_eq_some_iff.mp b.boolArity).1

theorem CoreBuiltins.eqConst_lt {reg : Registry} {g : Graph} (b : CoreBuiltins reg g) :
    g.ops.eqConst < reg.schemes.size := by
  have h := b.eqSchema
  unfold equalitySchema at h
  cases hget : reg.schemes[g.ops.eqConst]? with
  | none => simp [hget] at h
  | some s => exact (Array.getElem?_eq_some_iff.mp hget).1

theorem CoreBuiltins.mono_extends {reg : Registry} {g h : Graph}
    (b : CoreBuiltins reg g) (ext : Extends g h) : CoreBuiltins reg h where
  fnArity := by rw [← ext.ops]; exact b.fnArity
  boolArity := by rw [← ext.ops]; exact b.boolArity
  eqSchema := by
    have heq := b.eqSchema
    unfold equalitySchema at heq ⊢
    cases hs : reg.schemes[g.ops.eqConst]? with
    | none => simp [hs] at heq
    | some schema =>
      rw [← ext.ops]
      simp only [hs, Option.bind_eq_bind, Option.bind_some] at heq ⊢
      cases ht1 : g.types[schema]? with
      | none => simp [ht1] at heq
      | some k1 =>
        cases k1 with
        | var _ => simp [ht1] at heq
        | op fn args1 =>
          cases args1 with
          | nil => simp [ht1] at heq
          | cons a r1 =>
            cases r1 with
            | nil => simp [ht1] at heq
            | cons mid r2 =>
              cases r2 with
              | cons _ _ => simp [ht1] at heq
              | nil =>
                simp only [ht1, ext.types ht1, Option.bind_some] at heq ⊢
                cases ht2 : g.types[mid]? with
                | none => simp [ht2] at heq
                | some k2 =>
                  cases k2 with
                  | var _ => simp [ht2] at heq
                  | op fn' args2 =>
                    cases args2 with
                    | nil => simp [ht2] at heq
                    | cons a' s1 =>
                      cases s1 with
                      | nil => simp [ht2] at heq
                      | cons b' s2 =>
                        cases s2 with
                        | cons _ _ => simp [ht2] at heq
                        | nil =>
                          simp only [ht2, ext.types ht2, Option.bind_some] at heq ⊢
                          cases ht3 : g.types[a]? with
                          | none => simp [ht3] at heq
                          | some k3 =>
                            cases k3 with
                            | op _ _ => simp [ht3] at heq
                            | var v =>
                              simp only [ht3, ext.types ht3, Option.bind_some] at heq ⊢
                              cases ht4 : g.types[b']? with
                              | none => simp [ht4] at heq
                              | some k4 =>
                                cases k4 with
                                | var _ => simp [ht4] at heq
                                | op bl args4 =>
                                  cases args4 with
                                  | cons _ _ => simp [ht4] at heq
                                  | nil => simpa [ht4, ext.types ht4] using heq

theorem CoreBuiltins.mono_push_scheme {reg : Registry} {g : Graph}
    (b : CoreBuiltins reg g) (s : Id) :
    CoreBuiltins { reg with schemes := reg.schemes.push s } g where
  fnArity := b.fnArity
  boolArity := b.boolArity
  eqSchema := by
    have hlt := b.eqConst_lt
    have hpush : (reg.schemes.push s)[g.ops.eqConst]? = reg.schemes[g.ops.eqConst]? := by
      simp [Array.getElem?_push_lt hlt, Array.getElem?_eq_getElem hlt]
    simpa [equalitySchema, hpush] using b.eqSchema

theorem CoreBuiltins.mono_push_arity {reg : Registry} {g : Graph}
    (b : CoreBuiltins reg g) (a : Nat) :
    CoreBuiltins { reg with arities := reg.arities.push a } g where
  fnArity := by
    have hlt := b.fnOp_lt
    simpa [Array.getElem?_push_lt hlt, Array.getElem?_eq_getElem hlt] using b.fnArity
  boolArity := by
    have hlt := b.boolOp_lt
    simpa [Array.getElem?_push_lt hlt, Array.getElem?_eq_getElem hlt] using b.boolArity
  eqSchema := b.eqSchema

theorem CoreBuiltins.mono_constant {dt : DeclTable} {g h : Graph}
    (b : CoreBuiltins dt.registry g) (name : Name) (schemaTy : Id) (ext : Extends g h) :
    CoreBuiltins (dt.addConstant name schemaTy).registry h :=
  (b.mono_push_scheme schemaTy).mono_extends ext

theorem CoreBuiltins.mono_type {dt : DeclTable} {g h : Graph}
    (b : CoreBuiltins dt.registry g) (typeName absName repName : Name)
    (arity : Nat) (absTy repTy : Id) (ext : Extends g h) :
    CoreBuiltins (dt.addType typeName absName repName arity absTy repTy).registry h :=
  (((b.mono_push_arity arity).mono_push_scheme absTy).mono_push_scheme repTy).mono_extends ext

/-- Reverse freshness: any constant name absent from `ctx.names` is fresh in a
synchronized `DeclTable`. -/
theorem TableSync.constNameFresh_of_not_mem {dt ctx g ops consts τ}
    (sync : TableSync dt ctx g ops consts τ) {n : Name}
    (hfresh : DefinedSymbolName.constant n ∉ ctx.names) :
    dt.constNameFresh n = true := by
  unfold DeclTable.constNameFresh
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hcont
  have hmem : n ∈ dt.constNames := Array.contains_iff_mem.mp hcont
  obtain ⟨i, hi, heq⟩ := Array.mem_iff_getElem.mp hmem
  have hcsz : dt.constNames.size = dt.registry.schemes.size := by
    simpa [DeclTable.aligned, beq_iff_eq] using (Bool.and_eq_true_iff.mp sync.aligned).2
  have hgetN : dt.constNames[i]? = some n := by
    rw [Array.getElem?_eq_getElem hi, heq]
  have hgetS : dt.registry.schemes[i]? = some dt.registry.schemes[i] :=
    Array.getElem?_eq_getElem (hcsz ▸ hi)
  have hsig := sync.interprets.schema i _ hgetS
  have hname := sync.constNames_ok i n hgetN
  exact hfresh (hname ▸ ctx.constantNames (consts i) _ hsig)

/-- Reverse freshness: any type operator name absent from `ctx.names` is fresh in
a synchronized `DeclTable`. -/
theorem TableSync.typeNameFresh_of_not_mem {dt ctx g ops consts τ}
    (sync : TableSync dt ctx g ops consts τ) {n : Name}
    (hfresh : DefinedSymbolName.typeOperator n ∉ ctx.names) :
    dt.typeNameFresh n = true := by
  unfold DeclTable.typeNameFresh
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hcont
  have hmem : n ∈ dt.typeNames := Array.contains_iff_mem.mp hcont
  obtain ⟨i, hi, heq⟩ := Array.mem_iff_getElem.mp hmem
  have htsz : dt.typeNames.size = dt.registry.arities.size := by
    simpa [DeclTable.aligned, beq_iff_eq] using (Bool.and_eq_true_iff.mp sync.aligned).1
  have hgetN : dt.typeNames[i]? = some n := by
    rw [Array.getElem?_eq_getElem hi, heq]
  have hgetA : dt.registry.arities[i]? = some dt.registry.arities[i] :=
    Array.getElem?_eq_getElem (htsz ▸ hi)
  have hsig := sync.interprets.arity i _ hgetA
  have hname := sync.typeNames_ok i n hgetN
  exact hfresh (hname ▸ ctx.typeNames (ops i) _ hsig)

/-- `NamedAt` is deterministic at each named-table address. -/
theorem namedAt_unique {τ : Id → Ty} {κ : Id → Const} {g : Graph} {i : Id} {s1 s2 : SourceTerm}
    (h1 : NamedAt τ κ g i s1) (h2 : NamedAt τ κ g i s2) : s1 = s2 := by
  induction h1 generalizing s2 with
  | var r1 _ =>
    cases h2 with
    | var r2 _ =>
      have heq := Option.some.inj (r1.symm.trans r2)
      cases heq; rfl
    | const r2 _ | app r2 _ _ | abs r2 _ _ =>
      have heq := Option.some.inj (r1.symm.trans r2); cases heq
  | const r1 _ =>
    cases h2 with
    | const r2 _ =>
      have heq := Option.some.inj (r1.symm.trans r2)
      cases heq; rfl
    | var r2 _ | app r2 _ _ | abs r2 _ _ =>
      have heq := Option.some.inj (r1.symm.trans r2); cases heq
  | app r1 _ _ ihf iha =>
    cases h2 with
    | app r2 f2 a2 =>
      have heq := Option.some.inj (r1.symm.trans r2)
      cases heq
      rw [ihf f2, iha a2]
    | var r2 _ | const r2 _ | abs r2 _ _ =>
      have heq := Option.some.inj (r1.symm.trans r2); cases heq
  | abs r1 _ _ ihb =>
    cases h2 with
    | abs r2 _ b2 =>
      have heq := Option.some.inj (r1.symm.trans r2)
      cases heq
      rw [ihb b2]
    | var r2 _ | const r2 _ | app r2 _ _ =>
      have heq := Option.some.inj (r1.symm.trans r2); cases heq

theorem closedB_of_isBoolean {g : Graph} {i : Id} (h : isBoolean g i = true) :
    closedB g i = true := by
  unfold isBoolean at h
  cases hget : g.terms[i]? with
  | none => simp [hget] at h
  | some n =>
    rcases n with ⟨k, ty, need⟩
    cases need with
    | zero => simp [closedB, hget]
    | succ _ => simp [hget] at h

private theorem plainRun_demands_fail {g : Graph} {τ : Id → Ty} {κ : Id → Const}
    {n : Nat} {a b : Array Summary}
    (run : HOLNativeTermGraph.SummaryChecker.plainRun g n a = some b)
    (prev : ∀ i s, a[i]? = some s → ∀ v ty, (v, ty) ∈ s.demands →
      ∀ u Γ, TermAt τ κ g i u → Γ.length ≤ v → u.inferType Γ = none) :
    ∀ i s, b[i]? = some s → ∀ v ty, (v, ty) ∈ s.demands →
      ∀ u Γ, TermAt τ κ g i u → Γ.length ≤ v → u.inferType Γ = none := by
  induction n generalizing a with
  | zero => cases run; exact prev
  | succ n ih =>
    obtain ⟨mid, hstep, hrest⟩ := Option.bind_eq_some_iff.mp run
    apply ih hrest
    intro i s hget v ty hv u Γ hat hlen
    obtain ⟨node, hnode, htail⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨snew, hform, htail⟩ := Option.bind_eq_some_iff.mp htail
    obtain ⟨_, _, hdone⟩ := Option.bind_eq_some_iff.mp htail
    cases Option.some.inj hdone
    by_cases hold : i < a.size
    · have hget' : a[i]? = some s := by
        simpa [Array.getElem?_push_lt hold, Array.getElem?_eq_getElem hold] using hget
      exact prev i s hget' v ty hv u Γ hat hlen
    · have hi : i = a.size := by
        have hlt : i < a.size + 1 := by
          simpa [Array.size_push] using (Array.getElem?_eq_some_iff.mp hget).1
        exact Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hold) hlt
      subst hi
      simp only [Array.getElem?_push_size] at hget
      cases Option.some.inj hget
      have hkey : keyAt? g a.size = some node.key := by simp [keyAt?, hnode]
      cases hnk : node.key with
      | const _ t =>
        simp only [HOLNativeTermGraph.SummaryChecker.rowSummary, hnk] at hform
        split at hform
        · cases Option.some.inj hform; simp at hv
        · contradiction
      | free _ t =>
        simp only [HOLNativeTermGraph.SummaryChecker.rowSummary, hnk] at hform
        split at hform
        · cases Option.some.inj hform; simp at hv
        · contradiction
      | bound pos t =>
        simp only [HOLNativeTermGraph.SummaryChecker.rowSummary, hnk] at hform
        split at hform
        · cases Option.some.inj hform
          simp only [Finset.mem_singleton, Prod.mk.injEq] at hv
          rcases hv with ⟨rfl, _⟩
          cases hat with
          | bound hkr =>
            have hkeq := Option.some.inj (hkey.symm.trans hkr)
            rw [hnk] at hkeq; cases hkeq
            simp [DBTerm.inferType, List.getElem?_eq_none hlen]
          | const hkr | free hkr | app hkr _ _ | lam hkr _ =>
            have hkeq := Option.some.inj (hkey.symm.trans hkr)
            rw [hnk] at hkeq; cases hkeq
        · contradiction
      | app f x =>
        simp only [HOLNativeTermGraph.SummaryChecker.rowSummary, hnk] at hform
        obtain ⟨l, lf, t1⟩ := Option.bind_eq_some_iff.mp hform
        obtain ⟨r, rx, t2⟩ := Option.bind_eq_some_iff.mp t1
        obtain ⟨tk, _, t3⟩ := Option.bind_eq_some_iff.mp t2
        split at t3 <;> try contradiction
        obtain ⟨_, _, hret⟩ := Option.bind_eq_some_iff.mp t3
        cases Option.some.inj hret
        cases hat with
        | @app _ _ _ ft at' hkr hf hx =>
          have hkeq := Option.some.inj (hkey.symm.trans hkr)
          rw [hnk] at hkeq; cases hkeq
          rcases Finset.mem_union.mp hv with hvl | hvr
          · have hfail := prev f l lf v ty hvl _ Γ hf hlen
            simp [DBTerm.inferType, hfail]
          · have hfail := prev x r rx v ty hvr _ Γ hx hlen
            cases hfi : ft.inferType Γ with
            | none => simp [DBTerm.inferType, hfi]
            | some tyF =>
              cases hdest : tyF.destFunction? with
              | none => simp [DBTerm.inferType, hfi, hdest]
              | some pair => simp [DBTerm.inferType, hfi, hfail]
        | const hkr | free hkr | bound hkr | lam hkr _ =>
          have hkeq := Option.some.inj (hkey.symm.trans hkr)
          rw [hnk] at hkeq; cases hkeq
      | lam d bd =>
        simp only [HOLNativeTermGraph.SummaryChecker.rowSummary, hnk] at hform
        obtain ⟨bs, hb, t1⟩ := Option.bind_eq_some_iff.mp hform
        obtain ⟨_, _, t2⟩ := Option.bind_eq_some_iff.mp t1
        obtain ⟨_, _, t3⟩ := Option.bind_eq_some_iff.mp t2
        obtain ⟨_, _, hret⟩ := Option.bind_eq_some_iff.mp t3
        cases Option.some.inj hret
        simp only [outerDemands, Finset.mem_image, Finset.mem_filter] at hv
        obtain ⟨⟨k, kt⟩, ⟨hkmem, hknz⟩, hpair⟩ := hv
        have hkpos : k = v + 1 := by
          have h1 : k - 1 = v := congrArg Prod.fst hpair
          omega
        cases hat with
        | lam hkr hba =>
          have hkeq := Option.some.inj (hkey.symm.trans hkr)
          rw [hnk] at hkeq; cases hkeq
          have hfail := prev bd bs hb k kt hkmem _ (τ d :: Γ) hba (by simp; omega)
          simp [DBTerm.inferType, hfail]
        | const hkr | free hkr | bound hkr | app hkr _ _ =>
          have hkeq := Option.some.inj (hkey.symm.trans hkr)
          rw [hnk] at hkeq; cases hkeq

/-- Every node in a checked graph denoting a closed `CanonicalTerm` automatically
has `closedB g i = true`. -/
theorem closedB_of_canonical {g : Graph} {cs : Array Summary} {w : Symbols}
    (hchk : checkTerms g = some cs) {i : Id} {t : CanonicalTerm}
    (atT : HasTerm w g i t) : closedB g i = true := by
  have hrow_aux : ∀ u, TermAt w.type w.constant g i u → ∃ n, g.terms[i]? = some n := by
    intro u hu
    cases hu with
    | const h | free h | bound h | app h _ _ | lam h _ =>
      obtain ⟨n, hn, _⟩ := Option.map_eq_some_iff.mp h
      exact ⟨n, hn⟩
  obtain ⟨n, hn⟩ := hrow_aux t.term atT
  have hlt : i < cs.size := (checkTerms_spec hchk).2.2.1 ▸ (Array.getElem?_eq_some_iff.mp hn).1
  have hget : cs[i]? = some cs[i] := Array.getElem?_eq_getElem hlt
  rw [checked_closed_iff hchk hget]
  ext ⟨v, ty⟩
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  have hrun := (cold_data hchk).2.1
  have hfail := plainRun_demands_fail hrun (fun _ _ h => by simp at h)
    i cs[i] hget v ty hv t.term [] atT (Nat.zero_le v)
  have hok := t.checked
  rw [hfail] at hok
  contradiction

/-! ## 2. Completeness of Graph-Native Reachability and Parameter Checkers -/

private theorem termChildIds_eq_termChildren (g : Graph) (i : Id) :
    termChildIds g i = HOLNativeInference.termChildren g i := by
  unfold termChildIds HOLNativeInference.termChildren
  cases g.terms[i]? with
  | none => rfl
  | some n => rcases n with ⟨k, _, _⟩; cases k <;> rfl

theorem termHasNoFreeVars_complete {τ : Id → Ty} {κ : Id → Const} {g : Graph} {cs : Array Summary}
    (hchk : checkTerms g = some cs) {root : Id} {t : DBTerm}
    (atRoot : TermAt τ κ g root t) (hNoFree : t.HasNoFreeVariables) :
    termHasNoFreeVars g root = true := by
  have hprior := (checked_healthy hchk).2
  have hltRoot : root < g.terms.size := by
    cases atRoot with
    | const h | free h | bound h | app h _ _ | lam h _ =>
      obtain ⟨n, hn, _⟩ := Option.map_eq_some_iff.mp h
      exact (Array.getElem?_eq_some_iff.mp hn).1
  let P : Nat → Prop := fun i => ∃ u, TermAt τ κ g i u ∧ u.HasNoFreeVariables
  have hclosed : ∀ i, P i → ∀ j ∈ termChildIds g i, j < i ∧ P j := by
    rintro i ⟨u, hu, hufree⟩ j hj
    have hj' : j ∈ HOLNativeInference.termChildren g i := by
      rwa [← termChildIds_eq_termChildren]
    refine ⟨hprior i j hj', ?_⟩
    cases hget : g.terms[i]? with
    | none => simp [termChildIds, hget] at hj
    | some n =>
      have hkey : keyAt? g i = some n.key := by simp [keyAt?, hget]
      cases hu with
      | const hr | free hr | bound hr =>
        have hk := Option.some.inj (hkey.symm.trans hr)
        simp [termChildIds, hget, hk, HOLNativeInference.children] at hj
      | app hr hf ha =>
        have hk := Option.some.inj (hkey.symm.trans hr)
        simp only [termChildIds, hget, hk, HOLNativeInference.children,
          List.mem_cons, List.not_mem_nil, or_false] at hj
        cases hufree with
        | app hnf hna =>
          rcases hj with rfl | rfl
          · exact ⟨_, hf, hnf⟩
          · exact ⟨_, ha, hna⟩
      | lam hr hb =>
        have hk := Option.some.inj (hkey.symm.trans hr)
        simp only [termChildIds, hget, hk, HOLNativeInference.children,
          List.mem_singleton] at hj
        subst hj
        cases hufree with
        | abs hnb => exact ⟨_, hb, hnb⟩
  have hsome : (HOLNativeReachable.compute g.terms.size (termChildIds g) [root]).isSome = true :=
    (HOLNativeReachable.compute_accepts_iff _ _ _).mpr
      ⟨P, fun i hi => by
        simp only [List.mem_singleton] at hi; subst hi
        exact ⟨hltRoot, t, atRoot, hNoFree⟩,
       hclosed⟩
  obtain ⟨live, hcomp⟩ := Option.isSome_iff_exists.mp hsome
  have hleast : ∀ i, HOLNativeReachable.Seen live i → P i :=
    HOLNativeReachable.compute_least hcomp P
      (fun i hi => by simp only [List.mem_singleton] at hi; subst hi; exact ⟨t, atRoot, hNoFree⟩)
      (fun i hi j hj => (hclosed i hi j hj).2)
  unfold termHasNoFreeVars
  simp only [hcomp, List.all_eq_true]
  intro i hi
  have hilt : i < g.terms.size := List.mem_range.mp hi
  split
  · rename_i hseen
    obtain ⟨u, hu, hufree⟩ := hleast i hseen
    have hget : g.terms[i]? = some g.terms[i] := Array.getElem?_eq_getElem hilt
    rw [hget]
    rcases hnode : g.terms[i] with ⟨k, ty', nd⟩
    cases k with
    | free n ty =>
      have hk : keyAt? g i = some (.free n ty) := by simp [keyAt?, hget, hnode]
      cases hu with
      | free _ => cases hufree
      | const hr | bound hr | app hr _ _ | lam hr _ =>
        have hEq := Option.some.inj (hk.symm.trans hr); cases hEq
    | const _ _ | bound _ _ | app _ _ | lam _ _ => rfl
  · rfl

theorem collectTypeVarsFromRoots_complete {g : Graph} (older : TypeOrder g)
    {roots : List Id} (hroots : ∀ r ∈ roots, r < g.types.size) :
    ∃ vs, collectTypeVarsFromRoots g roots = some vs := by
  have hsome : (HOLNativeReachable.compute g.types.size (typeChildIds g) roots).isSome = true := by
    apply (HOLNativeReachable.compute_accepts_iff _ _ _).mpr
    refine ⟨(· < g.types.size), fun i hi => ⟨hroots i hi, hroots i hi⟩, ?_⟩
    intro i hilt j hj
    cases hget : g.types[i]? with
    | none => simp [typeChildIds, hget] at hj
    | some k =>
      cases k with
      | var _ => simp [typeChildIds, hget] at hj
      | op sym args =>
        have hmem : j ∈ args := by simpa [typeChildIds, hget] using hj
        have hji := older i sym args hget j hmem
        exact ⟨hji, lt_trans hji hilt⟩
  obtain ⟨live, hcomp⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨(List.range g.types.size).filterMap fun i =>
    if live[i]?.getD false then
      match g.types[i]? with
      | some (TyKey.var n) => some n
      | _ => none
    else none,
    by unfold collectTypeVarsFromRoots; simp [hcomp]; rfl⟩

theorem collectTypeVarsInType_complete {g : Graph} (older : TypeOrder g)
    {tyRoot : Id} (hroot : tyRoot < g.types.size) :
    ∃ vs, collectTypeVarsInType g tyRoot = some vs :=
  collectTypeVarsFromRoots_complete older (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hroot)

theorem collectTypeVarsInTerm_complete {g : Graph} {cs : Array Summary}
    (hchk : checkTerms g = some cs) {tmRoot : Id} (hroot : tmRoot < g.terms.size) :
    ∃ vs, collectTypeVarsInTerm g tmRoot = some vs := by
  obtain ⟨hHealth, hPrior⟩ := checked_healthy hchk
  have hOlder : TypeOrder g := (checkTerms_spec hchk).2.1
  have hsomeTm : (HOLNativeReachable.compute g.terms.size (termChildIds g) [tmRoot]).isSome = true := by
    apply (HOLNativeReachable.compute_accepts_iff _ _ _).mpr
    refine ⟨(· < g.terms.size), fun i hi => by
      simp only [List.mem_singleton] at hi; subst hi; exact ⟨hroot, hroot⟩, ?_⟩
    intro i hilt j hj
    have hj' : j ∈ HOLNativeInference.termChildren g i := by
      rwa [← termChildIds_eq_termChildren]
    have hji := hPrior i j hj'
    exact ⟨hji, lt_trans hji hilt⟩
  obtain ⟨liveTm, hcompTm⟩ := Option.isSome_iff_exists.mp hsomeTm
  let tyRoots := (List.range g.terms.size).flatMap fun i =>
    if liveTm[i]?.getD false then
      match g.terms[i]? with
      | some n => directTypeRoots n.key
      | none => []
    else []
  have htyLive : ∀ r ∈ tyRoots, r < g.types.size := by
    intro r hr
    simp only [tyRoots, List.mem_flatMap, List.mem_range] at hr
    obtain ⟨i, hilt, hrmem⟩ := hr
    split at hrmem
    · cases hget : g.terms[i]? with
      | none => simp [hget] at hrmem
      | some n =>
        rw [hget] at hrmem
        cases hHealth.rows i n hget with
        | free _ ty live | const _ ty live =>
          simp only [directTypeRoots, List.mem_singleton] at hrmem
          exact hrmem ▸ live
        | bound _ _ _ | app _ _ _ _ _ _ _ _ _ =>
          simp [directTypeRoots] at hrmem
        | lam dom _ ty _ fnType =>
          simp only [directTypeRoots, List.mem_singleton] at hrmem
          subst hrmem
          have hdlt := hOlder ty g.ops.fnOp _ fnType r (by simp)
          exact lt_trans hdlt (Array.getElem?_eq_some_iff.mp fnType).1
    · simp at hrmem
  obtain ⟨vs, hty⟩ := collectTypeVarsFromRoots_complete hOlder htyLive
  refine ⟨vs, ?_⟩
  unfold collectTypeVarsInTerm
  simp only [hcompTm, Option.bind_eq_bind, Option.bind_some]
  exact hty

private theorem globalTexts?_complete {ns : List Name}
    (hglobal : ∀ v ∈ ns, v.namespaceComponents = []) :
    ∃ ts, globalTexts? ns = some ts := by
  induction ns with
  | nil => exact ⟨[], rfl⟩
  | cons v rest ih =>
    rcases v with ⟨comps, comp⟩
    have hnil : comps = [] := hglobal ⟨comps, comp⟩ (List.mem_cons_self ..)
    subst hnil
    obtain ⟨ts, hts⟩ := ih (fun u hu => hglobal u (List.mem_cons_of_mem _ hu))
    exact ⟨comp :: ts, by simp [globalTexts?, hts]⟩

theorem sortedGlobalParams_complete {vs : List Name}
    (hglobal : ∀ v ∈ vs, v.namespaceComponents = []) :
    ∃ params, sortedGlobalParams vs = some params := by
  obtain ⟨ts, hts⟩ := globalTexts?_complete (ns := vs.dedup) (fun v hv =>
    hglobal v (List.mem_dedup.mp hv))
  exact ⟨(ts.mergeSort (· ≤ ·)).map Name.global, by simp [sortedGlobalParams, hts]⟩

/-! ## 3. Closed-Graph `checkTerms` Preservation & `Cache.extend` Completeness -/

theorem checkTerms_putType {g : Graph} {cs : Array Summary}
    (hchk : checkTerms g = some cs) {k : TyKey} (hok : typeKeyOK g k = true) :
    checkTerms (putType g k).1 = some cs := by
  obtain ⟨hkeys, hrun, hsz⟩ := cold_data hchk
  have hkeys' := typeKeys_put (checkTerms_spec hchk).1 hkeys hok
  have hrun' : HOLNativeTermGraph.SummaryChecker.plainRun (putType g k).1 (putType g k).1.terms.size #[] = some cs :=
    plainRun_later (putType_extends g k) g.terms.size hrun
  have hnodup : ((putType g k).1.terms.toList.map TermNode.key).Nodup :=
    (checkTerms_spec hchk).1.terms
  have hsz' : cs.size = (putType g k).1.terms.size := hsz
  simp [checkTerms, hkeys', hnodup, hrun', hsz']

theorem checkTerms_internTypeVars {g : Graph} {cs : Array Summary}
    (hchk : checkTerms g = some cs) (ns : List Name) :
    checkTerms (internTypeVars g ns).1 = some cs := by
  induction ns generalizing g with
  | nil => exact hchk
  | cons n rest ih =>
    simp only [internTypeVars]
    exact ih (checkTerms_putType hchk rfl)

theorem checkTerms_putNode_closed {g : Graph} {cs : Array Summary}
    (hchk : checkTerms g = some cs) {n : TermNode}
    (hAnn : Annotated g n) (hNeed : n.need = 0)
    (hNoLam : ∀ d b, n.key ≠ .lam d b) :
    ∃ cs', checkTerms (putNode g n).1 = some cs' := by
  unfold putNode internBy
  cases hfind : g.terms.findIdx? (fun y => decide (y.key = n.key)) with
  | some idx =>
    simpa [hfind] using ⟨cs, hchk⟩
  | none =>
    let g' : Graph := { g with terms := g.terms.push n }
    have hExt : Extends g g' := by
      have heq : (putNode g n).1 = g' := by simp [putNode, internBy, hfind, g']
      rw [← heq]
      exact putNode_extends g n
    obtain ⟨hkeys, hrun, hsz⟩ := cold_data hchk
    have hSpec := checkTerms_spec hchk
    have hnodup' : (g'.terms.toList.map TermNode.key).Nodup := by
      have hc := hSpec.1.putNode n
      simpa [putNode, internBy, hfind, g'] using hc.terms
    have hrunPrev : HOLNativeTermGraph.SummaryChecker.plainRun g' g.terms.size #[] = some cs :=
      plainRun_later hExt g.terms.size hrun
    have hrowSum : HOLNativeTermGraph.SummaryChecker.rowSummary g' cs n = some ⟨n.ty, ∅⟩ := by
      cases hAnn with
      | free name ty live =>
        simp [HOLNativeTermGraph.SummaryChecker.rowSummary, g', live]
      | const c ty live =>
        simp [HOLNativeTermGraph.SummaryChecker.rowSummary, g', live]
      | bound pos _ _ =>
        simp at hNeed
      | app f a dom cod childF childA fnType domEq live =>
        rename_i fr ar
        have hmax0 : max fr.need ar.need = 0 := hNeed
        have hfr0 : fr.need = 0 := by omega
        have har0 : ar.need = 0 := by omega
        have hclF : closedB g f = true := by simp [closedB, childF, hfr0]
        have hclA : closedB g a = true := by simp [closedB, childA, har0]
        have hfLt : f < cs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp childF).1
        have haLt : a < cs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp childA).1
        have hfGet : cs[f]? = some cs[f] := Array.getElem?_eq_getElem hfLt
        have haGet : cs[a]? = some cs[a] := Array.getElem?_eq_getElem haLt
        have hfSpec := hSpec.2.2.2 f cs[f] hfGet
        have haSpec := hSpec.2.2.2 a cs[a] haGet
        obtain ⟨fr', hfr'Read, hfr'Ty, _⟩ := hfSpec.record
        obtain ⟨ar', har'Read, har'Ty, _⟩ := haSpec.record
        have hfrEq : fr' = fr := Option.some.inj (hfr'Read.symm.trans childF)
        have harEq : ar' = ar := Option.some.inj (har'Read.symm.trans childA)
        have hcsfTy : cs[f].ty = fr.ty := by rw [← hfr'Ty, hfrEq]
        have hcsaTy : cs[a].ty = ar.ty := by rw [← har'Ty, harEq]
        have hcsfDem : cs[f].demands = ∅ := (checked_closed_iff hchk hfGet).mp hclF
        have hcsaDem : cs[a].demands = ∅ := (checked_closed_iff hchk haGet).mp hclA
        simp [HOLNativeTermGraph.SummaryChecker.rowSummary, g', hfGet, haGet, hcsfTy, hcsaTy,
          fnType, domEq, guard, hcsfDem, hcsaDem]
      | lam d b _ _ _ =>
        exact False.elim (hNoLam d b rfl)
    have hrowOK : HOLNativeTermGraph.SummaryChecker.rowOK g' n ⟨n.ty, ∅⟩ := by
      refine ⟨rfl, ?_, type_live (hAnn.later hExt), ?_⟩
      · simp [need, hNeed]
      · intro p hp; simp at hp
    have hstep : HOLNativeTermGraph.SummaryChecker.plainStep g' cs = some (cs.push ⟨n.ty, ∅⟩) := by
      have hgetEnd : g'.terms[cs.size]? = some n := by
        simp [g', hsz]
      simp [HOLNativeTermGraph.SummaryChecker.plainStep, hgetEnd, hrowSum, guard, hrowOK]
    have hfullRun : HOLNativeTermGraph.SummaryChecker.plainRun g' g'.terms.size #[] =
        some (cs.push ⟨n.ty, ∅⟩) := by
      have hszG' : g'.terms.size = g.terms.size + 1 := by simp [g']
      rw [hszG', run_add, hrunPrev]
      simp [HOLNativeTermGraph.SummaryChecker.plainRun, hstep]
    have hkeys' : checkTypeKeys g' = true := hkeys
    have hsz' : (cs.push ⟨n.ty, ∅⟩).size = g'.terms.size := by simp [g', hsz]
    refine ⟨cs.push ⟨n.ty, ∅⟩, ?_⟩
    change checkTerms g' = some (cs.push ⟨n.ty, ∅⟩)
    simp [checkTerms, hkeys', hnodup', hfullRun, hsz']

theorem cache_extend_of_checkTerms {g h : Graph} (c : Cache g) (wrote : Interns g h)
    (hchk : (checkTerms h).isSome = true) :
    ∃ c', c.extend h wrote = some c' := by
  have hmap := Cache.extend_exact c h wrote
  rw [← hmap, Option.isSome_map] at hchk
  exact Option.isSome_iff_exists.mp hchk

def closedFree {g : Graph} (h : Healthy g) (name : Name) (ty : Id) (live : ty < g.types.size) :
    NodeWrite g ⟨.free name ty, ty, 0⟩ :=
  writeNode h ⟨.free name ty, ty, 0⟩ (.free name ty live)

theorem closedFree_run {g : Graph} (h : Healthy g) (name : Name) (ty : Id)
    (live : ty < g.types.size) :
    mkFree g name ty = some ((closedFree h name ty live).graph, (closedFree h name ty live).id) := by
  simp [mkFree, live, closedFree, writeNode, guard]

private def EqSpineType (g : Graph) (eqTy : Id) : Prop :=
  ∃ ty boolTy midTy,
    ty < g.types.size ∧
    g.types[boolTy]? = some (.op g.ops.boolOp []) ∧
    g.types[midTy]? = some (.op g.ops.fnOp [ty, boolTy]) ∧
    g.types[eqTy]? = some (.op g.ops.fnOp [ty, midTy])

private theorem EqSpineType.later {g h : Graph} {eqTy : Id}
    (sp : EqSpineType g eqTy) (ext : Extends g h) : EqSpineType h eqTy := by
  obtain ⟨ty, b, m, hty, hb, hm, heq⟩ := sp
  exact ⟨ty, b, m, lt_of_lt_of_le hty ext.types_size_le,
    by simpa [ext.ops] using ext.types hb,
    by simpa [ext.ops] using ext.types hm,
    by simpa [ext.ops] using ext.types heq⟩

private theorem internBy_new_row {α β : Type} [DecidableEq β] (key : α → β) (rows : Array α) (x : α)
    {i : Nat} {r : α} (hge : rows.size ≤ i) (hread : (internBy key rows x).1[i]? = some r) :
    r = x := by
  unfold internBy at hread
  split at hread
  · dsimp only at hread
    have hlt := (Array.getElem?_eq_some_iff.mp hread).1
    omega
  · dsimp only at hread
    by_cases heq : i = rows.size
    · subst heq
      simp only [Array.getElem?_push_size] at hread
      exact (Option.some.inj hread).symm
    · have hlt : i < rows.size + 1 := by
        simpa [Array.size_push] using (Array.getElem?_eq_some_iff.mp hread).1
      omega

private theorem putType_new_row (g : Graph) (k : TyKey) {i : Id} {r : TyKey}
    (hge : g.types.size ≤ i) (hread : (putType g k).1.types[i]? = some r) :
    r = k :=
  internBy_new_row id g.types k hge hread

private theorem putNode_new_row (g : Graph) (n : TermNode) {i : Id} {r : TermNode}
    (hge : g.terms.size ≤ i) (hread : (putNode g n).1.terms[i]? = some r) :
    r = n :=
  internBy_new_row TermNode.key g.terms n hge hread

private theorem internTypeVars_new_types (g : Graph) (ns : List Name) {i : Id} {r : TyKey}
    (hge : g.types.size ≤ i) (hread : (internTypeVars g ns).1.types[i]? = some r) :
    ∃ n, r = .var n := by
  induction ns generalizing g with
  | nil =>
    simp only [internTypeVars] at hread
    have hlt := (Array.getElem?_eq_some_iff.mp hread).1
    omega
  | cons n rest ih =>
    simp only [internTypeVars] at hread
    by_cases hmid : (putType g (.var n)).1.types.size ≤ i
    · exact ih (putType g (.var n)).1 hmid hread
    · have hlt : i < (putType g (.var n)).1.types.size := Nat.lt_of_not_ge hmid
      have hread1 : (putType g (.var n)).1.types[i]? = some r := by
        have hget1 := Array.getElem?_eq_getElem hlt
        have htr := (internTypeVars_interns (putType g (.var n)).1 rest).grows.types hget1
        rw [htr] at hread
        cases Option.some.inj hread
        exact hget1
      exact ⟨n, putType_new_row g (.var n) hge hread1⟩

/-- Every row appended by `mkEq` satisfies `checkTerms`, produces a closed
Boolean equation node, adds only `boolOp` / `fnOp` type rows, and adds only
`app` or `eqConst` (with `EqSpineType`) term rows. -/
private theorem mkEq_complete {g : Graph} {cs : Array Summary}
    (hchk : checkTerms g = some cs) {i j ty : Id}
    (x : Closed g i ty) (y : Closed g j ty) :
    ∃ (out : Graph) (k boolTy : Id) (cs' : Array Summary),
      mkEq g i j = some (out, k) ∧
      Interns g out ∧
      checkTerms out = some cs' ∧
      out.types[boolTy]? = some (.op out.ops.boolOp []) ∧
      (∃ rk, out.terms[k]? = some ⟨rk, boolTy, 0⟩) ∧
      (∀ idx r, g.types.size ≤ idx → out.types[idx]? = some r →
        r = .op out.ops.boolOp [] ∨ ∃ a b, r = .op out.ops.fnOp [a, b]) ∧
      (∀ idx n, g.terms.size ≤ idx → out.terms[idx]? = some n →
        (∃ f a, n.key = .app f a) ∨
        (∃ eqTy, n.key = .const out.ops.eqConst eqTy ∧ EqSpineType out eqTy)) := by
  have hH0 := (checked_healthy hchk).1
  have htyL : typeOf? g i = some ty := by simp [typeOf?, x.row]
  have htyR : typeOf? g j = some ty := by simp [typeOf?, y.row]
  have htyLive : ty < g.types.size := x.live hH0
  -- Step 1: boolTy
  let gb := (boolTy g).1
  let b := (boolTy g).2
  have hbOk : typeKeyOK g (.op g.ops.boolOp []) = true := by
    simp [typeKeyOK, Ne.symm hH0.different]
  have hchkB : checkTerms gb = some cs := checkTerms_putType hchk hbOk
  have hHB : Healthy gb := hH0.putType _
  have extB : Extends g gb := putType_extends g _
  have hbRead : gb.types[b]? = some (.op gb.ops.boolOp []) :=
    putType_read g (.op g.ops.boolOp [])
  have hbLive : b < gb.types.size := (Array.getElem?_eq_some_iff.mp hbRead).1
  have htyLiveB : ty < gb.types.size := lt_of_lt_of_le htyLive extB.types_size_le
  -- Step 2: mkArrow gb ty b -> (gm, m)
  let wm := arrow hHB ty b
  have hmRun : mkArrow gb ty b = some (wm.graph, wm.id) := arrow_run hHB ty b htyLiveB hbLive
  have hmOk : typeKeyOK gb (.op gb.ops.fnOp [ty, b]) = true := by
    simp [typeKeyOK, htyLiveB, hbLive, hHB.different]
  have hchkM : checkTerms wm.graph = some cs := checkTerms_putType hchkB hmOk
  have extM : Extends gb wm.graph := wm.grows
  have hmRead : wm.graph.types[wm.id]? = some (.op wm.graph.ops.fnOp [ty, b]) := by
    simpa [← extM.ops] using wm.read
  have hmLive : wm.id < wm.graph.types.size := wm.live
  have htyLiveM : ty < wm.graph.types.size := lt_of_lt_of_le htyLiveB extM.types_size_le
  -- Step 3: mkArrow wm.graph ty wm.id -> (gf, f)
  let wf := arrow wm.healthy ty wm.id
  have hfRun : mkArrow wm.graph ty wm.id = some (wf.graph, wf.id) :=
    arrow_run wm.healthy ty wm.id htyLiveM hmLive
  have hfOk : typeKeyOK wm.graph (.op wm.graph.ops.fnOp [ty, wm.id]) = true := by
    simp [typeKeyOK, htyLiveM, hmLive, wm.healthy.different]
  have hchkF : checkTerms wf.graph = some cs := checkTerms_putType hchkM hfOk
  have extF : Extends wm.graph wf.graph := wf.grows
  have hfRead : wf.graph.types[wf.id]? = some (.op wf.graph.ops.fnOp [ty, wm.id]) := by
    simpa [← extF.ops] using wf.read
  have hfLive : wf.id < wf.graph.types.size := wf.live
  -- Step 4: mkConst wf.graph eqConst wf.id -> (gc, c)
  let wc := closedConst wf.healthy wf.graph.ops.eqConst wf.id hfLive
  have hcRun : mkConst wf.graph wf.graph.ops.eqConst wf.id = some (wc.graph, wc.id) :=
    closedConst_run wf.healthy wf.graph.ops.eqConst wf.id hfLive
  obtain ⟨csC, hchkC⟩ := checkTerms_putNode_closed hchkF
    (.const wf.graph.ops.eqConst wf.id hfLive) rfl (by intro d b h; cases h)
  have extC : Extends wf.graph wc.graph := wc.grows
  have extGC : Extends g wc.graph := ((extB.trans extM).trans extF).trans extC
  -- Step 5: mkApp wc.graph wc.id i -> (gh, half)
  have hfReadC : wc.graph.types[wf.id]? = some (.op wc.graph.ops.fnOp [ty, wm.id]) := by
    simpa [← extC.ops] using extC.types hfRead
  have hmLiveC : wm.id < wc.graph.types.size :=
    lt_of_lt_of_le hmLive (extF.trans extC).types_size_le
  let wh := closedApp wc.healthy (Closed.mk _ wc.read) (x.later extGC) hfReadC hmLiveC
  have hhRun : mkApp wc.graph wc.id i = some (wh.graph, wh.id) :=
    closedApp_run wc.healthy (Closed.mk _ wc.read) (x.later extGC) hfReadC hmLiveC
  obtain ⟨csH, hchkH⟩ := checkTerms_putNode_closed hchkC
    (.app wc.id i ty wm.id wc.read (x.later extGC).row hfReadC rfl hmLiveC)
    rfl (by intro d b h; cases h)
  have extH : Extends wc.graph wh.graph := wh.grows
  have extGH : Extends g wh.graph := extGC.trans extH
  -- Step 6: mkApp wh.graph wh.id j -> (gr, root)
  have hmReadH : wh.graph.types[wm.id]? = some (.op wh.graph.ops.fnOp [ty, b]) := by
    simpa [← ((extF.trans extC).trans extH).ops] using ((extF.trans extC).trans extH).types hmRead
  have hbLiveH : b < wh.graph.types.size :=
    lt_of_lt_of_le hbLive (((extM.trans extF).trans extC).trans extH).types_size_le
  let wr := closedApp wh.healthy (Closed.mk _ wh.read) (y.later extGH) hmReadH hbLiveH
  have hrRun : mkApp wh.graph wh.id j = some (wr.graph, wr.id) :=
    closedApp_run wh.healthy (Closed.mk _ wh.read) (y.later extGH) hmReadH hbLiveH
  obtain ⟨csR, hchkR⟩ := checkTerms_putNode_closed hchkH
    (.app wh.id j ty b wh.read (y.later extGH).row hmReadH rfl hbLiveH)
    rfl (by intro d b h; cases h)
  have extR : Extends wh.graph wr.graph := wr.grows
  have extGR : Extends g wr.graph := extGH.trans extR
  have hmkEq : mkEq g i j = some (wr.graph, wr.id) := by
    simp [mkEq, htyL, htyR, guard, gb, b, hmRun, hfRun, hcRun, hhRun, hrRun]
  have hIntern : Interns g wr.graph := intern_mkEq hmkEq
  have hbReadR : wr.graph.types[b]? = some (.op wr.graph.ops.boolOp []) := by
    have e := (((extM.trans extF).trans extC).trans extH).trans extR
    simpa [← e.ops] using e.types hbRead
  have hmReadR : wr.graph.types[wm.id]? = some (.op wr.graph.ops.fnOp [ty, b]) := by
    have e := ((extF.trans extC).trans extH).trans extR
    simpa [← e.ops] using e.types hmRead
  have hfReadR : wr.graph.types[wf.id]? = some (.op wr.graph.ops.fnOp [ty, wm.id]) := by
    have e := (extC.trans extH).trans extR
    simpa [← e.ops] using e.types hfRead
  have hSpine : EqSpineType wr.graph wf.id :=
    ⟨ty, b, wm.id, lt_of_lt_of_le htyLive extGR.types_size_le, hbReadR, hmReadR, hfReadR⟩
  have hTypesSame : wr.graph.types = wf.graph.types := rfl
  have hNewTypes : ∀ idx r, g.types.size ≤ idx → wr.graph.types[idx]? = some r →
      r = .op wr.graph.ops.boolOp [] ∨ ∃ a1 a2, r = .op wr.graph.ops.fnOp [a1, a2] := by
    intro idx r hge hread
    rw [hTypesSame] at hread
    by_cases h1 : wm.graph.types.size ≤ idx
    · have hr := putType_new_row wm.graph (.op wm.graph.ops.fnOp [ty, wm.id]) h1 hread
      right; exact ⟨ty, wm.id, by simpa [← extGR.ops, ← (extB.trans extM).ops] using hr⟩
    · have hltM := Nat.lt_of_not_ge h1
      have hreadM : wm.graph.types[idx]? = some r := by
        have hget := Array.getElem?_eq_getElem hltM
        rw [extF.types hget] at hread; cases Option.some.inj hread; exact hget
      by_cases h2 : gb.types.size ≤ idx
      · have hr := putType_new_row gb (.op gb.ops.fnOp [ty, b]) h2 hreadM
        right; exact ⟨ty, b, by simpa [← extGR.ops, ← extB.ops] using hr⟩
      · have hltB := Nat.lt_of_not_ge h2
        have hreadB : gb.types[idx]? = some r := by
          have hget := Array.getElem?_eq_getElem hltB
          rw [extM.types hget] at hreadM; cases Option.some.inj hreadM; exact hget
        have hr := putType_new_row g (.op g.ops.boolOp []) hge hreadB
        left; simpa [← extGR.ops] using hr
  have hTermsSameF : wf.graph.terms = g.terms := rfl
  have hNewTerms : ∀ idx n, g.terms.size ≤ idx → wr.graph.terms[idx]? = some n →
      (∃ f a, n.key = .app f a) ∨
      (∃ eqTy, n.key = .const wr.graph.ops.eqConst eqTy ∧ EqSpineType wr.graph eqTy) := by
    intro idx n hge hread
    by_cases h1 : wh.graph.terms.size ≤ idx
    · have hn := putNode_new_row wh.graph _ h1 hread
      left; exact ⟨wh.id, j, by rw [hn]⟩
    · have hltH := Nat.lt_of_not_ge h1
      have hreadH : wh.graph.terms[idx]? = some n := by
        have hget := Array.getElem?_eq_getElem hltH
        rw [extR.terms hget] at hread; cases Option.some.inj hread; exact hget
      by_cases h2 : wc.graph.terms.size ≤ idx
      · have hn := putNode_new_row wc.graph _ h2 hreadH
        left; exact ⟨wc.id, i, by rw [hn]⟩
      · have hltC := Nat.lt_of_not_ge h2
        have hreadC : wc.graph.terms[idx]? = some n := by
          have hget := Array.getElem?_eq_getElem hltC
          rw [extH.terms hget] at hreadH; cases Option.some.inj hreadH; exact hget
        have hn := putNode_new_row wf.graph _ (hTermsSameF ▸ hge) hreadC
        right
        refine ⟨wf.id, ?_, hSpine⟩
        have hops : wf.graph.ops = wr.graph.ops := (extC.trans (extH.trans extR)).ops
        simp [hn, hops]
  exact ⟨wr.graph, wr.id, b, csR, hmkEq, hIntern, hchkR, hbReadR, ⟨_, wr.read⟩,
    hNewTypes, hNewTerms⟩

/-! ## 4. Uniform New-Row Licensing Invariant & Constant Definition Completeness -/

private structure AllowedRows (reg : Registry) (nt nv : Id) (g : Graph) : Prop where
  types : ∀ i r, nt ≤ i → g.types[i]? = some r → typeLicensed reg r = true
  terms : ∀ i n, nv ≤ i → g.terms[i]? = some n →
    (∀ c ty, n.key ≠ .const c ty) ∨
    (∃ c ty, n.key = .const c ty ∧ reg.schemes[c]? = some ty ∧ ty < g.types.size) ∨
    (∃ eqTy, n.key = .const g.ops.eqConst eqTy ∧ EqSpineType g eqTy)

private theorem AllowedRows.refl (reg : Registry) (g : Graph) :
    AllowedRows reg g.types.size g.terms.size g where
  types := fun _ _ hge hread =>
    False.elim (Nat.not_lt.mpr hge (Array.getElem?_eq_some_iff.mp hread).1)
  terms := fun _ _ hge hread =>
    False.elim (Nat.not_lt.mpr hge (Array.getElem?_eq_some_iff.mp hread).1)

private theorem AllowedRows.term_later {reg : Registry} {g h : Graph} {n : TermNode}
    (ext : Extends g h)
    (ok : (∀ c ty, n.key ≠ .const c ty) ∨
      (∃ c ty, n.key = .const c ty ∧ reg.schemes[c]? = some ty ∧ ty < g.types.size) ∨
      (∃ eqTy, n.key = .const g.ops.eqConst eqTy ∧ EqSpineType g eqTy)) :
    (∀ c ty, n.key ≠ .const c ty) ∨
    (∃ c ty, n.key = .const c ty ∧ reg.schemes[c]? = some ty ∧ ty < h.types.size) ∨
    (∃ eqTy, n.key = .const h.ops.eqConst eqTy ∧ EqSpineType h eqTy) := by
  rcases ok with hnc | ⟨c, ty, hk, hs, hlt⟩ | ⟨eqTy, hk, hsp⟩
  · exact Or.inl hnc
  · exact Or.inr (Or.inl ⟨c, ty, hk, hs, lt_of_lt_of_le hlt ext.types_size_le⟩)
  · exact Or.inr (Or.inr ⟨eqTy, by simpa [← ext.ops] using hk, hsp.later ext⟩)

private theorem AllowedRows.putType_step {reg : Registry} {nt nv : Id} {g : Graph}
    (al : AllowedRows reg nt nv g) {k : TyKey} (hlic : typeLicensed reg k = true) :
    AllowedRows reg nt nv (putType g k).1 := by
  have ext : Extends g (putType g k).1 := putType_extends g k
  refine ⟨?_, ?_⟩
  · intro i r hge hread
    by_cases hnew : g.types.size ≤ i
    · rw [putType_new_row g k hnew hread]; exact hlic
    · have hlt := Nat.lt_of_not_ge hnew
      have hget := Array.getElem?_eq_getElem hlt
      rw [ext.types hget] at hread
      cases Option.some.inj hread
      exact al.types i _ hge hget
  · intro i n hge hread
    exact AllowedRows.term_later ext (al.terms i n hge hread)

private theorem AllowedRows.internTypeVars_step {reg : Registry} {nt nv : Id} {g : Graph}
    (al : AllowedRows reg nt nv g) (ns : List Name) :
    AllowedRows reg nt nv (internTypeVars g ns).1 := by
  induction ns generalizing g with
  | nil => exact al
  | cons n rest ih =>
    simp only [internTypeVars]
    exact ih (al.putType_step rfl)

private theorem AllowedRows.putNode_nonConst {reg : Registry} {nt nv : Id} {g : Graph}
    (al : AllowedRows reg nt nv g) {n : TermNode} (hnc : ∀ c ty, n.key ≠ .const c ty) :
    AllowedRows reg nt nv (putNode g n).1 := by
  have ext : Extends g (putNode g n).1 := putNode_extends g n
  refine ⟨al.types, ?_⟩
  intro i m hge hread
  by_cases hnew : g.terms.size ≤ i
  · rw [putNode_new_row g n hnew hread]; exact Or.inl hnc
  · have hlt := Nat.lt_of_not_ge hnew
    have hget := Array.getElem?_eq_getElem hlt
    rw [ext.terms hget] at hread
    cases Option.some.inj hread
    exact AllowedRows.term_later ext (al.terms i _ hge hget)

private theorem AllowedRows.putNode_constRefl {reg : Registry} {nt nv : Id} {g : Graph}
    (al : AllowedRows reg nt nv g) {c ty : Id}
    (hsch : reg.schemes[c]? = some ty) (hltTy : ty < g.types.size) :
    AllowedRows reg nt nv (putNode g ⟨.const c ty, ty, 0⟩).1 := by
  have ext : Extends g (putNode g ⟨.const c ty, ty, 0⟩).1 := putNode_extends g _
  refine ⟨al.types, ?_⟩
  intro i m hge hread
  by_cases hnew : g.terms.size ≤ i
  · rw [putNode_new_row g _ hnew hread]
    exact Or.inr (Or.inl ⟨c, ty, rfl, hsch, hltTy⟩)
  · have hlt := Nat.lt_of_not_ge hnew
    have hget := Array.getElem?_eq_getElem hlt
    rw [ext.terms hget] at hread
    cases Option.some.inj hread
    exact AllowedRows.term_later ext (al.terms i _ hge hget)

private theorem AllowedRows.mkEq_step {reg : Registry} {nt nv : Id} {g out : Graph}
    (al : AllowedRows reg nt nv g) (ext : Extends g out) (core : CoreBuiltins reg out)
    (hNewTypes : ∀ idx r, g.types.size ≤ idx → out.types[idx]? = some r →
      r = .op out.ops.boolOp [] ∨ ∃ a b, r = .op out.ops.fnOp [a, b])
    (hNewTerms : ∀ idx n, g.terms.size ≤ idx → out.terms[idx]? = some n →
      (∃ f a, n.key = .app f a) ∨
      (∃ eqTy, n.key = .const out.ops.eqConst eqTy ∧ EqSpineType out eqTy)) :
    AllowedRows reg nt nv out := by
  refine ⟨?_, ?_⟩
  · intro i r hge hread
    by_cases hnew : g.types.size ≤ i
    · rcases hNewTypes i r hnew hread with rfl | ⟨a, b, rfl⟩
      · simp [typeLicensed, core.boolArity]
      · simp [typeLicensed, core.fnArity]
    · have hlt := Nat.lt_of_not_ge hnew
      have hget := Array.getElem?_eq_getElem hlt
      rw [ext.types hget] at hread
      cases Option.some.inj hread
      exact al.types i _ hge hget
  · intro i n hge hread
    by_cases hnew : g.terms.size ≤ i
    · rcases hNewTerms i n hnew hread with ⟨f, a, hk⟩ | ⟨eqTy, hk, hsp⟩
      · exact Or.inl (by intro c ty h; rw [hk] at h; cases h)
      · exact Or.inr (Or.inr ⟨eqTy, hk, hsp⟩)
    · have hlt := Nat.lt_of_not_ge hnew
      have hget := Array.getElem?_eq_getElem hlt
      rw [ext.terms hget] at hread
      cases Option.some.inj hread
      exact AllowedRows.term_later ext (al.terms i _ hge hget)

private theorem AllowedRows.to_licensedSince {reg : Registry} {nt nv : Id} {h : Graph}
    {cs : Array Summary}
    (al : AllowedRows reg nt nv h)
    (hnt : nt ≤ h.types.size) (hnv : nv ≤ h.terms.size)
    (hchk : checkTerms h = some cs) (core : CoreBuiltins reg h) :
    licensedSince reg nt nv h = true := by
  obtain ⟨hCanon, hOlder, _, _⟩ := checkTerms_spec hchk
  simp only [licensedSince, Bool.and_eq_true, segment_iff]
  refine ⟨⟨hnt, ?_⟩, ⟨hnv, ?_⟩⟩
  · intro i hlo hhi
    have hget := Array.getElem?_eq_getElem (xs := h.types) hhi
    simp only [hget, Option.any_some]
    exact al.types i _ hlo hget
  · intro i hlo hhi
    have hget := Array.getElem?_eq_getElem (xs := h.terms) hhi
    simp only [hget, Option.any_some]
    rcases al.terms i _ hlo hget with hnc | ⟨c, ty, hk, hsch, htyLt⟩ | ⟨eqTy, hk, hsp⟩
    · cases hk' : h.terms[i].key with
      | const c ty => exact False.elim (hnc c ty hk')
      | free _ _ | bound _ _ | app _ _ | lam _ _ => simp [termLicensed, hk']
    · simp only [termLicensed, hk, hsch, Option.any_some]
      exact matchType_refl hCanon hOlder htyLt
    · obtain ⟨ty, boolTy, midTy, htyLt, hb, hm, heq⟩ := hsp
      have hlic := matchType_eqSchema hOlder core.eqSchema htyLt hb hm heq
      simpa [termLicensed, hk] using hlic

private theorem resultOpt_eq_some {α : Type*} {action : Option α} {x : α}
    (h : action = some x) : resultOpt action = some ⟨x, h⟩ := by
  subst h; rfl

private theorem namedAt_has_row {τ : Id → Ty} {κ : Id → Const} {g : Graph}
    {i : Id} {s : SourceTerm} (h : NamedAt τ κ g i s) :
    ∃ node, g.named[i]? = some node := by
  cases h with
  | var r _ | const r _ | app r _ _ | abs r _ _ => exact ⟨_, r⟩

/-- Pure native execution completeness for conservative constant definitions:
from an independently accepted `admitConstantInTheory` result, a represented
named body `NamedAt`, synchronized table/decoding/licensing invariants, and
`CoreBuiltins`, constructs an actual `installConstant` output without assuming
the native install already succeeded and without any cold re-audit oracle. -/
theorem installConstant_exec
    {dt : DeclTable} {ctx : TheoryContext} {g : Graph} {c : Cache g}
    {ops : Id → TypeOp} {consts : Id → Const}
    {witnesses : InstanceWitnesses} {name : Name} {bodySource : SourceTerm}
    {res : ContextConstantDefinitionResult}
    (hAdm : admitConstantInTheory ctx witnesses name bodySource = some res)
    {bodyNamed : Id}
    (hNamed : NamedAt (c.symbols ops consts).type consts g bodyNamed bodySource)
    (dec : DecodesTypes (c.symbols ops consts) g)
    (sync : TableSync dt ctx g ops consts (c.symbols ops consts).type)
    (core : CoreBuiltins dt.registry g)
    (origin : Origin) :
    ∃ out : ConstantInstallResult dt c,
      installConstant dt c name bodyNamed origin = some out ∧
      CoreBuiltins out.declTable.registry out.graph := by
  let w := c.symbols ops consts
  have hSpec := checkTerms_spec c.checked
  have hOlder : TypeOrder g := hSpec.2.1
  have hHealth := (checked_healthy c.checked).1
  have hFaithful : FaithfulTypes g w.type :=
    dec.model.injective_on_rows hSpec.1 hOlder sync.opInjective
  -- Unpack independent admission facts
  have hAdmSome : ConstantInTheoryAdmissible ctx witnesses name bodySource :=
    (admitConstantInTheory_isSome_iff ctx witnesses name bodySource).mp
      (Option.isSome_iff_exists.mpr ⟨res, hAdm⟩)
  obtain ⟨bodyCanon0, _, _, hNameFreshCtx, bodyCanon, hSrcChk, hNoFree, hTvSub⟩ := hAdmSome
  have hBodyTermEq : bodyCanon.term = bodySource.toDB [] :=
    ((SourceTerm.check_eq_some_iff bodySource bodyCanon).mp hSrcChk).symm
  -- Locate named row & equate SourceTerm via namedAt_unique
  obtain ⟨bodyNode, hBodyNamed⟩ := namedAt_has_row hNamed
  obtain ⟨bodySource', hNamed', hTermAt'⟩ := c.names w.type consts hFaithful bodyNamed bodyNode hBodyNamed
  have hSrcEq : bodySource' = bodySource := namedAt_unique hNamed' hNamed
  subst hSrcEq
  have hBodyHasTerm : HasTerm w g bodyNode.term bodyCanon := by
    simpa [HasTerm, w, Cache.symbols, hBodyTermEq] using hTermAt'
  have hClosedBody : closedB g bodyNode.term = true :=
    closedB_of_canonical c.checked hBodyHasTerm
  obtain ⟨bodyRow, hBodyRow, hBodyNeed0⟩ := (Option.any_eq_true _ _).mp hClosedBody
  have hBodyNeed : bodyRow.need = 0 := by simpa [beq_iff_eq] using hBodyNeed0
  have hBodyTyLive : bodyRow.ty < g.types.size := type_live (hHealth.rows bodyNode.term bodyRow hBodyRow)
  obtain ⟨bodyDB, hBodyLoc, hBodyInfer⟩ :=
    checkTerms_closed c.checked hBodyRow hClosedBody ops w.type consts dec.model dec.fnName
  have hBodyDBEq : bodyDB = bodyCanon.term := hBodyLoc.raw.unique hBodyHasTerm
  have hBodyTyVal : w.type bodyRow.ty = bodyCanon.ty :=
    Option.some.inj (hBodyInfer.symm.trans (hBodyDBEq ▸ bodyCanon.checked))
  -- Prove all native guards
  have hFresh : dt.constNameFresh name = true :=
    TableSync.constNameFresh_of_not_mem sync hNameFreshCtx
  have hBoolLt : g.ops.boolOp < dt.registry.arities.size := core.boolOp_lt
  have hFnLt : g.ops.fnOp < dt.registry.arities.size := core.fnOp_lt
  have hEqLt : g.ops.eqConst < dt.registry.schemes.size := core.eqConst_lt
  have hNoFreeB : termHasNoFreeVars g bodyNode.term = true :=
    termHasNoFreeVars_complete c.checked hBodyHasTerm hNoFree
  have hBodyLt : bodyNode.term < g.terms.size := (Array.getElem?_eq_some_iff.mp hBodyRow).1
  obtain ⟨bodyTvs, hBodyTvs⟩ := collectTypeVarsInTerm_complete c.checked hBodyLt
  obtain ⟨tyTvs, hTyTvs⟩ := collectTypeVarsInType_complete hOlder hBodyTyLive
  have hBodyTvsEq : bodyTvs.toFinset = bodyCanon.term.typeVariables :=
    collectTypeVarsInTerm_exact dec.model hBodyHasTerm hBodyTvs
  have hTyTvsEq : tyTvs.toFinset = bodyCanon.ty.typeVariables := by
    rw [← hBodyTyVal]
    exact collectTypeVarsInType_exact dec.model hTyTvs
  have hTvGuard : bodyTvs.all (fun v => tyTvs.contains v) = true := by
    apply List.all_eq_true.mpr
    intro v hv
    have hv1 : v ∈ bodyCanon.term.typeVariables := hBodyTvsEq ▸ List.mem_toFinset.mpr hv
    have hv2 : v ∈ bodyCanon.ty.typeVariables := hTvSub hv1
    have hv3 : v ∈ tyTvs := List.mem_toFinset.mp (hTyTvsEq ▸ hv2)
    exact List.contains_iff_mem.mpr hv3
  -- Execute allocations: mkConst -> mkEq -> Cache.extend -> licensedSince
  let constId := dt.registry.schemes.size
  let dt' := dt.addConstant name bodyRow.ty
  let wc := closedConst hHealth constId bodyRow.ty hBodyTyLive
  have h1 : mkConst g constId bodyRow.ty = some (wc.graph, wc.id) :=
    closedConst_run hHealth constId bodyRow.ty hBodyTyLive
  obtain ⟨cs1, hchk1⟩ := checkTerms_putNode_closed c.checked
    (.const constId bodyRow.ty hBodyTyLive) rfl (by intro d b h; cases h)
  have hClosedBody0 : Closed g bodyNode.term bodyRow.ty :=
    ⟨bodyRow.key, by rcases bodyRow with ⟨bk, bty, bnd⟩; simp only at hBodyNeed; subst hBodyNeed; exact hBodyRow⟩
  obtain ⟨g2, eqId, _, cs2, h2, hInt2, hchk2, _, _, hNewTypes2, hNewTerms2⟩ :=
    mkEq_complete hchk1 (Closed.mk _ wc.read) (hClosedBody0.later wc.grows)
  have wrote : Interns g g2 := (intern_mkConst h1).trans (intern_mkEq h2)
  obtain ⟨c2, hc2⟩ := cache_extend_of_checkTerms c wrote (Option.isSome_iff_exists.mpr ⟨cs2, hchk2⟩)
  have hCore2 : CoreBuiltins dt'.registry g2 := core.mono_constant name bodyRow.ty wrote.grows
  have hDt'Const : dt'.registry.schemes[constId]? = some bodyRow.ty := by
    simp [dt', DeclTable.addConstant, constId]
  have hAl0 : AllowedRows dt'.registry g.types.size g.terms.size g := AllowedRows.refl dt'.registry g
  have hAl1 : AllowedRows dt'.registry g.types.size g.terms.size wc.graph :=
    hAl0.putNode_constRefl hDt'Const hBodyTyLive
  have hAl2 : AllowedRows dt'.registry g.types.size g.terms.size g2 :=
    hAl1.mkEq_step hInt2.grows hCore2 hNewTypes2 hNewTerms2
  have hlic : licensedSince dt'.registry g.types.size g.terms.size g2 = true :=
    hAl2.to_licensedSince wrote.grows.types_size_le wrote.grows.terms_size_le hchk2 hCore2
  let out : ConstantInstallResult dt c :=
    { declTable := dt'
      graph := g2
      cache := c2
      grows := wrote
      constId := constId
      constTermId := wc.id
      eqId := eqId
      parts := ⟨[], eqId, []⟩
      event := .constantDef name bodyNamed constId eqId origin
      licensed := hlic
      parts_eq := rfl }
  have h2' : mkEq wc.graph wc.id bodyNode.term = some (g2, eqId) := h2
  refine ⟨out, ?_, hCore2⟩
  unfold installConstant
  simp only [sync.aligned, hFresh, hBoolLt, hFnLt, hEqLt, decide_true, Bool.and_self,
    guard, ite_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    hBodyNamed, hBodyRow, hClosedBody, hNoFreeB, hBodyTvs, hTyTvs, hTvGuard,
    resultOpt_eq_some h1, resultOpt_eq_some h2', hc2, hlic, dite_true, out, dt', constId]

/-- Full round-trip completeness for conservative constant definitions:
from an independently accepted `admitConstantInTheory` result and independently
represented named body `NamedAt`, constructs an actual native `installConstant`
execution AND proves all registered post-state guarantees for the caller's exact
`res` (plus `CoreBuiltins` preservation). -/
theorem installConstant_complete
    {dt : DeclTable} {ctx : TheoryContext} {g : Graph} {c : Cache g} {grants : Array Id}
    {ops : Id → TypeOp} {consts : Id → Const}
    {witnesses : InstanceWitnesses} {name : Name} {bodySource : SourceTerm}
    {res : ContextConstantDefinitionResult}
    (hAdm : admitConstantInTheory ctx witnesses name bodySource = some res)
    {bodyNamed : Id}
    (hNamed : NamedAt (c.symbols ops consts).type consts g bodyNamed bodySource)
    (dec : DecodesTypes (c.symbols ops consts) g)
    (sync : TableSync dt ctx g ops consts (c.symbols ops consts).type)
    (lic : GraphLicensed dt.registry ctx.signature g ops consts (c.symbols ops consts).type)
    (core : CoreBuiltins dt.registry g)
    (origin : Origin)
    (policy : AxiomPolicy) [DecidablePred policy] (regCache : Array Theorem) :
    ∃ (out : ConstantInstallResult dt c) (witnesses' : InstanceWitnesses),
      let consts' := updateFresh consts out.constId res.output.constant
      let w' := out.cache.symbols ops consts'
      installConstant dt c name bodyNamed origin = some out ∧
      CoreBuiltins out.declTable.registry out.graph ∧
      admitConstantInTheory ctx witnesses' name bodySource = some res ∧
      ProofExecution.Registered.Command.check policy ctx regCache
        (.constant origin name bodySource witnesses') =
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
  obtain ⟨out, hExec, hCore'⟩ := installConstant_exec hAdm hNamed dec sync core origin
  obtain ⟨witnesses', bodySource', res', hNamed', hAdm', hCheck, hDerives,
    hRep, hSync', hDec', hLic', hTrans⟩ :=
    installConstant_sound hExec dec sync lic policy regCache
  have hSrcEq : bodySource' = bodySource := namedAt_unique hNamed' hNamed
  subst hSrcEq
  have hResEq : res' = res := admitConstantInTheory_unique hAdm' hAdm
  subst hResEq
  exact ⟨out, witnesses', hExec, hCore', hAdm', hCheck, hDerives, hRep, hSync', hDec', hLic', hTrans⟩

/-! ## 5. Type Definition Completeness (`installType_exec` & `installType_complete`) -/

private theorem unique_type_idx {g : Graph} (canon : Canonical g) {i j : Id} {k : TyKey}
    (hi : g.types[i]? = some k) (hj : g.types[j]? = some k) : i = j := by
  have ra : g.types.toList[i]? = some k := by simpa using hi
  have rb : g.types.toList[j]? = some k := by simpa using hj
  obtain ⟨li, ha⟩ := List.getElem?_eq_some_iff.mp ra
  obtain ⟨lj, hb⟩ := List.getElem?_eq_some_iff.mp rb
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim (canon.types.rel_getElem_of_lt li lj hlt (ha.trans hb.symm))
  · exact heq
  · exact False.elim (canon.types.rel_getElem_of_lt lj li hgt (hb.trans ha.symm))

private theorem decode_bool_ty {g : Graph} {w : Symbols}
    (dec : DecodesTypes w g) (opInj : Function.Injective w.operator)
    {i : Id} (hilt : i < g.types.size) (hval : w.type i = Ty.bool) :
    g.types[i]? = some (.op g.ops.boolOp []) := by
  have hget : g.types[i]? = some g.types[i] := Array.getElem?_eq_getElem hilt
  cases hk : g.types[i] with
  | var n =>
    rw [hk] at hget
    have h1 := dec.model i (.var n) hget
    rw [h1] at hval
    cases hval
  | op sym args =>
    rw [hk] at hget
    have h1 := dec.model i (.op sym args) hget
    rw [h1] at hval
    simp only [Ty.bool, Ty.op.injEq] at hval
    have hsym : sym = g.ops.boolOp := opInj (hval.1.trans dec.boolName.symm)
    have hargs : args = [] := List.map_eq_nil_iff.mp hval.2
    rw [hsym, hargs] at hget
    exact hget

private theorem decode_fn_ty {g : Graph} {w : Symbols}
    (dec : DecodesTypes w g) (opInj : Function.Injective w.operator) (older : TypeOrder g)
    {i : Id} (hilt : i < g.types.size) {dom cod : Ty}
    (hval : w.type i = Ty.function dom cod) :
    ∃ d cId, g.types[i]? = some (.op g.ops.fnOp [d, cId]) ∧
      d < g.types.size ∧ cId < g.types.size ∧ w.type d = dom ∧ w.type cId = cod := by
  have hget : g.types[i]? = some g.types[i] := Array.getElem?_eq_getElem hilt
  cases hk : g.types[i] with
  | var n =>
    rw [hk] at hget
    have h1 := dec.model i (.var n) hget
    rw [h1] at hval
    cases hval
  | op sym args =>
    rw [hk] at hget
    have h1 := dec.model i (.op sym args) hget
    rw [h1] at hval
    simp only [Ty.function, Ty.op.injEq] at hval
    have hsym : sym = g.ops.fnOp := opInj (hval.1.trans dec.fnName.symm)
    cases args with
    | nil => simp at hval
    | cons d rest =>
      cases rest with
      | nil => simp at hval
      | cons cId tail =>
        cases tail with
        | cons _ _ => simp at hval
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hval
          rw [hsym] at hget
          have hdLt := lt_trans (older i g.ops.fnOp [d, cId] hget d (by simp)) hilt
          have hcLt := lt_trans (older i g.ops.fnOp [d, cId] hget cId (by simp)) hilt
          exact ⟨d, cId, hget, hdLt, hcLt, hval.2.1, hval.2.2⟩

private theorem ty_eq_function_of_destFunction {t dom cod : Ty}
    (h : t.destFunction? = some (dom, cod)) : t = Ty.function dom cod := by
  cases t with
  | var _ => simp [Ty.destFunction?] at h
  | op sym args =>
    cases args with
    | nil => simp [Ty.destFunction?] at h
    | cons a r1 =>
      cases r1 with
      | nil => simp [Ty.destFunction?] at h
      | cons b r2 =>
        cases r2 with
        | cons _ _ => simp [Ty.destFunction?] at h
        | nil =>
          simp only [Ty.destFunction?] at h
          split at h
          · rename_i hfn
            cases Option.some.inj h
            have hsym : sym = TypeOp.function := by simpa [beq_iff_eq] using hfn
            subst hsym
            rfl
          · contradiction

private theorem forall2_to_all_lt {g : Graph} {ns : List Name} {ids : List Id}
    (h : List.Forall₂ (fun n i => g.types[i]? = some (.var n)) ns ids) :
    ∀ p ∈ ids, p < g.types.size := by
  induction h with
  | nil => intro p hp; simp at hp
  | cons head _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact (Array.getElem?_eq_some_iff.mp head).1
    · exact ih p hrest

private theorem bind_guard_true {α : Type} {p : Prop} [Decidable p]
    (hp : p) (f : Unit → Option α) : ((guard p : Option Unit) >>= f) = f () := by
  simp [guard, hp]

private theorem bind_some_fn {α β : Type} {x : Option α} {a : α}
    (hx : x = some a) (f : α → Option β) : (x >>= f) = f a := by
  rw [hx]; rfl

private theorem installType_pack
    {dt : DeclTable} {g : Graph} {c : Cache g}
    {typeName absName repName : Name} {typeParams : List Name}
    {predNamed witnessSlot : Id} {witnessParts : Parts} {origin : Origin}
    {conclTy predId witId : Id} {predNode : NamedNode} {witRow predRow : TermNode}
    {boolTyId : Id} {predTvs expectedParams : List Name}
    {g2 : Graph} {absCarrierId : Id} {g3 : Graph} {absFnTyId : Id}
    {g4 : Graph} {repFnTyId : Id} {g5 : Graph} {absConstId : Id}
    {g6 : Graph} {repConstId : Id} {g7 : Graph} {varAId : Id}
    {g8 : Graph} {varRId : Id} {g9 : Graph} {repAId : Id}
    {g10 : Graph} {absRepAId : Id} {g11 : Graph} {eq1Id : Id}
    {g12 : Graph} {absRId : Id} {g13 : Graph} {repAbsRId : Id}
    {g14 : Graph} {innerEqId : Id} {g15 : Graph} {pRId : Id}
    {g16 : Graph} {eq2Id : Id} {c16 : Cache g16}
    (hAligned : dt.aligned = true)
    (hTypeFresh : dt.typeNameFresh typeName = true)
    (hAbsFresh : dt.constNameFresh absName = true)
    (hRepFresh : dt.constNameFresh repName = true)
    (hAbsNeRep : absName ≠ repName)
    (hWitHypsEmpty : witnessParts.hypotheses = [])
    (hConclBool : isBoolean g witnessParts.conclusion = true)
    (hConclRow : g.terms[witnessParts.conclusion]? = some ⟨.app predId witId, conclTy, 0⟩)
    (hPredNamed : g.named[predNamed]? = some predNode)
    (hPredNodeTerm : predNode.term = predId)
    (hClosedPred : closedB g predId = true)
    (hClosedWit : closedB g witId = true)
    (hNoFreePred : termHasNoFreeVars g predId = true)
    (hWitRow : g.terms[witId]? = some witRow)
    (hPredRow : g.terms[predId]? = some predRow)
    (hPredTy : g.types[predRow.ty]? = some (.op g.ops.fnOp [witRow.ty, boolTyId]))
    (hBoolTy : g.types[boolTyId]? = some (.op g.ops.boolOp []))
    (hPredTvs : collectTypeVarsInTerm g predId = some predTvs)
    (hExpParams : sortedGlobalParams predTvs = some expectedParams)
    (hParamsEq : typeParams = expectedParams)
    (hBoolLt : g.ops.boolOp < dt.registry.arities.size)
    (hFnLt : g.ops.fnOp < dt.registry.arities.size)
    (hEqLt : g.ops.eqConst < dt.registry.schemes.size)
    (h2 : mkType (internTypeVars g typeParams).1
      (.op dt.registry.arities.size (internTypeVars g typeParams).2) = some (g2, absCarrierId))
    (h3 : mkArrow g2 witRow.ty absCarrierId = some (g3, absFnTyId))
    (h4 : mkArrow g3 absCarrierId witRow.ty = some (g4, repFnTyId))
    (h5 : mkConst g4 dt.registry.schemes.size absFnTyId = some (g5, absConstId))
    (h6 : mkConst g5 (dt.registry.schemes.size + 1) repFnTyId = some (g6, repConstId))
    (h7 : mkFree g6 (Name.global "a") absCarrierId = some (g7, varAId))
    (h8 : mkFree g7 (Name.global "r") witRow.ty = some (g8, varRId))
    (h9 : mkApp g8 repConstId varAId = some (g9, repAId))
    (h10 : mkApp g9 absConstId repAId = some (g10, absRepAId))
    (h11 : mkEq g10 absRepAId varAId = some (g11, eq1Id))
    (h12 : mkApp g11 absConstId varRId = some (g12, absRId))
    (h13 : mkApp g12 repConstId absRId = some (g13, repAbsRId))
    (h14 : mkEq g13 repAbsRId varRId = some (g14, innerEqId))
    (h15 : mkApp g14 predId varRId = some (g15, pRId))
    (h16 : mkEq g15 pRId innerEqId = some (g16, eq2Id))
    (wrote : Interns g g16)
    (hc16 : c.extend g16 wrote = some c16)
    (hlic : licensedSince (dt.addType typeName absName repName typeParams.length absFnTyId repFnTyId).registry
      g.types.size g.terms.size g16 = true) :
    installType dt c typeName absName repName typeParams predNamed witnessSlot witnessParts origin =
      some ⟨dt.addType typeName absName repName typeParams.length absFnTyId repFnTyId,
        g16, c16, wrote, dt.registry.arities.size, dt.registry.schemes.size, dt.registry.schemes.size + 1,
        absCarrierId, absFnTyId, repFnTyId, eq1Id, eq2Id,
        ⟨[], eq1Id, witnessParts.grants⟩, ⟨[], eq2Id, witnessParts.grants⟩,
        .typeDef typeName absName repName typeParams predNamed witnessSlot
          dt.registry.arities.size dt.registry.schemes.size (dt.registry.schemes.size + 1) eq1Id eq2Id origin,
        hlic, rfl, rfl⟩ := by
  have hNeB : (absName != repName) = true := bne_iff_ne.mpr hAbsNeRep
  have hHypsB : witnessParts.hypotheses.isEmpty = true := List.isEmpty_iff.mpr hWitHypsEmpty
  have hPredTermB : (predNode.term == predId) = true := beq_iff_eq.mpr hPredNodeTerm
  have hParamsB : (typeParams == expectedParams) = true := beq_iff_eq.mpr hParamsEq
  have hG0 : (dt.aligned && dt.typeNameFresh typeName && dt.constNameFresh absName &&
      dt.constNameFresh repName && (absName != repName)) = true := by
    simp [hAligned, hTypeFresh, hAbsFresh, hRepFresh, hNeB]
  have hG1 : (witnessParts.hypotheses.isEmpty && isBoolean g witnessParts.conclusion) = true := by
    simp [hHypsB, hConclBool]
  have hG2 : (closedB g predId && closedB g witId && termHasNoFreeVars g predId) = true := by
    simp [hClosedPred, hClosedWit, hNoFreePred]
  have hG3 : (decide (g.ops.boolOp < dt.registry.arities.size) &&
      decide (g.ops.fnOp < dt.registry.arities.size) &&
      decide (g.ops.eqConst < dt.registry.schemes.size)) = true := by
    simp [hBoolLt, hFnLt, hEqLt]
  have hGFn : (g.ops.fnOp == g.ops.fnOp && witRow.ty == witRow.ty) = true := by simp
  have hGBool : (g.ops.boolOp == g.ops.boolOp) = true := by simp
  unfold installType
  rw [bind_guard_true hG0]
  rw [bind_guard_true hG1]
  rw [hConclRow]; simp only
  rw [bind_some_fn hPredNamed]
  rw [bind_guard_true hPredTermB]
  rw [bind_guard_true hG2]
  rw [bind_some_fn hWitRow]
  rw [bind_some_fn hPredRow]
  rw [hPredTy]; simp only
  rw [bind_guard_true hGFn]
  rw [hBoolTy]; simp only
  rw [bind_guard_true hGBool]
  rw [bind_some_fn hPredTvs]
  rw [bind_some_fn hExpParams]
  rw [bind_guard_true hParamsB]
  rw [bind_guard_true hG3]
  rw [bind_some_fn (resultOpt_eq_some h2)]
  rw [bind_some_fn (resultOpt_eq_some h3)]
  rw [bind_some_fn (resultOpt_eq_some h4)]
  rw [bind_some_fn (resultOpt_eq_some h5)]
  rw [bind_some_fn (resultOpt_eq_some h6)]
  rw [bind_some_fn (resultOpt_eq_some h7)]
  rw [bind_some_fn (resultOpt_eq_some h8)]
  rw [bind_some_fn (resultOpt_eq_some h9)]
  rw [bind_some_fn (resultOpt_eq_some h10)]
  rw [bind_some_fn (resultOpt_eq_some h11)]
  rw [bind_some_fn (resultOpt_eq_some h12)]
  rw [bind_some_fn (resultOpt_eq_some h13)]
  rw [bind_some_fn (resultOpt_eq_some h14)]
  rw [bind_some_fn (resultOpt_eq_some h15)]
  rw [bind_some_fn (resultOpt_eq_some h16)]
  rw [bind_some_fn hc16]
  simp only [hlic, dite_true]
  rfl

/-- Pure native execution completeness for two-output conservative HOL Light
type definitions: from an independently accepted `admitSourceTypeInTheory`
result with global type parameters (`hGlobalParams`), independently represented
predicate `NamedAt`, represented existence theorem `Represents` + `LiveParts`,
and `CoreBuiltins`, constructs an actual `installType` output with NO premise
that `installType` already succeeded, NO `TheoryDerives` premise, and NO cold
re-audit oracle. -/
theorem installType_exec
    {dt : DeclTable} {ctx : TheoryContext} {g : Graph} {c : Cache g} {grants : Array Id}
    {ops : Id → TypeOp} {consts : Id → Const}
    {witnesses : InstanceWitnesses} {request : TypeOperatorDefinitionRequest}
    {res : SourceTypeDefinitionResult}
    (hAdm : admitSourceTypeInTheory ctx witnesses request = some res)
    (hGlobalParams : ∀ v ∈ request.typeVariables, v.namespaceComponents = [])
    {predNamed witnessSlot : Id} {witnessParts : Parts}
    (hNamed : NamedAt (c.symbols ops consts).type consts g predNamed request.predicateSource)
    (hRepWit : Represents (c.symbols ops consts) g grants witnessParts request.existence)
    (hLiveWit : LiveParts (c.symbols ops consts) g grants witnessParts)
    (dec : DecodesTypes (c.symbols ops consts) g)
    (sync : TableSync dt ctx g ops consts (c.symbols ops consts).type)
    (core : CoreBuiltins dt.registry g)
    (origin : Origin) :
    ∃ out : TypeInstallResult dt c witnessParts,
      installType dt c request.typeName request.abstractionName request.representationName
        request.typeVariables predNamed witnessSlot witnessParts origin = some out ∧
      CoreBuiltins out.declTable.registry out.graph := by
  let w := c.symbols ops consts
  have hSpec := checkTerms_spec c.checked
  have hOlder : TypeOrder g := hSpec.2.1
  have hHealth := (checked_healthy c.checked).1
  have hFaithful : FaithfulTypes g w.type :=
    dec.model.injective_on_rows hSpec.1 hOlder sync.opInjective
  -- Unpack independent admission facts
  have hRes := admitSourceTypeInTheory_result hAdm
  have hCoreAdm : admitTypeInTheory ctx witnesses request = some res.core := hRes.2.1
  have hCoreRes := admitTypeInTheory_result hCoreAdm
  have hCoreApp : CanonicalTerm.ApplicationSemantics res.core.predicate res.core.witness
      request.existence.sequent.concl := hCoreRes.1
  have hCoreFromApp : admitTypeInTheoryFromApplication ctx witnesses request
      res.core.predicate res.core.witness hCoreApp = some res.core := by
    rw [← admitTypeInTheory_eq_fromApplication]
    exact hCoreAdm
  have hTypeAdm : TypeAdmissible ctx.names request :=
    ((admitTypeInTheoryFromApplication_isSome_iff ctx witnesses request
        res.core.predicate res.core.witness hCoreApp).mp
      (Option.isSome_iff_exists.mpr ⟨res.core, hCoreFromApp⟩)).2.2.2.2
  obtain ⟨⟨hTypeFreshCtx, hAbsFreshCtx, hRepFreshCtx, hAbsNeRep⟩,
    ⟨predCanon, witCanon, hAppSem, hPredSrcChk, hExistHypsEmpty, hConclIsBool,
      hPredNoFree, _, hParamsSupport⟩, hReqParamsEq⟩ := hTypeAdm
  obtain ⟨domTy, codTy, hDestFn, hWitTyEq, hConclTermEq⟩ := hAppSem
  have hCodBool : codTy = Ty.bool := by
    have hinf1 := request.existence.sequent.concl.checked
    rw [hConclTermEq] at hinf1
    have hinf2 : DBTerm.inferType [] (.app predCanon.term witCanon.term) = some codTy := by
      simp [DBTerm.inferType, predCanon.checked, witCanon.checked, hDestFn,
        hWitTyEq, Ty.same_eq_true_iff]
    exact Option.some.inj (hinf2.symm.trans hinf1) |>.trans hConclIsBool
  subst hCodBool
  have hPredTyEq : predCanon.ty = Ty.function witCanon.ty Ty.bool := by
    rw [← hWitTyEq]
    exact ty_eq_function_of_destFunction hDestFn
  have hPredTermEq : predCanon.term = request.predicateSource.toDB [] :=
    ((SourceTerm.check_eq_some_iff request.predicateSource predCanon).mp hPredSrcChk).symm
  -- Witness hypotheses empty & conclusion decoded as Boolean application (predId witId)
  have hWitHypsEmpty : witnessParts.hypotheses = [] := by
    cases hhyps : witnessParts.hypotheses with
    | nil => rfl
    | cons h _ =>
      obtain ⟨x, hx⟩ := hLiveWit.hypotheses h (by simp [hhyps])
      have hmem : x ∈ request.existence.sequent.hyp :=
        (hRepWit.hypotheses x).mpr ⟨h, by simp [hhyps], hx⟩
      rw [hExistHypsEmpty] at hmem
      simp at hmem
  have hConclClosed : closedB g witnessParts.conclusion = true :=
    closedB_of_canonical c.checked hRepWit.conclusion
  obtain ⟨conclRow, hConclRow0, hConclNeed0⟩ := (Option.any_eq_true _ _).mp hConclClosed
  have hConclNeed : conclRow.need = 0 := by simpa [beq_iff_eq] using hConclNeed0
  have hConclTyLive : conclRow.ty < g.types.size :=
    type_live (hHealth.rows witnessParts.conclusion conclRow hConclRow0)
  obtain ⟨conclDB, hConclLoc, hConclInfer⟩ :=
    checkTerms_closed c.checked hConclRow0 hConclClosed ops w.type consts dec.model dec.fnName
  have hConclTyVal : w.type conclRow.ty = Ty.bool := by
    have hdb : conclDB = request.existence.sequent.concl.term :=
      hConclLoc.raw.unique hRepWit.conclusion
    exact (Option.some.inj (hConclInfer.symm.trans (hdb ▸ request.existence.sequent.concl.checked))).trans
      hConclIsBool
  have hConclTyRow : g.types[conclRow.ty]? = some (.op g.ops.boolOp []) :=
    decode_bool_ty dec sync.opInjective hConclTyLive hConclTyVal
  have hConclBool : isBoolean g witnessParts.conclusion = true := by
    rcases conclRow with ⟨ck, cty, cnd⟩
    simp only at hConclNeed hConclTyRow
    subst hConclNeed
    simp [isBoolean, hConclRow0, hConclTyRow]
  have hConclAppTermAt : TermAt w.type w.constant g witnessParts.conclusion
      (.app predCanon.term witCanon.term) := by
    simpa [HasTerm, hConclTermEq] using hRepWit.conclusion
  have hConclDecomp : ∃ predId witId,
      g.terms[witnessParts.conclusion]? = some ⟨.app predId witId, conclRow.ty, 0⟩ ∧
      HasTerm w g predId predCanon ∧ HasTerm w g witId witCanon := by
    cases hConclAppTermAt with
    | @app _ predId witId _ _ hkey hpf hwf =>
      obtain ⟨r, hr, hk⟩ := Option.map_eq_some_iff.mp hkey
      have heq := Option.some.inj (hr.symm.trans hConclRow0)
      subst heq
      rcases r with ⟨rk, rty, rnd⟩
      simp only at hk hConclNeed
      subst hk; subst hConclNeed
      exact ⟨predId, witId, hConclRow0, hpf, hwf⟩
  obtain ⟨predId, witId, hConclRow, hPredHasTerm, hWitHasTerm⟩ := hConclDecomp
  -- Equate predNode.term = predId via checked_id_iff
  obtain ⟨predNode, hPredNamed⟩ := namedAt_has_row hNamed
  obtain ⟨predSource', hNamed', hPredNodeTermAt0⟩ :=
    c.names w.type consts hFaithful predNamed predNode hPredNamed
  have hPredSrcEq : predSource' = request.predicateSource := namedAt_unique hNamed' hNamed
  subst hPredSrcEq
  have hPredNodeHasTerm : HasTerm w g predNode.term predCanon := by
    simpa [HasTerm, w, Cache.symbols, hPredTermEq] using hPredNodeTermAt0
  have hClosedPredNode : closedB g predNode.term = true :=
    closedB_of_canonical c.checked hPredNodeHasTerm
  have hClosedPred : closedB g predId = true :=
    closedB_of_canonical c.checked hPredHasTerm
  have hClosedWit : closedB g witId = true :=
    closedB_of_canonical c.checked hWitHasTerm
  have hPredNodeTerm : predNode.term = predId :=
    (checked_id_iff c.checked ops sync.opInjective consts sync.constInjective w.type
      dec.model dec.fnName hPredNodeHasTerm hPredHasTerm hClosedPredNode hClosedPred).mpr rfl
  -- Decode witRow, predRow, predRow.ty = fnOp [witRow.ty, boolTyId], boolTyId = boolOp []
  obtain ⟨witRow, hWitRow, hWitNeed0⟩ := (Option.any_eq_true _ _).mp hClosedWit
  have hWitNeed : witRow.need = 0 := by simpa [beq_iff_eq] using hWitNeed0
  obtain ⟨predRow, hPredRow, hPredNeed0⟩ := (Option.any_eq_true _ _).mp hClosedPred
  have hPredNeed : predRow.need = 0 := by simpa [beq_iff_eq] using hPredNeed0
  have hWitTyLive : witRow.ty < g.types.size := type_live (hHealth.rows witId witRow hWitRow)
  have hPredTyLive : predRow.ty < g.types.size := type_live (hHealth.rows predId predRow hPredRow)
  obtain ⟨witDB, hWitLoc, hWitInfer⟩ :=
    checkTerms_closed c.checked hWitRow hClosedWit ops w.type consts dec.model dec.fnName
  have hWitTyVal : w.type witRow.ty = witCanon.ty :=
    Option.some.inj (hWitInfer.symm.trans ((hWitLoc.raw.unique hWitHasTerm) ▸ witCanon.checked))
  obtain ⟨predDB, hPredLoc, hPredInfer⟩ :=
    checkTerms_closed c.checked hPredRow hClosedPred ops w.type consts dec.model dec.fnName
  have hPredTyVal : w.type predRow.ty = Ty.function witCanon.ty Ty.bool :=
    (Option.some.inj (hPredInfer.symm.trans ((hPredLoc.raw.unique hPredHasTerm) ▸ predCanon.checked))).trans
      hPredTyEq
  obtain ⟨domTyId, boolTyId, hPredTy0, hDomLt, hBoolIdLt, hDomVal, hBoolVal⟩ :=
    decode_fn_ty dec sync.opInjective hOlder hPredTyLive hPredTyVal
  have hDomEqWit : domTyId = witRow.ty :=
    hFaithful domTyId witRow.ty hDomLt hWitTyLive (hDomVal.trans hWitTyVal.symm)
  subst hDomEqWit
  have hBoolTy : g.types[boolTyId]? = some (.op g.ops.boolOp []) :=
    decode_bool_ty dec sync.opInjective hBoolIdLt hBoolVal
  -- Guards: freshness, no free vars, sortedGlobalParams, core bounds
  have hTypeFresh : dt.typeNameFresh request.typeName = true :=
    TableSync.typeNameFresh_of_not_mem sync hTypeFreshCtx
  have hAbsFresh : dt.constNameFresh request.abstractionName = true :=
    TableSync.constNameFresh_of_not_mem sync hAbsFreshCtx
  have hRepFresh : dt.constNameFresh request.representationName = true :=
    TableSync.constNameFresh_of_not_mem sync hRepFreshCtx
  have hNoFreePred : termHasNoFreeVars g predId = true :=
    termHasNoFreeVars_complete c.checked hPredHasTerm hPredNoFree
  have hPredLt : predId < g.terms.size := (Array.getElem?_eq_some_iff.mp hPredRow).1
  obtain ⟨predTvs, hPredTvs⟩ := collectTypeVarsInTerm_complete c.checked hPredLt
  have hPredTvsEq : predTvs.toFinset = predCanon.term.typeVariables :=
    collectTypeVarsInTerm_exact dec.model hPredHasTerm hPredTvs
  have hPredTvsGlobal : ∀ v ∈ predTvs, v.namespaceComponents = [] := by
    intro v hv
    have hv1 : v ∈ predCanon.term.typeVariables := hPredTvsEq ▸ List.mem_toFinset.mpr hv
    have hv2 : v ∈ request.typeVariables := List.mem_toFinset.mp (hParamsSupport.symm ▸ hv1)
    exact hGlobalParams v hv2
  obtain ⟨expectedParams, hExpParams⟩ := sortedGlobalParams_complete hPredTvsGlobal
  have hParamsEq : request.typeVariables = expectedParams := by
    have h1 := sortedGlobalParams_eq_sortedParameters (pred := request.predicateSource)
      (hPredTermEq ▸ hPredTvsEq) hExpParams
    exact hReqParamsEq.trans h1.symm
  have hBoolLt : g.ops.boolOp < dt.registry.arities.size := core.boolOp_lt
  have hFnLt : g.ops.fnOp < dt.registry.arities.size := core.fnOp_lt
  have hEqLt : g.ops.eqConst < dt.registry.schemes.size := core.eqConst_lt
  -- Step 1: internTypeVars
  let opId := dt.registry.arities.size
  let absId := dt.registry.schemes.size
  let repId := dt.registry.schemes.size + 1
  let g1 := (internTypeVars g request.typeVariables).1
  let paramIds := (internTypeVars g request.typeVariables).2
  have w1 : Interns g g1 := internTypeVars_interns g request.typeVariables
  have hchk1 : checkTerms g1 = some c.rows := checkTerms_internTypeVars c.checked request.typeVariables
  have hH1 : Healthy g1 := (checked_healthy hchk1).1
  have hParamsLive : ∀ p ∈ paramIds, p < g1.types.size :=
    forall2_to_all_lt (internTypeVars_reads g request.typeVariables)
  -- Step 2: mkType g1 (.op opId paramIds) -> (g2, absCarrierId)
  have hOpNeFn : opId ≠ g1.ops.fnOp := by rw [← w1.grows.ops]; exact Nat.ne_of_gt hFnLt
  have hOpNeBool : opId ≠ g1.ops.boolOp := by rw [← w1.grows.ops]; exact Nat.ne_of_gt hBoolLt
  have hOpKeyOk : typeKeyOK g1 (.op opId paramIds) = true := by
    simp only [typeKeyOK, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
      List.all_eq_true, decide_eq_true_eq]
    exact ⟨⟨hParamsLive, Or.inl hOpNeFn⟩, Or.inl hOpNeBool⟩
  let w2 := writeType hH1 (.op opId paramIds)
  have h2 : mkType g1 (.op opId paramIds) = some (w2.graph, w2.id) := by
    simp [mkType, hOpKeyOk, w2, writeType]
  have hchk2 : checkTerms w2.graph = some c.rows := checkTerms_putType hchk1 hOpKeyOk
  have e12 : Extends g w2.graph := w1.grows.trans w2.grows
  -- Step 3: mkArrow w2.graph witRow.ty w2.id -> (g3, absFnTyId)
  have hWitTyLive2 : witRow.ty < w2.graph.types.size := lt_of_lt_of_le hWitTyLive e12.types_size_le
  let w3 := arrow w2.healthy witRow.ty w2.id
  have h3 : mkArrow w2.graph witRow.ty w2.id = some (w3.graph, w3.id) :=
    arrow_run w2.healthy witRow.ty w2.id hWitTyLive2 w2.live
  have h3Ok : typeKeyOK w2.graph (.op w2.graph.ops.fnOp [witRow.ty, w2.id]) = true := by
    simp [typeKeyOK, hWitTyLive2, w2.live, w2.healthy.different]
  have hchk3 : checkTerms w3.graph = some c.rows := checkTerms_putType hchk2 h3Ok
  have e13 : Extends g w3.graph := e12.trans w3.grows
  -- Step 4: mkArrow w3.graph w2.id witRow.ty -> (g4, repFnTyId)
  have hWitTyLive3 : witRow.ty < w3.graph.types.size := lt_of_lt_of_le hWitTyLive e13.types_size_le
  have hCarrLive3 : w2.id < w3.graph.types.size := lt_of_lt_of_le w2.live w3.grows.types_size_le
  let w4 := arrow w3.healthy w2.id witRow.ty
  have h4 : mkArrow w3.graph w2.id witRow.ty = some (w4.graph, w4.id) :=
    arrow_run w3.healthy w2.id witRow.ty hCarrLive3 hWitTyLive3
  have h4Ok : typeKeyOK w3.graph (.op w3.graph.ops.fnOp [w2.id, witRow.ty]) = true := by
    simp [typeKeyOK, hCarrLive3, hWitTyLive3, w3.healthy.different]
  have hchk4 : checkTerms w4.graph = some c.rows := checkTerms_putType hchk3 h4Ok
  have e14 : Extends g w4.graph := e13.trans w4.grows
  -- Build dt' and establish AllowedRows at g4
  let dt' := dt.addType request.typeName request.abstractionName request.representationName
    request.typeVariables.length w3.id w4.id
  have hCore4 : CoreBuiltins dt'.registry w4.graph :=
    core.mono_type request.typeName request.abstractionName request.representationName
      request.typeVariables.length w3.id w4.id e14
  have hDt'Op : typeLicensed dt'.registry (.op opId paramIds) = true := by
    simp [typeLicensed, dt', DeclTable.addType, opId, paramIds, internTypeVars_length]
  have hDt'Fn2 : typeLicensed dt'.registry (.op w2.graph.ops.fnOp [witRow.ty, w2.id]) = true := by
    have hfn := hCore4.fnArity
    rw [← (w3.grows.trans w4.grows).ops] at hfn
    simp [typeLicensed, hfn]
  have hDt'Fn3 : typeLicensed dt'.registry (.op w3.graph.ops.fnOp [w2.id, witRow.ty]) = true := by
    have hfn := hCore4.fnArity
    rw [← w4.grows.ops] at hfn
    simp [typeLicensed, hfn]
  have hAl4 : AllowedRows dt'.registry g.types.size g.terms.size w4.graph :=
    ((((AllowedRows.refl dt'.registry g).internTypeVars_step request.typeVariables).putType_step hDt'Op).putType_step
      hDt'Fn2).putType_step hDt'Fn3
  have hDt'Abs : dt'.registry.schemes[absId]? = some w3.id := by
    have hlt : absId < (dt.registry.schemes.push w3.id).size := by simp [absId]
    simp [dt', DeclTable.addType, absId, Array.getElem?_push_lt hlt]
  have hDt'Rep : dt'.registry.schemes[repId]? = some w4.id := by
    change ((dt.registry.schemes.push w3.id).push w4.id)[repId]? = some w4.id
    have hsz : (dt.registry.schemes.push w3.id).size = repId := by simp [repId]
    rw [← hsz, Array.getElem?_push_size]
  -- Step 5: mkConst w4.graph absId w3.id -> (g5, absConstId)
  have hAbsFnLive4 : w3.id < w4.graph.types.size := lt_of_lt_of_le w3.live w4.grows.types_size_le
  let w5 := closedConst w4.healthy absId w3.id hAbsFnLive4
  have h5 : mkConst w4.graph absId w3.id = some (w5.graph, w5.id) :=
    closedConst_run w4.healthy absId w3.id hAbsFnLive4
  obtain ⟨cs5, hchk5⟩ := checkTerms_putNode_closed hchk4
    (.const absId w3.id hAbsFnLive4) rfl (by intro d b h; cases h)
  have hAl5 : AllowedRows dt'.registry g.types.size g.terms.size w5.graph :=
    hAl4.putNode_constRefl hDt'Abs hAbsFnLive4
  -- Step 6: mkConst w5.graph repId w4.id -> (g6, repConstId)
  have hRepFnLive5 : w4.id < w5.graph.types.size := lt_of_lt_of_le w4.live w5.grows.types_size_le
  let w6 := closedConst w5.healthy repId w4.id hRepFnLive5
  have h6 : mkConst w5.graph repId w4.id = some (w6.graph, w6.id) :=
    closedConst_run w5.healthy repId w4.id hRepFnLive5
  obtain ⟨cs6, hchk6⟩ := checkTerms_putNode_closed hchk5
    (.const repId w4.id hRepFnLive5) rfl (by intro d b h; cases h)
  have hAl6 : AllowedRows dt'.registry g.types.size g.terms.size w6.graph :=
    hAl5.putNode_constRefl hDt'Rep hRepFnLive5
  -- Step 7: mkFree w6.graph "a" w2.id -> (g7, varAId)
  have e26 : Extends w2.graph w6.graph := ((w3.grows.trans w4.grows).trans w5.grows).trans w6.grows
  have hCarrLive6 : w2.id < w6.graph.types.size := lt_of_lt_of_le w2.live e26.types_size_le
  let w7 := closedFree w6.healthy (Name.global "a") w2.id hCarrLive6
  have h7 : mkFree w6.graph (Name.global "a") w2.id = some (w7.graph, w7.id) :=
    closedFree_run w6.healthy (Name.global "a") w2.id hCarrLive6
  obtain ⟨cs7, hchk7⟩ := checkTerms_putNode_closed hchk6
    (.free (Name.global "a") w2.id hCarrLive6) rfl (by intro d b h; cases h)
  have hAl7 : AllowedRows dt'.registry g.types.size g.terms.size w7.graph :=
    hAl6.putNode_nonConst (by intro c ty h; cases h)
  -- Step 8: mkFree w7.graph "r" witRow.ty -> (g8, varRId)
  have e17 : Extends g w7.graph := ((e14.trans w5.grows).trans w6.grows).trans w7.grows
  have hWitTyLive7 : witRow.ty < w7.graph.types.size := lt_of_lt_of_le hWitTyLive e17.types_size_le
  let w8 := closedFree w7.healthy (Name.global "r") witRow.ty hWitTyLive7
  have h8 : mkFree w7.graph (Name.global "r") witRow.ty = some (w8.graph, w8.id) :=
    closedFree_run w7.healthy (Name.global "r") witRow.ty hWitTyLive7
  obtain ⟨cs8, hchk8⟩ := checkTerms_putNode_closed hchk7
    (.free (Name.global "r") witRow.ty hWitTyLive7) rfl (by intro d b h; cases h)
  have hAl8 : AllowedRows dt'.registry g.types.size g.terms.size w8.graph :=
    hAl7.putNode_nonConst (by intro c ty h; cases h)
  -- Step 9: mkApp w8.graph repConstId varAId -> (g9, repAId)
  have e48 : Extends w4.graph w8.graph := ((w5.grows.trans w6.grows).trans w7.grows).trans w8.grows
  have e68 : Extends w6.graph w8.graph := w7.grows.trans w8.grows
  have hRepFnRow8 : w8.graph.types[w4.id]? = some (.op w8.graph.ops.fnOp [w2.id, witRow.ty]) := by
    simpa [← (w4.grows.trans e48).ops] using e48.types w4.read
  have hWitTyLive8 : witRow.ty < w8.graph.types.size := lt_of_lt_of_le hWitTyLive7 w8.grows.types_size_le
  have hRepClosed8 : Closed w8.graph w6.id w4.id := (Closed.mk _ w6.read).later e68
  have hVarAClosed8 : Closed w8.graph w7.id w2.id := (Closed.mk _ w7.read).later w8.grows
  let w9 := closedApp w8.healthy hRepClosed8 hVarAClosed8 hRepFnRow8 hWitTyLive8
  have h9 : mkApp w8.graph w6.id w7.id = some (w9.graph, w9.id) :=
    closedApp_run w8.healthy hRepClosed8 hVarAClosed8 hRepFnRow8 hWitTyLive8
  obtain ⟨cs9, hchk9⟩ := checkTerms_putNode_closed hchk8
    (.app w6.id w7.id w2.id witRow.ty hRepClosed8.row hVarAClosed8.row hRepFnRow8 rfl hWitTyLive8)
    rfl (by intro d b h; cases h)
  have hAl9 : AllowedRows dt'.registry g.types.size g.terms.size w9.graph :=
    hAl8.putNode_nonConst (by intro c ty h; cases h)
  -- Step 10: mkApp w9.graph absConstId repAId -> (g10, absRepAId)
  have e39 : Extends w3.graph w9.graph := (w4.grows.trans e48).trans w9.grows
  have e59 : Extends w5.graph w9.graph := ((w6.grows.trans e68).trans w9.grows)
  have hAbsFnRow9 : w9.graph.types[w3.id]? = some (.op w9.graph.ops.fnOp [witRow.ty, w2.id]) := by
    simpa [← (w3.grows.trans e39).ops] using e39.types w3.read
  have hCarrLive9 : w2.id < w9.graph.types.size :=
    lt_of_lt_of_le hCarrLive6 (e68.trans w9.grows).types_size_le
  have hAbsClosed9 : Closed w9.graph w5.id w3.id := (Closed.mk _ w5.read).later e59
  let w10 := closedApp w9.healthy hAbsClosed9 (Closed.mk _ w9.read) hAbsFnRow9 hCarrLive9
  have h10 : mkApp w9.graph w5.id w9.id = some (w10.graph, w10.id) :=
    closedApp_run w9.healthy hAbsClosed9 (Closed.mk _ w9.read) hAbsFnRow9 hCarrLive9
  obtain ⟨cs10, hchk10⟩ := checkTerms_putNode_closed hchk9
    (.app w5.id w9.id witRow.ty w2.id hAbsClosed9.row w9.read hAbsFnRow9 rfl hCarrLive9)
    rfl (by intro d b h; cases h)
  have hAl10 : AllowedRows dt'.registry g.types.size g.terms.size w10.graph :=
    hAl9.putNode_nonConst (by intro c ty h; cases h)
  -- Step 11: mkEq w10.graph absRepAId varAId -> (g11, eq1Id)
  have e710 : Extends w7.graph w10.graph := (w8.grows.trans w9.grows).trans w10.grows
  obtain ⟨g11, eq1Id, _, cs11, h11, hInt11, hchk11, _, _, hNewT11, hNewTm11⟩ :=
    mkEq_complete hchk10 (Closed.mk _ w10.read) ((Closed.mk _ w7.read).later e710)
  have e411 : Extends w4.graph g11 := ((e48.trans w9.grows).trans w10.grows).trans hInt11.grows
  have hCore11 : CoreBuiltins dt'.registry g11 := hCore4.mono_extends e411
  have hAl11 : AllowedRows dt'.registry g.types.size g.terms.size g11 :=
    hAl10.mkEq_step hInt11.grows hCore11 hNewT11 hNewTm11
  -- Step 12: mkApp g11 absConstId varRId -> (g12, absRId)
  have hH11 : Healthy g11 := (checked_healthy hchk11).1
  have e311 : Extends w3.graph g11 := w4.grows.trans e411
  have e511 : Extends w5.graph g11 := (e59.trans w10.grows).trans hInt11.grows
  have e811 : Extends w8.graph g11 := (w9.grows.trans w10.grows).trans hInt11.grows
  have hAbsFnRow11 : g11.types[w3.id]? = some (.op g11.ops.fnOp [witRow.ty, w2.id]) := by
    simpa [← (w3.grows.trans e311).ops] using e311.types w3.read
  have hCarrLive11 : w2.id < g11.types.size :=
    lt_of_lt_of_le hCarrLive9 (w10.grows.trans hInt11.grows).types_size_le
  have hAbsClosed11 : Closed g11 w5.id w3.id := (Closed.mk _ w5.read).later e511
  have hVarRClosed11 : Closed g11 w8.id witRow.ty := (Closed.mk _ w8.read).later e811
  let w12 := closedApp hH11 hAbsClosed11 hVarRClosed11 hAbsFnRow11 hCarrLive11
  have h12 : mkApp g11 w5.id w8.id = some (w12.graph, w12.id) :=
    closedApp_run hH11 hAbsClosed11 hVarRClosed11 hAbsFnRow11 hCarrLive11
  obtain ⟨cs12, hchk12⟩ := checkTerms_putNode_closed hchk11
    (.app w5.id w8.id witRow.ty w2.id hAbsClosed11.row hVarRClosed11.row hAbsFnRow11 rfl hCarrLive11)
    rfl (by intro d b h; cases h)
  have hAl12 : AllowedRows dt'.registry g.types.size g.terms.size w12.graph :=
    hAl11.putNode_nonConst (by intro c ty h; cases h)
  -- Step 13: mkApp w12.graph repConstId absRId -> (g13, repAbsRId)
  have e412 : Extends w4.graph w12.graph := e411.trans w12.grows
  have e612 : Extends w6.graph w12.graph := ((e68.trans e811).trans w12.grows)
  have hRepFnRow12 : w12.graph.types[w4.id]? = some (.op w12.graph.ops.fnOp [w2.id, witRow.ty]) := by
    simpa [← (w4.grows.trans e412).ops] using e412.types w4.read
  have hWitTyLive12 : witRow.ty < w12.graph.types.size :=
    lt_of_lt_of_le hWitTyLive8 (e811.trans w12.grows).types_size_le
  have hRepClosed12 : Closed w12.graph w6.id w4.id := (Closed.mk _ w6.read).later e612
  let w13 := closedApp w12.healthy hRepClosed12 (Closed.mk _ w12.read) hRepFnRow12 hWitTyLive12
  have h13 : mkApp w12.graph w6.id w12.id = some (w13.graph, w13.id) :=
    closedApp_run w12.healthy hRepClosed12 (Closed.mk _ w12.read) hRepFnRow12 hWitTyLive12
  obtain ⟨cs13, hchk13⟩ := checkTerms_putNode_closed hchk12
    (.app w6.id w12.id w2.id witRow.ty hRepClosed12.row w12.read hRepFnRow12 rfl hWitTyLive12)
    rfl (by intro d b h; cases h)
  have hAl13 : AllowedRows dt'.registry g.types.size g.terms.size w13.graph :=
    hAl12.putNode_nonConst (by intro c ty h; cases h)
  -- Step 14: mkEq w13.graph repAbsRId varRId -> (g14, innerEqId)
  have e813 : Extends w8.graph w13.graph := (e811.trans w12.grows).trans w13.grows
  obtain ⟨g14, innerEqId, bool14, cs14, h14, hInt14, hchk14, hb14, ⟨rk14, hInnerRow⟩, hNewT14, hNewTm14⟩ :=
    mkEq_complete hchk13 (Closed.mk _ w13.read) ((Closed.mk _ w8.read).later e813)
  have e414 : Extends w4.graph g14 := (e412.trans w13.grows).trans hInt14.grows
  have hCore14 : CoreBuiltins dt'.registry g14 := hCore4.mono_extends e414
  have hAl14 : AllowedRows dt'.registry g.types.size g.terms.size g14 :=
    hAl13.mkEq_step hInt14.grows hCore14 hNewT14 hNewTm14
  -- Step 15: mkApp g14 predId varRId -> (g15, pRId)
  have hH14 : Healthy g14 := (checked_healthy hchk14).1
  have e014 : Extends g g14 := e14.trans e414
  have e814 : Extends w8.graph g14 := e813.trans hInt14.grows
  have hPredClosed0 : Closed g predId predRow.ty :=
    ⟨predRow.key, by rcases predRow with ⟨pk, pty, pnd⟩; simp only at hPredNeed; subst hPredNeed; exact hPredRow⟩
  have hPredClosed14 : Closed g14 predId predRow.ty := hPredClosed0.later e014
  have hVarRClosed14 : Closed g14 w8.id witRow.ty := (Closed.mk _ w8.read).later e814
  have hPredTyRow14 : g14.types[predRow.ty]? = some (.op g14.ops.fnOp [witRow.ty, boolTyId]) := by
    simpa [← e014.ops] using e014.types hPredTy0
  have hBoolTyLive14 : boolTyId < g14.types.size := lt_of_lt_of_le hBoolIdLt e014.types_size_le
  let w15 := closedApp hH14 hPredClosed14 hVarRClosed14 hPredTyRow14 hBoolTyLive14
  have h15 : mkApp g14 predId w8.id = some (w15.graph, w15.id) :=
    closedApp_run hH14 hPredClosed14 hVarRClosed14 hPredTyRow14 hBoolTyLive14
  obtain ⟨cs15, hchk15⟩ := checkTerms_putNode_closed hchk14
    (.app predId w8.id witRow.ty boolTyId hPredClosed14.row hVarRClosed14.row hPredTyRow14 rfl hBoolTyLive14)
    rfl (by intro d b h; cases h)
  have hAl15 : AllowedRows dt'.registry g.types.size g.terms.size w15.graph :=
    hAl14.putNode_nonConst (by intro c ty h; cases h)
  -- Equate bool14 = boolTyId via Canonical w15.graph
  have e015 : Extends g w15.graph := e014.trans w15.grows
  have hBoolTy15 : w15.graph.types[boolTyId]? = some (.op w15.graph.ops.boolOp []) := by
    simpa [← e015.ops] using e015.types hBoolTy
  have hBool14_15 : w15.graph.types[bool14]? = some (.op w15.graph.ops.boolOp []) := by
    simpa [← w15.grows.ops] using w15.grows.types hb14
  have hBoolEq : bool14 = boolTyId :=
    unique_type_idx (checkTerms_spec hchk15).1 hBool14_15 hBoolTy15
  have hInnerClosed15 : Closed w15.graph innerEqId boolTyId :=
    ⟨rk14, hBoolEq ▸ w15.grows.terms hInnerRow⟩
  -- Step 16: mkEq w15.graph pRId innerEqId -> (g16, eq2Id)
  obtain ⟨g16, eq2Id, _, cs16, h16, hInt16, hchk16, _, _, hNewT16, hNewTm16⟩ :=
    mkEq_complete hchk15 (Closed.mk _ w15.read) hInnerClosed15
  have wrote : Interns g g16 :=
    w1.trans <| (intern_mkType h2).trans <| (intern_mkType h3).trans <|
      (intern_mkType h4).trans <| (intern_mkConst h5).trans <| (intern_mkConst h6).trans <|
      (intern_mkFree h7).trans <| (intern_mkFree h8).trans <| (intern_mkApp h9).trans <|
      (intern_mkApp h10).trans <| (intern_mkEq h11).trans <| (intern_mkApp h12).trans <|
      (intern_mkApp h13).trans <| (intern_mkEq h14).trans <| (intern_mkApp h15).trans <|
      intern_mkEq h16
  obtain ⟨c16, hc16⟩ := cache_extend_of_checkTerms c wrote (Option.isSome_iff_exists.mpr ⟨cs16, hchk16⟩)
  have hCore16 : CoreBuiltins dt'.registry g16 :=
    core.mono_type request.typeName request.abstractionName request.representationName
      request.typeVariables.length w3.id w4.id wrote.grows
  have hAl16 : AllowedRows dt'.registry g.types.size g.terms.size g16 :=
    hAl15.mkEq_step hInt16.grows hCore16 hNewT16 hNewTm16
  have hlic : licensedSince dt'.registry g.types.size g.terms.size g16 = true :=
    hAl16.to_licensedSince wrote.grows.types_size_le wrote.grows.terms_size_le hchk16 hCore16
  have hRun := installType_pack (origin := origin) (witnessSlot := witnessSlot)
    sync.aligned hTypeFresh hAbsFresh hRepFresh hAbsNeRep hWitHypsEmpty hConclBool hConclRow
    hPredNamed hPredNodeTerm hClosedPred hClosedWit hNoFreePred hWitRow hPredRow hPredTy0 hBoolTy
    hPredTvs hExpParams hParamsEq hBoolLt hFnLt hEqLt
    h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 wrote hc16 hlic
  exact ⟨_, hRun, hCore16⟩

/-- Full round-trip completeness for two-output conservative HOL Light type
definitions: from an independently accepted `admitSourceTypeInTheory` result
with global type parameters (`hGlobalParams`), independently represented
predicate `NamedAt`, represented existence theorem `Represents` + `LiveParts`
with prior registered slot and derivability, constructs an actual native
`installType` execution AND proves all 12 registered post-state guarantees for
the caller's exact `res` (plus `CoreBuiltins` preservation). -/
theorem installType_complete
    {dt : DeclTable} {ctx : TheoryContext} {g : Graph} {c : Cache g} {grants : Array Id}
    {ops : Id → TypeOp} {consts : Id → Const}
    {witnesses : InstanceWitnesses} {request : TypeOperatorDefinitionRequest}
    {res : SourceTypeDefinitionResult}
    (hAdm : admitSourceTypeInTheory ctx witnesses request = some res)
    (hGlobalParams : ∀ v ∈ request.typeVariables, v.namespaceComponents = [])
    {predNamed witnessSlot : Id} {witnessParts : Parts}
    (hNamed : NamedAt (c.symbols ops consts).type consts g predNamed request.predicateSource)
    (hRepWit : Represents (c.symbols ops consts) g grants witnessParts request.existence)
    (hLiveWit : LiveParts (c.symbols ops consts) g grants witnessParts)
    (hClosedWitGrants : ∀ k ∈ witnessParts.grants, ∀ j, grants[k]? = some j → closedB g j = true)
    (dec : DecodesTypes (c.symbols ops consts) g)
    (sync : TableSync dt ctx g ops consts (c.symbols ops consts).type)
    (lic : GraphLicensed dt.registry ctx.signature g ops consts (c.symbols ops consts).type)
    (core : CoreBuiltins dt.registry g)
    (origin : Origin)
    (policy : AxiomPolicy) [DecidablePred policy] (regCache : Array Theorem)
    (hSlot : regCache[witnessSlot]? = some request.existence)
    (hExistDerives : TheoryDerives policy ctx request.existence) :
    ∃ (out : TypeInstallResult dt c witnessParts) (witnesses' : InstanceWitnesses),
      let ops' := updateFresh ops out.opId res.output.typeOperator
      let consts' := updateFresh (updateFresh consts out.absId res.output.abstractionConstant)
        out.repId res.output.representationConstant
      let w' := out.cache.symbols ops' consts'
      installType dt c request.typeName request.abstractionName request.representationName
        request.typeVariables predNamed witnessSlot witnessParts origin = some out ∧
      CoreBuiltins out.declTable.registry out.graph ∧
      admitSourceTypeInTheory ctx witnesses' request = some res ∧
      ProofExecution.Registered.Command.check policy ctx regCache
        (.typeDefinition origin request witnessSlot witnesses') =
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
  obtain ⟨out, hExec, hCore'⟩ :=
    installType_exec hAdm hGlobalParams hNamed hRepWit hLiveWit dec sync core origin
  obtain ⟨witnesses', predSource', res', hNamed', hAdm', hCheck,
    hDer1, hDer2, hRep1, hRep2, hSync', hDec', hLic', hTrans⟩ :=
    installType_sound hExec dec sync lic policy regCache hSlot hExistDerives
      hRepWit hLiveWit hClosedWitGrants
  have hSrcEq : predSource' = request.predicateSource := namedAt_unique hNamed' hNamed
  have hReqEq : (⟨request.typeName, request.abstractionName, request.representationName,
      request.typeVariables, predSource', request.existence⟩ : TypeOperatorDefinitionRequest) =
      request := by
    cases request
    simp [hSrcEq]
  rw [hReqEq] at hAdm' hCheck
  have hResEq : res' = res :=
    admitSourceTypeInTheory_unique ctx witnesses' witnesses request res' res hAdm' hAdm
  subst hResEq
  exact ⟨out, witnesses', hExec, hCore', hAdm', hCheck, hDer1, hDer2, hRep1, hRep2,
    hSync', hDec', hLic', hTrans⟩

#print axioms CoreBuiltins.of_licensedGraph
#print axioms CoreBuiltins.mono_constant
#print axioms CoreBuiltins.mono_type
#print axioms closedB_of_canonical
#print axioms termHasNoFreeVars_complete
#print axioms collectTypeVarsInType_complete
#print axioms collectTypeVarsInTerm_complete
#print axioms sortedGlobalParams_complete
#print axioms checkTerms_putType
#print axioms checkTerms_putNode_closed
#print axioms cache_extend_of_checkTerms
#print axioms installConstant_exec
#print axioms installConstant_complete
#print axioms installType_exec
#print axioms installType_complete

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationCompleteness
