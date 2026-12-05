import Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness

/-!
# Exact Megalodon Kernel Admission (`KnownAuth`, `Deps`, `FILL-HOLE-IDX`, Acyclic Realization)

This module faithfully models the full indexed theory state and admission rules of
`Mettapedia/metta/gslt/module/MegalodonKernel.module` (lines 228–271, 854–914, and 1146–1161),
together with the repaired transitive-reachability realization rule:

1. **Exact `KnownTrieMeta`, `KnownAuth`, `KnownMeta`, `PfDeps`, `NsResolve`, `DepsResolve`**:
   - Models `kt.node(e, auth, d, l, r)` with `KnownAuth` (`ka.axiom`, `ka.hole`, `ka.thm`) and
     `Deps` (`axioms`, `holes` `NameSet`s), `kt.get-meta`, `kt.put`, `pf.deps`, `ns.resolve`,
     `ns.resolve.here`, and `deps.resolve` directly matching `MegalodonKernel.module`.
   - Connects `KnownTrieMeta.erase : KnownTrieMeta → KnownTrie` directly to the existing
     `PfRefIdx`, `PfLazy`, `ThmCheckIdx`, and `ThmCheckLazy` judgments of
     `RuleModuleLazyConv.lean`.
2. **Definition-graph acyclicity (`DefAcyclic`) & repaired realization (`admitDefRealizeAcyclic`)**:
   - Replaces admission-order `RankedAcyclic` (which even legitimate acyclic realizations violate)
     with well-foundedness of the definition dependency relation `DefDepends tt m n`
     (`ttGetFn tt n = .defn a b ∧ tmMentions m b = true`).
   - Upgrades `normalizingGenEnv_of_wellTyped`, `pfLazy_refines_pfRef`, and
     `thmCheckLazy_refines_thmCheck` from `RankedAcyclic` to `DefAcyclic` without duplicating
     the conversion proof.
   - Models `admitDefRealizeAcyclic` refusing realization whenever `n` is transitively reachable
     from `b` through definitions (`¬ DefReachesTm T.te.tt n b`).
3. **Full admission transition system (`FullIdxThy`, `FullAdmitStep`, `FullReachableThy`)**:
   - Covers every admission rule: `selectParamNew/Same`, `selectKnownNew/Same`, `admitParam`,
     `admitDef`, `admitDefRealizeAcyclic`, `admitAxiom`, `admitHole`, `fillHole` (with the
     exact `kt.get-meta = km.entry(p, ka.hole, d0)`, `pf.deps`, `deps.resolve`, and
     `ns.has(hs, n) = bool.f` anti-circularity guard), and `admitThm`.
   - Proves `fullReachableThy_invariants`: every reachable theory satisfies `WellTypedEnv`,
     `WellFormedKnowns`, `DefAcyclic`, `KnownMetaWF`, and `ThmDepAcyclic`.
4. **Positive and negative controls**:
   - Negative: the 2-definition realization cycle (`param X`, `def D := X`,
     `realize X := D -> False`) is refused by `admitDefRealizeAcyclic`.
   - Negative: direct and indirect circular hole fills are refused by `fillHole`.
   - Positive: a legitimate acyclic realization of a parameter already mentioned by an earlier
     definition (`param X`, `def D := X`, `realize X := Y`) is accepted and preserves
     `DefAcyclic`.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.KernelExactAdmission

open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness
open Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness

/-! ## Section 1: Exact `KnownAuth`, `KnownMeta`, `KnownTrieMeta`, `PfDeps`, `DepsResolve` -/

/-- Authority tag of an admitted known proposition (`MegalodonKernel.module` lines 228–230). -/
inductive KnownAuth
  | axiom_
  | hole
  | thm
  deriving DecidableEq, Repr

/-- Metadata returned by `kt.get-meta` (`MegalodonKernel.module` lines 240–241). -/
inductive KnownMeta
  | absent
  | entry (p : Tm) (auth : KnownAuth) (d : Deps)
  deriving DecidableEq, Repr

/-- Full radix `KnownTrie` carrying `(e, auth, d)` at every node
(`MegalodonKernel.module` lines 251–252). -/
inductive KnownTrieMeta
  | nil
  | node (e : KnownEntry) (auth : KnownAuth) (d : Deps) (l r : KnownTrieMeta)
  deriving DecidableEq, Repr

/-- Erase metadata to the `KnownTrie` used by `PfLazy` / `PfRefIdx`. -/
def KnownTrieMeta.erase : KnownTrieMeta → KnownTrie
  | .nil => .nil
  | .node e _ _ l r => .node e l.erase r.erase

/-- Functional mirror of `kt.entry-meta` (`MegalodonKernel.module` lines 858–859). -/
def ktEntryMetaFn : KnownEntry → KnownAuth → Deps → KnownMeta
  | .absent, _, _ => .absent
  | .known p, auth, d => .entry p auth d

/-- Functional mirror of `kt.get` on `KnownTrieMeta` (`MegalodonKernel.module` lines 854–857). -/
def ktGetEntryFn : KnownTrieMeta → Name → KnownEntry
  | .nil, _ => .absent
  | .node e _ _ _ _, .nil => e
  | .node _ _ _ l _, .o n => ktGetEntryFn l n
  | .node _ _ _ _ r, .i n => ktGetEntryFn r n

/-- Functional mirror of `kt.get-meta` (`MegalodonKernel.module` lines 860–863). -/
def ktGetMetaFn : KnownTrieMeta → Name → KnownMeta
  | .nil, _ => .absent
  | .node e auth d _ _, .nil => ktEntryMetaFn e auth d
  | .node _ _ _ l _, .o n => ktGetMetaFn l n
  | .node _ _ _ _ r, .i n => ktGetMetaFn r n

/-- Functional mirror of `kt.put` on `KnownTrieMeta` (`MegalodonKernel.module` lines 864–869). -/
def ktPutMetaFn : KnownTrieMeta → Name → KnownEntry → KnownAuth → Deps → KnownTrieMeta
  | .nil, .nil, e, auth, d => .node e auth d .nil .nil
  | .nil, .o n, e, auth, d =>
      .node .absent .thm depsEmpty (ktPutMetaFn .nil n e auth d) .nil
  | .nil, .i n, e, auth, d =>
      .node .absent .thm depsEmpty .nil (ktPutMetaFn .nil n e auth d)
  | .node _ _ _ l r, .nil, e, auth, d => .node e auth d l r
  | .node old oa od l r, .o n, e, auth, d =>
      .node old oa od (ktPutMetaFn l n e auth d) r
  | .node old oa od l r, .i n, e, auth, d =>
      .node old oa od l (ktPutMetaFn r n e auth d)

theorem ktGetEntryFn_eq_erase (kt : KnownTrieMeta) (n : Name) :
    ktGetEntryFn kt n = ktGetFn kt.erase n := by
  induction kt generalizing n with
  | nil => rfl
  | node e auth d l r ihl ihr =>
    cases n with
    | nil => rfl
    | o n' => exact ihl n'
    | i n' => exact ihr n'

theorem ktPutMetaFn_erase (kt : KnownTrieMeta) (n : Name) (e : KnownEntry)
    (auth : KnownAuth) (d : Deps) :
    (ktPutMetaFn kt n e auth d).erase = ktPutFn kt.erase n e := by
  induction n generalizing kt with
  | nil => cases kt <;> rfl
  | o n' ih =>
    cases kt with
    | nil => simp [ktPutMetaFn, KnownTrieMeta.erase, ktPutFn, ih .nil]
    | node _ _ _ l _ => simp [ktPutMetaFn, KnownTrieMeta.erase, ktPutFn, ih l]
  | i n' ih =>
    cases kt with
    | nil => simp [ktPutMetaFn, KnownTrieMeta.erase, ktPutFn, ih .nil]
    | node _ _ _ _ r => simp [ktPutMetaFn, KnownTrieMeta.erase, ktPutFn, ih r]

theorem ktGetMetaFn_ktPutMetaFn_eq (kt : KnownTrieMeta) (n : Name) (e : KnownEntry)
    (auth : KnownAuth) (d : Deps) :
    ktGetMetaFn (ktPutMetaFn kt n e auth d) n = ktEntryMetaFn e auth d := by
  induction n generalizing kt with
  | nil => cases kt <;> rfl
  | o n' ih =>
    cases kt with
    | nil => exact ih .nil
    | node _ _ _ l _ => exact ih l
  | i n' ih =>
    cases kt with
    | nil => exact ih .nil
    | node _ _ _ _ r => exact ih r

theorem ktGetMetaFn_ktPutMetaFn_ne (kt : KnownTrieMeta) {n m : Name} (hne : n ≠ m)
    (e : KnownEntry) (auth : KnownAuth) (d : Deps) :
    ktGetMetaFn (ktPutMetaFn kt n e auth d) m = ktGetMetaFn kt m := by
  induction n generalizing kt m with
  | nil =>
    cases m with
    | nil => exact absurd rfl hne
    | o _ => cases kt <;> rfl
    | i _ => cases kt <;> rfl
  | o n' ih =>
    cases m with
    | nil => cases kt <;> rfl
    | o m' =>
      have hne' : n' ≠ m' := fun h => hne (congrArg Name.o h)
      cases kt with
      | nil => exact ih .nil hne'
      | node _ _ _ l _ => exact ih l hne'
    | i _ => cases kt <;> rfl
  | i n' ih =>
    cases m with
    | nil => cases kt <;> rfl
    | o _ => cases kt <;> rfl
    | i m' =>
      have hne' : n' ≠ m' := fun h => hne (congrArg Name.i h)
      cases kt with
      | nil => exact ih .nil hne'
      | node _ _ _ _ r => exact ih r hne'

theorem ktGetEntryFn_ktPutMetaFn_eq (kt : KnownTrieMeta) (n : Name) (e : KnownEntry)
    (auth : KnownAuth) (d : Deps) :
    ktGetEntryFn (ktPutMetaFn kt n e auth d) n = e := by
  induction n generalizing kt with
  | nil => cases kt <;> rfl
  | o n' ih =>
    cases kt with
    | nil => exact ih .nil
    | node _ _ _ l _ => exact ih l
  | i n' ih =>
    cases kt with
    | nil => exact ih .nil
    | node _ _ _ _ r => exact ih r

theorem ktGetEntryFn_ktPutMetaFn_ne (kt : KnownTrieMeta) {n m : Name} (hne : n ≠ m)
    (e : KnownEntry) (auth : KnownAuth) (d : Deps) :
    ktGetEntryFn (ktPutMetaFn kt n e auth d) m = ktGetEntryFn kt m := by
  induction n generalizing kt m with
  | nil =>
    cases m with
    | nil => exact absurd rfl hne
    | o _ => cases kt <;> rfl
    | i _ => cases kt <;> rfl
  | o n' ih =>
    cases m with
    | nil => cases kt <;> rfl
    | o m' =>
      have hne' : n' ≠ m' := fun h => hne (congrArg Name.o h)
      cases kt with
      | nil => exact ih .nil hne'
      | node _ _ _ l _ => exact ih l hne'
    | i _ => cases kt <;> rfl
  | i n' ih =>
    cases m with
    | nil => cases kt <;> rfl
    | o _ => cases kt <;> rfl
    | i m' =>
      have hne' : n' ≠ m' := fun h => hne (congrArg Name.i h)
      cases kt with
      | nil => exact ih .nil hne'
      | node _ _ _ _ r => exact ih r hne'

theorem ktGetEntryFn_of_getMeta_entry {kt : KnownTrieMeta} {n : Name} {p : Tm}
    {auth : KnownAuth} {d : Deps} (h : ktGetMetaFn kt n = .entry p auth d) :
    ktGetEntryFn kt n = .known p := by
  induction kt generalizing n with
  | nil => cases h
  | node e oa od l r ihl ihr =>
    cases n with
    | nil =>
      cases e with
      | absent => cases h
      | known p' => simp only [ktGetMetaFn, ktEntryMetaFn, KnownMeta.entry.injEq] at h; rw [h.1]; rfl
    | o n' => exact ihl h
    | i n' => exact ihr h

theorem ktGetMetaFn_of_getEntry_known {kt : KnownTrieMeta} {n : Name} {p : Tm}
    (h : ktGetEntryFn kt n = .known p) :
    ∃ auth d, ktGetMetaFn kt n = .entry p auth d := by
  induction kt generalizing n with
  | nil => cases h
  | node e oa od l r ihl ihr =>
    cases n with
    | nil =>
      simp only [ktGetEntryFn] at h
      subst h
      exact ⟨oa, od, rfl⟩
    | o n' => exact ihl h
    | i n' => exact ihr h

theorem ktGetEntryFn_of_getMeta_absent {kt : KnownTrieMeta} {n : Name}
    (h : ktGetMetaFn kt n = .absent) :
    ktGetEntryFn kt n = .absent := by
  cases he : ktGetEntryFn kt n with
  | absent => rfl
  | known p =>
    obtain ⟨auth, d, hm⟩ := ktGetMetaFn_of_getEntry_known he
    rw [hm] at h; cases h

theorem ktGetMetaFn_of_getEntry_absent {kt : KnownTrieMeta} {n : Name}
    (h : ktGetEntryFn kt n = .absent) :
    ktGetMetaFn kt n = .absent := by
  cases hm : ktGetMetaFn kt n with
  | absent => rfl
  | entry p auth d =>
    have he := ktGetEntryFn_of_getMeta_entry hm
    rw [he] at h; cases h

/-- Exact inductive `pf.deps` relation (`MegalodonKernel.module` lines 891–898). -/
inductive PfDeps (kt : KnownTrieMeta) : Pf → Deps → Prop
  | hyp {i : UNat} : PfDeps kt (.hyp i) depsEmpty
  | known {n : Name} {p : Tm} {auth : KnownAuth} {d : Deps} :
      ktGetMetaFn kt n = .entry p auth d → PfDeps kt (.known n) d
  | termApp {e : Pf} {m : Tm} {d : Deps} :
      PfDeps kt e d → PfDeps kt (.termApp e m) d
  | proofApp {e f : Pf} {d1 d2 : Deps} :
      PfDeps kt e d1 → PfDeps kt f d2 → PfDeps kt (.proofApp e f) (depsUnionFn d1 d2)
  | proofLam {p : Tm} {e : Pf} {d : Deps} :
      PfDeps kt e d → PfDeps kt (.proofLam p e) d
  | termLam {a : Tp} {e : Pf} {d : Deps} :
      PfDeps kt e d → PfDeps kt (.termLam a e) d
  | typeApp {e : Pf} {a : Tp} {d : Deps} :
      PfDeps kt e d → PfDeps kt (.typeApp e a) d
  | typeLam {e : Pf} {d : Deps} :
      PfDeps kt e d → PfDeps kt (.typeLam e) d

/-- Every `Pf.known n` occurring syntactically in `e` has its stored `Deps` included in `d`
when `PfDeps kt e d` holds. -/
theorem pfDeps_contains_known {kt : KnownTrieMeta} {e : Pf} {d : Deps}
    (hd : PfDeps kt e d) :
    ∀ n ∈ pfKnowns e,
      ∃ p auth dn, ktGetMetaFn kt n = .entry p auth dn ∧
        (∀ a, nsHasFn dn.axioms a = true → nsHasFn d.axioms a = true) ∧
        (∀ h, nsHasFn dn.holes h = true → nsHasFn d.holes h = true) := by
  induction hd with
  | hyp => intro n hn; cases hn
  | @known n0 p auth d0 hget =>
    intro n hn
    simp only [pfKnowns, List.mem_singleton] at hn
    subst hn
    exact ⟨p, auth, d0, hget, fun _ h => h, fun _ h => h⟩
  | termApp _ ih | proofLam _ ih | termLam _ ih | typeApp _ ih | typeLam _ ih =>
    exact ih
  | proofApp _ _ ihe ihf =>
    intro n hn
    simp only [pfKnowns, List.mem_append] at hn
    rcases hn with hne | hnf
    · obtain ⟨p, auth, dn, hget, ha, hh⟩ := ihe n hne
      exact ⟨p, auth, dn, hget,
        fun a h => by simp [depsUnionFn, nsHasFn_union, ha a h],
        fun h0 h => by simp [depsUnionFn, nsHasFn_union, hh h0 h]⟩
    · obtain ⟨p, auth, dn, hget, ha, hh⟩ := ihf n hnf
      exact ⟨p, auth, dn, hget,
        fun a h => by simp [depsUnionFn, nsHasFn_union, ha a h],
        fun h0 h => by simp [depsUnionFn, nsHasFn_union, hh h0 h]⟩

-- Exact mutually-inductive `ns.resolve`, `ns.resolve.here`, and `deps.resolve`
-- (`MegalodonKernel.module` lines 900–910).
mutual
  inductive NsResolve (root : KnownTrieMeta) : KnownTrieMeta → NameSet → Deps → Prop
    | nil {cur : KnownTrieMeta} : NsResolve root cur .nil depsEmpty
    | ktNil {b : MBool} {hl hr : NameSet} :
        NsResolve root .nil (.node b hl hr) ⟨.nil, .node b hl hr⟩
    | node {e : KnownEntry} {auth : KnownAuth} {d : Deps} {kl kr : KnownTrieMeta}
        {b : MBool} {hl hr : NameSet} {d0 dl dr : Deps} :
        NsResolveHere root b e auth d d0 →
        NsResolve root kl hl dl →
        NsResolve root kr hr dr →
        NsResolve root (.node e auth d kl kr) (.node b hl hr)
          (depsUnionFn d0 (depsUnionFn dl dr))

  inductive NsResolveHere (root : KnownTrieMeta) :
      MBool → KnownEntry → KnownAuth → Deps → Deps → Prop
    | f {e : KnownEntry} {auth : KnownAuth} {d : Deps} :
        NsResolveHere root .f e auth d depsEmpty
    | absent {auth : KnownAuth} {d : Deps} :
        NsResolveHere root .t .absent auth d depsEmpty
    | axiom_ {p : Tm} {d : Deps} :
        NsResolveHere root .t (.known p) .axiom_ d d
    | hole {p : Tm} {d : Deps} :
        NsResolveHere root .t (.known p) .hole d d
    | thm {p : Tm} {d r : Deps} :
        DepsResolve root d r →
        NsResolveHere root .t (.known p) .thm d r

  inductive DepsResolve (root : KnownTrieMeta) : Deps → Deps → Prop
    | empty {axs : NameSet} :
        DepsResolve root ⟨axs, .nil⟩ ⟨axs, .nil⟩
    | node {axs : NameSet} {b : MBool} {hl hr : NameSet} {axs2 hs2 : NameSet} :
        NsResolve root root (.node b hl hr) ⟨axs2, hs2⟩ →
        DepsResolve root ⟨axs, .node b hl hr⟩ ⟨nsUnionFn axs axs2, hs2⟩
end

/-! ## Section 2: Definition-Graph Acyclicity (`DefDepends`, `DefReachesTm`, `DefAcyclic`) -/

/-- Direct definition dependency: `DefDepends tt m n` means `n` is defined in `tt`
with a body that mentions `m` (so `m` strictly precedes `n` in the evaluation order). -/
def DefDepends (tt : TermTrie) (m n : Name) : Prop :=
  ∃ a b, ttGetFn tt n = .defn a b ∧ tmMentions m b = true

/-- Transitive definition reachability from a term: `target` is reachable from `m`
through 0 or more definition unfoldings in `tt`. -/
def DefReachesTm (tt : TermTrie) (target : Name) (m : Tm) : Prop :=
  ∃ k, tmMentions k m = true ∧ Relation.ReflTransGen (DefDepends tt) target k

/-- Well-foundedness of the definition dependency graph (replaces admission-order
`RankedAcyclic`, allowing legitimate acyclic realizations out of chronological order). -/
def DefAcyclic (tt : TermTrie) : Prop :=
  ∀ n : Name, Acc (DefDepends tt) n

theorem defAcyclic_nil : DefAcyclic .nil := fun n =>
  Acc.intro n (fun _ ⟨_, _, h, _⟩ => by cases h)

theorem tmPlainInfer_no_absent {ps : Prims} {tt : TermTrie} {ts : TpList} {m : Tm} {a : Tp}
    (h : TmPlainInfer ⟨ps, tt⟩ ts m a) {k : Name} (habs : ttGetFn tt k = .absent) :
    tmMentions k m = false := by
  induction h with
  | db _ | prim _ => rfl
  | @named _ n e _ hget hinf =>
    simp only [tmMentions, beq_eq_false_iff_ne]
    intro heq
    subst heq
    rw [habs] at hget
    cases hget
    cases hinf
  | app _ _ ihf ihx => simp [tmMentions, ihf, ihx]
  | typeApp _ _ ih => exact ih
  | lam _ _ ih => exact ih
  | typeLam _ ih => exact ih
  | imp _ _ ihp ihq => simp [tmMentions, ihp, ihq]
  | all _ _ ih => exact ih

/-- Replacing a parameter `(n, a)` by a definition `(n, a, b)` leaves `InferNamed`,
`TmInferEnv`, `TmPlainInfer`, `TmIsPropEnv`, and `TmGenProp` invariant. -/
theorem tmPlainInfer_realize {ps : Prims} {tt : TermTrie} {n : Name} {a : Tp} {b : Tm} {rk : UNat}
    (hparam : ttGetFn tt n = .param a) :
    ∀ {ts : TpList} {m : Tm} {ty : Tp},
      TmPlainInfer ⟨ps, tt⟩ ts m ty → TmPlainInfer ⟨ps, ttPutFn tt n (.defn a b) rk⟩ ts m ty := by
  intro ts m ty h
  induction h with
  | db hnth => exact .db hnth
  | prim hnth => exact .prim hnth
  | @named _ k e ty0 hget hinf =>
    by_cases hk : k = n
    · subst hk
      rw [hparam] at hget
      cases hget
      cases hinf
      exact .named (ttGetFn_ttPutFn_eq tt k (.defn a b) rk) .defn
    · exact .named (by rw [ttGetFn_ttPutFn_ne tt (Ne.symm hk)]; exact hget) hinf
  | app _ _ ihf ihx => exact .app ihf ihx
  | typeApp hp _ ih => exact .typeApp hp ih
  | lam hp _ ih => exact .lam hp ih
  | typeLam _ ih => exact .typeLam ih
  | imp _ _ ihp ihq => exact .imp ihp ihq
  | all hp _ ih => exact .all hp ih

theorem tmInferEnv_realize {ps : Prims} {tt : TermTrie} {n : Name} {a : Tp} {b : Tm} {rk : UNat}
    (hparam : ttGetFn tt n = .param a) :
    ∀ {d : UNat} {ts : TpList} {m : Tm} {ty : Tp},
      TmInferEnv ⟨ps, tt⟩ d ts m ty → TmInferEnv ⟨ps, ttPutFn tt n (.defn a b) rk⟩ d ts m ty := by
  intro d ts m ty h
  generalize he : (⟨ps, tt⟩ : TermEnv) = env at h
  induction h with
  | db hnth => exact .db hnth
  | prim hnth => cases he; exact .prim hnth
  | @named _ _ _ _ k e ty0 hget hinf =>
    cases he
    have hgetFn : ttGetFn tt k = e := (ttGet_iff.mp hget).symm
    by_cases hk : k = n
    · subst hk
      rw [hparam] at hgetFn
      cases hgetFn
      cases hinf
      exact .named (ttGet_iff.mpr (ttGetFn_ttPutFn_eq tt k (.defn a b) rk).symm) .defn
    · exact .named (ttGet_iff.mpr (by rw [ttGetFn_ttPutFn_ne tt (Ne.symm hk), hgetFn])) hinf
  | app _ _ ihf ihx => exact .app (ihf he) (ihx he)
  | typeApp hp _ hinst ih => exact .typeApp hp (ih he) hinst
  | lam hp _ ih => exact .lam hp (ih he)
  | typeLam hsh _ ih => exact .typeLam hsh (ih he)
  | imp _ _ ihp ihq => exact .imp (ihp he) (ihq he)
  | all hp _ ih => exact .all hp (ih he)

theorem tmIsPropEnv_realize {ps : Prims} {tt : TermTrie} {n : Name} {a : Tp} {b : Tm} {rk : UNat}
    (hparam : ttGetFn tt n = .param a) :
    ∀ {d : UNat} {ts : TpList} {m : Tm},
      TmIsPropEnv ⟨ps, tt⟩ d ts m → TmIsPropEnv ⟨ps, ttPutFn tt n (.defn a b) rk⟩ d ts m := by
  intro d ts m h
  induction h with
  | typeAll _ ih => exact .typeAll ih
  | db hi => exact .db (tmInferEnv_realize hparam hi)
  | named hi => exact .named (tmInferEnv_realize hparam hi)
  | prim hi => exact .prim (tmInferEnv_realize hparam hi)
  | app hi => exact .app (tmInferEnv_realize hparam hi)
  | lam hi => exact .lam (tmInferEnv_realize hparam hi)
  | imp hi => exact .imp (tmInferEnv_realize hparam hi)
  | all hi => exact .all (tmInferEnv_realize hparam hi)
  | typeApp hi => exact .typeApp (tmInferEnv_realize hparam hi)
  | typeLam hi => exact .typeLam (tmInferEnv_realize hparam hi)

/-- `admitParam` preserves `DefAcyclic`. -/
theorem defAcyclic_admitParam {tt : TermTrie} (hacyc : DefAcyclic tt)
    {n : Name} {a : Tp} {rk : UNat} (habs : ttGetFn tt n = .absent) :
    DefAcyclic (ttPutFn tt n (.param a) rk) := by
  let tt' := ttPutFn tt n (.param a) rk
  have hdep : ∀ x y, DefDepends tt' x y → DefDepends tt x y := by
    intro x y ⟨ty, b, hget, hm⟩
    by_cases hy : y = n
    · subst hy; rw [ttGetFn_ttPutFn_eq] at hget; cases hget
    · rw [ttGetFn_ttPutFn_ne tt (Ne.symm hy)] at hget
      exact ⟨ty, b, hget, hm⟩
  intro x
  induction hacyc x with
  | intro x _ ih =>
    exact Acc.intro x (fun y hy => ih y (hdep y x hy))

/-- Fresh `admitDef` preserves `DefAcyclic`. -/
theorem defAcyclic_admitDef {ps : Prims} {tt : TermTrie}
    (henv : WellTypedEnv ⟨ps, tt⟩) (hacyc : DefAcyclic tt)
    {n : Name} {a : Tp} {b : Tm} {rk : UNat}
    (habs : ttGetFn tt n = .absent)
    (hb_no_n : tmMentions n b = false) :
    DefAcyclic (ttPutFn tt n (.defn a b) rk) := by
  let tt' := ttPutFn tt n (.defn a b) rk
  have hacc_ne : ∀ x, x ≠ n → Acc (DefDepends tt') x := by
    intro x
    induction hacyc x with
    | intro x _ ih =>
      intro hne
      refine Acc.intro x (fun y ⟨ty, body, hget, hm⟩ => ?_)
      rw [ttGetFn_ttPutFn_ne tt (Ne.symm hne)] at hget
      have hyne : y ≠ n := by
        intro heq; subst heq
        have hok := henv.defs_ok x ty body hget
        have hno := tmInferEnv_no_absent hok.2.2.2.2.2 habs
        rw [hno] at hm; cases hm
      exact ih y ⟨ty, body, hget, hm⟩ hyne
  intro x
  by_cases hx : x = n
  · subst hx
    refine Acc.intro x (fun y ⟨ty, body, hget, hm⟩ => ?_)
    rw [ttGetFn_ttPutFn_eq] at hget
    cases hget
    have hyne : y ≠ x := by
      intro heq; subst heq; rw [hb_no_n] at hm; cases hm
    exact hacc_ne y hyne
  · exact hacc_ne x hx

/-- **Repaired acyclic realization preserves `DefAcyclic`** even when earlier definitions
already mention the realized parameter `n`! -/
theorem defAcyclic_realize {tt : TermTrie} (hacyc : DefAcyclic tt)
    {n : Name} {a : Tp} {b : Tm} {rk : UNat}
    (hnoReach : ¬ DefReachesTm tt n b) :
    DefAcyclic (ttPutFn tt n (.defn a b) rk) := by
  let tt' := ttPutFn tt n (.defn a b) rk
  -- Step 1: Every `u` not transitively reachable from `n` in `DefDepends tt` stays `Acc` in `tt'`.
  have hacc_notReach : ∀ u, ¬ Relation.ReflTransGen (DefDepends tt) n u → Acc (DefDepends tt') u := by
    intro u
    induction hacyc u with
    | intro u _ ih =>
      intro hnr
      have hune : u ≠ n := fun heq => hnr (heq ▸ .refl)
      refine Acc.intro u (fun v ⟨ty, body, hget, hm⟩ => ?_)
      rw [ttGetFn_ttPutFn_ne tt (Ne.symm hune)] at hget
      have hdep : DefDepends tt v u := ⟨ty, body, hget, hm⟩
      have hnr_v : ¬ Relation.ReflTransGen (DefDepends tt) n v :=
        fun hnv => hnr (.tail hnv hdep)
      exact ih v hdep hnr_v
  -- Step 2: `n` itself is `Acc` in `tt'` because every `m` mentioned in `b` satisfies `¬ Reach n m`.
  have hacc_n : Acc (DefDepends tt') n := by
    refine Acc.intro n (fun m ⟨ty, body, hget, hm⟩ => ?_)
    rw [ttGetFn_ttPutFn_eq] at hget
    cases hget
    exact hacc_notReach m (fun hnm => hnoReach ⟨m, hm, hnm⟩)
  -- Step 3: Every `x` is `Acc` in `tt'` by induction on `hacyc x`.
  intro x
  induction hacyc x with
  | intro x _ ih =>
    by_cases hx : x = n
    · subst hx; exact hacc_n
    · refine Acc.intro x (fun y ⟨ty, body, hget, hm⟩ => ?_)
      rw [ttGetFn_ttPutFn_ne tt (Ne.symm hx)] at hget
      exact ih y ⟨ty, body, hget, hm⟩

/-! ## Section 3: Upgrading `TmDeltaTT`, `NormalizingGenEnv`, and `ThmCheckLazy` to `DefAcyclic` -/

/-- Every term delta-expands in a `DefAcyclic` `TermTrie` (no `RankedAcyclic` needed!). -/
theorem tmDeltaTT_exists_of_defAcyclic {tt : TermTrie} (hacyc : DefAcyclic tt) (m : Tm) :
    ∃ d, TmDeltaTT tt m d := by
  have hnamed : ∀ n : Name, ∃ d, TmDeltaTT tt (.named n) d := by
    intro n
    induction hacyc n with
    | intro n _ ih =>
      -- Auxiliary induction over arbitrary terms `t` whose named symbols all precede `n`
      have hsub : ∀ t : Tm, (∀ k, tmMentions k t = true → DefDepends tt k n) →
          ∃ d, TmDeltaTT tt t d := by
        intro t
        induction t with
        | db i => intro _; exact ⟨.db i, .db⟩
        | prim i => intro _; exact ⟨.prim i, .prim⟩
        | named k =>
          intro hdeps
          exact ih k (hdeps k (by simp [tmMentions]))
        | app f x ihf ihx =>
          intro hdeps
          obtain ⟨df, hdf⟩ := ihf (fun k hk => hdeps k (by simp [tmMentions, hk]))
          obtain ⟨dx, hdx⟩ := ihx (fun k hk => hdeps k (by simp [tmMentions, hk]))
          exact ⟨.app df dx, .app hdf hdx⟩
        | lam a b ihb =>
          intro hdeps
          obtain ⟨db, hdb⟩ := ihb (fun k hk => hdeps k (by simpa [tmMentions] using hk))
          exact ⟨.lam a db, .lam hdb⟩
        | imp p q ihp ihq =>
          intro hdeps
          obtain ⟨dp, hdp⟩ := ihp (fun k hk => hdeps k (by simp [tmMentions, hk]))
          obtain ⟨dq, hdq⟩ := ihq (fun k hk => hdeps k (by simp [tmMentions, hk]))
          exact ⟨.imp dp dq, .imp hdp hdq⟩
        | all a b ihb =>
          intro hdeps
          obtain ⟨db, hdb⟩ := ihb (fun k hk => hdeps k (by simpa [tmMentions] using hk))
          exact ⟨.all a db, .all hdb⟩
        | typeApp f a ihf =>
          intro hdeps
          obtain ⟨df, hdf⟩ := ihf (fun k hk => hdeps k (by simpa [tmMentions] using hk))
          exact ⟨.typeApp df a, .typeApp hdf⟩
        | typeLam b ihb =>
          intro hdeps
          obtain ⟨db, hdb⟩ := ihb (fun k hk => hdeps k (by simpa [tmMentions] using hk))
          exact ⟨.typeLam db, .typeLam hdb⟩
        | typeAll b ihb =>
          intro hdeps
          obtain ⟨db, hdb⟩ := ihb (fun k hk => hdeps k (by simpa [tmMentions] using hk))
          exact ⟨.typeAll db, .typeAll hdb⟩
      cases hget : ttGetFn tt n with
      | absent => exact ⟨.named n, .named (ttGet_iff.mpr hget.symm) .absent⟩
      | param a => exact ⟨.named n, .named (ttGet_iff.mpr hget.symm) .param⟩
      | defn a b =>
        obtain ⟨db, hdb⟩ := hsub b (fun k hk => ⟨a, b, hget, hk⟩)
        exact ⟨db, .named (ttGet_iff.mpr hget.symm) (.unfold hdb)⟩
  induction m with
  | db i => exact ⟨.db i, .db⟩
  | prim i => exact ⟨.prim i, .prim⟩
  | named n => exact hnamed n
  | app f x ihf ihx =>
    obtain ⟨df, hdf⟩ := ihf; obtain ⟨dx, hdx⟩ := ihx
    exact ⟨.app df dx, .app hdf hdx⟩
  | lam a b ihb => obtain ⟨db, hdb⟩ := ihb; exact ⟨.lam a db, .lam hdb⟩
  | imp p q ihp ihq =>
    obtain ⟨dp, hdp⟩ := ihp; obtain ⟨dq, hdq⟩ := ihq
    exact ⟨.imp dp dq, .imp hdp hdq⟩
  | all a b ihb => obtain ⟨db, hdb⟩ := ihb; exact ⟨.all a db, .all hdb⟩
  | typeApp f a ihf => obtain ⟨df, hdf⟩ := ihf; exact ⟨.typeApp df a, .typeApp hdf⟩
  | typeLam b ihb => obtain ⟨db, hdb⟩ := ihb; exact ⟨.typeLam db, .typeLam hdb⟩
  | typeAll b ihb => obtain ⟨db, hdb⟩ := ihb; exact ⟨.typeAll db, .typeAll hdb⟩

/-- Every well-typed, `DefAcyclic` Megalodon theory is normalizing (`NormalizingGenEnv`),
including theories containing out-of-order acyclic realizations. -/
theorem normalizingGenEnv_of_defAcyclic {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt) :
    NormalizingGenEnv env where
  norm_infer ts m ty hbc hi := by
    obtain ⟨d, hd⟩ := tmDeltaTT_exists_of_defAcyclic hacyc m
    have hdbc := tmDeltaTT_bindClosed henv.closedProtDefs hd hbc
    have hdi := tmDeltaTT_preserves_plainInfer henv hd hi
    obtain ⟨r, hr⟩ := tmNf_exists_of_plainInfer henv hdbc hdi
    exact ⟨r, .mk hd hr⟩
  norm_genProp ts m hbc hg := by
    obtain ⟨d, hd⟩ := tmDeltaTT_exists_of_defAcyclic hacyc m
    have hdbc := tmDeltaTT_bindClosed henv.closedProtDefs hd hbc
    have hdg := tmDeltaTT_preserves_genProp henv hd hg
    obtain ⟨r, hr⟩ := tmNf_exists_of_genProp henv hdbc hdg
    exact ⟨r, .mk hd hr⟩

/-- `pfLazy_refines_pfRef` generalized to any `NormalizingGenEnv` (hence any `DefAcyclic`
environment, with the exact same proof term `e`). -/
theorem pfLazy_refines_pfRef_of_norm {env : TermEnv} {kt : KnownTrie}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt) (hnorm : NormalizingGenEnv env)
    {d : UNat} {ts : TpList} {hs hs_nf : TmList} {e : Pf} {q : Tm}
    (hctx : PlainCtx ts)
    (hhs_bc : tmsBindClosed hs = true) (hhs_gp : TmsGenProps env ts hs)
    (hhs_nf : TmsNormTT env.tt hs hs_nf)
    (he_prot : pfProt e = true)
    (hlazy : PfLazy env kt (.ctx d ts hs) e q) :
    tmBindClosed q = true ∧ TmGenProp env ts q ∧
      ∃ q_nf, PfRefIdx env kt (.ctx d ts hs_nf) e q_nf ∧ TmNormTT env.tt q q_nf := by
  generalize hc : Ctx.ctx d ts hs = c at hlazy
  induction hlazy generalizing d ts hs hs_nf with
  | hyp hnth =>
    cases hc
    have hfn := tmsNth_iff.mp hnth
    obtain ⟨h_nf, hfn_nf, hn_h⟩ := tmsNormTT_nth hhs_nf hfn
    exact ⟨tmsBindClosed_nth hhs_bc hfn, tmsGenProps_nth hhs_gp hfn,
      h_nf, .hyp (tmsNth_iff.mpr hfn_nf), hn_h⟩
  | @known _ n p hget =>
    cases hc
    have ⟨hp_prot, hp_prop⟩ := hkt n p (ktGet_iff.mp hget).symm
    have hp_bc := tmBindClosed_of_prot hp_prot
    have hp_gp : TmGenProp env ts p :=
      tmGenProp_append (ts1 := .nil) (ts2 := ts) (tmGenProp_of_isPropEnv hp_prop)
    obtain ⟨q_nf, hq_nf⟩ := hnorm.norm_genProp ts p hp_bc hp_gp
    exact ⟨hp_bc, hp_gp, q_nf, .known hget hq_nf, hq_nf⟩
  | @termApp d0 ts0 hs0 e0 m pe a b r _ hwh hm hinst ih =>
    cases hc
    simp only [pfProt, Bool.and_eq_true] at he_prot
    obtain ⟨hpe_bc, hpe_gp, pe_nf, hpe_ref, hpe_nf⟩ :=
      ih hctx hhs_bc hhs_gp hhs_nf he_prot.1 rfl
    obtain ⟨hb_bc, ha_pl, hb_gp, b_nf, hpe_eq, hb_nf⟩ :=
      whnfHead_norm_all henv hnorm hctx hpe_bc hpe_gp hwh hpe_nf
    subst hpe_eq
    have hm_bc := tmBindClosed_of_prot he_prot.2
    have hm_inf := tmPlainInfer_of_inferEnv hm
    have hr_eq : r = tmInst 0 m b := tmInst_iff.mp hinst
    have hr_bc : tmBindClosed r = true := hr_eq ▸ tmBindClosed_inst hm_bc hb_bc
    have hr_gp : TmGenProp env ts0 r := hr_eq ▸ tmGenProp_inst0 hm_inf hb_bc hb_gp
    obtain ⟨m_nf, hm_nf⟩ := hnorm.norm_infer ts0 m a hm_bc hm_inf
    cases hm_nf with
    | mk hdm _hnf_m =>
      rename_i m2
      have hclosed := henv.closedProtDefs
      have hm2_bc := tmDeltaTT_bindClosed hclosed hdm hm_bc
      have hm2_inf := tmDeltaTT_preserves_plainInfer henv hdm hm_inf
      cases hb_nf with
      | mk hdb hnfb =>
        rename_i db
        have hdb_bc := tmDeltaTT_bindClosed hclosed hdb hb_bc
        obtain ⟨hbnf_bc, _, _, hstar_b⟩ := tmNf_props hnfb hdb_bc
        have hbnf_gp :=
          tmNf_preserves_genProp henv hnfb hdb_bc (tmDeltaTT_preserves_genProp henv hdb hb_gp)
        have hi_bc : tmBindClosed (tmInst 0 m2 b_nf) = true := tmBindClosed_inst hm2_bc hbnf_bc
        have hi_gp : TmGenProp env ts0 (tmInst 0 m2 b_nf) := tmGenProp_inst0 hm2_inf hbnf_bc hbnf_gp
        obtain ⟨r_nf, hr_nf⟩ := hnorm.norm_genProp ts0 (tmInst 0 m2 b_nf) hi_bc hi_gp
        obtain ⟨r_nf', hr_nf'⟩ := hnorm.norm_genProp ts0 r hr_bc hr_gp
        have hdi_self : TmDeltaTT env.tt (tmInst 0 m2 b_nf) (tmInst 0 m2 b_nf) :=
          tmDeltaTT_of_defsFree
            (tmDefsFree_inst (tmDeltaTT_defsFree hdm) (tmNf_defsFree hnfb (tmDeltaTT_defsFree hdb)))
        have hdr_inst : TmDeltaTT env.tt r (tmInst 0 m2 db) := hr_eq ▸ tmDeltaTT_inst hclosed hdm hdb
        have hrr_eq : r_nf = r_nf' :=
          tmNormTT_eq_of_econv_genProp henv hctx hi_bc hr_bc hi_gp hr_gp hr_nf hr_nf'
            (fun d1 d2 hd1 hd2 => by
              have h1 := tmDeltaTT_unique hd1 hdi_self
              have h2 := tmDeltaTT_unique hd2 hdr_inst
              subst h1; subst h2
              rw [erase_inst_of_bindClosed hbnf_bc, erase_inst_of_bindClosed hdb_bc]
              exact eConv_einst .refl (.symm (eConv_of_star hstar_b)))
        subst hrr_eq
        exact ⟨hr_bc, hr_gp, r_nf,
          .termApp hpe_ref hm hdm (tmInst_iff.mpr rfl) hr_nf, hr_nf'⟩
  | @proofApp c0 e0 f0 pe p q pf _ hwh _ hconv ihe ihf =>
    cases hc
    simp only [pfProt, Bool.and_eq_true] at he_prot
    obtain ⟨hpe_bc, hpe_gp, pe_nf, hpe_ref, hpe_nf⟩ :=
      ihe hctx hhs_bc hhs_gp hhs_nf he_prot.1 rfl
    obtain ⟨hp_bc, hq_bc, hp_gp, hq_gp, p_nf, q_nf, hpe_eq, hp_nf, hq_nf⟩ :=
      whnfHead_norm_imp henv hnorm hctx hpe_bc hpe_gp hwh hpe_nf
    subst hpe_eq
    obtain ⟨hpf_bc, hpf_gp, pf_nf, hpf_ref, hpf_nf⟩ :=
      ihf hctx hhs_bc hhs_gp hhs_nf he_prot.2 rfl
    have hpf_eq : pf_nf = p_nf :=
      convLazy_refines_convNormalForms_genProp henv hctx hpf_bc hp_bc hpf_gp hp_gp hconv hpf_nf hp_nf
    subst hpf_eq
    exact ⟨hq_bc, hq_gp, q_nf, .proofApp hpe_ref hpf_ref, hq_nf⟩
  | @termLam d0 ts0 hs0 hs2 a e0 b hp hsh _ ih =>
    cases hc
    have ha := tpPlainShape_of_TpPlain hp
    have hhs2_eq := tmsShift1_iff.mp hsh
    subst hhs2_eq
    have hhs2_nf := tmsNormTT_shift1 henv hnorm ha hctx hhs_bc hhs_gp hhs_nf
    obtain ⟨hb_bc, hb_gp, b_nf, hb_ref, hb_nf⟩ :=
      ih (plainCtx_cons ha hctx) (tmsBindClosed_shift1 hhs_bc) (tmsGenProps_shift1 hhs_gp)
        hhs2_nf he_prot rfl
    cases hb_nf with
    | mk hdb hnfb =>
      exact ⟨hb_bc, .all ha hb_gp, .all a b_nf,
        .termLam hp (tmsShift1_iff.mpr rfl) hb_ref, .mk (.all hdb) (.all hnfb)⟩
  | @proofLam d0 ts0 hs0 p q e0 hp _ ih =>
    cases hc
    simp only [pfProt, Bool.and_eq_true] at he_prot
    have hp_bc := tmBindClosed_of_prot he_prot.1
    have hp_gp : TmGenProp env ts0 p := .ofInfer (tmPlainInfer_of_inferEnv hp)
    obtain ⟨p_nf, hp_nf⟩ := hnorm.norm_genProp ts0 p hp_bc hp_gp
    have hhs_bc' : tmsBindClosed (.cons p hs0) = true := by
      simp only [tmsBindClosed, Bool.and_eq_true]; exact ⟨hp_bc, hhs_bc⟩
    obtain ⟨hq_bc, hq_gp, q_nf, hq_ref, hq_nf⟩ :=
      ih hctx hhs_bc' ⟨hp_gp, hhs_gp⟩ (.cons hp_nf hhs_nf) he_prot.2 rfl
    cases hp_nf with
    | mk hdp hnfp =>
      cases hq_nf with
      | mk hdq hnfq =>
        exact ⟨by simp only [tmBindClosed, Bool.and_eq_true]; exact ⟨hp_bc, hq_bc⟩,
          .imp hp_gp hq_gp, .imp p_nf q_nf,
          .proofLam hp (.mk hdp hnfp) hq_ref, .mk (.imp hdp hdq) (.imp hnfp hnfq)⟩
  | @typeApp d0 ts0 hs0 e0 a pe b r hpl _ hwh htinst ih =>
    cases hc
    have ha_pl := tpPlainShape_of_TpPlain hpl
    obtain ⟨hpe_bc, hpe_gp, pe_nf, hpe_ref, hpe_nf⟩ :=
      ih hctx hhs_bc hhs_gp hhs_nf he_prot rfl
    obtain ⟨hb_bc, hb_gp, b_nf, hpe_eq, hb_nf⟩ :=
      whnfHead_norm_tall henv hnorm hctx hpe_bc hpe_gp hwh hpe_nf
    subst hpe_eq
    have hr_eq : r = tmTInst 0 a b := tmTInst_iff.mp htinst
    have hr_bc : tmBindClosed r = true := by rw [hr_eq, tmBindClosed_tinst]; exact hb_bc
    have hr_gp0 : TmGenProp env .nil r := hr_eq ▸ tmGenProp_tinst henv ha_pl hb_gp
    have hr_gp : TmGenProp env ts0 r := tmGenProp_append (ts1 := .nil) (ts2 := ts0) hr_gp0
    have hr_nf : TmNormTT env.tt r (tmTInst 0 a b_nf) :=
      hr_eq ▸ tmTInst_preserves_normTT henv hnorm ha_pl hb_bc hb_gp hb_nf
    exact ⟨hr_bc, hr_gp, tmTInst 0 a b_nf, .typeApp hpl hpe_ref (tmTInst_iff.mpr rfl), hr_nf⟩
  | @typeLam d0 e0 q _ ih =>
    cases hc
    cases hhs_nf
    obtain ⟨hq_bc, hq_gp, q_nf, hq_ref, hq_nf⟩ :=
      ih (hs := .nil) (hs_nf := .nil) plainCtx_nil rfl trivial .nil he_prot rfl
    have hfv0 : tmFv q = 0 := by
      have := tmGenProp_fv_le hq_gp; simp only [tpsLenFn] at this; omega
    cases hq_nf with
    | mk hdq hnfq =>
      exact ⟨by simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq]; exact ⟨hfv0, hq_bc⟩,
        .typeAll hq_gp, .typeAll q_nf, .typeLam hq_ref, .mk (.typeAll hdq) (.typeAll hnfq)⟩

/-- `thmCheckLazy_refines_thmCheck` generalized to `DefAcyclic` (works after acyclic realizations,
preserving the exact proof term `e`). -/
theorem thmCheckLazy_refines_thmCheck_of_defAcyclic {env : TermEnv} {kt : KnownTrie}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt) (hacyc : DefAcyclic env.tt)
    {p : Tm} {e : Pf} (hlazy : ThmCheckLazy env kt p e) :
    ThmCheckIdx env kt p e := by
  have hnorm := normalizingGenEnv_of_defAcyclic henv hacyc
  obtain ⟨hp_prot, he_prot, hp_isprop, q, hpf, hconv⟩ := hlazy
  obtain ⟨hq_bc, hq_gp, q_nf, hq_ref, hq_nf⟩ :=
    pfLazy_refines_pfRef_of_norm henv hkt hnorm (hs := .nil) (hs_nf := .nil)
      plainCtx_nil rfl trivial .nil he_prot hpf
  have hp_bc := tmBindClosed_of_prot hp_prot
  have hp_gp := tmGenProp_of_isPropEnv hp_isprop
  obtain ⟨p_nf, hp_nf⟩ := hnorm.norm_genProp .nil p hp_bc hp_gp
  have hqp : q_nf = p_nf :=
    convLazy_refines_convNormalForms_genProp henv plainCtx_nil hq_bc hp_bc hq_gp hp_gp hconv hq_nf hp_nf
  subst hqp
  exact ⟨hp_prot, he_prot, hp_isprop, q_nf, hp_nf, hq_ref⟩

/-! ## Section 4: `KnownMetaWF`, `ThmDepAcyclic`, and `DepsResolve` Structural Properties -/

/-- Structural well-formedness of a `KnownTrieMeta`:
- every `ka.axiom` entry `n` carries `deps(ns.single(n), ns.nil)`;
- every `ka.hole` entry `n` carries `deps(ns.nil, ns.single(n))`;
- every `ka.thm` entry `n` only lists existing `ka.axiom` entries in `d.axioms`
  and existing known entries (holes or filled theorems) in `d.holes`. -/
structure KnownMetaWF (kt : KnownTrieMeta) : Prop where
  axiom_deps : ∀ n p d, ktGetMetaFn kt n = .entry p .axiom_ d → d = ⟨nsSingleFn n, .nil⟩
  hole_deps : ∀ n p d, ktGetMetaFn kt n = .entry p .hole d → d = ⟨.nil, nsSingleFn n⟩
  thm_axioms : ∀ n p d a, ktGetMetaFn kt n = .entry p .thm d →
    nsHasFn d.axioms a = true → ∃ pa da, ktGetMetaFn kt a = .entry pa .axiom_ da
  thm_holes : ∀ n p d h, ktGetMetaFn kt n = .entry p .thm d →
    nsHasFn d.holes h = true → ∃ ph auth dh, ktGetMetaFn kt h = .entry ph auth dh

theorem knownMetaWF_nil : KnownMetaWF .nil where
  axiom_deps _ _ _ h := by cases h
  hole_deps _ _ _ h := by cases h
  thm_axioms _ _ _ _ h := by cases h
  thm_holes _ _ _ _ h := by cases h

/-- Direct dependency edge among knowns: `ThmDep kt y x` means `x` is a `.thm`
whose recorded `d.holes` mentions `y` (so `y` must be evaluated before `x`). -/
def ThmDep (kt : KnownTrieMeta) (y x : Name) : Prop :=
  ∃ p d, ktGetMetaFn kt x = .entry p .thm d ∧ nsHasFn d.holes y = true

/-- Well-foundedness of the theorem/filled-hole dependency graph. -/
def ThmDepAcyclic (kt : KnownTrieMeta) : Prop :=
  ∀ x : Name, Acc (ThmDep kt) x

theorem thmDepAcyclic_nil : ThmDepAcyclic .nil := fun x =>
  Acc.intro x (fun _ ⟨_, _, h, _⟩ => by cases h)

/-- Any entry in `kt` whose recorded `d.axioms` are `.axiom_` entries and `d.holes` exist in `kt`. -/
def DepsWF (kt : KnownTrieMeta) (d : Deps) : Prop :=
  (∀ a, nsHasFn d.axioms a = true → ∃ pa da, ktGetMetaFn kt a = .entry pa .axiom_ da) ∧
  (∀ h, nsHasFn d.holes h = true → ∃ ph auth dh, ktGetMetaFn kt h = .entry ph auth dh)

theorem depsWF_empty (kt : KnownTrieMeta) : DepsWF kt depsEmpty :=
  ⟨fun _ h => by simp [depsEmpty, nsHasFn] at h,
   fun _ h => by simp [depsEmpty, nsHasFn] at h⟩

theorem depsWF_union {kt : KnownTrieMeta} {d1 d2 : Deps}
    (h1 : DepsWF kt d1) (h2 : DepsWF kt d2) : DepsWF kt (depsUnionFn d1 d2) := by
  refine ⟨fun a ha => ?_, fun h hh => ?_⟩
  · simp only [depsUnionFn, nsHasFn_union, Bool.or_eq_true] at ha
    rcases ha with ha | ha
    · exact h1.1 a ha
    · exact h2.1 a ha
  · simp only [depsUnionFn, nsHasFn_union, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact h1.2 h hh
    · exact h2.2 h hh

theorem depsWF_of_entry {kt : KnownTrieMeta} (hwf : KnownMetaWF kt)
    {n : Name} {p : Tm} {auth : KnownAuth} {d : Deps}
    (hget : ktGetMetaFn kt n = .entry p auth d) : DepsWF kt d := by
  cases auth with
  | axiom_ =>
    have hd := hwf.axiom_deps n p d hget
    subst hd
    refine ⟨fun a ha => ?_, fun _ hh => by simp [nsHasFn] at hh⟩
    simp only [nsHasFn_single, decide_eq_true_eq] at ha
    subst ha
    exact ⟨p, _, hget⟩
  | hole =>
    have hd := hwf.hole_deps n p d hget
    subst hd
    refine ⟨fun _ ha => by simp [nsHasFn] at ha, fun h hh => ?_⟩
    simp only [nsHasFn_single, decide_eq_true_eq] at hh
    subst hh
    exact ⟨p, .hole, _, hget⟩
  | thm =>
    exact ⟨fun a ha => hwf.thm_axioms n p d a hget ha,
           fun h hh => hwf.thm_holes n p d h hget hh⟩

theorem pfDeps_wf {kt : KnownTrieMeta} (hwf : KnownMetaWF kt) {e : Pf} {d : Deps}
    (hd : PfDeps kt e d) : DepsWF kt d := by
  induction hd with
  | hyp => exact depsWF_empty kt
  | known hget => exact depsWF_of_entry hwf hget
  | termApp _ ih | proofLam _ ih | termLam _ ih | typeApp _ ih | typeLam _ ih => exact ih
  | proofApp _ _ ih1 ih2 => exact depsWF_union ih1 ih2

/-- Resolved dependency invariant: every resolved axiom is an `.axiom_` in `root`,
and **every resolved hole is an open `.hole` in `root`**! -/
def ResolvedDepsOpen (root : KnownTrieMeta) (r : Deps) : Prop :=
  (∀ a, nsHasFn r.axioms a = true → ∃ pa da, ktGetMetaFn root a = .entry pa .axiom_ da) ∧
  (∀ h, nsHasFn r.holes h = true → ∃ ph dh, ktGetMetaFn root h = .entry ph .hole dh)

theorem resolvedDepsOpen_empty (root : KnownTrieMeta) : ResolvedDepsOpen root depsEmpty :=
  ⟨fun _ h => by simp [depsEmpty, nsHasFn] at h,
   fun _ h => by simp [depsEmpty, nsHasFn] at h⟩

theorem resolvedDepsOpen_union {root : KnownTrieMeta} {d1 d2 : Deps}
    (h1 : ResolvedDepsOpen root d1) (h2 : ResolvedDepsOpen root d2) :
    ResolvedDepsOpen root (depsUnionFn d1 d2) := by
  refine ⟨fun a ha => ?_, fun h hh => ?_⟩
  · simp only [depsUnionFn, nsHasFn_union, Bool.or_eq_true] at ha
    rcases ha with ha | ha
    · exact h1.1 a ha
    · exact h2.1 a ha
  · simp only [depsUnionFn, nsHasFn_union, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact h1.2 h hh
    · exact h2.2 h hh

mutual
  /-- Every resolved hole returned by `NsResolve` is an open `.hole` in `root`, and
  every resolved axiom is an `.axiom_` in `root`. -/
  theorem nsResolve_holes_open {root : KnownTrieMeta} (hwf : KnownMetaWF root)
      {cur : KnownTrieMeta} {hs : NameSet} {res : Deps}
      (hres : NsResolve root cur hs res)
      (pfx : Name → Name)
      (hsub : ∀ k, ktGetMetaFn cur k = ktGetMetaFn root (pfx k))
      (hcur : ∀ k, nsHasFn hs k = true → ∃ p auth d, ktGetMetaFn cur k = .entry p auth d) :
      ResolvedDepsOpen root res := by
    match hres with
    | .nil => exact resolvedDepsOpen_empty root
    | .ktNil =>
      refine ⟨fun _ h => by simp [nsHasFn] at h, fun h hh => ?_⟩
      obtain ⟨_, _, _, hc⟩ := hcur h hh
      cases hc
    | .node (b := b) hhere hl hr =>
      have h0 : ResolvedDepsOpen root _ :=
        nsResolveHere_holes_open hwf hhere (pfx .nil) (hsub .nil)
      have hl' := nsResolve_holes_open hwf hl (fun k => pfx (.o k))
        (fun k => hsub (.o k)) (fun k hk => hcur (.o k) (by cases b <;> exact hk))
      have hr' := nsResolve_holes_open hwf hr (fun k => pfx (.i k))
        (fun k => hsub (.i k)) (fun k hk => hcur (.i k) (by cases b <;> exact hk))
      exact resolvedDepsOpen_union h0 (resolvedDepsOpen_union hl' hr')
  termination_by structural hres

  theorem nsResolveHere_holes_open {root : KnownTrieMeta} (hwf : KnownMetaWF root)
      {b : MBool} {e : KnownEntry} {auth : KnownAuth} {d res : Deps}
      (hhere : NsResolveHere root b e auth d res)
      (name : Name) (hroot : ktEntryMetaFn e auth d = ktGetMetaFn root name) :
      ResolvedDepsOpen root res := by
    match hhere with
    | .f => exact resolvedDepsOpen_empty root
    | .absent => exact resolvedDepsOpen_empty root
    | .axiom_ (p := p) =>
      have hget : ktGetMetaFn root name = .entry p .axiom_ d := hroot.symm
      have hd := hwf.axiom_deps name p d hget
      subst hd
      refine ⟨fun a ha => ?_, fun _ hh => by simp [nsHasFn] at hh⟩
      simp only [nsHasFn_single, decide_eq_true_eq] at ha
      subst ha
      exact ⟨p, _, hget⟩
    | .hole (p := p) =>
      have hget : ktGetMetaFn root name = .entry p .hole d := hroot.symm
      have hd := hwf.hole_deps name p d hget
      subst hd
      refine ⟨fun _ ha => by simp [nsHasFn] at ha, fun h hh => ?_⟩
      simp only [nsHasFn_single, decide_eq_true_eq] at hh
      subst hh
      exact ⟨p, _, hget⟩
    | .thm (p := p) hdep =>
      have hget : ktGetMetaFn root name = .entry p .thm d := hroot.symm
      exact depsResolve_holes_open hwf hdep (depsWF_of_entry hwf hget)
  termination_by structural hhere

  theorem depsResolve_holes_open {root : KnownTrieMeta} (hwf : KnownMetaWF root)
      {d res : Deps} (hdep : DepsResolve root d res) (hdwf : DepsWF root d) :
      ResolvedDepsOpen root res := by
    match hdep with
    | .empty =>
      exact ⟨hdwf.1, fun _ h => by simp [nsHasFn] at h⟩
    | .node hns =>
      have hopen := nsResolve_holes_open hwf hns id (fun _ => rfl) hdwf.2
      refine ⟨fun a ha => ?_, hopen.2⟩
      simp only [nsHasFn_union, Bool.or_eq_true] at ha
      rcases ha with ha | ha
      · exact hdwf.1 a ha
      · exact hopen.1 a ha
  termination_by structural hdep
end

/-! ## Section 5: Full Indexed Theory State & Exact Admission Transition System -/

/-- Full indexed theory state (`thy.idx`, `MegalodonKernel.module` line 259) retaining
the complete `KnownTrieMeta` (`KnownAuth` + `Deps`). -/
structure FullIdxThy where
  te : TermEnv
  rs : Names
  nseq : UNat
  kt : KnownTrieMeta
  sp : SelTrie
  sk : SelTrie
  deriving DecidableEq, Repr

/-- Empty full indexed theory for primitive table `ps` and reserved names `rs`. -/
def FullIdxThy.empty (ps : Prims) (rs : Names) : FullIdxThy :=
  { te := { ps := ps, tt := .nil }
    rs := rs
    nseq := .z
    kt := .nil
    sp := .nil
    sk := .nil }

/-- `thy.fresh-term` (`FRESH-TERM-IDX`, line 1149). -/
def FullFreshTerm (T : FullIdxThy) (n : Name) : Prop :=
  namesHasFn T.rs n = false ∧ ttGetFn T.te.tt n = .absent

/-- `thy.fresh-known` (`FRESH-KNOWN-IDX`, line 1150). -/
def FullFreshKnown (T : FullIdxThy) (n : Name) : Prop :=
  namesHasFn T.rs n = false ∧ ktGetEntryFn T.kt n = .absent

/-- Complete indexed theory admission step covering EVERY rule of `MegalodonKernel.module`
lines 1151–1161:
- `selectParamNew`, `selectParamSame`, `selectKnownNew`, `selectKnownSame`
- `admitParam`, `admitDef`, and repaired `admitDefRealizeAcyclic` (`¬ DefReachesTm T.te.tt n b`)
- `admitAxiom`, `admitHole`, `fillHole` (with exact `kt.get-meta = km.entry(p, ka.hole, d0)`,
  `pf.deps`, `deps.resolve`, and `ns.has(hs, n) = bool.f`), and `admitThm`. -/
inductive FullAdmitStep : FullIdxThy → FullIdxThy → Prop
  | selectParamNew {T : FullIdxThy} {n : Name} {a : Tp} :
      TpPoly .z a .t →
      stGetFn T.sp n = .absent →
      FullAdmitStep T { T with sp := stPutFn T.sp n (.param a) }
  | selectParamSame {T : FullIdxThy} {n : Name} {a : Tp} :
      TpPoly .z a .t →
      stGetFn T.sp n = .param a →
      FullAdmitStep T T
  | selectKnownNew {T : FullIdxThy} {n : Name} {p : Tm} :
      stGetFn T.sk n = .absent →
      FullAdmitStep T { T with sk := stPutFn T.sk n (.known p) }
  | selectKnownSame {T : FullIdxThy} {n : Name} {p : Tm} :
      stGetFn T.sk n = .known p →
      FullAdmitStep T T
  | admitParam {T : FullIdxThy} {n : Name} {a : Tp} :
      FullFreshTerm T n →
      TpPoly .z a .t →
      stGetFn T.sp n = .param a →
      FullAdmitStep T
        { T with
          te := { T.te with tt := ttPutFn T.te.tt n (.param a) T.nseq }
          nseq := .s T.nseq }
  | admitDef {T : FullIdxThy} {n : Name} {a : Tp} {b : Tm} :
      FullFreshTerm T n →
      TpPoly .z a .t →
      tmProt b = true →
      TmNf b b →
      TmInferEnv T.te .z .nil b a →
      FullAdmitStep T
        { T with
          te := { T.te with tt := ttPutFn T.te.tt n (.defn a b) T.nseq }
          nseq := .s T.nseq }
  | admitDefRealizeAcyclic {T : FullIdxThy} {n : Name} {a : Tp} {b : Tm} :
      ¬ FullFreshTerm T n →
      ttGetFn T.te.tt n = .param a →
      TpPoly .z a .t →
      tmProt b = true →
      TmNf b b →
      TmInferEnv T.te .z .nil b a →
      ¬ DefReachesTm T.te.tt n b →
      FullAdmitStep T
        { T with
          te := { T.te with tt := ttPutFn T.te.tt n (.defn a b) T.nseq }
          nseq := .s T.nseq }
  | admitAxiom {T : FullIdxThy} {n : Name} {p : Tm} :
      FullFreshKnown T n →
      tmProt p = true →
      TmIsPropEnv T.te .z .nil p →
      stGetFn T.sk n = .known p →
      FullAdmitStep T
        { T with
          nseq := .s T.nseq
          kt := ktPutMetaFn T.kt n (.known p) .axiom_ ⟨nsSingleFn n, .nil⟩ }
  | admitHole {T : FullIdxThy} {n : Name} {p : Tm} :
      FullFreshKnown T n →
      tmProt p = true →
      TmIsPropEnv T.te .z .nil p →
      FullAdmitStep T
        { T with
          nseq := .s T.nseq
          kt := ktPutMetaFn T.kt n (.known p) .hole ⟨.nil, nsSingleFn n⟩ }
  | fillHole {T : FullIdxThy} {n : Name} {p : Tm} {e : Pf} {d0 d1 : Deps} {axs hs : NameSet} :
      ktGetMetaFn T.kt n = .entry p .hole d0 →
      ThmCheckLazy T.te T.kt.erase p e →
      PfDeps T.kt e d1 →
      DepsResolve T.kt d1 ⟨axs, hs⟩ →
      nsHasFn hs n = false →
      FullAdmitStep T
        { T with
          nseq := .s T.nseq
          kt := ktPutMetaFn T.kt n (.known p) .thm ⟨axs, hs⟩ }
  | admitThm {T : FullIdxThy} {n : Name} {p : Tm} {e : Pf} {d1 d2 : Deps} :
      FullFreshKnown T n →
      ThmCheckLazy T.te T.kt.erase p e →
      PfDeps T.kt e d1 →
      DepsResolve T.kt d1 d2 →
      FullAdmitStep T
        { T with
          nseq := .s T.nseq
          kt := ktPutMetaFn T.kt n (.known p) .thm d2 }

/-- Multi-step reachability from `FullIdxThy.empty ps rs` under `FullAdmitStep`. -/
inductive FullReachableThy (ps : Prims) (rs : Names) : FullIdxThy → Prop
  | empty : FullReachableThy ps rs (FullIdxThy.empty ps rs)
  | step {T₁ T₂ : FullIdxThy} :
      FullReachableThy ps rs T₁ → FullAdmitStep T₁ T₂ → FullReachableThy ps rs T₂

/-! ## Section 6: Preservation of All Structural Invariants -/

/-- Every single `FullAdmitStep` preserves `WellTypedEnv`, `WellFormedKnowns`, `DefAcyclic`,
`KnownMetaWF`, and `ThmDepAcyclic`. -/
theorem fullAdmitStep_preserves_invariants {T₁ T₂ : FullIdxThy}
    (hstep : FullAdmitStep T₁ T₂)
    (henv : WellTypedEnv T₁.te)
    (hkt : WellFormedKnowns T₁.te T₁.kt.erase)
    (hdef : DefAcyclic T₁.te.tt)
    (hmwf : KnownMetaWF T₁.kt)
    (hdep : ThmDepAcyclic T₁.kt) :
    WellTypedEnv T₂.te ∧ WellFormedKnowns T₂.te T₂.kt.erase ∧ DefAcyclic T₂.te.tt ∧
      KnownMetaWF T₂.kt ∧ ThmDepAcyclic T₂.kt := by
  cases hstep with
  | selectParamNew _ _ | selectParamSame _ _ | selectKnownNew _ | selectKnownSame _ =>
    exact ⟨henv, hkt, hdef, hmwf, hdep⟩
  | @admitParam n a hfresh hpoly _ =>
    rcases T₁ with ⟨⟨ps, tt⟩, rs, nseq, kt, sp, sk⟩
    have habs : ttGetFn tt n = .absent := hfresh.2
    have hmono : ∀ k e, ttGetFn tt k = e → e ≠ .absent →
        ttGetFn (ttPutFn tt n (.param a) nseq) k = e := by
      intro k e hget hne
      have hkn : n ≠ k := fun heq => by subst heq; rw [habs] at hget; exact hne hget.symm
      rw [ttGetFn_ttPutFn_ne tt hkn]; exact hget
    have ha_closed := tpPoly_zero_sound hpoly
    have henv' : WellTypedEnv ⟨ps, ttPutFn tt n (.param a) nseq⟩ :=
      { prims_closed := henv.prims_closed
        params_closed := fun k ty hget => by
          by_cases hk : k = n
          · subst hk; rw [ttGetFn_ttPutFn_eq] at hget; cases hget; exact ha_closed
          · rw [ttGetFn_ttPutFn_ne tt (Ne.symm hk)] at hget
            exact henv.params_closed k ty hget
        defs_ok := fun k ty body hget => by
          by_cases hk : k = n
          · subst hk; rw [ttGetFn_ttPutFn_eq] at hget; cases hget
          · rw [ttGetFn_ttPutFn_ne tt (Ne.symm hk)] at hget
            obtain ⟨h1, h2, h3, h4, h5, h6⟩ := henv.defs_ok k ty body hget
            exact ⟨h1, h2, h3, h4, h5, tmInferEnv_mono_tt hmono h6⟩ }
    have hkt' : WellFormedKnowns ⟨ps, ttPutFn tt n (.param a) nseq⟩ kt.erase := fun k p hget => by
      obtain ⟨hp1, hp2⟩ := hkt k p hget
      exact ⟨hp1, tmIsPropEnv_mono_tt hmono hp2⟩
    exact ⟨henv', hkt', defAcyclic_admitParam hdef habs, hmwf, hdep⟩
  | @admitDef n a b hfresh hpoly hprot _ hinf =>
    rcases T₁ with ⟨⟨ps, tt⟩, rs, nseq, kt, sp, sk⟩
    have habs : ttGetFn tt n = .absent := hfresh.2
    have hmono : ∀ k e, ttGetFn tt k = e → e ≠ .absent →
        ttGetFn (ttPutFn tt n (.defn a b) nseq) k = e := by
      intro k e hget hne
      have hkn : n ≠ k := fun heq => by subst heq; rw [habs] at hget; exact hne hget.symm
      rw [ttGetFn_ttPutFn_ne tt hkn]; exact hget
    have ha_closed := tpPoly_zero_sound hpoly
    have hb_fv_ftv := tmInferEnv_fv_ftv hinf
    have hb_fv0 : tmFv b = 0 := by have := hb_fv_ftv.1; simp [tpsLenFn] at this; omega
    have hb_ftv0 : tmFtv b = 0 := by have := hb_fv_ftv.2; simp [UNat.toNat_z] at this; omega
    have hb_no_n : tmMentions n b = false := tmInferEnv_no_absent hinf habs
    have hb_inf' : TmInferEnv ⟨ps, ttPutFn tt n (.defn a b) nseq⟩ .z .nil b a :=
      tmInferEnv_mono_tt hmono hinf
    have henv' : WellTypedEnv ⟨ps, ttPutFn tt n (.defn a b) nseq⟩ :=
      { prims_closed := henv.prims_closed
        params_closed := fun k ty hget => by
          by_cases hk : k = n
          · subst hk; rw [ttGetFn_ttPutFn_eq] at hget; cases hget
          · rw [ttGetFn_ttPutFn_ne tt (Ne.symm hk)] at hget
            exact henv.params_closed k ty hget
        defs_ok := fun k ty body hget => by
          by_cases hk : k = n
          · subst hk; rw [ttGetFn_ttPutFn_eq] at hget; cases hget
            exact ⟨ha_closed.1, ha_closed.2, hb_fv0, hb_ftv0, hprot, hb_inf'⟩
          · rw [ttGetFn_ttPutFn_ne tt (Ne.symm hk)] at hget
            obtain ⟨h1, h2, h3, h4, h5, h6⟩ := henv.defs_ok k ty body hget
            exact ⟨h1, h2, h3, h4, h5, tmInferEnv_mono_tt hmono h6⟩ }
    have hkt' : WellFormedKnowns ⟨ps, ttPutFn tt n (.defn a b) nseq⟩ kt.erase := fun k p hget => by
      obtain ⟨hp1, hp2⟩ := hkt k p hget
      exact ⟨hp1, tmIsPropEnv_mono_tt hmono hp2⟩
    exact ⟨henv', hkt', defAcyclic_admitDef henv hdef habs hb_no_n, hmwf, hdep⟩
  | @admitDefRealizeAcyclic n a b _ hparam hpoly hprot _ hinf hnoReach =>
    rcases T₁ with ⟨⟨ps, tt⟩, rs, nseq, kt, sp, sk⟩
    have ha_closed := tpPoly_zero_sound hpoly
    have hb_fv_ftv := tmInferEnv_fv_ftv hinf
    have hb_fv0 : tmFv b = 0 := by have := hb_fv_ftv.1; simp [tpsLenFn] at this; omega
    have hb_ftv0 : tmFtv b = 0 := by have := hb_fv_ftv.2; simp [UNat.toNat_z] at this; omega
    have hb_inf' : TmInferEnv ⟨ps, ttPutFn tt n (.defn a b) nseq⟩ .z .nil b a :=
      tmInferEnv_realize hparam hinf
    have henv' : WellTypedEnv ⟨ps, ttPutFn tt n (.defn a b) nseq⟩ :=
      { prims_closed := henv.prims_closed
        params_closed := fun k ty hget => by
          by_cases hk : k = n
          · subst hk; rw [ttGetFn_ttPutFn_eq] at hget; cases hget
          · rw [ttGetFn_ttPutFn_ne tt (Ne.symm hk)] at hget
            exact henv.params_closed k ty hget
        defs_ok := fun k ty body hget => by
          by_cases hk : k = n
          · subst hk; rw [ttGetFn_ttPutFn_eq] at hget; cases hget
            exact ⟨ha_closed.1, ha_closed.2, hb_fv0, hb_ftv0, hprot, hb_inf'⟩
          · rw [ttGetFn_ttPutFn_ne tt (Ne.symm hk)] at hget
            obtain ⟨h1, h2, h3, h4, h5, h6⟩ := henv.defs_ok k ty body hget
            exact ⟨h1, h2, h3, h4, h5, tmInferEnv_realize hparam h6⟩ }
    have hkt' : WellFormedKnowns ⟨ps, ttPutFn tt n (.defn a b) nseq⟩ kt.erase := fun k p hget => by
      obtain ⟨hp1, hp2⟩ := hkt k p hget
      exact ⟨hp1, tmIsPropEnv_realize hparam hp2⟩
    exact ⟨henv', hkt', defAcyclic_realize hdef hnoReach, hmwf, hdep⟩
  | @admitAxiom n p hfresh hprot hprop _ =>
    let kt' := ktPutMetaFn T₁.kt n (.known p) .axiom_ ⟨nsSingleFn n, .nil⟩
    have habs : ktGetMetaFn T₁.kt n = .absent := ktGetMetaFn_of_getEntry_absent hfresh.2
    have hkt' : WellFormedKnowns T₁.te kt'.erase := by
      intro k q hget
      rw [← ktGetEntryFn_eq_erase] at hget
      by_cases hk : k = n
      · subst hk; rw [ktGetEntryFn_ktPutMetaFn_eq] at hget; cases hget; exact ⟨hprot, hprop⟩
      · rw [ktGetEntryFn_ktPutMetaFn_ne _ (Ne.symm hk), ktGetEntryFn_eq_erase] at hget
        exact hkt k q hget
    have hmwf' : KnownMetaWF kt' :=
      { axiom_deps := fun k q d hget => by
          by_cases hk : k = n
          · subst hk; rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget; rfl
          · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
            exact hmwf.axiom_deps k q d hget
        hole_deps := fun k q d hget => by
          by_cases hk : k = n
          · subst hk; rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
          · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
            exact hmwf.hole_deps k q d hget
        thm_axioms := fun k q d a hget ha => by
          by_cases hk : k = n
          · subst hk; rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
          · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
            obtain ⟨pa, da, hga⟩ := hmwf.thm_axioms k q d a hget ha
            have hne : a ≠ n := fun heq => by subst heq; rw [habs] at hga; cases hga
            exact ⟨pa, da, by rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hne)]; exact hga⟩
        thm_holes := fun k q d h hget hh => by
          by_cases hk : k = n
          · subst hk; rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
          · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
            obtain ⟨ph, ah, dh, hgh⟩ := hmwf.thm_holes k q d h hget hh
            have hne : h ≠ n := fun heq => by subst heq; rw [habs] at hgh; cases hgh
            exact ⟨ph, ah, dh, by rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hne)]; exact hgh⟩ }
    have hdep' : ThmDepAcyclic kt' := by
      have hsame : ∀ y x, ThmDep kt' y x → ThmDep T₁.kt y x := by
        intro y x ⟨q, d, hget, hy⟩
        by_cases hx : x = n
        · subst hx; rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
        · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hx)] at hget
          exact ⟨q, d, hget, hy⟩
      intro x
      induction hdep x with
      | intro x _ ih => exact Acc.intro x (fun y hy => ih y (hsame y x hy))
    exact ⟨henv, hkt', hdef, hmwf', hdep'⟩
  | @admitHole n p hfresh hprot hprop =>
    let kt' := ktPutMetaFn T₁.kt n (.known p) .hole ⟨.nil, nsSingleFn n⟩
    have habs : ktGetMetaFn T₁.kt n = .absent := ktGetMetaFn_of_getEntry_absent hfresh.2
    have hkt' : WellFormedKnowns T₁.te kt'.erase := by
      intro k q hget
      rw [← ktGetEntryFn_eq_erase] at hget
      by_cases hk : k = n
      · subst hk; rw [ktGetEntryFn_ktPutMetaFn_eq] at hget; cases hget; exact ⟨hprot, hprop⟩
      · rw [ktGetEntryFn_ktPutMetaFn_ne _ (Ne.symm hk), ktGetEntryFn_eq_erase] at hget
        exact hkt k q hget
    have hmwf' : KnownMetaWF kt' :=
      { axiom_deps := fun k q d hget => by
          by_cases hk : k = n
          · subst hk; rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
          · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
            exact hmwf.axiom_deps k q d hget
        hole_deps := fun k q d hget => by
          by_cases hk : k = n
          · subst hk; rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget; rfl
          · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
            exact hmwf.hole_deps k q d hget
        thm_axioms := fun k q d a hget ha => by
          by_cases hk : k = n
          · subst hk; rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
          · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
            obtain ⟨pa, da, hga⟩ := hmwf.thm_axioms k q d a hget ha
            have hne : a ≠ n := fun heq => by subst heq; rw [habs] at hga; cases hga
            exact ⟨pa, da, by rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hne)]; exact hga⟩
        thm_holes := fun k q d h hget hh => by
          by_cases hk : k = n
          · subst hk; rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
          · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
            obtain ⟨ph, ah, dh, hgh⟩ := hmwf.thm_holes k q d h hget hh
            have hne : h ≠ n := fun heq => by subst heq; rw [habs] at hgh; cases hgh
            exact ⟨ph, ah, dh, by rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hne)]; exact hgh⟩ }
    have hdep' : ThmDepAcyclic kt' := by
      have hsame : ∀ y x, ThmDep kt' y x → ThmDep T₁.kt y x := by
        intro y x ⟨q, d, hget, hy⟩
        by_cases hx : x = n
        · subst hx; rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
        · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hx)] at hget
          exact ⟨q, d, hget, hy⟩
      intro x
      induction hdep x with
      | intro x _ ih => exact Acc.intro x (fun y hy => ih y (hsame y x hy))
    exact ⟨henv, hkt', hdef, hmwf', hdep'⟩
  | @fillHole n p e d0 d1 axs hs hhole hlazy hpfdeps hresolve hnoSelf =>
    let kt' := ktPutMetaFn T₁.kt n (.known p) .thm ⟨axs, hs⟩
    have hopen : ResolvedDepsOpen T₁.kt ⟨axs, hs⟩ :=
      depsResolve_holes_open hmwf hresolve (pfDeps_wf hmwf hpfdeps)
    have hkt' : WellFormedKnowns T₁.te kt'.erase := by
      intro k q hget
      rw [← ktGetEntryFn_eq_erase] at hget
      by_cases hk : k = n
      · subst hk; rw [ktGetEntryFn_ktPutMetaFn_eq] at hget; cases hget
        exact ⟨hlazy.1, hlazy.2.2.1⟩
      · rw [ktGetEntryFn_ktPutMetaFn_ne _ (Ne.symm hk), ktGetEntryFn_eq_erase] at hget
        exact hkt k q hget
    have hmwf' : KnownMetaWF kt' :=
      { axiom_deps := fun k q d hget => by
          by_cases hk : k = n
          · subst hk; rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
          · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
            exact hmwf.axiom_deps k q d hget
        hole_deps := fun k q d hget => by
          by_cases hk : k = n
          · subst hk; rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
          · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
            exact hmwf.hole_deps k q d hget
        thm_axioms := fun k q d a hget ha => by
          by_cases hk : k = n
          · rcases hk with rfl
            rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
            obtain ⟨pa, da, hga⟩ := hopen.1 a ha
            have hne : a ≠ k := fun heq => by subst heq; rw [hhole] at hga; cases hga
            exact ⟨pa, da, by rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hne)]; exact hga⟩
          · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
            obtain ⟨pa, da, hga⟩ := hmwf.thm_axioms k q d a hget ha
            have hne : a ≠ n := fun heq => by subst heq; rw [hhole] at hga; cases hga
            exact ⟨pa, da, by rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hne)]; exact hga⟩
        thm_holes := fun k q d h hget hh => by
          by_cases hk : k = n
          · rcases hk with rfl
            rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
            obtain ⟨ph, dh, hgh⟩ := hopen.2 h hh
            have hne : h ≠ k := fun heq => by subst heq; rw [hnoSelf] at hh; cases hh
            exact ⟨ph, .hole, dh, by rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hne)]; exact hgh⟩
          · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
            obtain ⟨ph, ah, dh, hgh⟩ := hmwf.thm_holes k q d h hget hh
            by_cases hhn : h = n
            · subst hhn
              exact ⟨p, .thm, ⟨axs, hs⟩, ktGetMetaFn_ktPutMetaFn_eq _ _ _ _ _⟩
            · exact ⟨ph, ah, dh, by rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hhn)]; exact hgh⟩ }
    -- Crucially: every `h ∈ hs` is an OPEN `.hole` in `T₁.kt` and `h ≠ n` (`hnoSelf`),
    -- so `h` is STILL an open `.hole` in `kt'` (zero `ThmDep kt'` predecessors!).
    have hacc_n : Acc (ThmDep kt') n := by
      refine Acc.intro n (fun h ⟨q, d, hget, hh⟩ => ?_)
      rw [ktGetMetaFn_ktPutMetaFn_eq] at hget
      cases hget
      obtain ⟨ph, dh, hgh⟩ := hopen.2 h hh
      have hne : h ≠ n := fun heq => by subst heq; rw [hnoSelf] at hh; cases hh
      have hgh' : ktGetMetaFn kt' h = .entry ph .hole dh := by
        rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hne)]; exact hgh
      exact Acc.intro h (fun z ⟨qz, dz, hgz, _⟩ => by rw [hgh'] at hgz; cases hgz)
    have hdep' : ThmDepAcyclic kt' := by
      intro x
      induction hdep x with
      | intro x _ ih =>
        by_cases hx : x = n
        · subst hx; exact hacc_n
        · refine Acc.intro x (fun y ⟨q, d, hget, hy⟩ => ?_)
          rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hx)] at hget
          exact ih y ⟨q, d, hget, hy⟩
    exact ⟨henv, hkt', hdef, hmwf', hdep'⟩
  | @admitThm n p e d1 d2 hfresh hlazy hpfdeps hresolve =>
    let kt' := ktPutMetaFn T₁.kt n (.known p) .thm d2
    have habs : ktGetMetaFn T₁.kt n = .absent := ktGetMetaFn_of_getEntry_absent hfresh.2
    have hopen : ResolvedDepsOpen T₁.kt d2 :=
      depsResolve_holes_open hmwf hresolve (pfDeps_wf hmwf hpfdeps)
    have hkt' : WellFormedKnowns T₁.te kt'.erase := by
      intro k q hget
      rw [← ktGetEntryFn_eq_erase] at hget
      by_cases hk : k = n
      · subst hk; rw [ktGetEntryFn_ktPutMetaFn_eq] at hget; cases hget
        exact ⟨hlazy.1, hlazy.2.2.1⟩
      · rw [ktGetEntryFn_ktPutMetaFn_ne _ (Ne.symm hk), ktGetEntryFn_eq_erase] at hget
        exact hkt k q hget
    have hmwf' : KnownMetaWF kt' :=
      { axiom_deps := fun k q d hget => by
          by_cases hk : k = n
          · subst hk; rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
          · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
            exact hmwf.axiom_deps k q d hget
        hole_deps := fun k q d hget => by
          by_cases hk : k = n
          · subst hk; rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
          · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
            exact hmwf.hole_deps k q d hget
        thm_axioms := fun k q d a hget ha => by
          by_cases hk : k = n
          · rcases hk with rfl
            rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
            obtain ⟨pa, da, hga⟩ := hopen.1 a ha
            have hne : a ≠ k := fun heq => by subst heq; rw [habs] at hga; cases hga
            exact ⟨pa, da, by rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hne)]; exact hga⟩
          · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
            obtain ⟨pa, da, hga⟩ := hmwf.thm_axioms k q d a hget ha
            have hne : a ≠ n := fun heq => by subst heq; rw [habs] at hga; cases hga
            exact ⟨pa, da, by rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hne)]; exact hga⟩
        thm_holes := fun k q d h hget hh => by
          by_cases hk : k = n
          · rcases hk with rfl
            rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
            obtain ⟨ph, dh, hgh⟩ := hopen.2 h hh
            have hne : h ≠ k := fun heq => by subst heq; rw [habs] at hgh; cases hgh
            exact ⟨ph, .hole, dh, by rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hne)]; exact hgh⟩
          · rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hk)] at hget
            obtain ⟨ph, ah, dh, hgh⟩ := hmwf.thm_holes k q d h hget hh
            have hne : h ≠ n := fun heq => by subst heq; rw [habs] at hgh; cases hgh
            exact ⟨ph, ah, dh, by rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hne)]; exact hgh⟩ }
    have hacc_ne : ∀ x, x ≠ n → Acc (ThmDep kt') x := by
      intro x
      induction hdep x with
      | intro x _ ih =>
        intro hne
        refine Acc.intro x (fun y ⟨q, d, hget, hy⟩ => ?_)
        rw [ktGetMetaFn_ktPutMetaFn_ne _ (Ne.symm hne)] at hget
        have hyne : y ≠ n := by
          intro heq; subst heq
          obtain ⟨_, _, _, hgy⟩ := hmwf.thm_holes x q d y hget hy
          rw [habs] at hgy; cases hgy
        exact ih y ⟨q, d, hget, hy⟩ hyne
    have hdep' : ThmDepAcyclic kt' := by
      intro x
      by_cases hx : x = n
      · subst hx
        refine Acc.intro x (fun y ⟨q, d, hget, hy⟩ => ?_)
        rw [ktGetMetaFn_ktPutMetaFn_eq] at hget; cases hget
        obtain ⟨ph, dh, hgy⟩ := hopen.2 y hy
        have hyne : y ≠ x := fun heq => by subst heq; rw [habs] at hgy; cases hgy
        exact hacc_ne y hyne
      · exact hacc_ne x hx
    exact ⟨henv, hkt', hdef, hmwf', hdep'⟩

/-- **Closed Structural Invariant Theorem:** every theory reachable from
`FullIdxThy.empty ps rs` (with `PrimsClosed ps`) satisfies all five kernel invariants:
`WellTypedEnv`, `WellFormedKnowns`, `DefAcyclic`, `KnownMetaWF`, and `ThmDepAcyclic`. -/
theorem fullReachableThy_invariants {ps : Prims} {rs : Names} {T : FullIdxThy}
    (hps : PrimsClosed ps) (hreach : FullReachableThy ps rs T) :
    WellTypedEnv T.te ∧ WellFormedKnowns T.te T.kt.erase ∧ DefAcyclic T.te.tt ∧
      KnownMetaWF T.kt ∧ ThmDepAcyclic T.kt := by
  induction hreach with
  | empty =>
    exact ⟨{ prims_closed := hps
             params_closed := fun _ _ h => by cases h
             defs_ok := fun _ _ _ h => by cases h },
           (fun _ _ h => by cases h),
           defAcyclic_nil,
           knownMetaWF_nil,
           thmDepAcyclic_nil⟩
  | step _ hstep ih =>
    exact fullAdmitStep_preserves_invariants hstep ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2

/-! ## Section 7: Positive & Negative Controls -/

namespace Controls

private def ctrlX : Name := .o .nil
private def ctrlD : Name := .i .nil
private def ctrlY : Name := .o (.o .nil)
private def ctrlH : Name := .i (.o .nil)
private def ctrlT : Name := .i (.i .nil)
private def falseProp : Tm := .all .prop (.db .z)

/-- **Negative control 1 (2-definition realization cycle refused):**
After `param X : prop`, `def D : prop := X`, attempting to realize `X := D -> False`
is refused by `FullAdmitStep.admitDefRealizeAcyclic` because `X` is transitively reachable
from `D -> False` via `D := X`. -/
theorem two_def_realization_cycle_refused :
    let T0 := FullIdxThy.empty .nil .nil
    let T01 := { T0 with sp := stPutFn T0.sp ctrlX (.param .prop) }
    let T1 : FullIdxThy :=
      { T01 with
        te := { T01.te with tt := ttPutFn T01.te.tt ctrlX (.param .prop) T01.nseq }
        nseq := .s T01.nseq }
    let T2 : FullIdxThy :=
      { T1 with
        te := { T1.te with tt := ttPutFn T1.te.tt ctrlD (.defn .prop (.named ctrlX)) T1.nseq }
        nseq := .s T1.nseq }
    let cyclicBody : Tm := .imp (.named ctrlD) falseProp
    FullReachableThy .nil .nil T2 ∧
    DefReachesTm T2.te.tt ctrlX cyclicBody ∧
    ∀ T3 : FullIdxThy,
      T3.te.tt = ttPutFn T2.te.tt ctrlX (.defn .prop cyclicBody) T2.nseq →
      ¬ FullAdmitStep T2 T3 := by
  intro T0 T01 T1 T2 cyclicBody
  have hS : FullAdmitStep T0 T01 := .selectParamNew .prop rfl
  have hP : FullAdmitStep T01 T1 := .admitParam ⟨rfl, rfl⟩ .prop (by decide)
  have hgetX1 : ttGetFn T1.te.tt ctrlX = .param .prop := by decide
  have hD : FullAdmitStep T1 T2 :=
    .admitDef ⟨rfl, by decide⟩ .prop rfl .named
      (.named (ttGet_iff.mpr hgetX1.symm) .param)
  have hReach2 : FullReachableThy .nil .nil T2 :=
    .step (.step (.step .empty hS) hP) hD
  have hgetD2 : ttGetFn T2.te.tt ctrlD = .defn .prop (.named ctrlX) := by decide
  have hReachCycle : DefReachesTm T2.te.tt ctrlX cyclicBody :=
    ⟨ctrlD, by decide, .single ⟨.prop, .named ctrlX, hgetD2, by decide⟩⟩
  refine ⟨hReach2, hReachCycle, fun T3 hT3 hstep => ?_⟩
  have hgetX2 : ttGetFn T2.te.tt ctrlX = .param .prop := by decide
  have hgetX3 : ttGetFn T3.te.tt ctrlX = .defn .prop cyclicBody := by
    rw [hT3, ttGetFn_ttPutFn_eq]
  cases hstep with
  | selectParamNew _ _ | selectParamSame _ _ | selectKnownNew _ | selectKnownSame _
  | admitAxiom _ _ _ _ | admitHole _ _ _ | fillHole _ _ _ _ _ | admitThm _ _ _ _ =>
    rw [hgetX2] at hgetX3; cases hgetX3
  | @admitParam n _ _ _ _ =>
    by_cases hn : n = ctrlX
    · subst hn; rw [ttGetFn_ttPutFn_eq] at hgetX3; cases hgetX3
    · rw [ttGetFn_ttPutFn_ne _ hn, hgetX2] at hgetX3; cases hgetX3
  | @admitDef n _ _ hfresh _ _ _ _ =>
    by_cases hn : n = ctrlX
    · subst hn; have := hfresh.2; rw [hgetX2] at this; cases this
    · rw [ttGetFn_ttPutFn_ne _ hn, hgetX2] at hgetX3; cases hgetX3
  | @admitDefRealizeAcyclic n _ b _ _ _ _ _ _ hnoR =>
    by_cases hn : n = ctrlX
    · subst hn
      rw [ttGetFn_ttPutFn_eq] at hgetX3
      cases hgetX3
      exact hnoR hReachCycle
    · rw [ttGetFn_ttPutFn_ne _ hn, hgetX2] at hgetX3; cases hgetX3

/-- **Positive control (legitimate acyclic realization of an already-mentioned parameter):**
After `param Y : prop`, `param X : prop`, `def D : prop := X`, realizing `X := Y`
IS accepted by `FullAdmitStep.admitDefRealizeAcyclic` and preserves `DefAcyclic`. -/
theorem acyclic_realization_of_mentioned_param_accepted :
    ∃ T : FullIdxThy,
      FullReachableThy .nil .nil T ∧
      ttGetFn T.te.tt ctrlD = .defn .prop (.named ctrlX) ∧
      ttGetFn T.te.tt ctrlX = .defn .prop (.named ctrlY) ∧
      DefAcyclic T.te.tt := by
  let T0 := FullIdxThy.empty .nil .nil
  let T0a := { T0 with sp := stPutFn T0.sp ctrlY (.param .prop) }
  let T0b := { T0a with sp := stPutFn T0a.sp ctrlX (.param .prop) }
  let T1 : FullIdxThy :=
    { T0b with
      te := { T0b.te with tt := ttPutFn T0b.te.tt ctrlY (.param .prop) T0b.nseq }
      nseq := .s T0b.nseq }
  let T2 : FullIdxThy :=
    { T1 with
      te := { T1.te with tt := ttPutFn T1.te.tt ctrlX (.param .prop) T1.nseq }
      nseq := .s T1.nseq }
  let T3 : FullIdxThy :=
    { T2 with
      te := { T2.te with tt := ttPutFn T2.te.tt ctrlD (.defn .prop (.named ctrlX)) T2.nseq }
      nseq := .s T2.nseq }
  let T4 : FullIdxThy :=
    { T3 with
      te := { T3.te with tt := ttPutFn T3.te.tt ctrlX (.defn .prop (.named ctrlY)) T3.nseq }
      nseq := .s T3.nseq }
  have hS1 : FullAdmitStep T0 T0a := .selectParamNew .prop rfl
  have hS2 : FullAdmitStep T0a T0b := .selectParamNew .prop (by decide)
  have hPY : FullAdmitStep T0b T1 := .admitParam ⟨rfl, rfl⟩ .prop (by decide)
  have hPX : FullAdmitStep T1 T2 := .admitParam ⟨rfl, by decide⟩ .prop (by decide)
  have hgetX2 : ttGetFn T2.te.tt ctrlX = .param .prop := by decide
  have hD : FullAdmitStep T2 T3 :=
    .admitDef ⟨rfl, by decide⟩ .prop rfl .named
      (.named (ttGet_iff.mpr hgetX2.symm) .param)
  have hgetX3 : ttGetFn T3.te.tt ctrlX = .param .prop := by decide
  have hgetY3 : ttGetFn T3.te.tt ctrlY = .param .prop := by decide
  have hnoReach : ¬ DefReachesTm T3.te.tt ctrlX (.named ctrlY) := by
    rintro ⟨k, hk, hrt⟩
    have hkeq : k = ctrlY := by
      simp only [tmMentions, beq_iff_eq] at hk; exact hk.symm
    subst hkeq
    cases hrt with
    | tail _ hstep =>
      rcases hstep with ⟨a, b, hget, _⟩
      rw [hgetY3] at hget; cases hget
  have hReal : FullAdmitStep T3 T4 :=
    .admitDefRealizeAcyclic
      (fun h => by have := h.2; rw [hgetX3] at this; cases this)
      hgetX3 .prop rfl .named (.named (ttGet_iff.mpr hgetY3.symm) .param) hnoReach
  have hReach4 : FullReachableThy .nil .nil T4 :=
    .step (.step (.step (.step (.step (.step .empty hS1) hS2) hPY) hPX) hD) hReal
  have hinv := fullReachableThy_invariants primsClosed_nil hReach4
  exact ⟨T4, hReach4, by decide, by decide, hinv.2.2.1⟩

/-- **Negative control 2 (indirect circular hole fill refused):**
Admitting a hole `H : False`, then admitting a theorem `T : False` proved by `Pf.known H`,
and then attempting to fill `H` using `Pf.known T` is refused by `FILL-HOLE-IDX`'s
`ns.has(hs, H) = bool.f` guard (after `deps.resolve` traces `T -> H`). -/
theorem indirect_circular_hole_fill_refused :
    let T0 := FullIdxThy.empty .nil .nil
    let T1 : FullIdxThy :=
      { T0 with
        nseq := .s T0.nseq
        kt := ktPutMetaFn T0.kt ctrlH (.known falseProp) .hole ⟨.nil, nsSingleFn ctrlH⟩ }
    let T2 : FullIdxThy :=
      { T1 with
        nseq := .s T1.nseq
        kt := ktPutMetaFn T1.kt ctrlT (.known falseProp) .thm ⟨.nil, nsSingleFn ctrlH⟩ }
    ∀ (d1 : Deps) (axs hs : NameSet),
      PfDeps T2.kt (.known ctrlT) d1 →
      DepsResolve T2.kt d1 ⟨axs, hs⟩ →
      nsHasFn hs ctrlH = true := by
  intro T0 T1 T2 d1 axs hs hpf hres
  cases hpf with
  | known hgetT =>
    have hT : ktGetMetaFn T2.kt ctrlT = .entry falseProp .thm ⟨.nil, nsSingleFn ctrlH⟩ := by decide
    rw [hT] at hgetT; cases hgetT
    cases hres with
    | node hns =>
      -- `T2.kt` maps `ctrlH = .i (.o .nil)` to `.entry falseProp .hole ⟨.nil, nsSingleFn ctrlH⟩`
      cases hns with
      | node _ _ hns1 =>
        cases hns1 with
        | node _ hns2 _ =>
          cases hns2 with
          | node hhere _ _ =>
            cases hhere with
            | hole =>
              simp [depsUnionFn, nsHasFn_union, nsHasFn_single]

end Controls

/-! ## Axiom audit -/

#print axioms tmDeltaTT_exists_of_defAcyclic
#print axioms normalizingGenEnv_of_defAcyclic
#print axioms thmCheckLazy_refines_thmCheck_of_defAcyclic
#print axioms depsResolve_holes_open
#print axioms fullAdmitStep_preserves_invariants
#print axioms fullReachableThy_invariants
#print axioms Controls.two_def_realization_cycle_refused
#print axioms Controls.acyclic_realization_of_mentioned_param_accepted
#print axioms Controls.indirect_circular_hole_fill_refused

end Mettapedia.Languages.Megalodon.KernelExactAdmission
