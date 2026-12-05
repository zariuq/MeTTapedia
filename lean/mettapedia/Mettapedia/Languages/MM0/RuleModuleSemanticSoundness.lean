import Mettapedia.Languages.MM0.RuleModuleBindings
import Mettapedia.Languages.MM0.Kernel.TheoryInvariant

/-!
# Soundness of `MM0Kernel.module` (Phase B Semantic Route)

This file formalizes the Phase B semantic route of `MM0Kernel.module` — hash-consed
expressions (`Expr`), context and dummy checking (`sem.check-ctx`, `sem.check-dummies`),
expression typing and support (`sem.infer.m`), binder-sensitive free variables (`sem.fv.m`),
simultaneous substitution (`sem.subst`), admissible theorem substitution with DV checking
(`sem.check-admissible-infos`), fresh dummy unfolding (`sem.check-fresh-dummies`), explicit
conversion witnesses (`sem.conv-check.m`), explicit proof witnesses (`sem.proof-check.m`),
and pure sequential theory admission (`sem.admit-{sort,term,def,axiom,thm}`) — and refines
them directly onto the independent MM0 kernel metatheory in
`Mettapedia.Languages.MM0.Kernel`:

1. **Bitset-to-`Finset` bridge (`bitFinset`)** — connects `MM0Kernel.module`'s canonical
   `DepSet` operations (`ds.or`, `ds.and`, `ds.andnot`, `ds.single`, `ds.subset`,
   `ds.disjoint`, proved against `Nat` bitwise arithmetic in `RuleModuleBindings.lean`)
   to `Finset Nat` operations (`∪`, `∩`, `\`, `{k}`, `⊆`, `Disjoint`).
2. **Hash-consed `SemExpr` & `(block "expr equality" "expr.eq" ...)` (`exprEq_binding`)** —
   proves that structural equality `expr.eq` agrees with `=`, embeds injectively into
   `Kernel.Preterm` (`SemExpr.toPreterm_injective`), and equals O(1) interned handle
   identity via `RuleModuleInterning.interning_eq_iff`.
3. **Typing, support, free variables, substitution, admissibility, fresh dummies** —
   `semCheckCtx_sound`, `semCheckDummies_sound`, `semInfer_sound`, `semFv_sound`,
   `semSubst_sound`, `semCheckAdmissible_sound`, `semCheckFreshDummies_sound`.
4. **Conversions and proof witnesses** —
   `semConvCheck_sound` (refining onto `Kernel.ConvWitness.Checks` and `Kernel.Converts`)
   and `semProofCheck_sound` (refining onto `Kernel.ProofWitness.Checks` and `Kernel.Derives`).
5. **Closed end-to-end admission from empty theory (`semRun_from_empty_theorem_derives`)** —
   takes an arbitrary sequence of semantic admissions starting from the empty theory with
   no premise that the checker itself decides, and produces `Kernel.Theory.Runs`,
   `Kernel.Theory.WellFormed`, `Kernel.Admission.Authorized`, `Kernel.ProofWitness.Checks`,
   `Kernel.Derives`, and `Kernel.Preterm.IsStatement`.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.RuleModuleSemanticSoundness

open Mettapedia.Languages.HOLLight.RuleModuleInterning
  (Tree Store readback Interning interning_eq_iff)
open Mettapedia.Languages.MM0.RuleModuleBindings
  (natAndnot testBit_natAndnot)
open Mettapedia.Languages.MM0.Kernel

/-! ## Section 1: Bitset-to-`Finset` Bridge -/

/-- Exact finite set of set bit indices of a natural bitmask. -/
def bitFinset (n : Nat) : Finset Nat :=
  (Finset.range n).filter (fun i => n.testBit i)

theorem mem_bitFinset (n i : Nat) : i ∈ bitFinset n ↔ n.testBit i = true := by
  simp only [bitFinset, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  have hpow : 2 ^ i ≤ n := by
    by_contra hlt
    have hlt' : n < 2 ^ i := Nat.lt_of_not_ge hlt
    have h0 : n.testBit i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt']
      rfl
    rw [h0] at h
    cases h
  exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self hpow

@[simp] theorem bitFinset_zero : bitFinset 0 = ∅ := by
  ext i; simp [mem_bitFinset]

@[simp] theorem bitFinset_two_pow (k : Nat) : bitFinset (2 ^ k) = {k} := by
  ext i
  rw [mem_bitFinset, Finset.mem_singleton, Nat.testBit_two_pow]
  simp [eq_comm]

theorem bitFinset_or (a b : Nat) : bitFinset (a ||| b) = bitFinset a ∪ bitFinset b := by
  ext i
  simp [mem_bitFinset, Nat.testBit_or, Bool.or_eq_true]

theorem bitFinset_and (a b : Nat) : bitFinset (a &&& b) = bitFinset a ∩ bitFinset b := by
  ext i
  simp [mem_bitFinset, Nat.testBit_and, Bool.and_eq_true]

/-- Kernel-reducible bitwise set difference (`a & ~b = a ^^^ (a &&& b)`). -/
def bitAndnot (a b : Nat) : Nat :=
  a ^^^ (a &&& b)

theorem bitAndnot_eq_natAndnot (a b : Nat) : bitAndnot a b = natAndnot a b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bitAndnot, Nat.testBit_xor, Nat.testBit_and, testBit_natAndnot]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem testBit_bitAndnot (a b i : Nat) :
    (bitAndnot a b).testBit i = (a.testBit i && !b.testBit i) := by
  rw [bitAndnot_eq_natAndnot, testBit_natAndnot]

theorem bitFinset_bitAndnot (a b : Nat) :
    bitFinset (bitAndnot a b) = bitFinset a \ bitFinset b := by
  ext i
  simp [mem_bitFinset, Finset.mem_sdiff, testBit_bitAndnot, Bool.and_eq_true]

/-- `ds.subset` (`ds.is-zero (ds.andnot a b)`) holds iff `bitFinset a ⊆ bitFinset b`. -/
def dsSubsetMask (a b : Nat) : Bool :=
  decide (bitAndnot a b = 0)

theorem dsSubsetMask_iff (a b : Nat) :
    dsSubsetMask a b = true ↔ bitFinset a ⊆ bitFinset b := by
  simp only [dsSubsetMask, decide_eq_true_eq]
  constructor
  · intro h i hi
    have hi' := (mem_bitFinset a i).mp hi
    have h0 : (bitAndnot a b).testBit i = false := by rw [h]; simp
    rw [testBit_bitAndnot, hi', Bool.true_and, Bool.not_eq_false'] at h0
    exact (mem_bitFinset b i).mpr h0
  · intro hsub
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_bitAndnot, Nat.zero_testBit]
    cases ha : a.testBit i with
    | false => rfl
    | true =>
      have hb : b.testBit i = true := (mem_bitFinset b i).mp (hsub ((mem_bitFinset a i).mpr ha))
      simp [hb]

/-- `ds.disjoint` (`ds.is-zero (ds.and a b)`) holds iff `Disjoint (bitFinset a) (bitFinset b)`. -/
def dsDisjointMask (a b : Nat) : Bool :=
  decide ((a &&& b) = 0)

theorem dsDisjointMask_iff (a b : Nat) :
    dsDisjointMask a b = true ↔ Disjoint (bitFinset a) (bitFinset b) := by
  simp only [dsDisjointMask, decide_eq_true_eq, Finset.disjoint_left]
  constructor
  · intro h i ha hb
    have ha' := (mem_bitFinset a i).mp ha
    have hb' := (mem_bitFinset b i).mp hb
    have h0 : (a &&& b).testBit i = false := by rw [h]; simp
    rw [Nat.testBit_and, ha', hb'] at h0
    cases h0
  · intro hdisj
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases ha : a.testBit i with
    | false => rfl
    | true =>
      cases hb : b.testBit i with
      | false => rfl
      | true =>
        exact False.elim (hdisj ((mem_bitFinset a i).mpr ha) ((mem_bitFinset b i).mpr hb))

theorem dsDisjointMask_single_iff (a k : Nat) :
    dsDisjointMask a (2 ^ k) = true ↔ k ∉ bitFinset a := by
  rw [dsDisjointMask_iff, bitFinset_two_pow, Finset.disjoint_singleton_right]

theorem dsDisjointMask_single_false_iff (a k : Nat) :
    dsDisjointMask a (2 ^ k) = false ↔ k ∈ bitFinset a := by
  cases h : dsDisjointMask a (2 ^ k) with
  | true =>
    have hnot : k ∉ bitFinset a := (dsDisjointMask_single_iff a k).mp h
    simp [hnot]
  | false =>
    have hmem : k ∈ bitFinset a := by
      by_contra hnot
      have ht := (dsDisjointMask_single_iff a k).mpr hnot
      rw [h] at ht; cases ht
    simp [hmem]

/-! ## Section 2: Semantic Expressions (`SemExpr`) and Interned `expr.eq` -/

/-- Hash-consed semantic expressions (`Expr` in `MM0Kernel.module`), distinct from `MbExpr`. -/
inductive SemExpr where
  | var (idx : Nat)
  | app (tid : Nat) (args : List SemExpr)
  deriving Repr

mutual
  /-- Exact transcription of `expr.eq` in `MM0Kernel.module`. -/
  def semExprEq : SemExpr → SemExpr → Bool
    | .var i, .var j => decide (i = j)
    | .app t1 a1, .app t2 a2 => decide (t1 = t2) && semExprsEq a1 a2
    | _, _ => false
  termination_by structural a => a

  /-- Exact transcription of `exprs.eq` in `MM0Kernel.module`. -/
  def semExprsEq : List SemExpr → List SemExpr → Bool
    | [], [] => true
    | x :: xs, y :: ys => semExprEq x y && semExprsEq xs ys
    | _, _ => false
  termination_by structural xs => xs
end

mutual
  theorem semExprEq_iff : ∀ a b : SemExpr, semExprEq a b = true ↔ a = b
    | .var i, .var j => by simp [semExprEq]
    | .var _, .app _ _ => by simp [semExprEq]
    | .app _ _, .var _ => by simp [semExprEq]
    | .app t1 a1, .app t2 a2 => by
      simp only [semExprEq, Bool.and_eq_true, decide_eq_true_eq, semExprsEq_iff a1 a2]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · intro h; cases h; exact ⟨rfl, rfl⟩
  termination_by structural a => a

  theorem semExprsEq_iff : ∀ xs ys : List SemExpr, semExprsEq xs ys = true ↔ xs = ys
    | [], [] => by simp [semExprsEq]
    | [], _ :: _ => by simp [semExprsEq]
    | _ :: _, [] => by simp [semExprsEq]
    | x :: xs, y :: ys => by
      simp only [semExprsEq, Bool.and_eq_true, semExprEq_iff x y, semExprsEq_iff xs ys]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · intro h; cases h; exact ⟨rfl, rfl⟩
  termination_by structural xs => xs
end

instance : DecidableEq SemExpr := fun a b =>
  if h : semExprEq a b = true then isTrue ((semExprEq_iff a b).mp h)
  else isFalse (fun heq => h ((semExprEq_iff a b).mpr heq))

mutual
  /-- Curried `Kernel.Preterm` embedding of an n-ary `SemExpr`. -/
  def SemExpr.toPreterm : SemExpr → Preterm
    | .var idx => .var idx
    | .app tid args => Preterm.applyArgs (.term tid) (SemExpr.toPretermList args)
  termination_by structural e => e

  def SemExpr.toPretermList : List SemExpr → List Preterm
    | [] => []
    | a :: rest => a.toPreterm :: SemExpr.toPretermList rest
  termination_by structural es => es
end

theorem SemExpr.toPretermList_eq_map (es : List SemExpr) :
    SemExpr.toPretermList es = es.map SemExpr.toPreterm := by
  induction es with
  | nil => rfl
  | cons a rest ih => simp [SemExpr.toPretermList, ih]

@[simp] theorem SemExpr.toPreterm_var (idx : Nat) : (SemExpr.var idx).toPreterm = .var idx := rfl

@[simp] theorem SemExpr.toPreterm_app (tid : Nat) (args : List SemExpr) :
    (SemExpr.app tid args).toPreterm = Preterm.applyArgs (.term tid) (args.map SemExpr.toPreterm) := by
  simp [SemExpr.toPreterm, SemExpr.toPretermList_eq_map]

private theorem applyArgs_term_ne_var (tid idx : Nat) (xs : List Preterm) :
    Preterm.applyArgs (.term tid) xs ≠ .var idx := by
  induction xs using List.reverseRecOn with
  | nil => intro h; cases h
  | append_singleton xs x _ =>
    rw [Preterm.applyArgs_append]
    intro h; cases h

private theorem applyArgs_term_inj {t1 t2 : Nat} {xs ys : List Preterm}
    (h : Preterm.applyArgs (.term t1) xs = Preterm.applyArgs (.term t2) ys) :
    t1 = t2 ∧ xs = ys := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    cases ys using List.reverseRecOn with
    | nil =>
      simp only [Preterm.applyArgs] at h
      exact ⟨Preterm.term.inj h, rfl⟩
    | append_singleton ys y =>
      rw [Preterm.applyArgs_append] at h
      simp only [Preterm.applyArgs] at h
      cases h
  | append_singleton xs x ih =>
    cases ys using List.reverseRecOn with
    | nil =>
      rw [Preterm.applyArgs_append] at h
      simp only [Preterm.applyArgs] at h
      cases h
    | append_singleton ys y =>
      rw [Preterm.applyArgs_append, Preterm.applyArgs_append] at h
      simp only [Preterm.applyArgs] at h
      rcases Preterm.app.inj h with ⟨hfn, harg⟩
      rcases ih hfn with ⟨ht, hxs⟩
      exact ⟨ht, by rw [hxs, harg]⟩

mutual
  theorem SemExpr.toPreterm_injective_aux : ∀ a b : SemExpr, a.toPreterm = b.toPreterm → a = b
    | .var i, .var j, h => congrArg SemExpr.var (Preterm.var.inj h)
    | .var i, .app t ys, h => by
      simp only [SemExpr.toPreterm_var, SemExpr.toPreterm_app] at h
      exact False.elim (applyArgs_term_ne_var t i _ h.symm)
    | .app t xs, .var j, h => by
      simp only [SemExpr.toPreterm_var, SemExpr.toPreterm_app] at h
      exact False.elim (applyArgs_term_ne_var t j _ h)
    | .app t1 xs, .app t2 ys, h => by
      simp only [SemExpr.toPreterm_app] at h
      rcases applyArgs_term_inj h with ⟨ht, hmap⟩
      subst ht
      exact congrArg (SemExpr.app t1) (SemExpr.toPretermList_injective_aux xs ys hmap)
  termination_by structural a => a

  theorem SemExpr.toPretermList_injective_aux :
      ∀ xs ys : List SemExpr, xs.map SemExpr.toPreterm = ys.map SemExpr.toPreterm → xs = ys
    | [], [], _ => rfl
    | [], _ :: _, h => by cases h
    | _ :: _, [], h => by cases h
    | x :: xs, y :: ys, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      exact congrArg₂ List.cons (SemExpr.toPreterm_injective_aux x y h.1)
        (SemExpr.toPretermList_injective_aux xs ys h.2)
  termination_by structural xs => xs
end

theorem SemExpr.toPreterm_injective : Function.Injective SemExpr.toPreterm :=
  fun a b h => SemExpr.toPreterm_injective_aux a b h

theorem semExprEq_iff_toPreterm (a b : SemExpr) :
    semExprEq a b = true ↔ a.toPreterm = b.toPreterm := by
  rw [semExprEq_iff]
  exact ⟨congrArg SemExpr.toPreterm, fun h => SemExpr.toPreterm_injective h⟩

/-- Labels for hash-consed `SemExpr` nodes in `RuleModuleInterning.Store`. -/
inductive SemExprLabel where
  | var (idx : Nat)
  | app (tid : Nat)
  | junk
  deriving DecidableEq, Repr

instance : Inhabited SemExprLabel := ⟨.junk⟩

mutual
  /-- Tree encoding of `SemExpr` for `(block "expr equality" "expr.eq" (equal ...))`. -/
  def SemExpr.toTree : SemExpr → Tree SemExprLabel
    | .var idx => .node (.var idx) []
    | .app tid args => .node (.app tid) (SemExpr.toTreeList args)
  termination_by structural e => e

  def SemExpr.toTreeList : List SemExpr → List (Tree SemExprLabel)
    | [] => []
    | a :: rest => a.toTree :: SemExpr.toTreeList rest
  termination_by structural es => es
end

mutual
  theorem SemExpr.toTree_injective_aux : ∀ a b : SemExpr, a.toTree = b.toTree → a = b
    | .var i, .var j, h =>
      congrArg SemExpr.var (SemExprLabel.var.inj (Tree.node.inj h).1)
    | .var _, .app _ _, h => by
      have hl := (Tree.node.inj h).1; cases hl
    | .app _ _, .var _, h => by
      have hl := (Tree.node.inj h).1; cases hl
    | .app t1 xs, .app t2 ys, h => by
      rcases Tree.node.inj h with ⟨hl, hkids⟩
      have ht := SemExprLabel.app.inj hl
      subst ht
      exact congrArg (SemExpr.app t1) (SemExpr.toTreeList_injective_aux xs ys hkids)
  termination_by structural a => a

  theorem SemExpr.toTreeList_injective_aux :
      ∀ xs ys : List SemExpr, SemExpr.toTreeList xs = SemExpr.toTreeList ys → xs = ys
    | [], [], _ => rfl
    | [], _ :: _, h => by cases h
    | _ :: _, [], h => by cases h
    | x :: xs, y :: ys, h => by
      simp only [SemExpr.toTreeList, List.cons.injEq] at h
      exact congrArg₂ List.cons (SemExpr.toTree_injective_aux x y h.1)
        (SemExpr.toTreeList_injective_aux xs ys h.2)
  termination_by structural xs => xs
end

theorem SemExpr.toTree_injective : Function.Injective SemExpr.toTree :=
  fun a b h => SemExpr.toTree_injective_aux a b h

/-- Binding theorem for `(block "expr equality" "expr.eq" (equal "bool.t" "bool.f") ...)`:
in any interning store, O(1) handle identity equals structural `expr.eq`. -/
theorem exprEq_binding {s : Store SemExprLabel} (hs : Interning s)
    {i j : Nat} (hi : i < s.length) (hj : j < s.length)
    {a b : SemExpr}
    (ha : readback s i = a.toTree)
    (hb : readback s j = b.toTree) :
    semExprEq a b = decide (i = j) := by
  cases h : decide (i = j) with
  | true =>
    have hij : i = j := of_decide_eq_true h
    subst hij
    have htree : a.toTree = b.toTree := ha.symm.trans hb
    exact (semExprEq_iff a b).mpr (SemExpr.toTree_injective htree)
  | false =>
    have hne : i ≠ j := of_decide_eq_false h
    cases heq : semExprEq a b with
    | false => rfl
    | true =>
      have hab : a = b := (semExprEq_iff a b).mp heq
      subst hab
      have hrb : readback s i = readback s j := ha.trans hb.symm
      exact False.elim (hne ((interning_eq_iff hs hi hj).mp hrb))

/-! ## Section 3: Semantic Contexts, Sorts, and Dummies -/

/-- Exact transcription of `SemBinder` (`sb.bound`, `sb.reg`) in `MM0Kernel.module`. -/
inductive SemBinder where
  | bound (sort : Nat)
  | reg (sort : Nat) (deps : Nat)
  deriving DecidableEq, Repr

def SemBinder.toBinder : SemBinder → Binder
  | .bound s => .bound s
  | .reg s d => .regular s (bitFinset d)

abbrev SemCtx := List SemBinder

def SemCtx.toContext (ctx : SemCtx) : Context :=
  ctx.map SemBinder.toBinder

theorem SemCtx.toContext_append (a b : SemCtx) :
    (a ++ b).toContext = a.toContext ++ b.toContext := by
  simp [SemCtx.toContext]

theorem SemCtx.toContext_getElem? (ctx : SemCtx) (i : Nat) :
    ctx.toContext[i]? = (ctx[i]?).map SemBinder.toBinder := by
  simp [SemCtx.toContext]

/-- Exact transcription of `sbs.of-dummies`. -/
def semOfDummies (ds : List Nat) : SemCtx :=
  ds.map SemBinder.bound

theorem semOfDummies_toContext (ds : List Nat) :
    (semOfDummies ds).toContext = ds.map Binder.bound := by
  simp [semOfDummies, SemCtx.toContext, SemBinder.toBinder]

/-- Exact transcription of `sbs.bound-mask`. -/
def semBoundMask : SemCtx → Nat → Nat
  | [], _ => 0
  | .bound _ :: rest, pos => (2 ^ pos) ||| semBoundMask rest (pos + 1)
  | .reg _ _ :: rest, pos => semBoundMask rest (pos + 1)

theorem mem_bitFinset_semBoundMask (ctx : SemCtx) (pos k : Nat) :
    k ∈ bitFinset (semBoundMask ctx pos) ↔
      ∃ j s, k = pos + j ∧ ctx[j]? = some (SemBinder.bound s) := by
  induction ctx generalizing pos with
  | nil =>
    simp [semBoundMask]
  | cons b rest ih =>
    cases b with
    | bound s =>
      rw [semBoundMask, bitFinset_or, bitFinset_two_pow, Finset.mem_union,
          Finset.mem_singleton, ih (pos + 1)]
      constructor
      · rintro (rfl | ⟨j, s', hk, hget⟩)
        · exact ⟨0, s, by omega, rfl⟩
        · exact ⟨j + 1, s', by omega, by simpa using hget⟩
      · rintro ⟨j, s', hk, hget⟩
        cases j with
        | zero => left; omega
        | succ j =>
          right
          exact ⟨j, s', by omega, by simpa using hget⟩
    | reg s d =>
      rw [semBoundMask, ih (pos + 1)]
      constructor
      · rintro ⟨j, s', hk, hget⟩
        exact ⟨j + 1, s', by omega, by simpa using hget⟩
      · rintro ⟨j, s', hk, hget⟩
        cases j with
        | zero => simp at hget
        | succ j => exact ⟨j, s', by omega, by simpa using hget⟩

theorem mem_bitFinset_semBoundMask_zero (ctx : SemCtx) (k : Nat) :
    k ∈ bitFinset (semBoundMask ctx 0) ↔ ∃ s, ctx.toContext[k]? = some (Binder.bound s) := by
  rw [mem_bitFinset_semBoundMask]
  constructor
  · rintro ⟨j, s, rfl, hget⟩
    simp only [Nat.zero_add]
    exact ⟨s, by simp [SemCtx.toContext_getElem?, hget, SemBinder.toBinder]⟩
  · rintro ⟨s, hget⟩
    rw [SemCtx.toContext_getElem?] at hget
    cases hc : ctx[k]? with
    | none => simp [hc] at hget
    | some b =>
      simp only [hc, Option.map_some, Option.some.injEq] at hget
      cases b with
      | bound sb =>
        have hs : sb = s := Binder.bound.inj hget
        subst hs
        exact ⟨k, sb, by omega, hc⟩
      | reg _ _ => cases hget

/-- Sort table lookup as `Kernel.SortSignature`. -/
def sortTableSig (st : List SortInfo) : SortSignature := fun i => st[i]?

/-- Exact transcription of `sem.check-binder`. -/
def semCheckBinder (st : List SortInfo) (bm : Nat) : SemBinder → Bool
  | .bound s =>
      match st[s]? with
      | some info => !info.strict
      | none => false
  | .reg s deps =>
      match st[s]? with
      | some _ => dsSubsetMask deps bm
      | none => false

/-- Exact transcription of `sem.check-ctx.go`. -/
def semCheckCtxGo (st : List SortInfo) (bm pos : Nat) : SemCtx → Bool
  | [] => true
  | .bound s :: rest =>
      semCheckBinder st bm (.bound s) && semCheckCtxGo st (bm ||| (2 ^ pos)) (pos + 1) rest
  | .reg s deps :: rest =>
      semCheckBinder st bm (.reg s deps) && semCheckCtxGo st bm (pos + 1) rest

/-- Exact transcription of `sem.check-ctx`. -/
def semCheckCtx (st : List SortInfo) (ctx : SemCtx) : Bool :=
  semCheckCtxGo st 0 0 ctx

private theorem semCheckCtxGo_sound (st : List SortInfo) (initial : SemCtx) (bm : Nat)
    (hbm : ∀ k, k ∈ bitFinset bm ↔ ∃ s, initial.toContext[k]? = some (Binder.bound s))
    (remaining : SemCtx)
    (hchk : semCheckCtxGo st bm initial.length remaining = true) :
    Context.Extension (sortTableSig st) initial.toContext remaining.toContext := by
  induction remaining generalizing initial bm with
  | nil =>
    exact .nil _
  | cons b rest ih =>
    cases b with
    | bound s =>
      simp only [semCheckCtxGo, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hb, hrest⟩
      have hadm : Context.AdmitsBinder (sortTableSig st) initial.toContext (Binder.bound s) := by
        simp only [semCheckBinder] at hb
        cases hs : st[s]? with
        | none => simp [hs] at hb
        | some info =>
          simp only [hs, Bool.not_eq_true'] at hb
          exact .bound hs hb
      have hbm' : ∀ k, k ∈ bitFinset (bm ||| 2 ^ initial.length) ↔
          ∃ s', (initial ++ [SemBinder.bound s]).toContext[k]? = some (Binder.bound s') := by
        intro k
        rw [bitFinset_or, bitFinset_two_pow, Finset.mem_union, Finset.mem_singleton, hbm k]
        rw [SemCtx.toContext_append]
        have hlen : initial.toContext.length = initial.length := by simp [SemCtx.toContext]
        constructor
        · rintro (⟨s', hs'⟩ | rfl)
          · have hlt : k < initial.toContext.length := (List.getElem?_eq_some_iff.mp hs').1
            exact ⟨s', by rw [List.getElem?_append_left hlt]; exact hs'⟩
          · refine ⟨s, ?_⟩
            rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
            rfl
        · rintro ⟨s', hs'⟩
          by_cases hlt : k < initial.length
          · left
            have hlt' : k < initial.toContext.length := by omega
            rw [List.getElem?_append_left hlt'] at hs'
            exact ⟨s', hs'⟩
          · right
            have hge : initial.toContext.length ≤ k := by omega
            rw [List.getElem?_append_right hge] at hs'
            have hdiff : k - initial.toContext.length < ([Binder.bound s] : Context).length :=
              (List.getElem?_eq_some_iff.mp hs').1
            simp only [List.length_singleton] at hdiff
            omega
      have hlen' : (initial ++ [SemBinder.bound s]).length = initial.length + 1 := by simp
      rw [← hlen'] at hrest
      have htail := ih (initial ++ [SemBinder.bound s]) (bm ||| 2 ^ initial.length) hbm' hrest
      rw [SemCtx.toContext_append] at htail
      exact .cons hadm htail
    | reg s deps =>
      simp only [semCheckCtxGo, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hb, hrest⟩
      have hadm : Context.AdmitsBinder (sortTableSig st) initial.toContext
          (Binder.regular s (bitFinset deps)) := by
        simp only [semCheckBinder] at hb
        cases hs : st[s]? with
        | none => simp [hs] at hb
        | some info =>
          simp only [hs, dsSubsetMask_iff] at hb
          exact .regular hs (fun k hk => (hbm k).mp (hb hk))
      have hbm' : ∀ k, k ∈ bitFinset bm ↔
          ∃ s', (initial ++ [SemBinder.reg s deps]).toContext[k]? = some (Binder.bound s') := by
        intro k
        rw [hbm k, SemCtx.toContext_append]
        have hlen : initial.toContext.length = initial.length := by simp [SemCtx.toContext]
        constructor
        · rintro ⟨s', hs'⟩
          have hlt : k < initial.toContext.length := (List.getElem?_eq_some_iff.mp hs').1
          exact ⟨s', by rw [List.getElem?_append_left hlt]; exact hs'⟩
        · rintro ⟨s', hs'⟩
          by_cases hlt : k < initial.length
          · have hlt' : k < initial.toContext.length := by omega
            rw [List.getElem?_append_left hlt'] at hs'
            exact ⟨s', hs'⟩
          · have hge : initial.toContext.length ≤ k := by omega
            rw [List.getElem?_append_right hge] at hs'
            cases hd : k - initial.toContext.length with
            | zero =>
              rw [hd] at hs'
              simp [SemCtx.toContext, SemBinder.toBinder] at hs'
            | succ m =>
              rw [hd] at hs'
              simp [SemCtx.toContext] at hs'
      have hlen' : (initial ++ [SemBinder.reg s deps]).length = initial.length + 1 := by simp
      rw [← hlen'] at hrest
      have htail := ih (initial ++ [SemBinder.reg s deps]) bm hbm' hrest
      rw [SemCtx.toContext_append] at htail
      exact .cons hadm htail

theorem semCheckCtx_sound (st : List SortInfo) (ctx : SemCtx)
    (h : semCheckCtx st ctx = true) :
    Context.WellFormed (sortTableSig st) ctx.toContext :=
  semCheckCtxGo_sound st [] 0 (by intro k; simp [SemCtx.toContext]) ctx h

/-- Exact transcription of `sem.check-dummy`. -/
def semCheckDummy (st : List SortInfo) (s : Nat) : Bool :=
  match st[s]? with
  | some info => !info.strict && !info.free
  | none => false

/-- Exact transcription of `sem.check-dummies`. -/
def semCheckDummies (st : List SortInfo) : List Nat → Bool
  | [] => true
  | s :: rest => semCheckDummy st s && semCheckDummies st rest

theorem semCheckDummies_sound (st : List SortInfo) (ds : List Nat)
    (h : semCheckDummies st ds = true) :
    ∀ s ∈ ds, ∃ info, sortTableSig st s = some info ∧ info.strict = false ∧ info.free = false := by
  induction ds with
  | nil => intro s hs; cases hs
  | cons d rest ih =>
    simp only [semCheckDummies, Bool.and_eq_true] at h
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hmem
    · simp only [semCheckDummy] at h
      cases hlook : st[s]? with
      | none => simp [hlook] at h
      | some info =>
        simp only [hlook, Bool.and_eq_true, Bool.not_eq_true'] at h
        exact ⟨info, hlook, h.1.1, h.1.2⟩
    · exact ih h.2 s hmem

/-! ## Section 4: Typing, Support, and Binder-Sensitive Free Variables -/

/-- Exact transcription of `DefBody` (`db.none` / `db.some`) and `te.sem`. -/
structure SemDefBody where
  dummies : List Nat
  body : SemExpr
  deriving DecidableEq, Repr

def SemDefBody.toBody (b : SemDefBody) : Definition.Body :=
  ⟨b.dummies, b.body.toPreterm⟩

structure SemTermEntry where
  args : SemCtx
  retSort : Nat
  retDeps : Nat
  body : Option SemDefBody
  deriving DecidableEq, Repr

def SemTermEntry.toTermDecl (te : SemTermEntry) : TermDecl :=
  ⟨te.args.toContext, te.retSort, bitFinset te.retDeps⟩

def termTableSig (tt : List SemTermEntry) : TermSignature :=
  fun i => (tt[i]?).map SemTermEntry.toTermDecl

def defTableSig (tt : List SemTermEntry) : Definition.Signature :=
  fun i => (tt[i]?).bind (fun te => te.body.map SemDefBody.toBody)

/-- Exact transcription of `sem.check-var`. -/
def semCheckVar (ctx : SemCtx) (idx : Nat) : Option (Nat × Bool × Nat) :=
  match ctx[idx]? with
  | none => none
  | some (.bound s) => some (s, true, 2 ^ idx)
  | some (.reg s deps) => some (s, false, deps)

/-- Exact transcription of `sem.fits-binder`. -/
def semFitsBinder (b : SemBinder) (e : SemExpr) (s : Nat) (bnd : Bool) : Bool :=
  match b with
  | .bound ts =>
      match e, bnd with
      | .var _, true => decide (s = ts)
      | _, _ => false
  | .reg ts _ => decide (s = ts)

mutual
  /-- Exact transcription of `sem.infer.m`. -/
  def semInfer (tt : List SemTermEntry) (ctx : SemCtx) : SemExpr → Option (Nat × Bool × Nat)
    | .var idx => semCheckVar ctx idx
    | .app tid args =>
        match tt[tid]? with
        | none => none
        | some te =>
            if te.args.length == args.length then
              match semInferArgs tt ctx args te.args 0 with
              | none => none
              | some vars => some (te.retSort, false, vars)
            else none
  termination_by structural e => e

  /-- Exact transcription of `sem.infer.args.go` (structurally recursive on `args`). -/
  def semInferArgs (tt : List SemTermEntry) (ctx : SemCtx) :
      List SemExpr → SemCtx → Nat → Option Nat
    | [], [], acc => some acc
    | a :: aRest, b :: fRest, acc =>
        match semInfer tt ctx a with
        | none => none
        | some (s, bnd, vars) =>
            if semFitsBinder b a s bnd then
              semInferArgs tt ctx aRest fRest (acc ||| vars)
            else none
    | _, _, _ => none
  termination_by structural args => args
end

private theorem hasType_applyArgs_of_fits {sig : TermSignature} {ctx : Context}
    {fn : Preterm} {args : List Preterm} {formals rest : Context} {ret : Nat}
    (hfn : Preterm.HasType sig ctx fn (formals ++ rest) ret)
    (hfits : List.Forall₂ (Preterm.FitsBinder sig ctx) args formals) :
    Preterm.HasType sig ctx (Preterm.applyArgs fn args) rest ret := by
  induction hfits generalizing fn with
  | nil => simpa using hfn
  | @cons a b as bs hfit _ ih =>
    cases hfit with
    | bound hlook =>
      exact ih (.bound hfn hlook)
    | regular hty =>
      exact ih (.regular hfn hty)

private theorem supports_applyArgs {ctx : Context} {fn : Preterm} {args : List Preterm}
    {acc : Finset Nat} {sups : List (Finset Nat)}
    (hfn : Preterm.Supports ctx fn acc)
    (hargs : List.Forall₂ (Preterm.Supports ctx) args sups) :
    Preterm.Supports ctx (Preterm.applyArgs fn args) (sups.foldl (· ∪ ·) acc) := by
  induction hargs generalizing fn acc with
  | nil => exact hfn
  | cons hs _ ih =>
    exact ih (.app hfn hs)

private theorem fitsBinder_of_sem {sig : TermSignature} {ctx : SemCtx}
    {b : SemBinder} {e : SemExpr} {s : Nat} {bnd : Bool}
    (hty : Preterm.HasType sig ctx.toContext e.toPreterm [] s)
    (hbnd : bnd = true → ∃ idx, e = .var idx ∧ ctx.toContext[idx]? = some (Binder.bound s))
    (hfit : semFitsBinder b e s bnd = true) :
    Preterm.FitsBinder sig ctx.toContext e.toPreterm b.toBinder := by
  cases b with
  | bound ts =>
    cases e with
    | var idx =>
      cases bnd with
      | false => simp [semFitsBinder] at hfit
      | true =>
        simp only [semFitsBinder, decide_eq_true_eq] at hfit
        subst hfit
        obtain ⟨idx', heq, hlook⟩ := hbnd rfl
        have hidx : idx = idx' := SemExpr.var.inj heq
        subst hidx
        simpa [SemExpr.toPreterm_var, SemBinder.toBinder] using Preterm.FitsBinder.bound hlook
    | app _ _ => simp [semFitsBinder] at hfit
  | reg ts td =>
    simp only [semFitsBinder, decide_eq_true_eq] at hfit
    subst hfit
    simpa [SemBinder.toBinder] using Preterm.FitsBinder.regular hty

mutual
  /-- Soundness of `sem.infer.m`: yields both `Preterm.HasType` and `Preterm.Supports`. -/
  theorem semInfer_sound (tt : List SemTermEntry) (ctx : SemCtx) :
      ∀ (e : SemExpr) (s : Nat) (bnd : Bool) (vars : Nat),
      semInfer tt ctx e = some (s, bnd, vars) →
        Preterm.HasType (termTableSig tt) ctx.toContext e.toPreterm [] s ∧
        Preterm.Supports ctx.toContext e.toPreterm (bitFinset vars) ∧
        (bnd = true → ∃ idx, e = .var idx ∧ ctx.toContext[idx]? = some (Binder.bound s))
    | .var idx, s, bnd, vars, h => by
      simp only [semInfer, semCheckVar] at h
      cases hlook : ctx[idx]? with
      | none => simp [hlook] at h
      | some b =>
        have hlook' : ctx.toContext[idx]? = some b.toBinder := by
          simp [SemCtx.toContext_getElem?, hlook]
        cases b with
        | bound sb =>
          simp only [hlook, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          refine ⟨.var hlook', ?_, fun _ => ⟨idx, rfl, hlook'⟩⟩
          simpa [bitFinset_two_pow] using Preterm.Supports.bound hlook'
        | reg sr deps =>
          simp only [hlook, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          refine ⟨.var hlook', .regular hlook', fun hc => by cases hc⟩
    | .app tid args, s, bnd, vars, h => by
      simp only [semInfer] at h
      cases htid : tt[tid]? with
      | none => simp [htid] at h
      | some te =>
        simp only [htid] at h
        by_cases hlen : (te.args.length == args.length) = true
        · simp only [hlen, ↓reduceIte] at h
          cases hargs : semInferArgs tt ctx args te.args 0 with
          | none => simp [hargs] at h
          | some vs =>
            simp only [hargs, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            rcases semInferArgs_sound tt ctx args te.args 0 vs hargs with
              ⟨hfits, sups, hsups, hfold⟩
            have hdecl : termTableSig tt tid = some te.toTermDecl := by
              simp [termTableSig, htid]
            have hterm : Preterm.HasType (termTableSig tt) ctx.toContext (.term tid)
                (te.args.toContext ++ []) te.retSort := by
              simpa [SemTermEntry.toTermDecl] using
                Preterm.HasType.term (context := ctx.toContext) hdecl
            refine ⟨by simpa [SemExpr.toPreterm_app] using hasType_applyArgs_of_fits hterm hfits,
              ?_, fun hc => by cases hc⟩
            have hsupApp := supports_applyArgs (Preterm.Supports.term (context := ctx.toContext) tid) hsups
            rw [← bitFinset_zero, ← hfold] at hsupApp
            simpa [SemExpr.toPreterm_app] using hsupApp
        · simp [hlen] at h
  termination_by structural e => e

  theorem semInferArgs_sound (tt : List SemTermEntry) (ctx : SemCtx) :
      ∀ (args : List SemExpr) (formals : SemCtx) (acc vars : Nat),
      semInferArgs tt ctx args formals acc = some vars →
        List.Forall₂ (Preterm.FitsBinder (termTableSig tt) ctx.toContext)
          (args.map SemExpr.toPreterm) formals.toContext ∧
        ∃ sups, List.Forall₂ (Preterm.Supports ctx.toContext) (args.map SemExpr.toPreterm) sups ∧
          bitFinset vars = sups.foldl (· ∪ ·) (bitFinset acc)
    | [], [], acc, vars, h => by
      simp only [semInferArgs, Option.some.injEq] at h
      subst h
      exact ⟨.nil, [], .nil, rfl⟩
    | [], _ :: _, _, _, h => by simp [semInferArgs] at h
    | _ :: _, [], _, _, h => by simp [semInferArgs] at h
    | a :: aRest, b :: fRest, acc, vars, h => by
      simp only [semInferArgs] at h
      cases ha : semInfer tt ctx a with
      | none => simp [ha] at h
      | some r =>
        rcases r with ⟨sa, ba, va⟩
        simp only [ha] at h
        by_cases hfit : semFitsBinder b a sa ba = true
        · simp only [hfit, ↓reduceIte] at h
          rcases semInfer_sound tt ctx a sa ba va ha with ⟨htyA, hsupA, hbndA⟩
          have hfb := fitsBinder_of_sem htyA hbndA hfit
          rcases semInferArgs_sound tt ctx aRest fRest (acc ||| va) vars h with
            ⟨hfitsRest, sups, hsupsRest, hfold⟩
          refine ⟨.cons hfb hfitsRest, bitFinset va :: sups, .cons hsupA hsupsRest, ?_⟩
          rw [hfold, bitFinset_or]
          rfl
        · simp [hfit] at h
  termination_by structural args => args
end

/-- Exact transcription of `sem.check-stmt.m` and `sem.check-stmts.m`. -/
def semCheckStmt (st : List SortInfo) (tt : List SemTermEntry) (ctx : SemCtx) (e : SemExpr) : Bool :=
  match semInfer tt ctx e with
  | none => false
  | some (s, _, _) =>
      match st[s]? with
      | some info => info.provable
      | none => false

def semCheckStmts (st : List SortInfo) (tt : List SemTermEntry) (ctx : SemCtx) : List SemExpr → Bool
  | [] => true
  | e :: rest => semCheckStmt st tt ctx e && semCheckStmts st tt ctx rest

theorem semCheckStmt_sound {st : List SortInfo} {tt : List SemTermEntry} {ctx : SemCtx} {e : SemExpr}
    (h : semCheckStmt st tt ctx e = true) :
    Preterm.IsStatement (sortTableSig st) (termTableSig tt) ctx.toContext e.toPreterm := by
  simp only [semCheckStmt] at h
  cases hi : semInfer tt ctx e with
  | none => simp [hi] at h
  | some r =>
    rcases r with ⟨s, bnd, vars⟩
    simp only [hi] at h
    cases hs : st[s]? with
    | none => simp [hs] at h
    | some info =>
      simp only [hs] at h
      exact ⟨s, info, (semInfer_sound tt ctx e s bnd vars hi).1, hs, h⟩

theorem semCheckStmts_sound {st : List SortInfo} {tt : List SemTermEntry} {ctx : SemCtx}
    {es : List SemExpr} (h : semCheckStmts st tt ctx es = true) :
    ∀ e ∈ es.map SemExpr.toPreterm,
      Preterm.IsStatement (sortTableSig st) (termTableSig tt) ctx.toContext e := by
  induction es with
  | nil => intro e he; cases he
  | cons a rest ih =>
    simp only [semCheckStmts, Bool.and_eq_true] at h
    intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · exact semCheckStmt_sound h.1
    · exact ih h.2 e hmem

/-- Exact transcription of `sem.fv.sel-imgs`. -/
def semFvSelImgs (deps : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (pos, img) :: rest =>
      if dsDisjointMask deps (2 ^ pos) then
        semFvSelImgs deps rest
      else
        (2 ^ img) ||| semFvSelImgs deps rest

theorem mem_bitFinset_semFvSelImgs (deps : Nat) (bimgs : List (Nat × Nat)) (img : Nat) :
    img ∈ bitFinset (semFvSelImgs deps bimgs) ↔
      ∃ pos, (pos, img) ∈ bimgs ∧ pos ∈ bitFinset deps := by
  induction bimgs with
  | nil => simp [semFvSelImgs]
  | cons p rest ih =>
    rcases p with ⟨pos, img0⟩
    simp only [semFvSelImgs]
    cases hd : dsDisjointMask deps (2 ^ pos) with
    | true =>
      have hnot : pos ∉ bitFinset deps := (dsDisjointMask_single_iff deps pos).mp hd
      simp only [↓reduceIte, ih]
      constructor
      · rintro ⟨pos', hmem, hpos⟩; exact ⟨pos', List.mem_cons_of_mem _ hmem, hpos⟩
      · rintro ⟨pos', hmem, hpos⟩
        rcases List.mem_cons.mp hmem with heq | htail
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact False.elim (hnot hpos)
        · exact ⟨pos', htail, hpos⟩
    | false =>
      have hhas : pos ∈ bitFinset deps := (dsDisjointMask_single_false_iff deps pos).mp hd
      simp only [Bool.false_eq_true, ↓reduceIte, bitFinset_or, bitFinset_two_pow,
        Finset.mem_union, Finset.mem_singleton, ih]
      constructor
      · rintro (rfl | ⟨pos', hmem, hpos⟩)
        · exact ⟨pos, List.mem_cons_self, hhas⟩
        · exact ⟨pos', List.mem_cons_of_mem _ hmem, hpos⟩
      · rintro ⟨pos', hmem, hpos⟩
        rcases List.mem_cons.mp hmem with heq | htail
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Or.inl rfl
        · exact Or.inr ⟨pos', htail, hpos⟩

/-- Exact transcription of `sem.fv.bimgs`. -/
def semFvBimgs (tt : List SemTermEntry) (ctx : SemCtx) :
    SemCtx → List SemExpr → Nat → Nat → Option (List (Nat × Nat) × Nat)
  | [], [], _, bmask => some ([], bmask)
  | .bound ts :: fRest, .var img :: aRest, pos, bmask =>
      match ctx[img]? with
      | some (.bound s) =>
          if s == ts then
            match semFvBimgs tt ctx fRest aRest (pos + 1) (bmask ||| (2 ^ pos)) with
            | none => none
            | some (imgs, bm) => some ((pos, img) :: imgs, bm)
          else none
      | _ => none
  | .reg ts _ :: fRest, a :: aRest, pos, bmask =>
      match semInfer tt ctx a with
      | some (s, _, _) =>
          if s == ts then
            semFvBimgs tt ctx fRest aRest (pos + 1) bmask
          else none
      | none => none
  | _, _, _, _ => none

mutual
  /-- Exact transcription of `sem.fv.m`. -/
  def semFv (tt : List SemTermEntry) (ctx : SemCtx) : SemExpr → Option Nat
    | .var idx =>
        match ctx[idx]? with
        | none => none
        | some (.bound _) => some (2 ^ idx)
        | some (.reg _ deps) => some deps
    | .app tid args =>
        match tt[tid]? with
        | none => none
        | some te =>
            if te.args.length == args.length then
              match semFvBimgs tt ctx te.args args 0 0 with
              | none => none
              | some (bimgs, bmask) =>
                  if dsSubsetMask te.retDeps bmask then
                    match semFvContribs tt ctx args te.args bimgs bmask 0 with
                    | none => none
                    | some contrib => some (contrib ||| semFvSelImgs te.retDeps bimgs)
                  else none
            else none
  termination_by structural e => e

  /-- Exact transcription of `sem.fv.contribs` (structurally recursive on `args`). -/
  def semFvContribs (tt : List SemTermEntry) (ctx : SemCtx) :
      List SemExpr → SemCtx → List (Nat × Nat) → Nat → Nat → Option Nat
    | [], [], _, _, acc => some acc
    | _ :: aRest, .bound _ :: fRest, bimgs, bmask, acc =>
        semFvContribs tt ctx aRest fRest bimgs bmask acc
    | a :: aRest, .reg _ td :: fRest, bimgs, bmask, acc =>
        if dsSubsetMask td bmask then
          match semFv tt ctx a with
          | none => none
          | some fv =>
              let sub := bitAndnot fv (semFvSelImgs td bimgs)
              semFvContribs tt ctx aRest fRest bimgs bmask (acc ||| sub)
        else none
    | _, _, _, _, _ => none
  termination_by structural args => args
end

private theorem semFvBimgs_props (tt : List SemTermEntry) (ctx : SemCtx)
    (formals : SemCtx) (args : List SemExpr) (pos bmask : Nat)
    (bimgs : List (Nat × Nat)) (bmOut : Nat)
    (h : semFvBimgs tt ctx formals args pos bmask = some (bimgs, bmOut)) :
    List.Forall₂ (Preterm.FitsBinder (termTableSig tt) ctx.toContext)
      (args.map SemExpr.toPreterm) formals.toContext ∧
    (∀ k, k ∈ bitFinset bmOut ↔
      k ∈ bitFinset bmask ∨ ∃ j s, k = pos + j ∧ formals[j]? = some (SemBinder.bound s)) ∧
    (∀ p img, (p, img) ∈ bimgs ↔
      ∃ j s, p = pos + j ∧ formals[j]? = some (SemBinder.bound s) ∧
        args[j]? = some (SemExpr.var img) ∧ ctx[img]? = some (SemBinder.bound s)) := by
  induction formals generalizing args pos bmask bimgs bmOut with
  | nil =>
    cases args with
    | nil =>
      simp only [semFvBimgs, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨.nil, ?_, ?_⟩
      · intro k; simp
      · intro p img; simp
    | cons _ _ => simp [semFvBimgs] at h
  | cons b fRest ih =>
    cases args with
    | nil => simp [semFvBimgs] at h
    | cons a aRest =>
      cases b with
      | bound ts =>
        cases a with
        | app _ _ => simp [semFvBimgs] at h
        | var img0 =>
          simp only [semFvBimgs] at h
          cases hctx : ctx[img0]? with
          | none => simp [hctx] at h
          | some cb =>
            cases cb with
            | reg _ _ => simp [hctx] at h
            | bound s0 =>
              simp only [hctx] at h
              by_cases hseq : (s0 == ts) = true
              · have hsEq : s0 = ts := beq_iff_eq.mp hseq
                subst hsEq
                simp only [hseq, ↓reduceIte] at h
                cases hrec : semFvBimgs tt ctx fRest aRest (pos + 1) (bmask ||| 2 ^ pos) with
                | none => simp [hrec] at h
                | some res =>
                  rcases res with ⟨imgs', bm'⟩
                  simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  rcases ih aRest (pos + 1) (bmask ||| 2 ^ pos) imgs' bm' hrec with
                    ⟨hfits, hbm, hbimgs⟩
                  have hlook' : ctx.toContext[img0]? = some (Binder.bound s0) := by
                    simp [SemCtx.toContext_getElem?, hctx, SemBinder.toBinder]
                  have hfit0 : Preterm.FitsBinder (termTableSig tt) ctx.toContext
                      (SemExpr.var img0).toPreterm (SemBinder.bound s0).toBinder := by
                    simpa [SemExpr.toPreterm_var, SemBinder.toBinder] using Preterm.FitsBinder.bound hlook'
                  refine ⟨.cons hfit0 hfits, ?_, ?_⟩
                  · intro k
                    rw [hbm k, bitFinset_or, bitFinset_two_pow, Finset.mem_union, Finset.mem_singleton]
                    constructor
                    · rintro ((hk | rfl) | ⟨j, s', hk, hget⟩)
                      · exact Or.inl hk
                      · exact Or.inr ⟨0, s0, by omega, rfl⟩
                      · exact Or.inr ⟨j + 1, s', by omega, by simpa using hget⟩
                    · rintro (hk | ⟨j, s', hk, hget⟩)
                      · exact Or.inl (Or.inl hk)
                      · cases j with
                        | zero => exact Or.inl (Or.inr (by omega))
                        | succ j => exact Or.inr ⟨j, s', by omega, by simpa using hget⟩
                  · intro p img
                    rw [List.mem_cons, hbimgs p img]
                    constructor
                    · rintro (heq | ⟨j, s', hp, hf, ha, hc⟩)
                      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                        exact ⟨0, s0, by omega, rfl, rfl, hctx⟩
                      · exact ⟨j + 1, s', by omega, by simpa using hf, by simpa using ha, hc⟩
                    · rintro ⟨j, s', hp, hf, ha, hc⟩
                      cases j with
                      | zero =>
                        simp only [List.getElem?_cons_zero, Option.some.injEq] at hf ha
                        have hs' : s0 = s' := SemBinder.bound.inj hf
                        have himg : img0 = img := SemExpr.var.inj ha
                        subst hs'; subst himg
                        left; exact Prod.ext (by omega) rfl
                      | succ j =>
                        right
                        exact ⟨j, s', by omega, by simpa using hf, by simpa using ha, hc⟩
              · simp [hseq] at h
      | reg ts td =>
        simp only [semFvBimgs] at h
        cases hi : semInfer tt ctx a with
        | none => simp [hi] at h
        | some r =>
          rcases r with ⟨sa, ba, va⟩
          simp only [hi] at h
          by_cases hseq : (sa == ts) = true
          · have hsEq : sa = ts := beq_iff_eq.mp hseq
            subst hsEq
            simp only [hseq, ↓reduceIte] at h
            rcases ih aRest (pos + 1) bmask bimgs bmOut h with ⟨hfits, hbm, hbimgs⟩
            have htyA := (semInfer_sound tt ctx a sa ba va hi).1
            refine ⟨.cons (.regular htyA) hfits, ?_, ?_⟩
            · intro k
              rw [hbm k]
              constructor
              · rintro (hk | ⟨j, s', hk, hget⟩)
                · exact Or.inl hk
                · exact Or.inr ⟨j + 1, s', by omega, by simpa using hget⟩
              · rintro (hk | ⟨j, s', hk, hget⟩)
                · exact Or.inl hk
                · cases j with
                  | zero => simp at hget
                  | succ j => exact Or.inr ⟨j, s', by omega, by simpa using hget⟩
            · intro p img
              rw [hbimgs p img]
              constructor
              · rintro ⟨j, s', hp, hf, ha, hc⟩
                exact ⟨j + 1, s', by omega, by simpa using hf, by simpa using ha, hc⟩
              · rintro ⟨j, s', hp, hf, ha, hc⟩
                cases j with
                | zero => simp at hf
                | succ j => exact ⟨j, s', by omega, by simpa using hf, by simpa using ha, hc⟩
          · simp [hseq] at h

private theorem semFv_images_of_subset {tt : List SemTermEntry} {ctx fullFormal : SemCtx}
    {args : List SemExpr} {bimgs : List (Nat × Nat)} {bmask deps : Nat}
    (hbm : ∀ k, k ∈ bitFinset bmask ↔ ∃ s, fullFormal[k]? = some (SemBinder.bound s))
    (hbimgs : ∀ p img, (p, img) ∈ bimgs ↔
      ∃ s, fullFormal[p]? = some (SemBinder.bound s) ∧ args[p]? = some (SemExpr.var img) ∧
        ctx[img]? = some (SemBinder.bound s))
    (hfits : List.Forall₂ (Preterm.FitsBinder (termTableSig tt) ctx.toContext)
      (args.map SemExpr.toPreterm) fullFormal.toContext)
    (hsub : bitFinset deps ⊆ bitFinset bmask) :
    FreeVariables.Images ctx.toContext fullFormal.toContext (args.map SemExpr.toPreterm)
      (bitFinset deps) (bitFinset (semFvSelImgs deps bimgs)) := by
  have hbi : ∀ p img, (p, img) ∈ bimgs ↔
      FreeVariables.BoundImage ctx.toContext fullFormal.toContext (args.map SemExpr.toPreterm) p img := by
    intro p img
    rw [hbimgs p img]
    constructor
    · rintro ⟨s, hf, ha, hc⟩
      have hf' : fullFormal.toContext[p]? = some (Binder.bound s) := by
        simp [SemCtx.toContext_getElem?, hf, SemBinder.toBinder]
      have ha' : (args.map SemExpr.toPreterm)[p]? = some (Preterm.var img) := by
        simp [ha]
      have hc' : ctx.toContext[img]? = some (Binder.bound s) := by
        simp [SemCtx.toContext_getElem?, hc, SemBinder.toBinder]
      exact .intro hf' ha' hc'
    · intro hbd
      cases hbd with
      | @intro s hf' ha' hc' =>
        rw [SemCtx.toContext_getElem?] at hf' hc'
        cases hf : fullFormal[p]? with
        | none => simp [hf] at hf'
        | some fb =>
          cases fb with
          | reg _ _ => simp [hf, SemBinder.toBinder] at hf'
          | bound sf =>
            simp only [hf, Option.map_some, SemBinder.toBinder, Option.some.injEq] at hf'
            have hsf : sf = s := Binder.bound.inj hf'
            subst hsf
            cases ha : args[p]? with
            | none => simp [ha] at ha'
            | some ae =>
              simp only [List.getElem?_map, ha, Option.map_some, Option.some.injEq] at ha'
              have hae : ae = SemExpr.var img :=
                SemExpr.toPreterm_injective (by simpa [SemExpr.toPreterm_var] using ha')
              subst hae
              cases hc : ctx[img]? with
              | none => simp [hc] at hc'
              | some cb =>
                cases cb with
                | reg _ _ => simp [hc, SemBinder.toBinder] at hc'
                | bound sc =>
                  simp only [hc, Option.map_some, SemBinder.toBinder, Option.some.injEq] at hc'
                  have hsc : sc = sf := Binder.bound.inj hc'
                  subst hsc
                  exact ⟨sc, rfl, rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · intro pos hpos
    obtain ⟨s, hf⟩ := (hbm pos).mp (hsub hpos)
    have hf' : fullFormal.toContext[pos]? = some (Binder.bound s) := by
      simp [SemCtx.toContext_getElem?, hf, SemBinder.toBinder]
    exact FreeVariables.boundImage_of_fits hfits hf'
  · intro img
    rw [mem_bitFinset_semFvSelImgs]
    constructor
    · rintro ⟨pos, hmem, hpos⟩
      exact ⟨pos, hpos, (hbi pos img).mp hmem⟩
    · rintro ⟨pos, hpos, hbd⟩
      exact ⟨pos, (hbi pos img).mpr hbd, hpos⟩

private theorem freeSpine_applyArgs {sig : TermSignature} {ctx : Context}
    {fn : Preterm} {args args0 : List Preterm} {fvs fvs0 : List (Finset Nat)} {res : Finset Nat}
    (hfvs : List.Forall₂ (Preterm.FreeVars sig ctx) args fvs)
    (hhead : Preterm.FreeSpine sig ctx fn (args ++ args0) (fvs ++ fvs0) res) :
    Preterm.FreeSpine sig ctx (Preterm.applyArgs fn args) args0 fvs0 res := by
  induction hfvs generalizing fn args0 fvs0 with
  | nil => simpa using hhead
  | @cons a fv as fvs ha _ ih =>
    simp only [Preterm.applyArgs]
    apply ih
    exact .app ha (by simpa using hhead)

mutual
  /-- Soundness of `sem.fv.m`: refines directly onto `Kernel.Preterm.FreeVars`. -/
  theorem semFv_sound (tt : List SemTermEntry) (ctx : SemCtx) :
      ∀ (e : SemExpr) (fv : Nat), semFv tt ctx e = some fv →
        Preterm.FreeVars (termTableSig tt) ctx.toContext e.toPreterm (bitFinset fv)
    | .var idx, fv, h => by
      simp only [semFv] at h
      cases hlook : ctx[idx]? with
      | none => simp [hlook] at h
      | some b =>
        have hlook' : ctx.toContext[idx]? = some b.toBinder := by
          simp [SemCtx.toContext_getElem?, hlook]
        cases b with
        | bound s =>
          simp only [hlook, Option.some.injEq] at h
          subst h
          exact .var (by simpa [bitFinset_two_pow] using Preterm.Supports.bound hlook')
        | reg s deps =>
          simp only [hlook, Option.some.injEq] at h
          subst h
          exact .var (.regular hlook')
    | .app tid args, fv, h => by
      simp only [semFv] at h
      cases htid : tt[tid]? with
      | none => simp [htid] at h
      | some te =>
        simp only [htid] at h
        by_cases hlen : (te.args.length == args.length) = true
        · simp only [hlen, ↓reduceIte] at h
          cases hbi : semFvBimgs tt ctx te.args args 0 0 with
          | none => simp [hbi] at h
          | some br =>
            rcases br with ⟨bimgs, bmask⟩
            simp only [hbi] at h
            by_cases hret : dsSubsetMask te.retDeps bmask = true
            · simp only [hret, ↓reduceIte] at h
              cases hco : semFvContribs tt ctx args te.args bimgs bmask 0 with
              | none => simp [hco] at h
              | some contrib =>
                simp only [hco, Option.some.injEq] at h
                subst h
                rcases semFvBimgs_props tt ctx te.args args 0 0 bimgs bmask hbi with
                  ⟨hfits, hbm0, hbimgs0⟩
                have hbm : ∀ k, k ∈ bitFinset bmask ↔ ∃ s, te.args[k]? = some (SemBinder.bound s) := by
                  intro k
                  rw [hbm0 k]
                  simp only [bitFinset_zero, Finset.notMem_empty, false_or, Nat.zero_add]
                  constructor
                  · rintro ⟨j, s, rfl, hf⟩; exact ⟨s, hf⟩
                  · rintro ⟨s, hf⟩; exact ⟨k, s, rfl, hf⟩
                have hbimgs : ∀ p img, (p, img) ∈ bimgs ↔
                    ∃ s, te.args[p]? = some (SemBinder.bound s) ∧ args[p]? = some (SemExpr.var img) ∧
                      ctx[img]? = some (SemBinder.bound s) := by
                  intro p img
                  rw [hbimgs0 p img]
                  simp only [Nat.zero_add]
                  constructor
                  · rintro ⟨j, s, rfl, hf, ha, hc⟩; exact ⟨s, hf, ha, hc⟩
                  · rintro ⟨s, hf, ha, hc⟩; exact ⟨p, s, rfl, hf, ha, hc⟩
                have hRetImgs : FreeVariables.Images ctx.toContext te.args.toContext
                    (args.map SemExpr.toPreterm) (bitFinset te.retDeps)
                    (bitFinset (semFvSelImgs te.retDeps bimgs)) :=
                  semFv_images_of_subset hbm hbimgs hfits ((dsSubsetMask_iff _ _).mp hret)
                rcases semFvContribs_sound tt ctx te.args args bimgs bmask hbm hbimgs hfits
                    args te.args 0 contrib hfits hco with ⟨fvs, cset, hfvs, hC, hEq⟩
                rw [bitFinset_zero, Finset.empty_union] at hEq
                have hdecl : termTableSig tt tid = some te.toTermDecl := by simp [termTableSig, htid]
                have hTermSpine : Preterm.FreeSpine (termTableSig tt) ctx.toContext (.term tid)
                    (args.map SemExpr.toPreterm ++ []) (fvs ++ [])
                    (cset ∪ bitFinset (semFvSelImgs te.retDeps bimgs)) := by
                  simpa [SemTermEntry.toTermDecl] using
                    Preterm.FreeSpine.term hdecl hfits hC hRetImgs
                have hFinal := freeSpine_applyArgs hfvs hTermSpine
                rw [bitFinset_or, hEq]
                simpa [SemExpr.toPreterm_app] using hFinal
            · simp [hret] at h
        · simp [hlen] at h
  termination_by structural e => e

  theorem semFvContribs_sound (tt : List SemTermEntry) (ctx fullFormal : SemCtx)
      (fullArgs : List SemExpr) (bimgs : List (Nat × Nat)) (bmask : Nat)
      (hbm : ∀ k, k ∈ bitFinset bmask ↔ ∃ s, fullFormal[k]? = some (SemBinder.bound s))
      (hbimgs : ∀ p img, (p, img) ∈ bimgs ↔
        ∃ s, fullFormal[p]? = some (SemBinder.bound s) ∧ fullArgs[p]? = some (SemExpr.var img) ∧
          ctx[img]? = some (SemBinder.bound s))
      (hfullFits : List.Forall₂ (Preterm.FitsBinder (termTableSig tt) ctx.toContext)
        (fullArgs.map SemExpr.toPreterm) fullFormal.toContext) :
      ∀ (as : List SemExpr) (formals : SemCtx) (acc out : Nat),
      List.Forall₂ (Preterm.FitsBinder (termTableSig tt) ctx.toContext)
        (as.map SemExpr.toPreterm) formals.toContext →
      semFvContribs tt ctx as formals bimgs bmask acc = some out →
      ∃ fvs cset,
        List.Forall₂ (Preterm.FreeVars (termTableSig tt) ctx.toContext)
          (as.map SemExpr.toPreterm) fvs ∧
        FreeVariables.Contributions ctx.toContext fullFormal.toContext
          (fullArgs.map SemExpr.toPreterm) formals.toContext fvs cset ∧
        bitFinset out = bitFinset acc ∪ cset
    | [], [], acc, out, _, hsc => by
      simp only [semFvContribs, Option.some.injEq] at hsc
      subst hsc
      exact ⟨[], ∅, .nil, .nil, by simp⟩
    | [], _ :: _, _, _, hfa, _ => by cases hfa
    | _ :: _, [], _, _, hfa, _ => by cases hfa
    | a :: aRest, .bound ts :: fRest, acc, out, hfa, hsc => by
      cases hfa with
      | cons hfitA hfaRest =>
        simp only [semFvContribs] at hsc
        generalize haEq : a.toPreterm = pa at hfitA
        cases hfitA with
        | @bound idx _ hlook =>
          rcases semFvContribs_sound tt ctx fullFormal fullArgs bimgs bmask hbm hbimgs hfullFits
              aRest fRest acc out hfaRest hsc with ⟨fvs, cset, hfvs, hc, heq⟩
          refine ⟨{idx} :: fvs, cset, .cons (by rw [haEq]; exact .var (.bound hlook)) hfvs, .bound hc, heq⟩
    | a :: aRest, .reg ts td :: fRest, acc, out, hfa, hsc => by
      cases hfa with
      | cons _ hfaRest =>
        simp only [semFvContribs] at hsc
        by_cases htd : dsSubsetMask td bmask = true
        · simp only [htd, ↓reduceIte] at hsc
          cases hfva : semFv tt ctx a with
          | none => simp [hfva] at hsc
          | some fva =>
            simp only [hfva] at hsc
            have hFvA := semFv_sound tt ctx a fva hfva
            have hTdImgs := semFv_images_of_subset hbm hbimgs hfullFits
              ((dsSubsetMask_iff _ _).mp htd)
            rcases semFvContribs_sound tt ctx fullFormal fullArgs bimgs bmask hbm hbimgs hfullFits
                aRest fRest (acc ||| bitAndnot fva (semFvSelImgs td bimgs)) out hfaRest hsc with
              ⟨fvs, cset, hfvs, hc, heq⟩
            refine ⟨bitFinset fva :: fvs,
              (bitFinset fva \ bitFinset (semFvSelImgs td bimgs)) ∪ cset,
              .cons hFvA hfvs, .regular hTdImgs hc, ?_⟩
            rw [heq, bitFinset_or, bitFinset_bitAndnot, Finset.union_assoc]
        · simp [htd] at hsc
  termination_by structural as => as
end

/-! ## Section 5: Substitution, Admissibility, and Fresh Dummies -/

mutual
  /-- Exact transcription of `sem.subst`. -/
  def semSubst (vals : List SemExpr) : SemExpr → Option SemExpr
    | .var idx => vals[idx]?
    | .app tid args =>
        match semSubstList vals args with
        | none => none
        | some args' => some (.app tid args')
  termination_by structural e => e

  /-- Exact transcription of `sem.subst.list`. -/
  def semSubstList (vals : List SemExpr) : List SemExpr → Option (List SemExpr)
    | [] => some []
    | a :: rest =>
        match semSubst vals a, semSubstList vals rest with
        | some a', some rest' => some (a' :: rest')
        | _, _ => none
  termination_by structural es => es
end

private theorem substitutes_applyArgs {sub : Substitution} {fn fn' : Preterm}
    {args args' : List Preterm}
    (hfn : Preterm.Substitutes sub fn fn')
    (hargs : List.Forall₂ (Preterm.Substitutes sub) args args') :
    Preterm.Substitutes sub (Preterm.applyArgs fn args) (Preterm.applyArgs fn' args') := by
  induction hargs generalizing fn fn' with
  | nil => exact hfn
  | cons ha _ ih => exact ih (.app hfn ha)

mutual
  theorem semSubst_sound (vals : List SemExpr) :
      ∀ (e e' : SemExpr), semSubst vals e = some e' →
        Preterm.Substitutes (Substitution.ofList (vals.map SemExpr.toPreterm))
          e.toPreterm e'.toPreterm
    | .var idx, e', h => by
      simp only [semSubst] at h
      exact .var (by simp [Substitution.ofList, h])
    | .app tid args, e', h => by
      simp only [semSubst] at h
      cases hlist : semSubstList vals args with
      | none => simp [hlist] at h
      | some args' =>
        simp only [hlist, Option.some.injEq] at h
        subst h
        simpa [SemExpr.toPreterm_app] using
          substitutes_applyArgs (.term tid) (semSubstList_sound vals args args' hlist)
  termination_by structural e => e

  theorem semSubstList_sound (vals : List SemExpr) :
      ∀ (args args' : List SemExpr), semSubstList vals args = some args' →
        List.Forall₂ (Preterm.Substitutes (Substitution.ofList (vals.map SemExpr.toPreterm)))
          (args.map SemExpr.toPreterm) (args'.map SemExpr.toPreterm)
    | [], args', h => by
      simp only [semSubstList, Option.some.injEq] at h
      subst h; exact .nil
    | a :: rest, args', h => by
      simp only [semSubstList] at h
      cases ha : semSubst vals a with
      | none => simp [ha] at h
      | some a' =>
        cases hr : semSubstList vals rest with
        | none => simp [ha, hr] at h
        | some rest' =>
          simp only [ha, hr, Option.some.injEq] at h
          subst h
          exact .cons (semSubst_sound vals a a' ha) (semSubstList_sound vals rest rest' hr)
  termination_by structural args => args
end

/-- Exact transcription of `SemArgInfo` and `sem.infer-list.m`. -/
structure SemArgInfo where
  expr : SemExpr
  sort : Nat
  bound : Bool
  vars : Nat
  deriving DecidableEq, Repr

def semInferList (tt : List SemTermEntry) (ctx : SemCtx) : List SemExpr → Option (List SemArgInfo)
  | [] => some []
  | e :: rest =>
      match semInfer tt ctx e, semInferList tt ctx rest with
      | some (s, bnd, vars), some infos => some (⟨e, s, bnd, vars⟩ :: infos)
      | _, _ => none

/-- Exact transcription of `sem.check-args-info.go` / `sem.check-args-info`. -/
def semCheckArgsInfoGo : SemCtx → List SemArgInfo → Nat → Option (Nat × List SemExpr)
  | [], [], acc => some (acc, [])
  | b :: fRest, info :: iRest, acc =>
      if semFitsBinder b info.expr info.sort info.bound then
        match semCheckArgsInfoGo fRest iRest (acc ||| info.vars) with
        | none => none
        | some (vars, es) => some (vars, info.expr :: es)
      else none
  | _, _, _ => none

def semCheckArgsInfo (formals : SemCtx) (infos : List SemArgInfo) : Option (Nat × List SemExpr) :=
  if formals.length == infos.length then
    semCheckArgsInfoGo formals infos 0
  else none

/-- Exact transcription of `SemEntry`, `sem.zip-entries`, `sem.dv-pair`, `sem.dv-row`, `sem.dv-all`. -/
abbrev SemEntry := (SemBinder × SemArgInfo) × Nat

def semZipEntries (formals : SemCtx) (infos : List SemArgInfo) : List SemEntry :=
  (formals.zip infos).zipIdx

def semDvPair (fbPos : Nat) (tbBit : Nat) (entry : SemEntry) : Bool :=
  match entry.1.1 with
  | .bound _ =>
      if entry.2 == fbPos then true
      else dsDisjointMask tbBit entry.1.2.vars
  | .reg _ deps =>
      if dsDisjointMask deps (2 ^ fbPos) then
        dsDisjointMask tbBit entry.1.2.vars
      else true

def semDvRow (fbPos : Nat) (tbBit : Nat) : List SemEntry → Bool
  | [] => true
  | e :: rest => semDvPair fbPos tbBit e && semDvRow fbPos tbBit rest

def semDvAll (all : List SemEntry) : List SemEntry → Bool
  | [] => true
  | ((.reg _ _, _), _) :: rest => semDvAll all rest
  | ((.bound _, info), pos) :: rest =>
      match info.expr with
      | .var x => semDvRow pos (2 ^ x) all && semDvAll all rest
      | .app _ _ => false

/-- Exact transcription of `sem.check-admissible-infos`. -/
def semCheckAdmissibleInfos (formals : SemCtx) (infos : List SemArgInfo) :
    Option (Nat × List SemExpr) :=
  match semCheckArgsInfo formals infos with
  | none => none
  | some (vars, es) =>
      let entries := semZipEntries formals infos
      if semDvAll entries entries then some (vars, es) else none

private theorem semInferList_sound {tt : List SemTermEntry} {ctx : SemCtx}
    {args : List SemExpr} {infos : List SemArgInfo}
    (h : semInferList tt ctx args = some infos) :
    infos.map SemArgInfo.expr = args ∧
    ∀ info ∈ infos,
      Preterm.HasType (termTableSig tt) ctx.toContext info.expr.toPreterm [] info.sort ∧
      Preterm.Supports ctx.toContext info.expr.toPreterm (bitFinset info.vars) ∧
      (info.bound = true → ∃ idx, info.expr = .var idx ∧ ctx.toContext[idx]? = some (Binder.bound info.sort)) := by
  induction args generalizing infos with
  | nil =>
    simp only [semInferList, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ hm => by cases hm⟩
  | cons a rest ih =>
    simp only [semInferList] at h
    cases ha : semInfer tt ctx a with
    | none => simp [ha] at h
    | some r =>
      rcases r with ⟨s, bnd, vars⟩
      cases hr : semInferList tt ctx rest with
      | none => simp [ha, hr] at h
      | some infos' =>
        simp only [ha, hr, Option.some.injEq] at h
        subst h
        rcases ih hr with ⟨hmap, hall⟩
        refine ⟨by simp [hmap], ?_⟩
        intro info hmem
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact semInfer_sound tt ctx a s bnd vars ha
        · exact hall info htail

private theorem semCheckArgsInfo_sound {tt : List SemTermEntry} {ctx formals : SemCtx}
    {args : List SemExpr} {infos : List SemArgInfo} {vars : Nat} {es : List SemExpr}
    (hinf : semInferList tt ctx args = some infos)
    (hchk : semCheckArgsInfo formals infos = some (vars, es)) :
    es = args ∧
    List.Forall₂ (Preterm.FitsBinder (termTableSig tt) ctx.toContext)
      (args.map SemExpr.toPreterm) formals.toContext ∧
    (∀ info ∈ infos, bitFinset info.vars ⊆ bitFinset vars) := by
  rcases semInferList_sound hinf with ⟨hmap, hall⟩
  simp only [semCheckArgsInfo] at hchk
  by_cases hlen : (formals.length == infos.length) = true
  · simp only [hlen, ↓reduceIte] at hchk
    have hgo : ∀ fs is acc vars' es',
        (∀ info ∈ is,
          Preterm.HasType (termTableSig tt) ctx.toContext info.expr.toPreterm [] info.sort ∧
          Preterm.Supports ctx.toContext info.expr.toPreterm (bitFinset info.vars) ∧
          (info.bound = true → ∃ idx, info.expr = .var idx ∧ ctx.toContext[idx]? = some (Binder.bound info.sort))) →
        semCheckArgsInfoGo fs is acc = some (vars', es') →
        es' = is.map SemArgInfo.expr ∧
        List.Forall₂ (Preterm.FitsBinder (termTableSig tt) ctx.toContext)
          ((is.map SemArgInfo.expr).map SemExpr.toPreterm) fs.toContext ∧
        bitFinset acc ⊆ bitFinset vars' ∧
        (∀ info ∈ is, bitFinset info.vars ⊆ bitFinset vars') := by
      intro fs
      induction fs with
      | nil =>
        intro is acc vars' es' _ hg
        cases is with
        | nil =>
          simp only [semCheckArgsInfoGo, Option.some.injEq, Prod.mk.injEq] at hg
          rcases hg with ⟨rfl, rfl⟩
          exact ⟨rfl, .nil, Finset.Subset.refl _, fun _ hm => by cases hm⟩
        | cons _ _ => simp [semCheckArgsInfoGo] at hg
      | cons b fRest ih =>
        intro is acc vars' es' hok hg
        cases is with
        | nil => simp [semCheckArgsInfoGo] at hg
        | cons info iRest =>
          simp only [semCheckArgsInfoGo] at hg
          by_cases hfit : semFitsBinder b info.expr info.sort info.bound = true
          · simp only [hfit, ↓reduceIte] at hg
            cases hrec : semCheckArgsInfoGo fRest iRest (acc ||| info.vars) with
            | none => simp [hrec] at hg
            | some r =>
              rcases r with ⟨v', es0⟩
              simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hg
              rcases hg with ⟨rfl, rfl⟩
              rcases hok info (by simp) with ⟨hty, _, hbnd⟩
              have hfb := fitsBinder_of_sem hty hbnd hfit
              rcases ih iRest (acc ||| info.vars) v' es0
                  (fun x hx => hok x (by simp [hx])) hrec with ⟨hes, hfits, hsubAcc, hsubRest⟩
              rw [bitFinset_or] at hsubAcc
              refine ⟨by simp [hes], .cons hfb hfits,
                Finset.Subset.trans Finset.subset_union_left hsubAcc, ?_⟩
              intro x hx
              rcases List.mem_cons.mp hx with rfl | htail
              · exact Finset.Subset.trans Finset.subset_union_right hsubAcc
              · exact hsubRest x htail
          · simp [hfit] at hg
    rcases hgo formals infos 0 vars es hall hchk with ⟨hes, hfits, _, hsubs⟩
    rw [hmap] at hes hfits
    exact ⟨hes, hfits, hsubs⟩
  · simp [hlen] at hchk

private theorem semDvRow_all {fbPos tbBit : Nat} {es : List SemEntry}
    (h : semDvRow fbPos tbBit es = true) :
    ∀ e ∈ es, semDvPair fbPos tbBit e = true := by
  induction es with
  | nil => intro e he; cases he
  | cons a rest ih =>
    simp only [semDvRow, Bool.and_eq_true] at h
    intro e he
    rcases List.mem_cons.mp he with rfl | htail
    · exact h.1
    · exact ih h.2 e htail

private theorem semDvAll_sound {all : List SemEntry} {sub : List SemEntry}
    (h : semDvAll all sub = true) :
    ∀ e ∈ sub, ∀ s info pos, e = ((.bound s, info), pos) →
      ∃ x, info.expr = .var x ∧ ∀ other ∈ all, semDvPair pos (2 ^ x) other = true := by
  induction sub with
  | nil => intro e he; cases he
  | cons a rest ih =>
    intro e he s info pos haEq
    rcases List.mem_cons.mp he with rfl | htail
    · subst haEq
      simp only [semDvAll] at h
      cases hx : info.expr with
      | app _ _ => simp [hx] at h
      | var x =>
        simp only [hx, Bool.and_eq_true] at h
        exact ⟨x, rfl, semDvRow_all h.1⟩
    · cases a with
      | mk p pos0 =>
        cases p with
        | mk b0 info0 =>
          cases b0 with
          | reg _ _ =>
            simp only [semDvAll] at h
            exact ih h e htail s info pos haEq
          | bound _ =>
            simp only [semDvAll] at h
            cases hx0 : info0.expr with
            | app _ _ => simp [hx0] at h
            | var x0 =>
              simp only [hx0, Bool.and_eq_true] at h
              exact ih h.2 e htail s info pos haEq

private theorem entries_map_semZip (formals : SemCtx) (infos : List SemArgInfo) :
    Substitution.entries formals.toContext ((infos.map SemArgInfo.expr).map SemExpr.toPreterm) =
      (semZipEntries formals infos).map
        (fun e => ((e.1.1.toBinder, e.1.2.expr.toPreterm), e.2)) := by
  unfold Substitution.entries semZipEntries
  have hzip : formals.toContext.zip ((infos.map SemArgInfo.expr).map SemExpr.toPreterm) =
      (formals.zip infos).map (fun p => (p.1.toBinder, p.2.expr.toPreterm)) := by
    induction formals generalizing infos with
    | nil => simp [SemCtx.toContext]
    | cons b fRest ih =>
      cases infos with
      | nil => simp [SemCtx.toContext]
      | cons info iRest =>
        simp only [SemCtx.toContext, List.map_cons, List.zip_cons_cons]
        exact congrArg (List.cons (b.toBinder, info.expr.toPreterm)) (ih iRest)
  rw [hzip, List.zipIdx_map]
  rfl

/-- Soundness of `sem.check-admissible-infos`: refines onto `Kernel.Substitution.Admissible`. -/
theorem semCheckAdmissible_sound {tt : List SemTermEntry} {ctx formals : SemCtx}
    {args : List SemExpr} {infos : List SemArgInfo} {vars : Nat} {es : List SemExpr}
    (hinf : semInferList tt ctx args = some infos)
    (hchk : semCheckAdmissibleInfos formals infos = some (vars, es)) :
    es = args ∧
    Substitution.Admissible (termTableSig tt) formals.toContext ctx.toContext
      (args.map SemExpr.toPreterm) := by
  simp only [semCheckAdmissibleInfos] at hchk
  cases hargs : semCheckArgsInfo formals infos with
  | none => simp [hargs] at hchk
  | some r =>
    rcases r with ⟨v0, es0⟩
    simp only [hargs] at hchk
    by_cases hdv : semDvAll (semZipEntries formals infos) (semZipEntries formals infos) = true
    · simp only [hdv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hchk
      rcases hchk with ⟨rfl, rfl⟩
      rcases semCheckArgsInfo_sound hinf hargs with ⟨hes, hfits, _⟩
      rcases semInferList_sound hinf with ⟨hmap, hall⟩
      refine ⟨hes, ⟨hfits, ?_⟩⟩
      intro entry hmem sort image hbound
      have hent := entries_map_semZip formals infos
      rw [hmap] at hent
      rw [hent] at hmem
      rcases List.mem_map.mp hmem with ⟨se, hseMem, rfl⟩
      rcases se with ⟨⟨sb, sinfo⟩, pos⟩
      cases sb with
      | reg _ _ =>
        simp [SemBinder.toBinder] at hbound
      | bound s0 =>
        simp only [SemBinder.toBinder, Prod.mk.injEq] at hbound
        rcases hbound with ⟨hsEq, heEq⟩
        have hs0 : s0 = sort := Binder.bound.inj hsEq
        subst hs0
        have hexpr : sinfo.expr = SemExpr.var image :=
          SemExpr.toPreterm_injective (by simpa [SemExpr.toPreterm_var] using heEq)
        obtain ⟨x, hx, hrow⟩ := semDvAll_sound hdv _ hseMem s0 sinfo pos rfl
        rw [hexpr] at hx
        have hxi : image = x := SemExpr.var.inj hx
        subst hxi
        intro other hotherMem hnotDep
        rw [hent] at hotherMem
        rcases List.mem_map.mp hotherMem with ⟨oe, hoeMem, rfl⟩
        rcases oe with ⟨⟨ob, oinfo⟩, opos⟩
        have hpair := hrow _ hoeMem
        have hoinfoMem : oinfo ∈ infos :=
          (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hoeMem)).2
        have hsup : Preterm.Supports ctx.toContext oinfo.expr.toPreterm (bitFinset oinfo.vars) :=
          (hall oinfo hoinfoMem).2.1
        rw [← hsup.mem_iff_hasVar]
        cases ob with
        | bound os =>
          have hne : opos ≠ pos := by
            intro heq
            exact hnotDep (by simpa [SemBinder.toBinder, Binder.DependsOn] using heq.symm)
          have hbeq : (opos == pos) = false := beq_false_of_ne hne
          simp only [semDvPair, hbeq, Bool.false_eq_true, ↓reduceIte] at hpair
          have hdisj := (dsDisjointMask_iff _ _).mp hpair
          rw [bitFinset_two_pow, Finset.disjoint_singleton_left] at hdisj
          exact hdisj
        | reg os odeps =>
          have hnotMem : pos ∉ bitFinset odeps := by
            intro hm
            exact hnotDep (by simpa [SemBinder.toBinder, Binder.DependsOn] using hm)
          have hdisjDep : dsDisjointMask odeps (2 ^ pos) = true :=
            (dsDisjointMask_single_iff odeps pos).mpr hnotMem
          simp only [semDvPair, hdisjDep, ↓reduceIte] at hpair
          have hdisj := (dsDisjointMask_iff _ _).mp hpair
          rw [bitFinset_two_pow, Finset.disjoint_singleton_left] at hdisj
          exact hdisj
    · simp [hdv] at hchk

/-- Exact transcription of `sem.cfd.go` and `sem.check-fresh-dummies`. -/
def semCfdGo (ctx : SemCtx) : List Nat → List Nat → Nat → Bool
  | [], [], _ => true
  | dsort :: dRest, p :: iRest, usedVars =>
      match ctx[p]? with
      | some (.bound s) =>
          (s == dsort) && dsDisjointMask usedVars (2 ^ p) &&
            semCfdGo ctx dRest iRest (usedVars ||| (2 ^ p))
      | _ => false
  | _, _, _ => false

def semCheckFreshDummies (ctx : SemCtx) (dummies imgs : List Nat) (usedVars : Nat) : Bool :=
  (dummies.length == imgs.length) && semCfdGo ctx dummies imgs usedVars

/-- Soundness of `sem.check-fresh-dummies`: refines onto `Kernel.Definition.FreshDummies`. -/
theorem semCheckFreshDummies_sound {ctx : SemCtx} {args : List Preterm}
    {dummies imgs : List Nat} {usedVars : Nat}
    (hcov : ∀ a ∈ args, ∃ sup, Preterm.Supports ctx.toContext a sup ∧ sup ⊆ bitFinset usedVars)
    (h : semCheckFreshDummies ctx dummies imgs usedVars = true) :
    Definition.FreshDummies ctx.toContext args dummies imgs := by
  simp only [semCheckFreshDummies, Bool.and_eq_true] at h
  have hgo := h.2
  clear h
  induction dummies generalizing args imgs usedVars with
  | nil =>
    cases imgs with
    | nil => exact .nil args
    | cons _ _ => simp [semCfdGo] at hgo
  | cons dsort dRest ih =>
    cases imgs with
    | nil => simp [semCfdGo] at hgo
    | cons p iRest =>
      simp only [semCfdGo] at hgo
      cases hlook : ctx[p]? with
      | none => simp [hlook] at hgo
      | some cb =>
        cases cb with
        | reg _ _ => simp [hlook] at hgo
        | bound s =>
          simp only [hlook, Bool.and_eq_true, beq_iff_eq] at hgo
          rcases hgo with ⟨⟨rfl, hdisj⟩, htail⟩
          have hnotUsed : p ∉ bitFinset usedVars :=
            (dsDisjointMask_single_iff usedVars p).mp hdisj
          have hlook' : ctx.toContext[p]? = some (Binder.bound s) := by
            simp [SemCtx.toContext_getElem?, hlook, SemBinder.toBinder]
          have hfresh : ∀ a ∈ args, Preterm.FreshFor ctx.toContext p a := by
            intro a ha
            obtain ⟨sup, hsup, hsub⟩ := hcov a ha
            refine ⟨⟨sup, hsup⟩, ?_⟩
            rw [← hsup.mem_iff_hasVar]
            exact fun hp => hnotUsed (hsub hp)
          have hcov' : ∀ a ∈ args ++ [.var p],
              ∃ sup, Preterm.Supports ctx.toContext a sup ∧ sup ⊆ bitFinset (usedVars ||| 2 ^ p) := by
            intro a ha
            rw [bitFinset_or, bitFinset_two_pow]
            rcases List.mem_append.mp ha with harg | hvar
            · obtain ⟨sup, hsup, hsub⟩ := hcov a harg
              exact ⟨sup, hsup, Finset.Subset.trans hsub Finset.subset_union_left⟩
            · simp only [List.mem_singleton] at hvar
              subst hvar
              exact ⟨{p}, .bound hlook', Finset.subset_union_right⟩
          exact .cons hlook' hfresh (ih hcov' htail)

/-! ## Section 6: Conversions and Proof Witnesses -/

/-- Exact transcription of `Conv` in `MM0Kernel.module`. -/
inductive SemConv where
  | refl (e : SemExpr)
  | symm (c : SemConv)
  | trans (c1 c2 : SemConv)
  | cong (tid : Nat) (cs : List SemConv)
  | unfold (tid : Nat) (args : List SemExpr) (imgs : List Nat)
  deriving Repr

mutual
  def SemConv.toConvWitness : SemConv → ConvWitness
    | .refl e => .refl e.toPreterm
    | .symm c => .symm c.toConvWitness
    | .trans c1 c2 => .trans c1.toConvWitness c2.toConvWitness
    | .cong tid cs => .congruence tid (SemConv.toConvWitnessList cs)
    | .unfold tid args imgs => .unfold tid (args.map SemExpr.toPreterm) imgs
  termination_by structural c => c

  def SemConv.toConvWitnessList : List SemConv → List ConvWitness
    | [] => []
    | c :: rest => c.toConvWitness :: SemConv.toConvWitnessList rest
  termination_by structural cs => cs
end

theorem SemConv.toConvWitnessList_eq_map (cs : List SemConv) :
    SemConv.toConvWitnessList cs = cs.map SemConv.toConvWitness := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [SemConv.toConvWitnessList, ih]

mutual
  /-- Exact transcription of `sem.conv-check.m` (including `sem.conv-unfold.te`). -/
  def semConvCheck (tt : List SemTermEntry) (ctx : SemCtx) :
      SemConv → Option (SemExpr × SemExpr × Nat)
    | .refl e =>
        match semInfer tt ctx e with
        | some (s, _, _) => some (e, e, s)
        | none => none
    | .symm c =>
        match semConvCheck tt ctx c with
        | some (l, r, s) => some (r, l, s)
        | none => none
    | .trans c1 c2 =>
        match semConvCheck tt ctx c1, semConvCheck tt ctx c2 with
        | some (l1, r1, s1), some (l2, r2, s2) =>
            if semExprEq r1 l2 && (s1 == s2) then some (l1, r2, s1) else none
        | _, _ => none
    | .cong tid cs =>
        match tt[tid]? with
        | none => none
        | some te =>
            match semConvCheckArgs tt ctx cs te.args with
            | some (ls, rs) => some (.app tid ls, .app tid rs, te.retSort)
            | none => none
    | .unfold tid args imgs =>
        match tt[tid]? with
        | none => none
        | some te =>
            match te.body, semInferList tt ctx args with
            | some defb, some infos =>
                match semCheckArgsInfo te.args infos with
                | some (vars, argEs) =>
                    if semCheckFreshDummies ctx defb.dummies imgs vars then
                      match semSubst (argEs ++ imgs.map SemExpr.var) defb.body with
                      | some rhs =>
                          match semInfer tt ctx rhs with
                          | some (rs, _, _) =>
                              if rs == te.retSort then
                                some (.app tid argEs, rhs, te.retSort)
                              else none
                          | none => none
                      | none => none
                    else none
                | none => none
            | _, _ => none
  termination_by structural c => c

  /-- Exact transcription of `sem.conv-check-args.m`. -/
  def semConvCheckArgs (tt : List SemTermEntry) (ctx : SemCtx) :
      List SemConv → SemCtx → Option (List SemExpr × List SemExpr)
    | [], [] => some ([], [])
    | c :: cRest, b :: fRest =>
        match semConvCheck tt ctx c with
        | some (l, r, s) =>
            match semInfer tt ctx l, semInfer tt ctx r with
            | some (sl, bl, _), some (sr, br, _) =>
                if (s == sl) && semFitsBinder b l sl bl && semFitsBinder b r sr br then
                  match semConvCheckArgs tt ctx cRest fRest with
                  | some (ls, rs) => some (l :: ls, r :: rs)
                  | none => none
                else none
            | _, _ => none
        | none => none
    | _, _ => none
  termination_by structural cs => cs
end

mutual
  private theorem semConvCheck_sound_aux (tt : List SemTermEntry) (ctx : SemCtx) :
      ∀ (c : SemConv) (l r : SemExpr) (s : Nat),
      semConvCheck tt ctx c = some (l, r, s) →
        ConvWitness.Checks (termTableSig tt) (defTableSig tt) ctx.toContext
          c.toConvWitness l.toPreterm r.toPreterm s
    | .refl e, l, r, s, h => by
      simp only [semConvCheck] at h
      cases hi : semInfer tt ctx e with
      | none => simp [hi] at h
      | some tr =>
        rcases tr with ⟨se, be, ve⟩
        simp only [hi, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact .refl (semInfer_sound tt ctx e se be ve hi).1
    | .symm c, l, r, s, h => by
      simp only [semConvCheck] at h
      cases hc : semConvCheck tt ctx c with
      | none => simp [hc] at h
      | some cr =>
        rcases cr with ⟨lc, rc, sc⟩
        simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact .symm (semConvCheck_sound_aux tt ctx c lc rc sc hc)
    | .trans c1 c2, l, r, s, h => by
      simp only [semConvCheck] at h
      cases h1 : semConvCheck tt ctx c1 with
      | none => simp [h1] at h
      | some cr1 =>
        rcases cr1 with ⟨l1, r1, s1⟩
        cases h2 : semConvCheck tt ctx c2 with
        | none => simp [h1, h2] at h
        | some cr2 =>
          rcases cr2 with ⟨l2, r2, s2⟩
          simp only [h1, h2] at h
          by_cases hok : (semExprEq r1 l2 && (s1 == s2)) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            simp only [Bool.and_eq_true, semExprEq_iff, beq_iff_eq] at hok
            rcases hok with ⟨rfl, rfl⟩
            exact .trans (semConvCheck_sound_aux tt ctx c1 l1 r1 s1 h1)
              (semConvCheck_sound_aux tt ctx c2 r1 r2 s1 h2)
          · simp [hok] at h
    | .cong tid cs, l, r, s, h => by
      simp only [semConvCheck] at h
      cases htid : tt[tid]? with
      | none => simp [htid] at h
      | some te =>
        simp only [htid] at h
        cases hca : semConvCheckArgs tt ctx cs te.args with
        | none => simp [hca] at h
        | some res =>
          rcases res with ⟨ls, rs⟩
          simp only [hca, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          have hdecl : termTableSig tt tid = some te.toTermDecl := by simp [termTableSig, htid]
          simpa [SemConv.toConvWitness, SemConv.toConvWitnessList_eq_map, SemExpr.toPreterm_app,
            SemTermEntry.toTermDecl] using
            ConvWitness.Checks.congruence hdecl (semConvCheckArgs_sound_aux tt ctx cs te.args ls rs hca)
    | .unfold tid args imgs, l, r, s, h => by
      simp only [semConvCheck] at h
      cases htid : tt[tid]? with
      | none => simp [htid] at h
      | some te =>
        simp only [htid] at h
        cases hbody : te.body with
        | none => simp [hbody] at h
        | some defb =>
          cases hinf : semInferList tt ctx args with
          | none => simp [hbody, hinf] at h
          | some infos =>
            simp only [hbody, hinf] at h
            cases hargs : semCheckArgsInfo te.args infos with
            | none => simp [hargs] at h
            | some ar =>
              rcases ar with ⟨vars, argEs⟩
              simp only [hargs] at h
              by_cases hcfd : semCheckFreshDummies ctx defb.dummies imgs vars = true
              · simp only [hcfd, ↓reduceIte] at h
                cases hsub : semSubst (argEs ++ imgs.map SemExpr.var) defb.body with
                | none => simp [hsub] at h
                | some rhs =>
                  cases hrhs : semInfer tt ctx rhs with
                  | none => simp [hsub, hrhs] at h
                  | some tr =>
                    rcases tr with ⟨rs, rb, rv⟩
                    simp only [hsub, hrhs] at h
                    by_cases hseq : (rs == te.retSort) = true
                    · simp only [hseq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl, rfl⟩
                      have hrsEq : rs = te.retSort := beq_iff_eq.mp hseq
                      subst hrsEq
                      rcases semCheckArgsInfo_sound hinf hargs with ⟨hargEq, hfits, hsubVars⟩
                      subst argEs
                      rcases semInferList_sound hinf with ⟨hmap, hall⟩
                      have hcov : ∀ a ∈ args.map SemExpr.toPreterm,
                          ∃ sup, Preterm.Supports ctx.toContext a sup ∧ sup ⊆ bitFinset vars := by
                        intro a ha
                        rw [← hmap, List.mem_map] at ha
                        rcases ha with ⟨e0, he0, rfl⟩
                        rcases List.mem_map.mp he0 with ⟨info, hinfoMem, rfl⟩
                        exact ⟨bitFinset info.vars, (hall info hinfoMem).2.1, hsubVars info hinfoMem⟩
                      have hfresh : Definition.FreshDummies ctx.toContext
                          (args.map SemExpr.toPreterm) defb.dummies imgs :=
                        semCheckFreshDummies_sound hcov hcfd
                      have hsubst0 := semSubst_sound (args ++ imgs.map SemExpr.var) defb.body rhs hsub
                      have hvalsEq : (args ++ imgs.map SemExpr.var).map SemExpr.toPreterm =
                          Definition.substitutionValues (args.map SemExpr.toPreterm) imgs := by
                        simp [Definition.substitutionValues, List.map_append, List.map_map]
                      rw [hvalsEq] at hsubst0
                      have hdecl : termTableSig tt tid = some te.toTermDecl := by
                        simp [termTableSig, htid]
                      have hdef : defTableSig tt tid = some defb.toBody := by
                        simp [defTableSig, htid, hbody]
                      have hunf : Definition.Unfolds (termTableSig tt) (defTableSig tt)
                          ctx.toContext tid (args.map SemExpr.toPreterm) imgs rhs.toPreterm :=
                        .intro hdecl hdef hfits hfresh hsubst0
                      simpa [SemConv.toConvWitness, SemExpr.toPreterm_app, SemTermEntry.toTermDecl] using
                        ConvWitness.Checks.unfold hdecl hunf (semInfer_sound tt ctx rhs te.retSort rb rv hrhs).1
                    · simp [hseq] at h
              · simp [hcfd] at h
  termination_by structural c => c

  private theorem semConvCheckArgs_sound_aux (tt : List SemTermEntry) (ctx : SemCtx) :
      ∀ (cs : List SemConv) (formals : SemCtx) (ls rs : List SemExpr),
      semConvCheckArgs tt ctx cs formals = some (ls, rs) →
        ConvWitness.ChecksArgs (termTableSig tt) (defTableSig tt) ctx.toContext
          (cs.map SemConv.toConvWitness)
          (ls.map SemExpr.toPreterm) (rs.map SemExpr.toPreterm) formals.toContext
    | [], [], ls, rs, h => by
      simp only [semConvCheckArgs, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact .nil
    | [], _ :: _, _, _, h => by simp [semConvCheckArgs] at h
    | _ :: _, [], _, _, h => by simp [semConvCheckArgs] at h
    | c0 :: cRest, b :: fRest, ls, rs, h => by
      simp only [semConvCheckArgs] at h
      cases hc0 : semConvCheck tt ctx c0 with
      | none => simp [hc0] at h
      | some cr0 =>
        rcases cr0 with ⟨l0, r0, s0⟩
        cases hl0 : semInfer tt ctx l0 with
        | none => simp [hc0, hl0] at h
        | some tl0 =>
          rcases tl0 with ⟨sl, bl, vl⟩
          cases hr0 : semInfer tt ctx r0 with
          | none => simp [hc0, hl0, hr0] at h
          | some tr0 =>
            rcases tr0 with ⟨sr, br, vr⟩
            simp only [hc0, hl0, hr0] at h
            by_cases hok : ((s0 == sl) && semFitsBinder b l0 sl bl &&
                semFitsBinder b r0 sr br) = true
            · simp only [hok, ↓reduceIte] at h
              cases hrec : semConvCheckArgs tt ctx cRest fRest with
              | none => simp [hrec] at h
              | some res0 =>
                rcases res0 with ⟨ls0, rs0⟩
                simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hok
                rcases hok with ⟨⟨rfl, hfitL⟩, hfitR⟩
                rcases semInfer_sound tt ctx l0 s0 bl vl hl0 with ⟨htyL, _, hbndL⟩
                rcases semInfer_sound tt ctx r0 sr br vr hr0 with ⟨htyR, _, hbndR⟩
                have hfbL := fitsBinder_of_sem htyL hbndL hfitL
                have hfbR := fitsBinder_of_sem htyR hbndR hfitR
                have hSortEq : s0 = b.toBinder.sort := by
                  cases b with
                  | bound ts =>
                    cases l0 with
                    | var _ =>
                      cases bl with
                      | false => simp [semFitsBinder] at hfitL
                      | true =>
                        simp only [semFitsBinder, decide_eq_true_eq] at hfitL
                        exact hfitL
                    | app _ _ => simp [semFitsBinder] at hfitL
                  | reg ts _ =>
                    simp only [semFitsBinder, decide_eq_true_eq] at hfitL
                    exact hfitL
                rw [hSortEq] at hc0
                exact .cons hfbL hfbR (semConvCheck_sound_aux tt ctx c0 l0 r0 b.toBinder.sort hc0)
                  (semConvCheckArgs_sound_aux tt ctx cRest fRest ls0 rs0 hrec)
            · simp [hok] at h
  termination_by structural cs => cs
end

/-- Soundness of `sem.conv-check.m`: refines onto `Kernel.ConvWitness.Checks` and `Kernel.Converts`. -/
theorem semConvCheck_sound {tt : List SemTermEntry} {ctx : SemCtx} {c : SemConv}
    {l r : SemExpr} {s : Nat}
    (h : semConvCheck tt ctx c = some (l, r, s)) :
    ConvWitness.Checks (termTableSig tt) (defTableSig tt) ctx.toContext
      c.toConvWitness l.toPreterm r.toPreterm s ∧
    Converts (termTableSig tt) (defTableSig tt) ctx.toContext l.toPreterm r.toPreterm s := by
  have hc := semConvCheck_sound_aux tt ctx c l r s h
  exact ⟨hc, hc.derives⟩

/-- Exact transcription of `ke.sem` in `MM0Kernel.module`. -/
structure SemThmEntry where
  args : SemCtx
  hyps : List SemExpr
  concl : SemExpr
  deriving DecidableEq, Repr

def SemThmEntry.toTheoremDecl (ke : SemThmEntry) : TheoremDecl :=
  ⟨ke.args.toContext, ke.hyps.map SemExpr.toPreterm, ke.concl.toPreterm⟩

def thmTableSig (kt : List SemThmEntry) : TheoremSignature :=
  fun i => (kt[i]?).map SemThmEntry.toTheoremDecl

/-- Exact transcription of `ProofW` in `MM0Kernel.module`. -/
inductive SemProofW where
  | hyp (idx : Nat)
  | conv (c : SemConv) (kid : SemProofW)
  | thm (tid : Nat) (args : List SemExpr) (kids : List SemProofW)
  deriving Repr

mutual
  def SemProofW.toProofWitness : SemProofW → ProofWitness
    | .hyp idx => .hyp idx
    | .conv c kid => .conversion c.toConvWitness kid.toProofWitness
    | .thm tid args kids =>
        .theoremApp tid (args.map SemExpr.toPreterm) (SemProofW.toProofWitnessList kids)
  termination_by structural pw => pw

  def SemProofW.toProofWitnessList : List SemProofW → List ProofWitness
    | [] => []
    | p :: rest => p.toProofWitness :: SemProofW.toProofWitnessList rest
  termination_by structural pws => pws
end

theorem SemProofW.toProofWitnessList_eq_map (pws : List SemProofW) :
    SemProofW.toProofWitnessList pws = pws.map SemProofW.toProofWitness := by
  induction pws with
  | nil => rfl
  | cons p rest ih => simp [SemProofW.toProofWitnessList, ih]

/-- Exact transcription of `sem.match-hyps`. -/
def semMatchHyps (argEs : List SemExpr) : List SemExpr → List SemExpr → Bool
  | [], [] => true
  | h :: tRest, p :: pRest =>
      match semSubst argEs h with
      | some want => semExprEq p want && semMatchHyps argEs tRest pRest
      | none => false
  | _, _ => false

theorem semMatchHyps_sound {argEs thmHyps parentConcls : List SemExpr}
    (h : semMatchHyps argEs thmHyps parentConcls = true) :
    List.Forall₂ (Preterm.Substitutes (Substitution.ofList (argEs.map SemExpr.toPreterm)))
      (thmHyps.map SemExpr.toPreterm) (parentConcls.map SemExpr.toPreterm) := by
  induction thmHyps generalizing parentConcls with
  | nil =>
    cases parentConcls with
    | nil => exact .nil
    | cons _ _ => simp [semMatchHyps] at h
  | cons th tRest ih =>
    cases parentConcls with
    | nil => simp [semMatchHyps] at h
    | cons p pRest =>
      simp only [semMatchHyps] at h
      cases hs : semSubst argEs th with
      | none => simp [hs] at h
      | some want =>
        simp only [hs, Bool.and_eq_true, semExprEq_iff] at h
        rcases h with ⟨rfl, htail⟩
        exact .cons (semSubst_sound argEs th p hs) (ih htail)

/-- Exact transcription of `sem.row-thm-step` (without optional claim check). -/
def semRowThmStep (kt : List SemThmEntry) (tid : Nat) (argInfos : List SemArgInfo)
    (parentConcls : List SemExpr) : Option SemExpr :=
  match kt[tid]? with
  | none => none
  | some ke =>
      match semCheckAdmissibleInfos ke.args argInfos with
      | none => none
      | some (_, argEs) =>
          if (ke.hyps.length == parentConcls.length) && semMatchHyps argEs ke.hyps parentConcls then
            semSubst argEs ke.concl
          else none

mutual
  /-- Exact transcription of `sem.proof-check.m`. -/
  def semProofCheck (tt : List SemTermEntry) (kt : List SemThmEntry)
      (ctx : SemCtx) (hyps : List SemExpr) : SemProofW → Option SemExpr
    | .hyp idx => hyps[idx]?
    | .conv c kid =>
        match semConvCheck tt ctx c, semProofCheck tt kt ctx hyps kid with
        | some (l, r, _), some pc =>
            if semExprEq pc l then some r else none
        | _, _ => none
    | .thm tid args kids =>
        match semInferList tt ctx args, semProofCheckList tt kt ctx hyps kids with
        | some infos, some pcs => semRowThmStep kt tid infos pcs
        | _, _ => none
  termination_by structural pw => pw

  /-- Exact transcription of `sem.proof-check-list.m`. -/
  def semProofCheckList (tt : List SemTermEntry) (kt : List SemThmEntry)
      (ctx : SemCtx) (hyps : List SemExpr) : List SemProofW → Option (List SemExpr)
    | [] => some []
    | k :: rest =>
        match semProofCheck tt kt ctx hyps k, semProofCheckList tt kt ctx hyps rest with
        | some c, some cs => some (c :: cs)
        | _, _ => none
  termination_by structural pws => pws
end

mutual
  private theorem semProofCheck_sound_aux (tt : List SemTermEntry) (kt : List SemThmEntry)
      (ctx : SemCtx) (hyps : List SemExpr) :
      ∀ (pw : SemProofW) (concl : SemExpr),
      semProofCheck tt kt ctx hyps pw = some concl →
        ProofWitness.Checks (termTableSig tt) (defTableSig tt) (thmTableSig kt)
          ctx.toContext (hyps.map SemExpr.toPreterm) pw.toProofWitness concl.toPreterm
    | .hyp idx, concl, h => by
      simp only [semProofCheck] at h
      exact .hyp (by simp [h])
    | .conv c kid, concl, h => by
      simp only [semProofCheck] at h
      cases hc : semConvCheck tt ctx c with
      | none => simp [hc] at h
      | some cr =>
        rcases cr with ⟨l, r, s⟩
        cases hk : semProofCheck tt kt ctx hyps kid with
        | none => simp [hc, hk] at h
        | some pc =>
          simp only [hc, hk] at h
          by_cases heq : semExprEq pc l = true
          · simp only [heq, ↓reduceIte, Option.some.injEq] at h
            subst h
            have hpcl : pc = l := (semExprEq_iff pc l).mp heq
            subst hpcl
            exact .conversion (semConvCheck_sound hc).1 (semProofCheck_sound_aux tt kt ctx hyps kid pc hk)
          · simp [heq] at h
    | .thm tid args kids, concl, h => by
      simp only [semProofCheck] at h
      cases hinf : semInferList tt ctx args with
      | none => simp [hinf] at h
      | some infos =>
        cases hkids : semProofCheckList tt kt ctx hyps kids with
        | none => simp [hinf, hkids] at h
        | some pcs =>
          simp only [hinf, hkids, semRowThmStep] at h
          cases hkt : kt[tid]? with
          | none => simp [hkt] at h
          | some ke =>
            simp only [hkt] at h
            cases hadm : semCheckAdmissibleInfos ke.args infos with
            | none => simp [hadm] at h
            | some ar =>
              rcases ar with ⟨vars, argEs⟩
              simp only [hadm] at h
              by_cases hmatch : ((ke.hyps.length == pcs.length) && semMatchHyps argEs ke.hyps pcs) = true
              · simp only [hmatch, ↓reduceIte] at h
                simp only [Bool.and_eq_true] at hmatch
                rcases semCheckAdmissible_sound hinf hadm with ⟨hargEq, hAdm⟩
                subst argEs
                have hHypsSub := semMatchHyps_sound hmatch.2
                have hConclSub := semSubst_sound args ke.concl concl h
                have hKidsChk := semProofCheckList_sound_aux tt kt ctx hyps kids pcs hkids
                have hThmDecl : thmTableSig kt tid = some ke.toTheoremDecl := by
                  simp [thmTableSig, hkt]
                have hInst : TheoremDecl.Instantiates (termTableSig tt) ctx.toContext
                    ke.toTheoremDecl (args.map SemExpr.toPreterm)
                    ⟨pcs.map SemExpr.toPreterm, concl.toPreterm⟩ :=
                  ⟨hAdm, hHypsSub, hConclSub⟩
                simpa [SemProofW.toProofWitness, SemProofW.toProofWitnessList_eq_map] using
                  ProofWitness.Checks.theoremApp hThmDecl hInst hKidsChk
              · simp [hmatch] at h
  termination_by structural pw => pw

  private theorem semProofCheckList_sound_aux (tt : List SemTermEntry) (kt : List SemThmEntry)
      (ctx : SemCtx) (hyps : List SemExpr) :
      ∀ (kids : List SemProofW) (pcs : List SemExpr),
      semProofCheckList tt kt ctx hyps kids = some pcs →
        ProofWitness.ChecksList (termTableSig tt) (defTableSig tt) (thmTableSig kt)
          ctx.toContext (hyps.map SemExpr.toPreterm)
          (kids.map SemProofW.toProofWitness) (pcs.map SemExpr.toPreterm)
    | [], pcs, h => by
      simp only [semProofCheckList, Option.some.injEq] at h
      subst h; exact .nil
    | k :: kRest, pcs, h => by
      simp only [semProofCheckList] at h
      cases hk0 : semProofCheck tt kt ctx hyps k with
      | none => simp [hk0] at h
      | some c0 =>
        cases hkr : semProofCheckList tt kt ctx hyps kRest with
        | none => simp [hk0, hkr] at h
        | some cs0 =>
          simp only [hk0, hkr, Option.some.injEq] at h
          subst h
          exact .cons (semProofCheck_sound_aux tt kt ctx hyps k c0 hk0)
            (semProofCheckList_sound_aux tt kt ctx hyps kRest cs0 hkr)
  termination_by structural kids => kids
end

/-- Soundness of `sem.proof-check.m`: refines onto `Kernel.ProofWitness.Checks` and `Kernel.Derives`. -/
theorem semProofCheck_sound {tt : List SemTermEntry} {kt : List SemThmEntry}
    {ctx : SemCtx} {hyps : List SemExpr} {pw : SemProofW} {concl : SemExpr}
    (h : semProofCheck tt kt ctx hyps pw = some concl) :
    ProofWitness.Checks (termTableSig tt) (defTableSig tt) (thmTableSig kt)
      ctx.toContext (hyps.map SemExpr.toPreterm) pw.toProofWitness concl.toPreterm ∧
    Derives (termTableSig tt) (defTableSig tt) (thmTableSig kt)
      ctx.toContext (hyps.map SemExpr.toPreterm) concl.toPreterm := by
  have hc := semProofCheck_sound_aux tt kt ctx hyps pw concl h
  exact ⟨hc, hc.derives⟩

/-! ## Section 7: Pure Theory Admission and Closed End-to-End Soundness -/

/-- Exact table representation of `Thy` on the Phase B semantic route. -/
structure SemThy where
  sorts : List SortInfo := []
  terms : List SemTermEntry := []
  thms : List SemThmEntry := []
  deriving DecidableEq, Repr

def SemThy.empty : SemThy := {}

/-- Indexed reverse association list: matches `Kernel.Admission.insert` under append. -/
def indexedRev {α : Type} (xs : List α) : List (Nat × α) :=
  (xs.zipIdx.map Prod.swap).reverse

def indexedDefsRev (xs : List SemTermEntry) : List (Nat × Definition.Body) :=
  (xs.zipIdx.filterMap (fun p => p.1.body.map (fun b => (p.2, b.toBody)))).reverse

theorem indexedRev_nil {α : Type} : indexedRev ([] : List α) = [] := rfl

theorem indexedRev_snoc {α : Type} (xs : List α) (x : α) :
    indexedRev (xs ++ [x]) = (xs.length, x) :: indexedRev xs := by
  unfold indexedRev
  rw [List.zipIdx_append, List.map_append, List.reverse_append]
  simp [List.zipIdx]

theorem indexedDefsRev_nil : indexedDefsRev [] = [] := rfl

theorem indexedDefsRev_snoc_none (xs : List SemTermEntry) (te : SemTermEntry)
    (h : te.body = none) :
    indexedDefsRev (xs ++ [te]) = indexedDefsRev xs := by
  unfold indexedDefsRev
  rw [List.zipIdx_append, List.filterMap_append, List.reverse_append]
  simp [List.zipIdx, h]

theorem indexedDefsRev_snoc_some (xs : List SemTermEntry) (te : SemTermEntry)
    (b : SemDefBody) (h : te.body = some b) :
    indexedDefsRev (xs ++ [te]) = (xs.length, b.toBody) :: indexedDefsRev xs := by
  unfold indexedDefsRev
  rw [List.zipIdx_append, List.filterMap_append, List.reverse_append]
  simp [List.zipIdx, h]

private theorem lookup_indexedRev {α : Type} (xs : List α) (i : Nat) :
    (indexedRev xs).lookup i = xs[i]? := by
  induction xs using List.reverseRecOn with
  | nil => simp [indexedRev]
  | append_singleton xs x ih =>
    rw [indexedRev_snoc, List.lookup_cons]
    by_cases h : i = xs.length
    · subst h
      simp
    · have hbeq : (i == xs.length) = false := beq_false_of_ne h
      rw [hbeq]
      simp only [ih]
      by_cases hlt : i < xs.length
      · rw [List.getElem?_append_left hlt]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

private theorem lookup_indexedDefsRev (xs : List SemTermEntry) (i : Nat) :
    (indexedDefsRev xs).lookup i = (xs[i]?).bind (fun te => te.body.map SemDefBody.toBody) := by
  induction xs using List.reverseRecOn with
  | nil => simp [indexedDefsRev]
  | append_singleton xs te ih =>
    cases hb : te.body with
    | none =>
      rw [indexedDefsRev_snoc_none xs te hb, ih]
      by_cases hlt : i < xs.length
      · rw [List.getElem?_append_left hlt]
      · by_cases heq : i = xs.length
        · subst heq
          rw [List.getElem?_eq_none (Nat.le_refl _), List.getElem?_append_right (Nat.le_refl _)]
          simp [hb]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    | some b =>
      rw [indexedDefsRev_snoc_some xs te b hb, List.lookup_cons]
      by_cases heq : i = xs.length
      · subst heq
        simp [hb]
      · have hbeq : (i == xs.length) = false := beq_false_of_ne heq
        rw [hbeq]
        simp only [ih]
        by_cases hlt : i < xs.length
        · rw [List.getElem?_append_left hlt]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-- Refinement map from `SemThy` to `Kernel.Theory`. -/
def SemThy.toTheory (th : SemThy) : Theory :=
  { sorts := indexedRev th.sorts
    terms := indexedRev (th.terms.map SemTermEntry.toTermDecl)
    definitions := indexedDefsRev th.terms
    theorems := indexedRev (th.thms.map SemThmEntry.toTheoremDecl) }

theorem SemThy.toTheory_empty : SemThy.empty.toTheory = ({} : Theory) := rfl

theorem SemThy.sortSignature_eq (th : SemThy) :
    th.toTheory.sortSignature = sortTableSig th.sorts := by
  funext i
  exact lookup_indexedRev th.sorts i

theorem SemThy.termSignature_eq (th : SemThy) :
    th.toTheory.termSignature = termTableSig th.terms := by
  funext i
  change (indexedRev (th.terms.map SemTermEntry.toTermDecl)).lookup i = _
  rw [lookup_indexedRev, List.getElem?_map]
  rfl

theorem SemThy.definitionSignature_eq (th : SemThy) :
    th.toTheory.definitionSignature = defTableSig th.terms := by
  funext i
  exact lookup_indexedDefsRev th.terms i

theorem SemThy.theoremSignature_eq (th : SemThy) :
    th.toTheory.theoremSignature = thmTableSig th.thms := by
  funext i
  change (indexedRev (th.thms.map SemThmEntry.toTheoremDecl)).lookup i = _
  rw [lookup_indexedRev, List.getElem?_map]
  rfl

/-- Exact transcription of `sem.check-term-hdr`. -/
def semCheckTermHdr (st : List SortInfo) (args : SemCtx) (retSort retDeps : Nat) : Bool :=
  semCheckCtx st args &&
    (match st[retSort]? with
     | some info => !info.pure
     | none => false) &&
    dsSubsetMask retDeps (semBoundMask args 0)

theorem semCheckTermHdr_sound {st : List SortInfo} {args : SemCtx} {retSort retDeps : Nat}
    (h : semCheckTermHdr st args retSort retDeps = true) :
    TermDecl.Admissible (sortTableSig st) ⟨args.toContext, retSort, bitFinset retDeps⟩ := by
  simp only [semCheckTermHdr, Bool.and_eq_true] at h
  rcases h with ⟨⟨hctx, hret⟩, hdeps⟩
  refine ⟨semCheckCtx_sound st args hctx, ?_, ?_⟩
  · cases hs : st[retSort]? with
    | none => simp [hs] at hret
    | some info =>
      simp only [hs, Bool.not_eq_true'] at hret
      exact ⟨info, hs, hret⟩
  · intro idx hidx
    have hsub := (dsSubsetMask_iff _ _).mp hdeps hidx
    exact (mem_bitFinset_semBoundMask_zero args idx).mp hsub

/-- Semantic admission requests matching `sem.admit-{sort,term,def,axiom,thm}`. -/
inductive SemAdmission where
  | sort (info : SortInfo)
  | term (args : SemCtx) (retSort retDeps : Nat)
  | defDecl (args : SemCtx) (retSort retDeps : Nat) (dummies : List Nat) (body : SemExpr)
  | axiomDecl (args : SemCtx) (hyps : List SemExpr) (concl : SemExpr)
  | theoremDecl (args : SemCtx) (hyps : List SemExpr) (concl : SemExpr)
      (dummies : List Nat) (proof : SemProofW)
  deriving Repr

/-- Exact `Kernel.Admission` corresponding to a semantic request at theory `th`. -/
def SemAdmission.toKernelAdmission (th : SemThy) : SemAdmission → Admission
  | .sort info => .sort th.sorts.length info
  | .term args retSort retDeps =>
      .term th.terms.length ⟨args.toContext, retSort, bitFinset retDeps⟩
  | .defDecl args retSort retDeps dummies body =>
      .definition th.terms.length ⟨args.toContext, retSort, bitFinset retDeps⟩ ⟨dummies, body.toPreterm⟩
  | .axiomDecl args hyps concl =>
      .axiomDecl th.thms.length ⟨args.toContext, hyps.map SemExpr.toPreterm, concl.toPreterm⟩
  | .theoremDecl args hyps concl dummies proof =>
      .theoremDecl th.thms.length ⟨args.toContext, hyps.map SemExpr.toPreterm, concl.toPreterm⟩
        dummies proof.toProofWitness

/-- Exact transcription of `sem.admit-{sort,term,def,axiom,thm}` in `MM0Kernel.module`. -/
def semAdmit (th : SemThy) : SemAdmission → Option SemThy
  | .sort info =>
      some { th with sorts := th.sorts ++ [info] }
  | .term args retSort retDeps =>
      if semCheckTermHdr th.sorts args retSort retDeps then
        some { th with terms := th.terms ++ [⟨args, retSort, retDeps, none⟩] }
      else none
  | .defDecl args retSort retDeps dummies body =>
      if semCheckTermHdr th.sorts args retSort retDeps && semCheckDummies th.sorts dummies then
        let fullCtx := args ++ semOfDummies dummies
        match semInfer th.terms fullCtx body with
        | some (bsort, _, _) =>
            if bsort == retSort then
              match semFv th.terms fullCtx body with
              | some fv =>
                  if dsSubsetMask fv retDeps then
                    some { th with terms := th.terms ++ [⟨args, retSort, retDeps, some ⟨dummies, body⟩⟩] }
                  else none
              | none => none
            else none
        | none => none
      else none
  | .axiomDecl args hyps concl =>
      if semCheckCtx th.sorts args && semCheckStmts th.sorts th.terms args hyps &&
          semCheckStmt th.sorts th.terms args concl then
        some { th with thms := th.thms ++ [⟨args, hyps, concl⟩] }
      else none
  | .theoremDecl args hyps concl dummies proof =>
      if semCheckCtx th.sorts args && semCheckStmts th.sorts th.terms args hyps &&
          semCheckStmt th.sorts th.terms args concl && semCheckDummies th.sorts dummies then
        let proofCtx := args ++ semOfDummies dummies
        match semProofCheck th.terms th.thms proofCtx hyps proof with
        | some pConcl =>
            if semExprEq pConcl concl then
              some { th with thms := th.thms ++ [⟨args, hyps, concl⟩] }
            else none
        | none => none
      else none

/-- Every accepted semantic admission refines onto both `Kernel.Admission.Authorized`
and `Kernel.Theory.Step`. -/
theorem semAdmit_refines {th th' : SemThy} {req : SemAdmission}
    (h : semAdmit th req = some th') :
    Admission.Authorized th.toTheory (req.toKernelAdmission th) ∧
    Theory.Step th.toTheory (req.toKernelAdmission th) th'.toTheory := by
  cases req with
  | sort info =>
    simp only [semAdmit, Option.some.injEq] at h
    subst h
    have hfresh : th.toTheory.sortSignature th.sorts.length = none := by
      rw [th.sortSignature_eq]; exact List.getElem?_eq_none (Nat.le_refl _)
    have hauth : Admission.Authorized th.toTheory (.sort th.sorts.length info) := .sort hfresh
    have hstep : ({ th with sorts := th.sorts ++ [info] } : SemThy).toTheory =
        (Admission.sort th.sorts.length info).insert th.toTheory := by
      simp [SemThy.toTheory, Admission.insert, indexedRev_snoc]
    rw [hstep]
    exact ⟨hauth, .intro hauth⟩
  | term args retSort retDeps =>
    simp only [semAdmit] at h
    by_cases hhdr : semCheckTermHdr th.sorts args retSort retDeps = true
    · simp only [hhdr, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hfresh : th.toTheory.termSignature th.terms.length = none := by
        rw [th.termSignature_eq]
        simp [termTableSig]
      have hadm : TermDecl.Admissible th.toTheory.sortSignature
          ⟨args.toContext, retSort, bitFinset retDeps⟩ := by
        rw [th.sortSignature_eq]
        exact semCheckTermHdr_sound hhdr
      have hauth : Admission.Authorized th.toTheory
          (.term th.terms.length ⟨args.toContext, retSort, bitFinset retDeps⟩) :=
        .term hfresh hadm
      have hstep : ({ th with terms := th.terms ++ [⟨args, retSort, retDeps, none⟩] } : SemThy).toTheory =
          (Admission.term th.terms.length ⟨args.toContext, retSort, bitFinset retDeps⟩).insert th.toTheory := by
        simp [SemThy.toTheory, Admission.insert, List.map_append, indexedRev_snoc,
          indexedDefsRev_snoc_none, SemTermEntry.toTermDecl]
      rw [hstep]
      exact ⟨hauth, .intro hauth⟩
    · simp [hhdr] at h
  | defDecl args retSort retDeps dummies body =>
    simp only [semAdmit] at h
    by_cases hhd : (semCheckTermHdr th.sorts args retSort retDeps &&
        semCheckDummies th.sorts dummies) = true
    · simp only [hhd, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at hhd
      cases hi : semInfer th.terms (args ++ semOfDummies dummies) body with
      | none => simp [hi] at h
      | some tr =>
        rcases tr with ⟨bsort, bbnd, bvars⟩
        simp only [hi] at h
        by_cases hseq : (bsort == retSort) = true
        · simp only [hseq, ↓reduceIte] at h
          have hbs : bsort = retSort := beq_iff_eq.mp hseq
          subst hbs
          cases hfv : semFv th.terms (args ++ semOfDummies dummies) body with
          | none => simp [hfv] at h
          | some fv =>
            simp only [hfv] at h
            by_cases hsub : dsSubsetMask fv retDeps = true
            · simp only [hsub, ↓reduceIte, Option.some.injEq] at h
              subst h
              have hfreshT : th.toTheory.termSignature th.terms.length = none := by
                rw [th.termSignature_eq]
                simp [termTableSig]
              have hfreshD : th.toTheory.definitionSignature th.terms.length = none := by
                rw [th.definitionSignature_eq]
                simp [defTableSig]
              have hadmT : TermDecl.Admissible th.toTheory.sortSignature
                  ⟨args.toContext, bsort, bitFinset retDeps⟩ := by
                rw [th.sortSignature_eq]
                exact semCheckTermHdr_sound hhd.1
              have hctxEq : (args ++ semOfDummies dummies).toContext =
                  Definition.Body.context ⟨args.toContext, bsort, bitFinset retDeps⟩
                    ⟨dummies, body.toPreterm⟩ := by
                simp [Definition.Body.context, SemCtx.toContext_append, semOfDummies_toContext]
              have htyBody : Preterm.HasType th.toTheory.termSignature
                  (Definition.Body.context ⟨args.toContext, bsort, bitFinset retDeps⟩
                    ⟨dummies, body.toPreterm⟩) body.toPreterm [] bsort := by
                rw [th.termSignature_eq, ← hctxEq]
                exact (semInfer_sound th.terms (args ++ semOfDummies dummies) body bsort bbnd bvars hi).1
              have hfvBody : Preterm.FreeVars th.toTheory.termSignature
                  (Definition.Body.context ⟨args.toContext, bsort, bitFinset retDeps⟩
                    ⟨dummies, body.toPreterm⟩) body.toPreterm (bitFinset fv) := by
                rw [th.termSignature_eq, ← hctxEq]
                exact semFv_sound th.terms (args ++ semOfDummies dummies) body fv hfv
              have hadmB : Definition.AdmissibleBody th.toTheory.sortSignature th.toTheory.termSignature
                  ⟨args.toContext, bsort, bitFinset retDeps⟩ ⟨dummies, body.toPreterm⟩ := by
                refine ⟨?_, htyBody, bitFinset fv, hfvBody, (dsSubsetMask_iff fv retDeps).mp hsub⟩
                rw [th.sortSignature_eq]
                exact semCheckDummies_sound th.sorts dummies hhd.2
              have hauth : Admission.Authorized th.toTheory
                  (.definition th.terms.length ⟨args.toContext, bsort, bitFinset retDeps⟩
                    ⟨dummies, body.toPreterm⟩) :=
                .definition hfreshT hfreshD hadmT hadmB
              have hstep : ({ th with terms := th.terms ++
                  [⟨args, bsort, retDeps, some ⟨dummies, body⟩⟩] } : SemThy).toTheory =
                  (Admission.definition th.terms.length ⟨args.toContext, bsort, bitFinset retDeps⟩
                    ⟨dummies, body.toPreterm⟩).insert th.toTheory := by
                simp [SemThy.toTheory, Admission.insert, List.map_append, indexedRev_snoc,
                  indexedDefsRev_snoc_some, SemTermEntry.toTermDecl, SemDefBody.toBody]
              rw [hstep]
              exact ⟨hauth, .intro hauth⟩
            · simp [hsub] at h
        · simp [hseq] at h
    · simp [hhd] at h
  | axiomDecl args hyps concl =>
    simp only [semAdmit] at h
    by_cases hok : (semCheckCtx th.sorts args && semCheckStmts th.sorts th.terms args hyps &&
        semCheckStmt th.sorts th.terms args concl) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hok
      have hfresh : th.toTheory.theoremSignature th.thms.length = none := by
        rw [th.theoremSignature_eq]
        simp [thmTableSig]
      have hadm : TheoremDecl.Admissible th.toTheory.sortSignature th.toTheory.termSignature
          ⟨args.toContext, hyps.map SemExpr.toPreterm, concl.toPreterm⟩ := by
        rw [th.sortSignature_eq, th.termSignature_eq]
        exact ⟨semCheckCtx_sound th.sorts args hok.1.1,
          semCheckStmts_sound hok.1.2,
          semCheckStmt_sound hok.2⟩
      have hauth : Admission.Authorized th.toTheory
          (.axiomDecl th.thms.length ⟨args.toContext, hyps.map SemExpr.toPreterm, concl.toPreterm⟩) :=
        .axiomDecl hfresh hadm
      have hstep : ({ th with thms := th.thms ++ [⟨args, hyps, concl⟩] } : SemThy).toTheory =
          (Admission.axiomDecl th.thms.length
            ⟨args.toContext, hyps.map SemExpr.toPreterm, concl.toPreterm⟩).insert th.toTheory := by
        simp [SemThy.toTheory, Admission.insert, List.map_append, indexedRev_snoc,
          SemThmEntry.toTheoremDecl]
      rw [hstep]
      exact ⟨hauth, .intro hauth⟩
    · simp [hok] at h
  | theoremDecl args hyps concl dummies proof =>
    simp only [semAdmit] at h
    by_cases hok : (semCheckCtx th.sorts args && semCheckStmts th.sorts th.terms args hyps &&
        semCheckStmt th.sorts th.terms args concl && semCheckDummies th.sorts dummies) = true
    · simp only [hok, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at hok
      cases hp : semProofCheck th.terms th.thms (args ++ semOfDummies dummies) hyps proof with
      | none => simp [hp] at h
      | some pConcl =>
        simp only [hp] at h
        by_cases hroot : semExprEq pConcl concl = true
        · simp only [hroot, ↓reduceIte, Option.some.injEq] at h
          subst h
          have hpeq : pConcl = concl := (semExprEq_iff pConcl concl).mp hroot
          subst hpeq
          have hfresh : th.toTheory.theoremSignature th.thms.length = none := by
            rw [th.theoremSignature_eq]
            simp [thmTableSig]
          have hadm : TheoremDecl.Admissible th.toTheory.sortSignature th.toTheory.termSignature
              ⟨args.toContext, hyps.map SemExpr.toPreterm, pConcl.toPreterm⟩ := by
            rw [th.sortSignature_eq, th.termSignature_eq]
            exact ⟨semCheckCtx_sound th.sorts args hok.1.1.1,
              semCheckStmts_sound hok.1.1.2,
              semCheckStmt_sound hok.1.2⟩
          have hdum : ∀ s ∈ dummies, ∃ info, th.toTheory.sortSignature s = some info ∧
              info.strict = false ∧ info.free = false := by
            rw [th.sortSignature_eq]
            exact semCheckDummies_sound th.sorts dummies hok.2
          have hctxEq : (args ++ semOfDummies dummies).toContext =
              Admission.proofContext
                ⟨args.toContext, hyps.map SemExpr.toPreterm, pConcl.toPreterm⟩ dummies := by
            simp [Admission.proofContext, SemCtx.toContext_append, semOfDummies_toContext]
          have hprf : ProofWitness.Checks th.toTheory.termSignature th.toTheory.definitionSignature
              th.toTheory.theoremSignature
              (Admission.proofContext
                ⟨args.toContext, hyps.map SemExpr.toPreterm, pConcl.toPreterm⟩ dummies)
              (hyps.map SemExpr.toPreterm) proof.toProofWitness pConcl.toPreterm := by
            rw [th.termSignature_eq, th.definitionSignature_eq, th.theoremSignature_eq, ← hctxEq]
            exact (semProofCheck_sound hp).1
          have hauth : Admission.Authorized th.toTheory
              (.theoremDecl th.thms.length
                ⟨args.toContext, hyps.map SemExpr.toPreterm, pConcl.toPreterm⟩
                dummies proof.toProofWitness) :=
            .theoremDecl hfresh hadm hdum hprf
          have hstep : ({ th with thms := th.thms ++ [⟨args, hyps, pConcl⟩] } : SemThy).toTheory =
              (Admission.theoremDecl th.thms.length
                ⟨args.toContext, hyps.map SemExpr.toPreterm, pConcl.toPreterm⟩
                dummies proof.toProofWitness).insert th.toTheory := by
            simp [SemThy.toTheory, Admission.insert, List.map_append, indexedRev_snoc,
              SemThmEntry.toTheoremDecl]
          rw [hstep]
          exact ⟨hauth, .intro hauth⟩
        · simp [hroot] at h
    · simp [hok] at h

/-- Sequential execution of semantic admissions over `SemThy`. -/
def semRun : SemThy → List SemAdmission → Option SemThy
  | th, [] => some th
  | th, req :: rest =>
      match semAdmit th req with
      | none => none
      | some th' => semRun th' rest

/-- Exact `Kernel.Theory.Runs` refinement of `semRun`. -/
theorem semRun_refines {th th' : SemThy} {reqs : List SemAdmission}
    (h : semRun th reqs = some th') :
    ∃ adms : List Admission, Theory.Runs th.toTheory adms th'.toTheory := by
  induction reqs generalizing th with
  | nil =>
    simp only [semRun, Option.some.injEq] at h
    subst h
    exact ⟨[], .nil th.toTheory⟩
  | cons req rest ih =>
    simp only [semRun] at h
    cases ha : semAdmit th req with
    | none => simp [ha] at h
    | some th1 =>
      simp only [ha] at h
      obtain ⟨_, hstep⟩ := semAdmit_refines ha
      obtain ⟨adms, hruns⟩ := ih h
      exact ⟨req.toKernelAdmission th :: adms, .cons hstep hruns⟩

/-- Closed end-to-end whole-theory soundness from empty `Thy`:
no well-formedness or declaration-profile premise is supplied. -/
theorem semRun_from_empty_wellFormed {reqs : List SemAdmission} {th : SemThy}
    (h : semRun SemThy.empty reqs = some th) :
    (∃ adms : List Admission, Theory.Runs ({} : Theory) adms th.toTheory) ∧
    Theory.WellFormed th.toTheory := by
  obtain ⟨adms, hruns⟩ := semRun_refines h
  rw [SemThy.toTheory_empty] at hruns
  exact ⟨⟨adms, hruns⟩, hruns.wellFormed Theory.empty_wellFormed⟩

/-- Closed end-to-end theorem soundness from empty `Thy`:
when `semRun SemThy.empty prefixReqs` reaches `th` and `semAdmit th (.theoremDecl ...)`
accepts a theorem, the theorem is authorized, its proof witness checks, its conclusion is
derived in `Kernel.Derives`, and both the extended theory and the theorem statement satisfy
`Kernel.Theory.WellFormed` and `Kernel.Preterm.IsStatement` — with zero premises decided by
the checker. -/
theorem semRun_from_empty_theorem_derives
    {prefixReqs : List SemAdmission} {th th' : SemThy}
    {args : SemCtx} {hyps : List SemExpr} {concl : SemExpr}
    {dummies : List Nat} {proof : SemProofW}
    (hrun : semRun SemThy.empty (prefixReqs ++ [.theoremDecl args hyps concl dummies proof]) = some th')
    (hpref : semRun SemThy.empty prefixReqs = some th) :
    let decl : TheoremDecl := ⟨args.toContext, hyps.map SemExpr.toPreterm, concl.toPreterm⟩
    let pctx : Context := Admission.proofContext decl dummies
    Theory.WellFormed th.toTheory ∧
    Theory.WellFormed th'.toTheory ∧
    Admission.Authorized th.toTheory (.theoremDecl th.thms.length decl dummies proof.toProofWitness) ∧
    ProofWitness.Checks th.toTheory.termSignature th.toTheory.definitionSignature
      th.toTheory.theoremSignature pctx (hyps.map SemExpr.toPreterm)
      proof.toProofWitness concl.toPreterm ∧
    Derives th.toTheory.termSignature th.toTheory.definitionSignature
      th.toTheory.theoremSignature pctx (hyps.map SemExpr.toPreterm) concl.toPreterm ∧
    Preterm.IsStatement th.toTheory.sortSignature th.toTheory.termSignature
      args.toContext concl.toPreterm := by
  have hsplit : ∀ a b t0 t1 t2,
      semRun t0 (a ++ b) = some t2 → semRun t0 a = some t1 → semRun t1 b = some t2 := by
    intro a
    induction a with
    | nil =>
      intro b t0 t1 t2 h1 h2
      simp only [semRun, Option.some.injEq] at h2
      subst h2; exact h1
    | cons r rs ih =>
      intro b t0 t1 t2 h1 h2
      simp only [List.cons_append, semRun] at h1
      simp only [semRun] at h2
      cases ha : semAdmit t0 r with
      | none => simp [ha] at h2
      | some tm =>
        simp only [ha] at h1 h2
        exact ih b tm t1 t2 h1 h2
  have hlast := hsplit prefixReqs [.theoremDecl args hyps concl dummies proof] SemThy.empty th th' hrun hpref
  simp only [semRun] at hlast
  cases hadm : semAdmit th (.theoremDecl args hyps concl dummies proof) with
  | none => simp [hadm] at hlast
  | some th1 =>
    simp only [hadm, Option.some.injEq] at hlast
    subst hlast
    have hwf0 := (semRun_from_empty_wellFormed hpref).2
    have hwf1 := (semRun_from_empty_wellFormed hrun).2
    rcases semAdmit_refines hadm with ⟨hauth, _⟩
    cases hauth with
    | theoremDecl hfresh hdeclAdm hdums hchecks =>
      exact ⟨hwf0, hwf1, .theoremDecl hfresh hdeclAdm hdums hchecks,
        hchecks, hchecks.derives, hdeclAdm.conclusion⟩

/-! ## Section 8: Positive and Negative Whole-Sequence Controls -/

namespace Examples

private def sortWff : SortInfo := ⟨false, true, true, false⟩
private def sortSet : SortInfo := ⟨false, false, false, false⟩
private def sortPure : SortInfo := ⟨true, false, false, false⟩
private def sortFree : SortInfo := ⟨false, false, false, true⟩

/-- Base theory: `strict provable sort wff` (0), `sort set` (1), `pure sort p` (2), `free sort f` (3);
terms `im(a b: wff): wff` (0), `eq(x y: set): wff` (1), `all({x: set} (p: wff x)): wff` (2);
def `idw(a: wff): wff = a` (3), def `ex_eq: wff` with dummy `d: set` and body `all d (eq d d)` (4);
axioms `ax_id(p: wff): im p p` (0) and `ax_5({x: set} (p: wff)): im p (all x p)` (1). -/
private def baseReqs : List SemAdmission := [
  .sort sortWff,
  .sort sortSet,
  .sort sortPure,
  .sort sortFree,
  .term [.reg 0 0, .reg 0 0] 0 0,
  .term [.reg 1 0, .reg 1 0] 0 0,
  .term [.bound 1, .reg 0 1] 0 0,
  .defDecl [.reg 0 0] 0 0 [] (.var 0),
  .defDecl [] 0 0 [1] (.app 2 [.var 0, .app 1 [.var 0, .var 0]]),
  .axiomDecl [.reg 0 0] [] (.app 0 [.var 0, .var 0]),
  .axiomDecl [.bound 1, .reg 0 0] [] (.app 0 [.var 1, .app 2 [.var 0, .var 1]])
]

/-- Positive example: proved theorem using `cv.unfold` + `cv.symm` + `pw.conv` + `pw.thm`. -/
private def posThmReq : SemAdmission :=
  .theoremDecl
    [.reg 0 0]
    []
    (.app 0 [.app 3 [.var 0], .var 0])
    []
    (.conv
      (.cong 0 [.symm (.unfold 3 [.var 0] []), .refl (.var 0)])
      (.thm 0 [.var 0] []))

private def baseThy : Option SemThy := semRun SemThy.empty baseReqs
private def posThy : Option SemThy := semRun SemThy.empty (baseReqs ++ [posThmReq])

theorem positive_base_accepts : baseThy.isSome = true := by decide
theorem positive_theorem_accepts : posThy.isSome = true := by decide

/-- End-to-end positive example invoking `semRun_from_empty_theorem_derives` directly. -/
theorem positive_theorem_derives_in_kernel :
    ∃ th th' : SemThy,
      semRun SemThy.empty baseReqs = some th ∧
      semRun SemThy.empty (baseReqs ++ [posThmReq]) = some th' ∧
      Derives th.toTheory.termSignature th.toTheory.definitionSignature
        th.toTheory.theoremSignature [.regular 0 ∅] []
        (SemExpr.app 0 [.app 3 [.var 0], .var 0]).toPreterm ∧
      Preterm.IsStatement th.toTheory.sortSignature th.toTheory.termSignature
        [.regular 0 ∅] (SemExpr.app 0 [.app 3 [.var 0], .var 0]).toPreterm := by
  have h1 : ∃ th, semRun SemThy.empty baseReqs = some th := Option.isSome_iff_exists.mp positive_base_accepts
  have h2 : ∃ th', semRun SemThy.empty (baseReqs ++ [posThmReq]) = some th' :=
    Option.isSome_iff_exists.mp positive_theorem_accepts
  rcases h1 with ⟨th, hth⟩
  rcases h2 with ⟨th', hth'⟩
  have hres := semRun_from_empty_theorem_derives hth' hth
  refine ⟨th, th', hth, hth', ?_, ?_⟩
  · simpa [Admission.proofContext, SemCtx.toContext, SemBinder.toBinder, bitFinset_zero] using hres.2.2.2.2.1
  · simpa [SemCtx.toContext, SemBinder.toBinder, bitFinset_zero] using hres.2.2.2.2.2

/-- Negative 1: bound variable in `strict` sort (`wff`, sort 0) refused. -/
theorem negative_bound_in_strict_refused :
    semRun SemThy.empty (baseReqs ++ [.term [.bound 0] 0 0]) = none := by decide

/-- Negative 2: dummy in `free` sort (sort 3) refused. -/
theorem negative_dummy_in_free_refused :
    semRun SemThy.empty (baseReqs ++ [.defDecl [] 0 0 [3] (.app 0 [.var 0, .var 0])]) = none := by decide

/-- Negative 3: term with return sort in `pure` sort (sort 2) refused. -/
theorem negative_term_in_pure_refused :
    semRun SemThy.empty (baseReqs ++ [.term [] 2 0]) = none := by decide

/-- Negative 4: axiom conclusion in non-`provable` sort (`set`, sort 1) refused. -/
theorem negative_axiom_nonprovable_refused :
    semRun SemThy.empty (baseReqs ++ [.axiomDecl [.bound 1] [] (.var 0)]) = none := by decide

/-- Negative 5: definition body with escaping dummy variable refused (`eq d d` has free `d`). -/
theorem negative_def_escaping_dummy_refused :
    semRun SemThy.empty (baseReqs ++ [.defDecl [] 0 0 [1] (.app 1 [.var 0, .var 0])]) = none := by decide

/-- Negative 6: theorem application violating disjoint variable condition (`ax_5 x (eq x x)`) refused. -/
theorem negative_dv_violation_refused :
    semRun SemThy.empty (baseReqs ++ [
      .theoremDecl [.bound 1] []
        (.app 0 [.app 1 [.var 0, .var 0], .app 2 [.var 0, .app 1 [.var 0, .var 0]]]) []
        (.thm 1 [.var 0, .app 1 [.var 0, .var 0]] [])
    ]) = none := by decide

/-- Negative 7: unfolding with non-fresh dummy image (`d` collides with `x` occurring in arg) refused. -/
theorem negative_unfold_nonfresh_dummy_refused :
    semRun SemThy.empty [
      .sort sortWff,
      .sort sortSet,
      .term [.reg 1 0, .reg 1 0] 0 0,
      .term [.bound 1, .reg 0 1] 0 0,
      .defDecl [.reg 0 0] 0 0 [1] (.app 1 [.var 1, .var 0]),
      .theoremDecl [.bound 1]
        [.app 2 [.app 0 [.var 0, .var 0]]]
        (.app 1 [.var 0, .app 0 [.var 0, .var 0]])
        []
        (.conv (.unfold 2 [.app 0 [.var 0, .var 0]] [0]) (.hyp 0))
    ] = none := by decide

/-- Negative 8: unfolding with duplicate dummy images `[0, 0]` refused. -/
theorem negative_unfold_duplicate_dummy_refused :
    semRun SemThy.empty [
      .sort sortWff,
      .sort sortSet,
      .term [.reg 1 0, .reg 1 0] 0 0,
      .term [.bound 1, .reg 0 1] 0 0,
      .defDecl [] 0 0 [1, 1] (.app 1 [.var 0, .app 1 [.var 1, .app 0 [.var 0, .var 1]]]),
      .theoremDecl [.bound 1]
        [.app 2 []]
        (.app 1 [.var 0, .app 1 [.var 0, .app 0 [.var 0, .var 0]]])
        []
        (.conv (.unfold 2 [] [0, 0]) (.hyp 0))
    ] = none := by decide

/-- Negative 9: proof concluding a different formula than the declared statement refused. -/
theorem negative_wrong_conclusion_refused :
    semRun SemThy.empty (baseReqs ++ [
      .theoremDecl [.reg 0 0, .reg 0 0] [] (.app 0 [.var 0, .var 1]) [] (.thm 0 [.var 0] [])
    ]) = none := by decide

end Examples

end Mettapedia.Languages.MM0.RuleModuleSemanticSoundness
