module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Multiset.DershowitzManna
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Computability.TuringMachine.Config
public import Mathlib.Computability.Halting
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.FinCases
public import Mettapedia.Logic.SaturatedModels.TermOrders
public import Mettapedia.Logic.SaturatedModels.UniversalMinskyBoundary

/-!
# Track A.2: Equality-Free Horn LPO-Saturated Finite Clause Set with No Computable Model

Settles the open equality-free pure ordered-resolution question (left open in Q1):

There exists a **finite set `N_ef` of equality-free Horn clauses** (at most one positive literal
per clause, NO built-in equality symbol at all, NO selection!) over a 2-constructor binary-tree
term signature `{leaf/0, pair/2}` and four predicate symbols `{Eq/2, Step/2, Reach/2, Sep/1}`
such that:

1. `N_ef` is **finite** (`N_ef_finite`);
2. Under genuine ground Lexicographic Path Order (`lpoGroundGt`, precedence
   `Sep > Reach > Step > Eq > pair > leaf`), the ground closure `Gnd(N_ef)` is **saturated up to
   Bachmair–Ganzinger ground ordered-resolution redundancy** (`ef_saturated`):
   - Every resolution inference inside the computation subtheory `Eq ∪ Step ∪ Reach` produces a
     **syntactic tautology** (100% syntactically saturated, zero factoring because every clause
     is Horn!);
   - The unique non-tautological resolution inference (`C1 × C2 → R₀`) is semantically redundant
     below `C2` because `Eq ∪ Step ∪ Reach` uniquely fixes BOTH truth and falsity of every
     ground `Eq`, `Step`, and `Reach` atom in every model, and `Turing.ToPartrec` is deterministic;
3. `N_ef` is **consistent** (`ef_consistent`, satisfied by the standard ground interpretation);
4. In **every first-order model** `I` of `N_ef` (including non-Herbrand / non-standard domains!),
   `fun n => I.sepI (I.eval (enNum n))` is **not computable** (`ef_no_computable_model`),
   so NO model of `N_ef` has a computable domain encoding, computable `pair`, and decidable `Sep`!

## Architectural Contrast with Pure Positive Horn
Pure positive Horn relational encodings allow over-approximation (`Reach ≡ True`), breaking
semantic redundancy of `R₀`. Adding *reverse* Horn clauses (still at most one positive literal,
with their negative literal strictly maximal under LPO!) eliminates over-approximation while
remaining 100% equality-free and Horn.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree

open _root_.Relation Turing.ToPartrec StateTransition
open Mettapedia.Logic.LP
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.TermOrders
open Mettapedia.Logic.SaturatedModels.UniversalMinskyBoundary

/-! ==========================================================================
    SECTION 1: BINARY TREES, PATTERNS, AND COMPLETE LINEAR COMPLEMENTATION
    ========================================================================== -/

/-- Ground binary trees over `{leaf, pair}` (2 constructors total). -/
inductive BTree : Type where
  | leaf : BTree
  | pair : BTree → BTree → BTree
  deriving DecidableEq

instance : Nonempty BTree := ⟨.leaf⟩

/-- Open binary-tree patterns with numbered variables `ℕ`. -/
inductive BPat : Type where
  | var : ℕ → BPat
  | leaf : BPat
  | pair : BPat → BPat → BPat
  deriving DecidableEq

def BPat.subst (θ : ℕ → BTree) : BPat → BTree
  | .var n => θ n
  | .leaf => .leaf
  | .pair a b => .pair (a.subst θ) (b.subst θ)

def BPat.occurs (x : ℕ) : BPat → Bool
  | .var n => n == x
  | .leaf => false
  | .pair a b => a.occurs x || b.occurs x

theorem BPat.subst_congr (θ θ' : ℕ → BTree) : ∀ p : BPat,
    (∀ x, p.occurs x = true → θ x = θ' x) → p.subst θ = p.subst θ'
  | .var n, h => h n (by simp [BPat.occurs])
  | .leaf, _ => rfl
  | .pair a b, h => by
      simp only [BPat.subst]
      rw [BPat.subst_congr θ θ' a (fun x hx => h x (by simp [BPat.occurs, hx])),
          BPat.subst_congr θ θ' b (fun x hx => h x (by simp [BPat.occurs, hx]))]

theorem BPat.subst_eq_vars (θ θ' : ℕ → BTree) : ∀ p : BPat,
    p.subst θ = p.subst θ' → ∀ x, p.occurs x = true → θ x = θ' x
  | .var n, h, x, hx => by
      simp only [BPat.occurs, beq_iff_eq] at hx
      subst hx; exact h
  | .leaf, _, _, hx => by simp [BPat.occurs] at hx
  | .pair a b, h, x, hx => by
      simp only [BPat.subst, BTree.pair.injEq] at h
      simp only [BPat.occurs, Bool.or_eq_true] at hx
      rcases hx with ha | hb
      · exact BPat.subst_eq_vars θ θ' a h.1 x ha
      · exact BPat.subst_eq_vars θ θ' b h.2 x hb

/-- Wildcard linear patterns (each `.any` stands for a distinct fresh variable). -/
inductive WPat : Type where
  | any : WPat
  | leaf : WPat
  | pair : WPat → WPat → WPat
  deriving DecidableEq

def WPat.matches (t : BTree) : WPat → Bool
  | .any => true
  | .leaf => match t with | .leaf => true | .pair _ _ => false
  | .pair p1 p2 => match t with | .leaf => false | .pair t1 t2 => p1.matches t1 && p2.matches t2

def WPat.ofBPat : BPat → WPat
  | .var _ => .any
  | .leaf => .leaf
  | .pair a b => .pair (ofBPat a) (ofBPat b)

theorem matches_ofBPat_of_subst (p : BPat) (θ : ℕ → BTree) :
    (WPat.ofBPat p).matches (p.subst θ) = true := by
  induction p with
  | var _ => simp [WPat.ofBPat, WPat.matches]
  | leaf => rfl
  | pair a b iha ihb => simp [WPat.ofBPat, BPat.subst, WPat.matches, iha, ihb]

/-- Exact intersection of two wildcard patterns. -/
def WPat.inter : WPat → WPat → Option WPat
  | .any, q => some q
  | p, .any => some p
  | .leaf, .leaf => some .leaf
  | .pair p1 p2, .pair q1 q2 =>
      match WPat.inter p1 q1, WPat.inter p2 q2 with
      | some r1, some r2 => some (.pair r1 r2)
      | _, _ => none
  | _, _ => none

theorem WPat.matches_inter (t : BTree) : ∀ p q : WPat,
    (p.matches t = true ∧ q.matches t = true) ↔
      ∃ r, WPat.inter p q = some r ∧ r.matches t = true
  | .any, q => by simp [WPat.inter, WPat.matches]
  | p, .any => by cases p <;> simp [WPat.inter, WPat.matches]
  | .leaf, .leaf => by cases t <;> simp [WPat.inter, WPat.matches]
  | .leaf, .pair _ _ => by cases t <;> simp [WPat.inter, WPat.matches]
  | .pair _ _, .leaf => by cases t <;> simp [WPat.inter, WPat.matches]
  | .pair p1 p2, .pair q1 q2 => by
      cases t with
      | leaf =>
          simp only [WPat.matches, Bool.false_eq_true, and_self, false_iff, not_exists, not_and]
          intro r hr
          unfold WPat.inter at hr
          split at hr
          · cases hr; simp [WPat.matches]
          · cases hr
      | pair t1 t2 =>
          simp only [WPat.matches, Bool.and_eq_true]
          have h1 := WPat.matches_inter t1 p1 q1
          have h2 := WPat.matches_inter t2 p2 q2
          constructor
          · rintro ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩
            obtain ⟨r1, hr1, hm1⟩ := h1.mp ⟨hp1, hq1⟩
            obtain ⟨r2, hr2, hm2⟩ := h2.mp ⟨hp2, hq2⟩
            exact ⟨.pair r1 r2, by simp [WPat.inter, hr1, hr2], by simp [WPat.matches, hm1, hm2]⟩
          · rintro ⟨r, hr, hmr⟩
            unfold WPat.inter at hr
            cases hi1 : WPat.inter p1 q1 with
            | none => simp [hi1] at hr
            | some r1 =>
                cases hi2 : WPat.inter p2 q2 with
                | none => simp [hi1, hi2] at hr
                | some r2 =>
                    simp only [hi1, hi2, Option.some.injEq] at hr
                    subst hr
                    simp only [WPat.matches, Bool.and_eq_true] at hmr
                    have ⟨hp1, hq1⟩ := h1.mpr ⟨r1, hi1, hmr.1⟩
                    have ⟨hp2, hq2⟩ := h2.mpr ⟨r2, hi2, hmr.2⟩
                    exact ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩

/-- Exact set difference `Inst(q) \ Inst(p)` as a finite list of wildcard patterns. -/
def WPat.subtract : WPat → WPat → List WPat
  | _, .any => []
  | .any, .leaf => [.pair .any .any]
  | .any, .pair p1 p2 =>
      .leaf ::
      (WPat.subtract .any p1).map (fun r1 => .pair r1 .any) ++
      (WPat.subtract .any p2).map (fun r2 => .pair p1 r2)
  | .leaf, .leaf => []
  | .leaf, .pair _ _ => [.leaf]
  | .pair q1 q2, .leaf => [.pair q1 q2]
  | .pair q1 q2, .pair p1 p2 =>
      (WPat.subtract q1 p1).map (fun r1 => .pair r1 q2) ++
      (match WPat.inter q1 p1 with
       | none => []
       | some m1 => (WPat.subtract q2 p2).map (fun r2 => .pair m1 r2))

theorem WPat.matches_subtract (t : BTree) : ∀ q p : WPat,
    (q.matches t = true ∧ p.matches t = false) ↔
      ∃ r ∈ WPat.subtract q p, r.matches t = true
  | q, .any => by simp [WPat.subtract, WPat.matches]
  | .any, .leaf => by cases t <;> simp [WPat.subtract, WPat.matches]
  | .any, .pair p1 p2 => by
      cases t with
      | leaf => simp [WPat.subtract, WPat.matches]
      | pair t1 t2 =>
          simp only [WPat.subtract, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
            WPat.matches, true_and, Bool.and_eq_false_iff]
          have h1 := WPat.matches_subtract t1 .any p1
          have h2 := WPat.matches_subtract t2 .any p2
          simp only [WPat.matches, true_and] at h1 h2
          constructor
          · rintro (hp1 | hp2)
            · obtain ⟨r1, hr1, hm1⟩ := h1.mp hp1
              exact ⟨.pair r1 .any, Or.inr (Or.inl ⟨r1, hr1, rfl⟩), by simp [WPat.matches, hm1]⟩
            · by_cases h1t : p1.matches t1 = true
              · obtain ⟨r2, hr2, hm2⟩ := h2.mp hp2
                exact ⟨.pair p1 r2, Or.inr (Or.inr ⟨r2, hr2, rfl⟩), by simp [WPat.matches, h1t, hm2]⟩
              · have hp1 : p1.matches t1 = false := by cases h : p1.matches t1 <;> simp_all
                obtain ⟨r1, hr1, hm1⟩ := h1.mp hp1
                exact ⟨.pair r1 .any, Or.inr (Or.inl ⟨r1, hr1, rfl⟩), by simp [WPat.matches, hm1]⟩
          · rintro ⟨r, rfl | ⟨r1, hr1, rfl⟩ | ⟨r2, hr2, rfl⟩, hmr⟩
            · simp [WPat.matches] at hmr
            · simp only [WPat.matches, Bool.and_true] at hmr
              exact Or.inl (h1.mpr ⟨r1, hr1, hmr⟩)
            · simp only [WPat.matches, Bool.and_eq_true] at hmr
              exact Or.inr (h2.mpr ⟨r2, hr2, hmr.2⟩)
  | .leaf, .leaf => by cases t <;> simp [WPat.subtract, WPat.matches]
  | .leaf, .pair _ _ => by cases t <;> simp [WPat.subtract, WPat.matches]
  | .pair q1 q2, .leaf => by cases t <;> simp [WPat.subtract, WPat.matches]
  | .pair q1 q2, .pair p1 p2 => by
      cases t with
      | leaf =>
          simp only [WPat.matches, Bool.false_eq_true, false_and, false_iff, not_exists, not_and]
          intro r hr
          simp only [WPat.subtract, List.mem_append, List.mem_map] at hr
          rcases hr with ⟨r1, _, rfl⟩ | hr2
          · simp [WPat.matches]
          · cases hi : WPat.inter q1 p1 with
            | none => simp [hi] at hr2
            | some m1 =>
                simp only [hi, List.mem_map] at hr2
                obtain ⟨r2, _, rfl⟩ := hr2
                simp [WPat.matches]
      | pair t1 t2 =>
          simp only [WPat.subtract, List.mem_append, List.mem_map, WPat.matches, Bool.and_eq_true,
            Bool.and_eq_false_iff]
          have h1 := WPat.matches_subtract t1 q1 p1
          have h2 := WPat.matches_subtract t2 q2 p2
          have hi := WPat.matches_inter t1 q1 p1
          constructor
          · rintro ⟨⟨hq1, hq2⟩, hp1 | hp2⟩
            · obtain ⟨r1, hr1, hm1⟩ := h1.mp ⟨hq1, hp1⟩
              exact ⟨.pair r1 q2, Or.inl ⟨r1, hr1, rfl⟩, by simp [WPat.matches, hm1, hq2]⟩
            · by_cases hp1t : p1.matches t1 = true
              · obtain ⟨m1, hm1eq, hm1⟩ := hi.mp ⟨hq1, hp1t⟩
                obtain ⟨r2, hr2, hm2⟩ := h2.mp ⟨hq2, hp2⟩
                refine ⟨.pair m1 r2, Or.inr ?_, by simp [WPat.matches, hm1, hm2]⟩
                simp only [hm1eq, List.mem_map]
                exact ⟨r2, hr2, rfl⟩
              · have hp1f : p1.matches t1 = false := by cases h : p1.matches t1 <;> simp_all
                obtain ⟨r1, hr1, hm1⟩ := h1.mp ⟨hq1, hp1f⟩
                exact ⟨.pair r1 q2, Or.inl ⟨r1, hr1, rfl⟩, by simp [WPat.matches, hm1, hq2]⟩
          · rintro ⟨r, ⟨r1, hr1, rfl⟩ | hr2, hmr⟩
            · simp only [WPat.matches, Bool.and_eq_true] at hmr
              have ⟨hq1, hp1⟩ := h1.mpr ⟨r1, hr1, hmr.1⟩
              exact ⟨⟨hq1, hmr.2⟩, Or.inl hp1⟩
            · cases hm1eq : WPat.inter q1 p1 with
              | none => simp [hm1eq] at hr2
              | some m1 =>
                  simp only [hm1eq, List.mem_map] at hr2
                  obtain ⟨r2, hr2, rfl⟩ := hr2
                  simp only [WPat.matches, Bool.and_eq_true] at hmr
                  have ⟨hq1, _⟩ := hi.mpr ⟨m1, hm1eq, hmr.1⟩
                  have ⟨hq2, hp2⟩ := h2.mpr ⟨r2, hr2, hmr.2⟩
                  exact ⟨⟨hq1, hq2⟩, Or.inr hp2⟩

/-- Finite complement of a list of wildcard patterns: matches `t` iff NONE of `ps` matches `t`. -/
def complementW (ps : List WPat) : List WPat :=
  ps.foldl (fun acc p => acc.flatMap fun q => WPat.subtract q p) [.any]

theorem matches_complementW_iff (ps : List WPat) (t : BTree) :
    (∀ p ∈ ps, p.matches t = false) ↔ ∃ r ∈ complementW ps, r.matches t = true := by
  suffices h : ∀ (acc : List WPat) (qs : List WPat),
      ((∃ q ∈ acc, q.matches t = true) ∧ ∀ p ∈ qs, p.matches t = false) ↔
        ∃ r ∈ qs.foldl (fun a p => a.flatMap fun q => WPat.subtract q p) acc, r.matches t = true by
    simpa [complementW, WPat.matches] using h [.any] ps
  intro acc qs
  induction qs generalizing acc with
  | nil => simp
  | cons p qs ih =>
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [← ih]
      constructor
      · rintro ⟨⟨q, hq, hmq⟩, hmp, hrest⟩
        obtain ⟨r, hr, hmr⟩ := (WPat.matches_subtract t q p).mp ⟨hmq, hmp⟩
        exact ⟨⟨r, List.mem_flatMap.mpr ⟨q, hq, hr⟩, hmr⟩, hrest⟩
      · rintro ⟨⟨r, hr, hmr⟩, hrest⟩
        obtain ⟨q, hq, hrq⟩ := List.mem_flatMap.mp hr
        obtain ⟨hmq, hmp⟩ := (WPat.matches_subtract t q p).mpr ⟨r, hrq, hmr⟩
        exact ⟨⟨q, hq, hmq⟩, hmp, hrest⟩

/-- Convert a `WPat` into a fresh-variable linear `BPat` starting at variable `nextVar`. -/
def WPat.toBPat : WPat → ℕ → BPat × ℕ
  | .any, k => (.var k, k + 1)
  | .leaf, k => (.leaf, k)
  | .pair p1 p2, k =>
      let (b1, k1) := p1.toBPat k
      let (b2, k2) := p2.toBPat k1
      (.pair b1 b2, k2)

theorem WPat.toBPat_snd_le : ∀ (w : WPat) (k : ℕ), k ≤ (w.toBPat k).2
  | .any, k => by simp [WPat.toBPat]
  | .leaf, k => le_rfl
  | .pair p1 p2, k => by
      simp only [WPat.toBPat]
      exact (toBPat_snd_le p1 k).trans (toBPat_snd_le p2 _)

theorem WPat.toBPat_vars_range : ∀ (w : WPat) (k x : ℕ),
    (w.toBPat k).1.occurs x = true → k ≤ x ∧ x < (w.toBPat k).2
  | .any, k, x, hx => by
      simp only [WPat.toBPat, BPat.occurs, beq_iff_eq] at hx
      subst hx; exact ⟨le_rfl, Nat.lt_succ_self _⟩
  | .leaf, _, _, hx => by simp [WPat.toBPat, BPat.occurs] at hx
  | .pair p1 p2, k, x, hx => by
      simp only [WPat.toBPat, BPat.occurs, Bool.or_eq_true] at hx
      rcases hx with h1 | h2
      · have ⟨a, b⟩ := toBPat_vars_range p1 k x h1
        exact ⟨a, lt_of_lt_of_le b (toBPat_snd_le p2 _)⟩
      · have ⟨a, b⟩ := toBPat_vars_range p2 _ x h2
        exact ⟨(toBPat_snd_le p1 k).trans a, b⟩

theorem WPat.matches_iff_subst (w : WPat) (k : ℕ) (t : BTree) :
    w.matches t = true ↔ ∃ θ : ℕ → BTree, (w.toBPat k).1.subst θ = t := by
  induction w generalizing k t with
  | any =>
      simp only [WPat.matches, WPat.toBPat, BPat.subst, true_iff]
      exact ⟨fun _ => t, rfl⟩
  | leaf =>
      cases t <;> simp [WPat.matches, WPat.toBPat, BPat.subst]
  | pair p1 p2 ih1 ih2 =>
      cases t with
      | leaf => simp [WPat.matches, WPat.toBPat, BPat.subst]
      | pair t1 t2 =>
          simp only [WPat.matches, Bool.and_eq_true, WPat.toBPat, BPat.subst, BTree.pair.injEq]
          constructor
          · rintro ⟨h1, h2⟩
            obtain ⟨θ1, hθ1⟩ := (ih1 k t1).mp h1
            obtain ⟨θ2, hθ2⟩ := (ih2 (p1.toBPat k).2 t2).mp h2
            let θ : ℕ → BTree := fun x => if x < (p1.toBPat k).2 then θ1 x else θ2 x
            refine ⟨θ, ?_, ?_⟩
            · rw [BPat.subst_congr θ θ1 _ (fun x hx => by
                have := (WPat.toBPat_vars_range p1 k x hx).2
                simp [θ, this])]
              exact hθ1
            · rw [BPat.subst_congr θ θ2 _ (fun x hx => by
                have := (WPat.toBPat_vars_range p2 _ x hx).1
                have hnot : ¬ x < (p1.toBPat k).2 := by omega
                simp [θ, hnot])]
              exact hθ2
          · rintro ⟨θ, h1, h2⟩
            exact ⟨(ih1 k t1).mpr ⟨θ, h1⟩, (ih2 (p1.toBPat k).2 t2).mpr ⟨θ, h2⟩⟩

/-! ==========================================================================
    SECTION 2: `Turing.ToPartrec` ENCODING IN `BTree` (18 DETERMINISTIC RULES)
    ========================================================================== -/

def bNum : ℕ → BTree
  | 0 => .leaf
  | n + 1 => .pair .leaf (bNum n)

def bList : List ℕ → BTree
  | [] => .leaf
  | x :: xs => .pair (bNum x) (bList xs)

def t0 : BTree := .leaf
def t1 : BTree := .pair .leaf .leaf
def t2 : BTree := .pair .leaf (.pair .leaf .leaf)
def t3 : BTree := .pair (.pair .leaf .leaf) .leaf
def t4 : BTree := .pair (.pair .leaf .leaf) (.pair .leaf .leaf)

def bCode : Code → BTree
  | .zero' => .pair t0 t0
  | .succ => .pair t0 t1
  | .tail => .pair t0 t2
  | .cons f fs => .pair t1 (.pair (bCode f) (bCode fs))
  | .comp f g => .pair t2 (.pair (bCode f) (bCode g))
  | .case f g => .pair t3 (.pair (bCode f) (bCode g))
  | .fix f => .pair t4 (bCode f)

def bCont : Cont → BTree
  | .halt => t0
  | .cons₁ fs as k => .pair t1 (.pair (bCode fs) (.pair (bList as) (bCont k)))
  | .cons₂ ns k => .pair t2 (.pair (bList ns) (bCont k))
  | .comp f k => .pair t3 (.pair (bCode f) (bCont k))
  | .fix f k => .pair t4 (.pair (bCode f) (bCont k))

/-- Configurations without history: `N(c, k, v)` and `R(k, v)`. -/
def cN (c : Code) (k : Cont) (v : List ℕ) : BTree :=
  .pair t0 (.pair (bCode c) (.pair (bCont k) (bList v)))

def cR (k : Cont) (v : List ℕ) : BTree :=
  .pair t1 (.pair (bCont k) (bList v))

def cfgB : Cfg → BTree
  | .ret k v => cR k v
  | .halt v => cR .halt v

/-- Trace constructors inside `BTree`:
    `tr0(e) = pair(leaf, e)` and `tr(s, prev) = pair(pair(leaf, s), prev)`. -/
def tr0 (e : BTree) : BTree := .pair .leaf e
def tr (s prev : BTree) : BTree := .pair (.pair .leaf s) prev

-- Pattern helpers (variables: 0=f, 1=g/fs, 2=k, 3=v, 4=x, 5=y, 6=as/ns)
def pV (i : ℕ) : BPat := .var i
def pt0 : BPat := .leaf
def pt1 : BPat := .pair .leaf .leaf
def pt2 : BPat := .pair .leaf (.pair .leaf .leaf)
def pt3 : BPat := .pair (.pair .leaf .leaf) .leaf
def pt4 : BPat := .pair (.pair .leaf .leaf) (.pair .leaf .leaf)
def pSuc (a : BPat) : BPat := .pair .leaf a
def pCons (a b : BPat) : BPat := .pair a b
def pN (c k v : BPat) : BPat := .pair pt0 (.pair c (.pair k v))
def pR (k v : BPat) : BPat := .pair pt1 (.pair k v)
def pZero' : BPat := .pair pt0 pt0
def pSucc : BPat := .pair pt0 pt1
def pTail : BPat := .pair pt0 pt2
def pCCons (f fs : BPat) : BPat := .pair pt1 (.pair f fs)
def pCComp (f g : BPat) : BPat := .pair pt2 (.pair f g)
def pCCase (f g : BPat) : BPat := .pair pt3 (.pair f g)
def pCFix (f : BPat) : BPat := .pair pt4 f
def pKHalt : BPat := pt0
def pKCons1 (fs as k : BPat) : BPat := .pair pt1 (.pair fs (.pair as k))
def pKCons2 (ns k : BPat) : BPat := .pair pt2 (.pair ns k)
def pKComp (f k : BPat) : BPat := .pair pt3 (.pair f k)
def pKFix (f k : BPat) : BPat := .pair pt4 (.pair f k)

/-- The 18 linear left-hand patterns of `Turing.ToPartrec` (all pairwise disjoint!). -/
def mL : Fin 18 → BPat := ![
  pN pZero' (pV 2) (pV 3),
  pN pSucc (pV 2) .leaf,
  pN pSucc (pV 2) (pCons (pV 4) (pV 3)),
  pN pTail (pV 2) .leaf,
  pN pTail (pV 2) (pCons (pV 4) (pV 3)),
  pN (pCCons (pV 0) (pV 1)) (pV 2) (pV 3),
  pN (pCComp (pV 0) (pV 1)) (pV 2) (pV 3),
  pN (pCCase (pV 0) (pV 1)) (pV 2) .leaf,
  pN (pCCase (pV 0) (pV 1)) (pV 2) (pCons .leaf (pV 3)),
  pN (pCCase (pV 0) (pV 1)) (pV 2) (pCons (pSuc (pV 5)) (pV 3)),
  pN (pCFix (pV 0)) (pV 2) (pV 3),
  pR (pKCons1 (pV 1) (pV 6) (pV 2)) (pV 3),
  pR (pKCons2 .leaf (pV 2)) (pV 3),
  pR (pKCons2 (pCons (pV 4) (pV 6)) (pV 2)) (pV 3),
  pR (pKComp (pV 0) (pV 2)) (pV 3),
  pR (pKFix (pV 0) (pV 2)) .leaf,
  pR (pKFix (pV 0) (pV 2)) (pCons .leaf (pV 3)),
  pR (pKFix (pV 0) (pV 2)) (pCons (pSuc (pV 5)) (pV 3))]

/-- The 18 right-hand patterns of `Turing.ToPartrec`; every variable occurs in `mL ρ`. -/
def mR : Fin 18 → BPat := ![
  pR (pV 2) (pCons .leaf (pV 3)),
  pR (pV 2) (pCons (pSuc .leaf) .leaf),
  pR (pV 2) (pCons (pSuc (pV 4)) .leaf),
  pR (pV 2) .leaf,
  pR (pV 2) (pV 3),
  pN (pV 0) (pKCons1 (pV 1) (pV 3) (pV 2)) (pV 3),
  pN (pV 1) (pKComp (pV 0) (pV 2)) (pV 3),
  pN (pV 0) (pV 2) .leaf,
  pN (pV 0) (pV 2) (pV 3),
  pN (pV 1) (pV 2) (pCons (pV 5) (pV 3)),
  pN (pV 0) (pKFix (pV 0) (pV 2)) (pV 3),
  pN (pV 1) (pKCons2 (pV 3) (pV 2)) (pV 6),
  pR (pV 2) (pCons .leaf (pV 3)),
  pR (pV 2) (pCons (pV 4) (pV 3)),
  pN (pV 0) (pV 2) (pV 3),
  pR (pV 2) .leaf,
  pR (pV 2) (pV 3),
  pN (pV 0) (pKFix (pV 0) (pV 2)) (pV 3)]

/-- Pattern clash test on `BPat`. -/
def BPat.clash : BPat → BPat → Bool
  | .leaf, .pair _ _ => true
  | .pair _ _, .leaf => true
  | .pair a1 b1, .pair a2 b2 => a1.clash a2 || b1.clash b2
  | _, _ => false

theorem BPat.clash_sound : ∀ (p q : BPat) (θ θ' : ℕ → BTree),
    p.clash q = true → p.subst θ ≠ q.subst θ'
  | .leaf, .pair _ _, _, _, _ => by simp [BPat.subst]
  | .pair _ _, .leaf, _, _, _ => by simp [BPat.subst]
  | .pair a1 b1, .pair a2 b2, θ, θ', h => by
      simp only [BPat.clash, Bool.or_eq_true] at h
      intro heq
      simp only [BPat.subst, BTree.pair.injEq] at heq
      rcases h with ha | hb
      · exact BPat.clash_sound a1 a2 θ θ' ha heq.1
      · exact BPat.clash_sound b1 b2 θ θ' hb heq.2
  | .var _, _, _, _, h => by simp [BPat.clash] at h
  | .leaf, .var _, _, _, h => by simp [BPat.clash] at h
  | .leaf, .leaf, _, _, h => by simp [BPat.clash] at h
  | .pair _ _, .var _, _, _, h => by simp [BPat.clash] at h

/-- All variables occurring in `p` are `< M`. -/
def BPat.varsLt (M : ℕ) : BPat → Bool
  | .var n => decide (n < M)
  | .leaf => true
  | .pair a b => a.varsLt M && b.varsLt M

theorem BPat.occurs_lt {M : ℕ} : ∀ (p : BPat), p.varsLt M = true →
    ∀ x, p.occurs x = true → x < M
  | .var n, h, x, hx => by
      simp only [BPat.varsLt, decide_eq_true_eq] at h
      simp only [BPat.occurs, beq_iff_eq] at hx
      subst hx; exact h
  | .leaf, _, _, hx => by simp [BPat.occurs] at hx
  | .pair a b, h, x, hx => by
      simp only [BPat.varsLt, Bool.and_eq_true] at h
      simp only [BPat.occurs, Bool.or_eq_true] at hx
      rcases hx with ha | hb
      · exact BPat.occurs_lt a h.1 x ha
      · exact BPat.occurs_lt b h.2 x hb

/-- Every `mL ρ` is linear (no variable occurs twice). -/
def BPat.disjointVars (p q : BPat) (M : ℕ) : Bool :=
  (List.range M).all fun x => !(p.occurs x && q.occurs x)

def BPat.linear (M : ℕ) : BPat → Bool
  | .var _ => true
  | .leaf => true
  | .pair a b => a.linear M && b.linear M && a.disjointVars b M

theorem check_mL_clash : ∀ a b : Fin 18, a ≠ b → (mL a).clash (mL b) = true := by decide
theorem check_mL_vars : ∀ a : Fin 18, (mL a).varsLt 7 = true ∧ (mR a).varsLt 7 = true := by decide
theorem check_mL_linear : ∀ a : Fin 18, (mL a).linear 7 = true := by decide
theorem check_mR_sub_mL : ∀ a : Fin 18, ∀ x : Fin 7, (mR a).occurs x = true → (mL a).occurs x = true := by
  decide
theorem check_halt_clash : ∀ a : Fin 18, (mL a).clash (pR pKHalt (pV 3)) = true := by decide

theorem mR_occurs_imp_mL (a : Fin 18) (x : ℕ) (hx : (mR a).occurs x = true) :
    (mL a).occurs x = true := by
  have hlt := BPat.occurs_lt (mR a) (check_mL_vars a).2 x hx
  exact check_mR_sub_mL a ⟨x, hlt⟩ hx

/-- Linear patterns match `t` iff `WPat.ofBPat p` matches `t`! -/
theorem linear_matches_iff_subst {M : ℕ} : ∀ (p : BPat), p.varsLt M = true → p.linear M = true →
    ∀ t : BTree, (WPat.ofBPat p).matches t = true ↔ ∃ θ : ℕ → BTree, p.subst θ = t
  | .var n, _, _, t => by
      simp only [WPat.ofBPat, WPat.matches, BPat.subst, true_iff]
      exact ⟨fun _ => t, rfl⟩
  | .leaf, _, _, t => by
      cases t <;> simp [WPat.ofBPat, WPat.matches, BPat.subst]
  | .pair a b, hlt, hlin, t => by
      simp only [BPat.varsLt, Bool.and_eq_true] at hlt
      simp only [BPat.linear, Bool.and_eq_true, BPat.disjointVars, List.all_eq_true,
        List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff] at hlin
      cases t with
      | leaf => simp [WPat.ofBPat, WPat.matches, BPat.subst]
      | pair t1 t2 =>
          simp only [WPat.ofBPat, WPat.matches, Bool.and_eq_true, BPat.subst, BTree.pair.injEq]
          have iha := linear_matches_iff_subst a hlt.1 hlin.1.1 t1
          have ihb := linear_matches_iff_subst b hlt.2 hlin.1.2 t2
          constructor
          · rintro ⟨ha, hb⟩
            obtain ⟨θ1, hθ1⟩ := iha.mp ha
            obtain ⟨θ2, hθ2⟩ := ihb.mp hb
            let θ : ℕ → BTree := fun x => if a.occurs x then θ1 x else θ2 x
            refine ⟨θ, ?_, ?_⟩
            · rw [BPat.subst_congr θ θ1 a (fun x hx => by simp [θ, hx])]
              exact hθ1
            · rw [BPat.subst_congr θ θ2 b (fun x hx => by
                have hxm : x < M := BPat.occurs_lt b hlt.2 x hx
                have hdisj := hlin.2 x hxm
                rcases hdisj with hna | hnb
                · simp [θ, hna]
                · simp [hx] at hnb)]
              exact hθ2
          · rintro ⟨θ, h1, h2⟩
            exact ⟨iha.mpr ⟨θ, h1⟩, ihb.mpr ⟨θ, h2⟩⟩

/-- One deterministic machine step on `BTree`. -/
def MStep (s1 s2 : BTree) : Prop :=
  ∃ (ρ : Fin 18) (θ : ℕ → BTree), s1 = (mL ρ).subst θ ∧ s2 = (mR ρ).subst θ

abbrev MRun := ReflTransGen MStep

theorem mstep_det {s s1 s2 : BTree} (h1 : MStep s s1) (h2 : MStep s s2) : s1 = s2 := by
  obtain ⟨a, θ, rfl, rfl⟩ := h1
  obtain ⟨b, θ', heq, rfl⟩ := h2
  by_cases hab : a = b
  · subst hab
    exact BPat.subst_congr θ θ' (mR a) (fun x hx =>
      BPat.subst_eq_vars θ θ' (mL a) heq x (mR_occurs_imp_mL a x hx))
  · exact absurd heq (BPat.clash_sound _ _ θ θ' (check_mL_clash a b hab))

def sub7 (a0 a1 a2 a3 a4 a5 a6 : BTree) : ℕ → BTree
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | _ => a0

theorem no_succ_halt (w : List ℕ) (s : BTree) : ¬ MStep (cR .halt w) s := by
  rintro ⟨a, θ, heq, -⟩
  have h2 : cR .halt w = (pR pKHalt (pV 3)).subst (sub7 .leaf .leaf .leaf (bList w) .leaf .leaf .leaf) := by
    simp [cR, pR, pKHalt, pV, pt0, pt1, t0, t1, bCont, BPat.subst, sub7]
  exact BPat.clash_sound _ _ θ _ (check_halt_clash a) (heq.symm.trans h2)

theorem det_terminal {a b c : BTree}
    (hb : MRun a b) (htb : ∀ d, ¬ MStep b d)
    (hc : MRun a c) (htc : ∀ d, ¬ MStep c d) : b = c := by
  induction hb using ReflTransGen.head_induction_on with
  | refl =>
      rcases hc.cases_head with h | ⟨d, hd, -⟩
      · exact h
      · exact absurd hd (htb d)
  | @head x y hxy _ ih =>
      rcases hc.cases_head with h | ⟨d, hd, hdc⟩
      · subst h; exact absurd hxy (htc y)
      · obtain rfl := mstep_det hd hxy
        exact ih hdc

theorem cR_halt_ne : cR .halt [0] ≠ cR .halt [1] := by
  simp [cR, bList, bNum, bCont, t0, t1]

/-! ### Exact simulation of Mathlib's `Turing.ToPartrec` -/

macro "brule_inst" : tactic =>
  `(tactic| simp [mL, mR, pN, pR, pZero', pSucc, pTail, pCCons, pCComp, pCCase, pCFix,
      pKHalt, pKCons1, pKCons2, pKComp, pKFix, pCons, pSuc, pt0, pt1, pt2, pt3, pt4,
      pV, BPat.subst, sub7, cN, cR, bCode, bCont, bList, bNum, t0, t1, t2, t3, t4])

theorem mstep_of (ρ : Fin 18) (θ : ℕ → BTree) {s1 s2 : BTree}
    (h1 : (mL ρ).subst θ = s1) (h2 : (mR ρ).subst θ = s2) : MStep s1 s2 :=
  ⟨ρ, θ, h1.symm, h2.symm⟩

theorem mrun_step (ρ : Fin 18) (θ : ℕ → BTree) {s1 s2 s3 : BTree}
    (hrest : MRun s2 s3) (h1 : (mL ρ).subst θ = s1) (h2 : (mR ρ).subst θ = s2) : MRun s1 s3 :=
  (ReflTransGen.single (mstep_of ρ θ h1 h2)).trans hrest

theorem N_sim : ∀ (c : Code) (k : Cont) (v : List ℕ),
    MRun (cN c k v) (cfgB (stepNormal c k v))
  | .zero', k, v => ReflTransGen.single
      (mstep_of 0 (sub7 .leaf .leaf (bCont k) (bList v) .leaf .leaf .leaf)
        (by brule_inst) (by simp only [stepNormal, cfgB]; brule_inst))
  | .succ, k, [] => ReflTransGen.single
      (mstep_of 1 (sub7 .leaf .leaf (bCont k) .leaf .leaf .leaf .leaf)
        (by brule_inst) (by simp only [stepNormal, cfgB, List.headI]; brule_inst))
  | .succ, k, x :: v => ReflTransGen.single
      (mstep_of 2 (sub7 .leaf .leaf (bCont k) (bList v) (bNum x) .leaf .leaf)
        (by brule_inst) (by simp only [stepNormal, cfgB, List.headI]; brule_inst))
  | .tail, k, [] => ReflTransGen.single
      (mstep_of 3 (sub7 .leaf .leaf (bCont k) .leaf .leaf .leaf .leaf)
        (by brule_inst) (by simp only [stepNormal, cfgB, List.tail]; brule_inst))
  | .tail, k, x :: v => ReflTransGen.single
      (mstep_of 4 (sub7 .leaf .leaf (bCont k) (bList v) (bNum x) .leaf .leaf)
        (by brule_inst) (by simp only [stepNormal, cfgB, List.tail]; brule_inst))
  | .cons f fs, k, v =>
      mrun_step 5 (sub7 (bCode f) (bCode fs) (bCont k) (bList v) .leaf .leaf .leaf)
        (by simpa [stepNormal] using N_sim f (.cons₁ fs v k) v) (by brule_inst) (by brule_inst)
  | .comp f g, k, v =>
      mrun_step 6 (sub7 (bCode f) (bCode g) (bCont k) (bList v) .leaf .leaf .leaf)
        (by simpa [stepNormal] using N_sim g (.comp f k) v) (by brule_inst) (by brule_inst)
  | .case f g, k, [] =>
      mrun_step 7 (sub7 (bCode f) (bCode g) (bCont k) .leaf .leaf .leaf .leaf)
        (by simpa [stepNormal] using N_sim f k []) (by brule_inst) (by brule_inst)
  | .case f g, k, 0 :: v =>
      mrun_step 8 (sub7 (bCode f) (bCode g) (bCont k) (bList v) .leaf .leaf .leaf)
        (by simpa [stepNormal] using N_sim f k v) (by brule_inst) (by brule_inst)
  | .case f g, k, (y + 1) :: v =>
      mrun_step 9 (sub7 (bCode f) (bCode g) (bCont k) (bList v) .leaf (bNum y) .leaf)
        (by simpa [stepNormal] using N_sim g k (y :: v)) (by brule_inst) (by brule_inst)
  | .fix f, k, v =>
      mrun_step 10 (sub7 (bCode f) .leaf (bCont k) (bList v) .leaf .leaf .leaf)
        (by simpa [stepNormal] using N_sim f (.fix f k) v) (by brule_inst) (by brule_inst)

theorem R_sim : ∀ (k : Cont) (v : List ℕ),
    MRun (cR k v) (cfgB (stepRet k v))
  | .halt, v => by simp [stepRet, cfgB]; exact ReflTransGen.refl
  | .cons₁ fs as k, v =>
      mrun_step 11 (sub7 .leaf (bCode fs) (bCont k) (bList v) .leaf .leaf (bList as))
        (by simpa [stepRet] using N_sim fs (.cons₂ v k) as) (by brule_inst) (by brule_inst)
  | .cons₂ [] k, v =>
      mrun_step 12 (sub7 .leaf .leaf (bCont k) (bList v) .leaf .leaf .leaf)
        (by simpa [stepRet] using R_sim k (0 :: v)) (by brule_inst) (by brule_inst)
  | .cons₂ (x :: ns) k, v =>
      mrun_step 13 (sub7 .leaf .leaf (bCont k) (bList v) (bNum x) .leaf (bList ns))
        (by simpa [stepRet] using R_sim k (x :: v)) (by brule_inst) (by brule_inst)
  | .comp f k, v =>
      mrun_step 14 (sub7 (bCode f) .leaf (bCont k) (bList v) .leaf .leaf .leaf)
        (by simpa [stepRet] using N_sim f k v) (by brule_inst) (by brule_inst)
  | .fix f k, [] =>
      mrun_step 15 (sub7 (bCode f) .leaf (bCont k) .leaf .leaf .leaf .leaf)
        (by simpa [stepRet] using R_sim k []) (by brule_inst) (by brule_inst)
  | .fix f k, 0 :: v =>
      mrun_step 16 (sub7 (bCode f) .leaf (bCont k) (bList v) .leaf .leaf .leaf)
        (by simpa [stepRet] using R_sim k v) (by brule_inst) (by brule_inst)
  | .fix f k, (y + 1) :: v =>
      mrun_step 17 (sub7 (bCode f) .leaf (bCont k) (bList v) .leaf (bNum y) .leaf)
        (by simpa [stepRet] using N_sim f (.fix f k) v) (by brule_inst) (by brule_inst)

theorem run_sim {a b : Cfg} (h : Reaches step a b) : MRun (cfgB a) (cfgB b) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih =>
      rename_i b c _
      cases b with
      | halt w => simp [step] at hbc
      | ret k v =>
          simp only [step, Option.mem_def, Option.some.injEq] at hbc
          subst hbc
          exact ih.trans (R_sim k v)

theorem halt_sim (c : Code) (v w : List ℕ)
    (h : Cfg.halt w ∈ eval step (stepNormal c Cont.halt v)) :
    MRun (cN c .halt v) (cR .halt w) :=
  (N_sim c .halt v).trans (run_sim (mem_eval.mp h).1)

/-! ==========================================================================
    SECTION 3: GENUINE LPO ATOM ORDER & EQUALITY-FREE ORDERED RESOLUTION
    ========================================================================== -/

/-- The 4 predicates of our equality-free Horn clause set, ordered `eq < step < reach < sep`. -/
inductive EFAtom : Type where
  | eq : BTree → BTree → EFAtom
  | step : BTree → BTree → EFAtom
  | reach : BTree → BTree → EFAtom
  | sep : BTree → EFAtom
  deriving DecidableEq

/-- Signature embedding both `BTree` terms and `EFAtom` predicates into `GroundTerm efSig`
    so we directly reuse the library's genuine `lpoGroundGt`. -/
inductive EFFun : Type where
  | pair : EFFun
  | eqP : EFFun
  | stepP : EFFun
  | reachP : EFFun
  | sepP : EFFun
  deriving DecidableEq

abbrev EFFun.arity : EFFun → ℕ
  | .pair => 2
  | .eqP => 2
  | .stepP => 2
  | .reachP => 2
  | .sepP => 1

abbrev efSig : LPSignature.{0, 0, 0, 0} where
  constants := PUnit.{1}
  vars := PEmpty.{1}
  relationSymbols := PEmpty.{1}
  relationArity := fun x => x.elim
  functionSymbols := EFFun
  functionArity := EFFun.arity

def efPrec : SymId efSig → ℕ
  | .inl _ => 0
  | .inr .pair => 1
  | .inr .eqP => 2
  | .inr .stepP => 3
  | .inr .reachP => 4
  | .inr .sepP => 5

def efLPOSpec : LPOSpec efSig where
  prec := efPrec
  prec_inj := by
    intro a b h
    rcases a with ⟨⟩ | fa <;> rcases b with ⟨⟩ | fb
    · rfl
    · cases fb <;> simp [efPrec] at h
    · cases fa <;> simp [efPrec] at h
    · cases fa <;> cases fb <;> simp [efPrec] at h <;> rfl

def embTree : BTree → GroundTerm efSig
  | .leaf => .const ()
  | .pair a b => .app .pair ![embTree a, embTree b]

def embAtom : EFAtom → GroundTerm efSig
  | .eq a b => .app .eqP ![embTree a, embTree b]
  | .step a b => .app .stepP ![embTree a, embTree b]
  | .reach e t => .app .reachP ![embTree e, embTree t]
  | .sep e => .app .sepP ![embTree e]

theorem embTree_inj : Function.Injective embTree := by
  intro a b
  induction a generalizing b with
  | leaf => cases b <;> simp [embTree]
  | pair a1 a2 ih1 ih2 =>
      cases b with
      | leaf => simp [embTree]
      | pair b1 b2 =>
          intro h
          dsimp [embTree] at h
          injection h with _ hargs
          exact congrArg₂ BTree.pair (ih1 (congrFun hargs 0)) (ih2 (congrFun hargs 1))

theorem embAtom_inj : Function.Injective embAtom := by
  intro a b h
  cases a <;> cases b <;> dsimp [embAtom] at h <;> try cases h
  · injection h with _ hargs
    exact congrArg₂ EFAtom.eq (embTree_inj (congrFun hargs 0)) (embTree_inj (congrFun hargs 1))
  · injection h with _ hargs
    exact congrArg₂ EFAtom.step (embTree_inj (congrFun hargs 0)) (embTree_inj (congrFun hargs 1))
  · injection h with _ hargs
    exact congrArg₂ EFAtom.reach (embTree_inj (congrFun hargs 0)) (embTree_inj (congrFun hargs 1))
  · injection h with _ hargs
    exact congrArg EFAtom.sep (embTree_inj (congrFun hargs 0))

theorem embTree_uses_lt (t : BTree) (sym : SymId efSig) (h : groundUsesSym sym (embTree t)) :
    efPrec sym ≤ 1 := by
  induction t with
  | leaf =>
      simp only [embTree, groundUsesSym] at h; subst h; simp [efPrec]
  | pair a b iha ihb =>
      simp only [embTree, groundUsesSym] at h
      rcases h with rfl | ⟨i, hi⟩
      · simp [efPrec]
      · fin_cases i
        · exact iha hi
        · exact ihb hi

theorem lpo_tree_pair_left (a b : BTree) :
    lpoGroundGt efLPOSpec (embTree (.pair a b)) (embTree a) :=
  lpoGroundGt_subterm efLPOSpec .pair ![embTree a, embTree b] 0

theorem lpo_tree_pair_right (a b : BTree) :
    lpoGroundGt efLPOSpec (embTree (.pair a b)) (embTree b) :=
  lpoGroundGt_subterm efLPOSpec .pair ![embTree a, embTree b] 1

theorem lpo_dominates_tree {f : EFFun} (hf : 1 < efPrec (.inr f))
    (ss : Fin f.arity → GroundTerm efSig) (t : BTree) :
    lpoGroundGt efLPOSpec (.app f ss) (embTree t) :=
  lpoGroundGt_of_prec_dominates efLPOSpec f ss (embTree t) fun sym hsym =>
    Nat.lt_of_le_of_lt (embTree_uses_lt t sym hsym) hf

theorem lpo_eq_pair_left (a1 a2 b1 b2 : BTree) :
    lpoGroundGt efLPOSpec (embAtom (.eq (.pair a1 a2) (.pair b1 b2))) (embAtom (.eq a1 b1)) := by
  unfold embAtom lpoGroundGt
  right; right
  refine ⟨rfl, ⟨0, fun k hk => absurd hk (Fin.not_lt_zero k), lpo_tree_pair_left a1 a2⟩, fun j => ?_⟩
  fin_cases j
  · exact lpo_dominates_tree (by decide) _ a1
  · exact lpo_dominates_tree (by decide) _ b1

theorem lpo_eq_pair_right (a1 a2 b1 b2 : BTree) :
    lpoGroundGt efLPOSpec (embAtom (.eq (.pair a1 a2) (.pair b1 b2))) (embAtom (.eq a2 b2)) := by
  unfold embAtom lpoGroundGt
  right; right
  refine ⟨rfl, ⟨0, fun k hk => absurd hk (Fin.not_lt_zero k), lpo_tree_pair_right a1 a2⟩, fun j => ?_⟩
  fin_cases j
  · exact lpo_dominates_tree (by decide) _ a2
  · exact lpo_dominates_tree (by decide) _ b2

theorem lpo_step_gt_eq (s1 s2 u v : BTree) :
    lpoGroundGt efLPOSpec (embAtom (.step s1 s2)) (embAtom (.eq u v)) := by
  unfold embAtom lpoGroundGt
  right; left
  refine ⟨by decide, fun j => ?_⟩
  fin_cases j
  · exact lpo_dominates_tree (by decide) _ u
  · exact lpo_dominates_tree (by decide) _ v

theorem lpo_reach_gt_eq (e t u v : BTree) :
    lpoGroundGt efLPOSpec (embAtom (.reach e t)) (embAtom (.eq u v)) := by
  unfold embAtom lpoGroundGt
  right; left
  refine ⟨by decide, fun j => ?_⟩
  fin_cases j
  · exact lpo_dominates_tree (by decide) _ u
  · exact lpo_dominates_tree (by decide) _ v

theorem lpo_reach_gt_step (e t s1 s2 : BTree) :
    lpoGroundGt efLPOSpec (embAtom (.reach e t)) (embAtom (.step s1 s2)) := by
  unfold embAtom lpoGroundGt
  right; left
  refine ⟨by decide, fun j => ?_⟩
  fin_cases j
  · exact lpo_dominates_tree (by decide) _ s1
  · exact lpo_dominates_tree (by decide) _ s2

theorem lpo_reach_tr_gt_prev (e s prev : BTree) :
    lpoGroundGt efLPOSpec (embAtom (.reach e (tr s prev))) (embAtom (.reach e prev)) := by
  unfold embAtom lpoGroundGt
  right; right
  refine ⟨rfl, ⟨1, fun k hk => ?_, lpo_tree_pair_right (.pair .leaf s) prev⟩, fun j => ?_⟩
  · fin_cases k
    · rfl
    · exact absurd hk (lt_irrefl _)
  · fin_cases j
    · exact lpo_dominates_tree (by decide) _ e
    · exact lpo_dominates_tree (by decide) _ prev

theorem lpo_sep_gt_nonSep (e : BTree) : ∀ a : EFAtom, (∀ x, a ≠ .sep x) →
    lpoGroundGt efLPOSpec (embAtom (.sep e)) (embAtom a)
  | .eq u v, _ => by
      unfold embAtom lpoGroundGt; right; left
      refine ⟨by decide, fun j => ?_⟩
      fin_cases j <;> exact lpo_dominates_tree (by decide) _ _
  | .step u v, _ => by
      unfold embAtom lpoGroundGt; right; left
      refine ⟨by decide, fun j => ?_⟩
      fin_cases j <;> exact lpo_dominates_tree (by decide) _ _
  | .reach u v, _ => by
      unfold embAtom lpoGroundGt; right; left
      refine ⟨by decide, fun j => ?_⟩
      fin_cases j <;> exact lpo_dominates_tree (by decide) _ _
  | .sep x, h => absurd rfl (h x)

/-- Ground literal: atom + polarity (`true` = positive, `false` = negative). -/
structure EFLit : Type where
  atom : EFAtom
  pos : Bool
  deriving DecidableEq

abbrev EFClause := Multiset EFLit

noncomputable instance : LinearOrder (GroundTerm efSig) := lpoLinearOrder efLPOSpec

/-- Standard Bachmair–Ganzinger literal comparison: atom order first, then negative > positive. -/
noncomputable def EFLit.key (L : EFLit) : Lex (GroundTerm efSig × Bool) :=
  toLex (embAtom L.atom, !L.pos)

noncomputable instance : Preorder EFLit := Preorder.lift EFLit.key

theorem lit_lt_of_atom_gt {L M : EFLit}
    (h : lpoGroundGt efLPOSpec (embAtom M.atom) (embAtom L.atom)) : L < M :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

/-- Dershowitz–Manna multiset clause order. -/
def EFClauseLt (C D : EFClause) : Prop := Multiset.IsDershowitzMannaLT C D

theorem efClauseLt_of_lt {C D : EFClause} {M : EFLit} (hM : M ∈ D) (h : ∀ L ∈ C, L < M) :
    EFClauseLt C D := by
  refine ⟨0, C, D, ?_, by simp, by simp, fun y hy => ⟨M, hM, h y hy⟩⟩
  intro h0; rw [h0] at hM; simp at hM

/-- A first-order structure for the equality-free signature `{leaf, pair; Eq, Step, Reach, Sep}`. -/
structure EFInterp where
  D : Type
  leafI : D
  pairI : D → D → D
  eqI : D → D → Prop
  stepI : D → D → Prop
  reachI : D → D → Prop
  sepI : D → Prop

def EFInterp.eval (I : EFInterp) : BTree → I.D
  | .leaf => I.leafI
  | .pair a b => I.pairI (I.eval a) (I.eval b)

def EFInterp.holdsAtom (I : EFInterp) : EFAtom → Prop
  | .eq a b => I.eqI (I.eval a) (I.eval b)
  | .step a b => I.stepI (I.eval a) (I.eval b)
  | .reach e t => I.reachI (I.eval e) (I.eval t)
  | .sep e => I.sepI (I.eval e)

def EFInterp.holdsLit (I : EFInterp) (L : EFLit) : Prop :=
  if L.pos then I.holdsAtom L.atom else ¬ I.holdsAtom L.atom

def EFInterp.holds (I : EFInterp) (C : EFClause) : Prop :=
  ∃ L ∈ C, I.holdsLit L

def EFEntails (Γ : Set EFClause) (E : EFClause) : Prop :=
  ∀ I : EFInterp, (∀ F ∈ Γ, I.holds F) → I.holds E

def EFIsMaxIn (L : EFLit) (C : EFClause) : Prop := L ∈ C ∧ ∀ K ∈ C, ¬ L < K

/-- **Pure equality-free ground ordered resolution + positive factoring** (no equality, no selection!). -/
inductive OrdResInf : EFClause → EFClause → EFClause → Prop where
  | res (C D : EFClause) (A : EFAtom) :
      EFIsMaxIn ⟨A, true⟩ C → EFIsMaxIn ⟨A, false⟩ D →
      OrdResInf C D (C.erase ⟨A, true⟩ + D.erase ⟨A, false⟩)
  | fact (C : EFClause) (A : EFAtom) :
      2 ≤ C.count ⟨A, true⟩ → EFIsMaxIn ⟨A, true⟩ C →
      OrdResInf C C (C.erase ⟨A, true⟩)

/-- Standard Bachmair–Ganzinger ground redundancy (below main premise `D`). -/
def EFRedundant (G : Set EFClause) (D E : EFClause) : Prop :=
  EFEntails {F | F ∈ G ∧ EFClauseLt F D} E

/-- Standard Bachmair–Ganzinger ground ordered-resolution saturation. -/
def OrdResBGSaturated (G : Set EFClause) : Prop :=
  ∀ C D E, C ∈ G → D ∈ G → OrdResInf C D E → EFRedundant G D E

theorem taut_redundant {G : Set EFClause} {D E : EFClause} (A : EFAtom)
    (hp : ⟨A, true⟩ ∈ E) (hn : ⟨A, false⟩ ∈ E) : EFRedundant G D E := by
  intro I _
  by_cases h : I.holdsAtom A
  · exact ⟨⟨A, true⟩, hp, by simpa [EFInterp.holdsLit] using h⟩
  · exact ⟨⟨A, false⟩, hn, by simpa [EFInterp.holdsLit] using h⟩

/-! ==========================================================================
    SECTION 4: THE FINITE EQUALITY-FREE HORN CLAUSE SET `N_ef`
    ========================================================================== -/

inductive EFOAtom : Type where
  | eq : BPat → BPat → EFOAtom
  | step : BPat → BPat → EFOAtom
  | reach : BPat → BPat → EFOAtom
  | sep : BPat → EFOAtom
  deriving DecidableEq

structure EFOLit : Type where
  atom : EFOAtom
  pos : Bool
  deriving DecidableEq

abbrev EFOClause := List EFOLit

def EFOAtom.subst (θ : ℕ → BTree) : EFOAtom → EFAtom
  | .eq a b => .eq (a.subst θ) (b.subst θ)
  | .step a b => .step (a.subst θ) (b.subst θ)
  | .reach e t => .reach (e.subst θ) (t.subst θ)
  | .sep e => .sep (e.subst θ)

def EFOLit.subst (θ : ℕ → BTree) (L : EFOLit) : EFLit := ⟨L.atom.subst θ, L.pos⟩

def EFOClause.subst (θ : ℕ → BTree) (C : EFOClause) : EFClause :=
  (C.map (EFOLit.subst θ) : List EFLit)

/-- An open clause is **Horn** if it has at most one positive literal. -/
def EFOClause.isHorn (C : EFOClause) : Bool :=
  (C.filter fun L => L.pos).length ≤ 1

/-- Open interpretation of terms, atoms, literals, clauses (universal over arbitrary `I.D`). -/
def EFInterp.evalO (I : EFInterp) (ρ : ℕ → I.D) : BPat → I.D
  | .var n => ρ n
  | .leaf => I.leafI
  | .pair a b => I.pairI (I.evalO ρ a) (I.evalO ρ b)

def EFInterp.holdsOAtom (I : EFInterp) (ρ : ℕ → I.D) : EFOAtom → Prop
  | .eq a b => I.eqI (I.evalO ρ a) (I.evalO ρ b)
  | .step a b => I.stepI (I.evalO ρ a) (I.evalO ρ b)
  | .reach e t => I.reachI (I.evalO ρ e) (I.evalO ρ t)
  | .sep e => I.sepI (I.evalO ρ e)

def EFInterp.holdsOLit (I : EFInterp) (ρ : ℕ → I.D) (L : EFOLit) : Prop :=
  if L.pos then I.holdsOAtom ρ L.atom else ¬ I.holdsOAtom ρ L.atom

def EFInterp.modelsO (I : EFInterp) (C : EFOClause) : Prop :=
  ∀ ρ : ℕ → I.D, ∃ L ∈ C, I.holdsOLit ρ L

theorem EFInterp.eval_subst (I : EFInterp) (θ : ℕ → BTree) : ∀ p : BPat,
    I.eval (p.subst θ) = I.evalO (fun n => I.eval (θ n)) p
  | .var _ => rfl
  | .leaf => rfl
  | .pair a b => by simp [BPat.subst, EFInterp.eval, EFInterp.evalO, EFInterp.eval_subst I θ]

theorem EFInterp.holds_subst (I : EFInterp) {C : EFOClause} (h : I.modelsO C) (θ : ℕ → BTree) :
    I.holds (C.subst θ) := by
  obtain ⟨L, hL, hLh⟩ := h (fun n => I.eval (θ n))
  refine ⟨L.subst θ, by simpa [EFOClause.subst] using List.mem_map_of_mem hL, ?_⟩
  cases L with | mk a pos =>
  cases a <;> simp [EFOLit.subst, EFOAtom.subst, EFInterp.holdsLit, EFInterp.holdsOLit,
    EFInterp.holdsAtom, EFInterp.holdsOAtom, EFInterp.eval_subst] at hLh ⊢ <;> exact hLh

theorem EFInterp.modelsO_of_ground (I : EFInterp) (hgen : ∀ d : I.D, ∃ t : BTree, I.eval t = d)
    {C : EFOClause} (h : ∀ θ, I.holds (C.subst θ)) : I.modelsO C := by
  intro ρ
  choose θ hθ using fun n => hgen (ρ n)
  obtain ⟨L, hL, hLh⟩ := h θ
  simp only [EFOClause.subst, Multiset.mem_coe, List.mem_map] at hL
  obtain ⟨L₀, hL₀, rfl⟩ := hL
  refine ⟨L₀, hL₀, ?_⟩
  have hρ : (fun n => I.eval (θ n)) = ρ := funext hθ
  cases L₀ with | mk a pos =>
  cases a <;> simp [EFOLit.subst, EFOAtom.subst, EFInterp.holdsLit, EFInterp.holdsOLit,
    EFInterp.holdsAtom, EFInterp.holdsOAtom, EFInterp.eval_subst, hρ] at hLh ⊢ <;> exact hLh

/-- Embed a ground `BTree` as a ground `BPat`. -/
def BPat.ofTree : BTree → BPat
  | .leaf => .leaf
  | .pair a b => .pair (ofTree a) (ofTree b)

theorem BPat.ofTree_subst (θ : ℕ → BTree) : ∀ t : BTree, (BPat.ofTree t).subst θ = t
  | .leaf => rfl
  | .pair a b => by simp [BPat.ofTree, BPat.subst, BPat.ofTree_subst]

/-! ### Explicit finite list of Horn clauses `N_ef_list c` parameterized by code `c : Code` -/

/-- The 6 Horn clauses defining relational `Eq` on `{leaf, pair}`. -/
def eqClauses : List EFOClause :=
  [ [⟨.eq .leaf .leaf, true⟩],
    [⟨.eq .leaf (.pair (pV 0) (pV 1)), false⟩],
    [⟨.eq (.pair (pV 0) (pV 1)) .leaf, false⟩],
    [⟨.eq (pV 0) (pV 2), false⟩, ⟨.eq (pV 1) (pV 3), false⟩,
      ⟨.eq (.pair (pV 0) (pV 1)) (.pair (pV 2) (pV 3)), true⟩],
    [⟨.eq (pV 0) (pV 2), true⟩, ⟨.eq (.pair (pV 0) (pV 1)) (.pair (pV 2) (pV 3)), false⟩],
    [⟨.eq (pV 1) (pV 3), true⟩, ⟨.eq (.pair (pV 0) (pV 1)) (.pair (pV 2) (pV 3)), false⟩] ]

/-- Complement wildcard patterns of the 18 machine LHSs `mL 0..17`. -/
def stepCompWPats : List WPat :=
  complementW ((List.finRange 18).map fun ρ => WPat.ofBPat (mL ρ))

/-- The finite list of Horn clauses defining `Step` (36 step biconditionals + complement negs). -/
def stepClauses : List EFOClause :=
  (List.finRange 18).flatMap (fun ρ =>
    [ [⟨.eq (pV 7) (mR ρ), false⟩, ⟨.step (mL ρ) (pV 7), true⟩],
      [⟨.eq (pV 7) (mR ρ), true⟩,  ⟨.step (mL ρ) (pV 7), false⟩] ]) ++
  stepCompWPats.map fun w => [⟨.step (w.toBPat 0).1 (pV (w.toBPat 0).2), false⟩]

/-- Wildcard patterns of the 3 valid trace shapes:
    `tr0(e') = pair(leaf, _)`,
    `tr(s2, tr0(e')) = pair(pair(leaf, _), pair(leaf, _))`,
    `tr(s2, tr(s1, prev)) = pair(pair(leaf, _), pair(pair(leaf, _), _))`. -/
def reachValidWPats : List WPat :=
  [ .pair .leaf .any,
    .pair (.pair .leaf .any) (.pair .leaf .any),
    .pair (.pair .leaf .any) (.pair (.pair .leaf .any) .any) ]

def reachCompWPats : List WPat := complementW reachValidWPats

/-- Initial configuration pattern `cN c .halt [e']` with variable `e' = pV 1`. -/
def initPat (c : Code) (e' : BPat) : BPat :=
  pN (BPat.ofTree (bCode c)) pKHalt (pCons e' .leaf)

/-- The finite list of Horn clauses defining `Reach` for fixed code `c`. -/
def reachClauses (c : Code) : List EFOClause :=
  [ -- Base: tr0(e') = pair(leaf, e')
    [⟨.eq (pV 0) (pV 1), false⟩, ⟨.reach (pV 0) (.pair .leaf (pV 1)), true⟩],
    [⟨.eq (pV 0) (pV 1), true⟩,  ⟨.reach (pV 0) (.pair .leaf (pV 1)), false⟩],
    -- Step 1 from tr0(e'): pair(pair(leaf, s2), pair(leaf, e'))
    [⟨.step (initPat c (pV 1)) (pV 2), false⟩, ⟨.reach (pV 0) (.pair .leaf (pV 1)), false⟩,
      ⟨.reach (pV 0) (.pair (.pair .leaf (pV 2)) (.pair .leaf (pV 1))), true⟩],
    [⟨.step (initPat c (pV 1)) (pV 2), true⟩,
      ⟨.reach (pV 0) (.pair (.pair .leaf (pV 2)) (.pair .leaf (pV 1))), false⟩],
    [⟨.step (initPat c (pV 1)) (pV 2), false⟩, ⟨.reach (pV 0) (.pair .leaf (pV 1)), true⟩,
      ⟨.reach (pV 0) (.pair (.pair .leaf (pV 2)) (.pair .leaf (pV 1))), false⟩],
    -- Step n+1 from tr(s1, prev): pair(pair(leaf, s2), pair(pair(leaf, s1), prev))
    [⟨.step (pV 1) (pV 2), false⟩, ⟨.reach (pV 0) (.pair (.pair .leaf (pV 1)) (pV 3)), false⟩,
      ⟨.reach (pV 0) (.pair (.pair .leaf (pV 2)) (.pair (.pair .leaf (pV 1)) (pV 3))), true⟩],
    [⟨.step (pV 1) (pV 2), true⟩,
      ⟨.reach (pV 0) (.pair (.pair .leaf (pV 2)) (.pair (.pair .leaf (pV 1)) (pV 3))), false⟩],
    [⟨.step (pV 1) (pV 2), false⟩, ⟨.reach (pV 0) (.pair (.pair .leaf (pV 1)) (pV 3)), true⟩,
      ⟨.reach (pV 0) (.pair (.pair .leaf (pV 2)) (.pair (.pair .leaf (pV 1)) (pV 3))), false⟩]
  ] ++
  reachCompWPats.map fun w => [⟨.reach (pV (w.toBPat 0).2) (w.toBPat 0).1, false⟩]

/-- Separation clauses `C1` and `C2` (`Sep` top precedence; both are Horn!). -/
def sepClauses : List EFOClause :=
  [ [⟨.reach (pV 0) (.pair (.pair .leaf (BPat.ofTree (cR .halt [0]))) (pV 1)), false⟩,
      ⟨.sep (pV 0), true⟩],
    [⟨.reach (pV 0) (.pair (.pair .leaf (BPat.ofTree (cR .halt [1]))) (pV 1)), false⟩,
      ⟨.sep (pV 0), false⟩] ]

/-- The complete finite equality-free Horn clause list for code `c`. -/
def efCompList (c : Code) : List EFOClause := eqClauses ++ stepClauses ++ reachClauses c
def efClauseList (c : Code) : List EFOClause := efCompList c ++ sepClauses

/-- Every clause in `efClauseList c` is Horn (at most one positive literal)! -/
theorem efClauseList_all_horn (c : Code) : ∀ C ∈ efClauseList c, C.isHorn = true := by
  intro C hC
  simp only [efClauseList, efCompList, List.mem_append] at hC
  rcases hC with ((h1 | h2) | h3) | h4
  · simp only [eqClauses, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [stepClauses, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map] at h2
    rcases h2 with ⟨ρ, hρ⟩ | ⟨w, _, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl <;> rfl
    · rfl
  · simp only [reachClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at h3
    rcases h3 with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨w, _, rfl⟩ <;> rfl
  · simp only [sepClauses, List.mem_cons, List.not_mem_nil, or_false] at h4
    rcases h4 with rfl | rfl <;> rfl

/-- Ground closure of a list of open clauses. -/
def EFGnd (cs : List EFOClause) : Set EFClause :=
  {D | ∃ C ∈ cs, ∃ θ : ℕ → BTree, D = C.subst θ}

/-! ==========================================================================
    SECTION 5: EXACT SEMANTICS OF `Eq`, `Step`, AND `Reach` IN EVERY MODEL
    ========================================================================== -/

/-- Intended valid-trace predicate on `BTree`: `ValidTrace c e t` iff `t` is a valid execution
    trace starting at `init(e) = cN c .halt [e]` and following deterministic `MStep`s. -/
def ValidTrace (c : Code) (e : BTree) : BTree → Prop
  | .pair .leaf e' => e = e'
  | .pair (.pair .leaf s2) (.pair .leaf e') =>
      e = e' ∧ MStep (pN (BPat.ofTree (bCode c)) pKHalt (pCons .leaf .leaf) |>.subst (fun _ => e') |> fun _ =>
        .pair t0 (.pair (bCode c) (.pair (bCont .halt) (.pair e' .leaf)))) s2
  | .pair (.pair .leaf s2) (.pair (.pair .leaf s1) prev) =>
      MStep s1 s2 ∧ ValidTrace c e (.pair (.pair .leaf s1) prev)
  | _ => False

/-- Cleaner exact initial configuration term `initTree c e' = N(bCode c, halt, [e'])`. -/
def initTree (c : Code) (e' : BTree) : BTree :=
  .pair t0 (.pair (bCode c) (.pair (bCont .halt) (.pair e' .leaf)))

theorem initPat_subst (c : Code) (e' : BPat) (θ : ℕ → BTree) :
    (initPat c e').subst θ = initTree c (e'.subst θ) := by
  simp [initPat, initTree, pN, pKHalt, pCons, pt0, t0, bCont, BPat.subst, BPat.ofTree_subst]

theorem initTree_bNum (c : Code) (e : ℕ) : initTree c (bNum e) = cN c .halt [e] := by
  simp [initTree, cN, bList]

/-- Clean inductive specification of valid traces (matching `reachClauses` verbatim!). -/
def ValidTr (c : Code) (e : BTree) : BTree → Prop
  | .pair .leaf e' => e = e'
  | .pair (.pair .leaf s2) (.pair .leaf e') => MStep (initTree c e') s2 ∧ e = e'
  | .pair (.pair .leaf s2) (.pair (.pair .leaf s1) prev) =>
      MStep s1 s2 ∧ ValidTr c e (.pair (.pair .leaf s1) prev)
  | _ => False

/-- Any valid trace `tr s prev` witnesses an `MRun` from `initTree c e` to `s`! -/
theorem validTr_imp_mrun (c : Code) (e : BTree) :
    ∀ t : BTree, ValidTr c e t →
      ∀ s prev, t = tr s prev → MRun (initTree c e) s := by
  intro t
  induction t with
  | leaf => intro h; cases h
  | pair a b iha ihb =>
      intro hv s prev heq
      simp only [tr, BTree.pair.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      cases b with
      | leaf => simp [ValidTr] at hv
      | pair p1 p2 =>
          cases p1 with
          | leaf =>
              simp only [ValidTr] at hv
              obtain ⟨hstep, rfl⟩ := hv
              exact ReflTransGen.single hstep
          | pair q1 q2 =>
              cases q1 with
              | leaf =>
                  simp only [ValidTr] at hv
                  have hrun := ihb hv.2 q2 p2 rfl
                  exact hrun.tail hv.1
              | pair _ _ => simp [ValidTr] at hv

/-- Conversely, any `MRun (initTree c e) s` with `s ≠ initTree c e` has a `ValidTr` `tr s prev`! -/
theorem mrun_imp_validTr (c : Code) (e : BTree) {s : BTree}
    (hrun : MRun (initTree c e) s) (hne : s ≠ initTree c e) :
    ∃ prev : BTree, ValidTr c e (tr s prev) := by
  induction hrun with
  | refl => exact absurd rfl hne
  | @tail s1 s2 h1 hstep ih =>
      by_cases heq : s1 = initTree c e
      · subst heq
        exact ⟨tr0 e, by simp [tr, tr0, ValidTr, hstep]⟩
      · obtain ⟨prev, hp⟩ := ih heq
        exact ⟨tr s1 prev, by simpa [tr, ValidTr, hstep] using hp⟩

/-- Helper: extracting a ground instance of a clause in `cs`. -/
theorem holds_of_mem {I : EFInterp} {cs : List EFOClause}
    (hI : ∀ C ∈ EFGnd cs, I.holds C) {C : EFOClause} (hC : C ∈ cs) (θ : ℕ → BTree) :
    I.holds (C.subst θ) := hI _ ⟨C, hC, θ, rfl⟩

theorem holds_unit {I : EFInterp} {cs : List EFOClause}
    (hI : ∀ C ∈ EFGnd cs, I.holds C) (L1 : EFOLit) (hC : [L1] ∈ cs) (θ : ℕ → BTree) :
    I.holdsLit (L1.subst θ) := by
  obtain ⟨L, hL, hh⟩ := holds_of_mem hI hC θ
  simp only [EFOClause.subst, List.map_cons, List.map_nil, Multiset.mem_coe, List.mem_singleton] at hL
  rwa [hL] at hh

theorem holds_pair {I : EFInterp} {cs : List EFOClause}
    (hI : ∀ C ∈ EFGnd cs, I.holds C) (L1 L2 : EFOLit) (hC : [L1, L2] ∈ cs) (θ : ℕ → BTree) :
    I.holdsLit (L1.subst θ) ∨ I.holdsLit (L2.subst θ) := by
  obtain ⟨L, hL, hh⟩ := holds_of_mem hI hC θ
  simp only [EFOClause.subst, List.map_cons, List.map_nil, Multiset.mem_coe,
    List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · exact Or.inl hh
  · exact Or.inr hh

theorem holds_triple {I : EFInterp} {cs : List EFOClause}
    (hI : ∀ C ∈ EFGnd cs, I.holds C) (L1 L2 L3 : EFOLit) (hC : [L1, L2, L3] ∈ cs) (θ : ℕ → BTree) :
    I.holdsLit (L1.subst θ) ∨ I.holdsLit (L2.subst θ) ∨ I.holdsLit (L3.subst θ) := by
  obtain ⟨L, hL, hh⟩ := holds_of_mem hI hC θ
  simp only [EFOClause.subst, List.map_cons, List.map_nil, Multiset.mem_coe,
    List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · exact Or.inl hh
  · exact Or.inr (Or.inl hh)
  · exact Or.inr (Or.inr hh)

/-- In ANY model of `EFGnd eqClauses`, `I.eqI (I.eval u) (I.eval v) ↔ u = v`! -/
theorem eq_iff_of_models (I : EFInterp) (hI : ∀ C ∈ EFGnd eqClauses, I.holds C) :
    ∀ u v : BTree, I.eqI (I.eval u) (I.eval v) ↔ u = v := by
  intro u
  induction u with
  | leaf =>
      intro v
      cases v with
      | leaf =>
          have h0 := holds_unit hI ⟨.eq .leaf .leaf, true⟩ (by simp [eqClauses]) (fun _ => .leaf)
          exact ⟨fun _ => rfl, fun _ => h0⟩
      | pair b1 b2 =>
          have h1 := holds_unit hI ⟨.eq .leaf (.pair (pV 0) (pV 1)), false⟩
            (by simp [eqClauses]) (sub7 b1 b2 .leaf .leaf .leaf .leaf .leaf)
          simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, sub7, EFInterp.holdsLit,
            EFInterp.holdsAtom, Bool.false_eq_true, ite_false] at h1
          exact ⟨fun h => absurd h h1, fun h => by cases h⟩
  | pair a1 a2 ih1 ih2 =>
      intro v
      cases v with
      | leaf =>
          have h2 := holds_unit hI ⟨.eq (.pair (pV 0) (pV 1)) .leaf, false⟩
            (by simp [eqClauses]) (sub7 a1 a2 .leaf .leaf .leaf .leaf .leaf)
          simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, sub7, EFInterp.holdsLit,
            EFInterp.holdsAtom, Bool.false_eq_true, ite_false] at h2
          exact ⟨fun h => absurd h h2, fun h => by cases h⟩
      | pair b1 b2 =>
          constructor
          · intro hp
            have hm5 := holds_pair hI ⟨.eq (pV 0) (pV 2), true⟩
              ⟨.eq (.pair (pV 0) (pV 1)) (.pair (pV 2) (pV 3)), false⟩
              (by simp [eqClauses]) (sub7 a1 a2 b1 b2 .leaf .leaf .leaf)
            have hm6 := holds_pair hI ⟨.eq (pV 1) (pV 3), true⟩
              ⟨.eq (.pair (pV 0) (pV 1)) (.pair (pV 2) (pV 3)), false⟩
              (by simp [eqClauses]) (sub7 a1 a2 b1 b2 .leaf .leaf .leaf)
            simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, sub7, EFInterp.holdsLit,
              EFInterp.holdsAtom, ite_true, Bool.false_eq_true, ite_false] at hm5 hm6
            have h1eq : a1 = b1 := (ih1 b1).mp (hm5.resolve_right (not_not.mpr hp))
            have h2eq : a2 = b2 := (ih2 b2).mp (hm6.resolve_right (not_not.mpr hp))
            exact congrArg₂ BTree.pair h1eq h2eq
          · intro heq
            obtain ⟨rfl, rfl⟩ := BTree.pair.inj heq
            have hm4 := holds_triple hI ⟨.eq (pV 0) (pV 2), false⟩ ⟨.eq (pV 1) (pV 3), false⟩
              ⟨.eq (.pair (pV 0) (pV 1)) (.pair (pV 2) (pV 3)), true⟩
              (by simp [eqClauses]) (sub7 a1 a2 a1 a2 .leaf .leaf .leaf)
            simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, sub7, EFInterp.holdsLit,
              EFInterp.holdsAtom, ite_true, Bool.false_eq_true, ite_false] at hm4
            have h1 := (ih1 a1).mpr rfl
            have h2 := (ih2 a2).mpr rfl
            rcases hm4 with hn1 | hn2 | hok
            · exact absurd h1 hn1
            · exact absurd h2 hn2
            · exact hok

/-- In ANY model of `EFGnd (eqClauses ++ stepClauses)`, `I.stepI (I.eval s1) (I.eval s2) ↔ MStep s1 s2`! -/
theorem step_iff_of_models (I : EFInterp)
    (hI : ∀ C ∈ EFGnd (eqClauses ++ stepClauses), I.holds C) (s1 s2 : BTree) :
    I.stepI (I.eval s1) (I.eval s2) ↔ MStep s1 s2 := by
  have heqI : ∀ u v, I.eqI (I.eval u) (I.eval v) ↔ u = v :=
    eq_iff_of_models I fun C ⟨C₀, hC₀, θ, h⟩ => hI C ⟨C₀, List.mem_append_left _ hC₀, θ, h⟩
  constructor
  · intro hst
    by_cases hmatch : ∃ ρ : Fin 18, (WPat.ofBPat (mL ρ)).matches s1 = true
    · obtain ⟨ρ, hρ⟩ := hmatch
      obtain ⟨θ, hθ⟩ := (linear_matches_iff_subst (mL ρ) (check_mL_vars ρ).1 (check_mL_linear ρ) s1).mp hρ
      let θ' : ℕ → BTree := fun x => if x = 7 then s2 else θ x
      have hL : (mL ρ).subst θ' = s1 := by
        rw [BPat.subst_congr θ' θ (mL ρ) (fun x hx => by
          have := BPat.occurs_lt (mL ρ) (check_mL_vars ρ).1 x hx
          have hne : x ≠ 7 := by omega
          simp [θ', hne])]
        exact hθ
      have hc : [⟨.eq (pV 7) (mR ρ), true⟩, ⟨.step (mL ρ) (pV 7), false⟩] ∈ eqClauses ++ stepClauses := by
        apply List.mem_append_right; apply List.mem_append_left
        exact List.mem_flatMap.mpr ⟨ρ, List.mem_finRange ρ, by simp⟩
      have hm := holds_pair hI _ _ hc θ'
      simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, EFInterp.holdsLit,
        EFInterp.holdsAtom, ite_true, Bool.false_eq_true, ite_false] at hm
      have h7 : θ' 7 = s2 := by simp [θ']
      rw [h7, hL] at hm
      have hR : s2 = (mR ρ).subst θ' := (heqI _ _).mp (hm.resolve_right (not_not.mpr hst))
      exact ⟨ρ, θ', hL.symm, hR⟩
    · push Not at hmatch
      have hnone : ∀ p ∈ (List.finRange 18).map (fun ρ => WPat.ofBPat (mL ρ)), p.matches s1 = false := by
        intro p hp
        obtain ⟨ρ, _, rfl⟩ := List.mem_map.mp hp
        cases hm : (WPat.ofBPat (mL ρ)).matches s1 with
        | false => rfl
        | true => exact absurd hm (hmatch ρ)
      obtain ⟨w, hw, hmw⟩ := (matches_complementW_iff _ s1).mp hnone
      obtain ⟨θ, hθ⟩ := (WPat.matches_iff_subst w 0 s1).mp hmw
      let θ' : ℕ → BTree := fun x => if x = (w.toBPat 0).2 then s2 else θ x
      have hL : (w.toBPat 0).1.subst θ' = s1 := by
        rw [BPat.subst_congr θ' θ _ (fun x hx => by
          have := (WPat.toBPat_vars_range w 0 x hx).2
          have hne : x ≠ (w.toBPat 0).2 := by omega
          simp [θ', hne])]
        exact hθ
      have hc : [⟨.step (w.toBPat 0).1 (pV (w.toBPat 0).2), false⟩] ∈ eqClauses ++ stepClauses := by
        apply List.mem_append_right; apply List.mem_append_right
        exact List.mem_map.mpr ⟨w, hw, rfl⟩
      have hm := holds_unit hI _ hc θ'
      simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, EFInterp.holdsLit,
        EFInterp.holdsAtom, Bool.false_eq_true, ite_false] at hm
      have hv : θ' (w.toBPat 0).2 = s2 := by simp [θ']
      rw [hL, hv] at hm
      exact absurd hst hm
  · rintro ⟨ρ, θ, rfl, rfl⟩
    let θ' : ℕ → BTree := fun x => if x = 7 then (mR ρ).subst θ else θ x
    have hL : (mL ρ).subst θ' = (mL ρ).subst θ :=
      BPat.subst_congr θ' θ (mL ρ) (fun x hx => by
        have := BPat.occurs_lt (mL ρ) (check_mL_vars ρ).1 x hx
        have hne : x ≠ 7 := by omega
        simp [θ', hne])
    have hR : (mR ρ).subst θ' = (mR ρ).subst θ :=
      BPat.subst_congr θ' θ (mR ρ) (fun x hx => by
        have := BPat.occurs_lt (mR ρ) (check_mL_vars ρ).2 x hx
        have hne : x ≠ 7 := by omega
        simp [θ', hne])
    have hc : [⟨.eq (pV 7) (mR ρ), false⟩, ⟨.step (mL ρ) (pV 7), true⟩] ∈ eqClauses ++ stepClauses := by
      apply List.mem_append_right; apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨ρ, List.mem_finRange ρ, by simp⟩
    have hm := holds_pair hI _ _ hc θ'
    simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, EFInterp.holdsLit,
      EFInterp.holdsAtom, ite_true, Bool.false_eq_true, ite_false] at hm
    have h7 : θ' 7 = (mR ρ).subst θ := by simp [θ']
    rw [h7, hL, hR] at hm
    exact hm.resolve_left (not_not.mpr ((heqI _ _).mpr rfl))

/-- In ANY model of `EFGnd (efCompList c)`, `I.reachI (I.eval e) (I.eval t) ↔ ValidTr c e t`! -/
theorem reach_iff_of_models (c : Code) (I : EFInterp)
    (hI : ∀ C ∈ EFGnd (efCompList c), I.holds C) (e : BTree) :
    ∀ t : BTree, I.reachI (I.eval e) (I.eval t) ↔ ValidTr c e t := by
  have heqI : ∀ u v, I.eqI (I.eval u) (I.eval v) ↔ u = v :=
    eq_iff_of_models I fun C ⟨C₀, hC₀, θ, h⟩ =>
      hI C ⟨C₀, List.mem_append_left _ (List.mem_append_left _ hC₀), θ, h⟩
  have hstI : ∀ s1 s2, I.stepI (I.eval s1) (I.eval s2) ↔ MStep s1 s2 :=
    step_iff_of_models I fun C ⟨C₀, hC₀, θ, h⟩ =>
      hI C ⟨C₀, List.mem_append_left _ hC₀, θ, h⟩
  have hcomp_neg : ∀ t : BTree,
      (∀ p ∈ reachValidWPats, p.matches t = false) → ¬ I.reachI (I.eval e) (I.eval t) := by
    intro t hnone hr
    obtain ⟨w, hw, hmw⟩ := (matches_complementW_iff reachValidWPats t).mp hnone
    obtain ⟨θ, hθ⟩ := (WPat.matches_iff_subst w 0 t).mp hmw
    let θ' : ℕ → BTree := fun x => if x = (w.toBPat 0).2 then e else θ x
    have ht : (w.toBPat 0).1.subst θ' = t := by
      rw [BPat.subst_congr θ' θ _ (fun x hx => by
        have := (WPat.toBPat_vars_range w 0 x hx).2
        have hne : x ≠ (w.toBPat 0).2 := by omega
        simp [θ', hne])]
      exact hθ
    have hc : [⟨.reach (pV (w.toBPat 0).2) (w.toBPat 0).1, false⟩] ∈ efCompList c := by
      apply List.mem_append_right; apply List.mem_append_right
      exact List.mem_map.mpr ⟨w, hw, rfl⟩
    have hm := holds_unit hI _ hc θ'
    simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, EFInterp.holdsLit,
      EFInterp.holdsAtom, Bool.false_eq_true, ite_false] at hm
    have hv : θ' (w.toBPat 0).2 = e := by simp [θ']
    rw [hv, ht] at hm
    exact hm hr
  intro t
  induction t with
  | leaf =>
      simp only [ValidTr, iff_false]
      exact hcomp_neg .leaf (by simp [reachValidWPats, WPat.matches])
  | pair a b iha ihb =>
      cases a with
      | leaf =>
          simp only [ValidTr]
          constructor
          · intro hr
            have hc : [⟨.eq (pV 0) (pV 1), true⟩, ⟨.reach (pV 0) (.pair .leaf (pV 1)), false⟩] ∈ efCompList c := by
              apply List.mem_append_right; apply List.mem_append_left; simp
            have hm := holds_pair hI _ _ hc (sub7 e b .leaf .leaf .leaf .leaf .leaf)
            simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, sub7, EFInterp.holdsLit,
              EFInterp.holdsAtom, ite_true, Bool.false_eq_true, ite_false] at hm
            exact (heqI e b).mp (hm.resolve_right (not_not.mpr hr))
          · intro heq
            have hc : [⟨.eq (pV 0) (pV 1), false⟩, ⟨.reach (pV 0) (.pair .leaf (pV 1)), true⟩] ∈ efCompList c := by
              apply List.mem_append_right; apply List.mem_append_left; simp
            have hm := holds_pair hI _ _ hc (sub7 e b .leaf .leaf .leaf .leaf .leaf)
            simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, sub7, EFInterp.holdsLit,
              EFInterp.holdsAtom, ite_true, Bool.false_eq_true, ite_false] at hm
            exact hm.resolve_left (not_not.mpr ((heqI e b).mpr heq))
      | pair a1 s2 =>
          cases a1 with
          | pair _ _ =>
              simp only [ValidTr, iff_false]
              exact hcomp_neg _ (by simp [reachValidWPats, WPat.matches])
          | leaf =>
              cases b with
              | leaf =>
                  simp only [ValidTr, iff_false]
                  exact hcomp_neg _ (by simp [reachValidWPats, WPat.matches])
              | pair b1 b2 =>
                  cases b1 with
                  | leaf =>
                      simp only [ValidTr]
                      constructor
                      · intro hr
                        have hc1 : [⟨.step (initPat c (pV 1)) (pV 2), true⟩,
                            ⟨.reach (pV 0) (.pair (.pair .leaf (pV 2)) (.pair .leaf (pV 1))), false⟩] ∈ efCompList c := by
                          apply List.mem_append_right; apply List.mem_append_left; simp
                        have hc2 : [⟨.step (initPat c (pV 1)) (pV 2), false⟩,
                            ⟨.reach (pV 0) (.pair .leaf (pV 1)), true⟩,
                            ⟨.reach (pV 0) (.pair (.pair .leaf (pV 2)) (.pair .leaf (pV 1))), false⟩] ∈ efCompList c := by
                          apply List.mem_append_right; apply List.mem_append_left; simp
                        have hm1 := holds_pair hI _ _ hc1 (sub7 e b2 s2 .leaf .leaf .leaf .leaf)
                        have hm2 := holds_triple hI _ _ _ hc2 (sub7 e b2 s2 .leaf .leaf .leaf .leaf)
                        simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, sub7, initPat_subst,
                          EFInterp.holdsLit, EFInterp.holdsAtom, ite_true, Bool.false_eq_true, ite_false] at hm1 hm2
                        have hst : MStep (initTree c b2) s2 := (hstI _ _).mp (hm1.resolve_right (not_not.mpr hr))
                        have hprev : I.reachI (I.eval e) (I.eval (.pair .leaf b2)) :=
                          (hm2.resolve_left (not_not.mpr ((hstI _ _).mpr hst))).resolve_right (not_not.mpr hr)
                        exact ⟨hst, by simpa [ValidTr] using ihb.mp hprev⟩
                      · rintro ⟨hst, heq⟩
                        have hprev : I.reachI (I.eval e) (I.eval (.pair .leaf b2)) :=
                          ihb.mpr (by simpa [ValidTr] using heq)
                        have hc : [⟨.step (initPat c (pV 1)) (pV 2), false⟩,
                            ⟨.reach (pV 0) (.pair .leaf (pV 1)), false⟩,
                            ⟨.reach (pV 0) (.pair (.pair .leaf (pV 2)) (.pair .leaf (pV 1))), true⟩] ∈ efCompList c := by
                          apply List.mem_append_right; apply List.mem_append_left; simp
                        have hm := holds_triple hI _ _ _ hc (sub7 e b2 s2 .leaf .leaf .leaf .leaf)
                        simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, sub7, initPat_subst,
                          EFInterp.holdsLit, EFInterp.holdsAtom, ite_true, Bool.false_eq_true, ite_false] at hm
                        exact (hm.resolve_left (not_not.mpr ((hstI _ _).mpr hst))).resolve_left (not_not.mpr hprev)
                  | pair c1 s1 =>
                      cases c1 with
                      | pair _ _ =>
                          simp only [ValidTr, iff_false]
                          exact hcomp_neg _ (by simp [reachValidWPats, WPat.matches])
                      | leaf =>
                          simp only [ValidTr]
                          constructor
                          · intro hr
                            have hc1 : [⟨.step (pV 1) (pV 2), true⟩,
                                ⟨.reach (pV 0) (.pair (.pair .leaf (pV 2)) (.pair (.pair .leaf (pV 1)) (pV 3))), false⟩] ∈ efCompList c := by
                              apply List.mem_append_right; apply List.mem_append_left; simp
                            have hc2 : [⟨.step (pV 1) (pV 2), false⟩,
                                ⟨.reach (pV 0) (.pair (.pair .leaf (pV 1)) (pV 3)), true⟩,
                                ⟨.reach (pV 0) (.pair (.pair .leaf (pV 2)) (.pair (.pair .leaf (pV 1)) (pV 3))), false⟩] ∈ efCompList c := by
                              apply List.mem_append_right; apply List.mem_append_left; simp
                            have hm1 := holds_pair hI _ _ hc1 (sub7 e s1 s2 b2 .leaf .leaf .leaf)
                            have hm2 := holds_triple hI _ _ _ hc2 (sub7 e s1 s2 b2 .leaf .leaf .leaf)
                            simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, sub7,
                              EFInterp.holdsLit, EFInterp.holdsAtom, ite_true, Bool.false_eq_true, ite_false] at hm1 hm2
                            have hst : MStep s1 s2 := (hstI _ _).mp (hm1.resolve_right (not_not.mpr hr))
                            have hprev : I.reachI (I.eval e) (I.eval (.pair (.pair .leaf s1) b2)) :=
                              (hm2.resolve_left (not_not.mpr ((hstI _ _).mpr hst))).resolve_right (not_not.mpr hr)
                            exact ⟨hst, ihb.mp hprev⟩
                          · rintro ⟨hst, hvprev⟩
                            have hprev := ihb.mpr hvprev
                            have hc : [⟨.step (pV 1) (pV 2), false⟩,
                                ⟨.reach (pV 0) (.pair (.pair .leaf (pV 1)) (pV 3)), false⟩,
                                ⟨.reach (pV 0) (.pair (.pair .leaf (pV 2)) (.pair (.pair .leaf (pV 1)) (pV 3))), true⟩] ∈ efCompList c := by
                              apply List.mem_append_right; apply List.mem_append_left; simp
                            have hm := holds_triple hI _ _ _ hc (sub7 e s1 s2 b2 .leaf .leaf .leaf)
                            simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, sub7,
                              EFInterp.holdsLit, EFInterp.holdsAtom, ite_true, Bool.false_eq_true, ite_false] at hm
                            exact (hm.resolve_left (not_not.mpr ((hstI _ _).mpr hst))).resolve_left (not_not.mpr hprev)

/-! ==========================================================================
    SECTION 6: SATURATION PROOF (`OrdResBGSaturated (EFGnd (efClauseList c))`)
    ========================================================================== -/

/-- Helper: every Horn ground clause has `count ⟨A, true⟩ ≤ 1`, so positive factoring NEVER fires! -/
theorem count_pos_le_one_of_horn {C : EFOClause} (hH : C.isHorn = true) (θ : ℕ → BTree) (A : EFAtom) :
    (C.subst θ).count ⟨A, true⟩ ≤ 1 := by
  have h1 : ∀ (L : EFOClause), (L.subst θ).count ⟨A, true⟩ ≤ (L.filter fun x => x.pos).length := by
    intro L
    simp only [EFOClause.subst, Multiset.coe_count]
    induction L with
    | nil => simp
    | cons hd tl ih =>
        simp only [List.map_cons, List.count_cons, List.filter_cons]
        by_cases hpos : hd.pos = true
        · simp only [hpos, ite_true, List.length_cons]
          by_cases heq : hd.subst θ = ⟨A, true⟩ <;> simp [heq] <;> omega
        · have hne : hd.subst θ ≠ ⟨A, true⟩ := by
            intro h; have := congrArg EFLit.pos h; exact hpos this
          simp [hpos, hne]; exact ih
  have hlen := h1 C
  simp only [EFOClause.isHorn, decide_eq_true_eq] at hH
  omega

/-- Helper: extracting the unique maximal literal of a ground clause when one literal dominates all others. -/
theorem isMax_unique {C : EFClause} {M : EFLit} (hM : M ∈ C)
    (hdom : ∀ L ∈ C, L ≠ M → L < M) {L : EFLit} (hL : EFIsMaxIn L C) : L = M := by
  by_contra hne
  exact hL.2 M hM (hdom L hL.1 hne)

/-- Helper: every literal in `EFGnd (efCompList c)` is non-`Sep`. -/
theorem comp_no_sep (c : Code) {C : EFClause} (hC : C ∈ EFGnd (efCompList c)) :
    ∀ L ∈ C, ∀ x, L.atom ≠ .sep x := by
  obtain ⟨C₀, hC₀, θ, rfl⟩ := hC
  intro L hL x
  simp only [EFOClause.subst, Multiset.mem_coe, List.mem_map] at hL
  obtain ⟨L₀, hL₀, rfl⟩ := hL
  simp only [efCompList, List.mem_append] at hC₀
  rcases hC₀ with (h1 | h2) | h3
  · simp only [eqClauses, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL₀ <;>
      rcases hL₀ with rfl | rfl | rfl <;> simp [EFOLit.subst, EFOAtom.subst]
  · simp only [stepClauses, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map] at h2
    rcases h2 with ⟨ρ, hρ⟩ | ⟨w, _, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hL₀ <;>
        rcases hL₀ with rfl | rfl <;> simp [EFOLit.subst, EFOAtom.subst]
    · simp only [List.mem_singleton] at hL₀; subst hL₀; simp [EFOLit.subst, EFOAtom.subst]
  · simp only [reachClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at h3
    rcases h3 with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨w, _, rfl⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL₀ <;>
      rcases hL₀ with rfl | rfl | rfl <;> simp [EFOLit.subst, EFOAtom.subst]

/-- Helper: every literal in `eqClauses` has an `.eq` atom. -/
theorem eqClauses_all_eq {C₀ : EFOClause} (hC₀ : C₀ ∈ eqClauses) {L : EFOLit} (hL : L ∈ C₀) :
    ∃ a b, L.atom = .eq a b := by
  simp only [eqClauses, List.mem_cons, List.not_mem_nil, or_false] at hC₀
  rcases hC₀ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  · subst hL; exact ⟨_, _, rfl⟩
  · subst hL; exact ⟨_, _, rfl⟩
  · subst hL; exact ⟨_, _, rfl⟩
  · rcases hL with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  · rcases hL with rfl | rfl <;> exact ⟨_, _, rfl⟩
  · rcases hL with rfl | rfl <;> exact ⟨_, _, rfl⟩

/-- The non-tautological branch needs only the two trace literals and
the ordering of the computational clauses, not a proof of redundancy. -/
def SepFrame (c : Code) (D E : EFClause) : Prop :=
  (∀ F ∈ EFGnd (efCompList c), EFClauseLt F D) ∧
  ∃ e p q : BTree,
    (⟨.reach e (tr (cR .halt [0]) p), false⟩ : EFLit) ∈ E ∧
    (⟨.reach e (tr (cR .halt [1]) q), false⟩ : EFLit) ∈ E

/-- Classify all eligible inferences before invoking machine determinism. -/
theorem ef_inference_shape (c : Code) :
    ∀ C D E, C ∈ EFGnd (efClauseList c) → D ∈ EFGnd (efClauseList c) → OrdResInf C D E →
      (∃ A : EFAtom, ⟨A, true⟩ ∈ E ∧ ⟨A, false⟩ ∈ E) ∨
      (C ∈ EFGnd sepClauses ∧ D ∈ EFGnd sepClauses ∧
        SepFrame c D E) := by
  have taut_or : ∀ {C D E : EFClause} (A : EFAtom),
      ⟨A, true⟩ ∈ E → ⟨A, false⟩ ∈ E →
      (∃ B : EFAtom, ⟨B, true⟩ ∈ E ∧ ⟨B, false⟩ ∈ E) ∨
        (C ∈ EFGnd sepClauses ∧ D ∈ EFGnd sepClauses ∧
          SepFrame c D E) :=
    fun A hp hn => Or.inl ⟨A, hp, hn⟩
  intro C D E hC hD hinf
  cases hinf with
  | fact =>
      rename_i A hcnt _
      -- Every clause is Horn, so `count ⟨A, true⟩ ≤ 1`, contradicting `2 ≤ count`!
      obtain ⟨C₀, hC₀, θ, rfl⟩ := hC
      have := count_pos_le_one_of_horn (efClauseList_all_horn c C₀ hC₀) θ A
      omega
  | res =>
      rename_i A hCmax hDmax
      obtain ⟨C₀, hC₀, θC, rfl⟩ := hC
      obtain ⟨D₀, hD₀, θD, rfl⟩ := hD
      -- Helper: a maximal positive literal can ONLY come from a clause containing a positive literal!
      have mem_pos : ∀ {M : EFOClause} {θ : ℕ → BTree}, ⟨A, true⟩ ∈ M.subst θ →
          ∃ L ∈ M, L.pos = true ∧ L.atom.subst θ = A := by
        intro M θ hm
        simp only [EFOClause.subst, Multiset.mem_coe, List.mem_map] at hm
        obtain ⟨L, hL, heq⟩ := hm
        exact ⟨L, hL, congrArg EFLit.pos heq, congrArg EFLit.atom heq⟩
      have mem_neg : ∀ {M : EFOClause} {θ : ℕ → BTree}, ⟨A, false⟩ ∈ M.subst θ →
          ∃ L ∈ M, L.pos = false ∧ L.atom.subst θ = A := by
        intro M θ hm
        simp only [EFOClause.subst, Multiset.mem_coe, List.mem_map] at hm
        obtain ⟨L, hL, heq⟩ := hm
        exact ⟨L, hL, congrArg EFLit.pos heq, congrArg EFLit.atom heq⟩
      -- Classify C₀ (which has maximal positive literal `⟨A, true⟩`):
      simp only [efClauseList, efCompList, List.mem_append] at hC₀ hD₀
      -- First eliminate any non-maximal positive literal in C₀!
      -- Notice every clause with a positive literal either has it STRICTLY MAXIMAL,
      -- or has a strictly larger negative literal!
      rcases hC₀ with ((hcEq | hcSt) | hcRe) | hcSep
      · -- C₀ ∈ eqClauses: only clauses 0 (`Eq(leaf, leaf)`), 3 (`Eq(pair, pair)`), 4, 5 have pos lits;
        -- in 4 and 5, the negative `Eq(pair, pair)` strictly dominates the positive `Eq(x, y)`!
        simp only [eqClauses, List.mem_cons, List.not_mem_nil, or_false] at hcEq
        rcases hcEq with rfl | rfl | rfl | rfl | rfl | rfl
        · -- C₀ = [Eq(leaf, leaf)+]: A = eq leaf leaf
          have hA : A = .eq .leaf .leaf := by
            obtain ⟨L, hL, _, hA⟩ := mem_pos hCmax.1
            simp only [List.mem_singleton] at hL; subst hL; exact hA.symm
          subst hA
          -- D₀ must have maximal negative `Eq(leaf, leaf)-`, which NEVER occurs in efClauseList!
          exfalso
          rcases hD₀ with ((hdEq | hdSt) | hdRe) | hdSep
          · simp only [eqClauses, List.mem_cons, List.not_mem_nil, or_false] at hdEq
            rcases hdEq with rfl | rfl | rfl | rfl | rfl | rfl
            · obtain ⟨L, hL, hp, _⟩ := mem_neg hDmax.1; simp at hL; subst hL; simp at hp
            · obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1; simp at hL; subst hL; simp [EFOAtom.subst, BPat.subst] at hA
            · obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1; simp at hL; subst hL; simp [EFOAtom.subst, BPat.subst] at hA
            · -- D₀ = eqClauses[3]: negative literals are strictly below positive `Eq(pair, pair)`!
              have hdom : ∀ L ∈ EFOClause.subst θD [⟨.eq (pV 0) (pV 2), false⟩, ⟨.eq (pV 1) (pV 3), false⟩,
                  ⟨.eq (.pair (pV 0) (pV 1)) (.pair (pV 2) (pV 3)), true⟩],
                  L ≠ ⟨.eq (.pair (θD 0) (θD 1)) (.pair (θD 2) (θD 3)), true⟩ →
                  L < ⟨.eq (.pair (θD 0) (θD 1)) (.pair (θD 2) (θD 3)), true⟩ := by
                intro L hL hne
                simp only [EFOClause.subst, List.map_cons, List.map_nil, Multiset.mem_coe,
                  List.mem_cons, List.not_mem_nil, or_false, EFOLit.subst, EFOAtom.subst,
                  BPat.subst, pV] at hL
                rcases hL with rfl | rfl | rfl
                · exact lit_lt_of_atom_gt (lpo_eq_pair_left _ _ _ _)
                · exact lit_lt_of_atom_gt (lpo_eq_pair_right _ _ _ _)
                · exact absurd rfl hne
              have heq := isMax_unique (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV]) hdom hDmax
              simp at heq
            · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
              rcases hL with rfl | rfl
              · simp at hp
              · simp [EFOAtom.subst, BPat.subst] at hA
            · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
              rcases hL with rfl | rfl
              · simp at hp
              · simp [EFOAtom.subst, BPat.subst] at hA
          · -- D₀ ∈ stepClauses: every negative `Eq` is strictly below `Step`!
            simp only [stepClauses, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
              List.mem_map] at hdSt
            rcases hdSt with ⟨ρ, hρ⟩ | ⟨w, _, rfl⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
              rcases hρ with rfl | rfl
              · exact hDmax.2 ⟨.step ((mL ρ).subst θD) (θD 7), true⟩
                  (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
                  (lit_lt_of_atom_gt (lpo_step_gt_eq _ _ _ _))
              · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
                rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1; simp at hL; subst hL; simp [EFOAtom.subst] at hA
          · -- D₀ ∈ reachClauses: every `Eq` is strictly below `Reach`!
            simp only [reachClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_map] at hdRe
            rcases hdRe with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨w, _, rfl⟩
            · exact hDmax.2 ⟨.reach (θD 0) (.pair .leaf (θD 1)), true⟩
                (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
                (lit_lt_of_atom_gt (lpo_reach_gt_eq _ _ _ _))
            · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1; simp at hL; subst hL; simp [EFOAtom.subst] at hA
          · simp only [sepClauses, List.mem_cons, List.not_mem_nil, or_false] at hdSep
            rcases hdSep with rfl | rfl <;> (obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL; rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA)
        · exfalso; obtain ⟨L, hL, hp, _⟩ := mem_pos hCmax.1; simp at hL; subst hL; simp at hp
        · exfalso; obtain ⟨L, hL, hp, _⟩ := mem_pos hCmax.1; simp at hL; subst hL; simp at hp
        · -- C₀ = eqClauses[3]: maximal positive is `Eq(pair(a1,a2), pair(b1,b2))+`!
          have hA : A = .eq (.pair (θC 0) (θC 1)) (.pair (θC 2) (θC 3)) := by
            obtain ⟨L, hL, hp, hA⟩ := mem_pos hCmax.1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
            rcases hL with rfl | rfl | rfl
            · simp at hp
            · simp at hp
            · simpa [EFOAtom.subst, BPat.subst, pV] using hA.symm
          subst hA
          -- Which D₀ can have maximal negative `Eq(pair, pair)-`? ONLY eqClauses[4] and eqClauses[5]!
          rcases hD₀ with ((hdEq | hdSt) | hdRe) | hdSep
          · simp only [eqClauses, List.mem_cons, List.not_mem_nil, or_false] at hdEq
            rcases hdEq with rfl | rfl | rfl | rfl | rfl | rfl
            · exfalso; obtain ⟨L, hL, hp, _⟩ := mem_neg hDmax.1; simp at hL; subst hL; simp at hp
            · exfalso; obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1; simp at hL; subst hL; simp [EFOAtom.subst, BPat.subst] at hA
            · exfalso; obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1; simp at hL; subst hL; simp [EFOAtom.subst, BPat.subst] at hA
            · exfalso
              exact hDmax.2 ⟨.eq (.pair (θD 0) (θD 1)) (.pair (θD 2) (θD 3)), true⟩
                (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
                (by
                  obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
                  rcases hL with rfl | rfl | rfl
                  · simp only [EFOAtom.subst, BPat.subst, pV] at hA
                    rw [← hA]; exact lit_lt_of_atom_gt (lpo_eq_pair_left _ _ _ _)
                  · simp only [EFOAtom.subst, BPat.subst, pV] at hA
                    rw [← hA]; exact lit_lt_of_atom_gt (lpo_eq_pair_right _ _ _ _)
                  · simp at hp)
            · -- D₀ = eqClauses[4]: resolvent contains `Eq(a1, b1)-` and `Eq(a1, b1)+` -> TAUTOLOGY!
              obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
              rcases hL with rfl | rfl
              · simp at hp
              · simp only [EFOAtom.subst, BPat.subst, pV, EFAtom.eq.injEq, BTree.pair.injEq] at hA
                obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ := hA
                apply taut_or (.eq (θC 0) (θC 2))
                · refine Multiset.mem_add.mpr (Or.inr ?_)
                  refine (Multiset.mem_erase_of_ne ?_).mpr ?_
                  · intro h; simp at h
                  · simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV, h0, h2]
                · refine Multiset.mem_add.mpr (Or.inl ?_)
                  refine (Multiset.mem_erase_of_ne ?_).mpr ?_
                  · intro h; simp at h
                  · simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV]
            · -- D₀ = eqClauses[5]: resolvent contains `Eq(a2, b2)-` and `Eq(a2, b2)+` -> TAUTOLOGY!
              obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
              rcases hL with rfl | rfl
              · simp at hp
              · simp only [EFOAtom.subst, BPat.subst, pV, EFAtom.eq.injEq, BTree.pair.injEq] at hA
                obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ := hA
                apply taut_or (.eq (θC 1) (θC 3))
                · refine Multiset.mem_add.mpr (Or.inr ?_)
                  refine (Multiset.mem_erase_of_ne ?_).mpr ?_
                  · intro h; simp at h
                  · simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV, h1, h3]
                · refine Multiset.mem_add.mpr (Or.inl ?_)
                  refine (Multiset.mem_erase_of_ne ?_).mpr ?_
                  · intro h; simp at h
                  · simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV]
          · exfalso
            simp only [stepClauses, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
              List.mem_map] at hdSt
            rcases hdSt with ⟨ρ, hρ⟩ | ⟨w, _, rfl⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
              rcases hρ with rfl | rfl
              · exact hDmax.2 ⟨.step ((mL ρ).subst θD) (θD 7), true⟩
                  (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
                  (lit_lt_of_atom_gt (lpo_step_gt_eq _ _ _ _))
              · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
                rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1; simp at hL; subst hL; simp [EFOAtom.subst] at hA
          · exfalso
            simp only [reachClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_map] at hdRe
            rcases hdRe with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨w, _, rfl⟩
            · exact hDmax.2 ⟨.reach (θD 0) (.pair .leaf (θD 1)), true⟩
                (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
                (lit_lt_of_atom_gt (lpo_reach_gt_eq _ _ _ _))
            · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1; simp at hL; subst hL; simp [EFOAtom.subst] at hA
          · exfalso
            simp only [sepClauses, List.mem_cons, List.not_mem_nil, or_false] at hdSep
            rcases hdSep with rfl | rfl <;> (obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL; rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA)
        · -- C₀ = eqClauses[4]: positive literal strictly below negative `Eq(pair, pair)`!
          exfalso
          obtain ⟨L, hL, hp, hA⟩ := mem_pos hCmax.1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
          rcases hL with rfl | rfl
          · simp only [EFOAtom.subst, BPat.subst, pV] at hA; subst hA
            exact hCmax.2 ⟨.eq (.pair (θC 0) (θC 1)) (.pair (θC 2) (θC 3)), false⟩
              (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
              (lit_lt_of_atom_gt (lpo_eq_pair_left _ _ _ _))
          · simp at hp
        · -- C₀ = eqClauses[5]: positive literal strictly below negative `Eq(pair, pair)`!
          exfalso
          obtain ⟨L, hL, hp, hA⟩ := mem_pos hCmax.1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
          rcases hL with rfl | rfl
          · simp only [EFOAtom.subst, BPat.subst, pV] at hA; subst hA
            exact hCmax.2 ⟨.eq (.pair (θC 0) (θC 1)) (.pair (θC 2) (θC 3)), false⟩
              (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
              (lit_lt_of_atom_gt (lpo_eq_pair_right _ _ _ _))
          · simp at hp
      · -- C₀ ∈ stepClauses: only `[Eq(7, mR ρ)-, Step(mL ρ, 7)+]` has maximal positive `Step`!
        simp only [stepClauses, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_map] at hcSt
        rcases hcSt with ⟨ρ, hρ⟩ | ⟨w, _, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
          rcases hρ with rfl | rfl
          · -- Positive literal `Step(mL ρ, θC 7)+`
            have hA : A = .step ((mL ρ).subst θC) (θC 7) := by
              obtain ⟨L, hL, hp, hA⟩ := mem_pos hCmax.1
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
              rcases hL with rfl | rfl
              · simp at hp
              · simpa [EFOAtom.subst, BPat.subst, pV] using hA.symm
            subst hA
            -- Match D₀ having maximal negative `Step((mL ρ).subst θC, θC 7)-`:
            rcases hD₀ with ((hdEq | hdSt) | hdRe) | hdSep
            · exfalso
              obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1
              obtain ⟨a, b, hab⟩ := eqClauses_all_eq hdEq hL
              rw [hab] at hA; simp [EFOAtom.subst] at hA
            · simp only [stepClauses, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
                List.mem_map] at hdSt
              rcases hdSt with ⟨ρ', hρ'⟩ | ⟨w, hw, rfl⟩
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ'
                rcases hρ' with rfl | rfl
                · exfalso; obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
                  rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA
                · -- D₀ = `[Eq(7, mR ρ')+, Step(mL ρ', 7)-]`: must have `ρ' = ρ`, resolvent is TAUTOLOGY!
                  obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
                  rcases hL with rfl | rfl
                  · simp at hp
                  · simp only [EFOAtom.subst, BPat.subst, pV, EFAtom.step.injEq] at hA
                    obtain ⟨hml, h7⟩ := hA
                    have hρeq : ρ' = ρ := by
                      by_contra hne
                      exact BPat.clash_sound _ _ θD θC (check_mL_clash ρ' ρ hne) hml
                    subst hρeq
                    have hmr : (mR ρ').subst θD = (mR ρ').subst θC :=
                      BPat.subst_congr θD θC (mR ρ') fun x hx =>
                        BPat.subst_eq_vars θD θC (mL ρ') hml x (mR_occurs_imp_mL ρ' x hx)
                    apply taut_or (.eq (θC 7) ((mR ρ').subst θC))
                    · refine Multiset.mem_add.mpr (Or.inr ?_)
                      refine (Multiset.mem_erase_of_ne (by simp)).mpr ?_
                      simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV, h7, hmr]
                    · refine Multiset.mem_add.mpr (Or.inl ?_)
                      refine (Multiset.mem_erase_of_ne (by simp)).mpr ?_
                      simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV]
              · -- D₀ = complement `¬Step(w, _)`: impossible because `w ∈ complementW` clashes with `mL ρ`!
                exfalso
                obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1
                simp only [List.mem_singleton] at hL; subst hL
                simp only [EFOAtom.subst, EFAtom.step.injEq] at hA
                have hmw : w.matches ((mL ρ).subst θC) = true :=
                  (WPat.matches_iff_subst w 0 _).mpr ⟨θD, hA.1⟩
                have hnone := (matches_complementW_iff _ _).mpr ⟨w, hw, hmw⟩
                have hfalse := hnone (WPat.ofBPat (mL ρ)) (List.mem_map.mpr ⟨ρ, List.mem_finRange ρ, rfl⟩)
                have htrue := matches_ofBPat_of_subst (mL ρ) θC
                simp [htrue] at hfalse
            · -- D₀ ∈ reachClauses: every `Step` is strictly below `Reach`!
              exfalso
              simp only [reachClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                List.mem_map] at hdRe
              rcases hdRe with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨w, _, rfl⟩
              · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
                rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA
              · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
                rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA
              · exact hDmax.2 ⟨.reach (θD 0) (.pair (.pair .leaf (θD 2)) (.pair .leaf (θD 1))), true⟩
                  (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
                  (lit_lt_of_atom_gt (lpo_reach_gt_step _ _ _ _))
              · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
                rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA
              · exact hDmax.2 ⟨.reach (θD 0) (.pair (.pair .leaf (θD 2)) (.pair .leaf (θD 1))), false⟩
                  (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
                  (lit_lt_of_atom_gt (lpo_reach_gt_step _ _ _ _))
              · exact hDmax.2 ⟨.reach (θD 0) (.pair (.pair .leaf (θD 2)) (.pair (.pair .leaf (θD 1)) (θD 3))), true⟩
                  (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
                  (lit_lt_of_atom_gt (lpo_reach_gt_step _ _ _ _))
              · obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
                rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA
              · exact hDmax.2 ⟨.reach (θD 0) (.pair (.pair .leaf (θD 2)) (.pair (.pair .leaf (θD 1)) (θD 3))), false⟩
                  (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
                  (lit_lt_of_atom_gt (lpo_reach_gt_step _ _ _ _))
              · obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1; simp at hL; subst hL; simp [EFOAtom.subst] at hA
            · exfalso
              simp only [sepClauses, List.mem_cons, List.not_mem_nil, or_false] at hdSep
              rcases hdSep with rfl | rfl <;> (obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL; rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA)
          · -- Second step clause: positive `Eq` strictly below negative `Step`!
            exfalso
            obtain ⟨L, hL, hp, hA⟩ := mem_pos hCmax.1; simp at hL
            rcases hL with rfl | rfl
            · simp only [EFOAtom.subst, BPat.subst, pV] at hA; subst hA
              exact hCmax.2 ⟨.step ((mL ρ).subst θC) (θC 7), false⟩
                (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
                (lit_lt_of_atom_gt (lpo_step_gt_eq _ _ _ _))
            · simp at hp
        · exfalso; obtain ⟨L, hL, hp, _⟩ := mem_pos hCmax.1; simp at hL; subst hL; simp at hp
      · -- C₀ ∈ reachClauses: only clauses 0 (tr0), 2 (step1), 5 (stepN) have maximal positive `Reach`!
        simp only [reachClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at hcRe
        rcases hcRe with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨w, _, rfl⟩
        · -- Reach tr0 positive: `Reach(θC 0, pair(leaf, θC 1))+`
          have hA : A = .reach (θC 0) (.pair .leaf (θC 1)) := by
            obtain ⟨L, hL, hp, hA⟩ := mem_pos hCmax.1; simp at hL
            rcases hL with rfl | rfl
            · simp at hp
            · simpa [EFOAtom.subst, BPat.subst, pV] using hA.symm
          subst hA
          -- Only reachClauses[1] has maximal negative `Reach(e, pair(leaf, e'))-`!
          rcases hD₀ with ((hdEq | hdSt) | hdRe) | hdSep
          · exfalso
            obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1
            obtain ⟨a, b, hab⟩ := eqClauses_all_eq hdEq hL
            rw [hab] at hA; simp [EFOAtom.subst] at hA
          · exfalso
            simp only [stepClauses, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
              List.mem_map] at hdSt
            rcases hdSt with ⟨ρ, hρ⟩ | ⟨w, _, rfl⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
              rcases hρ with rfl | rfl <;> (obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL; rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA)
            · obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1; simp at hL; subst hL; simp [EFOAtom.subst] at hA
          · simp only [reachClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_map] at hdRe
            rcases hdRe with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨w, hw, rfl⟩
            · exfalso; obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · -- reachClauses[1]: resolvent is `Eq(e, e')- ∨ Eq(e, e')+` -> TAUTOLOGY!
              obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl
              · simp at hp
              · simp only [EFOAtom.subst, BPat.subst, pV, EFAtom.reach.injEq, BTree.pair.injEq, true_and] at hA
                obtain ⟨h0, h1⟩ := hA
                apply taut_or (.eq (θC 0) (θC 1))
                · refine Multiset.mem_add.mpr (Or.inr ((Multiset.mem_erase_of_ne (by simp)).mpr ?_))
                  simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV, h0, h1]
                · refine Multiset.mem_add.mpr (Or.inl ((Multiset.mem_erase_of_ne (by simp)).mpr ?_))
                  simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV]
            · -- reachClauses[2]: negative `Reach(tr0)` strictly below positive `Reach(tr(..., tr0))`!
              exfalso
              exact hDmax.2 ⟨.reach (θD 0) (.pair (.pair .leaf (θD 2)) (.pair .leaf (θD 1))), true⟩
                (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
                (by
                  obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
                  rcases hL with rfl | rfl | rfl
                  · simp [EFOAtom.subst] at hA
                  · simp only [EFOAtom.subst, BPat.subst, pV, EFAtom.reach.injEq, BTree.pair.injEq, true_and] at hA
                    obtain ⟨h0, h1⟩ := hA
                    rw [← h0, ← h1]
                    exact lit_lt_of_atom_gt (lpo_reach_tr_gt_prev (θD 0) (θD 2) (.pair .leaf (θD 1)))
                  · simp at hp)
            · exfalso; obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl <;> simp [EFOAtom.subst, BPat.subst] at hp hA
            · exfalso; obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl | rfl <;> simp [EFOAtom.subst, BPat.subst] at hp hA
            · exfalso; obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl | rfl <;> simp [EFOAtom.subst, BPat.subst] at hp hA
            · exfalso; obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl <;> simp [EFOAtom.subst, BPat.subst] at hp hA
            · exfalso; obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl | rfl <;> simp [EFOAtom.subst, BPat.subst] at hp hA
            · -- Complement pattern clashes with `pair(leaf, θC 1)`!
              exfalso
              obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1; simp at hL; subst hL
              simp only [EFOAtom.subst, EFAtom.reach.injEq] at hA
              have hmw := (WPat.matches_iff_subst w 0 _).mpr ⟨θD, hA.2⟩
              have hnone := (matches_complementW_iff reachValidWPats _).mpr ⟨w, hw, hmw⟩
              have hfalse := hnone (.pair .leaf .any) (by simp [reachValidWPats])
              simp [WPat.matches] at hfalse
          · exfalso
            simp only [sepClauses, List.mem_cons, List.not_mem_nil, or_false] at hdSep
            rcases hdSep with rfl | rfl
            · exact hDmax.2 ⟨.sep (θD 0), true⟩
                (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
                (lit_lt_of_atom_gt (lpo_sep_gt_nonSep _ _ (by simp)))
            · exact hDmax.2 ⟨.sep (θD 0), false⟩
                (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
                (lit_lt_of_atom_gt (lpo_sep_gt_nonSep _ _ (by simp)))
        · -- reachClauses[1]: positive `Eq` strictly below negative `Reach`
          exfalso
          obtain ⟨L, hL, hp, hA⟩ := mem_pos hCmax.1; simp at hL
          rcases hL with rfl | rfl
          · simp only [EFOAtom.subst, BPat.subst, pV] at hA; subst hA
            exact hCmax.2 ⟨.reach (θC 0) (.pair .leaf (θC 1)), false⟩
              (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
              (lit_lt_of_atom_gt (lpo_reach_gt_eq _ _ _ _))
          · simp at hp
        · -- reachClauses[2]: maximal positive is `Reach(e, tr(s2, tr0(e')))+`
          have hA : A = .reach (θC 0) (.pair (.pair .leaf (θC 2)) (.pair .leaf (θC 1))) := by
            obtain ⟨L, hL, hp, hA⟩ := mem_pos hCmax.1; simp at hL
            rcases hL with rfl | rfl | rfl
            · simp at hp
            · simp at hp
            · simpa [EFOAtom.subst, BPat.subst, pV] using hA.symm
          subst hA
          -- Only reachClauses[3] and reachClauses[4] have maximal negative matching `tr(s2, tr0(e'))`!
          rcases hD₀ with ((hdEq | hdSt) | hdRe) | hdSep
          · exfalso
            obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1
            obtain ⟨a, b, hab⟩ := eqClauses_all_eq hdEq hL
            rw [hab] at hA; simp [EFOAtom.subst] at hA
          · exfalso
            simp only [stepClauses, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
              List.mem_map] at hdSt
            rcases hdSt with ⟨ρ, hρ⟩ | ⟨w, _, rfl⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
              rcases hρ with rfl | rfl <;> (obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL; rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA)
            · obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1; simp at hL; subst hL; simp [EFOAtom.subst] at hA
          · simp only [reachClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_map] at hdRe
            rcases hdRe with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨w, hw, rfl⟩
            · exfalso; obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · exfalso; obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl <;> simp [EFOAtom.subst, BPat.subst] at hp hA
            · exfalso; obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl | rfl <;> simp [EFOAtom.subst, BPat.subst] at hp hA
            · -- reachClauses[3]: resolvent has `Step(init(e'), s2)-` and `Step(init(e'), s2)+` -> TAUTOLOGY!
              obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl
              · simp at hp
              · simp only [EFOAtom.subst, BPat.subst, pV, EFAtom.reach.injEq, BTree.pair.injEq, true_and] at hA
                obtain ⟨h0, h2, h1⟩ := hA
                apply taut_or (.step (initTree c (θC 1)) (θC 2))
                · refine Multiset.mem_add.mpr (Or.inr ((Multiset.mem_erase_of_ne (by simp)).mpr ?_))
                  simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV, initPat_subst, h1, h2]
                · refine Multiset.mem_add.mpr (Or.inl ((Multiset.mem_erase_of_ne (by simp)).mpr ?_))
                  simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV, initPat_subst]
            · -- reachClauses[4]: resolvent has `Reach(e, tr0(e'))-` and `Reach(e, tr0(e'))+` -> TAUTOLOGY!
              obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl | rfl
              · simp [EFOAtom.subst] at hA
              · simp at hp
              · simp only [EFOAtom.subst, BPat.subst, pV, EFAtom.reach.injEq, BTree.pair.injEq, true_and] at hA
                obtain ⟨h0, h2, h1⟩ := hA
                apply taut_or (.reach (θC 0) (.pair .leaf (θC 1)))
                · refine Multiset.mem_add.mpr (Or.inr ((Multiset.mem_erase_of_ne (by simp)).mpr ?_))
                  simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV, h0, h1]
                · refine Multiset.mem_add.mpr (Or.inl ((Multiset.mem_erase_of_ne (by simp)).mpr ?_))
                  simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV]
            · -- reachClauses[5]: negative `Reach(prev)` strictly below positive `Reach(tr(_, prev))`!
              exfalso
              exact hDmax.2 ⟨.reach (θD 0) (.pair (.pair .leaf (θD 2)) (.pair (.pair .leaf (θD 1)) (θD 3))), true⟩
                (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
                (by
                  obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
                  rcases hL with rfl | rfl | rfl
                  · simp [EFOAtom.subst] at hA
                  · simp only [EFOAtom.subst, BPat.subst, pV, EFAtom.reach.injEq, BTree.pair.injEq, true_and] at hA
                    obtain ⟨h0, h1, h3⟩ := hA
                    rw [← h0, ← h1, ← h3]
                    exact lit_lt_of_atom_gt (lpo_reach_tr_gt_prev _ _ _)
                  · simp at hp)
            · exfalso; obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl <;> simp [EFOAtom.subst, BPat.subst] at hp hA
            · exfalso; obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl | rfl <;> simp [EFOAtom.subst, BPat.subst] at hp hA
            · exfalso
              obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1; simp at hL; subst hL
              simp only [EFOAtom.subst, EFAtom.reach.injEq] at hA
              have hmw := (WPat.matches_iff_subst w 0 _).mpr ⟨θD, hA.2⟩
              have hnone := (matches_complementW_iff reachValidWPats _).mpr ⟨w, hw, hmw⟩
              have hfalse := hnone (.pair (.pair .leaf .any) (.pair .leaf .any)) (by simp [reachValidWPats])
              simp [WPat.matches] at hfalse
          · exfalso
            simp only [sepClauses, List.mem_cons, List.not_mem_nil, or_false] at hdSep
            rcases hdSep with rfl | rfl
            · exact hDmax.2 ⟨.sep (θD 0), true⟩
                (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
                (lit_lt_of_atom_gt (lpo_sep_gt_nonSep _ _ (by simp)))
            · exact hDmax.2 ⟨.sep (θD 0), false⟩
                (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
                (lit_lt_of_atom_gt (lpo_sep_gt_nonSep _ _ (by simp)))
        · -- reachClauses[3]: positive `Step` strictly below negative `Reach`
          exfalso
          obtain ⟨L, hL, hp, hA⟩ := mem_pos hCmax.1; simp at hL
          rcases hL with rfl | rfl
          · simp only [EFOAtom.subst, BPat.subst, pV, initPat_subst] at hA; subst hA
            exact hCmax.2 ⟨.reach (θC 0) (.pair (.pair .leaf (θC 2)) (.pair .leaf (θC 1))), false⟩
              (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
              (lit_lt_of_atom_gt (lpo_reach_gt_step _ _ _ _))
          · simp at hp
        · -- reachClauses[4]: positive `Reach(tr0)` strictly below negative `Reach(tr(_, tr0))`
          exfalso
          obtain ⟨L, hL, hp, hA⟩ := mem_pos hCmax.1; simp at hL
          rcases hL with rfl | rfl | rfl
          · simp at hp
          · simp only [EFOAtom.subst, BPat.subst, pV] at hA; subst hA
            exact hCmax.2 ⟨.reach (θC 0) (.pair (.pair .leaf (θC 2)) (.pair .leaf (θC 1))), false⟩
              (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
              (lit_lt_of_atom_gt (lpo_reach_tr_gt_prev (θC 0) (θC 2) (.pair .leaf (θC 1))))
          · simp at hp
        · -- reachClauses[5]: maximal positive is `Reach(e, tr(s2, tr(s1, prev)))+`
          have hA : A = .reach (θC 0) (.pair (.pair .leaf (θC 2)) (.pair (.pair .leaf (θC 1)) (θC 3))) := by
            obtain ⟨L, hL, hp, hA⟩ := mem_pos hCmax.1; simp at hL
            rcases hL with rfl | rfl | rfl
            · simp at hp
            · simp at hp
            · simpa [EFOAtom.subst, BPat.subst, pV] using hA.symm
          subst hA
          rcases hD₀ with ((hdEq | hdSt) | hdRe) | hdSep
          · exfalso
            obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1
            obtain ⟨a, b, hab⟩ := eqClauses_all_eq hdEq hL
            rw [hab] at hA; simp [EFOAtom.subst] at hA
          · exfalso
            simp only [stepClauses, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
              List.mem_map] at hdSt
            rcases hdSt with ⟨ρ, hρ⟩ | ⟨w, _, rfl⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
              rcases hρ with rfl | rfl <;> (obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL; rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA)
            · obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1; simp at hL; subst hL; simp [EFOAtom.subst] at hA
          · simp only [reachClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_map] at hdRe
            rcases hdRe with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨w, hw, rfl⟩
            · exfalso; obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · exfalso; obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl <;> simp [EFOAtom.subst, BPat.subst] at hp hA
            · exfalso; obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl | rfl <;> simp [EFOAtom.subst, BPat.subst] at hp hA
            · exfalso; obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl <;> simp [EFOAtom.subst, BPat.subst] at hp hA
            · exfalso; obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl | rfl <;> simp [EFOAtom.subst, BPat.subst] at hp hA
            · exfalso
              exact hDmax.2 ⟨.reach (θD 0) (.pair (.pair .leaf (θD 2)) (.pair (.pair .leaf (θD 1)) (θD 3))), true⟩
                (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
                (by
                  obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
                  rcases hL with rfl | rfl | rfl
                  · simp [EFOAtom.subst] at hA
                  · simp only [EFOAtom.subst, BPat.subst, pV, EFAtom.reach.injEq, BTree.pair.injEq, true_and] at hA
                    obtain ⟨h0, h1, h3⟩ := hA
                    rw [← h0, ← h1, ← h3]
                    exact lit_lt_of_atom_gt (lpo_reach_tr_gt_prev _ _ _)
                  · simp at hp)
            · -- reachClauses[6]: resolvent has `Step(s1, s2)-` and `Step(s1, s2)+` -> TAUTOLOGY!
              obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl
              · simp at hp
              · simp only [EFOAtom.subst, BPat.subst, pV, EFAtom.reach.injEq, BTree.pair.injEq, true_and] at hA
                obtain ⟨h0, h2, h1, h3⟩ := hA
                apply taut_or (.step (θC 1) (θC 2))
                · refine Multiset.mem_add.mpr (Or.inr ((Multiset.mem_erase_of_ne (by simp)).mpr ?_))
                  simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV, h1, h2]
                · refine Multiset.mem_add.mpr (Or.inl ((Multiset.mem_erase_of_ne (by simp)).mpr ?_))
                  simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV]
            · -- reachClauses[7]: resolvent has `Reach(e, tr(s1, prev))-` and `+` -> TAUTOLOGY!
              obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl | rfl
              · simp [EFOAtom.subst] at hA
              · simp at hp
              · simp only [EFOAtom.subst, BPat.subst, pV, EFAtom.reach.injEq, BTree.pair.injEq, true_and] at hA
                obtain ⟨h0, h2, h1, h3⟩ := hA
                apply taut_or (.reach (θC 0) (.pair (.pair .leaf (θC 1)) (θC 3)))
                · refine Multiset.mem_add.mpr (Or.inr ((Multiset.mem_erase_of_ne (by simp)).mpr ?_))
                  simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV, h0, h1, h3]
                · refine Multiset.mem_add.mpr (Or.inl ((Multiset.mem_erase_of_ne (by simp)).mpr ?_))
                  simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV]
            · exfalso
              obtain ⟨L, hL, _, hA⟩ := mem_neg hDmax.1; simp at hL; subst hL
              simp only [EFOAtom.subst, EFAtom.reach.injEq] at hA
              have hmw := (WPat.matches_iff_subst w 0 _).mpr ⟨θD, hA.2⟩
              have hnone := (matches_complementW_iff reachValidWPats _).mpr ⟨w, hw, hmw⟩
              have hfalse := hnone (.pair (.pair .leaf .any) (.pair (.pair .leaf .any) .any)) (by simp [reachValidWPats])
              simp [WPat.matches] at hfalse
          · exfalso
            simp only [sepClauses, List.mem_cons, List.not_mem_nil, or_false] at hdSep
            rcases hdSep with rfl | rfl
            · exact hDmax.2 ⟨.sep (θD 0), true⟩
                (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
                (lit_lt_of_atom_gt (lpo_sep_gt_nonSep _ _ (by simp)))
            · exact hDmax.2 ⟨.sep (θD 0), false⟩
                (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
                (lit_lt_of_atom_gt (lpo_sep_gt_nonSep _ _ (by simp)))
        · -- reachClauses[6]: positive `Step` strictly below negative `Reach`
          exfalso
          obtain ⟨L, hL, hp, hA⟩ := mem_pos hCmax.1; simp at hL
          rcases hL with rfl | rfl
          · simp only [EFOAtom.subst, BPat.subst, pV] at hA; subst hA
            exact hCmax.2 ⟨.reach (θC 0) (.pair (.pair .leaf (θC 2)) (.pair (.pair .leaf (θC 1)) (θC 3))), false⟩
              (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
              (lit_lt_of_atom_gt (lpo_reach_gt_step _ _ _ _))
          · simp at hp
        · -- reachClauses[7]: positive `Reach(prev)` strictly below negative `Reach(tr(_, prev))`
          exfalso
          obtain ⟨L, hL, hp, hA⟩ := mem_pos hCmax.1; simp at hL
          rcases hL with rfl | rfl | rfl
          · simp at hp
          · simp only [EFOAtom.subst, BPat.subst, pV] at hA; subst hA
            exact hCmax.2 ⟨.reach (θC 0) (.pair (.pair .leaf (θC 2)) (.pair (.pair .leaf (θC 1)) (θC 3))), false⟩
              (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV])
              (lit_lt_of_atom_gt (lpo_reach_tr_gt_prev _ _ _))
          · simp at hp
        · exfalso; obtain ⟨L, hL, hp, _⟩ := mem_pos hCmax.1; simp at hL; subst hL; simp at hp
      · -- **THE CRITICAL RESOLVENT**: C₀ ∈ sepClauses (`C1`), D₀ ∈ sepClauses (`C2`)!
        simp only [sepClauses, List.mem_cons, List.not_mem_nil, or_false] at hcSep
        rcases hcSep with rfl | rfl
        · have hA : A = .sep (θC 0) := by
            obtain ⟨L, hL, hp, hA⟩ := mem_pos hCmax.1; simp at hL
            rcases hL with rfl | rfl
            · simp at hp
            · simpa [EFOAtom.subst, BPat.subst, pV] using hA.symm
          subst hA
          -- D₀ must have `Sep(θC 0)-`, which ONLY occurs in `sepClauses[1]` (`C2`)!
          rcases hD₀ with hDcomp | hdSep
          · exfalso
            have hDmem : D₀.subst θD ∈ EFGnd (efCompList c) :=
              ⟨D₀, by simp only [efCompList, List.mem_append]; exact hDcomp, θD, rfl⟩
            exact comp_no_sep c hDmem ⟨.sep (θC 0), false⟩ hDmax.1 (θC 0) rfl
          · simp only [sepClauses, List.mem_cons, List.not_mem_nil, or_false] at hdSep
            rcases hdSep with rfl | rfl
            · exfalso; obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl <;> simp [EFOAtom.subst] at hp hA
            · -- D₀ = C2, and `θD 0 = θC 0`!
              obtain ⟨L, hL, hp, hA⟩ := mem_neg hDmax.1; simp at hL
              rcases hL with rfl | rfl
              · simp [EFOAtom.subst] at hA
              · simp only [EFOAtom.subst, BPat.subst, pV, EFAtom.sep.injEq] at hA
                -- Every clause of `EFGnd (efCompList c)` is strictly below `C2.subst θD`!
                right
                refine ⟨⟨_, by simp [sepClauses], θC, rfl⟩, ⟨_, by simp [sepClauses], θD, rfl⟩, ?_⟩
                constructor
                · intro F hF
                  refine efClauseLt_of_lt (M := ⟨.sep (θD 0), false⟩)
                    (by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV]) ?_
                  intro L hL
                  exact lit_lt_of_atom_gt (lpo_sep_gt_nonSep (θD 0) L.atom (comp_no_sep c hF L hL))
                · refine ⟨θC 0, θC 1, θD 1, ?_, ?_⟩
                  · refine Multiset.mem_add.mpr (Or.inl ((Multiset.mem_erase_of_ne (by simp)).mpr ?_))
                    simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV, BPat.ofTree_subst, tr]
                  · refine Multiset.mem_add.mpr (Or.inr ((Multiset.mem_erase_of_ne (by simp)).mpr ?_))
                    simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV, BPat.ofTree_subst, tr, hA]
        · exfalso; obtain ⟨L, hL, hp, _⟩ := mem_pos hCmax.1; simp at hL
          rcases hL with rfl | rfl <;> simp at hp

/-- Every inference between two clauses of `EFGnd (efCompList c)` is a **syntactic tautology**! -/
theorem ef_comp_inferences_taut (c : Code) :
    ∀ C ∈ EFGnd (efCompList c), ∀ D ∈ EFGnd (efCompList c), ∀ E,
      OrdResInf C D E → ∃ A : EFAtom, ⟨A, true⟩ ∈ E ∧ ⟨A, false⟩ ∈ E := by
  intro C hC D hD E hinf
  have hC' : C ∈ EFGnd (efClauseList c) := by
    obtain ⟨C₀, hC₀, θ, rfl⟩ := hC; exact ⟨C₀, List.mem_append_left _ hC₀, θ, rfl⟩
  have hD' : D ∈ EFGnd (efClauseList c) := by
    obtain ⟨D₀, hD₀, θ, rfl⟩ := hD; exact ⟨D₀, List.mem_append_left _ hD₀, θ, rfl⟩
  rcases ef_inference_shape c C D E hC' hD' hinf with htaut | ⟨hCsep, _, _⟩
  · exact htaut
  · exfalso
    obtain ⟨C₀, hC₀, θ, hCeq⟩ := hCsep
    simp only [sepClauses, List.mem_cons, List.not_mem_nil, or_false] at hC₀
    rcases hC₀ with rfl | rfl
    · have hmem : ⟨.sep (θ 0), true⟩ ∈ C := by
        rw [hCeq]; simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV]
      exact comp_no_sep c hC ⟨.sep (θ 0), true⟩ hmem (θ 0) rfl
    · have hmem : ⟨.sep (θ 0), false⟩ ∈ C := by
        rw [hCeq]; simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV]
      exact comp_no_sep c hC ⟨.sep (θ 0), false⟩ hmem (θ 0) rfl

/-- The only semantic obligation left after classifying the inferences. -/
def TerminalExclusion (c : Code) : Prop :=
  ∀ e p q : BTree, EFEntails (EFGnd (efCompList c))
    ([⟨.reach e (tr (cR .halt [0]) p), false⟩,
      ⟨.reach e (tr (cR .halt [1]) q), false⟩] : List EFLit)

/-- Local evidence about the interpretation of a computation trace.
Neither ordering nor saturation occurs in these obligations. -/
structure TraceSoundness (c : Code) : Prop where
  read : ∀ I : EFInterp, (∀ F ∈ EFGnd (efCompList c), I.holds F) →
    ∀ e t, I.reachI (I.eval e) (I.eval t) → ValidTr c e t
  run : ∀ e s prev, ValidTr c e (tr s prev) → MRun (initTree c e) s

theorem trace_soundness (c : Code) : TraceSoundness c where
  read I h e t := (reach_iff_of_models c I h e t).mp
  run e s prev h := validTr_imp_mrun c e _ h s prev rfl

theorem TraceSoundness.terminal_exclusion {c : Code} (cert : TraceSoundness c) :
    TerminalExclusion c := by
  intro e prev0 prev1 I hI
  by_cases h0 : I.reachI (I.eval e) (I.eval (tr (cR .halt [0]) prev0))
  · refine ⟨⟨.reach e (tr (cR .halt [1]) prev1), false⟩, by simp, ?_⟩
    simp only [EFInterp.holdsLit, Bool.false_eq_true, ite_false, EFInterp.holdsAtom]
    intro h1
    have hv0 := cert.read I hI e _ h0
    have hv1 := cert.read I hI e _ h1
    have hr0 := cert.run e _ _ hv0
    have hr1 := cert.run e _ _ hv1
    exact cR_halt_ne (det_terminal hr0 (no_succ_halt [0]) hr1 (no_succ_halt [1]))
  · exact ⟨⟨.reach e (tr (cR .halt [0]) prev0), false⟩, by simp, by
      simpa [EFInterp.holdsLit, EFInterp.holdsAtom] using h0⟩

theorem saturated_of_terminal_exclusion (c : Code) (exclude : TerminalExclusion c) :
    OrdResBGSaturated (EFGnd (efClauseList c)) := by
  intro C D E hC hD hinf
  rcases ef_inference_shape c C D E hC hD hinf with ⟨A, hp, hn⟩ | ⟨_, _, below, e, p, q, h₀, h₁⟩
  · exact taut_redundant A hp hn
  · intro I hI
    have comp : ∀ F ∈ EFGnd (efCompList c), I.holds F := by
      intro F hF
      apply hI F
      refine ⟨?_, below F hF⟩
      obtain ⟨row, hrow, θ, rfl⟩ := hF
      exact ⟨row, List.mem_append_left _ hrow, θ, rfl⟩
    obtain ⟨L, member, truth⟩ := exclude e p q I comp
    refine ⟨L, ?_, truth⟩
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact h₀
    · exact h₁

theorem ef_saturated (c : Code) : OrdResBGSaturated (EFGnd (efClauseList c)) :=
  saturated_of_terminal_exclusion c (trace_soundness c).terminal_exclusion

#print axioms ef_inference_shape
#print axioms saturated_of_terminal_exclusion

/-! ==========================================================================
    SECTION 7: UNIVERSAL CODE, MODEL EXISTENCE, AND NO COMPUTABLE MODEL
    ========================================================================== -/

/-- Universal diagonal partial recursive function `U(e) = φ_e(e)`. -/
def U (e : ℕ) : Part ℕ := Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) e

theorem U_partrec : Partrec U :=
  Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) Computable.id

theorem exists_cU : ∃ c : Code, ∀ e, c.eval [e] = (fun n => [n]) <$> U e := by
  obtain ⟨c, hc⟩ := Code.exists_code (Nat.Partrec'.part_iff₁.mpr U_partrec)
  exact ⟨c, fun e => hc ⟨[e], rfl⟩⟩

theorem halts_of_U {c : Code} (hc : ∀ e, c.eval [e] = (fun n => [n]) <$> U e) {e n : ℕ}
    (h : n ∈ U e) : MRun (initTree c (bNum e)) (cR .halt [n]) := by
  rw [initTree_bNum]
  apply halt_sim c [e] [n]
  rw [stepNormal_eval, hc]
  exact Part.mem_map _ (Part.mem_map _ h)

theorem U_inseparable :
    ¬ ∃ S : ℕ → Prop, ComputablePred S ∧ (∀ e, 0 ∈ U e → S e) ∧ (∀ e, 1 ∈ U e → ¬ S e) := by
  rintro ⟨S, hS, hA, hB⟩
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp hS
  let h : ℕ → ℕ := fun x => if f x = true then 1 else 0
  have hh : Computable h :=
    Computable.cond hf (Computable.const 1) (Computable.const 0) |>.of_eq (fun x => by
      simp only [h]; cases f x <;> rfl)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hh.partrec)
  let e₀ := Encodable.encode c
  have hU : U e₀ = c.eval e₀ := by simp [U, e₀, Denumerable.ofNat_encode]
  have hval : h e₀ ∈ U e₀ := by rw [hU, hc]; exact Part.mem_some _
  by_cases hfe : f e₀ = true
  · exact hB e₀ (by simpa [h, hfe] using hval) hfe
  · exact hfe (hA e₀ (by simpa [h, hfe] using hval))

/-- The intended Herbrand model of `efClauseList c`. -/
def stdEFModel (c : Code) : EFInterp where
  D := BTree
  leafI := .leaf
  pairI := BTree.pair
  eqI := fun a b => a = b
  stepI := MStep
  reachI := ValidTr c
  sepI := fun e => ∃ prev, ValidTr c e (tr (cR .halt [0]) prev)

theorem stdEFModel_eval (c : Code) : ∀ t : BTree, (stdEFModel c).eval t = t
  | .leaf => rfl
  | .pair a b => by simp only [EFInterp.eval, stdEFModel_eval c a, stdEFModel_eval c b]; rfl

theorem stdEFModel_holdsLit_pos (c : Code) (a : EFAtom) :
    (stdEFModel c).holdsLit ⟨a, true⟩ ↔ (stdEFModel c).holdsAtom a := by
  simp [EFInterp.holdsLit]

theorem stdEFModel_holdsLit_neg (c : Code) (a : EFAtom) :
    (stdEFModel c).holdsLit ⟨a, false⟩ ↔ ¬ (stdEFModel c).holdsAtom a := by
  simp [EFInterp.holdsLit]

theorem stdEFModel_holdsAtom_eq (c : Code) (a b : BTree) :
    (stdEFModel c).holdsAtom (.eq a b) ↔ a = b := by
  simp only [EFInterp.holdsAtom, stdEFModel_eval]; rfl

theorem stdEFModel_holdsAtom_step (c : Code) (a b : BTree) :
    (stdEFModel c).holdsAtom (.step a b) ↔ MStep a b := by
  simp only [EFInterp.holdsAtom, stdEFModel_eval]; rfl

theorem stdEFModel_holdsAtom_reach (c : Code) (e t : BTree) :
    (stdEFModel c).holdsAtom (.reach e t) ↔ ValidTr c e t := by
  simp only [EFInterp.holdsAtom, stdEFModel_eval]; rfl

theorem stdEFModel_holdsAtom_sep (c : Code) (e : BTree) :
    (stdEFModel c).holdsAtom (.sep e) ↔ ∃ prev, ValidTr c e (tr (cR .halt [0]) prev) := by
  simp only [EFInterp.holdsAtom, stdEFModel_eval]; rfl

theorem stdEFModel_holds_gnd (c : Code) : ∀ C ∈ EFGnd (efClauseList c), (stdEFModel c).holds C := by
  rintro C ⟨C₀, hC₀, θ, rfl⟩
  simp only [efClauseList, efCompList, List.mem_append] at hC₀
  rcases hC₀ with ((h1 | h2) | h3) | h4
  · simp only [eqClauses, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨.eq .leaf .leaf, true⟩, by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst],
        (stdEFModel_holdsLit_pos c _).mpr ((stdEFModel_holdsAtom_eq c _ _).mpr rfl)⟩
    · exact ⟨⟨.eq .leaf (.pair (θ 0) (θ 1)), false⟩,
        by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
        (stdEFModel_holdsLit_neg c _).mpr (by rw [stdEFModel_holdsAtom_eq]; simp)⟩
    · exact ⟨⟨.eq (.pair (θ 0) (θ 1)) .leaf, false⟩,
        by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
        (stdEFModel_holdsLit_neg c _).mpr (by rw [stdEFModel_holdsAtom_eq]; simp)⟩
    · by_cases ha : θ 0 = θ 2
      · by_cases hb : θ 1 = θ 3
        · exact ⟨⟨.eq (.pair (θ 0) (θ 1)) (.pair (θ 2) (θ 3)), true⟩,
            by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
            (stdEFModel_holdsLit_pos c _).mpr ((stdEFModel_holdsAtom_eq c _ _).mpr (by simp [ha, hb]))⟩
        · exact ⟨⟨.eq (θ 1) (θ 3), false⟩,
            by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
            (stdEFModel_holdsLit_neg c _).mpr (by rw [stdEFModel_holdsAtom_eq]; exact hb)⟩
      · exact ⟨⟨.eq (θ 0) (θ 2), false⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
          (stdEFModel_holdsLit_neg c _).mpr (by rw [stdEFModel_holdsAtom_eq]; exact ha)⟩
    · by_cases ha : θ 0 = θ 2
      · exact ⟨⟨.eq (θ 0) (θ 2), true⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
          (stdEFModel_holdsLit_pos c _).mpr ((stdEFModel_holdsAtom_eq c _ _).mpr ha)⟩
      · exact ⟨⟨.eq (.pair (θ 0) (θ 1)) (.pair (θ 2) (θ 3)), false⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
          (stdEFModel_holdsLit_neg c _).mpr (by rw [stdEFModel_holdsAtom_eq]; simp [ha])⟩
    · by_cases hb : θ 1 = θ 3
      · exact ⟨⟨.eq (θ 1) (θ 3), true⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
          (stdEFModel_holdsLit_pos c _).mpr ((stdEFModel_holdsAtom_eq c _ _).mpr hb)⟩
      · exact ⟨⟨.eq (.pair (θ 0) (θ 1)) (.pair (θ 2) (θ 3)), false⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
          (stdEFModel_holdsLit_neg c _).mpr (by rw [stdEFModel_holdsAtom_eq]; simp [hb])⟩
  · simp only [stepClauses, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map] at h2
    rcases h2 with ⟨ρ, hρ⟩ | ⟨w, hw, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl
      · by_cases h7 : θ 7 = (mR ρ).subst θ
        · exact ⟨⟨.step ((mL ρ).subst θ) (θ 7), true⟩,
            by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
            (stdEFModel_holdsLit_pos c _).mpr ((stdEFModel_holdsAtom_step c _ _).mpr ⟨ρ, θ, rfl, h7⟩)⟩
        · exact ⟨⟨.eq (θ 7) ((mR ρ).subst θ), false⟩,
            by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
            (stdEFModel_holdsLit_neg c _).mpr (by rw [stdEFModel_holdsAtom_eq]; exact h7)⟩
      · by_cases h7 : θ 7 = (mR ρ).subst θ
        · exact ⟨⟨.eq (θ 7) ((mR ρ).subst θ), true⟩,
            by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
            (stdEFModel_holdsLit_pos c _).mpr ((stdEFModel_holdsAtom_eq c _ _).mpr h7)⟩
        · refine ⟨⟨.step ((mL ρ).subst θ) (θ 7), false⟩,
            by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
            (stdEFModel_holdsLit_neg c _).mpr ?_⟩
          rw [stdEFModel_holdsAtom_step]
          intro hst
          exact h7 (mstep_det hst ⟨ρ, θ, rfl, rfl⟩)
    · refine ⟨⟨.step ((w.toBPat 0).1.subst θ) (θ (w.toBPat 0).2), false⟩,
        by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
        (stdEFModel_holdsLit_neg c _).mpr ?_⟩
      rw [stdEFModel_holdsAtom_step]
      rintro ⟨ρ, θ', heq, -⟩
      have hmw := (WPat.matches_iff_subst w 0 _).mpr ⟨θ, heq⟩
      have hnone := (matches_complementW_iff _ _).mpr ⟨w, hw, hmw⟩
      have hfalse := hnone (WPat.ofBPat (mL ρ)) (List.mem_map.mpr ⟨ρ, List.mem_finRange ρ, rfl⟩)
      have htrue := matches_ofBPat_of_subst (mL ρ) θ'
      simp [htrue] at hfalse
  · simp only [reachClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at h3
    rcases h3 with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨w, hw, rfl⟩
    · by_cases he : θ 0 = θ 1
      · exact ⟨⟨.reach (θ 0) (.pair .leaf (θ 1)), true⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
          (stdEFModel_holdsLit_pos c _).mpr ((stdEFModel_holdsAtom_reach c _ _).mpr (by simp [ValidTr, he]))⟩
      · exact ⟨⟨.eq (θ 0) (θ 1), false⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
          (stdEFModel_holdsLit_neg c _).mpr (by rw [stdEFModel_holdsAtom_eq]; exact he)⟩
    · by_cases he : θ 0 = θ 1
      · exact ⟨⟨.eq (θ 0) (θ 1), true⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
          (stdEFModel_holdsLit_pos c _).mpr ((stdEFModel_holdsAtom_eq c _ _).mpr he)⟩
      · exact ⟨⟨.reach (θ 0) (.pair .leaf (θ 1)), false⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
          (stdEFModel_holdsLit_neg c _).mpr (by rw [stdEFModel_holdsAtom_reach]; simp [ValidTr, he])⟩
    · by_cases hst : MStep (initTree c (θ 1)) (θ 2)
      · by_cases he : θ 0 = θ 1
        · exact ⟨⟨.reach (θ 0) (.pair (.pair .leaf (θ 2)) (.pair .leaf (θ 1))), true⟩,
            by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
            (stdEFModel_holdsLit_pos c _).mpr ((stdEFModel_holdsAtom_reach c _ _).mpr (by simp [ValidTr, hst, he]))⟩
        · exact ⟨⟨.reach (θ 0) (.pair .leaf (θ 1)), false⟩,
            by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
            (stdEFModel_holdsLit_neg c _).mpr (by rw [stdEFModel_holdsAtom_reach]; simp [ValidTr, he])⟩
      · exact ⟨⟨.step (initTree c (θ 1)) (θ 2), false⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV, initPat_subst],
          (stdEFModel_holdsLit_neg c _).mpr (by rw [stdEFModel_holdsAtom_step]; exact hst)⟩
    · by_cases hst : MStep (initTree c (θ 1)) (θ 2)
      · exact ⟨⟨.step (initTree c (θ 1)) (θ 2), true⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV, initPat_subst],
          (stdEFModel_holdsLit_pos c _).mpr ((stdEFModel_holdsAtom_step c _ _).mpr hst)⟩
      · exact ⟨⟨.reach (θ 0) (.pair (.pair .leaf (θ 2)) (.pair .leaf (θ 1))), false⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
          (stdEFModel_holdsLit_neg c _).mpr (by rw [stdEFModel_holdsAtom_reach]; simp [ValidTr, hst])⟩
    · by_cases he : θ 0 = θ 1
      · exact ⟨⟨.reach (θ 0) (.pair .leaf (θ 1)), true⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
          (stdEFModel_holdsLit_pos c _).mpr ((stdEFModel_holdsAtom_reach c _ _).mpr (by simp [ValidTr, he]))⟩
      · exact ⟨⟨.reach (θ 0) (.pair (.pair .leaf (θ 2)) (.pair .leaf (θ 1))), false⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
          (stdEFModel_holdsLit_neg c _).mpr (by rw [stdEFModel_holdsAtom_reach]; simp [ValidTr, he])⟩
    · by_cases hst : MStep (θ 1) (θ 2)
      · by_cases hv : ValidTr c (θ 0) (.pair (.pair .leaf (θ 1)) (θ 3))
        · exact ⟨⟨.reach (θ 0) (.pair (.pair .leaf (θ 2)) (.pair (.pair .leaf (θ 1)) (θ 3))), true⟩,
            by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
            (stdEFModel_holdsLit_pos c _).mpr ((stdEFModel_holdsAtom_reach c _ _).mpr (by simp [ValidTr, hst, hv]))⟩
        · exact ⟨⟨.reach (θ 0) (.pair (.pair .leaf (θ 1)) (θ 3)), false⟩,
            by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
            (stdEFModel_holdsLit_neg c _).mpr (by rw [stdEFModel_holdsAtom_reach]; exact hv)⟩
      · exact ⟨⟨.step (θ 1) (θ 2), false⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
          (stdEFModel_holdsLit_neg c _).mpr (by rw [stdEFModel_holdsAtom_step]; exact hst)⟩
    · by_cases hst : MStep (θ 1) (θ 2)
      · exact ⟨⟨.step (θ 1) (θ 2), true⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
          (stdEFModel_holdsLit_pos c _).mpr ((stdEFModel_holdsAtom_step c _ _).mpr hst)⟩
      · exact ⟨⟨.reach (θ 0) (.pair (.pair .leaf (θ 2)) (.pair (.pair .leaf (θ 1)) (θ 3))), false⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
          (stdEFModel_holdsLit_neg c _).mpr (by rw [stdEFModel_holdsAtom_reach]; simp [ValidTr, hst])⟩
    · by_cases hv : ValidTr c (θ 0) (.pair (.pair .leaf (θ 1)) (θ 3))
      · exact ⟨⟨.reach (θ 0) (.pair (.pair .leaf (θ 1)) (θ 3)), true⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
          (stdEFModel_holdsLit_pos c _).mpr ((stdEFModel_holdsAtom_reach c _ _).mpr hv)⟩
      · exact ⟨⟨.reach (θ 0) (.pair (.pair .leaf (θ 2)) (.pair (.pair .leaf (θ 1)) (θ 3))), false⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
          (stdEFModel_holdsLit_neg c _).mpr (by rw [stdEFModel_holdsAtom_reach]; simp [ValidTr, hv])⟩
    · refine ⟨⟨.reach (θ (w.toBPat 0).2) ((w.toBPat 0).1.subst θ), false⟩,
        by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
        (stdEFModel_holdsLit_neg c _).mpr ?_⟩
      rw [stdEFModel_holdsAtom_reach]
      intro hv
      have hmw := (WPat.matches_iff_subst w 0 _).mpr ⟨θ, rfl⟩
      have hnone := (matches_complementW_iff reachValidWPats _).mpr ⟨w, hw, hmw⟩
      generalize (w.toBPat 0).1.subst θ = t at hv hnone
      cases t with
      | leaf => simp [ValidTr] at hv
      | pair a b =>
          cases a with
          | leaf =>
              have := hnone (.pair .leaf .any) (by simp [reachValidWPats])
              simp [WPat.matches] at this
          | pair a1 s2 =>
              cases a1 with
              | pair _ _ => simp [ValidTr] at hv
              | leaf =>
                  cases b with
                  | leaf => simp [ValidTr] at hv
                  | pair b1 b2 =>
                      cases b1 with
                      | leaf =>
                          have := hnone (.pair (.pair .leaf .any) (.pair .leaf .any)) (by simp [reachValidWPats])
                          simp [WPat.matches] at this
                      | pair c1 s1 =>
                          cases c1 with
                          | leaf =>
                              have := hnone (.pair (.pair .leaf .any) (.pair (.pair .leaf .any) .any)) (by simp [reachValidWPats])
                              simp [WPat.matches] at this
                          | pair _ _ => simp [ValidTr] at hv
  · simp only [sepClauses, List.mem_cons, List.not_mem_nil, or_false] at h4
    rcases h4 with rfl | rfl
    · by_cases h0 : ValidTr c (θ 0) (tr (cR .halt [0]) (θ 1))
      · exact ⟨⟨.sep (θ 0), true⟩, by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
          (stdEFModel_holdsLit_pos c _).mpr ((stdEFModel_holdsAtom_sep c _).mpr ⟨θ 1, h0⟩)⟩
      · exact ⟨⟨.reach (θ 0) (tr (cR .halt [0]) (θ 1)), false⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV, BPat.ofTree_subst, tr],
          (stdEFModel_holdsLit_neg c _).mpr (by rw [stdEFModel_holdsAtom_reach]; exact h0)⟩
    · by_cases h1 : ValidTr c (θ 0) (tr (cR .halt [1]) (θ 1))
      · refine ⟨⟨.sep (θ 0), false⟩, by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV],
          (stdEFModel_holdsLit_neg c _).mpr ?_⟩
        rw [stdEFModel_holdsAtom_sep]
        rintro ⟨prev0, h0⟩
        have hr0 := validTr_imp_mrun c (θ 0) _ h0 _ _ rfl
        have hr1 := validTr_imp_mrun c (θ 0) _ h1 _ _ rfl
        exact cR_halt_ne (det_terminal hr0 (no_succ_halt [0]) hr1 (no_succ_halt [1]))
      · exact ⟨⟨.reach (θ 0) (tr (cR .halt [1]) (θ 1)), false⟩,
          by simp [EFOClause.subst, EFOLit.subst, EFOAtom.subst, BPat.subst, pV, BPat.ofTree_subst, tr],
          (stdEFModel_holdsLit_neg c _).mpr (by rw [stdEFModel_holdsAtom_reach]; exact h1)⟩

theorem stdEFModel_modelsO (c : Code) : ∀ C ∈ efClauseList c, (stdEFModel c).modelsO C := by
  intro C hC
  exact (stdEFModel c).modelsO_of_ground (fun d => ⟨d, stdEFModel_eval c d⟩)
    (fun θ => stdEFModel_holds_gnd c _ ⟨C, hC, θ, rfl⟩)

/-- **Main Theorem (`eqfree_horn_saturated_no_computable_model`)**:
    There exists a finite list `N` of **equality-free Horn clauses** (zero equality symbol,
    at most one positive literal per clause, no selection) such that:
    1. Every clause of `N` is Horn;
    2. `EFGnd N` is saturated up to Bachmair–Ganzinger ground ordered-resolution redundancy
       under genuine LPO (`efLPOSpec`);
    3. `N` has a first-order model;
    4. In EVERY first-order model `I` of `N` (including non-Herbrand / non-standard models),
       `fun e => I.sepI (I.eval (bNum e))` is NOT computable (`¬ ComputablePred`), so NO
       computable model exists (for any `Primcodable I.D` with computable `pairI`, `I.sepI`
       cannot be `ComputablePred`)! -/
theorem eqfree_horn_saturated_no_computable_model :
    ∃ N : List EFOClause,
      (∀ C ∈ N, C.isHorn = true) ∧
      OrdResBGSaturated (EFGnd N) ∧
      (∃ I : EFInterp, ∀ C ∈ N, I.modelsO C) ∧
      (∀ I : EFInterp, (∀ C ∈ N, I.modelsO C) →
        ¬ ComputablePred (fun e => I.sepI (I.eval (bNum e)))) ∧
      (∀ I : EFInterp, (∀ C ∈ N, I.modelsO C) →
        ∀ [Primcodable I.D], Computable₂ I.pairI → ¬ ComputablePred I.sepI) := by
  obtain ⟨cU, hcU⟩ := exists_cU
  refine ⟨efClauseList cU, efClauseList_all_horn cU, ef_saturated cU,
    ⟨stdEFModel cU, stdEFModel_modelsO cU⟩, ?_, ?_⟩
  · -- Sep on numerals is not computable in ANY model `I`!
    intro I hI hcomp
    have hIgnd : ∀ C ∈ EFGnd (efClauseList cU), I.holds C := by
      rintro C ⟨C₀, hC₀, θ, rfl⟩
      exact I.holds_subst (hI C₀ hC₀) θ
    have hIcomp : ∀ C ∈ EFGnd (efCompList cU), I.holds C := by
      rintro C ⟨C₀, hC₀, θ, rfl⟩
      exact hIgnd _ ⟨C₀, List.mem_append_left _ hC₀, θ, rfl⟩
    apply U_inseparable
    refine ⟨fun e => I.sepI (I.eval (bNum e)), hcomp, ?_, ?_⟩
    · intro e h0
      have hrun := halts_of_U hcU h0
      have hne : cR .halt [0] ≠ initTree cU (bNum e) := by simp [cR, initTree, t0, t1]
      obtain ⟨prev, htr⟩ := mrun_imp_validTr cU (bNum e) hrun hne
      have hreach := (reach_iff_of_models cU I hIcomp (bNum e) _).mpr htr
      have hc1 : [⟨.reach (pV 0) (.pair (.pair .leaf (BPat.ofTree (cR .halt [0]))) (pV 1)), false⟩,
          ⟨.sep (pV 0), true⟩] ∈ efClauseList cU := by
        apply List.mem_append_right; simp [sepClauses]
      have hm := holds_pair hIgnd _ _ hc1 (sub7 (bNum e) prev .leaf .leaf .leaf .leaf .leaf)
      simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, sub7, BPat.ofTree_subst,
        EFInterp.holdsLit, EFInterp.holdsAtom, ite_true, Bool.false_eq_true, ite_false] at hm
      exact hm.resolve_left (not_not.mpr (by simpa [tr] using hreach))
    · intro e h1
      have hrun := halts_of_U hcU h1
      have hne : cR .halt [1] ≠ initTree cU (bNum e) := by simp [cR, initTree, t0, t1]
      obtain ⟨prev, htr⟩ := mrun_imp_validTr cU (bNum e) hrun hne
      have hreach := (reach_iff_of_models cU I hIcomp (bNum e) _).mpr htr
      have hc2 : [⟨.reach (pV 0) (.pair (.pair .leaf (BPat.ofTree (cR .halt [1]))) (pV 1)), false⟩,
          ⟨.sep (pV 0), false⟩] ∈ efClauseList cU := by
        apply List.mem_append_right; simp [sepClauses]
      have hm := holds_pair hIgnd _ _ hc2 (sub7 (bNum e) prev .leaf .leaf .leaf .leaf .leaf)
      simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, sub7, BPat.ofTree_subst,
        EFInterp.holdsLit, EFInterp.holdsAtom, Bool.false_eq_true, ite_false] at hm
      exact hm.resolve_left (not_not.mpr (by simpa [tr] using hreach))
  · -- No computable model at all (`Primcodable I.D`, computable `pairI`, decidable `sepI`)!
    intro I hI _ hpair hsep
    have hnum_eval : ∀ n, I.eval (bNum n) =
        Nat.rec (motive := fun _ => I.D) I.leafI (fun _ x => I.pairI I.leafI x) n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp only [bNum, EFInterp.eval, ih]
    have hstep_comp : Computable (fun x : I.D => I.pairI I.leafI x) :=
      hpair.comp (Computable.const I.leafI) Computable.id
    have hnum_comp : Computable (fun n : ℕ => Nat.rec (motive := fun _ => I.D) I.leafI (fun _ x => I.pairI I.leafI x) n) :=
      Computable.nat_rec Computable.id (Computable.const I.leafI)
        ((hstep_comp.comp (Computable.snd.comp Computable.snd)).to₂)
    obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp hsep
    have hcomp_num : ComputablePred (fun e => I.sepI (I.eval (bNum e))) := by
      refine ComputablePred.computable_iff.mpr ⟨fun n => f (Nat.rec (motive := fun _ => I.D) I.leafI
        (fun _ x => I.pairI I.leafI x) n), hf.comp hnum_comp, ?_⟩
      funext n
      rw [hnum_eval]
      exact congrFun hfeq _
    -- Invoke the first part via U_inseparable
    have hIgnd : ∀ C ∈ EFGnd (efClauseList cU), I.holds C := by
      rintro C ⟨C₀, hC₀, θ, rfl⟩
      exact I.holds_subst (hI C₀ hC₀) θ
    have hIcomp : ∀ C ∈ EFGnd (efCompList cU), I.holds C := by
      rintro C ⟨C₀, hC₀, θ, rfl⟩
      exact hIgnd _ ⟨C₀, List.mem_append_left _ hC₀, θ, rfl⟩
    apply U_inseparable
    refine ⟨fun e => I.sepI (I.eval (bNum e)), hcomp_num, ?_, ?_⟩
    · intro e h0
      have hrun := halts_of_U hcU h0
      have hne : cR .halt [0] ≠ initTree cU (bNum e) := by simp [cR, initTree, t0, t1]
      obtain ⟨prev, htr⟩ := mrun_imp_validTr cU (bNum e) hrun hne
      have hreach := (reach_iff_of_models cU I hIcomp (bNum e) _).mpr htr
      have hc1 : [⟨.reach (pV 0) (.pair (.pair .leaf (BPat.ofTree (cR .halt [0]))) (pV 1)), false⟩,
          ⟨.sep (pV 0), true⟩] ∈ efClauseList cU := by
        apply List.mem_append_right; simp [sepClauses]
      have hm := holds_pair hIgnd _ _ hc1 (sub7 (bNum e) prev .leaf .leaf .leaf .leaf .leaf)
      simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, sub7, BPat.ofTree_subst,
        EFInterp.holdsLit, EFInterp.holdsAtom, ite_true, Bool.false_eq_true, ite_false] at hm
      exact hm.resolve_left (not_not.mpr (by simpa [tr] using hreach))
    · intro e h1
      have hrun := halts_of_U hcU h1
      have hne : cR .halt [1] ≠ initTree cU (bNum e) := by simp [cR, initTree, t0, t1]
      obtain ⟨prev, htr⟩ := mrun_imp_validTr cU (bNum e) hrun hne
      have hreach := (reach_iff_of_models cU I hIcomp (bNum e) _).mpr htr
      have hc2 : [⟨.reach (pV 0) (.pair (.pair .leaf (BPat.ofTree (cR .halt [1]))) (pV 1)), false⟩,
          ⟨.sep (pV 0), false⟩] ∈ efClauseList cU := by
        apply List.mem_append_right; simp [sepClauses]
      have hm := holds_pair hIgnd _ _ hc2 (sub7 (bNum e) prev .leaf .leaf .leaf .leaf .leaf)
      simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, sub7, BPat.ofTree_subst,
        EFInterp.holdsLit, EFInterp.holdsAtom, Bool.false_eq_true, ite_false] at hm
      exact hm.resolve_left (not_not.mpr (by simpa [tr] using hreach))

#print axioms eqfree_horn_saturated_no_computable_model
#print axioms ef_saturated
#print axioms efClauseList_all_horn
#print axioms stdEFModel_modelsO

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
