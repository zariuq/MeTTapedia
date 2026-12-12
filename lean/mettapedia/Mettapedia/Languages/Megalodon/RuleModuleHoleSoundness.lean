module

public import Mettapedia.Languages.Megalodon.RuleModuleLazyConv

/-!
# Soundness of Typed Hole Hypotheses (`thy.admit-hole`, `thy.fill-hole`) and Relative Checking

This file formalizes the semantics and soundness of typed hole hypotheses in the
`rulec`-compiled Megalodon kernel (`Mettapedia/metta/gslt/module/MegalodonKernel.module`):

1. **Kernel-agnostic relative derivation soundness (`RelativeDerivationSound`)**:
   parameterized over an arbitrary deductive system (`KernelSystem`), showing that
   checking a theorem relative to a set of typed hole hypotheses `H` and later
   discharging `H` via an acyclic chain of hole fills (`FillChain`) guarantees
   derivability in the base theory with **no rechecking** of dependent theorems.
2. **Radix `NameSet` tries, `ns.eq` binding, `pf.deps`, and anti-circularity**:
   proves `nsEq_iff` and `nsEq_binding` (justifying the pointer-identity binding for
   `ns.eq` in `mgk.bindings`), correctness of `ns.has` / `ns.single` / `ns.union`,
   completeness of `pf.deps` over all `Pf.known` occurrences, and strict acyclicity
   of `thy.fill-hole`'s `ns.has(hs, n) ~> bool.f` guard.
3. **Megalodon kernel instantiation (`PfRefIdx`, `ThmCheckIdx`, `PfLazy`, `ThmCheckLazy`)**:
   proves context weakening (`tmInferEnv_weaken`, `pfRefIdx_weaken_depth`,
   `pfRefIdx_weaken_ctx`, `pfLazy_weaken_ctx`), syntactic proof shifting (`pfRefIdx_tmShift_pre`),
   monomorphic syntactic substitution (`pfRefIdx_substKnown`, `thmCheckLazy_cut_exact`),
   a full polymorphic semantic cut theorem (`SemDerives`, `pfRefIdx_sem`, `pfRefIdx_cut_poly`)
   eliminating arbitrary polymorphic hole fills with zero `pfNoTypeLam` or `pfPlainTypes`
   restrictions, and the concrete `KernelSystem` instance `megalodonKernelSystem` discharging
   arbitrary acyclic fill chains for `ThmCheckLazy` / `ThmCheckIdx`.
4. **Positive and negative examples + axiom audit**:
   demonstrates single-hole discharge, 2-step acyclic fill chains, polymorphic hole
   instantiation and discharge (`Pf.typeLam` fill), refusal of circular self-fills, and
   refusal of a planted error outside a hole in a proof that also uses a valid hole.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness

open Mettapedia.Languages.HOLLight.RuleModuleInterning
  (Tree Store readback Interning interning_eq_iff)
open Mettapedia.Languages.Megalodon.RuleModuleBindings
  (UNat MBool Cmp Name Tp Tm BoolAnd NatCmp NameEq TpEq TmEq
    boolAnd_ite_iff natCmp_iff tpEq_iff tmEq_iff)
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv

/-! ## Section 1: Kernel-Agnostic Relative Derivation Soundness -/

/-- Abstract deductive system with typed hole hypotheses and cut admissibility.
Parameterized over any kernel (Megalodon, HOL Light, Lean, Metamath/MM0). -/
structure KernelSystem where
  Theory : Type
  Name : Type
  Stmt : Type
  Derives : Theory → Stmt → Prop
  addHole : Theory → Name → Stmt → Theory
  weaken_addHole : ∀ T h S P, Derives T P → Derives (addHole T h S) P
  cut_addHole : ∀ T h S P, Derives (addHole T h S) P → Derives T S → Derives T P

namespace RelativeDerivationSound

/-- Extend a base theory with a list of typed hole hypotheses `(h, S_h)`. -/
def addHoles (K : KernelSystem) (T : K.Theory) : List (K.Name × K.Stmt) → K.Theory
  | [] => T
  | (h, s) :: rest => K.addHole (addHoles K T rest) h s

theorem weaken_addHoles (K : KernelSystem) {T : K.Theory} (H : List (K.Name × K.Stmt))
    {P : K.Stmt} (hP : K.Derives T P) : K.Derives (addHoles K T H) P := by
  induction H with
  | nil => exact hP
  | cons hs rest ih => exact K.weaken_addHole _ hs.1 hs.2 P ih

/-- **Relative Derivation Soundness (Simultaneous Cut):**
If `P` is derivable relative to hole hypotheses `H`, and every hole statement `S_h`
in `H` is derivable in the base theory `T`, then `P` is derivable in `T` directly. -/
theorem discharge_all (K : KernelSystem) {T : K.Theory} {H : List (K.Name × K.Stmt)} {P : K.Stmt}
    (hRel : K.Derives (addHoles K T H) P)
    (hFill : ∀ p ∈ H, K.Derives T p.2) :
    K.Derives T P := by
  induction H with
  | nil => exact hRel
  | cons hs rest ih =>
    have hS : K.Derives T hs.2 := hFill hs (List.mem_cons_self ..)
    have hS_rest : K.Derives (addHoles K T rest) hs.2 := weaken_addHoles K rest hS
    have hCut : K.Derives (addHoles K T rest) P :=
      K.cut_addHole (addHoles K T rest) hs.1 hs.2 P hRel hS_rest
    exact ih hCut (fun p hp => hFill p (List.mem_cons_of_mem hs hp))

/-- An acyclic chain of hole fillings ordered from the base theory upward:
each hole `(h, S)` at the head is proved using ONLY the base theory `T` and the
remaining holes `rest` (hence `h` cannot appear in its own fill proof or transitively
through any hole filled before it). -/
inductive AcyclicFillChain (K : KernelSystem) (T : K.Theory) : List (K.Name × K.Stmt) → Prop
  | nil : AcyclicFillChain K T []
  | cons {h : K.Name} {s : K.Stmt} {rest : List (K.Name × K.Stmt)} :
      K.Derives (addHoles K T rest) s →
      AcyclicFillChain K T rest →
      AcyclicFillChain K T ((h, s) :: rest)

/-- **Acyclic Fill-Chain Discharge (No-Recheck Upgrade):**
If `P` was checked once relative to holes `H`, and `H` is discharged by an acyclic
chain of hole fillings back to `T`, then `P` is derivable in `T` without rechecking `P`. -/
theorem discharge_acyclic_chain (K : KernelSystem) {T : K.Theory} {H : List (K.Name × K.Stmt)}
    {P : K.Stmt} (hRel : K.Derives (addHoles K T H) P)
    (hChain : AcyclicFillChain K T H) :
    K.Derives T P := by
  induction hChain with
  | nil => exact hRel
  | cons hFill _ ih =>
    exact ih (K.cut_addHole _ _ _ P hRel hFill)

/-- **Incremental Single-Hole Discharge:**
Filling the top hole `(h, S)` with a proof relative to the remaining holes `rest`
upgrades any theorem `P` checked relative to `(h, S) :: rest` to a theorem relative
to `rest` alone, with no rechecking of `P`. -/
theorem fill_head_upgrade (K : KernelSystem) {T : K.Theory} {h : K.Name} {s : K.Stmt}
    {rest : List (K.Name × K.Stmt)} {P : K.Stmt}
    (hRel : K.Derives (addHoles K T ((h, s) :: rest)) P)
    (hFill : K.Derives (addHoles K T rest) s) :
    K.Derives (addHoles K T rest) P :=
  K.cut_addHole (addHoles K T rest) h s P hRel hFill

end RelativeDerivationSound

/-! ## Section 2: `NameSet` Radix Tries, `ns.eq` Binding, `pf.deps`, and Anti-Circularity -/

/-- Sort `NameSet`: radix bit-trie over LSB-first `Name` bit strings. -/
inductive NameSet
  | nil
  | node (b : MBool) (l r : NameSet)
  deriving DecidableEq, Repr

/-- `"bool.eq"` (`MegalodonKernel.module`). -/
inductive BoolEq : MBool → MBool → MBool → Prop
  | tt : BoolEq .t .t .t
  | ff : BoolEq .f .f .t
  | tf : BoolEq .t .f .f
  | ft : BoolEq .f .t .f

/-- `"ns.eq"` (`MegalodonKernel.module`). -/
inductive NsEq : NameSet → NameSet → MBool → Prop
  | nn : NsEq .nil .nil .t
  | nc {b : MBool} {l r : NameSet} : NsEq .nil (.node b l r) .f
  | cn {b : MBool} {l r : NameSet} : NsEq (.node b l r) .nil .f
  | cc {b1 b2 : MBool} {l1 r1 l2 r2 : NameSet} {x y z xy res : MBool} :
      BoolEq b1 b2 x → NsEq l1 l2 y → NsEq r1 r2 z →
      BoolAnd x y xy → BoolAnd xy z res →
      NsEq (.node b1 l1 r1) (.node b2 l2 r2) res

theorem boolEq_ite_iff {b1 b2 r : MBool} :
    BoolEq b1 b2 r ↔ r = if b1 = b2 then .t else .f := by
  cases b1 <;> cases b2 <;> constructor <;> intro h <;> cases h <;> constructor

/-- **`ns.eq` decides structural equality of `NameSet` tries.** -/
theorem nsEq_iff {a b : NameSet} {r : MBool} :
    NsEq a b r ↔ r = if a = b then .t else .f := by
  constructor
  · intro h
    induction h with
    | nn => simp
    | nc => simp
    | cn => simp
    | @cc b1 b2 l1 r1 l2 r2 _ _ _ _ _ hb _ _ hxy hxyz ihl ihr =>
      rw [boolEq_ite_iff.mp hb, ihl] at hxy
      rw [boolAnd_ite_iff.mp hxy, ihr] at hxyz
      rw [boolAnd_ite_iff.mp hxyz]
      by_cases h1 : b1 = b2 <;> by_cases h2 : l1 = l2 <;> by_cases h3 : r1 = r2 <;> simp_all
  · rintro rfl
    induction a generalizing b with
    | nil =>
      cases b with
      | nil => simpa using NsEq.nn
      | node b0 l0 r0 => simpa using NsEq.nc (b := b0) (l := l0) (r := r0)
    | node b1 l1 r1 ihl ihr =>
      cases b with
      | nil => simpa using NsEq.cn (b := b1) (l := l1) (r := r1)
      | node b2 l2 r2 =>
        have h1 : BoolEq b1 b2 (if b1 = b2 then .t else .f) := boolEq_ite_iff.mpr rfl
        have h2 := ihl (b := l2)
        have h3 := ihr (b := r2)
        have h4 := (boolAnd_ite_iff (p := b1 = b2) (q := l1 = l2)).mpr rfl
        have h5 := (boolAnd_ite_iff (p := b1 = b2 ∧ l1 = l2) (q := r1 = r2)).mpr rfl
        have hres : (if (b1 = b2 ∧ l1 = l2) ∧ r1 = r2 then MBool.t else MBool.f) =
            if NameSet.node b1 l1 r1 = NameSet.node b2 l2 r2 then .t else .f := by
          by_cases hb : b1 = b2 <;> by_cases hl : l1 = l2 <;> by_cases hr : r1 = r2 <;> simp_all
        rw [← hres]
        exact .cc h1 h2 h3 h4 h5

/-- Interning labels for `NameSet` (backing the `ns.eq` equal binding in `mgk.bindings`). -/
inductive NsLabel
  | boolT
  | boolF
  | nsNil
  | nsNode
  deriving DecidableEq, Repr, Inhabited

def encMBool : MBool → Tree NsLabel
  | .t => .node .boolT []
  | .f => .node .boolF []

def encNameSet : NameSet → Tree NsLabel
  | .nil => .node .nsNil []
  | .node b l r => .node .nsNode [encMBool b, encNameSet l, encNameSet r]

theorem encMBool_injective : Function.Injective encMBool := by
  intro a b h; cases a <;> cases b <;> simp [encMBool] at h ⊢

theorem encNameSet_injective : Function.Injective encNameSet := by
  intro a
  induction a with
  | nil =>
    intro b h; cases b <;> simp [encNameSet] at h ⊢
  | node b1 l1 r1 ihl ihr =>
    intro b h
    cases b with
    | nil => simp [encNameSet] at h
    | node b2 l2 r2 =>
      simp only [encNameSet, Tree.node.injEq, List.cons.injEq, true_and, and_true] at h
      rw [encMBool_injective h.1, ihl h.2.1, ihr h.2.2]

/-- **The `ns.eq` component binding (`mgk.bindings`):** in an interning store, `ns.eq` on
two interned `NameSet` nodes returns `bool.t` iff they are the same node pointer. -/
theorem nsEq_binding {s : Store NsLabel} (hs : Interning s) {i j : Nat} (hi : i < s.length)
    (hj : j < s.length) {x y : NameSet} (hx : readback s i = encNameSet x)
    (hy : readback s j = encNameSet y) {r : MBool} :
    NsEq x y r ↔ r = if i = j then .t else .f := by
  have e : x = y ↔ i = j := by
    rw [← interning_eq_iff hs hi hj, hx, hy, encNameSet_injective.eq_iff]
  rw [nsEq_iff]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left (e.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.mp h'))]

/-- Functional membership `ns.has`. -/
def nsHasFn : NameSet → Name → Bool
  | .nil, _ => false
  | .node .t _ _, .nil => true
  | .node .f _ _, .nil => false
  | .node _ l _, .o n => nsHasFn l n
  | .node _ _ r, .i n => nsHasFn r n

/-- Functional singleton `ns.single`. -/
def nsSingleFn : Name → NameSet
  | .nil => .node .t .nil .nil
  | .o n => .node .f (nsSingleFn n) .nil
  | .i n => .node .f .nil (nsSingleFn n)

/-- Functional union `ns.union`. -/
def nsUnionFn : NameSet → NameSet → NameSet
  | .nil, b => b
  | a, .nil => a
  | .node b1 l1 r1, .node b2 l2 r2 =>
      .node (if b1 = .t ∨ b2 = .t then .t else .f) (nsUnionFn l1 l2) (nsUnionFn r1 r2)

theorem nsHasFn_nil (n : Name) : nsHasFn .nil n = false := rfl

theorem nsHasFn_single (m n : Name) : nsHasFn (nsSingleFn m) n = decide (n = m) := by
  induction m generalizing n with
  | nil => cases n <;> rfl
  | o m ih =>
    cases n with
    | nil => rfl
    | o n => simpa [nsSingleFn, nsHasFn] using ih n
    | i n => simp [nsSingleFn, nsHasFn]
  | i m ih =>
    cases n with
    | nil => rfl
    | o n => simp [nsSingleFn, nsHasFn]
    | i n => simpa [nsSingleFn, nsHasFn] using ih n

theorem nsHasFn_union (a b : NameSet) (n : Name) :
    nsHasFn (nsUnionFn a b) n = (nsHasFn a n || nsHasFn b n) := by
  induction a generalizing b n with
  | nil => simp [nsUnionFn, nsHasFn]
  | node b1 l1 r1 ihl ihr =>
    cases b with
    | nil => simp [nsUnionFn, nsHasFn]
    | node b2 l2 r2 =>
      cases n with
      | nil => cases b1 <;> cases b2 <;> rfl
      | o n => simpa [nsUnionFn, nsHasFn] using ihl l2 n
      | i n => simpa [nsUnionFn, nsHasFn] using ihr r2 n

/-- Sort `Deps`: pair of transitive `(axioms, holes)` `NameSet`s. -/
structure Deps where
  axioms : NameSet
  holes : NameSet
  deriving DecidableEq, Repr

def depsEmpty : Deps := ⟨.nil, .nil⟩

def depsUnionFn (d1 d2 : Deps) : Deps :=
  ⟨nsUnionFn d1.axioms d2.axioms, nsUnionFn d1.holes d2.holes⟩

/-- All `Pf.known n` names syntactically occurring in a proof tree `e`. -/
def pfKnowns : Pf → List Name
  | .hyp _ => []
  | .known n => [n]
  | .termApp e _ => pfKnowns e
  | .proofApp e f => pfKnowns e ++ pfKnowns f
  | .proofLam _ e => pfKnowns e
  | .termLam _ e => pfKnowns e
  | .typeApp e _ => pfKnowns e
  | .typeLam e => pfKnowns e

/-- Mirror of `pf.deps`: collects the union of stored `Deps` for all `Pf.known` nodes in `e`. -/
def pfDepsFn (getDeps : Name → Deps) : Pf → Deps
  | .hyp _ => depsEmpty
  | .known n => getDeps n
  | .termApp e _ => pfDepsFn getDeps e
  | .proofApp e f => depsUnionFn (pfDepsFn getDeps e) (pfDepsFn getDeps f)
  | .proofLam _ e => pfDepsFn getDeps e
  | .termLam _ e => pfDepsFn getDeps e
  | .typeApp e _ => pfDepsFn getDeps e
  | .typeLam e => pfDepsFn getDeps e

/-- **`pf.deps` captures every dependency of every known cited in `e`.** -/
theorem pfDepsFn_contains_knowns (getDeps : Name → Deps) (e : Pf) {n h : Name}
    (hn : n ∈ pfKnowns e) :
    (nsHasFn (getDeps n).axioms h = true → nsHasFn (pfDepsFn getDeps e).axioms h = true) ∧
    (nsHasFn (getDeps n).holes h = true → nsHasFn (pfDepsFn getDeps e).holes h = true) := by
  induction e with
  | hyp _ => cases hn
  | known m =>
    simp only [pfKnowns, List.mem_singleton] at hn
    subst hn
    exact ⟨id, id⟩
  | termApp e _ ih => exact ih hn
  | proofApp e f ihe ihf =>
    simp only [pfKnowns, List.mem_append] at hn
    simp only [pfDepsFn, depsUnionFn, nsHasFn_union, Bool.or_eq_true]
    rcases hn with hne | hnf
    · exact ⟨fun h0 => Or.inl ((ihe hne).1 h0), fun h0 => Or.inl ((ihe hne).2 h0)⟩
    · exact ⟨fun h0 => Or.inr ((ihf hnf).1 h0), fun h0 => Or.inr ((ihf hnf).2 h0)⟩
  | proofLam _ e ih => exact ih hn
  | termLam _ e ih => exact ih hn
  | typeApp e _ ih => exact ih hn
  | typeLam e ih => exact ih hn

/-- **Anti-circularity of `thy.fill-hole`:**
In a directed dependency graph `Edge : Name → Name → Prop` over holes where `Reach` is
transitive reachability, adding edges from a hole `h` to a set `S` satisfying
`∀ y ∈ S, y ≠ h ∧ ¬ Reach y h` preserves irreflexivity of `Reach` (strict acyclicity —
no cycle can ever be introduced). -/
theorem acyclic_fill_step {Edge : Name → Name → Prop}
    (hIrr : ∀ x, ¬ Relation.TransGen Edge x x)
    {h : Name} {S : Name → Prop}
    (hNoCycle : ∀ y, S y → y ≠ h ∧ ¬ Relation.TransGen Edge y h) :
    let Edge' : Name → Name → Prop := fun u v => Edge u v ∨ (u = h ∧ S v)
    ∀ x, ¬ Relation.TransGen Edge' x x := by
  intro Edge'
  -- Any path in Edge' that never leaves `h` is a path in `Edge`; any step from `h` lands in `S`,
  -- from which `h` is unreachable in `Edge` (hence also unreachable in `Edge'`).
  have hReach_to_h : ∀ u v, Relation.TransGen Edge' u v → v = h →
      Relation.TransGen Edge u h := by
    intro u v hp
    induction hp with
    | single hstep =>
      intro hv; cases hv
      rcases hstep with he | ⟨_, hs⟩
      · exact .single he
      · exact False.elim ((hNoCycle _ hs).1 rfl)
    | tail hab hbc ih =>
      rename_i b c
      intro hc; cases hc
      rcases hbc with he | ⟨_, hs⟩
      · -- Path `a ->+ b` in `Edge'` and `Edge b h`.
        -- Could `a ->+ b` pass through `h`? Let's show more generally:
        -- if `Edge' u v` and `Relation.ReflTransGen Edge v h`, then `Relation.TransGen Edge u h`!
        clear ih
        have hback : ∀ x y, Relation.TransGen Edge' x y → Relation.ReflTransGen Edge y h →
            Relation.TransGen Edge x h := by
          intro x y hxy
          induction hxy with
          | single hs1 =>
            intro hyh
            rcases hs1 with he1 | ⟨_, hsy⟩
            · exact Relation.TransGen.head' he1 hyh
            · cases hyh with
              | refl => exact False.elim ((hNoCycle _ hsy).1 rfl)
              | tail h1 h2 =>
                exact False.elim ((hNoCycle _ hsy).2 (Relation.TransGen.tail' h1 h2))
          | tail _ hstep ih1 =>
            intro hzh
            rcases hstep with he2 | ⟨_, hsz⟩
            · exact ih1 (Relation.ReflTransGen.head he2 hzh)
            · cases hzh with
              | refl => exact False.elim ((hNoCycle _ hsz).1 rfl)
              | tail h1 h2 =>
                exact False.elim ((hNoCycle _ hsz).2 (Relation.TransGen.tail' h1 h2))
        exact hback _ _ hab (.single he)
      · exact False.elim ((hNoCycle _ hs).1 rfl)
  intro x hxx
  -- Any cycle `x ->+ x` in `Edge'` either avoids `h` (hence is an `Edge`-cycle) or visits `h`
  -- (giving `h ->+ h` in `Edge'`, hence `h ->+ h` in `Edge` by `hReach_to_h`).
  have hNoEdge'FromH : ∀ y, Relation.TransGen Edge' h y → y ≠ h := by
    intro y hhy heq
    exact hIrr h (hReach_to_h h y hhy heq)
  -- Show any cycle in Edge' yields an Edge cycle or a path h ->+ h.
  have hCycle : ∀ u v, Relation.TransGen Edge' u v →
      Relation.TransGen Edge u v ∨ Relation.TransGen Edge' h v := by
    intro u v huv
    induction huv with
    | single hs =>
      rcases hs with he | ⟨rfl, hsv⟩
      · exact Or.inl (.single he)
      · exact Or.inr (.single (Or.inr ⟨rfl, hsv⟩))
    | tail _ hstep ih =>
      rcases hstep with he | ⟨rfl, hsv⟩
      · rcases ih with h1 | h2
        · exact Or.inl (.tail h1 he)
        · exact Or.inr (.tail h2 (Or.inl he))
      · exact Or.inr (.single (Or.inr ⟨rfl, hsv⟩))
  rcases hCycle x x hxx with he | hhx
  · exact hIrr x he
  · -- `h ->+ x` in `Edge'` and `x ->+ x` in `Edge'`; wait: `x ->+ x` used an `Edge'` step from `h`,
    -- so `x` reaches `h` along the cycle!
    have hUsesH : ∀ u v, Relation.TransGen Edge' u v →
        Relation.TransGen Edge u v ∨ (Relation.ReflTransGen Edge' u h ∧ Relation.TransGen Edge' h v) := by
      intro u v huv
      induction huv with
      | single hs =>
        rcases hs with he | ⟨rfl, hsv⟩
        · exact Or.inl (.single he)
        · exact Or.inr ⟨.refl, .single (Or.inr ⟨rfl, hsv⟩)⟩
      | tail hab hstep ih =>
        rcases hstep with he | ⟨rfl, hsv⟩
        · rcases ih with h1 | ⟨h2, h3⟩
          · exact Or.inl (.tail h1 he)
          · exact Or.inr ⟨h2, .tail h3 (Or.inl he)⟩
        · exact Or.inr ⟨hab.to_reflTransGen, .single (Or.inr ⟨rfl, hsv⟩)⟩
    rcases hUsesH x x hxx with he | ⟨hxh, hhx'⟩
    · exact hIrr x he
    · cases hxh with
      | refl => exact hNoEdge'FromH h hhx' rfl
      | tail h1 h2 => exact hNoEdge'FromH h (Relation.TransGen.trans hhx' (Relation.TransGen.tail' h1 h2)) rfl

/-! ## Section 3: Megalodon Kernel Instantiation (`PfRefIdx`, `ThmCheckIdx`, `PfLazy`, `ThmCheckLazy`) -/

/-- Append two hypothesis lists `TmList`. -/
def tmsAppendFn : TmList → TmList → TmList
  | .nil, hs2 => hs2
  | .cons m rest, hs2 => .cons m (tmsAppendFn rest hs2)

theorem tmsAppend_nil (hs : TmList) : tmsAppendFn hs .nil = hs := by
  induction hs with
  | nil => rfl
  | cons m rest ih => simp [tmsAppendFn, ih]

theorem tmsNthFn_append_left {hs1 hs2 : TmList} {i : Nat} {m : Tm}
    (h : tmsNthFn hs1 i = some m) : tmsNthFn (tmsAppendFn hs1 hs2) i = some m := by
  induction hs1 generalizing i with
  | nil => simp [tmsNthFn] at h
  | cons x rest ih =>
    cases i with
    | zero => simpa [tmsAppendFn, tmsNthFn] using h
    | succ j => exact ih h

theorem tmsShift1Fn_append (hs1 hs2 : TmList) :
    tmsShift1Fn (tmsAppendFn hs1 hs2) = tmsAppendFn (tmsShift1Fn hs1) (tmsShift1Fn hs2) := by
  induction hs1 with
  | nil => rfl
  | cons m rest ih => simp [tmsAppendFn, tmsShift1Fn, ih]

theorem tpPlain_mono_fn {d1 d2 : Nat} {a : Tp} (hle : d1 ≤ d2) (h : tpPlain d1 a = true) :
    tpPlain d2 a = true := by
  induction a with
  | var i =>
    simp only [tpPlain, decide_eq_true_eq] at h ⊢
    omega
  | prop => rfl
  | base _ => rfl
  | arr a b iha ihb =>
    simp only [tpPlain, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | all _ => simp [tpPlain] at h

theorem tpPlain_mono {d1 d2 : UNat} {a : Tp} (hle : d1.toNat ≤ d2.toNat) (h : TpPlain d1 a .t) :
    TpPlain d2 a .t := by
  rw [tpPlain_iff] at h ⊢
  have h1 : tpPlain d1.toNat a = true := by
    cases hval : tpPlain d1.toNat a <;> simp_all [ofBool]
  rw [tpPlain_mono_fn hle h1]; rfl

/-- Context weakening for `TmInferEnv`: increasing type depth `d` and appending
outer term types `ts2` preserves term type inference with zero shifting. -/
theorem tmInferEnv_weaken {env : TermEnv} {d1 d2 : UNat} {ts1 ts2 : TpList} {m : Tm} {a : Tp}
    (hle : d1.toNat ≤ d2.toNat) (h : TmInferEnv env d1 ts1 m a) :
    TmInferEnv env d2 (tpsAppendFn ts1 ts2) m a := by
  induction h generalizing d2 ts2 with
  | db hnth =>
    exact .db (tpsNth_iff.mpr (tpsNth_append_left (tpsNth_iff.mp hnth)))
  | prim hnth => exact .prim hnth
  | named hget hinf => exact .named hget hinf
  | app _ _ ihf ihx => exact .app (ihf hle) (ihx hle)
  | typeApp hpl _ hinst ihf => exact .typeApp (tpPlain_mono hle hpl) (ihf hle) hinst
  | lam hpl _ ihm =>
    exact .lam (tpPlain_mono hle hpl) (ihm (ts2 := ts2) hle)
  | typeLam hsh _ ihm =>
    rw [tpsShift1_iff.mp hsh] at ihm
    have h2 := ihm (d2 := .s d2) (ts2 := tpsShift1Fn ts2) (by
      simp only [UNat.toNat_s]; omega)
    rw [← tpsShift1_append] at h2
    exact .typeLam (tpsShift1_iff.mpr rfl) h2
  | imp _ _ ihp ihq => exact .imp (ihp hle) (ihq hle)
  | all hpl _ ihm =>
    exact .all (tpPlain_mono hle hpl) (ihm (ts2 := ts2) hle)

/-! ### Uniqueness of `TmNf` and `TmNormTT` -/

theorem tpDown_unique {c : UNat} {a r1 r2 : Tp}
    (h1 : TpDown c a r1) (h2 : TpDown c a r2) : r1 = r2 := by
  induction h1 generalizing r2 with
  | varLt hc1 =>
    cases h2 with
    | varLt _ => rfl
    | varGt hc2 =>
      rw [natCmp_iff] at hc1 hc2
      exact absurd (hc1.trans hc2.symm) (by decide)
  | varGt hc1 =>
    cases h2 with
    | varLt hc2 =>
      rw [natCmp_iff] at hc1 hc2
      exact absurd (hc1.trans hc2.symm) (by decide)
    | varGt _ => rfl
  | prop => cases h2; rfl
  | base => cases h2; rfl
  | arr _ _ iha ihb =>
    cases h2 with | arr h2a h2b => rw [iha h2a, ihb h2b]
  | all _ ih =>
    cases h2 with | all h2a => rw [ih h2a]

theorem tmDown_unique {c : UNat} {m r1 r2 : Tm}
    (h1 : TmDown c m r1) (h2 : TmDown c m r2) : r1 = r2 := by
  induction h1 generalizing r2 with
  | dbLt hc1 =>
    cases h2 with
    | dbLt _ => rfl
    | dbGt hc2 =>
      rw [natCmp_iff] at hc1 hc2
      exact absurd (hc1.trans hc2.symm) (by decide)
  | dbGt hc1 =>
    cases h2 with
    | dbLt hc2 =>
      rw [natCmp_iff] at hc1 hc2
      exact absurd (hc1.trans hc2.symm) (by decide)
    | dbGt _ => rfl
  | named => cases h2; rfl
  | prim => cases h2; rfl
  | app _ _ ihf ihx =>
    cases h2 with | app h2f h2x => rw [ihf h2f, ihx h2x]
  | lam _ ih =>
    cases h2 with | lam h2b => rw [ih h2b]
  | imp _ _ ihp ihq =>
    cases h2 with | imp h2p h2q => rw [ihp h2p, ihq h2q]
  | all _ ih =>
    cases h2 with | all h2b => rw [ih h2b]
  | tapp _ ih =>
    cases h2 with | tapp h2f => rw [ih h2f]
  | tlam _ ih =>
    cases h2 with | tlam h2b => rw [ih h2b]
  | tall _ ih =>
    cases h2 with | tall h2b => rw [ih h2b]

theorem tmTDown_unique {c : UNat} {m r1 r2 : Tm}
    (h1 : TmTDown c m r1) (h2 : TmTDown c m r2) : r1 = r2 := by
  induction h1 generalizing r2 with
  | db => cases h2; rfl
  | named => cases h2; rfl
  | prim => cases h2; rfl
  | app _ _ ihf ihx =>
    cases h2 with | app h2f h2x => rw [ihf h2f, ihx h2x]
  | lam ha1 _ ihb =>
    cases h2 with | lam ha2 h2b => rw [tpDown_unique ha1 ha2, ihb h2b]
  | imp _ _ ihp ihq =>
    cases h2 with | imp h2p h2q => rw [ihp h2p, ihq h2q]
  | all ha1 _ ihb =>
    cases h2 with | all ha2 h2b => rw [tpDown_unique ha1 ha2, ihb h2b]
  | tapp _ ha1 ihf =>
    cases h2 with | tapp h2f ha2 => rw [ihf h2f, tpDown_unique ha1 ha2]
  | tlam _ ih =>
    cases h2 with | tlam h2b => rw [ih h2b]
  | tall _ ih =>
    cases h2 with | tall h2b => rw [ih h2b]

mutual
  theorem tmNf_unique : ∀ {m r1 r2 : Tm}, TmNf m r1 → TmNf m r2 → r1 = r2
    | _, _, _, .db, .db => rfl
    | _, _, _, .named, .named => rfl
    | _, _, _, .prim, .prim => rfl
    | _, _, _, .app hf1 hx1 ha1, .app hf2 hx2 ha2 => by
      have ef := tmNf_unique hf1 hf2; subst ef
      have ex := tmNf_unique hx1 hx2; subst ex
      exact nfApp_unique ha1 ha2
    | _, _, _, .lam hb1 hl1, .lam hb2 hl2 => by
      have eb := tmNf_unique hb1 hb2; subst eb
      exact nfLam_unique hl1 hl2
    | _, _, _, .imp hp1 hq1, .imp hp2 hq2 => by
      rw [tmNf_unique hp1 hp2, tmNf_unique hq1 hq2]
    | _, _, _, .all hb1, .all hb2 => by
      rw [tmNf_unique hb1 hb2]
    | _, _, _, .typeApp hf1 ha1, .typeApp hf2 ha2 => by
      have ef := tmNf_unique hf1 hf2; subst ef
      exact nfTApp_unique ha1 ha2
    | _, _, _, .typeLam hb1 hl1, .typeLam hb2 hl2 => by
      have eb := tmNf_unique hb1 hb2; subst eb
      exact nfTLam_unique hl1 hl2
    | _, _, _, .typeAll hb1, .typeAll hb2 => by
      rw [tmNf_unique hb1 hb2]

  theorem nfApp_unique : ∀ {f x r1 r2 : Tm}, NfApp f x r1 → NfApp f x r2 → r1 = r2
    | _, _, _, _, .beta hi1 hn1, .beta hi2 hn2 => by
      have ei : _ = _ := (tmInst_iff.mp hi1).trans (tmInst_iff.mp hi2).symm
      subst ei
      exact tmNf_unique hn1 hn2
    | _, _, _, _, .db, .db => rfl
    | _, _, _, _, .named, .named => rfl
    | _, _, _, _, .prim, .prim => rfl
    | _, _, _, _, .app, .app => rfl
    | _, _, _, _, .imp, .imp => rfl
    | _, _, _, _, .all, .all => rfl
    | _, _, _, _, .typeApp, .typeApp => rfl
    | _, _, _, _, .typeLam, .typeLam => rfl
    | _, _, _, _, .typeAll, .typeAll => rfl

  theorem nfLam_unique : ∀ {a : Tp} {b r1 r2 : Tm}, NfLam a b r1 → NfLam a b r2 → r1 = r2
    | _, _, _, _, .app h1, .app h2 => nfEta_unique h1 h2
    | _, _, _, _, .db, .db => rfl
    | _, _, _, _, .named, .named => rfl
    | _, _, _, _, .prim, .prim => rfl
    | _, _, _, _, .lam, .lam => rfl
    | _, _, _, _, .imp, .imp => rfl
    | _, _, _, _, .all, .all => rfl
    | _, _, _, _, .typeApp, .typeApp => rfl
    | _, _, _, _, .typeLam, .typeLam => rfl
    | _, _, _, _, .typeAll, .typeAll => rfl

  theorem nfEta_unique : ∀ {a : Tp} {f x r1 r2 : Tm}, NfEta a f x r1 → NfEta a f x r2 → r1 = r2
    | _, _, _, _, _, .eta hf1 hd1, .eta _ hd2 => tmDown_unique hd1 hd2
    | _, _, _, _, _, .eta hf1 _, .etaFree hf2 => by
      have h := (tmFree_iff.mp hf1).trans (tmFree_iff.mp hf2).symm; cases h
    | _, _, _, _, _, .etaFree hf1, .eta hf2 _ => by
      have h := (tmFree_iff.mp hf1).trans (tmFree_iff.mp hf2).symm; cases h
    | _, _, _, _, _, .etaFree _, .etaFree _ => rfl
    | _, _, _, _, _, .noDb, .noDb => rfl
    | _, _, _, _, _, .noNamed, .noNamed => rfl
    | _, _, _, _, _, .noPrim, .noPrim => rfl
    | _, _, _, _, _, .noApp, .noApp => rfl
    | _, _, _, _, _, .noLam, .noLam => rfl
    | _, _, _, _, _, .noImp, .noImp => rfl
    | _, _, _, _, _, .noAll, .noAll => rfl
    | _, _, _, _, _, .noTApp, .noTApp => rfl
    | _, _, _, _, _, .noTLam, .noTLam => rfl
    | _, _, _, _, _, .noTAll, .noTAll => rfl

  theorem nfTApp_unique : ∀ {f : Tm} {a : Tp} {r1 r2 : Tm}, NfTApp f a r1 → NfTApp f a r2 → r1 = r2
    | _, _, _, _, .tbeta hi1 hn1, .tbeta hi2 hn2 => by
      have ei : _ = _ := (tmTInst_iff.mp hi1).trans (tmTInst_iff.mp hi2).symm
      subst ei
      exact tmNf_unique hn1 hn2
    | _, _, _, _, .db, .db => rfl
    | _, _, _, _, .named, .named => rfl
    | _, _, _, _, .prim, .prim => rfl
    | _, _, _, _, .app, .app => rfl
    | _, _, _, _, .lam, .lam => rfl
    | _, _, _, _, .imp, .imp => rfl
    | _, _, _, _, .all, .all => rfl
    | _, _, _, _, .typeApp, .typeApp => rfl
    | _, _, _, _, .typeAll, .typeAll => rfl

  theorem nfTLam_unique : ∀ {b r1 r2 : Tm}, NfTLam b r1 → NfTLam b r2 → r1 = r2
    | _, _, _, .typeApp h1, .typeApp h2 => nfTEta_unique h1 h2
    | _, _, _, .db, .db => rfl
    | _, _, _, .named, .named => rfl
    | _, _, _, .prim, .prim => rfl
    | _, _, _, .app, .app => rfl
    | _, _, _, .lam, .lam => rfl
    | _, _, _, .imp, .imp => rfl
    | _, _, _, .all, .all => rfl
    | _, _, _, .typeLam, .typeLam => rfl
    | _, _, _, .typeAll, .typeAll => rfl

  theorem nfTEta_unique : ∀ {f : Tm} {a : Tp} {r1 r2 : Tm}, NfTEta f a r1 → NfTEta f a r2 → r1 = r2
    | _, _, _, _, .teta hf1 hd1, .teta _ hd2 => tmTDown_unique hd1 hd2
    | _, _, _, _, .teta hf1 _, .tetaFree hf2 => by
      have h := (tmTFree_iff.mp hf1).trans (tmTFree_iff.mp hf2).symm; cases h
    | _, _, _, _, .tetaFree hf1, .teta hf2 _ => by
      have h := (tmTFree_iff.mp hf1).trans (tmTFree_iff.mp hf2).symm; cases h
    | _, _, _, _, .tetaFree _, .tetaFree _ => rfl
    | _, _, _, _, .noVar, .noVar => rfl
    | _, _, _, _, .noProp, .noProp => rfl
    | _, _, _, _, .noBase, .noBase => rfl
    | _, _, _, _, .noArr, .noArr => rfl
    | _, _, _, _, .noAll, .noAll => rfl
end

theorem tmNormTT_unique {tt : TermTrie} {m r1 r2 : Tm}
    (h1 : TmNormTT tt m r1) (h2 : TmNormTT tt m r2) : r1 = r2 := by
  cases h1 with
  | mk hd1 hnf1 =>
    cases h2 with
    | mk hd2 hnf2 =>
      have ed := tmDeltaTT_unique hd1 hd2
      subst ed
      exact tmNf_unique hnf1 hnf2

/-- A monomorphic proof tree (contains no `Pf.typeLam`), which weakens directly into
arbitrary term and hypothesis contexts `(d, ts, hs)`. -/
def pfNoTypeLam : Pf → Bool
  | .hyp _ => true
  | .known _ => true
  | .termApp e _ => pfNoTypeLam e
  | .proofApp e f => pfNoTypeLam e && pfNoTypeLam f
  | .proofLam _ e => pfNoTypeLam e
  | .termLam _ e => pfNoTypeLam e
  | .typeApp e _ => pfNoTypeLam e
  | .typeLam _ => false

/-- Type-depth weakening for `PfRefIdx` — holds for ALL proofs, including polymorphic
`Pf.typeLam` proofs. -/
theorem pfRefIdx_weaken_depth {env : TermEnv} {kt : KnownTrie}
    {d1 d2 : UNat} {ts : TpList} {hs : TmList} {e : Pf} {q : Tm}
    (hle : d1.toNat ≤ d2.toNat)
    (h : PfRefIdx env kt (.ctx d1 ts hs) e q) :
    PfRefIdx env kt (.ctx d2 ts hs) e q := by
  generalize hc : Ctx.ctx d1 ts hs = c at h
  induction h generalizing d1 d2 ts hs with
  | hyp hnth => cases hc; exact .hyp hnth
  | known hget hnorm => cases hc; exact .known hget hnorm
  | termApp _ hm hdm hinst hnorm ihe =>
    cases hc
    have hm' := tmInferEnv_weaken (ts2 := .nil) hle hm
    rw [tpsAppend_nil] at hm'
    exact .termApp (ihe hle rfl) hm' hdm hinst hnorm
  | proofApp _ _ ihe ihf =>
    cases hc
    exact .proofApp (ihe hle rfl) (ihf hle rfl)
  | termLam hpl hsh _ ihe =>
    cases hc
    exact .termLam (tpPlain_mono hle hpl) hsh (ihe hle rfl)
  | proofLam hp hnorm _ ihe =>
    cases hc
    have hp' := tmInferEnv_weaken (ts2 := .nil) hle hp
    rw [tpsAppend_nil] at hp'
    exact .proofLam hp' hnorm (ihe hle rfl)
  | typeApp hpl _ htinst ihe =>
    cases hc
    exact .typeApp (tpPlain_mono hle hpl) (ihe hle rfl) htinst
  | typeLam _ ihe =>
    cases hc
    exact .typeLam (ihe (d2 := .s d2) (by simp only [UNat.toNat_s]; omega) rfl)

/-- Context weakening for reference proof inference `PfRefIdx` (monomorphic proofs). -/
theorem pfRefIdx_weaken_ctx {env : TermEnv} {kt : KnownTrie}
    {d1 d2 : UNat} {ts1 ts2 : TpList} {hs1 hs2 : TmList} {e : Pf} {q : Tm}
    (hmono : pfNoTypeLam e = true) (hle : d1.toNat ≤ d2.toNat)
    (h : PfRefIdx env kt (.ctx d1 ts1 hs1) e q) :
    PfRefIdx env kt (.ctx d2 (tpsAppendFn ts1 ts2) (tmsAppendFn hs1 hs2)) e q := by
  generalize hc : Ctx.ctx d1 ts1 hs1 = c at h
  induction h generalizing d1 d2 ts1 ts2 hs1 hs2 with
  | hyp hnth =>
    cases hc
    exact .hyp (tmsNth_iff.mpr (tmsNthFn_append_left (tmsNth_iff.mp hnth)))
  | known hget hnorm =>
    cases hc
    exact .known hget hnorm
  | termApp _ hm hdm hinst hnorm ihe =>
    cases hc
    exact .termApp (ihe hmono hle rfl) (tmInferEnv_weaken hle hm) hdm hinst hnorm
  | proofApp _ _ ihe ihf =>
    cases hc
    simp only [pfNoTypeLam, Bool.and_eq_true] at hmono
    exact .proofApp (ihe hmono.1 hle rfl) (ihf hmono.2 hle rfl)
  | termLam hpl hsh _ ihe =>
    cases hc
    have hsh_eq := tmsShift1_iff.mp hsh
    subst hsh_eq
    have h2 := ihe (d2 := d2) (ts2 := ts2) (hs2 := tmsShift1Fn hs2) hmono hle rfl
    rw [← tmsShift1Fn_append] at h2
    exact .termLam (tpPlain_mono hle hpl) (tmsShift1_iff.mpr rfl) h2
  | proofLam hp hnorm _ ihe =>
    cases hc
    exact .proofLam (tmInferEnv_weaken hle hp) hnorm (ihe hmono hle rfl)
  | typeApp hpl _ htinst ihe =>
    cases hc
    exact .typeApp (tpPlain_mono hle hpl) (ihe hmono hle rfl) htinst
  | typeLam => simp [pfNoTypeLam] at hmono

/-- Context weakening for lazy proof inference `PfLazy` (monomorphic proofs). -/
theorem pfLazy_weaken_ctx {env : TermEnv} {kt : KnownTrie}
    {d1 d2 : UNat} {ts1 ts2 : TpList} {hs1 hs2 : TmList} {e : Pf} {q : Tm}
    (hmono : pfNoTypeLam e = true) (hle : d1.toNat ≤ d2.toNat)
    (h : PfLazy env kt (.ctx d1 ts1 hs1) e q) :
    PfLazy env kt (.ctx d2 (tpsAppendFn ts1 ts2) (tmsAppendFn hs1 hs2)) e q := by
  generalize hc : Ctx.ctx d1 ts1 hs1 = c at h
  induction h generalizing d1 d2 ts1 ts2 hs1 hs2 with
  | hyp hnth =>
    cases hc
    exact .hyp (tmsNth_iff.mpr (tmsNthFn_append_left (tmsNth_iff.mp hnth)))
  | known hget =>
    cases hc
    exact .known hget
  | termApp _ hwh hm hinst ihe =>
    cases hc
    exact .termApp (ihe hmono hle rfl) hwh (tmInferEnv_weaken hle hm) hinst
  | proofApp _ hwh _ hconv ihe ihf =>
    cases hc
    simp only [pfNoTypeLam, Bool.and_eq_true] at hmono
    exact .proofApp (ihe hmono.1 hle rfl) hwh (ihf hmono.2 hle rfl) hconv
  | termLam hpl hsh _ ihe =>
    cases hc
    have hsh_eq := tmsShift1_iff.mp hsh
    subst hsh_eq
    have h2 := ihe (d2 := d2) (ts2 := ts2) (hs2 := tmsShift1Fn hs2) hmono hle rfl
    rw [← tmsShift1Fn_append] at h2
    exact .termLam (tpPlain_mono hle hpl) (tmsShift1_iff.mpr rfl) h2
  | proofLam hp _ ihe =>
    cases hc
    exact .proofLam (tmInferEnv_weaken hle hp) (ihe hmono hle rfl)
  | typeApp hpl _ hwh htinst ihe =>
    cases hc
    exact .typeApp (tpPlain_mono hle hpl) (ihe hmono hle rfl) hwh htinst
  | typeLam => simp [pfNoTypeLam] at hmono

/-- Proof-level substitution of known hole names `Pf.known n` with explicit proofs `σ n`. -/
def pfSubstKnown (σ : Name → Option Pf) : Pf → Pf
  | .hyp i => .hyp i
  | .known n => match σ n with | some e => e | none => .known n
  | .termApp e m => .termApp (pfSubstKnown σ e) m
  | .proofApp e f => .proofApp (pfSubstKnown σ e) (pfSubstKnown σ f)
  | .proofLam p e => .proofLam p (pfSubstKnown σ e)
  | .termLam a e => .termLam a (pfSubstKnown σ e)
  | .typeApp e a => .typeApp (pfSubstKnown σ e) a
  | .typeLam e => .typeLam (pfSubstKnown σ e)

theorem pfProt_substKnown {σ : Name → Option Pf} {e : Pf}
    (he : pfProt e = true)
    (hσ : ∀ n eh, σ n = some eh → pfProt eh = true) :
    pfProt (pfSubstKnown σ e) = true := by
  induction e with
  | hyp _ => rfl
  | known n =>
    simp only [pfSubstKnown]
    cases h : σ n with
    | none => rfl
    | some eh => exact hσ n eh h
  | termApp e m ih =>
    simp only [pfSubstKnown, pfProt, Bool.and_eq_true] at he ⊢
    exact ⟨ih he.1, he.2⟩
  | proofApp e f ihe ihf =>
    simp only [pfSubstKnown, pfProt, Bool.and_eq_true] at he ⊢
    exact ⟨ihe he.1, ihf he.2⟩
  | proofLam p e ih =>
    simp only [pfSubstKnown, pfProt, Bool.and_eq_true] at he ⊢
    exact ⟨he.1, ih he.2⟩
  | termLam _ e ih => exact ih he
  | typeApp e _ ih => exact ih he
  | typeLam e ih => exact ih he

theorem pfNoTypeLam_substKnown {σ : Name → Option Pf} {e : Pf}
    (he : pfNoTypeLam e = true)
    (hσ : ∀ n eh, σ n = some eh → pfNoTypeLam eh = true) :
    pfNoTypeLam (pfSubstKnown σ e) = true := by
  induction e with
  | hyp _ => rfl
  | known n =>
    simp only [pfSubstKnown]
    cases h : σ n with
    | none => rfl
    | some eh => exact hσ n eh h
  | termApp e _ ih => exact ih he
  | proofApp e f ihe ihf =>
    simp only [pfSubstKnown, pfNoTypeLam, Bool.and_eq_true] at he ⊢
    exact ⟨ihe he.1, ihf he.2⟩
  | proofLam _ e ih => exact ih he
  | termLam _ e ih => exact ih he
  | typeApp e _ ih => exact ih he
  | typeLam _ => simp [pfNoTypeLam] at he

/-- Monotonicity of `PfRefIdx` under extending `KnownTrie` without overwriting existing entries. -/
theorem pfRefIdx_mono_kt {env : TermEnv} {kt1 kt2 : KnownTrie}
    (hsub : ∀ n p, ktGetFn kt1 n = .known p → ktGetFn kt2 n = .known p)
    {c : Ctx} {e : Pf} {q : Tm} (h : PfRefIdx env kt1 c e q) :
    PfRefIdx env kt2 c e q := by
  induction h with
  | hyp hnth => exact .hyp hnth
  | known hget hnorm =>
    exact .known (ktGet_iff.mpr (hsub _ _ (ktGet_iff.mp hget).symm).symm) hnorm
  | termApp _ hm hdm hinst hnorm ih => exact .termApp ih hm hdm hinst hnorm
  | proofApp _ _ ihe ihf => exact .proofApp ihe ihf
  | termLam hpl hsh _ ih => exact .termLam hpl hsh ih
  | proofLam hp hnorm _ ih => exact .proofLam hp hnorm ih
  | typeApp hpl _ htinst ih => exact .typeApp hpl ih htinst
  | typeLam _ ih => exact .typeLam ih

/-- Monotonicity of `PfLazy` under extending `KnownTrie`. -/
theorem pfLazy_mono_kt {env : TermEnv} {kt1 kt2 : KnownTrie}
    (hsub : ∀ n p, ktGetFn kt1 n = .known p → ktGetFn kt2 n = .known p)
    {c : Ctx} {e : Pf} {q : Tm} (h : PfLazy env kt1 c e q) :
    PfLazy env kt2 c e q := by
  induction h with
  | hyp hnth => exact .hyp hnth
  | known hget =>
    exact .known (ktGet_iff.mpr (hsub _ _ (ktGet_iff.mp hget).symm).symm)
  | termApp _ hwh hm hinst ih => exact .termApp ih hwh hm hinst
  | proofApp _ hwh _ hconv ihe ihf => exact .proofApp ihe hwh ihf hconv
  | termLam hpl hsh _ ih => exact .termLam hpl hsh ih
  | proofLam hp _ ih => exact .proofLam hp ih
  | typeApp hpl _ hwh htinst ih => exact .typeApp hpl ih hwh htinst
  | typeLam _ ih => exact .typeLam ih

/-- **Direct Syntactic Reference Cut (`pfRefIdx_substKnown`):**
When every hole fill `σ n` is monomorphic, literal syntactic substitution `pfSubstKnown σ e`
preserves `PfRefIdx` directly. For arbitrary polymorphic hole fills (containing `Pf.typeLam`),
see `pfRefIdx_cut_poly` and `thmCheckLazy_relative_sound` below. -/
theorem pfRefIdx_substKnown {env : TermEnv} {kt_ext kt_base : KnownTrie}
    {σ : Name → Option Pf}
    (hcompat : ∀ n p, ktGetFn kt_ext n = .known p →
      (σ n = none ∧ ktGetFn kt_base n = .known p) ∨
      (∃ eh, σ n = some eh ∧ pfNoTypeLam eh = true ∧
        ∀ q_nf, TmNormTT env.tt p q_nf → PfRefIdx env kt_base (.ctx .z .nil .nil) eh q_nf))
    {c : Ctx} {e : Pf} {q : Tm}
    (h : PfRefIdx env kt_ext c e q) :
    PfRefIdx env kt_base c (pfSubstKnown σ e) q := by
  induction h with
  | hyp hnth => exact .hyp hnth
  | @known c0 n p q0 hget hnorm =>
    simp only [pfSubstKnown]
    rcases hcompat n p (ktGet_iff.mp hget).symm with ⟨hnone, hbase⟩ | ⟨eh, hsome, hmono, hpf⟩
    · rw [hnone]
      exact .known (ktGet_iff.mpr hbase.symm) hnorm
    · rw [hsome]
      cases c0 with
      | ctx d ts hs =>
        have h0 := hpf q0 hnorm
        have hwk := pfRefIdx_weaken_ctx (d1 := .z) (d2 := d) (ts1 := .nil) (ts2 := ts)
          (hs1 := .nil) (hs2 := hs) hmono (by simp [UNat.toNat_z]) h0
        simpa [tpsAppendFn, tmsAppendFn] using hwk
  | termApp _ hm hdm hinst hnorm ih => exact .termApp ih hm hdm hinst hnorm
  | proofApp _ _ ihe ihf => exact .proofApp ihe ihf
  | termLam hpl hsh _ ih => exact .termLam hpl hsh ih
  | proofLam hp hnorm _ ih => exact .proofLam hp hnorm ih
  | typeApp hpl _ htinst ih => exact .typeApp hpl ih htinst
  | typeLam _ ih => exact .typeLam ih

theorem pfProt_substKnown_mem {σ : Name → Option Pf} {e : Pf}
    (he : pfProt e = true)
    (hσ : ∀ n ∈ pfKnowns e, ∀ eh, σ n = some eh → pfProt eh = true) :
    pfProt (pfSubstKnown σ e) = true := by
  induction e with
  | hyp _ => rfl
  | known n =>
    simp only [pfSubstKnown]
    cases h : σ n with
    | none => rfl
    | some eh => exact hσ n (List.mem_singleton_self n) eh h
  | termApp e m ih =>
    simp only [pfSubstKnown, pfProt, Bool.and_eq_true] at he ⊢
    exact ⟨ih he.1 hσ, he.2⟩
  | proofApp e f ihe ihf =>
    simp only [pfSubstKnown, pfProt, Bool.and_eq_true] at he ⊢
    exact ⟨ihe he.1 (fun n hn => hσ n (List.mem_append_left _ hn)),
           ihf he.2 (fun n hn => hσ n (List.mem_append_right _ hn))⟩
  | proofLam p e ih =>
    simp only [pfSubstKnown, pfProt, Bool.and_eq_true] at he ⊢
    exact ⟨he.1, ih he.2 hσ⟩
  | termLam _ e ih => exact ih he hσ
  | typeApp e _ ih => exact ih he hσ
  | typeLam e ih => exact ih he hσ

theorem pfKnowns_in_kt_of_pfRefIdx {env : TermEnv} {kt : KnownTrie} {c : Ctx} {e : Pf} {q : Tm}
    (h : PfRefIdx env kt c e q) :
    ∀ n ∈ pfKnowns e, ∃ p, ktGetFn kt n = .known p := by
  induction h with
  | hyp _ => intro _ hn; cases hn
  | known hget _ =>
    intro m hm
    simp only [pfKnowns, List.mem_singleton] at hm
    subst hm
    exact ⟨_, (ktGet_iff.mp hget).symm⟩
  | termApp _ _ _ _ _ ih => exact ih
  | proofApp _ _ ihe ihf =>
    intro m hm
    simp only [pfKnowns, List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ihe m h1
    · exact ihf m h2
  | termLam _ _ _ ih => exact ih
  | proofLam _ _ _ ih => exact ih
  | typeApp _ _ _ ih => exact ih
  | typeLam _ ih => exact ih

theorem pfKnowns_in_kt_of_pfLazy {env : TermEnv} {kt : KnownTrie} {c : Ctx} {e : Pf} {q : Tm}
    (h : PfLazy env kt c e q) :
    ∀ n ∈ pfKnowns e, ∃ p, ktGetFn kt n = .known p := by
  induction h with
  | hyp _ => intro _ hn; cases hn
  | known hget =>
    intro m hm
    simp only [pfKnowns, List.mem_singleton] at hm
    subst hm
    exact ⟨_, (ktGet_iff.mp hget).symm⟩
  | termApp _ _ _ _ ih => exact ih
  | proofApp _ _ _ _ ihe ihf =>
    intro m hm
    simp only [pfKnowns, List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ihe m h1
    · exact ihf m h2
  | termLam _ _ _ ih => exact ih
  | proofLam _ _ ih => exact ih
  | typeApp _ _ _ _ ih => exact ih
  | typeLam _ ih => exact ih

/-- **Direct Lazy Kernel Syntactic Cut (`pfLazy_substKnown`):**
When each hole `(n, p)` is filled by a closed monomorphic proof `σ n` whose inferred
lazy proposition is `p`, substituting `σ` into `PfLazy env kt_ext c e q` directly yields
`PfLazy env kt_base c (pfSubstKnown σ e) q`. -/
theorem pfLazy_substKnown {env : TermEnv} {kt_ext kt_base : KnownTrie}
    {σ : Name → Option Pf}
    (hcompat : ∀ n p, ktGetFn kt_ext n = .known p →
      (σ n = none ∧ ktGetFn kt_base n = .known p) ∨
      (∃ eh, σ n = some eh ∧ pfNoTypeLam eh = true ∧
        PfLazy env kt_base (.ctx .z .nil .nil) eh p))
    {c : Ctx} {e : Pf} {q : Tm}
    (h : PfLazy env kt_ext c e q) :
    PfLazy env kt_base c (pfSubstKnown σ e) q := by
  induction h with
  | hyp hnth => exact .hyp hnth
  | @known c0 n p hget =>
    simp only [pfSubstKnown]
    rcases hcompat n p (ktGet_iff.mp hget).symm with ⟨hnone, hbase⟩ | ⟨eh, hsome, hmono, hpf⟩
    · rw [hnone]
      exact .known (ktGet_iff.mpr hbase.symm)
    · rw [hsome]
      cases c0 with
      | ctx d ts hs =>
        have hwk := pfLazy_weaken_ctx (d1 := .z) (d2 := d) (ts1 := .nil) (ts2 := ts)
          (hs1 := .nil) (hs2 := hs) hmono (by simp [UNat.toNat_z]) hpf
        simpa [tpsAppendFn, tmsAppendFn] using hwk
  | termApp _ hwh hm hinst ih => exact .termApp ih hwh hm hinst
  | proofApp _ hwh _ hconv ihe ihf => exact .proofApp ihe hwh ihf hconv
  | termLam hpl hsh _ ih => exact .termLam hpl hsh ih
  | proofLam hp _ ih => exact .proofLam hp ih
  | typeApp hpl _ hwh htinst ih => exact .typeApp hpl ih hwh htinst
  | typeLam _ ih => exact .typeLam ih

theorem thmCheckLazy_cut_exact {env : TermEnv} {kt_ext kt_base : KnownTrie}
    {σ : Name → Option Pf}
    (hcompat : ∀ n p, ktGetFn kt_ext n = .known p →
      (σ n = none ∧ ktGetFn kt_base n = .known p) ∨
      (∃ eh, σ n = some eh ∧ pfProt eh = true ∧ pfNoTypeLam eh = true ∧
        PfLazy env kt_base (.ctx .z .nil .nil) eh p))
    {P : Tm} {e : Pf}
    (hlazy : ThmCheckLazy env kt_ext P e) :
    ThmCheckLazy env kt_base P (pfSubstKnown σ e) := by
  obtain ⟨hP_prot, he_prot, hP_isprop, q, hpf, hconv⟩ := hlazy
  have hσ_prot : ∀ n ∈ pfKnowns e, ∀ eh, σ n = some eh → pfProt eh = true := by
    intro n hn eh hsome
    obtain ⟨p, hget⟩ := pfKnowns_in_kt_of_pfLazy hpf n hn
    rcases hcompat n p hget with ⟨hnone, _⟩ | ⟨eh', hsome', hprot, _, _⟩
    · rw [hnone] at hsome; cases hsome
    · rw [hsome'] at hsome; cases hsome; exact hprot
  refine ⟨hP_prot, pfProt_substKnown_mem he_prot hσ_prot, hP_isprop, q, ?_, hconv⟩
  exact pfLazy_substKnown (fun n p hget =>
    match hcompat n p hget with
    | Or.inl h1 => Or.inl h1
    | Or.inr ⟨eh, hsome, _, hmono, hpf'⟩ => Or.inr ⟨eh, hsome, hmono, hpf'⟩) hpf

/-! ### Section 3.1: `TpPlain`/`TmInferEnv` Characterization, `tmFtv`/`tmProt`, and de Bruijn Algebra -/

theorem tpPlain_iff_shape_ftv (d : Nat) (a : Tp) :
    tpPlain d a = true ↔ tpPlainShape a = true ∧ tpFtv a ≤ d := by
  induction a with
  | var i => simp [tpPlain, tpPlainShape, tpFtv]; omega
  | prop => simp [tpPlain, tpPlainShape, tpFtv]
  | base _ => simp [tpPlain, tpPlainShape, tpFtv]
  | arr a b iha ihb =>
    simp only [tpPlain, tpPlainShape, tpFtv, Bool.and_eq_true, Nat.max_le]
    rw [iha, ihb]
    tauto
  | all _ => simp [tpPlain, tpPlainShape]

theorem tpPlain_rel_iff {d : UNat} {a : Tp} :
    TpPlain d a .t ↔ tpPlainShape a = true ∧ tpFtv a ≤ d.toNat := by
  rw [tpPlain_iff]
  have h1 : MBool.t = ofBool (tpPlain d.toNat a) ↔ tpPlain d.toNat a = true := by
    cases tpPlain d.toNat a <;> simp [ofBool]
  rw [h1, tpPlain_iff_shape_ftv]

theorem tmInferEnv_ftv_le {env : TermEnv} {d : UNat} {ts : TpList} {m : Tm} {ty : Tp}
    (h : TmInferEnv env d ts m ty) : tmFtv m ≤ d.toNat := by
  induction h with
  | db _ | prim _ | named _ _ => exact Nat.zero_le _
  | app _ _ ihf ihx => simp only [tmFtv]; omega
  | typeApp hpl _ _ ih =>
    have hftv := (tpPlain_rel_iff.mp hpl).2
    simp only [tmFtv]; omega
  | lam hpl _ ih =>
    have hftv := (tpPlain_rel_iff.mp hpl).2
    simp only [tmFtv]; omega
  | typeLam _ _ ih =>
    simp only [UNat.toNat_s] at ih
    simp only [tmFtv]; omega
  | imp _ _ ihp ihq => simp only [tmFtv]; omega
  | all hpl _ ih =>
    have hftv := (tpPlain_rel_iff.mp hpl).2
    simp only [tmFtv]; omega

theorem tmInferEnv_of_plainInfer_ftv {env : TermEnv} {d : UNat} {ts : TpList} {m : Tm} {ty : Tp}
    (hp : TmPlainInfer env ts m ty) (hftv : tmFtv m ≤ d.toNat) :
    TmInferEnv env d ts m ty := by
  induction hp generalizing d with
  | db hn => exact .db (tpsNth_iff.mpr hn)
  | prim hp => exact .prim (primsNth_iff.mpr hp.symm)
  | named hg hi => exact .named (ttGet_iff.mpr hg.symm) hi
  | app _ _ ihf ihx =>
    simp only [tmFtv, Nat.max_le] at hftv
    exact .app (ihf hftv.1) (ihx hftv.2)
  | typeApp hsh _ ih =>
    simp only [tmFtv, Nat.max_le] at hftv
    exact .typeApp (tpPlain_rel_iff.mpr ⟨hsh, hftv.2⟩) (ih hftv.1) (tpInst_iff.mpr rfl)
  | lam hsh _ ih =>
    simp only [tmFtv, Nat.max_le] at hftv
    exact .lam (tpPlain_rel_iff.mpr ⟨hsh, hftv.1⟩) (ih hftv.2)
  | typeLam _ ih =>
    simp only [tmFtv] at hftv
    exact .typeLam (tpsShift1_iff.mpr rfl) (ih (d := .s d) (by simp only [UNat.toNat_s]; omega))
  | imp _ _ ihp ihq =>
    simp only [tmFtv, Nat.max_le] at hftv
    exact .imp (ihp hftv.1) (ihq hftv.2)
  | all hsh _ ih =>
    simp only [tmFtv, Nat.max_le] at hftv
    exact .all (tpPlain_rel_iff.mpr ⟨hsh, hftv.1⟩) (ih hftv.2)

theorem tmInferEnv_iff_plainInfer_ftv {env : TermEnv} {d : UNat} {ts : TpList} {m : Tm} {ty : Tp} :
    TmInferEnv env d ts m ty ↔ TmPlainInfer env ts m ty ∧ tmFtv m ≤ d.toNat :=
  ⟨fun h => ⟨tmPlainInfer_of_inferEnv h, tmInferEnv_ftv_le h⟩,
   fun ⟨hp, hf⟩ => tmInferEnv_of_plainInfer_ftv hp hf⟩

theorem tmIsPropEnv_ftv_le {env : TermEnv} {d : UNat} {ts : TpList} {m : Tm}
    (h : TmIsPropEnv env d ts m) : tmFtv m ≤ d.toNat := by
  induction h with
  | typeAll _ ih => simp only [UNat.toNat_s] at ih; simp only [tmFtv]; omega
  | db hi | named hi | prim hi | app hi | lam hi | imp hi | all hi | typeApp hi | typeLam hi =>
    exact tmInferEnv_ftv_le hi

@[simp] theorem tmFtv_shift (c k : Nat) (m : Tm) : tmFtv (tmShift c k m) = tmFtv m := by
  induction m generalizing c <;> simp [tmShift, tmFtv, *]

theorem tpFtv_shift_le (c k : Nat) (a : Tp) : tpFtv (tpShift c k a) ≤ tpFtv a + k := by
  induction a generalizing c with
  | var i =>
    simp only [tpShift, tpFtv]
    split
    · omega
    · rw [UNat.toNat_ofNat]; omega
  | prop | base _ => simp [tpShift, tpFtv]
  | arr x y ihx ihy =>
    simp only [tpShift, tpFtv]
    have := ihx c; have := ihy c; omega
  | all x ih =>
    simp only [tpShift, tpFtv]
    have := ih (c + 1); omega

theorem tpFtv_inst_le (d : Nat) (t a : Tp) :
    tpFtv (tpInst d t a) ≤ max (tpFtv a - 1) (max (tpFtv t + d) d) := by
  induction a generalizing d with
  | var i =>
    simp only [tpInst, tpFtv]
    split
    · simp only [tpFtv]; omega
    · split
      · have h := tpFtv_shift_le 0 d t; omega
      · simp only [tpFtv, UNat.toNat_ofNat]; omega
  | prop | base _ => simp [tpInst, tpFtv]
  | arr x y ihx ihy =>
    simp only [tpInst, tpFtv]
    have := ihx d; have := ihy d; omega
  | all x ih =>
    simp only [tpInst, tpFtv]
    have := ih (d + 1); omega

theorem tpFtv_inst_bound {d n : Nat} {t a : Tp}
    (ht : tpFtv t ≤ n) (ha : tpFtv a ≤ d + 1 + n) :
    tpFtv (tpInst d t a) ≤ d + n := by
  induction a generalizing d with
  | var i =>
    simp only [tpInst, tpFtv] at ha ⊢
    split
    · simp only [tpFtv]; omega
    · split
      · have h := tpFtv_shift_le 0 d t; omega
      · simp only [tpFtv, UNat.toNat_ofNat]; omega
  | prop | base _ => simp [tpInst, tpFtv]
  | arr x y ihx ihy =>
    simp only [tpInst, tpFtv, Nat.max_le] at ha ⊢
    exact ⟨ihx ha.1, ihy ha.2⟩
  | all x ih =>
    simp only [tpInst, tpFtv] at ha ⊢
    have h1 := ih (d := d + 1) (by omega)
    omega

theorem tmFtv_inst_le (d : Nat) (n m : Tm) :
    tmFtv (tmInst d n m) ≤ max (tmFtv m) (tmFtv n) := by
  induction m generalizing d with
  | db i =>
    simp only [tmInst, tmFtv]
    split
    · simp [tmFtv]
    · split
      · rw [tmFtv_shift]; omega
      · simp [tmFtv]
  | named _ | prim _ => simp [tmInst, tmFtv]
  | app f x ihf ihx => simp only [tmInst, tmFtv]; have := ihf d; have := ihx d; omega
  | lam a b ih => simp only [tmInst, tmFtv]; have := ih (d + 1); omega
  | imp p q ihp ihq => simp only [tmInst, tmFtv]; have := ihp d; have := ihq d; omega
  | all a b ih => simp only [tmInst, tmFtv]; have := ih (d + 1); omega
  | typeApp f a ih => simp only [tmInst, tmFtv]; have := ih d; omega
  | typeLam b ih => simp only [tmInst, tmFtv]; have := ih d; omega
  | typeAll b ih => simp only [tmInst, tmFtv]; have := ih d; omega

theorem tmFtv_tinst_bound {d n : Nat} {t : Tp} {m : Tm}
    (ht : tpFtv t ≤ n) (hm : tmFtv m ≤ d + 1 + n) :
    tmFtv (tmTInst d t m) ≤ d + n := by
  induction m generalizing d with
  | db _ | named _ | prim _ => simp [tmTInst, tmFtv]
  | app f x ihf ihx =>
    simp only [tmTInst, tmFtv, Nat.max_le] at hm ⊢
    exact ⟨ihf hm.1, ihx hm.2⟩
  | lam a b ih =>
    simp only [tmTInst, tmFtv, Nat.max_le] at hm ⊢
    exact ⟨tpFtv_inst_bound ht hm.1, ih hm.2⟩
  | imp p q ihp ihq =>
    simp only [tmTInst, tmFtv, Nat.max_le] at hm ⊢
    exact ⟨ihp hm.1, ihq hm.2⟩
  | all a b ih =>
    simp only [tmTInst, tmFtv, Nat.max_le] at hm ⊢
    exact ⟨tpFtv_inst_bound ht hm.1, ih hm.2⟩
  | typeApp f a ih =>
    simp only [tmTInst, tmFtv, Nat.max_le] at hm ⊢
    exact ⟨ih hm.1, tpFtv_inst_bound ht hm.2⟩
  | typeLam b ih =>
    simp only [tmTInst, tmFtv] at hm ⊢
    have h1 := ih (d := d + 1) (by omega)
    omega
  | typeAll b ih =>
    simp only [tmTInst, tmFtv] at hm ⊢
    have h1 := ih (d := d + 1) (by omega)
    omega

theorem tpDown_ftv_le {c : UNat} {a r : Tp} (h : TpDown c a r) :
    tpFtv r ≤ max (tpFtv a - 1) c.toNat := by
  induction h with
  | @varLt c0 i hc =>
    have hlt : i.toNat < c0.toNat := by
      have h1 := natCmp_iff.mp hc
      cases h2 : compare i.toNat c0.toNat with
      | lt => exact Nat.compare_eq_lt.mp h2
      | eq => simp [h2, RuleModuleBindings.cmpOfOrdering] at h1
      | gt => simp [h2, RuleModuleBindings.cmpOfOrdering] at h1
    simp only [tpFtv]; omega
  | varGt _ => simp [tpFtv, UNat.toNat_s]
  | prop | base => simp [tpFtv]
  | arr _ _ iha ihb => simp only [tpFtv]; omega
  | all _ ih => simp only [tpFtv, UNat.toNat_s] at ih ⊢; omega

theorem tpDown0_ftv_le {a r : Tp} (h : TpDown .z a r) : tpFtv r ≤ tpFtv a - 1 := by
  have := tpDown_ftv_le h; simp only [UNat.toNat_z] at this; omega

theorem tmDown_ftv_le {c : UNat} {m r : Tm} (h : TmDown c m r) : tmFtv r ≤ tmFtv m := by
  induction h with
  | dbLt | dbGt | named | prim => exact Nat.le_refl _
  | app _ _ ihf ihx => simp only [tmFtv]; omega
  | lam _ ih => simp only [tmFtv]; omega
  | imp _ _ ihp ihq => simp only [tmFtv]; omega
  | all _ ih => simp only [tmFtv]; omega
  | tapp _ ih => simp only [tmFtv]; omega
  | tlam _ ih => simp only [tmFtv]; omega
  | tall _ ih => simp only [tmFtv]; omega

theorem tmTDown_ftv_le {c : UNat} {m r : Tm} (h : TmTDown c m r) :
    tmFtv r ≤ max (tmFtv m - 1) c.toNat := by
  induction h with
  | db | named | prim => simp [tmFtv]
  | app _ _ ihf ihx => simp only [tmFtv]; omega
  | lam ha _ ihb => have := tpDown_ftv_le ha; simp only [tmFtv]; omega
  | imp _ _ ihp ihq => simp only [tmFtv]; omega
  | all ha _ ihb => have := tpDown_ftv_le ha; simp only [tmFtv]; omega
  | tapp _ ha ihf => have := tpDown_ftv_le ha; simp only [tmFtv]; omega
  | tlam _ ih => simp only [tmFtv, UNat.toNat_s] at ih ⊢; omega
  | tall _ ih => simp only [tmFtv, UNat.toNat_s] at ih ⊢; omega

theorem tmTDown0_ftv_le {m r : Tm} (h : TmTDown .z m r) : tmFtv r ≤ tmFtv m - 1 := by
  have := tmTDown_ftv_le h; simp only [UNat.toNat_z] at this; omega

mutual
  theorem tmNf_ftv_le : ∀ {m r : Tm}, TmNf m r → tmFtv r ≤ tmFtv m
    | _, _, .db | _, _, .named | _, _, .prim => Nat.le_refl _
    | _, _, .app hf hx happ => by
      have h1 := tmNf_ftv_le hf
      have h2 := tmNf_ftv_le hx
      have h3 := nfApp_ftv_le happ
      simp only [tmFtv] at h3 ⊢; omega
    | _, _, .lam hb hl => by
      have h1 := tmNf_ftv_le hb
      have h2 := nfLam_ftv_le hl
      simp only [tmFtv] at h2 ⊢; omega
    | _, _, .imp hp hq => by
      have h1 := tmNf_ftv_le hp; have h2 := tmNf_ftv_le hq
      simp only [tmFtv]; omega
    | _, _, .all hb => by
      have h1 := tmNf_ftv_le hb; simp only [tmFtv]; omega
    | _, _, .typeApp hf happ => by
      have h1 := tmNf_ftv_le hf
      have h2 := nfTApp_ftv_le happ
      simp only [tmFtv] at h2 ⊢; omega
    | _, _, .typeLam hb hl => by
      have h1 := tmNf_ftv_le hb
      have h2 := nfTLam_ftv_le hl
      simp only [tmFtv] at h2 ⊢; omega
    | _, _, .typeAll hb => by
      have h1 := tmNf_ftv_le hb; simp only [tmFtv]; omega

  theorem nfApp_ftv_le : ∀ {f x r : Tm}, NfApp f x r → tmFtv r ≤ max (tmFtv f) (tmFtv x)
    | .lam a b, x, _, .beta hi hn => by
      have h1 := tmNf_ftv_le hn
      rw [tmInst_iff.mp hi] at h1
      have h2 := tmFtv_inst_le 0 x b
      simp only [UNat.toNat_z] at h1
      simp only [tmFtv]; omega
    | _, _, _, .db | _, _, _, .named | _, _, _, .prim | _, _, _, .app
    | _, _, _, .imp | _, _, _, .all | _, _, _, .typeApp | _, _, _, .typeLam
    | _, _, _, .typeAll => Nat.le_refl _

  theorem nfLam_ftv_le : ∀ {a : Tp} {b r : Tm}, NfLam a b r → tmFtv r ≤ max (tpFtv a) (tmFtv b)
    | _, _, _, .app heta => nfEta_ftv_le heta
    | _, _, _, .db | _, _, _, .named | _, _, _, .prim | _, _, _, .lam
    | _, _, _, .imp | _, _, _, .all | _, _, _, .typeApp | _, _, _, .typeLam
    | _, _, _, .typeAll => Nat.le_refl _

  theorem nfEta_ftv_le : ∀ {a : Tp} {f x r : Tm}, NfEta a f x r →
      tmFtv r ≤ max (tpFtv a) (max (tmFtv f) (tmFtv x))
    | _, _, _, _, .eta _ hd => by
      have h := tmDown_ftv_le hd; omega
    | _, _, _, _, .etaFree _ | _, _, _, _, .noDb | _, _, _, _, .noNamed
    | _, _, _, _, .noPrim | _, _, _, _, .noApp | _, _, _, _, .noLam
    | _, _, _, _, .noImp | _, _, _, _, .noAll | _, _, _, _, .noTApp
    | _, _, _, _, .noTLam | _, _, _, _, .noTAll => Nat.le_refl _

  theorem nfTApp_ftv_le : ∀ {f : Tm} {a : Tp} {r : Tm}, NfTApp f a r →
      tmFtv r ≤ max (tmFtv f) (tpFtv a)
    | .typeLam b, a, _, .tbeta hi hn => by
      have h1 := tmNf_ftv_le hn
      rw [tmTInst_iff.mp hi] at h1
      simp only [UNat.toNat_z] at h1
      have h2 := tmFtv_tinst_bound (d := 0) (n := max (tmFtv b - 1) (tpFtv a)) (t := a) (m := b)
        (Nat.le_max_right _ _) (by omega)
      simp only [tmFtv, Nat.zero_add] at h2 ⊢; omega
    | _, _, _, .db | _, _, _, .named | _, _, _, .prim | _, _, _, .app
    | _, _, _, .lam | _, _, _, .imp | _, _, _, .all | _, _, _, .typeApp
    | _, _, _, .typeAll => Nat.le_refl _

  theorem nfTLam_ftv_le : ∀ {b r : Tm}, NfTLam b r → tmFtv r ≤ tmFtv b - 1
    | _, _, .typeApp hteta => nfTEta_ftv_le hteta
    | _, _, .db | _, _, .named | _, _, .prim | _, _, .app | _, _, .lam
    | _, _, .imp | _, _, .all | _, _, .typeLam | _, _, .typeAll => Nat.le_refl _

  theorem nfTEta_ftv_le : ∀ {f : Tm} {a : Tp} {r : Tm}, NfTEta f a r →
      tmFtv r ≤ max (tmFtv f) (tpFtv a) - 1
    | _, _, _, .teta _ hd => by
      have h := tmTDown0_ftv_le hd; omega
    | _, _, _, .tetaFree _ | _, _, _, .noVar | _, _, _, .noProp
    | _, _, _, .noBase | _, _, _, .noArr | _, _, _, .noAll => Nat.le_refl _
end

theorem tmNormTT_ftv_le {tt : TermTrie} (hclosed : ClosedProtDefs tt) {m r : Tm}
    (h : TmNormTT tt m r) : tmFtv r ≤ tmFtv m := by
  cases h with
  | mk hd hnf => exact Nat.le_trans (tmNf_ftv_le hnf) (tmDeltaTT_ftv_le hclosed hd)

@[simp] theorem tmFv_tshift (c k : Nat) (m : Tm) : tmFv (tmTShift c k m) = tmFv m := by
  induction m generalizing c <;> simp [tmTShift, tmFv, *]

@[simp] theorem tmFv_tinst (d : Nat) (t : Tp) (m : Tm) : tmFv (tmTInst d t m) = tmFv m := by
  induction m generalizing d <;> simp [tmTInst, tmFv, *]

theorem tmFv_shift_le (c k : Nat) (m : Tm) : tmFv (tmShift c k m) ≤ tmFv m + k := by
  induction m generalizing c with
  | db i =>
    simp only [tmShift, tmFv]
    split
    · omega
    · rw [UNat.toNat_ofNat]; omega
  | named _ | prim _ => simp [tmShift, tmFv]
  | app f x ihf ihx => simp only [tmShift, tmFv]; have := ihf c; have := ihx c; omega
  | lam _ b ih => simp only [tmShift, tmFv]; have := ih (c + 1); omega
  | imp p q ihp ihq => simp only [tmShift, tmFv]; have := ihp c; have := ihq c; omega
  | all _ b ih => simp only [tmShift, tmFv]; have := ih (c + 1); omega
  | typeApp f _ ih => simp only [tmShift, tmFv]; exact ih c
  | typeLam b ih => simp only [tmShift, tmFv]; exact ih c
  | typeAll b ih => simp only [tmShift, tmFv]; exact ih c

theorem tmFv_inst_bound {d n : Nat} {u m : Tm}
    (hu : tmFv u ≤ n) (hm : tmFv m ≤ d + 1 + n) :
    tmFv (tmInst d u m) ≤ d + n := by
  induction m generalizing d with
  | db i =>
    simp only [tmInst, tmFv] at hm ⊢
    split
    · simp only [tmFv]; omega
    · split
      · have h := tmFv_shift_le 0 d u; omega
      · simp only [tmFv, UNat.toNat_ofNat]; omega
  | named _ | prim _ => simp [tmInst, tmFv]
  | app f x ihf ihx =>
    simp only [tmInst, tmFv, Nat.max_le] at hm ⊢
    exact ⟨ihf hm.1, ihx hm.2⟩
  | lam _ b ih =>
    simp only [tmInst, tmFv] at hm ⊢
    have h := ih (d := d + 1) (by omega); omega
  | imp p q ihp ihq =>
    simp only [tmInst, tmFv, Nat.max_le] at hm ⊢
    exact ⟨ihp hm.1, ihq hm.2⟩
  | all _ b ih =>
    simp only [tmInst, tmFv] at hm ⊢
    have h := ih (d := d + 1) (by omega); omega
  | typeApp f _ ih =>
    simp only [tmInst, tmFv] at hm ⊢; exact ih hm
  | typeLam b ih =>
    simp only [tmInst, tmFv] at hm ⊢; exact ih hm
  | typeAll b ih =>
    simp only [tmInst, tmFv] at hm ⊢; exact ih hm

theorem tmProt_shift {c k : Nat} {m : Tm} (h : tmProt m = true) :
    tmProt (tmShift c k m) = true := by
  induction m generalizing c with
  | db _ | named _ | prim _ => rfl
  | app f x ihf ihx =>
    simp only [tmProt, tmShift, Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1, ihx h.2⟩
  | lam _ b ih => exact ih h
  | imp p q ihp ihq =>
    simp only [tmProt, tmShift, Bool.and_eq_true] at h ⊢
    exact ⟨ihp h.1, ihq h.2⟩
  | all _ b ih => exact ih h
  | typeApp f _ _ =>
    simp only [tmProt, tmShift, Bool.and_eq_true, beq_iff_eq] at h ⊢
    rw [tmShift_fv_noop (by omega)]
    exact h
  | typeLam b _ =>
    simp only [tmProt, tmShift, Bool.and_eq_true, beq_iff_eq] at h ⊢
    rw [tmShift_fv_noop (by omega)]
    exact h
  | typeAll b _ =>
    simp only [tmProt, tmShift, Bool.and_eq_true, beq_iff_eq] at h ⊢
    rw [tmShift_fv_noop (by omega)]
    exact h

theorem tmProt_inst {d : Nat} {n m : Tm} (hn : tmProt n = true) (hm : tmProt m = true) :
    tmProt (tmInst d n m) = true := by
  induction m generalizing d with
  | db i =>
    simp only [tmInst]
    split
    · rfl
    · split
      · exact tmProt_shift hn
      · rfl
  | named _ | prim _ => rfl
  | app f x ihf ihx =>
    simp only [tmProt, tmInst, Bool.and_eq_true] at hm ⊢
    exact ⟨ihf hm.1, ihx hm.2⟩
  | lam _ b ih => exact ih hm
  | imp p q ihp ihq =>
    simp only [tmProt, tmInst, Bool.and_eq_true] at hm ⊢
    exact ⟨ihp hm.1, ihq hm.2⟩
  | all _ b ih => exact ih hm
  | typeApp f _ _ =>
    simp only [tmProt, tmInst, Bool.and_eq_true, beq_iff_eq] at hm ⊢
    rw [tmInst_fv_noop (by omega)]
    exact hm
  | typeLam b _ =>
    simp only [tmProt, tmInst, Bool.and_eq_true, beq_iff_eq] at hm ⊢
    rw [tmInst_fv_noop (by omega)]
    exact hm
  | typeAll b _ =>
    simp only [tmProt, tmInst, Bool.and_eq_true, beq_iff_eq] at hm ⊢
    rw [tmInst_fv_noop (by omega)]
    exact hm

@[simp] theorem tmProt_tinst (d : Nat) (t : Tp) (m : Tm) :
    tmProt (tmTInst d t m) = tmProt m := by
  induction m generalizing d <;> simp [tmProt, tmTInst, *]

/-! ### `Tm` Shifting and Instantiation Commutation -/

theorem tmShift_le_add {c1 c2 k1 k2 : Nat} (h1 : c1 ≤ c2) (h2 : c2 ≤ c1 + k1) (m : Tm) :
    tmShift c2 k2 (tmShift c1 k1 m) = tmShift c1 (k1 + k2) m := by
  induction m generalizing c1 c2 with
  | db i =>
    simp only [tmShift, Tm.db.injEq]
    by_cases hi : i.toNat < c1
    · have hi2 : i.toNat < c2 := by omega
      simp [hi, hi2]
    · have hi2 : ¬ k1 + i.toNat < c2 := by omega
      simp only [ite_eq_right hi, UNat.toNat_ofNat, ite_eq_right hi2]
      congr 1; omega
  | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmShift, ihf h1 h2, ihx h1 h2]
  | lam _ b ih => simp [tmShift, ih (c1 := c1 + 1) (c2 := c2 + 1) (by omega) (by omega)]
  | imp p q ihp ihq => simp [tmShift, ihp h1 h2, ihq h1 h2]
  | all _ b ih => simp [tmShift, ih (c1 := c1 + 1) (c2 := c2 + 1) (by omega) (by omega)]
  | typeApp f _ ih => simp [tmShift, ih h1 h2]
  | typeLam b ih => simp [tmShift, ih h1 h2]
  | typeAll b ih => simp [tmShift, ih h1 h2]

theorem tmShift_comm {c1 c2 k1 k2 : Nat} (hle : c1 ≤ c2) (m : Tm) :
    tmShift (c2 + k1) k2 (tmShift c1 k1 m) = tmShift c1 k1 (tmShift c2 k2 m) := by
  induction m generalizing c1 c2 with
  | db i =>
    simp only [tmShift, Tm.db.injEq]
    by_cases h1 : i.toNat < c1
    · have h2 : i.toNat < c2 := by omega
      have h3 : i.toNat < c2 + k1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : i.toNat < c2
      · have h3 : k1 + i.toNat < c2 + k1 := by omega
        simp [h1, h2, h3, UNat.toNat_ofNat]
      · have h3 : ¬ k1 + i.toNat < c2 + k1 := by omega
        have h4 : ¬ k2 + i.toNat < c1 := by omega
        simp only [ite_eq_right h1, ite_eq_right h2, UNat.toNat_ofNat, ite_eq_right h3, ite_eq_right h4]
        congr 1; omega
  | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmShift, ihf hle, ihx hle]
  | lam _ b ih =>
    simp only [tmShift, Tm.lam.injEq, true_and]
    have := ih (c1 := c1 + 1) (c2 := c2 + 1) (by omega)
    simpa [Nat.add_right_comm] using this
  | imp p q ihp ihq => simp [tmShift, ihp hle, ihq hle]
  | all _ b ih =>
    simp only [tmShift, Tm.all.injEq, true_and]
    have := ih (c1 := c1 + 1) (c2 := c2 + 1) (by omega)
    simpa [Nat.add_right_comm] using this
  | typeApp f _ ih => simp [tmShift, ih hle]
  | typeLam b ih => simp [tmShift, ih hle]
  | typeAll b ih => simp [tmShift, ih hle]

theorem tmInst_tmShift_cancel (d : Nat) (n m : Tm) :
    tmInst d n (tmShift d 1 m) = m := by
  induction m generalizing d with
  | db i =>
    simp only [tmShift, tmInst]
    by_cases h : i.toNat < d
    · simp [h]
    · have h1 : ¬ 1 + i.toNat < d := by omega
      have h2 : 1 + i.toNat ≠ d := by omega
      simp only [ite_eq_right h, UNat.toNat_ofNat, ite_eq_right h1, ite_eq_right h2]
      have heq : 1 + i.toNat - 1 = i.toNat := by omega
      rw [heq, UNat.ofNat_toNat]
  | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmShift, tmInst, ihf, ihx]
  | lam _ b ih => simp [tmShift, tmInst, ih]
  | imp p q ihp ihq => simp [tmShift, tmInst, ihp, ihq]
  | all _ b ih => simp [tmShift, tmInst, ih]
  | typeApp f _ ih => simp [tmShift, tmInst, ih]
  | typeLam b ih => simp [tmShift, tmInst, ih]
  | typeAll b ih => simp [tmShift, tmInst, ih]

theorem tmShift_tmInst_ge {c d k : Nat} (hle : c ≤ d) (n m : Tm) :
    tmShift c k (tmInst d n m) = tmInst (d + k) n (tmShift c k m) := by
  induction m generalizing c d with
  | db i =>
    simp only [tmShift, tmInst]
    by_cases h1 : i.toNat < c
    · have h2 : i.toNat < d := by omega
      have h3 : i.toNat < d + k := by omega
      simp [h1, h2, h3, tmShift]
    · by_cases h2 : i.toNat < d
      · have h3 : k + i.toNat < d + k := by omega
        simp [h1, h2, h3, tmShift, UNat.toNat_ofNat]
      · by_cases h3 : i.toNat = d
        · have h4 : ¬ k + i.toNat < d + k := by omega
          have h5 : k + i.toNat = d + k := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          simp only [UNat.toNat_ofNat, ite_eq_right h4, ite_eq_left h5]
          exact tmShift_le_add (Nat.zero_le c) (by omega) n
        · have h4 : ¬ k + i.toNat < d + k := by omega
          have h5 : k + i.toNat ≠ d + k := by omega
          have h6 : ¬ i.toNat - 1 < c := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          simp only [tmShift, UNat.toNat_ofNat, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]
          congr 2; omega
  | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmShift, tmInst, ihf hle, ihx hle]
  | lam _ b ih =>
    simp only [tmShift, tmInst, Tm.lam.injEq, true_and]
    have := ih (c := c + 1) (d := d + 1) (by omega)
    simpa [Nat.add_right_comm] using this
  | imp p q ihp ihq => simp [tmShift, tmInst, ihp hle, ihq hle]
  | all _ b ih =>
    simp only [tmShift, tmInst, Tm.all.injEq, true_and]
    have := ih (c := c + 1) (d := d + 1) (by omega)
    simpa [Nat.add_right_comm] using this
  | typeApp f _ ih => simp [tmShift, tmInst, ih hle]
  | typeLam b ih => simp [tmShift, tmInst, ih hle]
  | typeAll b ih => simp [tmShift, tmInst, ih hle]

theorem tmShift_tmInst_le {c d k : Nat} (hle : d ≤ c) (n m : Tm) :
    tmShift c k (tmInst d n m) = tmInst d (tmShift (c - d) k n) (tmShift (c + 1) k m) := by
  induction m generalizing c d with
  | db i =>
    simp only [tmShift, tmInst]
    by_cases h1 : i.toNat < d
    · have h2 : i.toNat < c := by omega
      have h3 : i.toNat < c + 1 := by omega
      simp [h1, h2, h3, tmShift]
    · by_cases h2 : i.toNat = d
      · have h3 : i.toNat < c + 1 := by omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3]
        simp only [ite_eq_right h1, ite_eq_left h2]
        have hcomm := tmShift_comm (c1 := 0) (c2 := c - d) (k1 := d) (k2 := k) (Nat.zero_le _) n
        have hcd : c - d + d = c := Nat.sub_add_cancel hle
        rw [hcd] at hcomm
        exact hcomm
      · by_cases h3 : i.toNat < c + 1
        · have h4 : i.toNat - 1 < c := by omega
          simp [h1, h2, h3, h4, tmShift, UNat.toNat_ofNat]
        · have h4 : ¬ i.toNat - 1 < c := by omega
          have h5 : ¬ k + i.toNat < d := by omega
          have h6 : k + i.toNat ≠ d := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          simp only [tmShift, UNat.toNat_ofNat, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]
          congr 2; omega
  | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmShift, tmInst, ihf hle, ihx hle]
  | lam _ b ih =>
    simp only [tmShift, tmInst, Tm.lam.injEq, true_and]
    have := ih (c := c + 1) (d := d + 1) (by omega)
    simpa [Nat.succ_sub_succ] using this
  | imp p q ihp ihq => simp [tmShift, tmInst, ihp hle, ihq hle]
  | all _ b ih =>
    simp only [tmShift, tmInst, Tm.all.injEq, true_and]
    have := ih (c := c + 1) (d := d + 1) (by omega)
    simpa [Nat.succ_sub_succ] using this
  | typeApp f _ ih => simp [tmShift, tmInst, ih hle]
  | typeLam b ih => simp [tmShift, tmInst, ih hle]
  | typeAll b ih => simp [tmShift, tmInst, ih hle]

theorem tmInst_tmInst {d1 d2 : Nat} (hle : d1 ≤ d2) (u v m : Tm) :
    tmInst d2 u (tmInst d1 v m) = tmInst d1 (tmInst (d2 - d1) u v) (tmInst (d2 + 1) u m) := by
  induction m generalizing d1 d2 with
  | db i =>
    simp only [tmInst]
    by_cases h1 : i.toNat < d1
    · have h2 : i.toNat < d2 := by omega
      have h3 : i.toNat < d2 + 1 := by omega
      simp [h1, h2, h3, tmInst]
    · by_cases h2 : i.toNat = d1
      · have h3 : i.toNat < d2 + 1 := by omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3]
        simp only [tmInst, ite_eq_right h1, ite_eq_left h2]
        have := (tmShift_tmInst_ge (c := 0) (d := d2 - d1) (k := d1) (Nat.zero_le _) u v).symm
        have hcd : d2 - d1 + d1 = d2 := Nat.sub_add_cancel hle
        rw [hcd] at this
        exact this
      · by_cases h3 : i.toNat < d2 + 1
        · have h4 : i.toNat - 1 < d2 := by omega
          simp [h1, h2, h3, h4, tmInst, UNat.toNat_ofNat]
        · by_cases h4 : i.toNat = d2 + 1
          · have h5 : ¬ i.toNat - 1 < d2 := by omega
            have h6 : i.toNat - 1 = d2 := by omega
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
            simp only [tmInst, UNat.toNat_ofNat, ite_eq_right h5, ite_eq_left h6]
            have hsh : tmShift 0 (d2 + 1) u = tmShift d1 1 (tmShift 0 d2 u) :=
              (tmShift_le_add (c1 := 0) (c2 := d1) (k1 := d2) (k2 := 1) (Nat.zero_le _) (by omega) u).symm
            rw [hsh, tmInst_tmShift_cancel]
          · have h5 : ¬ i.toNat - 1 < d2 := by omega
            have h6 : ¬ i.toNat - 1 = d2 := by omega
            have h7 : ¬ i.toNat - 1 < d1 := by omega
            have h8 : ¬ i.toNat - 1 = d1 := by omega
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
            simp only [tmInst, UNat.toNat_ofNat, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8]
  | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmInst, ihf hle, ihx hle]
  | lam _ b ih =>
    simp only [tmInst, Tm.lam.injEq, true_and]
    have := ih (d1 := d1 + 1) (d2 := d2 + 1) (by omega)
    simpa [Nat.succ_sub_succ] using this
  | imp p q ihp ihq => simp [tmInst, ihp hle, ihq hle]
  | all _ b ih =>
    simp only [tmInst, Tm.all.injEq, true_and]
    have := ih (d1 := d1 + 1) (d2 := d2 + 1) (by omega)
    simpa [Nat.succ_sub_succ] using this
  | typeApp f _ ih => simp [tmInst, ih hle]
  | typeLam b ih => simp [tmInst, ih hle]
  | typeAll b ih => simp [tmInst, ih hle]

theorem tmTInst_tmTInst {d1 d2 : Nat} (hle : d1 ≤ d2) (u v : Tp) (m : Tm) :
    tmTInst d2 u (tmTInst d1 v m) = tmTInst d1 (tpInst (d2 - d1) u v) (tmTInst (d2 + 1) u m) := by
  induction m generalizing d1 d2 with
  | db _ | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmTInst, ihf hle, ihx hle]
  | lam a b ih => simp [tmTInst, tpInst_tpInst hle, ih hle]
  | imp p q ihp ihq => simp [tmTInst, ihp hle, ihq hle]
  | all a b ih => simp [tmTInst, tpInst_tpInst hle, ih hle]
  | typeApp f a ih => simp [tmTInst, tpInst_tpInst hle, ih hle]
  | typeLam b ih =>
    simp only [tmTInst, Tm.typeLam.injEq]
    have := ih (d1 := d1 + 1) (d2 := d2 + 1) (by omega)
    simpa [Nat.succ_sub_succ] using this
  | typeAll b ih =>
    simp only [tmTInst, Tm.typeAll.injEq]
    have := ih (d1 := d1 + 1) (d2 := d2 + 1) (by omega)
    simpa [Nat.succ_sub_succ] using this

theorem tmShift_tmTInst (c k d : Nat) (t : Tp) (m : Tm) :
    tmShift c k (tmTInst d t m) = tmTInst d t (tmShift c k m) := by
  induction m generalizing c d <;> simp [tmShift, tmTInst, *]

theorem tmTInst_tmInst (dt : Nat) (t : Tp) (d : Nat) (n m : Tm) (hbc : tmBindClosed m = true) :
    tmTInst dt t (tmInst d n m) = tmInst d (tmTInst dt t n) (tmTInst dt t m) := by
  induction m generalizing d dt with
  | db i =>
    simp only [tmInst, tmTInst]
    split
    · rfl
    · split
      · exact (tmShift_tmTInst 0 d dt t n).symm
      · rfl
  | named _ | prim _ => rfl
  | app f x ihf ihx =>
    simp only [tmBindClosed, Bool.and_eq_true] at hbc
    simp [tmInst, tmTInst, ihf _ _ hbc.1, ihx _ _ hbc.2]
  | lam a b ih => simp [tmInst, tmTInst, ih _ _ hbc]
  | imp p q ihp ihq =>
    simp only [tmBindClosed, Bool.and_eq_true] at hbc
    simp [tmInst, tmTInst, ihp _ _ hbc.1, ihq _ _ hbc.2]
  | all a b ih => simp [tmInst, tmTInst, ih _ _ hbc]
  | typeApp f a ih => simp [tmInst, tmTInst, ih _ _ hbc]
  | typeLam b _ =>
    simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at hbc
    simp only [tmInst, tmTInst, tmInst_fv_noop (by omega : tmFv b ≤ d),
      tmInst_fv_noop (by rw [tmFv_tinst]; omega : tmFv (tmTInst (dt + 1) t b) ≤ d)]
  | typeAll b _ =>
    simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at hbc
    simp only [tmInst, tmTInst, tmInst_fv_noop (by omega : tmFv b ≤ d),
      tmInst_fv_noop (by rw [tmFv_tinst]; omega : tmFv (tmTInst (dt + 1) t b) ≤ d)]

/-! ### Section 3.2: Syntactic Term-Shifting of `TmNf`, `TmNormTT`, and `PfRefIdx` -/

theorem tmFree_shift_lt {c k j : Nat} (hj : j < c) (m : Tm) :
    tmFree j (tmShift c k m) = tmFree j m := by
  induction m generalizing c j with
  | db i =>
    simp only [tmShift, tmFree]
    split
    · rfl
    · rw [UNat.toNat_ofNat]
      have h1 : (k + i.toNat == j) = false := by simp; omega
      have h2 : (i.toNat == j) = false := by simp; omega
      rw [h1, h2]
  | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmShift, tmFree, ihf hj, ihx hj]
  | lam _ b ih => simp [tmShift, tmFree, ih (c := c + 1) (j := j + 1) (by omega)]
  | imp p q ihp ihq => simp [tmShift, tmFree, ihp hj, ihq hj]
  | all _ b ih => simp [tmShift, tmFree, ih (c := c + 1) (j := j + 1) (by omega)]
  | typeApp f _ ih => simp [tmShift, tmFree, ih hj]
  | typeLam b ih => simp [tmShift, tmFree, ih hj]
  | typeAll b ih => simp [tmShift, tmFree, ih hj]

theorem tmTFree_shift (c k j : Nat) (m : Tm) :
    tmTFree j (tmShift c k m) = tmTFree j m := by
  induction m generalizing c j <;> simp [tmShift, tmTFree, *]

theorem tmDown_shift {c k : Nat} {d : UNat} (hd : d.toNat ≤ c) {m r : Tm}
    (h : TmDown d m r) : TmDown d (tmShift (c + 1) k m) (tmShift c k r) := by
  induction h generalizing c with
  | @dbLt d0 i hc =>
    have hlt : i.toNat < d0.toNat := by
      have h1 := natCmp_iff.mp hc
      cases h2 : compare i.toNat d0.toNat with
      | lt => exact Nat.compare_eq_lt.mp h2
      | eq => simp [h2, RuleModuleBindings.cmpOfOrdering] at h1
      | gt => simp [h2, RuleModuleBindings.cmpOfOrdering] at h1
    have hi1 : i.toNat < c + 1 := by omega
    have hi2 : i.toNat < c := by omega
    simp only [tmShift, ite_eq_left hi1, ite_eq_left hi2]
    exact .dbLt hc
  | @dbGt d0 j hc =>
    have hgt : d0.toNat < j.toNat + 1 := by
      have h1 := natCmp_iff.mp hc
      simp only [UNat.toNat_s] at h1
      cases h2 : compare (j.toNat + 1) d0.toNat with
      | gt => exact Nat.compare_eq_gt.mp h2
      | lt => simp [h2, RuleModuleBindings.cmpOfOrdering] at h1
      | eq => simp [h2, RuleModuleBindings.cmpOfOrdering] at h1
    simp only [tmShift]
    by_cases hj : j.toNat < c
    · have hj1 : (UNat.s j).toNat < c + 1 := by simp [UNat.toNat_s]; omega
      simp only [ite_eq_left hj1, ite_eq_left hj]
      exact .dbGt hc
    · have hj1 : ¬ (UNat.s j).toNat < c + 1 := by simp [UNat.toNat_s]; omega
      simp only [ite_eq_right hj1, ite_eq_right hj]
      have hsucc : UNat.ofNat (k + (UNat.s j).toNat) = .s (UNat.ofNat (k + j.toNat)) := by
        simp only [UNat.toNat_s]
        have : k + (j.toNat + 1) = (k + j.toNat) + 1 := by omega
        rw [this]; rfl
      rw [hsucc]
      apply TmDown.dbGt
      rw [natCmp_iff, UNat.toNat_s, UNat.toNat_ofNat]
      have : d0.toNat < k + j.toNat + 1 := by omega
      simp [Nat.compare_eq_gt.mpr this, RuleModuleBindings.cmpOfOrdering]
  | named => exact .named
  | prim => exact .prim
  | app _ _ ihf ihx => exact .app (ihf hd) (ihx hd)
  | lam _ ih => exact .lam (ih (c := c + 1) (by simp only [UNat.toNat_s]; omega))
  | imp _ _ ihp ihq => exact .imp (ihp hd) (ihq hd)
  | all _ ih => exact .all (ih (c := c + 1) (by simp only [UNat.toNat_s]; omega))
  | tapp _ ih => exact .tapp (ih hd)
  | tlam _ ih => exact .tlam (ih hd)
  | tall _ ih => exact .tall (ih hd)

theorem tmTDown_shift {c k : Nat} {d : UNat} {m r : Tm}
    (h : TmTDown d m r) : TmTDown d (tmShift c k m) (tmShift c k r) := by
  induction h generalizing c with
  | db => exact .db
  | named => exact .named
  | prim => exact .prim
  | app _ _ ihf ihx => exact .app ihf ihx
  | lam ha _ ihb => exact .lam ha ihb
  | imp _ _ ihp ihq => exact .imp ihp ihq
  | all ha _ ihb => exact .all ha ihb
  | tapp _ ha ihf => exact .tapp ihf ha
  | tlam _ ih => exact .tlam ih
  | tall _ ih => exact .tall ih

mutual
  theorem tmNf_shift : ∀ {c k : Nat} {m r : Tm},
      TmNf m r → TmNf (tmShift c k m) (tmShift c k r)
    | _, _, _, _, .db => .db
    | _, _, _, _, .named => .named
    | _, _, _, _, .prim => .prim
    | _, _, _, _, .app hf hx happ =>
      .app (tmNf_shift hf) (tmNf_shift hx) (nfApp_shift happ)
    | _, _, _, _, .lam hb hl =>
      .lam (tmNf_shift hb) (nfLam_shift hl)
    | _, _, _, _, .imp hp hq => .imp (tmNf_shift hp) (tmNf_shift hq)
    | _, _, _, _, .all hb => .all (tmNf_shift hb)
    | _, _, _, _, .typeApp hf happ => .typeApp (tmNf_shift hf) (nfTApp_shift happ)
    | _, _, _, _, .typeLam hb hl => .typeLam (tmNf_shift hb) (nfTLam_shift hl)
    | _, _, _, _, .typeAll hb => .typeAll (tmNf_shift hb)

  theorem nfApp_shift : ∀ {c k : Nat} {f x r : Tm},
      NfApp f x r → NfApp (tmShift c k f) (tmShift c k x) (tmShift c k r)
    | c, k, .lam _ b, x, _, @NfApp.beta _ _ _ t _ hi hn => by
      have hnf' := tmNf_shift (c := c) (k := k) hn
      have hi' : TmInst .z (tmShift c k x) (tmShift (c + 1) k b) (tmShift c k t) := by
        rw [tmInst_iff, tmInst_iff.mp hi, UNat.toNat_z]
        have := tmShift_tmInst_le (c := c) (d := 0) (k := k) (Nat.zero_le c) x b
        simpa [Nat.sub_zero] using this
      exact .beta hi' hnf'
    | _, _, _, _, _, .db => .db
    | _, _, _, _, _, .named => .named
    | _, _, _, _, _, .prim => .prim
    | _, _, _, _, _, .app => .app
    | _, _, _, _, _, .imp => .imp
    | _, _, _, _, _, .all => .all
    | _, _, _, _, _, .typeApp => .typeApp
    | _, _, _, _, _, .typeLam => .typeLam
    | _, _, _, _, _, .typeAll => .typeAll

  theorem nfLam_shift : ∀ {c k : Nat} {a : Tp} {b r : Tm},
      NfLam a b r → NfLam a (tmShift (c + 1) k b) (tmShift c k r)
    | _, _, _, _, _, .app heta => .app (nfEta_shift heta)
    | _, _, _, _, _, .db => .db
    | _, _, _, _, _, .named => .named
    | _, _, _, _, _, .prim => .prim
    | _, _, _, _, _, .lam => .lam
    | _, _, _, _, _, .imp => .imp
    | _, _, _, _, _, .all => .all
    | _, _, _, _, _, .typeApp => .typeApp
    | _, _, _, _, _, .typeLam => .typeLam
    | _, _, _, _, _, .typeAll => .typeAll

  theorem nfEta_shift : ∀ {c k : Nat} {a : Tp} {f x r : Tm},
      NfEta a f x r → NfEta a (tmShift (c + 1) k f) (tmShift (c + 1) k x) (tmShift c k r)
    | c, k, _, _, _, _, .eta hfree hdown => by
      simp only [tmShift, UNat.toNat_z, Nat.zero_lt_succ, ↓reduceIte]
      refine .eta ?_ (tmDown_shift (d := .z) (Nat.zero_le c) hdown)
      rw [tmFree_iff, UNat.toNat_z, tmFree_shift_lt (Nat.zero_lt_succ c)]
      exact tmFree_iff.mp hfree
    | c, k, _, _, _, _, .etaFree hfree => by
      simp only [tmShift, UNat.toNat_z, Nat.zero_lt_succ, ↓reduceIte]
      refine .etaFree ?_
      rw [tmFree_iff, UNat.toNat_z, tmFree_shift_lt (Nat.zero_lt_succ c)]
      exact tmFree_iff.mp hfree
    | c, k, _, _, _, _, .noDb (i := i) => by
      simp only [tmShift]
      split
      · exact .noDb
      · have hsucc : UNat.ofNat (k + (UNat.s i).toNat) = .s (UNat.ofNat (k + i.toNat)) := by
          simp only [UNat.toNat_s]
          have : k + (i.toNat + 1) = (k + i.toNat) + 1 := by omega
          rw [this]; rfl
        rw [hsucc]
        exact .noDb
    | _, _, _, _, _, _, .noNamed => .noNamed
    | _, _, _, _, _, _, .noPrim => .noPrim
    | _, _, _, _, _, _, .noApp => .noApp
    | _, _, _, _, _, _, .noLam => .noLam
    | _, _, _, _, _, _, .noImp => .noImp
    | _, _, _, _, _, _, .noAll => .noAll
    | _, _, _, _, _, _, .noTApp => .noTApp
    | _, _, _, _, _, _, .noTLam => .noTLam
    | _, _, _, _, _, _, .noTAll => .noTAll

  theorem nfTApp_shift : ∀ {c k : Nat} {f : Tm} {a : Tp} {r : Tm},
      NfTApp f a r → NfTApp (tmShift c k f) a (tmShift c k r)
    | c, k, .typeLam b, a, _, @NfTApp.tbeta _ _ t _ hi hn => by
      have hnf' := tmNf_shift (c := c) (k := k) hn
      have hi' : TmTInst .z a (tmShift c k b) (tmShift c k t) := by
        rw [tmTInst_iff, tmTInst_iff.mp hi, UNat.toNat_z]
        exact tmShift_tmTInst c k 0 a b
      exact .tbeta hi' hnf'
    | _, _, _, _, _, .db => .db
    | _, _, _, _, _, .named => .named
    | _, _, _, _, _, .prim => .prim
    | _, _, _, _, _, .app => .app
    | _, _, _, _, _, .lam => .lam
    | _, _, _, _, _, .imp => .imp
    | _, _, _, _, _, .all => .all
    | _, _, _, _, _, .typeApp => .typeApp
    | _, _, _, _, _, .typeAll => .typeAll

  theorem nfTLam_shift : ∀ {c k : Nat} {b r : Tm},
      NfTLam b r → NfTLam (tmShift c k b) (tmShift c k r)
    | _, _, _, _, .typeApp hteta => .typeApp (nfTEta_shift hteta)
    | _, _, _, _, .db => .db
    | _, _, _, _, .named => .named
    | _, _, _, _, .prim => .prim
    | _, _, _, _, .app => .app
    | _, _, _, _, .lam => .lam
    | _, _, _, _, .imp => .imp
    | _, _, _, _, .all => .all
    | _, _, _, _, .typeLam => .typeLam
    | _, _, _, _, .typeAll => .typeAll

  theorem nfTEta_shift : ∀ {c k : Nat} {f : Tm} {a : Tp} {r : Tm},
      NfTEta f a r → NfTEta (tmShift c k f) a (tmShift c k r)
    | c, k, _, _, _, .teta hfree hdown => by
      refine .teta ?_ (tmTDown_shift hdown)
      rw [tmTFree_iff, UNat.toNat_z, tmTFree_shift]
      exact tmTFree_iff.mp hfree
    | c, k, _, _, _, .tetaFree hfree => by
      refine .tetaFree ?_
      rw [tmTFree_iff, UNat.toNat_z, tmTFree_shift]
      exact tmTFree_iff.mp hfree
    | _, _, _, _, _, .noVar => .noVar
    | _, _, _, _, _, .noProp => .noProp
    | _, _, _, _, _, .noBase => .noBase
    | _, _, _, _, _, .noArr => .noArr
    | _, _, _, _, _, .noAll => .noAll
end

theorem tmNormTT_shift {tt : TermTrie} (hclosed : ClosedProtDefs tt)
    {c k : Nat} {m r : Tm} (h : TmNormTT tt m r) :
    TmNormTT tt (tmShift c k m) (tmShift c k r) := by
  cases h with
  | mk hd hnf => exact .mk (tmDeltaTT_shift hclosed hd) (tmNf_shift hnf)

/-! ### Section 3.3: Finite Telescoping Substitutions (`applyTpListAt`, `applyTmTpListAt`, `applyTmListAt`) -/

def applyTpListAt (off : Nat) : List Tp → Tp → Tp
  | [], a => a
  | t :: rest, a => applyTpListAt off rest (tpInst off (tpShift 0 rest.length t) a)

def applyTpsTpListAt (off : Nat) (σ : List Tp) : TpList → TpList
  | .nil => .nil
  | .cons a rest => .cons (applyTpListAt off σ a) (applyTpsTpListAt off σ rest)

def applyTmTpListAt (off : Nat) : List Tp → Tm → Tm
  | [], m => m
  | t :: rest, m => applyTmTpListAt off rest (tmTInst off (tpShift 0 rest.length t) m)

def applyETmTpListAt (off : Nat) : List Tp → ETm → ETm
  | [], m => m
  | t :: rest, m => applyETmTpListAt off rest (etinst off (tpShift 0 rest.length t) m)

@[simp] theorem applyTpListAt_prop (off : Nat) (σ : List Tp) : applyTpListAt off σ .prop = .prop := by
  induction σ with | nil => rfl | cons _ _ ih => exact ih
@[simp] theorem applyTpListAt_base (off : Nat) (σ : List Tp) (i : UNat) : applyTpListAt off σ (.base i) = .base i := by
  induction σ with | nil => rfl | cons _ _ ih => exact ih
@[simp] theorem applyTpListAt_arr (off : Nat) (σ : List Tp) (a b : Tp) :
    applyTpListAt off σ (.arr a b) = .arr (applyTpListAt off σ a) (applyTpListAt off σ b) := by
  induction σ generalizing a b with | nil => rfl | cons _ _ ih => exact ih _ _
@[simp] theorem applyTpListAt_all (off : Nat) (σ : List Tp) (a : Tp) :
    applyTpListAt off σ (.all a) = .all (applyTpListAt (off + 1) σ a) := by
  induction σ generalizing a with | nil => rfl | cons _ _ ih => exact ih _

@[simp] theorem applyTmTpListAt_db (off : Nat) (σ : List Tp) (i : UNat) :
    applyTmTpListAt off σ (.db i) = .db i := by
  induction σ with | nil => rfl | cons _ _ ih => exact ih
@[simp] theorem applyTmTpListAt_named (off : Nat) (σ : List Tp) (n : Name) :
    applyTmTpListAt off σ (.named n) = .named n := by
  induction σ with | nil => rfl | cons _ _ ih => exact ih
@[simp] theorem applyTmTpListAt_prim (off : Nat) (σ : List Tp) (i : UNat) :
    applyTmTpListAt off σ (.prim i) = .prim i := by
  induction σ with | nil => rfl | cons _ _ ih => exact ih
@[simp] theorem applyTmTpListAt_app (off : Nat) (σ : List Tp) (f x : Tm) :
    applyTmTpListAt off σ (.app f x) = .app (applyTmTpListAt off σ f) (applyTmTpListAt off σ x) := by
  induction σ generalizing f x with | nil => rfl | cons _ _ ih => exact ih _ _
@[simp] theorem applyTmTpListAt_lam (off : Nat) (σ : List Tp) (a : Tp) (b : Tm) :
    applyTmTpListAt off σ (.lam a b) = .lam (applyTpListAt off σ a) (applyTmTpListAt off σ b) := by
  induction σ generalizing a b with | nil => rfl | cons _ _ ih => exact ih _ _
@[simp] theorem applyTmTpListAt_imp (off : Nat) (σ : List Tp) (p q : Tm) :
    applyTmTpListAt off σ (.imp p q) = .imp (applyTmTpListAt off σ p) (applyTmTpListAt off σ q) := by
  induction σ generalizing p q with | nil => rfl | cons _ _ ih => exact ih _ _
@[simp] theorem applyTmTpListAt_all (off : Nat) (σ : List Tp) (a : Tp) (b : Tm) :
    applyTmTpListAt off σ (.all a b) = .all (applyTpListAt off σ a) (applyTmTpListAt off σ b) := by
  induction σ generalizing a b with | nil => rfl | cons _ _ ih => exact ih _ _
@[simp] theorem applyTmTpListAt_typeApp (off : Nat) (σ : List Tp) (f : Tm) (a : Tp) :
    applyTmTpListAt off σ (.typeApp f a) = .typeApp (applyTmTpListAt off σ f) (applyTpListAt off σ a) := by
  induction σ generalizing f a with | nil => rfl | cons _ _ ih => exact ih _ _
@[simp] theorem applyTmTpListAt_typeLam (off : Nat) (σ : List Tp) (b : Tm) :
    applyTmTpListAt off σ (.typeLam b) = .typeLam (applyTmTpListAt (off + 1) σ b) := by
  induction σ generalizing b with | nil => rfl | cons _ _ ih => exact ih _
@[simp] theorem applyTmTpListAt_typeAll (off : Nat) (σ : List Tp) (b : Tm) :
    applyTmTpListAt off σ (.typeAll b) = .typeAll (applyTmTpListAt (off + 1) σ b) := by
  induction σ generalizing b with | nil => rfl | cons _ _ ih => exact ih _

theorem applyTpsTpListAt_eq (off : Nat) (σ : List Tp) (ts : TpList) :
    applyTpsTpListAt off σ ts =
      match σ with
      | [] => ts
      | t :: rest => applyTpsTpListAt off rest (tpsTInstFn off (tpShift 0 rest.length t) ts) := by
  cases σ with
  | nil =>
    induction ts with
    | nil => rfl
    | cons a rest ih => simp [applyTpsTpListAt, applyTpListAt, ih]
  | cons t rest =>
    induction ts with
    | nil => rfl
    | cons a l ih => simp [applyTpsTpListAt, applyTpListAt, tpsTInstFn, ih]

theorem applyTpListAt_cons_eq (off : Nat) (a : Tp) (σ : List Tp) (x : Tp) :
    applyTpListAt off (a :: σ) x = tpInst off a (applyTpListAt (off + 1) σ x) := by
  induction σ generalizing off a x with
  | nil => simp [applyTpListAt, tpShift_zero]
  | cons t rest ih =>
    simp only [applyTpListAt, List.length_cons]
    have hcomm := tpInst_tpInst (d1 := off) (d2 := off) (Nat.le_refl off)
      (tpShift 0 rest.length t) (tpShift 0 (rest.length + 1) a) x
    rw [Nat.sub_self] at hcomm
    have hsh : tpShift 0 (rest.length + 1) a = tpShift 0 1 (tpShift 0 rest.length a) :=
      (tpShift_le_add (c1 := 0) (c2 := 0) (k1 := rest.length) (k2 := 1) (Nat.le_refl 0) (Nat.zero_le _) a).symm
    have hcancel : tpInst 0 (tpShift 0 rest.length t) (tpShift 0 (rest.length + 1) a) = tpShift 0 rest.length a := by
      rw [hsh, tpInst_tpShift_cancel]
    rw [hcancel] at hcomm
    rw [hcomm]
    exact ih off a (tpInst (off + 1) (tpShift 0 rest.length t) x)

theorem applyTmTpListAt_cons_eq (off : Nat) (a : Tp) (σ : List Tp) (m : Tm) :
    applyTmTpListAt off (a :: σ) m = tmTInst off a (applyTmTpListAt (off + 1) σ m) := by
  induction σ generalizing off a m with
  | nil => simp [applyTmTpListAt, tpShift_zero]
  | cons t rest ih =>
    simp only [applyTmTpListAt, List.length_cons]
    have hcomm := tmTInst_tmTInst (d1 := off) (d2 := off) (Nat.le_refl off)
      (tpShift 0 rest.length t) (tpShift 0 (rest.length + 1) a) m
    rw [Nat.sub_self] at hcomm
    have hsh : tpShift 0 (rest.length + 1) a = tpShift 0 1 (tpShift 0 rest.length a) :=
      (tpShift_le_add (c1 := 0) (c2 := 0) (k1 := rest.length) (k2 := 1) (Nat.le_refl 0) (Nat.zero_le _) a).symm
    have hcancel : tpInst 0 (tpShift 0 rest.length t) (tpShift 0 (rest.length + 1) a) = tpShift 0 rest.length a := by
      rw [hsh, tpInst_tpShift_cancel]
    rw [hcancel] at hcomm
    rw [hcomm]
    exact ih off a (tmTInst (off + 1) (tpShift 0 rest.length t) m)

theorem applyTpListAt_var_lt {off : Nat} {σ : List Tp} {i : UNat} (hi : i.toNat < off) :
    applyTpListAt off σ (.var i) = .var i := by
  induction σ with
  | nil => rfl
  | cons t rest ih =>
    simp only [applyTpListAt, tpInst, ite_eq_left hi]
    exact ih

theorem applyTpListAt_shift_cancel (off : Nat) (σ : List Tp) (t : Tp) :
    applyTpListAt off σ (tpShift 0 (off + σ.length) t) = tpShift 0 off t := by
  induction σ generalizing t with
  | nil => simp [applyTpListAt]
  | cons u rest ih =>
    simp only [applyTpListAt, List.length_cons]
    have hsh : tpShift 0 (off + (rest.length + 1)) t = tpShift off 1 (tpShift 0 (off + rest.length) t) := by
      have := tpShift_le_add (c1 := 0) (c2 := off) (k1 := off + rest.length) (k2 := 1) (Nat.zero_le _) (by omega) t
      have heq : off + rest.length + 1 = off + (rest.length + 1) := by omega
      rw [heq] at this; exact this.symm
    rw [hsh, tpInst_tpShift_cancel]
    exact ih t

theorem applyTpListAt_var_mem {off : Nat} {σ : List Tp} {j : Nat} (hj : j < σ.length) :
    applyTpListAt off σ (.var (UNat.ofNat (off + j))) = tpShift 0 off (σ[j]'hj) := by
  induction σ generalizing j with
  | nil => cases hj
  | cons t rest ih =>
    cases j with
    | zero =>
      simp only [applyTpListAt, tpInst, UNat.toNat_ofNat, Nat.add_zero, Nat.lt_irrefl, ↓reduceIte,
        List.getElem_cons_zero]
      have hsh : tpShift 0 off (tpShift 0 rest.length t) = tpShift 0 (off + rest.length) t := by
        have := tpShift_le_add (c1 := 0) (c2 := 0) (k1 := rest.length) (k2 := off) (Nat.le_refl 0) (Nat.zero_le _) t
        rw [Nat.add_comm] at this; exact this
      rw [hsh, applyTpListAt_shift_cancel]
    | succ j' =>
      have hj' : j' < rest.length := by simp at hj; omega
      simp only [applyTpListAt, tpInst, UNat.toNat_ofNat, List.getElem_cons_succ]
      have h1 : ¬ off + (j' + 1) < off := by omega
      have h2 : off + (j' + 1) ≠ off := by omega
      rw [ite_eq_right h1, ite_eq_right h2]
      have heq : off + (j' + 1) - 1 = off + j' := by omega
      rw [heq]
      exact ih hj'

theorem applyTpListAt_keep_eq {off : Nat} {σ : List Tp} {a : Tp}
    (hftv : tpFtv a ≤ off + σ.length + 1) :
    applyTpListAt off (.var .z :: σ.map (tpShift 0 1)) a = applyTpListAt (off + 1) σ a := by
  induction a generalizing off with
  | var i =>
    simp only [tpFtv] at hftv
    by_cases hlt : i.toNat < off
    · rw [applyTpListAt_var_lt hlt, applyTpListAt_var_lt (by omega)]
    · by_cases heq : i.toNat = off
      · have hi : i = UNat.ofNat (off + 0) := by rw [← UNat.ofNat_toNat i, heq, Nat.add_zero]
        rw [hi, applyTpListAt_var_mem (j := 0) (by simp), applyTpListAt_var_lt (by rw [UNat.toNat_ofNat]; omega)]
        simp [tpShift, UNat.toNat_z]
      · set k := i.toNat - (off + 1)
        have hj : k < σ.length := by omega
        have hi : i = UNat.ofNat (off + (k + 1)) := by
          have hn : i.toNat = off + (k + 1) := by omega
          rw [← UNat.ofNat_toNat i, hn]
        have hi2 : i = UNat.ofNat ((off + 1) + k) := by
          have hn : i.toNat = (off + 1) + k := by omega
          rw [← UNat.ofNat_toNat i, hn]
        conv_lhs => rw [hi]
        rw [applyTpListAt_var_mem (j := k + 1) (by simp; omega)]
        conv_rhs => rw [hi2]
        rw [applyTpListAt_var_mem (j := k) hj]
        simp only [List.getElem_cons_succ, List.getElem_map]
        have := tpShift_le_add (c1 := 0) (c2 := 0) (k1 := 1) (k2 := off) (Nat.le_refl 0) (Nat.zero_le _) (σ[k]'hj)
        simpa [Nat.add_comm 1 off] using this
  | prop | base _ => simp
  | arr x y ihx ihy =>
    simp only [tpFtv, Nat.max_le] at hftv
    simp [ihx hftv.1, ihy hftv.2]
  | all x ih =>
    simp only [tpFtv] at hftv
    simp [ih (off := off + 1) (by omega)]

theorem applyTmTpListAt_keep_eq {off : Nat} {σ : List Tp} {m : Tm}
    (hftv : tmFtv m ≤ off + σ.length + 1) :
    applyTmTpListAt off (.var .z :: σ.map (tpShift 0 1)) m = applyTmTpListAt (off + 1) σ m := by
  induction m generalizing off with
  | db _ | named _ | prim _ => simp
  | app f x ihf ihx =>
    simp only [tmFtv, Nat.max_le] at hftv
    simp [ihf hftv.1, ihx hftv.2]
  | lam a b ih =>
    simp only [tmFtv, Nat.max_le] at hftv
    simp [applyTpListAt_keep_eq hftv.1, ih hftv.2]
  | imp p q ihp ihq =>
    simp only [tmFtv, Nat.max_le] at hftv
    simp [ihp hftv.1, ihq hftv.2]
  | all a b ih =>
    simp only [tmFtv, Nat.max_le] at hftv
    simp [applyTpListAt_keep_eq hftv.1, ih hftv.2]
  | typeApp f a ih =>
    simp only [tmFtv, Nat.max_le] at hftv
    simp [ih hftv.1, applyTpListAt_keep_eq hftv.2]
  | typeLam b ih =>
    simp only [tmFtv] at hftv
    simp [ih (off := off + 1) (by omega)]
  | typeAll b ih =>
    simp only [tmFtv] at hftv
    simp [ih (off := off + 1) (by omega)]

theorem applyTmTpListAt_ftv_noop {off : Nat} {σ : List Tp} {m : Tm} (hftv : tmFtv m ≤ off) :
    applyTmTpListAt off σ m = m := by
  induction σ with
  | nil => rfl
  | cons t rest ih =>
    simp only [applyTmTpListAt, tmTInst_ftv_noop hftv]
    exact ih

theorem tpPlainShape_applyTpListAt {off : Nat} {σ : List Tp} {a : Tp}
    (hσ : ∀ t ∈ σ, tpPlainShape t = true) (ha : tpPlainShape a = true) :
    tpPlainShape (applyTpListAt off σ a) = true := by
  induction σ generalizing a with
  | nil => exact ha
  | cons t rest ih =>
    have ht := hσ t (List.mem_cons_self ..)
    have htsh : tpPlainShape (tpShift 0 rest.length t) = true := by rw [tpPlainShape_shift]; exact ht
    exact ih (fun u hu => hσ u (List.mem_cons_of_mem t hu)) (tpPlainShape_inst htsh ha)

theorem tpFtv_applyTpListAt {off n : Nat} {σ : List Tp} {a : Tp}
    (hσ : ∀ t ∈ σ, tpFtv t ≤ n) (ha : tpFtv a ≤ off + σ.length + n) :
    tpFtv (applyTpListAt off σ a) ≤ off + n := by
  induction σ generalizing a with
  | nil => simpa [applyTpListAt] using ha
  | cons t rest ih =>
    have ht : tpFtv (tpShift 0 rest.length t) ≤ rest.length + n := by
      have h1 := tpFtv_shift_le 0 rest.length t
      have h2 := hσ t (List.mem_cons_self ..)
      omega
    have ha' : tpFtv (tpInst off (tpShift 0 rest.length t) a) ≤ off + rest.length + n := by
      have := tpFtv_inst_bound (d := off) (n := rest.length + n) (t := tpShift 0 rest.length t) (a := a) ht (by simp at ha; omega)
      omega
    exact ih (fun u hu => hσ u (List.mem_cons_of_mem t hu)) ha'

theorem tpPlain_applyTpListAt {d_tgt : UNat} {σ : List Tp} {a : Tp}
    (hσ : ∀ t ∈ σ, TpPlain d_tgt t .t)
    (ha : TpPlain (UNat.ofNat σ.length) a .t) :
    TpPlain d_tgt (applyTpListAt 0 σ a) .t := by
  rw [tpPlain_rel_iff] at ha ⊢
  rw [UNat.toNat_ofNat] at ha
  refine ⟨tpPlainShape_applyTpListAt (fun t ht => (tpPlain_rel_iff.mp (hσ t ht)).1) ha.1, ?_⟩
  have := tpFtv_applyTpListAt (off := 0) (n := d_tgt.toNat) (a := a)
    (fun t ht => (tpPlain_rel_iff.mp (hσ t ht)).2) (by omega)
  omega

theorem tmFtv_applyTmTpListAt {off n : Nat} {σ : List Tp} {m : Tm}
    (hσ : ∀ t ∈ σ, tpFtv t ≤ n) (hm : tmFtv m ≤ off + σ.length + n) :
    tmFtv (applyTmTpListAt off σ m) ≤ off + n := by
  induction σ generalizing m with
  | nil => simpa [applyTmTpListAt] using hm
  | cons t rest ih =>
    have ht : tpFtv (tpShift 0 rest.length t) ≤ rest.length + n := by
      have h1 := tpFtv_shift_le 0 rest.length t
      have h2 := hσ t (List.mem_cons_self ..)
      omega
    have hm' : tmFtv (tmTInst off (tpShift 0 rest.length t) m) ≤ off + rest.length + n := by
      have := tmFtv_tinst_bound (d := off) (n := rest.length + n) (t := tpShift 0 rest.length t) (m := m) ht (by simp at hm; omega)
      omega
    exact ih (fun u hu => hσ u (List.mem_cons_of_mem t hu)) hm'

@[simp] theorem tmFv_applyTmTpListAt (off : Nat) (σ : List Tp) (m : Tm) :
    tmFv (applyTmTpListAt off σ m) = tmFv m := by
  induction σ generalizing m with
  | nil => rfl
  | cons t rest ih => simp [applyTmTpListAt, ih]

@[simp] theorem tmProt_applyTmTpListAt (off : Nat) (σ : List Tp) (m : Tm) :
    tmProt (applyTmTpListAt off σ m) = tmProt m := by
  induction σ generalizing m with
  | nil => rfl
  | cons t rest ih => simp [applyTmTpListAt, ih]

@[simp] theorem tmBindClosed_applyTmTpListAt (off : Nat) (σ : List Tp) (m : Tm) :
    tmBindClosed (applyTmTpListAt off σ m) = tmBindClosed m := by
  induction σ generalizing m with
  | nil => rfl
  | cons t rest ih => simp [applyTmTpListAt, ih]

theorem tmPlainInfer_applyTmTpListAt {env : TermEnv} (henv : WellTypedEnv env)
    {off : Nat} {σ : List Tp} (hσ : ∀ t ∈ σ, tpPlainShape t = true)
    {ts : TpList} {m : Tm} {ty : Tp} (h : TmPlainInfer env ts m ty) :
    TmPlainInfer env (applyTpsTpListAt off σ ts) (applyTmTpListAt off σ m) (applyTpListAt off σ ty) := by
  induction σ generalizing ts m ty with
  | nil =>
    rw [applyTpsTpListAt_eq]; exact h
  | cons t rest ih =>
    rw [applyTpsTpListAt_eq]
    have ht : tpPlainShape (tpShift 0 rest.length t) = true := by
      rw [tpPlainShape_shift]; exact hσ t (List.mem_cons_self ..)
    exact ih (fun u hu => hσ u (List.mem_cons_of_mem t hu)) (tmPlainInfer_tinst henv ht h)

theorem tmGenProp_applyTmTpListAt {env : TermEnv} (henv : WellTypedEnv env)
    {off : Nat} {σ : List Tp} (hσ : ∀ t ∈ σ, tpPlainShape t = true)
    {ts : TpList} {m : Tm} (h : TmGenProp env ts m) :
    TmGenProp env (applyTpsTpListAt off σ ts) (applyTmTpListAt off σ m) := by
  induction σ generalizing ts m with
  | nil =>
    rw [applyTpsTpListAt_eq]; exact h
  | cons t rest ih =>
    rw [applyTpsTpListAt_eq]
    have ht : tpPlainShape (tpShift 0 rest.length t) = true := by
      rw [tpPlainShape_shift]; exact hσ t (List.mem_cons_self ..)
    exact ih (fun u hu => hσ u (List.mem_cons_of_mem t hu)) (tmGenProp_tinst henv ht h)

theorem tmDeltaTT_applyTmTpListAt {tt : TermTrie} (hclosed : ClosedProtDefs tt)
    {off : Nat} {σ : List Tp} {m dm : Tm} (h : TmDeltaTT tt m dm) :
    TmDeltaTT tt (applyTmTpListAt off σ m) (applyTmTpListAt off σ dm) := by
  induction σ generalizing m dm with
  | nil => exact h
  | cons t rest ih => exact ih (tmDeltaTT_tinst hclosed h)

theorem erase_applyTmTpListAt (off : Nat) (σ : List Tp) (m : Tm) :
    erase (applyTmTpListAt off σ m) = applyETmTpListAt off σ (erase m) := by
  induction σ generalizing m with
  | nil => rfl
  | cons t rest ih =>
    simp only [applyTmTpListAt, applyETmTpListAt, ih, erase_tinst]

theorem eConv_applyETmTpListAt {off : Nat} {σ : List Tp} {u v : ETm} (h : EConv u v) :
    EConv (applyETmTpListAt off σ u) (applyETmTpListAt off σ v) := by
  induction σ generalizing u v with
  | nil => exact h
  | cons t rest ih => exact ih (eConv_etinst h)

theorem tmShift_applyTmTpListAt (c k off : Nat) (σ : List Tp) (m : Tm) :
    tmShift c k (applyTmTpListAt off σ m) = applyTmTpListAt off σ (tmShift c k m) := by
  induction σ generalizing m with
  | nil => rfl
  | cons t rest ih =>
    simp only [applyTmTpListAt, ih, tmShift_tmTInst]

theorem tmInst_applyTmTpListAt (off : Nat) (σ : List Tp) (d : Nat) (n m : Tm)
    (hbc : tmBindClosed m = true) :
    applyTmTpListAt off σ (tmInst d n m) = tmInst d (applyTmTpListAt off σ n) (applyTmTpListAt off σ m) := by
  induction σ generalizing n m with
  | nil => rfl
  | cons t rest ih =>
    simp only [applyTmTpListAt, tmTInst_tmInst _ _ _ _ _ hbc]
    exact ih _ _ (by rw [tmBindClosed_tinst]; exact hbc)

theorem tpsLenFn_applyTpsTpListAt (off : Nat) (σ : List Tp) (ts : TpList) :
    tpsLenFn (applyTpsTpListAt off σ ts) = tpsLenFn ts := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp [applyTpsTpListAt, tpsLenFn, ih]

theorem plainCtx_applyTpsTpListAt {off : Nat} {σ : List Tp}
    (hσ : ∀ t ∈ σ, tpPlainShape t = true) {ts : TpList} (hts : PlainCtx ts) :
    PlainCtx (applyTpsTpListAt off σ ts) := by
  induction σ generalizing ts with
  | nil => rw [applyTpsTpListAt_eq]; exact hts
  | cons t rest ih =>
    rw [applyTpsTpListAt_eq]
    have ht : tpPlainShape (tpShift 0 rest.length t) = true := by
      rw [tpPlainShape_shift]; exact hσ t (List.mem_cons_self ..)
    exact ih (fun u hu => hσ u (List.mem_cons_of_mem t hu)) (plainCtx_tinst ht hts)

/-! ### Finite Telescoping Term Substitutions (`applyTmListAt`, `applyETmListAt`) -/

def applyTmListAt (off : Nat) : List Tm → Tm → Tm
  | [], m => m
  | u :: rest, m => applyTmListAt off rest (tmInst off (tmShift 0 rest.length u) m)

def applyETmListAt (off : Nat) : List ETm → ETm → ETm
  | [], m => m
  | u :: rest, m => applyETmListAt off rest (einst off (eshift 0 rest.length u) m)

@[simp] theorem applyTmListAt_named (off : Nat) (γ : List Tm) (n : Name) :
    applyTmListAt off γ (.named n) = .named n := by
  induction γ with | nil => rfl | cons _ _ ih => exact ih
@[simp] theorem applyTmListAt_prim (off : Nat) (γ : List Tm) (i : UNat) :
    applyTmListAt off γ (.prim i) = .prim i := by
  induction γ with | nil => rfl | cons _ _ ih => exact ih
@[simp] theorem applyTmListAt_app (off : Nat) (γ : List Tm) (f x : Tm) :
    applyTmListAt off γ (.app f x) = .app (applyTmListAt off γ f) (applyTmListAt off γ x) := by
  induction γ generalizing f x with | nil => rfl | cons _ _ ih => exact ih _ _
@[simp] theorem applyTmListAt_lam (off : Nat) (γ : List Tm) (a : Tp) (b : Tm) :
    applyTmListAt off γ (.lam a b) = .lam a (applyTmListAt (off + 1) γ b) := by
  induction γ generalizing b with | nil => rfl | cons _ _ ih => exact ih _
@[simp] theorem applyTmListAt_imp (off : Nat) (γ : List Tm) (p q : Tm) :
    applyTmListAt off γ (.imp p q) = .imp (applyTmListAt off γ p) (applyTmListAt off γ q) := by
  induction γ generalizing p q with | nil => rfl | cons _ _ ih => exact ih _ _
@[simp] theorem applyTmListAt_all (off : Nat) (γ : List Tm) (a : Tp) (b : Tm) :
    applyTmListAt off γ (.all a b) = .all a (applyTmListAt (off + 1) γ b) := by
  induction γ generalizing b with | nil => rfl | cons _ _ ih => exact ih _
@[simp] theorem applyTmListAt_typeApp (off : Nat) (γ : List Tm) (f : Tm) (a : Tp) :
    applyTmListAt off γ (.typeApp f a) = .typeApp (applyTmListAt off γ f) a := by
  induction γ generalizing f with | nil => rfl | cons _ _ ih => exact ih _
@[simp] theorem applyTmListAt_typeLam (off : Nat) (γ : List Tm) (b : Tm) :
    applyTmListAt off γ (.typeLam b) = .typeLam (applyTmListAt off γ b) := by
  induction γ generalizing b with | nil => rfl | cons _ _ ih => exact ih _
@[simp] theorem applyTmListAt_typeAll (off : Nat) (γ : List Tm) (b : Tm) :
    applyTmListAt off γ (.typeAll b) = .typeAll (applyTmListAt off γ b) := by
  induction γ generalizing b with | nil => rfl | cons _ _ ih => exact ih _

theorem applyTmListAt_cons_eq (off : Nat) (u : Tm) (γ : List Tm) (m : Tm) :
    applyTmListAt off (u :: γ) m = tmInst off u (applyTmListAt (off + 1) γ m) := by
  induction γ generalizing off u m with
  | nil => simp [applyTmListAt, tmShift_zero]
  | cons v rest ih =>
    simp only [applyTmListAt, List.length_cons]
    have hcomm := tmInst_tmInst (d1 := off) (d2 := off) (Nat.le_refl off)
      (tmShift 0 rest.length v) (tmShift 0 (rest.length + 1) u) m
    rw [Nat.sub_self] at hcomm
    have hsh : tmShift 0 (rest.length + 1) u = tmShift 0 1 (tmShift 0 rest.length u) :=
      (tmShift_le_add (c1 := 0) (c2 := 0) (k1 := rest.length) (k2 := 1) (Nat.le_refl 0) (Nat.zero_le _) u).symm
    have hcancel : tmInst 0 (tmShift 0 rest.length v) (tmShift 0 (rest.length + 1) u) = tmShift 0 rest.length u := by
      rw [hsh, tmInst_tmShift_cancel]
    rw [hcancel] at hcomm
    rw [hcomm]
    exact ih off u (tmInst (off + 1) (tmShift 0 rest.length v) m)

theorem applyTmListAt_db_lt {off : Nat} {γ : List Tm} {i : UNat} (hi : i.toNat < off) :
    applyTmListAt off γ (.db i) = .db i := by
  induction γ with
  | nil => rfl
  | cons u rest ih =>
    simp only [applyTmListAt, tmInst, ite_eq_left hi]
    exact ih

theorem applyTmListAt_shift_cancel (off : Nat) (γ : List Tm) (u : Tm) :
    applyTmListAt off γ (tmShift 0 (off + γ.length) u) = tmShift 0 off u := by
  induction γ generalizing u with
  | nil => simp [applyTmListAt]
  | cons v rest ih =>
    simp only [applyTmListAt, List.length_cons]
    have hsh : tmShift 0 (off + (rest.length + 1)) u = tmShift off 1 (tmShift 0 (off + rest.length) u) := by
      have := tmShift_le_add (c1 := 0) (c2 := off) (k1 := off + rest.length) (k2 := 1) (Nat.zero_le _) (by omega) u
      have heq : off + rest.length + 1 = off + (rest.length + 1) := by omega
      rw [heq] at this; exact this.symm
    rw [hsh, tmInst_tmShift_cancel]
    exact ih u

theorem applyTmListAt_db_mem {off : Nat} {γ : List Tm} {j : Nat} (hj : j < γ.length) :
    applyTmListAt off γ (.db (UNat.ofNat (off + j))) = tmShift 0 off (γ[j]'hj) := by
  induction γ generalizing j with
  | nil => cases hj
  | cons u rest ih =>
    cases j with
    | zero =>
      simp only [applyTmListAt, tmInst, UNat.toNat_ofNat, Nat.add_zero, Nat.lt_irrefl, ↓reduceIte,
        List.getElem_cons_zero]
      have hsh : tmShift 0 off (tmShift 0 rest.length u) = tmShift 0 (off + rest.length) u := by
        have := tmShift_le_add (c1 := 0) (c2 := 0) (k1 := rest.length) (k2 := off) (Nat.le_refl 0) (Nat.zero_le _) u
        rw [Nat.add_comm] at this; exact this
      rw [hsh, applyTmListAt_shift_cancel]
    | succ j' =>
      have hj' : j' < rest.length := by simp at hj; omega
      simp only [applyTmListAt, tmInst, UNat.toNat_ofNat, List.getElem_cons_succ]
      have h1 : ¬ off + (j' + 1) < off := by omega
      have h2 : off + (j' + 1) ≠ off := by omega
      rw [ite_eq_right h1, ite_eq_right h2]
      have heq : off + (j' + 1) - 1 = off + j' := by omega
      rw [heq]
      exact ih hj'

theorem applyTmListAt_keep_eq {off : Nat} {γ : List Tm} {m : Tm}
    (hfv : tmFv m ≤ off + γ.length + 1) :
    applyTmListAt off (.db .z :: γ.map (tmShift 0 1)) m = applyTmListAt (off + 1) γ m := by
  induction m generalizing off with
  | db i =>
    simp only [tmFv] at hfv
    by_cases hlt : i.toNat < off
    · rw [applyTmListAt_db_lt hlt, applyTmListAt_db_lt (by omega)]
    · by_cases heq : i.toNat = off
      · have hi : i = UNat.ofNat (off + 0) := by rw [← UNat.ofNat_toNat i, heq, Nat.add_zero]
        rw [hi, applyTmListAt_db_mem (j := 0) (by simp), applyTmListAt_db_lt (by rw [UNat.toNat_ofNat]; omega)]
        simp [tmShift, UNat.toNat_z]
      · set k := i.toNat - (off + 1)
        have hj : k < γ.length := by omega
        have hi : i = UNat.ofNat (off + (k + 1)) := by
          have hn : i.toNat = off + (k + 1) := by omega
          rw [← UNat.ofNat_toNat i, hn]
        have hi2 : i = UNat.ofNat ((off + 1) + k) := by
          have hn : i.toNat = (off + 1) + k := by omega
          rw [← UNat.ofNat_toNat i, hn]
        conv_lhs => rw [hi]
        rw [applyTmListAt_db_mem (j := k + 1) (by simp; omega)]
        conv_rhs => rw [hi2]
        rw [applyTmListAt_db_mem (j := k) hj]
        simp only [List.getElem_cons_succ, List.getElem_map]
        have := tmShift_le_add (c1 := 0) (c2 := 0) (k1 := 1) (k2 := off) (Nat.le_refl 0) (Nat.zero_le _) (γ[k]'hj)
        simpa [Nat.add_comm 1 off] using this
  | named _ | prim _ => simp
  | app f x ihf ihx =>
    simp only [tmFv, Nat.max_le] at hfv
    simp [ihf hfv.1, ihx hfv.2]
  | lam _ b ih =>
    simp only [tmFv] at hfv
    simp [ih (off := off + 1) (by omega)]
  | imp p q ihp ihq =>
    simp only [tmFv, Nat.max_le] at hfv
    simp [ihp hfv.1, ihq hfv.2]
  | all _ b ih =>
    simp only [tmFv] at hfv
    simp [ih (off := off + 1) (by omega)]
  | typeApp f _ ih => simp only [tmFv] at hfv; simp [ih hfv]
  | typeLam b ih => simp only [tmFv] at hfv; simp [ih hfv]
  | typeAll b ih => simp only [tmFv] at hfv; simp [ih hfv]

theorem applyTmListAt_shift_comm (off : Nat) (γ : List Tm) (m : Tm) :
    applyTmListAt (off + 1) γ (tmShift off 1 m) = tmShift off 1 (applyTmListAt off γ m) := by
  induction γ generalizing m with
  | nil => rfl
  | cons u rest ih =>
    simp only [applyTmListAt]
    have h := (tmShift_tmInst_ge (c := off) (d := off) (k := 1) (Nat.le_refl off)
      (tmShift 0 rest.length u) m).symm
    rw [h]
    exact ih (tmInst off (tmShift 0 rest.length u) m)

theorem applyTmListAt_cons_shift_cancel (off : Nat) (u : Tm) (γ : List Tm) (m : Tm) :
    applyTmListAt off (u :: γ) (tmShift off 1 m) = applyTmListAt off γ m := by
  rw [applyTmListAt_cons_eq, applyTmListAt_shift_comm, tmInst_tmShift_cancel]

theorem applyTmListAt_fv_noop {off : Nat} {γ : List Tm} {m : Tm} (hfv : tmFv m ≤ off) :
    applyTmListAt off γ m = m := by
  induction γ with
  | nil => rfl
  | cons u rest ih =>
    simp only [applyTmListAt, tmInst_fv_noop hfv]
    exact ih

theorem tmFtv_applyTmListAt {off n : Nat} {γ : List Tm} {m : Tm}
    (hγ : ∀ u ∈ γ, tmFtv u ≤ n) (hm : tmFtv m ≤ n) :
    tmFtv (applyTmListAt off γ m) ≤ n := by
  induction γ generalizing m with
  | nil => exact hm
  | cons u rest ih =>
    have hu : tmFtv u ≤ n := hγ u (List.mem_cons_self ..)
    have h1 := tmFtv_inst_le off (tmShift 0 rest.length u) m
    rw [tmFtv_shift] at h1
    exact ih (fun v hv => hγ v (List.mem_cons_of_mem u hv)) (by omega)

theorem tmProt_applyTmListAt {off : Nat} {γ : List Tm} {m : Tm}
    (hγ : ∀ u ∈ γ, tmProt u = true) (hm : tmProt m = true) :
    tmProt (applyTmListAt off γ m) = true := by
  induction γ generalizing m with
  | nil => exact hm
  | cons u rest ih =>
    have hu := tmProt_shift (c := 0) (k := rest.length) (hγ u (List.mem_cons_self ..))
    exact ih (fun v hv => hγ v (List.mem_cons_of_mem u hv)) (tmProt_inst hu hm)

theorem tmBindClosed_applyTmListAt {off : Nat} {γ : List Tm} {m : Tm}
    (hγ : ∀ u ∈ γ, tmBindClosed u = true) (hm : tmBindClosed m = true) :
    tmBindClosed (applyTmListAt off γ m) = true := by
  induction γ generalizing m with
  | nil => exact hm
  | cons u rest ih =>
    have hu := tmBindClosed_shift (c := 0) (k := rest.length) (hγ u (List.mem_cons_self ..))
    exact ih (fun v hv => hγ v (List.mem_cons_of_mem u hv)) (tmBindClosed_inst hu hm)

/-- Term-list substitution typing witness: `γ` assigns well-typed terms in `ts_tgt` to each entry
of `ts_src` (in order). -/
inductive TermSubOk (env : TermEnv) (d_tgt : UNat) (ts_tgt : TpList) : TpList → List Tm → Prop
  | nil : TermSubOk env d_tgt ts_tgt .nil []
  | cons {a : Tp} {ts_rest : TpList} {u : Tm} {γ_rest : List Tm} :
      tmProt u = true →
      TmInferEnv env d_tgt ts_tgt u a →
      TermSubOk env d_tgt ts_tgt ts_rest γ_rest →
      TermSubOk env d_tgt ts_tgt (.cons a ts_rest) (u :: γ_rest)

theorem TermSubOk.length_eq {env : TermEnv} {d_tgt : UNat} {ts_tgt ts_src : TpList} {γ : List Tm}
    (h : TermSubOk env d_tgt ts_tgt ts_src γ) : γ.length = tpsLenFn ts_src := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [tpsLenFn, ih]

theorem TermSubOk.prot_mem {env : TermEnv} {d_tgt : UNat} {ts_tgt ts_src : TpList} {γ : List Tm}
    (h : TermSubOk env d_tgt ts_tgt ts_src γ) : ∀ u ∈ γ, tmProt u = true := by
  induction h with
  | nil => intro _ hu; cases hu
  | cons hprot _ _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact hprot
    · exact ih v hmem

theorem TermSubOk.ftv_mem {env : TermEnv} {d_tgt : UNat} {ts_tgt ts_src : TpList} {γ : List Tm}
    (h : TermSubOk env d_tgt ts_tgt ts_src γ) : ∀ u ∈ γ, tmFtv u ≤ d_tgt.toNat := by
  induction h with
  | nil => intro _ hu; cases hu
  | cons _ hinf _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact tmInferEnv_ftv_le hinf
    · exact ih v hmem

theorem TermSubOk.weaken {env : TermEnv} {d1 d2 : UNat} {ts1 ts2 ts_src : TpList} {γ : List Tm}
    (hle : d1.toNat ≤ d2.toNat) (h : TermSubOk env d1 ts1 ts_src γ) :
    TermSubOk env d2 (tpsAppendFn ts1 ts2) ts_src γ := by
  induction h with
  | nil => exact .nil
  | cons hp hi _ ih => exact .cons hp (tmInferEnv_weaken hle hi) ih

theorem TermSubOk.shift1 {env : TermEnv} {d_tgt : UNat} {a : Tp} {ts_tgt ts_src : TpList} {γ : List Tm}
    (h : TermSubOk env d_tgt ts_tgt ts_src γ) :
    TermSubOk env d_tgt (.cons a ts_tgt) ts_src (γ.map (tmShift 0 1)) := by
  induction h with
  | nil => exact .nil
  | cons hp hi _ ih =>
    refine .cons (tmProt_shift hp) ?_ ih
    rw [tmInferEnv_iff_plainInfer_ftv] at hi ⊢
    refine ⟨tmPlainInfer_shift_pre (pre := .nil) (mid := .cons a .nil) (rest := ts_tgt) hi.1, ?_⟩
    rw [tmFtv_shift]; exact hi.2

theorem tmPlainInfer_applyTmList_aux {env : TermEnv} {d_tgt : UNat} {ts_tgt : TpList}
    {ts_src : TpList} {γ : List Tm} (hγ : TermSubOk env d_tgt ts_tgt ts_src γ)
    {pre : TpList} {m : Tm} {ty : Tp} (hbc : tmBindClosed m = true)
    (hm : TmPlainInfer env (tpsAppendFn pre (tpsAppendFn ts_src ts_tgt)) m ty) :
    TmPlainInfer env (tpsAppendFn pre ts_tgt) (applyTmListAt (tpsLenFn pre) γ m) ty := by
  induction hγ generalizing m with
  | nil => exact hm
  | @cons a ts_rest u γ_rest hprot hinf hrest ih =>
    have hlen := hrest.length_eq
    have hu_plain : TmPlainInfer env (tpsAppendFn ts_rest ts_tgt) (tmShift 0 γ_rest.length u) a := by
      rw [hlen]
      exact tmPlainInfer_shift_pre (pre := .nil) (mid := ts_rest) (rest := ts_tgt) (tmPlainInfer_of_inferEnv hinf)
    have hbc' : tmBindClosed (tmInst (tpsLenFn pre) (tmShift 0 γ_rest.length u) m) = true :=
      tmBindClosed_inst (tmBindClosed_shift (tmBindClosed_of_prot hprot)) hbc
    exact ih hbc' (tmPlainInfer_inst_pre hu_plain hbc hm)

theorem tmInferEnv_applyTmList {env : TermEnv} {d_tgt : UNat} {ts_tgt ts_src : TpList} {γ : List Tm}
    (hγ : TermSubOk env d_tgt ts_tgt ts_src γ)
    {m : Tm} {ty : Tp} (hbc : tmBindClosed m = true)
    (hm : TmInferEnv env d_tgt ts_src m ty) :
    TmInferEnv env d_tgt ts_tgt (applyTmListAt 0 γ m) ty := by
  rw [tmInferEnv_iff_plainInfer_ftv] at hm ⊢
  refine ⟨?_, tmFtv_applyTmListAt hγ.ftv_mem hm.2⟩
  exact tmPlainInfer_applyTmList_aux hγ (pre := .nil) hbc (tmPlainInfer_append (ts1 := ts_src) (ts2 := ts_tgt) hm.1)

theorem tmGenProp_applyTmList_aux {env : TermEnv} {d_tgt : UNat} {ts_tgt : TpList}
    {ts_src : TpList} {γ : List Tm} (hγ : TermSubOk env d_tgt ts_tgt ts_src γ)
    {pre : TpList} {m : Tm} (hbc : tmBindClosed m = true)
    (hm : TmGenProp env (tpsAppendFn pre (tpsAppendFn ts_src ts_tgt)) m) :
    TmGenProp env (tpsAppendFn pre ts_tgt) (applyTmListAt (tpsLenFn pre) γ m) := by
  induction hγ generalizing m with
  | nil => exact hm
  | @cons a ts_rest u γ_rest hprot hinf hrest ih =>
    have hlen := hrest.length_eq
    have hu_plain : TmPlainInfer env (tpsAppendFn ts_rest ts_tgt) (tmShift 0 γ_rest.length u) a := by
      rw [hlen]
      exact tmPlainInfer_shift_pre (pre := .nil) (mid := ts_rest) (rest := ts_tgt) (tmPlainInfer_of_inferEnv hinf)
    have hbc' : tmBindClosed (tmInst (tpsLenFn pre) (tmShift 0 γ_rest.length u) m) = true :=
      tmBindClosed_inst (tmBindClosed_shift (tmBindClosed_of_prot hprot)) hbc
    exact ih hbc' (tmGenProp_inst_pre hu_plain hbc hm)

theorem tmGenProp_applyTmList {env : TermEnv} {d_tgt : UNat} {ts_tgt ts_src : TpList} {γ : List Tm}
    (hγ : TermSubOk env d_tgt ts_tgt ts_src γ)
    {m : Tm} (hbc : tmBindClosed m = true) (hm : TmGenProp env ts_src m) :
    TmGenProp env ts_tgt (applyTmListAt 0 γ m) :=
  tmGenProp_applyTmList_aux hγ (pre := .nil) hbc (tmGenProp_append (ts1 := ts_src) (ts2 := ts_tgt) hm)

/-- Pairwise delta-expansion of a term list `γ`. -/
inductive ListDeltaTT (tt : TermTrie) : List Tm → List Tm → Prop
  | nil : ListDeltaTT tt [] []
  | cons {u du : Tm} {γ dγ : List Tm} :
      TmDeltaTT tt u du → ListDeltaTT tt γ dγ → ListDeltaTT tt (u :: γ) (du :: dγ)

theorem ListDeltaTT.length_eq {tt : TermTrie} {γ dγ : List Tm} (h : ListDeltaTT tt γ dγ) :
    γ.length = dγ.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem ListDeltaTT.bindClosed_mem {tt : TermTrie} (hclosed : ClosedProtDefs tt)
    {γ dγ : List Tm} (h : ListDeltaTT tt γ dγ) (hbc : ∀ u ∈ γ, tmBindClosed u = true) :
    ∀ u ∈ dγ, tmBindClosed u = true := by
  induction h with
  | nil => intro _ hu; cases hu
  | cons hdu _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact tmDeltaTT_bindClosed hclosed hdu (hbc _ (List.mem_cons_self ..))
    · exact ih (fun w hw => hbc w (List.mem_cons_of_mem _ hw)) v hmem

theorem listDeltaTT_exists_of_rankedAcyclic {tt : TermTrie} (hacyc : RankedAcyclic tt)
    (γ : List Tm) : ∃ dγ, ListDeltaTT tt γ dγ := by
  induction γ with
  | nil => exact ⟨[], .nil⟩
  | cons u rest ih =>
    obtain ⟨du, hdu⟩ := tmDeltaTT_exists_of_rankedAcyclic hacyc u
    obtain ⟨drest, hdrest⟩ := ih
    exact ⟨du :: drest, .cons hdu hdrest⟩

theorem tmDeltaTT_applyTmListAt {tt : TermTrie} (hclosed : ClosedProtDefs tt)
    {off : Nat} {γ dγ : List Tm} (hγ : ListDeltaTT tt γ dγ)
    {m dm : Tm} (hm : TmDeltaTT tt m dm) :
    TmDeltaTT tt (applyTmListAt off γ m) (applyTmListAt off dγ dm) := by
  induction hγ generalizing m dm with
  | nil => exact hm
  | cons hdu hrest ih =>
    have hlen := hrest.length_eq
    simp only [applyTmListAt, hlen]
    exact ih (tmDeltaTT_inst hclosed (tmDeltaTT_shift hclosed hdu) hm)

theorem erase_applyTmListAt {off : Nat} {γ : List Tm} {m : Tm}
    (hγ : ∀ u ∈ γ, tmBindClosed u = true) (hm : tmBindClosed m = true) :
    erase (applyTmListAt off γ m) = applyETmListAt off (γ.map erase) (erase m) := by
  induction γ generalizing m with
  | nil => rfl
  | cons u rest ih =>
    have hu := hγ u (List.mem_cons_self ..)
    have hrest := fun v hv => hγ v (List.mem_cons_of_mem u hv)
    simp only [applyTmListAt, applyETmListAt, List.map_cons, List.length_map]
    rw [ih hrest (tmBindClosed_inst (tmBindClosed_shift hu) hm), erase_inst_of_bindClosed hm, erase_shift]

theorem eConv_applyETmListAt {off : Nat} {γ : List ETm} {u v : ETm} (h : EConv u v) :
    EConv (applyETmListAt off γ u) (applyETmListAt off γ v) := by
  induction γ generalizing u v with
  | nil => exact h
  | cons w rest ih => exact ih (eConv_einst .refl h)

/-! ### Section 3.4: `tmNoTypeAll`, `tmHasTypeAll`, `tmPrefixTypeAll`, `tmTypeAllRank` -/

/-- No `Tm.typeAll` anywhere in `m` (true of every `TmPlainInfer` term). -/
def tmNoTypeAll : Tm → Bool
  | .db _ | .named _ | .prim _ => true
  | .app f x => tmNoTypeAll f && tmNoTypeAll x
  | .lam _ b => tmNoTypeAll b
  | .imp p q => tmNoTypeAll p && tmNoTypeAll q
  | .all _ b => tmNoTypeAll b
  | .typeApp f _ => tmNoTypeAll f
  | .typeLam b => tmNoTypeAll b
  | .typeAll _ => false

/-- Outer-spine presence of `Tm.typeAll` under `.imp` / `.all` / `.typeAll`. -/
def tmHasTypeAll : Tm → Bool
  | .typeAll _ => true
  | .imp p q => tmHasTypeAll p || tmHasTypeAll q
  | .all _ b => tmHasTypeAll b
  | _ => false

/-- Prefix-only `Tm.typeAll` shape (`∀ α₁ ... α_k. body` where `body` has `tmHasTypeAll = false`). -/
def tmPrefixTypeAll : Tm → Bool
  | .typeAll b => tmPrefixTypeAll b
  | m => !tmHasTypeAll m

/-- Structural rank of outer `.typeAll` / `.imp` / `.all` connectives containing `.typeAll`. -/
def tmTypeAllRank : Tm → Nat
  | .typeAll b => tmTypeAllRank b + 1
  | .imp p q => if tmHasTypeAll (.imp p q) then max (tmTypeAllRank p) (tmTypeAllRank q) + 1 else 0
  | .all a b => if tmHasTypeAll (.all a b) then tmTypeAllRank b + 1 else 0
  | _ => 0

theorem tmHasTypeAll_false_of_noTypeAll {m : Tm} (h : tmNoTypeAll m = true) :
    tmHasTypeAll m = false := by
  induction m with
  | imp p q ihp ihq =>
    simp only [tmNoTypeAll, Bool.and_eq_true] at h
    simp [tmHasTypeAll, ihp h.1, ihq h.2]
  | all _ b ih => exact ih h
  | typeAll _ => simp [tmNoTypeAll] at h
  | _ => rfl

theorem tmPlainInfer_noTypeAll {env : TermEnv} {ts : TpList} {m : Tm} {ty : Tp}
    (h : TmPlainInfer env ts m ty) : tmNoTypeAll m = true := by
  induction h with
  | db _ | prim _ | named _ _ => rfl
  | app _ _ ihf ihx => simp [tmNoTypeAll, ihf, ihx]
  | typeApp _ _ ih => exact ih
  | lam _ _ ih => exact ih
  | typeLam _ ih => exact ih
  | imp _ _ ihp ihq => simp [tmNoTypeAll, ihp, ihq]
  | all _ _ ih => exact ih

theorem tmTypeAllRank_eq_zero_of_hasTypeAll_false {m : Tm} (h : tmHasTypeAll m = false) :
    tmTypeAllRank m = 0 := by
  cases m with
  | typeAll _ => simp [tmHasTypeAll] at h
  | imp p q => simp [tmTypeAllRank, h]
  | all a b => simp [tmTypeAllRank, h]
  | _ => rfl

theorem tmPrefixTypeAll_of_hasTypeAll_false {m : Tm} (h : tmHasTypeAll m = false) :
    tmPrefixTypeAll m = true := by
  cases m with
  | typeAll _ => simp [tmHasTypeAll] at h
  | _ => simp [tmPrefixTypeAll, h]

theorem tmIsPropEnv_prefixTypeAll {env : TermEnv} {d : UNat} {ts : TpList} {m : Tm}
    (h : TmIsPropEnv env d ts m) : tmPrefixTypeAll m = true := by
  induction h with
  | typeAll _ ih => exact ih
  | db hi | named hi | prim hi | app hi | lam hi | imp hi | all hi | typeApp hi | typeLam hi =>
    exact tmPrefixTypeAll_of_hasTypeAll_false
      (tmHasTypeAll_false_of_noTypeAll (tmPlainInfer_noTypeAll (tmPlainInfer_of_inferEnv hi)))

theorem TermSubOk.noTypeAll_mem {env : TermEnv} {d_tgt : UNat} {ts_tgt ts_src : TpList} {γ : List Tm}
    (h : TermSubOk env d_tgt ts_tgt ts_src γ) : ∀ u ∈ γ, tmNoTypeAll u = true := by
  induction h with
  | nil => intro _ hu; cases hu
  | cons _ hi _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact tmPlainInfer_noTypeAll (tmPlainInfer_of_inferEnv hi)
    · exact ih v hmem

@[simp] theorem tmNoTypeAll_shift (c k : Nat) (m : Tm) :
    tmNoTypeAll (tmShift c k m) = tmNoTypeAll m := by
  induction m generalizing c <;> simp [tmShift, tmNoTypeAll, *]

@[simp] theorem tmNoTypeAll_tinst (d : Nat) (t : Tp) (m : Tm) :
    tmNoTypeAll (tmTInst d t m) = tmNoTypeAll m := by
  induction m generalizing d <;> simp [tmTInst, tmNoTypeAll, *]

theorem tmNoTypeAll_inst {d : Nat} {n m : Tm}
    (hn : tmNoTypeAll n = true) (hm : tmNoTypeAll m = true) :
    tmNoTypeAll (tmInst d n m) = true := by
  induction m generalizing d with
  | db i =>
    simp only [tmInst]
    split
    · rfl
    · split
      · rw [tmNoTypeAll_shift]; exact hn
      · rfl
  | named _ | prim _ => rfl
  | app f x ihf ihx => simp only [tmInst, tmNoTypeAll, Bool.and_eq_true] at hm ⊢; exact ⟨ihf hm.1, ihx hm.2⟩
  | lam _ b ih => exact ih hm
  | imp p q ihp ihq => simp only [tmInst, tmNoTypeAll, Bool.and_eq_true] at hm ⊢; exact ⟨ihp hm.1, ihq hm.2⟩
  | all _ b ih => exact ih hm
  | typeApp f _ ih => exact ih hm
  | typeLam b ih => exact ih hm
  | typeAll _ => simp [tmNoTypeAll] at hm

@[simp] theorem tmHasTypeAll_tinst (d : Nat) (t : Tp) (m : Tm) :
    tmHasTypeAll (tmTInst d t m) = tmHasTypeAll m := by
  induction m generalizing d <;> simp [tmTInst, tmHasTypeAll, *]

@[simp] theorem tmPrefixTypeAll_tinst (d : Nat) (t : Tp) (m : Tm) :
    tmPrefixTypeAll (tmTInst d t m) = tmPrefixTypeAll m := by
  induction m generalizing d with
  | typeAll b ih => exact ih (d + 1)
  | imp p q _ _ => simp [tmTInst, tmPrefixTypeAll, tmHasTypeAll, tmHasTypeAll_tinst]
  | all a b _ => simp [tmTInst, tmPrefixTypeAll, tmHasTypeAll, tmHasTypeAll_tinst]
  | _ => rfl

@[simp] theorem tmTypeAllRank_tinst (d : Nat) (t : Tp) (m : Tm) :
    tmTypeAllRank (tmTInst d t m) = tmTypeAllRank m := by
  induction m generalizing d with
  | typeAll b ih => simp [tmTInst, tmTypeAllRank, ih]
  | imp p q ihp ihq => simp [tmTInst, tmTypeAllRank, tmHasTypeAll, ihp, ihq]
  | all _ b ih => simp only [tmTInst, tmTypeAllRank, tmHasTypeAll, tmHasTypeAll_tinst, ih]; rfl
  | _ => rfl

theorem tmHasTypeAll_inst {d : Nat} {n : Tm} (hn : tmNoTypeAll n = true) (m : Tm) :
    tmHasTypeAll (tmInst d n m) = tmHasTypeAll m := by
  induction m generalizing d with
  | db i =>
    simp only [tmInst, tmHasTypeAll]
    split
    · rfl
    · split
      · exact tmHasTypeAll_false_of_noTypeAll (by rw [tmNoTypeAll_shift]; exact hn)
      · rfl
  | imp p q ihp ihq => simp [tmInst, tmHasTypeAll, ihp, ihq]
  | all _ b ih => simp [tmInst, tmHasTypeAll, ih]
  | typeAll _ => rfl
  | _ => rfl

theorem tmTypeAllRank_inst {d : Nat} {n : Tm} (hn : tmNoTypeAll n = true) (m : Tm) :
    tmTypeAllRank (tmInst d n m) = tmTypeAllRank m := by
  induction m generalizing d with
  | db i =>
    simp only [tmInst, tmTypeAllRank]
    split
    · rfl
    · split
      · have h0 : tmHasTypeAll (tmShift 0 d n) = false :=
          tmHasTypeAll_false_of_noTypeAll (by rw [tmNoTypeAll_shift]; exact hn)
        cases hval : tmShift 0 d n with
        | typeAll _ => rw [hval] at h0; cases h0
        | imp p q => rw [hval] at h0; simp [tmTypeAllRank, h0]
        | all a b => rw [hval] at h0; simp [tmTypeAllRank, h0]
        | _ => rfl
      · rfl
  | imp p q ihp ihq =>
    simp only [tmInst, tmTypeAllRank, tmHasTypeAll, tmHasTypeAll_inst hn, ihp, ihq]; rfl
  | all _ b ih =>
    simp only [tmInst, tmTypeAllRank, tmHasTypeAll, tmHasTypeAll_inst hn, ih]; rfl
  | typeAll b ih => simp [tmInst, tmTypeAllRank, ih]
  | _ => rfl

theorem tmNoTypeAll_applyTmTpListAt {off : Nat} {σ : List Tp} {m : Tm} :
    tmNoTypeAll (applyTmTpListAt off σ m) = tmNoTypeAll m := by
  induction σ generalizing m with
  | nil => rfl
  | cons _ _ ih => simp [applyTmTpListAt, ih]

theorem tmNoTypeAll_applyTmListAt {off : Nat} {γ : List Tm} {m : Tm}
    (hγ : ∀ u ∈ γ, tmNoTypeAll u = true) (hm : tmNoTypeAll m = true) :
    tmNoTypeAll (applyTmListAt off γ m) = true := by
  induction γ generalizing m with
  | nil => exact hm
  | cons u rest ih =>
    have hu : tmNoTypeAll (tmShift 0 rest.length u) = true := by
      rw [tmNoTypeAll_shift]; exact hγ u (List.mem_cons_self ..)
    exact ih (fun v hv => hγ v (List.mem_cons_of_mem u hv)) (tmNoTypeAll_inst hu hm)

mutual
  theorem tmDeltaTT_noTypeAll {env : TermEnv} (henv : WellTypedEnv env) :
      ∀ {m dm : Tm}, TmDeltaTT env.tt m dm → tmNoTypeAll m = true → tmNoTypeAll dm = true
    | _, _, .db, _ | _, _, .prim, _ => rfl
    | _, _, .named hg hd, _ => deltaTTNamed_noTypeAll henv (ttGet_iff.mp hg) hd
    | _, _, .app hf hx, hm => by
      simp only [tmNoTypeAll, Bool.and_eq_true] at hm ⊢
      exact ⟨tmDeltaTT_noTypeAll henv hf hm.1, tmDeltaTT_noTypeAll henv hx hm.2⟩
    | _, _, .lam hb, hm => by simpa [tmNoTypeAll] using tmDeltaTT_noTypeAll henv hb hm
    | _, _, .imp hp hq, hm => by
      simp only [tmNoTypeAll, Bool.and_eq_true] at hm ⊢
      exact ⟨tmDeltaTT_noTypeAll henv hp hm.1, tmDeltaTT_noTypeAll henv hq hm.2⟩
    | _, _, .all hb, hm => by simpa [tmNoTypeAll] using tmDeltaTT_noTypeAll henv hb hm
    | _, _, .typeApp hf, hm => by simpa [tmNoTypeAll] using tmDeltaTT_noTypeAll henv hf hm
    | _, _, .typeLam hb, hm => by simpa [tmNoTypeAll] using tmDeltaTT_noTypeAll henv hb hm
    | _, _, .typeAll _, hm => by simp [tmNoTypeAll] at hm

  theorem deltaTTNamed_noTypeAll {env : TermEnv} (henv : WellTypedEnv env) :
      ∀ {n : Name} {e : TermEntry} {dm : Tm},
        e = ttGetFn env.tt n → DeltaTTNamed env.tt n e dm → tmNoTypeAll dm = true
    | _, _, _, _, .param | _, _, _, _, .absent => rfl
    | _, _, _, hget, .unfold hdb => by
      have ⟨_, _, _, _, _, hinf⟩ := henv.defs_ok _ _ _ hget.symm
      exact tmDeltaTT_noTypeAll henv hdb (tmPlainInfer_noTypeAll (tmPlainInfer_of_inferEnv hinf))
end

theorem tmDown_noTypeAll {c : UNat} {m r : Tm} (h : TmDown c m r) (hm : tmNoTypeAll m = true) :
    tmNoTypeAll r = true := by
  induction h with
  | dbLt | dbGt | named | prim => rfl
  | app _ _ ihf ihx => simp only [tmNoTypeAll, Bool.and_eq_true] at hm ⊢; exact ⟨ihf hm.1, ihx hm.2⟩
  | lam _ ih => exact ih hm
  | imp _ _ ihp ihq => simp only [tmNoTypeAll, Bool.and_eq_true] at hm ⊢; exact ⟨ihp hm.1, ihq hm.2⟩
  | all _ ih => exact ih hm
  | tapp _ ih => exact ih hm
  | tlam _ ih => exact ih hm
  | tall _ _ => simp [tmNoTypeAll] at hm

theorem tmTDown_noTypeAll {c : UNat} {m r : Tm} (h : TmTDown c m r) (hm : tmNoTypeAll m = true) :
    tmNoTypeAll r = true := by
  induction h with
  | db | named | prim => rfl
  | app _ _ ihf ihx => simp only [tmNoTypeAll, Bool.and_eq_true] at hm ⊢; exact ⟨ihf hm.1, ihx hm.2⟩
  | lam _ _ ih => exact ih hm
  | imp _ _ ihp ihq => simp only [tmNoTypeAll, Bool.and_eq_true] at hm ⊢; exact ⟨ihp hm.1, ihq hm.2⟩
  | all _ _ ih => exact ih hm
  | tapp _ _ ih => exact ih hm
  | tlam _ ih => exact ih hm
  | tall _ _ => simp [tmNoTypeAll] at hm

mutual
  theorem tmNf_noTypeAll : ∀ {m r : Tm}, TmNf m r → tmNoTypeAll m = true → tmNoTypeAll r = true
    | _, _, .db, _ | _, _, .named, _ | _, _, .prim, _ => rfl
    | _, _, .app hf hx happ, hm => by
      simp only [tmNoTypeAll, Bool.and_eq_true] at hm
      exact nfApp_noTypeAll happ (tmNf_noTypeAll hf hm.1) (tmNf_noTypeAll hx hm.2)
    | _, _, .lam hb hl, hm => nfLam_noTypeAll hl (tmNf_noTypeAll hb hm)
    | _, _, .imp hp hq, hm => by
      simp only [tmNoTypeAll, Bool.and_eq_true] at hm ⊢
      exact ⟨tmNf_noTypeAll hp hm.1, tmNf_noTypeAll hq hm.2⟩
    | _, _, .all hb, hm => by simpa [tmNoTypeAll] using tmNf_noTypeAll hb hm
    | _, _, .typeApp hf happ, hm => nfTApp_noTypeAll happ (tmNf_noTypeAll hf hm)
    | _, _, .typeLam hb hl, hm => nfTLam_noTypeAll hl (tmNf_noTypeAll hb hm)
    | _, _, .typeAll _, hm => by simp [tmNoTypeAll] at hm

  theorem nfApp_noTypeAll : ∀ {f x r : Tm}, NfApp f x r →
      tmNoTypeAll f = true → tmNoTypeAll x = true → tmNoTypeAll r = true
    | .lam _ b, x, _, .beta hi hn, hf, hx => by
      have hsub : tmNoTypeAll (tmInst 0 x b) = true := tmNoTypeAll_inst hx hf
      have ht := tmInst_iff.mp hi; simp only [UNat.toNat_z] at ht
      rw [← ht] at hsub
      exact tmNf_noTypeAll hn hsub
    | _, _, _, .db, hf, hx | _, _, _, .named, hf, hx | _, _, _, .prim, hf, hx
    | _, _, _, .app, hf, hx | _, _, _, .imp, hf, hx | _, _, _, .all, hf, hx
    | _, _, _, .typeApp, hf, hx | _, _, _, .typeLam, hf, hx | _, _, _, .typeAll, hf, hx => by
      change (tmNoTypeAll _ && tmNoTypeAll _) = true; rw [hf, hx]; rfl

  theorem nfLam_noTypeAll : ∀ {a : Tp} {b r : Tm}, NfLam a b r →
      tmNoTypeAll b = true → tmNoTypeAll r = true
    | _, _, _, .app heta, hb => by
      simp only [tmNoTypeAll, Bool.and_eq_true] at hb
      exact nfEta_noTypeAll heta hb.1 hb.2
    | _, _, _, .db, hb | _, _, _, .named, hb | _, _, _, .prim, hb | _, _, _, .lam, hb
    | _, _, _, .imp, hb | _, _, _, .all, hb | _, _, _, .typeApp, hb | _, _, _, .typeLam, hb
    | _, _, _, .typeAll, hb => hb

  theorem nfEta_noTypeAll : ∀ {a : Tp} {f x r : Tm}, NfEta a f x r →
      tmNoTypeAll f = true → tmNoTypeAll x = true → tmNoTypeAll r = true
    | _, _, _, _, .eta _ hd, hf, _ => tmDown_noTypeAll hd hf
    | _, _, _, _, .etaFree _, hf, hx | _, _, _, _, .noDb, hf, hx | _, _, _, _, .noNamed, hf, hx
    | _, _, _, _, .noPrim, hf, hx | _, _, _, _, .noApp, hf, hx | _, _, _, _, .noLam, hf, hx
    | _, _, _, _, .noImp, hf, hx | _, _, _, _, .noAll, hf, hx | _, _, _, _, .noTApp, hf, hx
    | _, _, _, _, .noTLam, hf, hx | _, _, _, _, .noTAll, hf, hx => by
      change (tmNoTypeAll _ && tmNoTypeAll _) = true; rw [hf, hx]; rfl

  theorem nfTApp_noTypeAll : ∀ {f : Tm} {a : Tp} {r : Tm}, NfTApp f a r →
      tmNoTypeAll f = true → tmNoTypeAll r = true
    | .typeLam b, a, _, .tbeta hi hn, hf => by
      have hsub : tmNoTypeAll (tmTInst 0 a b) = true := by rw [tmNoTypeAll_tinst]; exact hf
      have ht := tmTInst_iff.mp hi; simp only [UNat.toNat_z] at ht
      rw [← ht] at hsub
      exact tmNf_noTypeAll hn hsub
    | _, _, _, .db, hf | _, _, _, .named, hf | _, _, _, .prim, hf | _, _, _, .app, hf
    | _, _, _, .lam, hf | _, _, _, .imp, hf | _, _, _, .all, hf | _, _, _, .typeApp, hf
    | _, _, _, .typeAll, hf => hf

  theorem nfTLam_noTypeAll : ∀ {b r : Tm}, NfTLam b r →
      tmNoTypeAll b = true → tmNoTypeAll r = true
    | _, _, .typeApp hteta, hb => nfTEta_noTypeAll hteta hb
    | _, _, .db, hb | _, _, .named, hb | _, _, .prim, hb | _, _, .app, hb | _, _, .lam, hb
    | _, _, .imp, hb | _, _, .all, hb | _, _, .typeLam, hb | _, _, .typeAll, hb => hb

  theorem nfTEta_noTypeAll : ∀ {f : Tm} {a : Tp} {r : Tm}, NfTEta f a r →
      tmNoTypeAll f = true → tmNoTypeAll r = true
    | _, _, _, .teta _ hd, hf => tmTDown_noTypeAll hd hf
    | _, _, _, .tetaFree _, hf | _, _, _, .noVar, hf | _, _, _, .noProp, hf
    | _, _, _, .noBase, hf | _, _, _, .noArr, hf | _, _, _, .noAll, hf => hf
end

theorem tmNormTT_noTypeAll {env : TermEnv} (henv : WellTypedEnv env) {m r : Tm}
    (h : TmNormTT env.tt m r) (hm : tmNoTypeAll m = true) : tmNoTypeAll r = true := by
  cases h with
  | mk hd hnf => exact tmNf_noTypeAll hnf (tmDeltaTT_noTypeAll henv hd hm)

theorem tmNormTT_typeAll_invariants {env : TermEnv} (henv : WellTypedEnv env)
    {ts : TpList} {m r : Tm} (hg : TmGenProp env ts m) (hn : TmNormTT env.tt m r) :
    tmHasTypeAll r = tmHasTypeAll m ∧ tmTypeAllRank r = tmTypeAllRank m ∧
    tmPrefixTypeAll r = tmPrefixTypeAll m := by
  induction hg generalizing r with
  | @ofInfer ts0 m0 hi =>
    have hno_m := tmPlainInfer_noTypeAll hi
    have hno_r := tmNormTT_noTypeAll henv hn hno_m
    have hm0 := tmHasTypeAll_false_of_noTypeAll hno_m
    have hr0 := tmHasTypeAll_false_of_noTypeAll hno_r
    have hrm := tmTypeAllRank_eq_zero_of_hasTypeAll_false hm0
    have hrr := tmTypeAllRank_eq_zero_of_hasTypeAll_false hr0
    have hpm := tmPrefixTypeAll_of_hasTypeAll_false hm0
    have hpr := tmPrefixTypeAll_of_hasTypeAll_false hr0
    exact ⟨by rw [hm0, hr0], by rw [hrm, hrr], by rw [hpm, hpr]⟩
  | typeAll _ ih =>
    cases hn with
    | mk hd hnf =>
      cases hd with
      | typeAll hdb =>
        cases hnf with
        | typeAll hnfb =>
          obtain ⟨_, hr, hp⟩ := ih (.mk hdb hnfb)
          exact ⟨rfl, by simp [tmTypeAllRank, hr], by simp [tmPrefixTypeAll, hp]⟩
  | imp _ _ ihp ihq =>
    cases hn with
    | mk hd hnf =>
      cases hd with
      | imp hdp hdq =>
        cases hnf with
        | imp hnfp hnfq =>
          obtain ⟨hhp, hrp, _⟩ := ihp (.mk hdp hnfp)
          obtain ⟨hhq, hrq, _⟩ := ihq (.mk hdq hnfq)
          refine ⟨by simp [tmHasTypeAll, hhp, hhq],
            by simp only [tmTypeAllRank, tmHasTypeAll, hhp, hhq, hrp, hrq]; rfl,
            by simp [tmPrefixTypeAll, tmHasTypeAll, hhp, hhq]⟩
  | all _ _ ih =>
    cases hn with
    | mk hd hnf =>
      cases hd with
      | all hdb =>
        cases hnf with
        | all hnfb =>
          obtain ⟨hhb, hrb, _⟩ := ih (.mk hdb hnfb)
          refine ⟨by simp [tmHasTypeAll, hhb],
            by simp only [tmTypeAllRank, tmHasTypeAll, hhb, hrb]; rfl,
            by simp [tmPrefixTypeAll, tmHasTypeAll, hhb]⟩

/-! ### Section 3.5: Context Extensions, Hypothesis Renaming, Proof Term-Shifting, and `PfRefIdx` Invariants -/

/-- Generalized context extension: `d1 ≤ d2`, `ts2` appends to `ts1`, and every hypothesis in
`hs1` occurs in `hs2` via some index map `φ : Nat → Nat`. Handles appending `hs2`, prepending
`p` (under `proofLam`), and arbitrary weakening uniformly. -/
def CtxExt (d1 : UNat) (ts1 : TpList) (hs1 : TmList)
    (d2 : UNat) (ts2 : TpList) (hs2 : TmList) : Prop :=
  d1.toNat ≤ d2.toNat ∧
  (∃ ts_extra, PlainCtx ts_extra ∧ ts2 = tpsAppendFn ts1 ts_extra) ∧
  (∃ φ : Nat → Nat, ∀ i h, tmsNthFn hs1 i = some h → tmsNthFn hs2 (φ i) = some h)

theorem CtxExt.refl (d : UNat) (ts : TpList) (hs : TmList) : CtxExt d ts hs d ts hs :=
  ⟨Nat.le_refl _, ⟨.nil, plainCtx_nil, (tpsAppend_nil ts).symm⟩, ⟨id, fun _ _ h => h⟩⟩

theorem tpsAppend_assoc (a b c : TpList) :
    tpsAppendFn (tpsAppendFn a b) c = tpsAppendFn a (tpsAppendFn b c) := by
  induction a with
  | nil => rfl
  | cons x rest ih => simp [tpsAppendFn, ih]

theorem CtxExt.trans {d1 d2 d3 : UNat} {ts1 ts2 ts3 : TpList} {hs1 hs2 hs3 : TmList}
    (h1 : CtxExt d1 ts1 hs1 d2 ts2 hs2) (h2 : CtxExt d2 ts2 hs2 d3 ts3 hs3) :
    CtxExt d1 ts1 hs1 d3 ts3 hs3 := by
  obtain ⟨hd1, ⟨e1, hpe1, he1⟩, ⟨φ1, hφ1⟩⟩ := h1
  obtain ⟨hd2, ⟨e2, hpe2, he2⟩, ⟨φ2, hφ2⟩⟩ := h2
  refine ⟨Nat.le_trans hd1 hd2,
    ⟨tpsAppendFn e1 e2, plainCtx_append hpe1 hpe2, ?_⟩,
    ⟨φ2 ∘ φ1, fun i h hi => hφ2 _ _ (hφ1 i h hi)⟩⟩
  rw [he2, he1, tpsAppend_assoc]

theorem CtxExt.cons_hyp (d : UNat) (ts : TpList) (p : Tm) (hs : TmList) :
    CtxExt d ts hs d ts (.cons p hs) :=
  ⟨Nat.le_refl _, ⟨.nil, plainCtx_nil, (tpsAppend_nil ts).symm⟩, ⟨Nat.succ, fun _ _ h => h⟩⟩

/-- Lift a hypothesis-index renaming across a `proofLam` binder. -/
def liftHypRen (φ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => φ i + 1

/-- Rename hypothesis indices in a proof tree. -/
def pfRenameHyp (φ : Nat → Nat) : Pf → Pf
  | .hyp i => .hyp (UNat.ofNat (φ i.toNat))
  | .known n => .known n
  | .termApp e m => .termApp (pfRenameHyp φ e) m
  | .proofApp e f => .proofApp (pfRenameHyp φ e) (pfRenameHyp φ f)
  | .proofLam p e => .proofLam p (pfRenameHyp (liftHypRen φ) e)
  | .termLam a e => .termLam a (pfRenameHyp φ e)
  | .typeApp e a => .typeApp (pfRenameHyp φ e) a
  | .typeLam e => .typeLam (pfRenameHyp φ e)

@[simp] theorem pfProt_renameHyp (φ : Nat → Nat) (e : Pf) :
    pfProt (pfRenameHyp φ e) = pfProt e := by
  induction e generalizing φ <;> simp [pfRenameHyp, pfProt, *]

@[simp] theorem pfNoTypeLam_renameHyp (φ : Nat → Nat) (e : Pf) :
    pfNoTypeLam (pfRenameHyp φ e) = pfNoTypeLam e := by
  induction e generalizing φ <;> simp [pfRenameHyp, pfNoTypeLam, *]

theorem tmsNthFn_shift1 {hs : TmList} {i : Nat} {h : Tm}
    (hn : tmsNthFn hs i = some h) : tmsNthFn (tmsShift1Fn hs) i = some (tmShift 0 1 h) := by
  induction hs generalizing i with
  | nil => cases hn
  | cons x rest ih =>
    cases i with
    | zero => simp only [tmsNthFn, Option.some.injEq] at hn; subst hn; rfl
    | succ j => exact ih hn

theorem tmsNthFn_shift1_iff {hs : TmList} {i : Nat} {h : Tm} :
    tmsNthFn (tmsShift1Fn hs) i = some h ↔ ∃ h0, tmsNthFn hs i = some h0 ∧ h = tmShift 0 1 h0 := by
  induction hs generalizing i with
  | nil => simp [tmsShift1Fn, tmsNthFn]
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [tmsShift1Fn, tmsNthFn, Option.some.injEq]
      exact ⟨fun heq => ⟨x, rfl, heq.symm⟩, fun ⟨_, h1, h2⟩ => by subst h1; exact h2.symm⟩
    | succ j => exact ih

theorem pfRefIdx_weaken_ext {env : TermEnv} {kt : KnownTrie}
    {d1 d2 : UNat} {ts1 ts2 : TpList} {hs1 hs2 : TmList} {e : Pf} {q : Tm}
    (hmono : pfNoTypeLam e = true) (hext : CtxExt d1 ts1 hs1 d2 ts2 hs2)
    (h : PfRefIdx env kt (.ctx d1 ts1 hs1) e q) :
    ∃ e', pfProt e' = pfProt e ∧ pfNoTypeLam e' = true ∧
      PfRefIdx env kt (.ctx d2 ts2 hs2) e' q := by
  obtain ⟨hle, ⟨ts_extra, _, rfl⟩, ⟨φ, hφ⟩⟩ := hext
  refine ⟨pfRenameHyp φ e, pfProt_renameHyp φ e, by rw [pfNoTypeLam_renameHyp]; exact hmono, ?_⟩
  generalize hc : Ctx.ctx d1 ts1 hs1 = c at h
  induction h generalizing d1 d2 ts1 hs1 hs2 φ with
  | hyp hnth =>
    cases hc
    exact .hyp (tmsNth_iff.mpr (by rw [UNat.toNat_ofNat]; exact hφ _ _ (tmsNth_iff.mp hnth)))
  | known hget hnorm => cases hc; exact .known hget hnorm
  | termApp _ hm hdm hinst hnorm ihe =>
    cases hc
    exact .termApp (ihe hmono hle φ hφ rfl) (tmInferEnv_weaken hle hm) hdm hinst hnorm
  | proofApp _ _ ihe ihf =>
    cases hc
    simp only [pfNoTypeLam, Bool.and_eq_true] at hmono
    exact .proofApp (ihe hmono.1 hle φ hφ rfl) (ihf hmono.2 hle φ hφ rfl)
  | @termLam d0 ts0 hs0 hs02 a e0 b hpl hsh _ ihe =>
    cases hc
    have hsh_eq := tmsShift1_iff.mp hsh; subst hsh_eq
    have hφ' : ∀ i h, tmsNthFn (tmsShift1Fn hs0) i = some h →
        tmsNthFn (tmsShift1Fn hs2) (φ i) = some h := by
      intro i h hi
      obtain ⟨h0, hi0, rfl⟩ := tmsNthFn_shift1_iff.mp hi
      exact tmsNthFn_shift1 (hφ i h0 hi0)
    exact .termLam (tpPlain_mono hle hpl) (tmsShift1_iff.mpr rfl)
      (ihe hmono hle φ hφ' rfl)
  | @proofLam d0 ts0 hs0 p p2 q0 e0 hp hnorm _ ihe =>
    cases hc
    have hφ' : ∀ i h, tmsNthFn (.cons p2 hs0) i = some h →
        tmsNthFn (.cons p2 hs2) (liftHypRen φ i) = some h := by
      intro i h hi
      cases i with
      | zero => exact hi
      | succ j => exact hφ j h hi
    exact .proofLam (tmInferEnv_weaken hle hp) hnorm
      (ihe hmono hle (liftHypRen φ) hφ' rfl)
  | typeApp hpl _ htinst ihe =>
    cases hc
    exact .typeApp (tpPlain_mono hle hpl) (ihe hmono hle φ hφ rfl) htinst
  | typeLam => simp [pfNoTypeLam] at hmono

/-- Shift all term variables at or above `c` by `k` inside terms appearing in a proof tree. -/
def pfTmShift (c k : Nat) : Pf → Pf
  | .hyp i => .hyp i
  | .known n => .known n
  | .termApp e m => .termApp (pfTmShift c k e) (tmShift c k m)
  | .proofApp e f => .proofApp (pfTmShift c k e) (pfTmShift c k f)
  | .proofLam p e => .proofLam (tmShift c k p) (pfTmShift c k e)
  | .termLam a e => .termLam a (pfTmShift (c + 1) k e)
  | .typeApp e a => .typeApp (pfTmShift c k e) a
  | .typeLam e => .typeLam (pfTmShift c k e)

theorem pfProt_tmShift {c k : Nat} {e : Pf} (he : pfProt e = true) :
    pfProt (pfTmShift c k e) = true := by
  induction e generalizing c with
  | hyp _ | known _ => rfl
  | termApp e m ih =>
    simp only [pfTmShift, pfProt, Bool.and_eq_true] at he ⊢
    exact ⟨ih he.1, tmProt_shift he.2⟩
  | proofApp e f ihe ihf =>
    simp only [pfTmShift, pfProt, Bool.and_eq_true] at he ⊢
    exact ⟨ihe he.1, ihf he.2⟩
  | proofLam p e ih =>
    simp only [pfTmShift, pfProt, Bool.and_eq_true] at he ⊢
    exact ⟨tmProt_shift he.1, ih he.2⟩
  | termLam _ e ih => exact ih he
  | typeApp e _ ih => exact ih he
  | typeLam e ih => exact ih he

@[simp] theorem pfNoTypeLam_tmShift (c k : Nat) (e : Pf) :
    pfNoTypeLam (pfTmShift c k e) = pfNoTypeLam e := by
  induction e generalizing c <;> simp [pfTmShift, pfNoTypeLam, *]

def tmsShiftAtFn (c k : Nat) : TmList → TmList
  | .nil => .nil
  | .cons m rest => .cons (tmShift c k m) (tmsShiftAtFn c k rest)

theorem tmsNthFn_shiftAt {c k : Nat} {hs : TmList} {i : Nat} {h : Tm}
    (hn : tmsNthFn hs i = some h) :
    tmsNthFn (tmsShiftAtFn c k hs) i = some (tmShift c k h) := by
  induction hs generalizing i with
  | nil => cases hn
  | cons x rest ih =>
    cases i with
    | zero => simp only [tmsNthFn, Option.some.injEq] at hn; subst hn; rfl
    | succ j => exact ih hn

theorem tmsShift1_shiftAt (c k : Nat) (hs : TmList) :
    tmsShift1Fn (tmsShiftAtFn c k hs) = tmsShiftAtFn (c + 1) k (tmsShift1Fn hs) := by
  induction hs with
  | nil => rfl
  | cons m rest ih =>
    simp only [tmsShift1Fn, tmsShiftAtFn, TmList.cons.injEq]
    refine ⟨?_, ih⟩
    have := tmShift_comm (c1 := 0) (c2 := c) (k1 := 1) (k2 := k) (Nat.zero_le c) m
    simpa [Nat.add_comm] using this.symm

/-- Syntactic term-variable shifting of monomorphic `PfRefIdx` derivations. -/
theorem pfRefIdx_tmShift_pre {env : TermEnv} {kt : KnownTrie}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt)
    {d : UNat} {pre mid rest : TpList} {hs : TmList} {e : Pf} {q : Tm}
    (hmono : pfNoTypeLam e = true)
    (h : PfRefIdx env kt (.ctx d (tpsAppendFn pre rest) hs) e q) :
    PfRefIdx env kt (.ctx d (tpsAppendFn pre (tpsAppendFn mid rest))
        (tmsShiftAtFn (tpsLenFn pre) (tpsLenFn mid) hs))
      (pfTmShift (tpsLenFn pre) (tpsLenFn mid) e)
      (tmShift (tpsLenFn pre) (tpsLenFn mid) q) := by
  generalize hc : Ctx.ctx d (tpsAppendFn pre rest) hs = c at h
  induction h generalizing d pre mid rest hs with
  | hyp hnth =>
    cases hc
    exact .hyp (tmsNth_iff.mpr (tmsNthFn_shiftAt (tmsNth_iff.mp hnth)))
  | @known _ n p q0 hget hnorm =>
    cases hc
    have ⟨_, hp_prop⟩ := hkt n p (ktGet_iff.mp hget).symm
    have hp_gp := tmGenProp_of_isPropEnv hp_prop
    have hq_gp : TmGenProp env .nil q0 := by
      cases hnorm with
      | mk hd hnf =>
        have hbc := tmBindClosed_of_prot (hkt n p (ktGet_iff.mp hget).symm).1
        have hdbc := tmDeltaTT_bindClosed henv.closedProtDefs hd hbc
        exact tmNf_preserves_genProp henv hnf hdbc (tmDeltaTT_preserves_genProp henv hd hp_gp)
    have hfv0 : tmFv q0 = 0 := by have := tmGenProp_fv_le hq_gp; simp only [tpsLenFn] at this; omega
    rw [tmShift_fv_noop (by omega)]
    exact .known hget hnorm
  | @termApp d0 _ _ _ m a b m2 _ _ _ hm hdm hinst hnorm ihe =>
    cases hc
    have hm_sh : TmInferEnv env d0 (tpsAppendFn pre (tpsAppendFn mid rest))
        (tmShift (tpsLenFn pre) (tpsLenFn mid) m) a := by
      rw [tmInferEnv_iff_plainInfer_ftv] at hm ⊢
      exact ⟨tmPlainInfer_shift_pre hm.1, by rw [tmFtv_shift]; exact hm.2⟩
    have hdm_sh := tmDeltaTT_shift (c := tpsLenFn pre) (k := tpsLenFn mid) henv.closedProtDefs hdm
    have hi_eq := tmInst_iff.mp hinst
    simp only [UNat.toNat_z] at hi_eq
    subst hi_eq
    have hinst_sh : TmInst .z (tmShift (tpsLenFn pre) (tpsLenFn mid) m2)
        (tmShift (tpsLenFn pre + 1) (tpsLenFn mid) b)
        (tmShift (tpsLenFn pre) (tpsLenFn mid) (tmInst 0 m2 b)) := by
      rw [tmInst_iff, UNat.toNat_z]
      have := tmShift_tmInst_le (c := tpsLenFn pre) (d := 0) (k := tpsLenFn mid) (Nat.zero_le _) m2 b
      simpa [Nat.sub_zero] using this
    exact .termApp (ihe hmono rfl) hm_sh hdm_sh hinst_sh
      (tmNormTT_shift henv.closedProtDefs hnorm)
  | proofApp _ _ ihe ihf =>
    cases hc
    simp only [pfNoTypeLam, Bool.and_eq_true] at hmono
    exact .proofApp (ihe hmono.1 rfl) (ihf hmono.2 rfl)
  | termLam hpl hsh _ ihe =>
    cases hc
    have hsh_eq := tmsShift1_iff.mp hsh; subst hsh_eq
    have hbody := ihe (pre := .cons _ pre) (mid := mid) (rest := rest) hmono rfl
    simp only [tpsAppendFn, tpsLenFn] at hbody
    rw [← tmsShift1_shiftAt] at hbody
    exact .termLam hpl (tmsShift1_iff.mpr rfl) hbody
  | @proofLam d0 _ _ p _ _ _ hp hnorm _ ihe =>
    cases hc
    have hp_sh : TmInferEnv env d0 (tpsAppendFn pre (tpsAppendFn mid rest))
        (tmShift (tpsLenFn pre) (tpsLenFn mid) p) .prop := by
      rw [tmInferEnv_iff_plainInfer_ftv] at hp ⊢
      exact ⟨tmPlainInfer_shift_pre hp.1, by rw [tmFtv_shift]; exact hp.2⟩
    exact .proofLam hp_sh (tmNormTT_shift henv.closedProtDefs hnorm) (ihe hmono rfl)
  | typeApp hpl _ htinst ihe =>
    cases hc
    have ht_eq := tmTInst_iff.mp htinst; subst ht_eq
    exact .typeApp hpl (ihe hmono rfl) (tmTInst_iff.mpr (tmShift_tmTInst _ _ 0 _ _))
  | typeLam => simp [pfNoTypeLam] at hmono

theorem pfRefIdx_tmShift1 {env : TermEnv} {kt : KnownTrie}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt)
    {d : UNat} {a : Tp} {ts : TpList} {hs : TmList} {e : Pf} {q : Tm}
    (hmono : pfNoTypeLam e = true)
    (h : PfRefIdx env kt (.ctx d ts hs) e q) :
    PfRefIdx env kt (.ctx d (.cons a ts) (tmsShift1Fn hs))
      (pfTmShift 0 1 e) (tmShift 0 1 q) := by
  have h1 := pfRefIdx_tmShift_pre henv hkt (pre := .nil) (mid := .cons a .nil) (rest := ts) hmono h
  have hhs : ∀ l, tmsShiftAtFn 0 1 l = tmsShift1Fn l := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [tmsShiftAtFn, tmsShift1Fn, ih]
  simpa [tpsAppendFn, tpsLenFn, hhs] using h1

/-- Structural invariants of every proposition `q` derived by `PfRefIdx`. -/
theorem pfRefIdx_props {env : TermEnv} {kt : KnownTrie}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt)
    {d : UNat} {ts : TpList} {hs : TmList} {e : Pf} {q : Tm}
    (hhs : ∀ i h, tmsNthFn hs i = some h →
      tmNoTypeAll h = true ∧ tmBindClosed h = true ∧ tmFtv h ≤ d.toNat ∧ TmGenProp env ts h)
    (he_prot : pfProt e = true)
    (h : PfRefIdx env kt (.ctx d ts hs) e q) :
    tmBindClosed q = true ∧ tmFtv q ≤ d.toNat ∧ TmGenProp env ts q := by
  generalize hc : Ctx.ctx d ts hs = c at h
  induction h generalizing d ts hs with
  | hyp hnth =>
    cases hc
    have ⟨_, hbc, hftv, hgp⟩ := hhs _ _ (tmsNth_iff.mp hnth)
    exact ⟨hbc, hftv, hgp⟩
  | @known _ n p q0 hget hnorm =>
    cases hc
    have ⟨hp_prot, hp_prop⟩ := hkt n p (ktGet_iff.mp hget).symm
    have hp_bc := tmBindClosed_of_prot hp_prot
    have hp_ftv : tmFtv p = 0 := by have := tmIsPropEnv_ftv_le hp_prop; simp at this; omega
    have hp_gp := tmGenProp_of_isPropEnv hp_prop
    cases hnorm with
    | mk hd hnf =>
      have hdbc := tmDeltaTT_bindClosed henv.closedProtDefs hd hp_bc
      have ⟨hq_bc, _, _, _⟩ := tmNf_props hnf hdbc
      have hq_ftv := tmNormTT_ftv_le henv.closedProtDefs (.mk hd hnf)
      have hq_gp := tmNf_preserves_genProp henv hnf hdbc (tmDeltaTT_preserves_genProp henv hd hp_gp)
      exact ⟨hq_bc, by omega, tmGenProp_append hq_gp⟩
  | @termApp d0 ts0 hs0 _ _ a b m2 _ _ _ hm hdm hinst hnorm ihe =>
    cases hc
    simp only [pfProt, Bool.and_eq_true] at he_prot
    obtain ⟨hall_bc, hall_ftv, hall_gp⟩ := ihe hhs he_prot.1 rfl
    have ⟨_, hb_gp⟩ := tmGenProp_inv_all hall_gp
    have hm_bc := tmBindClosed_of_prot he_prot.2
    have hm_ftv := tmInferEnv_ftv_le hm
    have hm_inf := tmPlainInfer_of_inferEnv hm
    have hm2_bc := tmDeltaTT_bindClosed henv.closedProtDefs hdm hm_bc
    have hm2_ftv := Nat.le_trans (tmDeltaTT_ftv_le henv.closedProtDefs hdm) hm_ftv
    have hm2_inf := tmDeltaTT_preserves_plainInfer henv hdm hm_inf
    have hi_eq := tmInst_iff.mp hinst
    simp only [UNat.toNat_z] at hi_eq
    subst hi_eq
    have hi_bc : tmBindClosed (tmInst 0 m2 b) = true := tmBindClosed_inst hm2_bc hall_bc
    have hi_ftv : tmFtv (tmInst 0 m2 b) ≤ d0.toNat := by
      have := tmFtv_inst_le 0 m2 b; simp only [tmFtv] at hall_ftv; omega
    have hi_gp : TmGenProp env ts0 (tmInst 0 m2 b) := tmGenProp_inst0 hm2_inf hall_bc hb_gp
    cases hnorm with
    | mk hdi hnfi =>
      have hdibc := tmDeltaTT_bindClosed henv.closedProtDefs hdi hi_bc
      have ⟨hr_bc, _, _, _⟩ := tmNf_props hnfi hdibc
      have hr_ftv := Nat.le_trans (tmNormTT_ftv_le henv.closedProtDefs (.mk hdi hnfi)) hi_ftv
      have hr_gp := tmNf_preserves_genProp henv hnfi hdibc (tmDeltaTT_preserves_genProp henv hdi hi_gp)
      exact ⟨hr_bc, hr_ftv, hr_gp⟩
  | proofApp _ _ ihe _ =>
    cases hc
    simp only [pfProt, Bool.and_eq_true] at he_prot
    obtain ⟨himp_bc, himp_ftv, himp_gp⟩ := ihe hhs he_prot.1 rfl
    simp only [tmBindClosed, Bool.and_eq_true] at himp_bc
    simp only [tmFtv, Nat.max_le] at himp_ftv
    exact ⟨himp_bc.2, himp_ftv.2, (tmGenProp_inv_imp himp_gp).2⟩
  | @termLam d0 ts0 hs0 _ a _ _ hpl hsh _ ihe =>
    cases hc
    have hsh_eq := tmsShift1_iff.mp hsh; subst hsh_eq
    have ⟨ha_sh, ha_ftv⟩ := tpPlain_rel_iff.mp hpl
    have hhs' : ∀ i h, tmsNthFn (tmsShift1Fn hs0) i = some h →
        tmNoTypeAll h = true ∧ tmBindClosed h = true ∧ tmFtv h ≤ d0.toNat ∧ TmGenProp env (.cons a ts0) h := by
      intro i h hi
      obtain ⟨h0, hi0, rfl⟩ := tmsNthFn_shift1_iff.mp hi
      obtain ⟨hno, hbc, hftv, hgp⟩ := hhs i h0 hi0
      exact ⟨by rw [tmNoTypeAll_shift]; exact hno, tmBindClosed_shift hbc,
        by rw [tmFtv_shift]; exact hftv, tmGenProp_shift1_zero hgp⟩
    obtain ⟨hb_bc, hb_ftv, hb_gp⟩ := ihe hhs' he_prot rfl
    exact ⟨hb_bc, by simp only [tmFtv]; omega, .all ha_sh hb_gp⟩
  | @proofLam d0 ts0 hs0 p p2 _ _ hp hnorm _ ihe =>
    cases hc
    simp only [pfProt, Bool.and_eq_true] at he_prot
    have hp_no := tmPlainInfer_noTypeAll (tmPlainInfer_of_inferEnv hp)
    have hp_bc := tmBindClosed_of_prot he_prot.1
    have hp_ftv := tmInferEnv_ftv_le hp
    have hp_gp : TmGenProp env ts0 p := .ofInfer (tmPlainInfer_of_inferEnv hp)
    have hp2_no := tmNormTT_noTypeAll henv hnorm hp_no
    cases hnorm with
    | mk hdp hnfp =>
      have hdpbc := tmDeltaTT_bindClosed henv.closedProtDefs hdp hp_bc
      have ⟨hp2_bc, _, _, _⟩ := tmNf_props hnfp hdpbc
      have hp2_ftv := Nat.le_trans (tmNormTT_ftv_le henv.closedProtDefs (.mk hdp hnfp)) hp_ftv
      have hp2_gp := tmNf_preserves_genProp henv hnfp hdpbc (tmDeltaTT_preserves_genProp henv hdp hp_gp)
      have hhs' : ∀ i h, tmsNthFn (.cons p2 hs0) i = some h →
          tmNoTypeAll h = true ∧ tmBindClosed h = true ∧ tmFtv h ≤ d0.toNat ∧ TmGenProp env ts0 h := by
        intro i h hi
        cases i with
        | zero => simp only [tmsNthFn, Option.some.injEq] at hi; subst hi; exact ⟨hp2_no, hp2_bc, hp2_ftv, hp2_gp⟩
        | succ j => exact hhs j h hi
      obtain ⟨hq_bc, hq_ftv, hq_gp⟩ := ihe hhs' he_prot.2 rfl
      exact ⟨by simp only [tmBindClosed, Bool.and_eq_true]; exact ⟨hp2_bc, hq_bc⟩,
        by simp only [tmFtv]; omega, .imp hp2_gp hq_gp⟩
  | @typeApp d0 ts0 hs0 _ a b _ hpl _ htinst ihe =>
    cases hc
    have ⟨ha_sh, ha_ftv⟩ := tpPlain_rel_iff.mp hpl
    obtain ⟨htall_bc, htall_ftv, htall_gp⟩ := ihe hhs he_prot rfl
    simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at htall_bc
    simp only [tmFtv] at htall_ftv
    have hb_gp := tmGenProp_inv_typeAll htall_gp
    have hr_eq := tmTInst_iff.mp htinst
    simp only [UNat.toNat_z] at hr_eq
    subst hr_eq
    refine ⟨by rw [tmBindClosed_tinst]; exact htall_bc.2, ?_,
      tmGenProp_append (tmGenProp_tinst henv ha_sh hb_gp)⟩
    have := tmFtv_tinst_bound (d := 0) (n := d0.toNat) (t := a) (m := b) ha_ftv (by omega)
    omega
  | @typeLam d0 e0 q0 _ ihe =>
    cases hc
    obtain ⟨hq_bc, hq_ftv, hq_gp⟩ := ihe (fun _ _ hi => by cases hi) he_prot rfl
    simp only [UNat.toNat_s] at hq_ftv
    have hfv0 : tmFv q0 = 0 := by have := tmGenProp_fv_le hq_gp; simp only [tpsLenFn] at this; omega
    exact ⟨by simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq]; exact ⟨hfv0, hq_bc⟩,
      by simp only [tmFtv]; omega, .typeAll hq_gp⟩

/-! ### Section 3.6: Polymorphic Logical Relation (`SemDerives`) and Unrestricted Cut Elimination -/

/-- Kripke logical relation for polymorphic `PfRefIdx` cut elimination, defined by well-founded
recursion on `tmTypeAllRank q`:
- At rank 0 (`tmHasTypeAll q = false`): a concrete protected monomorphic derivation
  `PfRefIdx env kt (.ctx d ts hs) e q`.
- At `.typeAll b`: (1) when in an empty `(ts, hs)` context with prefix-polymorphic `b`, a
  concrete protected (possibly polymorphic) derivation of `.typeAll b`; AND (2) in every
  extended context `(d2, ts2, hs2)` with plain type `a`, `SemDerives` of `tmTInst 0 a b`.
- At `.imp p q` / `.all a b` containing `.typeAll`: Kripke implication / universal quantifier. -/
def SemDerives (env : TermEnv) (kt : KnownTrie) (d : UNat) (ts : TpList) (hs : TmList) (q : Tm) : Prop :=
  if _hta : tmHasTypeAll q = false then
    ∃ e : Pf, pfProt e = true ∧ pfNoTypeLam e = true ∧ PfRefIdx env kt (.ctx d ts hs) e q
  else
    match q with
    | .typeAll b =>
      (ts = .nil ∧ hs = .nil ∧ tmPrefixTypeAll b = true →
        ∃ e : Pf, pfProt e = true ∧ PfRefIdx env kt (.ctx d .nil .nil) e (.typeAll b)) ∧
      (∀ d2 ts2 hs2 a, CtxExt d ts hs d2 ts2 hs2 → TpPlain d2 a .t →
        SemDerives env kt d2 ts2 hs2 (tmTInst 0 a b))
    | .imp p1 p2 =>
      ∀ d2 ts2 hs2, CtxExt d ts hs d2 ts2 hs2 →
        SemDerives env kt d2 ts2 hs2 p1 → SemDerives env kt d2 ts2 hs2 p2
    | .all a b =>
      ∀ d2 ts2 hs2 m m2 i r,
        CtxExt d ts hs d2 ts2 hs2 →
        tmProt m = true →
        TmInferEnv env d2 ts2 m a →
        TmDeltaTT env.tt m m2 →
        TmInst .z m2 b i →
        TmNormTT env.tt i r →
        tmTypeAllRank r ≤ tmTypeAllRank b →
        SemDerives env kt d2 ts2 hs2 r
    | _ => False
termination_by tmTypeAllRank q
decreasing_by
  · simp [tmTypeAllRank]
  · simp [tmTypeAllRank, Bool.eq_true_of_not_eq_false _hta]; omega
  · simp [tmTypeAllRank, Bool.eq_true_of_not_eq_false _hta]; omega
  · simp only [tmTypeAllRank, Bool.eq_true_of_not_eq_false _hta, ↓reduceIte]; omega

theorem semDerives_of_rank0 {env : TermEnv} {kt : KnownTrie} {d : UNat} {ts : TpList} {hs : TmList}
    {q : Tm} (h0 : tmHasTypeAll q = false) :
    SemDerives env kt d ts hs q ↔
      ∃ e : Pf, pfProt e = true ∧ pfNoTypeLam e = true ∧ PfRefIdx env kt (.ctx d ts hs) e q := by
  rw [SemDerives]; simp [h0]

theorem semDerives_typeAll_iff {env : TermEnv} {kt : KnownTrie} {d : UNat} {ts : TpList} {hs : TmList}
    {b : Tm} :
    SemDerives env kt d ts hs (.typeAll b) ↔
      (ts = .nil ∧ hs = .nil ∧ tmPrefixTypeAll b = true →
        ∃ e : Pf, pfProt e = true ∧ PfRefIdx env kt (.ctx d .nil .nil) e (.typeAll b)) ∧
      (∀ d2 ts2 hs2 a, CtxExt d ts hs d2 ts2 hs2 → TpPlain d2 a .t →
        SemDerives env kt d2 ts2 hs2 (tmTInst 0 a b)) := by
  rw [SemDerives]; simp [tmHasTypeAll]

theorem semDerives_imp_pos_iff {env : TermEnv} {kt : KnownTrie} {d : UNat} {ts : TpList} {hs : TmList}
    {p1 p2 : Tm} (hpos : tmHasTypeAll (.imp p1 p2) = true) :
    SemDerives env kt d ts hs (.imp p1 p2) ↔
      ∀ d2 ts2 hs2, CtxExt d ts hs d2 ts2 hs2 →
        SemDerives env kt d2 ts2 hs2 p1 → SemDerives env kt d2 ts2 hs2 p2 := by
  rw [SemDerives]; simp [hpos]

theorem semDerives_all_pos_iff {env : TermEnv} {kt : KnownTrie} {d : UNat} {ts : TpList} {hs : TmList}
    {a : Tp} {b : Tm} (hpos : tmHasTypeAll (.all a b) = true) :
    SemDerives env kt d ts hs (.all a b) ↔
      ∀ d2 ts2 hs2 m m2 i r,
        CtxExt d ts hs d2 ts2 hs2 →
        tmProt m = true →
        TmInferEnv env d2 ts2 m a →
        TmDeltaTT env.tt m m2 →
        TmInst .z m2 b i →
        TmNormTT env.tt i r →
        tmTypeAllRank r ≤ tmTypeAllRank b →
        SemDerives env kt d2 ts2 hs2 r := by
  rw [SemDerives]; simp [hpos]

/-- Kripke monotonicity of `SemDerives` under `CtxExt`. -/
theorem semDerives_weaken {env : TermEnv} {kt : KnownTrie}
    {d1 d2 : UNat} {ts1 ts2 : TpList} {hs1 hs2 : TmList} {q : Tm}
    (hext : CtxExt d1 ts1 hs1 d2 ts2 hs2)
    (h : SemDerives env kt d1 ts1 hs1 q) :
    SemDerives env kt d2 ts2 hs2 q := by
  by_cases h0 : tmHasTypeAll q = false
  · rw [semDerives_of_rank0 h0] at h ⊢
    obtain ⟨e, hprot, hmono, hpf⟩ := h
    obtain ⟨e', hprot', hmono', hpf'⟩ := pfRefIdx_weaken_ext hmono hext hpf
    exact ⟨e', hprot'.trans hprot, hmono', hpf'⟩
  · have hpos : tmHasTypeAll q = true := Bool.eq_true_of_not_eq_false h0
    cases q with
    | typeAll b =>
      rw [semDerives_typeAll_iff] at h ⊢
      refine ⟨?_, fun d3 ts3 hs3 a hext2 hpl => h.2 d3 ts3 hs3 a (hext.trans hext2) hpl⟩
      rintro ⟨rfl, rfl, hpref⟩
      obtain ⟨hle, ⟨_, _, hts_eq⟩, ⟨φ, hφ⟩⟩ := hext
      have hts1 : ts1 = .nil := by cases ts1 <;> simp [tpsAppendFn] at hts_eq ⊢
      have hhs1 : hs1 = .nil := by
        cases hs1 with
        | nil => rfl
        | cons x _ => have := hφ 0 x rfl; simp [tmsNthFn] at this
      subst hts1; subst hhs1
      obtain ⟨e, hprot, hpf⟩ := h.1 ⟨rfl, rfl, hpref⟩
      exact ⟨e, hprot, pfRefIdx_weaken_depth hle hpf⟩
    | imp p1 p2 =>
      rw [semDerives_imp_pos_iff hpos] at h ⊢
      intro d3 ts3 hs3 hext2 hp1
      exact h d3 ts3 hs3 (hext.trans hext2) hp1
    | all a b =>
      rw [semDerives_all_pos_iff hpos] at h ⊢
      intro d3 ts3 hs3 m m2 i r hext2 hm_prot hm hdm hi hn hrk
      exact h d3 ts3 hs3 m m2 i r (hext.trans hext2) hm_prot hm hdm hi hn hrk
    | _ => simp [tmHasTypeAll] at hpos

/-- Extract a concrete protected `PfRefIdx` derivation from `SemDerives` for any prefix-polymorphic
proposition in an empty term/hypothesis context. -/
theorem semDerives_extract {env : TermEnv} {kt : KnownTrie} {d : UNat} {q : Tm}
    (hpref : tmPrefixTypeAll q = true)
    (h : SemDerives env kt d .nil .nil q) :
    ∃ e : Pf, pfProt e = true ∧ PfRefIdx env kt (.ctx d .nil .nil) e q := by
  cases hq : q with
  | typeAll b =>
    subst hq
    rw [semDerives_typeAll_iff] at h
    exact h.1 ⟨rfl, rfl, hpref⟩
  | _ =>
    have h0 : tmHasTypeAll q = false := by
      rw [hq] at hpref ⊢
      simp only [tmPrefixTypeAll, Bool.not_eq_true'] at hpref
      exact hpref
    rw [semDerives_of_rank0 h0] at h
    obtain ⟨e, hprot, _, hpf⟩ := h
    exact ⟨e, hprot, hq ▸ hpf⟩

/-- Any protected monomorphic proof (e.g., `Pf.known n`) of a prefix-polymorphic proposition
satisfies `SemDerives` (by applying nested `Pf.typeApp`s for each outer `.typeAll`). -/
theorem semDerives_of_noTypeLam_pf {env : TermEnv} {kt : KnownTrie} :
    ∀ (rk : Nat) {d : UNat} {ts : TpList} {hs : TmList} {e : Pf} {q : Tm},
    tmTypeAllRank q = rk →
    pfProt e = true → pfNoTypeLam e = true → tmPrefixTypeAll q = true →
    PfRefIdx env kt (.ctx d ts hs) e q →
    SemDerives env kt d ts hs q
  | rk, d, ts, hs, e, q, hrk, hprot, hmono, hpref, hpf => by
    cases hq : q with
    | typeAll b =>
      subst hq
      rw [semDerives_typeAll_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl, rfl, _⟩
        exact ⟨e, hprot, hpf⟩
      · intro d2 ts2 hs2 a hext hpl
        obtain ⟨e', hprot', hmono', hpf'⟩ := pfRefIdx_weaken_ext hmono hext hpf
        have hrk_lt : tmTypeAllRank b < rk := by
          simp [tmTypeAllRank] at hrk; omega
        exact semDerives_of_noTypeLam_pf (tmTypeAllRank b) (e := .typeApp e' a)
          (tmTypeAllRank_tinst 0 a b)
          (hprot'.trans hprot) hmono' (by rw [tmPrefixTypeAll_tinst]; exact hpref)
          (.typeApp hpl hpf' (tmTInst_iff.mpr rfl))
    | _ =>
      have h0 : tmHasTypeAll q = false := by
        rw [hq] at hpref ⊢
        simp only [tmPrefixTypeAll, Bool.not_eq_true'] at hpref
        exact hpref
      rw [← hq, semDerives_of_rank0 h0]
      exact ⟨e, hprot, hmono, hpf⟩
termination_by rk => rk

/-- Every known entry of `kt_base` satisfies `SemDerives` in any context. -/
theorem semDerives_of_known_base {env : TermEnv} {kt_base : KnownTrie}
    (henv : WellTypedEnv env) (hkt_base : WellFormedKnowns env kt_base)
    {n : Name} {p q : Tm} (hget : KtGet kt_base n (.known p)) (hnorm : TmNormTT env.tt p q)
    (d : UNat) (ts : TpList) (hs : TmList) :
    SemDerives env kt_base d ts hs q := by
  have ⟨_, hp_prop⟩ := hkt_base n p (ktGet_iff.mp hget).symm
  have hp_pref := tmIsPropEnv_prefixTypeAll hp_prop
  have hq_pref : tmPrefixTypeAll q = true := by
    have ⟨_, _, hpr⟩ := tmNormTT_typeAll_invariants henv (tmGenProp_of_isPropEnv hp_prop) hnorm
    exact hpr.trans hp_pref
  exact semDerives_of_noTypeLam_pf (tmTypeAllRank q) rfl rfl rfl hq_pref (.known hget hnorm)

/-- **Fundamental Theorem of the Logical Relation (`pfRefIdx_sem`):**
Every protected derivation `PfRefIdx env kt_ext (.ctx d_src ts_src hs_src) e q` evaluates under
any well-typed type substitution `σ` (`|σ| = d_src`), term substitution `γ` (`TermSubOk` for
`applyTpsTpListAt 0 σ ts_src`), and semantic hypothesis table `η` to `SemDerives` of the
normal form `q_nf` of `applyTmListAt 0 γ (applyTmTpListAt 0 σ q)` in `kt_base`. -/
theorem pfRefIdx_sem {env : TermEnv} {kt_ext kt_base : KnownTrie}
    (henv : WellTypedEnv env) (hkt_ext : WellFormedKnowns env kt_ext)
    (hkt_base : WellFormedKnowns env kt_base) (hacyc : RankedAcyclic env.tt)
    (hknown : ∀ n p q, KtGet kt_ext n (.known p) → TmNormTT env.tt p q →
      ∀ d ts hs, PlainCtx ts → SemDerives env kt_base d ts hs q)
    {d_src : UNat} {ts_src : TpList} {hs_src : TmList} {e : Pf} {q : Tm}
    (h : PfRefIdx env kt_ext (.ctx d_src ts_src hs_src) e q)
    (he_prot : pfProt e = true)
    (hhs_inv : ∀ i h0, tmsNthFn hs_src i = some h0 →
      tmNoTypeAll h0 = true ∧ tmBindClosed h0 = true ∧ tmFtv h0 ≤ d_src.toNat ∧ TmGenProp env ts_src h0)
    {d_tgt : UNat} {ts_tgt : TpList} {hs_tgt : TmList}
    (hts_tgt : PlainCtx ts_tgt)
    {σ : List Tp} (hσ_len : σ.length = d_src.toNat) (hσ_pl : ∀ t ∈ σ, TpPlain d_tgt t .t)
    {γ : List Tm} (hγ : TermSubOk env d_tgt ts_tgt (applyTpsTpListAt 0 σ ts_src) γ)
    (hη : ∀ i h0, tmsNthFn hs_src i = some h0 →
      ∀ h_nf, TmNormTT env.tt (applyTmListAt 0 γ (applyTmTpListAt 0 σ h0)) h_nf →
      ∃ e_h, pfProt e_h = true ∧ pfNoTypeLam e_h = true ∧
        PfRefIdx env kt_base (.ctx d_tgt ts_tgt hs_tgt) e_h h_nf)
    {q_nf : Tm}
    (hq_nf : TmNormTT env.tt (applyTmListAt 0 γ (applyTmTpListAt 0 σ q)) q_nf) :
    SemDerives env kt_base d_tgt ts_tgt hs_tgt q_nf := by
  have hnorm : NormalizingGenEnv env := normalizingGenEnv_of_wellTyped henv hacyc
  generalize hc : Ctx.ctx d_src ts_src hs_src = c at h
  induction h generalizing d_src ts_src hs_src d_tgt ts_tgt hs_tgt σ γ q_nf with
  | @hyp d0 ts0 hs0 i h0 hnth =>
    cases hc
    have ⟨hno, _, _, _⟩ := hhs_inv i.toNat h0 (tmsNth_iff.mp hnth)
    have hsub_no : tmNoTypeAll (applyTmListAt 0 γ (applyTmTpListAt 0 σ h0)) = true :=
      tmNoTypeAll_applyTmListAt hγ.noTypeAll_mem (by rw [tmNoTypeAll_applyTmTpListAt]; exact hno)
    have hnf_no := tmNormTT_noTypeAll henv hq_nf hsub_no
    rw [semDerives_of_rank0 (tmHasTypeAll_false_of_noTypeAll hnf_no)]
    exact hη i.toNat h0 (tmsNth_iff.mp hnth) q_nf hq_nf
  | @known c0 n p q0 hget hnorm0 =>
    cases hc
    have ⟨hp_prot, hp_prop⟩ := hkt_ext n p (ktGet_iff.mp hget).symm
    have hp_bc := tmBindClosed_of_prot hp_prot
    have hp_ftv : tmFtv p = 0 := by have := tmIsPropEnv_ftv_le hp_prop; simp at this; omega
    have hq0_ftv : tmFtv q0 = 0 := by
      have := tmNormTT_ftv_le henv.closedProtDefs hnorm0; omega
    have hq0_gp : TmGenProp env .nil q0 := by
      cases hnorm0 with
      | mk hd hnf =>
        exact tmNf_preserves_genProp henv hnf (tmDeltaTT_bindClosed henv.closedProtDefs hd hp_bc)
          (tmDeltaTT_preserves_genProp henv hd (tmGenProp_of_isPropEnv hp_prop))
    have hq0_fv : tmFv q0 = 0 := by have := tmGenProp_fv_le hq0_gp; simp only [tpsLenFn] at this; omega
    rw [applyTmTpListAt_ftv_noop (by omega), applyTmListAt_fv_noop (by omega)] at hq_nf
    have hq0_self : TmNormTT env.tt q0 q0 := by
      cases hnorm0 with
      | mk hd hnf =>
        have hdbc := tmDeltaTT_bindClosed henv.closedProtDefs hd hp_bc
        obtain ⟨hbc_q, hbn_q, hef_q, _⟩ := tmNf_props hnf hdbc
        have hdf_q := tmNf_defsFree hnf (tmDeltaTT_defsFree hd)
        have hd_self : TmDeltaTT env.tt q0 q0 := tmDeltaTT_of_defsFree hdf_q
        obtain ⟨q1, hq1⟩ := hnorm.norm_genProp .nil q0 hbc_q hq0_gp
        have heq : q1 = q0 := by
          cases hq1 with
          | mk hd1 hnf1 =>
            have hdeq := tmDeltaTT_unique hd1 hd_self; subst hdeq
            obtain ⟨_, hbn1, hef1, hs1⟩ := tmNf_props hnf1 hbc_q
            have hgp1 := tmNf_preserves_genProp henv hnf1 hbc_q hq0_gp
            have ht1 := genProp_betaNormal_tAppNoLam henv plainCtx_nil hbn1 hgp1
            have ht0 := genProp_betaNormal_tAppNoLam henv plainCtx_nil hbn_q hq0_gp
            have her := eConv_normal_eq (.symm (eConv_of_star hs1))
              (isENormal_of_betaNormal_etaFree_tAppNoLam hbn1 hef1 ht1)
              (isENormal_of_betaNormal_etaFree_tAppNoLam hbn_q hef_q ht0)
            exact eq_of_erase_eq_of_genProp hbn1 hbn_q her hgp1 hq0_gp
        subst heq; exact hq1
    have hq_eq : q_nf = q0 := tmNormTT_unique hq_nf hq0_self
    rw [hq_eq]
    exact hknown n p q0 hget hnorm0 d_tgt ts_tgt hs_tgt hts_tgt
  | @termApp d0 ts0 hs0 e0 m a b m2 i r he0 hm hdm hinst hnorm_i ihe =>
    cases hc
    simp only [pfProt, Bool.and_eq_true] at he_prot
    have hσ_sh : ∀ t ∈ σ, tpPlainShape t = true := fun t ht => (tpPlain_rel_iff.mp (hσ_pl t ht)).1
    have hσ_ftv : ∀ t ∈ σ, tpFtv t ≤ d_tgt.toNat := fun t ht => (tpPlain_rel_iff.mp (hσ_pl t ht)).2
    have hγ_bc : ∀ u ∈ γ, tmBindClosed u = true := fun u hu => tmBindClosed_of_prot (hγ.prot_mem u hu)
    obtain ⟨hall_bc, hall_ftv, hall_gp⟩ := pfRefIdx_props henv hkt_ext hhs_inv he_prot.1 he0
    have hall_sub_bc : tmBindClosed (applyTmListAt 0 γ (applyTmTpListAt 0 σ (.all a b))) = true :=
      tmBindClosed_applyTmListAt hγ_bc (by rw [tmBindClosed_applyTmTpListAt]; exact hall_bc)
    have hall_sub_gp : TmGenProp env ts_tgt (applyTmListAt 0 γ (applyTmTpListAt 0 σ (.all a b))) :=
      tmGenProp_applyTmList hγ (by rw [tmBindClosed_applyTmTpListAt]; exact hall_bc)
        (tmGenProp_applyTmTpListAt henv hσ_sh hall_gp)
    obtain ⟨all_nf, hall_nf⟩ := hnorm.norm_genProp ts_tgt _ hall_sub_bc hall_sub_gp
    have hsem_e := ihe he_prot.1 hhs_inv hts_tgt hσ_len hσ_pl hγ hη hall_nf rfl
    -- `all_nf` must have shape `.all a_sub b_nf`
    simp only [applyTmTpListAt_all, applyTmListAt_all] at hall_nf
    cases hall_nf with
    | mk hd_all hnf_all =>
      cases hd_all with
      | all hd_b =>
        cases hnf_all with
        | all hnf_b =>
          rename_i b_nf
          set a_sub := applyTpListAt 0 σ a
          set b_sub := applyTmListAt 1 γ (applyTmTpListAt 0 σ b)
          have hb_norm : TmNormTT env.tt b_sub b_nf := .mk hd_b hnf_b
          -- Substitute `m`
          set m_tp := applyTmTpListAt 0 σ m
          set m_sub := applyTmListAt 0 γ m_tp
          have hm_bc := tmBindClosed_of_prot he_prot.2
          have hm_tp_inf : TmInferEnv env d_tgt (applyTpsTpListAt 0 σ ts0) m_tp a_sub := by
            rw [tmInferEnv_iff_plainInfer_ftv] at hm ⊢
            refine ⟨tmPlainInfer_applyTmTpListAt henv hσ_sh hm.1, ?_⟩
            have hftv := tmFtv_applyTmTpListAt (off := 0) (n := d_tgt.toNat) (m := m) hσ_ftv (by omega)
            exact Nat.le_trans hftv (by omega)
          have hm_sub_inf : TmInferEnv env d_tgt ts_tgt m_sub a_sub :=
            tmInferEnv_applyTmList hγ (by rw [tmBindClosed_applyTmTpListAt]; exact hm_bc) hm_tp_inf
          have hm_sub_prot : tmProt m_sub = true :=
            tmProt_applyTmListAt hγ.prot_mem (by rw [tmProt_applyTmTpListAt]; exact he_prot.2)
          obtain ⟨m2_sub, hdm_sub⟩ := tmDeltaTT_exists_of_rankedAcyclic hacyc m_sub
          -- Show `TmNormTT env.tt (tmInst 0 m2_sub b_nf) q_nf` via `tmNormTT_eq_of_econv_genProp`!
          have hi_eq := tmInst_iff.mp hinst; subst hi_eq
          have hb_sub_bc : tmBindClosed b_sub = true := by
            simpa [b_sub, tmBindClosed] using hall_sub_bc
          have hall_sub_gp' : TmGenProp env ts_tgt (.all a_sub b_sub) := by
            simpa [a_sub, b_sub, applyTmTpListAt_all, applyTmListAt_all] using hall_sub_gp
          have ⟨ha_sub_sh, hb_sub_gp⟩ := tmGenProp_inv_all hall_sub_gp'
          have hdb_bc := tmDeltaTT_bindClosed henv.closedProtDefs hd_b hb_sub_bc
          obtain ⟨hbnf_bc, _, _, hstar_b⟩ := tmNf_props hnf_b hdb_bc
          have hbnf_gp := tmNf_preserves_genProp henv hnf_b hdb_bc (tmDeltaTT_preserves_genProp henv hd_b hb_sub_gp)
          have hm2_sub_bc := tmDeltaTT_bindClosed henv.closedProtDefs hdm_sub (tmBindClosed_of_prot hm_sub_prot)
          have hm2_sub_inf := tmDeltaTT_preserves_plainInfer henv hdm_sub (tmPlainInfer_of_inferEnv hm_sub_inf)
          have hinst_bc : tmBindClosed (tmInst 0 m2_sub b_nf) = true := tmBindClosed_inst hm2_sub_bc hbnf_bc
          have hinst_gp : TmGenProp env ts_tgt (tmInst 0 m2_sub b_nf) := tmGenProp_inst0 hm2_sub_inf hbnf_bc hbnf_gp
          obtain ⟨r_nf, hr_nf⟩ := hnorm.norm_genProp ts_tgt (tmInst 0 m2_sub b_nf) hinst_bc hinst_gp
          -- Prove `r_nf = q_nf` using `tmNormTT_eq_of_econv_genProp`
          obtain ⟨hr_bc, _, hr_gp⟩ := pfRefIdx_props henv hkt_ext hhs_inv
            (by simp [pfProt, he_prot.1, he_prot.2])
            (.termApp he0 hm hdm (tmInst_iff.mpr rfl) hnorm_i)
          have hr_sub_bc : tmBindClosed (applyTmListAt 0 γ (applyTmTpListAt 0 σ r)) = true :=
            tmBindClosed_applyTmListAt hγ_bc (by rw [tmBindClosed_applyTmTpListAt]; exact hr_bc)
          have hr_sub_gp : TmGenProp env ts_tgt (applyTmListAt 0 γ (applyTmTpListAt 0 σ r)) :=
            tmGenProp_applyTmList hγ (by rw [tmBindClosed_applyTmTpListAt]; exact hr_bc)
              (tmGenProp_applyTmTpListAt henv hσ_sh hr_gp)
          have hrr_eq : r_nf = q_nf := by
            apply tmNormTT_eq_of_econv_genProp henv hts_tgt hinst_bc hr_sub_bc hinst_gp hr_sub_gp hr_nf hq_nf
            intro d1 d2 hd1 hd2
            -- `d1 = tmInst 0 m2_sub b_nf` since both are defsFree
            have hd1_self : TmDeltaTT env.tt (tmInst 0 m2_sub b_nf) (tmInst 0 m2_sub b_nf) :=
              tmDeltaTT_of_defsFree (tmDefsFree_inst (tmDeltaTT_defsFree hdm_sub)
                (tmNf_defsFree hnf_b (tmDeltaTT_defsFree hd_b)))
            have hd1_eq := tmDeltaTT_unique hd1 hd1_self; subst hd1_eq
            -- Delta-expand `γ` and relate `d2` via `hnorm_i`
            obtain ⟨dγ, hdγ⟩ := listDeltaTT_exists_of_rankedAcyclic hacyc γ
            have hclosed := henv.closedProtDefs
            have hm2_bc := tmDeltaTT_bindClosed hclosed hdm hm_bc
            have hi_bc : tmBindClosed (tmInst 0 m2 b) = true := tmBindClosed_inst hm2_bc hall_bc
            cases hnorm_i with
            | mk hdi hnfi =>
              have hdi_bc := tmDeltaTT_bindClosed hclosed hdi hi_bc
              obtain ⟨_, _, _, hstar_i⟩ := tmNf_props hnfi hdi_bc
              have hr_df : tmDefsFree env.tt r = true := tmNf_defsFree hnfi (tmDeltaTT_defsFree hdi)
              have hdr_self : TmDeltaTT env.tt r r := tmDeltaTT_of_defsFree hr_df
              have hd2_exp : TmDeltaTT env.tt (applyTmListAt 0 γ (applyTmTpListAt 0 σ r))
                  (applyTmListAt 0 dγ (applyTmTpListAt 0 σ r)) :=
                tmDeltaTT_applyTmListAt hclosed hdγ (tmDeltaTT_applyTmTpListAt hclosed hdr_self)
              have hd2_eq := tmDeltaTT_unique hd2 hd2_exp; subst hd2_eq
              -- Also `m2_sub = applyTmListAt 0 dγ (applyTmTpListAt 0 σ m2)`
              have hdm_sub_exp : TmDeltaTT env.tt m_sub (applyTmListAt 0 dγ (applyTmTpListAt 0 σ m2)) :=
                tmDeltaTT_applyTmListAt hclosed hdγ (tmDeltaTT_applyTmTpListAt hclosed hdm)
              have hm2_sub_eq := tmDeltaTT_unique hdm_sub hdm_sub_exp
              -- Also `b_d` (from `hd_b`) = `applyTmListAt 1 dγ (applyTmTpListAt 0 σ db)` where `TmDeltaTT b db`
              obtain ⟨db, hdb⟩ := tmDeltaTT_exists_of_rankedAcyclic hacyc b
              have hd_b_exp : TmDeltaTT env.tt b_sub (applyTmListAt 1 dγ (applyTmTpListAt 0 σ db)) :=
                tmDeltaTT_applyTmListAt hclosed hdγ (tmDeltaTT_applyTmTpListAt hclosed hdb)
              have hdb_eq := tmDeltaTT_unique hd_b hd_b_exp
              -- Also `d_i` (from `hdi`) = `tmInst 0 m2 db`
              have hdi_exp : TmDeltaTT env.tt (tmInst 0 m2 b) (tmInst 0 m2 db) :=
                tmDeltaTT_inst hclosed (tmDeltaTT_of_defsFree (tmDeltaTT_defsFree hdm)) hdb
              have hdi_eq := tmDeltaTT_unique hdi hdi_exp
              have hdγ_bc : ∀ u ∈ dγ, tmBindClosed u = true :=
                hdγ.bindClosed_mem hclosed hγ_bc
              have hdb_bc0 := tmDeltaTT_bindClosed hclosed hdb hall_bc
              have hstep1 : EConv (erase (tmInst 0 m2_sub b_nf))
                  (erase (tmInst 0 m2_sub (applyTmListAt 1 dγ (applyTmTpListAt 0 σ db)))) := by
                rw [erase_inst_of_bindClosed hbnf_bc, erase_inst_of_bindClosed (hdb_eq ▸ hdb_bc)]
                exact eConv_einst .refl (hdb_eq ▸ .symm (eConv_of_star hstar_b))
              have hcomm_eq : tmInst 0 m2_sub (applyTmListAt 1 dγ (applyTmTpListAt 0 σ db)) =
                  applyTmListAt 0 dγ (applyTmTpListAt 0 σ (tmInst 0 m2 db)) := by
                rw [hm2_sub_eq, tmInst_applyTmTpListAt 0 σ 0 m2 db hdb_bc0]
                have hcomm : ∀ (l : List Tm) (x y : Tm),
                    applyTmListAt 0 l (tmInst 0 x y) =
                    tmInst 0 (applyTmListAt 0 l x) (applyTmListAt 1 l y) := by
                  intro l
                  induction l with
                  | nil => intro _ _; rfl
                  | cons v rest ihl =>
                    intro x y
                    simp only [applyTmListAt]
                    rw [tmInst_tmInst (d1 := 0) (d2 := 0) (Nat.le_refl 0)]
                    exact ihl (tmInst 0 (tmShift 0 rest.length v) x)
                      (tmInst 1 (tmShift 0 rest.length v) y)
                exact (hcomm dγ _ _).symm
              have hstep2 : EConv (erase (applyTmListAt 0 dγ (applyTmTpListAt 0 σ (tmInst 0 m2 db))))
                  (erase (applyTmListAt 0 dγ (applyTmTpListAt 0 σ r))) := by
                rw [erase_applyTmListAt hdγ_bc (by rw [tmBindClosed_applyTmTpListAt]; exact tmBindClosed_inst hm2_bc hdb_bc0),
                    erase_applyTmListAt hdγ_bc (by rw [tmBindClosed_applyTmTpListAt]; exact hr_bc),
                    erase_applyTmTpListAt, erase_applyTmTpListAt]
                exact eConv_applyETmListAt (eConv_applyETmTpListAt (hdi_eq ▸ eConv_of_star hstar_i))
              rw [hcomm_eq] at hstep1
              exact .trans hstep1 hstep2
          subst hrr_eq
          -- Now eliminate `hsem_e` at `.all a_sub b_nf`!
          by_cases hta : tmHasTypeAll (.all a_sub b_nf) = false
          · rw [semDerives_of_rank0 hta] at hsem_e
            obtain ⟨e_base, he_base_prot, he_base_mono, he_base_pf⟩ := hsem_e
            have hr_no : tmHasTypeAll r_nf = false := by
              have hta_b : tmHasTypeAll b_nf = false := hta
              have hno_m2 := tmPlainInfer_noTypeAll hm2_sub_inf
              have hta_i : tmHasTypeAll (tmInst 0 m2_sub b_nf) = false := by
                rw [tmHasTypeAll_inst hno_m2]; exact hta_b
              have ⟨h1, _, _⟩ := tmNormTT_typeAll_invariants henv hinst_gp hr_nf
              exact h1.trans hta_i
            rw [semDerives_of_rank0 hr_no]
            exact ⟨.termApp e_base m_sub,
              by simp only [pfProt, Bool.and_eq_true]; exact ⟨he_base_prot, hm_sub_prot⟩,
              he_base_mono,
              .termApp he_base_pf hm_sub_inf hdm_sub (tmInst_iff.mpr rfl) hr_nf⟩
          · have hpos : tmHasTypeAll (.all a_sub b_nf) = true := Bool.eq_true_of_not_eq_false hta
            rw [semDerives_all_pos_iff hpos] at hsem_e
            have hrk : tmTypeAllRank r_nf ≤ tmTypeAllRank b_nf := by
              have ⟨_, h2, _⟩ := tmNormTT_typeAll_invariants henv hinst_gp hr_nf
              rw [h2, tmTypeAllRank_inst (tmPlainInfer_noTypeAll hm2_sub_inf)]
            exact hsem_e d_tgt ts_tgt hs_tgt m_sub m2_sub (tmInst 0 m2_sub b_nf) r_nf
              (CtxExt.refl _ _ _) hm_sub_prot hm_sub_inf hdm_sub (tmInst_iff.mpr rfl) hr_nf hrk
  | @proofApp c0 e0 f0 p q he0 hf0 ihe ihf =>
    cases hc
    simp only [pfProt, Bool.and_eq_true] at he_prot
    have hσ_sh : ∀ t ∈ σ, tpPlainShape t = true := fun t ht => (tpPlain_rel_iff.mp (hσ_pl t ht)).1
    have hγ_bc : ∀ u ∈ γ, tmBindClosed u = true := fun u hu => tmBindClosed_of_prot (hγ.prot_mem u hu)
    obtain ⟨himp_bc, _, himp_gp⟩ := pfRefIdx_props henv hkt_ext hhs_inv he_prot.1 he0
    simp only [tmBindClosed, Bool.and_eq_true] at himp_bc
    have ⟨hp_gp, _⟩ := tmGenProp_inv_imp himp_gp
    have hp_sub_bc : tmBindClosed (applyTmListAt 0 γ (applyTmTpListAt 0 σ p)) = true :=
      tmBindClosed_applyTmListAt hγ_bc (by rw [tmBindClosed_applyTmTpListAt]; exact himp_bc.1)
    have hp_sub_gp : TmGenProp env ts_tgt (applyTmListAt 0 γ (applyTmTpListAt 0 σ p)) :=
      tmGenProp_applyTmList hγ (by rw [tmBindClosed_applyTmTpListAt]; exact himp_bc.1)
        (tmGenProp_applyTmTpListAt henv hσ_sh hp_gp)
    obtain ⟨p_nf, hp_nf⟩ := hnorm.norm_genProp ts_tgt _ hp_sub_bc hp_sub_gp
    have himp_nf : TmNormTT env.tt (applyTmListAt 0 γ (applyTmTpListAt 0 σ (.imp p q))) (.imp p_nf q_nf) := by
      simp only [applyTmTpListAt_imp, applyTmListAt_imp]
      cases hp_nf with
      | mk hdp hnfp =>
        cases hq_nf with
        | mk hdq hnfq => exact .mk (.imp hdp hdq) (.imp hnfp hnfq)
    have hsem_e := ihe he_prot.1 hhs_inv hts_tgt hσ_len hσ_pl hγ hη himp_nf rfl
    have hsem_f := ihf he_prot.2 hhs_inv hts_tgt hσ_len hσ_pl hγ hη hp_nf rfl
    by_cases hta : tmHasTypeAll (.imp p_nf q_nf) = false
    · simp only [tmHasTypeAll, Bool.or_eq_false_iff] at hta
      rw [semDerives_of_rank0 (by simp [tmHasTypeAll, hta.1, hta.2])] at hsem_e
      rw [semDerives_of_rank0 hta.1] at hsem_f
      rw [semDerives_of_rank0 hta.2]
      obtain ⟨e_base, hep, hem, hepf⟩ := hsem_e
      obtain ⟨f_base, hfp, hfm, hfpf⟩ := hsem_f
      exact ⟨.proofApp e_base f_base,
        by simp [pfProt, hep, hfp], by simp [pfNoTypeLam, hem, hfm], .proofApp hepf hfpf⟩
    · have hpos : tmHasTypeAll (.imp p_nf q_nf) = true := Bool.eq_true_of_not_eq_false hta
      rw [semDerives_imp_pos_iff hpos] at hsem_e
      exact hsem_e d_tgt ts_tgt hs_tgt (CtxExt.refl _ _ _) hsem_f
  | @termLam d0 ts0 hs0 hs2 a e0 b hpl hsh he0 ihe =>
    cases hc
    have hsh_eq := tmsShift1_iff.mp hsh; subst hsh_eq
    have hσ_sh : ∀ t ∈ σ, tpPlainShape t = true := fun t ht => (tpPlain_rel_iff.mp (hσ_pl t ht)).1
    have ⟨ha_sh, ha_ftv⟩ := tpPlain_rel_iff.mp hpl
    have ha_sub_pl : TpPlain d_tgt (applyTpListAt 0 σ a) .t :=
      tpPlain_applyTpListAt hσ_pl (by rw [hσ_len, UNat.ofNat_toNat]; exact hpl)
    have ha_sub_sh : tpPlainShape (applyTpListAt 0 σ a) = true := (tpPlain_rel_iff.mp ha_sub_pl).1
    have hhs2_inv : ∀ i h0, tmsNthFn (tmsShift1Fn hs0) i = some h0 →
        tmNoTypeAll h0 = true ∧ tmBindClosed h0 = true ∧ tmFtv h0 ≤ d0.toNat ∧
        TmGenProp env (.cons a ts0) h0 := by
      intro i h0 hi
      obtain ⟨h1, hi1, rfl⟩ := tmsNthFn_shift1_iff.mp hi
      obtain ⟨hno, hbc, hftv, hgp⟩ := hhs_inv i h1 hi1
      exact ⟨by rw [tmNoTypeAll_shift]; exact hno, tmBindClosed_shift hbc,
        by rw [tmFtv_shift]; exact hftv, tmGenProp_shift1_zero hgp⟩
    have he0_prot : pfProt e0 = true := he_prot
    obtain ⟨hb_bc, _, hb_gp⟩ := pfRefIdx_props henv hkt_ext hhs2_inv he0_prot he0
    have hb_fv : tmFv b ≤ γ.length + 1 := by
      have h1 := tmGenProp_fv_le hb_gp
      have hlen := hγ.length_eq
      rw [tpsLenFn_applyTpsTpListAt] at hlen
      simp only [tpsLenFn] at h1; omega
    -- Unpack `hq_nf` into `.all a_sub b_nf`
    simp only [applyTmTpListAt_all, applyTmListAt_all] at hq_nf
    cases hq_nf with
    | mk hd_all hnf_all =>
      cases hd_all with
      | all hd_b =>
        cases hnf_all with
        | all hnf_b =>
          rename_i b_nf
          set a_sub := applyTpListAt 0 σ a
          have hb_nf : TmNormTT env.tt (applyTmListAt 1 γ (applyTmTpListAt 0 σ b)) b_nf := .mk hd_b hnf_b
          by_cases hta : tmHasTypeAll (.all a_sub b_nf) = false
          · -- Rank 0: construct concrete `.termLam a_sub e_body`
            have hta_b : tmHasTypeAll b_nf = false := hta
            set γ' := Tm.db .z :: γ.map (tmShift 0 1)
            have hγ' : TermSubOk env d_tgt (.cons a_sub ts_tgt)
                (applyTpsTpListAt 0 σ (.cons a ts0)) γ' :=
              .cons rfl (.db (tpsNth_iff.mpr rfl)) hγ.shift1
            have hb_keep : applyTmListAt 0 γ' (applyTmTpListAt 0 σ b) =
                applyTmListAt 1 γ (applyTmTpListAt 0 σ b) :=
              applyTmListAt_keep_eq (off := 0) (by rw [tmFv_applyTmTpListAt]; omega)
            have hη' : ∀ i h0, tmsNthFn (tmsShift1Fn hs0) i = some h0 →
                ∀ h_nf, TmNormTT env.tt (applyTmListAt 0 γ' (applyTmTpListAt 0 σ h0)) h_nf →
                ∃ e_h, pfProt e_h = true ∧ pfNoTypeLam e_h = true ∧
                  PfRefIdx env kt_base (.ctx d_tgt (.cons a_sub ts_tgt) (tmsShift1Fn hs_tgt)) e_h h_nf := by
              intro i h0 hi h_nf hh_nf
              obtain ⟨h1, hi1, rfl⟩ := tmsNthFn_shift1_iff.mp hi
              obtain ⟨_, h1_bc, _, h1_gp⟩ := hhs_inv i h1 hi1
              have h1_fv : tmFv h1 ≤ γ.length := by
                have hf1 := tmGenProp_fv_le h1_gp
                have hlen := hγ.length_eq
                rw [tpsLenFn_applyTpsTpListAt] at hlen
                omega
              have hshift_eq : applyTmListAt 0 γ' (applyTmTpListAt 0 σ (tmShift 0 1 h1)) =
                  tmShift 0 1 (applyTmListAt 0 γ (applyTmTpListAt 0 σ h1)) := by
                rw [← tmShift_applyTmTpListAt 0 1 0 σ h1]
                have hfv' : tmFv (tmShift 0 1 (applyTmTpListAt 0 σ h1)) ≤ 0 + γ.length + 1 := by
                  have := tmFv_shift_le 0 1 (applyTmTpListAt 0 σ h1)
                  rw [tmFv_applyTmTpListAt] at this; omega
                rw [applyTmListAt_keep_eq hfv', applyTmListAt_shift_comm]
              rw [hshift_eq] at hh_nf
              have hγ_bc : ∀ u ∈ γ, tmBindClosed u = true := fun u hu => tmBindClosed_of_prot (hγ.prot_mem u hu)
              have h1_sub_bc : tmBindClosed (applyTmListAt 0 γ (applyTmTpListAt 0 σ h1)) = true :=
                tmBindClosed_applyTmListAt hγ_bc (by rw [tmBindClosed_applyTmTpListAt]; exact h1_bc)
              have h1_sub_gp := tmGenProp_applyTmList hγ (by rw [tmBindClosed_applyTmTpListAt]; exact h1_bc)
                (tmGenProp_applyTmTpListAt henv hσ_sh h1_gp)
              obtain ⟨h1_nf, hh1_nf⟩ := hnorm.norm_genProp ts_tgt _ h1_sub_bc h1_sub_gp
              have heq_nf : h_nf = tmShift 0 1 h1_nf :=
                tmNormTT_unique hh_nf (tmNormTT_shift henv.closedProtDefs hh1_nf)
              subst heq_nf
              obtain ⟨e_h, hep, hem, hepf⟩ := hη i h1 hi1 h1_nf hh1_nf
              exact ⟨pfTmShift 0 1 e_h, pfProt_tmShift hep, by rw [pfNoTypeLam_tmShift]; exact hem,
                pfRefIdx_tmShift1 henv hkt_base hem hepf⟩
            have hsem_b := ihe he_prot hhs2_inv (plainCtx_cons ha_sub_sh hts_tgt)
              hσ_len hσ_pl hγ' hη' (hb_keep.symm ▸ hb_nf) rfl
            rw [semDerives_of_rank0 hta_b] at hsem_b
            rw [semDerives_of_rank0 hta]
            obtain ⟨e_b, hbp, hbm, hbpf⟩ := hsem_b
            exact ⟨.termLam a_sub e_b, hbp, hbm, .termLam ha_sub_pl (tmsShift1_iff.mpr rfl) hbpf⟩
          · -- Positive rank: Kripke universal quantifier over `m_arg`
            have hpos : tmHasTypeAll (.all a_sub b_nf) = true := Bool.eq_true_of_not_eq_false hta
            rw [semDerives_all_pos_iff hpos]
            intro d2 ts2 hs2 m_arg m2_arg i_arg r_arg hext hm_prot hm_inf hdm_arg hi_arg hr_arg _
            have ⟨hle, ⟨ts_extra, hts_extra_pl, hts2_eq⟩, _⟩ := hext
            subst hts2_eq
            have hσ_pl2 : ∀ t ∈ σ, TpPlain d2 t .t := fun t ht => tpPlain_mono hle (hσ_pl t ht)
            have hγ2 : TermSubOk env d2 (tpsAppendFn ts_tgt ts_extra)
                (applyTpsTpListAt 0 σ (.cons a ts0)) (m_arg :: γ) :=
              .cons hm_prot hm_inf (hγ.weaken hle)
            have hη2 : ∀ i h0, tmsNthFn (tmsShift1Fn hs0) i = some h0 →
                ∀ h_nf, TmNormTT env.tt (applyTmListAt 0 (m_arg :: γ) (applyTmTpListAt 0 σ h0)) h_nf →
                ∃ e_h, pfProt e_h = true ∧ pfNoTypeLam e_h = true ∧
                  PfRefIdx env kt_base (.ctx d2 (tpsAppendFn ts_tgt ts_extra) hs2) e_h h_nf := by
              intro i h0 hi h_nf hh_nf
              obtain ⟨h1, hi1, rfl⟩ := tmsNthFn_shift1_iff.mp hi
              rw [← tmShift_applyTmTpListAt, applyTmListAt_cons_shift_cancel] at hh_nf
              obtain ⟨e_h, hep, hem, hepf⟩ := hη i h1 hi1 h_nf hh_nf
              obtain ⟨e_h', hep', hem', hepf'⟩ := pfRefIdx_weaken_ext hem hext hepf
              exact ⟨e_h', hep'.trans hep, hem', hepf'⟩
            have hγ_bc : ∀ u ∈ γ, tmBindClosed u = true := fun u hu => tmBindClosed_of_prot (hγ.prot_mem u hu)
            have hγ2_bc : ∀ u ∈ (m_arg :: γ), tmBindClosed u = true := fun u hu =>
              tmBindClosed_of_prot (hγ2.prot_mem u hu)
            have hb_sub_bc : tmBindClosed (applyTmListAt 0 (m_arg :: γ) (applyTmTpListAt 0 σ b)) = true :=
              tmBindClosed_applyTmListAt hγ2_bc (by rw [tmBindClosed_applyTmTpListAt]; exact hb_bc)
            have hb_sub_gp : TmGenProp env (tpsAppendFn ts_tgt ts_extra)
                (applyTmListAt 0 (m_arg :: γ) (applyTmTpListAt 0 σ b)) :=
              tmGenProp_applyTmList hγ2 (by rw [tmBindClosed_applyTmTpListAt]; exact hb_bc)
                (tmGenProp_applyTmTpListAt henv hσ_sh hb_gp)
            have hts2_pl : PlainCtx (tpsAppendFn ts_tgt ts_extra) := plainCtx_append hts_tgt hts_extra_pl
            obtain ⟨r_arg', hr_arg'⟩ := hnorm.norm_genProp (tpsAppendFn ts_tgt ts_extra) _ hb_sub_bc hb_sub_gp
            -- Prove `r_arg' = r_arg` via `tmNormTT_eq_of_econv_genProp`
            have hi_eq := tmInst_iff.mp hi_arg; subst hi_eq
            have hb1_bc : tmBindClosed (applyTmListAt 1 γ (applyTmTpListAt 0 σ b)) = true :=
              tmBindClosed_applyTmListAt hγ_bc (by rw [tmBindClosed_applyTmTpListAt]; exact hb_bc)
            have hb1_gp : TmGenProp env (.cons a_sub (tpsAppendFn ts_tgt ts_extra))
                (applyTmListAt 1 γ (applyTmTpListAt 0 σ b)) := by
              have h0 := tmGenProp_applyTmTpListAt (off := 0) henv hσ_sh hb_gp
              have h1 := tmGenProp_applyTmList_aux (pre := .cons a_sub .nil) (m := applyTmTpListAt 0 σ b)
                (hγ.weaken (ts2 := ts_extra) hle)
                (by rw [tmBindClosed_applyTmTpListAt]; exact hb_bc)
                (by simpa [tpsAppendFn, applyTpsTpListAt] using tmGenProp_append (ts2 := tpsAppendFn ts_tgt ts_extra) h0)
              simpa [tpsAppendFn, tpsLenFn] using h1
            have hclosed := henv.closedProtDefs
            have hdb_bc := tmDeltaTT_bindClosed hclosed hd_b hb1_bc
            obtain ⟨hbnf_bc, _, _, hstar_b⟩ := tmNf_props hnf_b hdb_bc
            have hbnf_gp := tmNf_preserves_genProp henv hnf_b hdb_bc (tmDeltaTT_preserves_genProp henv hd_b hb1_gp)
            have hm2_bc := tmDeltaTT_bindClosed hclosed hdm_arg (tmBindClosed_of_prot hm_prot)
            have hm2_inf := tmDeltaTT_preserves_plainInfer henv hdm_arg (tmPlainInfer_of_inferEnv hm_inf)
            have hi_bc : tmBindClosed (tmInst 0 m2_arg b_nf) = true := tmBindClosed_inst hm2_bc hbnf_bc
            have hi_gp : TmGenProp env (tpsAppendFn ts_tgt ts_extra) (tmInst 0 m2_arg b_nf) :=
              tmGenProp_inst0 hm2_inf hbnf_bc hbnf_gp
            have hr_eq : r_arg' = r_arg := by
              apply tmNormTT_eq_of_econv_genProp henv hts2_pl hb_sub_bc hi_bc hb_sub_gp hi_gp hr_arg' hr_arg
              intro d1 d2 hd1 hd2
              have hd2_self : TmDeltaTT env.tt (tmInst 0 m2_arg b_nf) (tmInst 0 m2_arg b_nf) :=
                tmDeltaTT_of_defsFree (tmDefsFree_inst (tmDeltaTT_defsFree hdm_arg)
                  (tmNf_defsFree hnf_b (tmDeltaTT_defsFree hd_b)))
              have hd2_eq := tmDeltaTT_unique hd2 hd2_self; subst hd2_eq
              rw [applyTmListAt_cons_eq] at hd1
              have hd1_exp : TmDeltaTT env.tt (tmInst 0 m_arg (applyTmListAt 1 γ (applyTmTpListAt 0 σ b)))
                  (tmInst 0 m2_arg _) :=
                tmDeltaTT_inst hclosed hdm_arg hd_b
              have hd1_eq := tmDeltaTT_unique hd1 hd1_exp; subst hd1_eq
              rw [erase_inst_of_bindClosed hdb_bc, erase_inst_of_bindClosed hbnf_bc]
              exact eConv_einst .refl (eConv_of_star hstar_b)
            subst hr_eq
            exact ihe he_prot hhs2_inv hts2_pl hσ_len hσ_pl2 hγ2 hη2 hr_arg' rfl
  | @proofLam d0 ts0 hs0 p p2 q0 e0 hp hnorm_p he0 ihe =>
    cases hc
    simp only [pfProt, Bool.and_eq_true] at he_prot
    have hσ_sh : ∀ t ∈ σ, tpPlainShape t = true := fun t ht => (tpPlain_rel_iff.mp (hσ_pl t ht)).1
    have hσ_ftv : ∀ t ∈ σ, tpFtv t ≤ d_tgt.toNat := fun t ht => (tpPlain_rel_iff.mp (hσ_pl t ht)).2
    have hγ_bc : ∀ u ∈ γ, tmBindClosed u = true := fun u hu => tmBindClosed_of_prot (hγ.prot_mem u hu)
    have hp_no := tmPlainInfer_noTypeAll (tmPlainInfer_of_inferEnv hp)
    have hp_bc := tmBindClosed_of_prot he_prot.1
    have hp_ftv := tmInferEnv_ftv_le hp
    have hp_gp : TmGenProp env ts0 p := .ofInfer (tmPlainInfer_of_inferEnv hp)
    have hp2_no := tmNormTT_noTypeAll henv hnorm_p hp_no
    have hp2_bc : tmBindClosed p2 = true := by
      cases hnorm_p with
      | mk hdp hnfp => exact (tmNf_props hnfp (tmDeltaTT_bindClosed henv.closedProtDefs hdp hp_bc)).1
    have hp2_ftv : tmFtv p2 ≤ d0.toNat := Nat.le_trans (tmNormTT_ftv_le henv.closedProtDefs hnorm_p) hp_ftv
    have hp2_gp : TmGenProp env ts0 p2 := by
      cases hnorm_p with
      | mk hdp hnfp =>
        exact tmNf_preserves_genProp henv hnfp (tmDeltaTT_bindClosed henv.closedProtDefs hdp hp_bc)
          (tmDeltaTT_preserves_genProp henv hdp hp_gp)
    have hhs'_inv : ∀ i h0, tmsNthFn (.cons p2 hs0) i = some h0 →
        tmNoTypeAll h0 = true ∧ tmBindClosed h0 = true ∧ tmFtv h0 ≤ d0.toNat ∧ TmGenProp env ts0 h0 := by
      intro i h0 hi
      cases i with
      | zero => simp only [tmsNthFn, Option.some.injEq] at hi; subst hi; exact ⟨hp2_no, hp2_bc, hp2_ftv, hp2_gp⟩
      | succ j => exact hhs_inv j h0 hi
    -- Substitute `p`
    set p_tp := applyTmTpListAt 0 σ p
    set p_sub := applyTmListAt 0 γ p_tp
    have hp_tp_inf : TmInferEnv env d_tgt (applyTpsTpListAt 0 σ ts0) p_tp .prop := by
      rw [tmInferEnv_iff_plainInfer_ftv] at hp ⊢
      refine ⟨by simpa [applyTpListAt_prop] using tmPlainInfer_applyTmTpListAt henv hσ_sh hp.1, ?_⟩
      have hftv := tmFtv_applyTmTpListAt (off := 0) (n := d_tgt.toNat) (m := p) hσ_ftv (by omega)
      exact Nat.le_trans hftv (by omega)
    have hp_sub_inf : TmInferEnv env d_tgt ts_tgt p_sub .prop :=
      tmInferEnv_applyTmList hγ (by rw [tmBindClosed_applyTmTpListAt]; exact hp_bc) hp_tp_inf
    have hp_sub_prot : tmProt p_sub = true :=
      tmProt_applyTmListAt hγ.prot_mem (by rw [tmProt_applyTmTpListAt]; exact he_prot.1)
    have hp_sub_bc := tmBindClosed_of_prot hp_sub_prot
    have hp_sub_gp : TmGenProp env ts_tgt p_sub := .ofInfer (tmPlainInfer_of_inferEnv hp_sub_inf)
    obtain ⟨p_nf, hp_nf⟩ := hnorm.norm_genProp ts_tgt p_sub hp_sub_bc hp_sub_gp
    have hp_nf_no : tmNoTypeAll p_nf = true :=
      tmNormTT_noTypeAll henv hp_nf (tmPlainInfer_noTypeAll (tmPlainInfer_of_inferEnv hp_sub_inf))
    have hp_nf_hta : tmHasTypeAll p_nf = false := tmHasTypeAll_false_of_noTypeAll hp_nf_no
    -- Unpack `hq_nf` into `.imp p2_nf q_body_nf` and prove `p2_nf = p_nf`
    simp only [applyTmTpListAt_imp, applyTmListAt_imp] at hq_nf
    cases hq_nf with
    | mk hd_imp hnf_imp =>
      cases hd_imp with
      | imp hd_p2 hd_q0 =>
        cases hnf_imp with
        | imp hnf_p2 hnf_q0 =>
          rename_i p2_nf q_body_nf
          have hp2_nf_orig : TmNormTT env.tt (applyTmListAt 0 γ (applyTmTpListAt 0 σ p2)) p2_nf :=
            .mk hd_p2 hnf_p2
          have hq0_nf : TmNormTT env.tt (applyTmListAt 0 γ (applyTmTpListAt 0 σ q0)) q_body_nf :=
            .mk hd_q0 hnf_q0
          have hp2_sub_bc : tmBindClosed (applyTmListAt 0 γ (applyTmTpListAt 0 σ p2)) = true :=
            tmBindClosed_applyTmListAt hγ_bc (by rw [tmBindClosed_applyTmTpListAt]; exact hp2_bc)
          have hp2_sub_gp : TmGenProp env ts_tgt (applyTmListAt 0 γ (applyTmTpListAt 0 σ p2)) :=
            tmGenProp_applyTmList hγ (by rw [tmBindClosed_applyTmTpListAt]; exact hp2_bc)
              (tmGenProp_applyTmTpListAt henv hσ_sh hp2_gp)
          have hp2_eq : p2_nf = p_nf := by
            apply tmNormTT_eq_of_econv_genProp henv hts_tgt hp2_sub_bc hp_sub_bc hp2_sub_gp hp_sub_gp
              hp2_nf_orig hp_nf
            intro d1 d2 hd1 hd2
            obtain ⟨dγ, hdγ⟩ := listDeltaTT_exists_of_rankedAcyclic hacyc γ
            have hclosed := henv.closedProtDefs
            have hdγ_bc : ∀ u ∈ dγ, tmBindClosed u = true := hdγ.bindClosed_mem hclosed hγ_bc
            cases hnorm_p with
            | mk hdp hnfp =>
              have hdp_bc := tmDeltaTT_bindClosed hclosed hdp hp_bc
              obtain ⟨_, _, _, hstar_p⟩ := tmNf_props hnfp hdp_bc
              have hp2_df : tmDefsFree env.tt p2 = true := tmNf_defsFree hnfp (tmDeltaTT_defsFree hdp)
              have hd1_exp : TmDeltaTT env.tt (applyTmListAt 0 γ (applyTmTpListAt 0 σ p2))
                  (applyTmListAt 0 dγ (applyTmTpListAt 0 σ p2)) :=
                tmDeltaTT_applyTmListAt hclosed hdγ (tmDeltaTT_applyTmTpListAt hclosed (tmDeltaTT_of_defsFree hp2_df))
              have hd2_exp : TmDeltaTT env.tt p_sub (applyTmListAt 0 dγ (applyTmTpListAt 0 σ _)) :=
                tmDeltaTT_applyTmListAt hclosed hdγ (tmDeltaTT_applyTmTpListAt hclosed hdp)
              have hd1_eq := tmDeltaTT_unique hd1 hd1_exp; subst hd1_eq
              have hd2_eq := tmDeltaTT_unique hd2 hd2_exp; subst hd2_eq
              rw [erase_applyTmListAt hdγ_bc (by rw [tmBindClosed_applyTmTpListAt]; exact hp2_bc),
                  erase_applyTmListAt hdγ_bc (by rw [tmBindClosed_applyTmTpListAt]; exact hdp_bc),
                  erase_applyTmTpListAt, erase_applyTmTpListAt]
              exact eConv_applyETmListAt (eConv_applyETmTpListAt (.symm (eConv_of_star hstar_p)))
          subst hp2_eq
          by_cases hta : tmHasTypeAll (.imp p2_nf q_body_nf) = false
          · simp only [tmHasTypeAll, Bool.or_eq_false_iff] at hta
            have hη' : ∀ i h0, tmsNthFn (.cons p2 hs0) i = some h0 →
                ∀ h_nf, TmNormTT env.tt (applyTmListAt 0 γ (applyTmTpListAt 0 σ h0)) h_nf →
                ∃ e_h, pfProt e_h = true ∧ pfNoTypeLam e_h = true ∧
                  PfRefIdx env kt_base (.ctx d_tgt ts_tgt (.cons p2_nf hs_tgt)) e_h h_nf := by
              intro i h0 hi h_nf hh_nf
              cases i with
              | zero =>
                simp only [tmsNthFn, Option.some.injEq] at hi; subst hi
                have heq := tmNormTT_unique hh_nf hp2_nf_orig; subst heq
                exact ⟨.hyp .z, rfl, rfl, .hyp (tmsNth_iff.mpr rfl)⟩
              | succ j =>
                obtain ⟨e_h, hep, hem, hepf⟩ := hη j h0 hi h_nf hh_nf
                obtain ⟨e_h', hep', hem', hepf'⟩ :=
                  pfRefIdx_weaken_ext hem (CtxExt.cons_hyp d_tgt ts_tgt p2_nf hs_tgt) hepf
                exact ⟨e_h', hep'.trans hep, hem', hepf'⟩
            have hsem_q := ihe he_prot.2 hhs'_inv hts_tgt hσ_len hσ_pl hγ hη' hq0_nf rfl
            rw [semDerives_of_rank0 hta.2] at hsem_q
            rw [semDerives_of_rank0 (by simp [tmHasTypeAll, hta.1, hta.2])]
            obtain ⟨e_q, hqp, hqm, hqpf⟩ := hsem_q
            exact ⟨.proofLam p_sub e_q,
              by simp [pfProt, hp_sub_prot, hqp], hqm,
              .proofLam hp_sub_inf hp_nf hqpf⟩
          · have hpos : tmHasTypeAll (.imp p2_nf q_body_nf) = true := Bool.eq_true_of_not_eq_false hta
            rw [semDerives_imp_pos_iff hpos]
            intro d2 ts2 hs2 hext hsem_p
            rw [semDerives_of_rank0 hp_nf_hta] at hsem_p
            obtain ⟨e_f, hfp, hfm, hfpf⟩ := hsem_p
            have ⟨hle, ⟨ts_extra, hts_extra_pl, hts2_eq⟩, _⟩ := hext
            subst hts2_eq
            have hσ_pl2 : ∀ t ∈ σ, TpPlain d2 t .t := fun t ht => tpPlain_mono hle (hσ_pl t ht)
            have hγ2 : TermSubOk env d2 (tpsAppendFn ts_tgt ts_extra)
                (applyTpsTpListAt 0 σ ts0) γ := hγ.weaken hle
            have hη2 : ∀ i h0, tmsNthFn (.cons p2 hs0) i = some h0 →
                ∀ h_nf, TmNormTT env.tt (applyTmListAt 0 γ (applyTmTpListAt 0 σ h0)) h_nf →
                ∃ e_h, pfProt e_h = true ∧ pfNoTypeLam e_h = true ∧
                  PfRefIdx env kt_base (.ctx d2 (tpsAppendFn ts_tgt ts_extra) hs2) e_h h_nf := by
              intro i h0 hi h_nf hh_nf
              cases i with
              | zero =>
                simp only [tmsNthFn, Option.some.injEq] at hi; subst hi
                have heq := tmNormTT_unique hh_nf hp2_nf_orig; subst heq
                exact ⟨e_f, hfp, hfm, hfpf⟩
              | succ j =>
                obtain ⟨e_h, hep, hem, hepf⟩ := hη j h0 hi h_nf hh_nf
                obtain ⟨e_h', hep', hem', hepf'⟩ := pfRefIdx_weaken_ext hem hext hepf
                exact ⟨e_h', hep'.trans hep, hem', hepf'⟩
            exact ihe he_prot.2 hhs'_inv (plainCtx_append hts_tgt hts_extra_pl)
              hσ_len hσ_pl2 hγ2 hη2 hq0_nf rfl
  | @typeApp d0 ts0 hs0 e0 a b r hpl he0 htinst ihe =>
    cases hc
    have hσ_sh : ∀ t ∈ σ, tpPlainShape t = true := fun t ht => (tpPlain_rel_iff.mp (hσ_pl t ht)).1
    have ha_sub_pl : TpPlain d_tgt (applyTpListAt 0 σ a) .t :=
      tpPlain_applyTpListAt hσ_pl (by rw [hσ_len, UNat.ofNat_toNat]; exact hpl)
    have ha_sub_sh : tpPlainShape (applyTpListAt 0 σ a) = true := (tpPlain_rel_iff.mp ha_sub_pl).1
    have he0_prot : pfProt e0 = true := he_prot
    obtain ⟨htall_bc, _, htall_gp⟩ := pfRefIdx_props henv hkt_ext hhs_inv he0_prot he0
    simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at htall_bc
    have hb_fv0 : tmFv b = 0 := htall_bc.1
    have hb_bc : tmBindClosed b = true := htall_bc.2
    have hb_gp : TmGenProp env .nil b := tmGenProp_inv_typeAll htall_gp
    have hb_sub_bc : tmBindClosed (applyTmTpListAt 1 σ b) = true := by
      rw [tmBindClosed_applyTmTpListAt]; exact hb_bc
    have hb_sub_gp : TmGenProp env .nil (applyTmTpListAt 1 σ b) := by
      simpa [applyTpsTpListAt] using tmGenProp_applyTmTpListAt (off := 1) henv hσ_sh hb_gp
    obtain ⟨b_nf, hb_nf⟩ := hnorm.norm_genProp .nil (applyTmTpListAt 1 σ b) hb_sub_bc hb_sub_gp
    have htall_nf : TmNormTT env.tt (applyTmListAt 0 γ (applyTmTpListAt 0 σ (.typeAll b))) (.typeAll b_nf) := by
      simp only [applyTmTpListAt_typeAll, applyTmListAt_typeAll]
      rw [applyTmListAt_fv_noop (by rw [tmFv_applyTmTpListAt]; omega)]
      cases hb_nf with
      | mk hdb hnfb => exact .mk (.typeAll hdb) (.typeAll hnfb)
    have hsem_e := ihe he_prot hhs_inv hts_tgt hσ_len hσ_pl hγ hη htall_nf rfl
    rw [semDerives_typeAll_iff] at hsem_e
    have hsem_inst := hsem_e.2 d_tgt ts_tgt hs_tgt (applyTpListAt 0 σ a) (CtxExt.refl _ _ _) ha_sub_pl
    -- Relate `q_nf` to `tmTInst 0 (applyTpListAt 0 σ a) b_nf`
    have hr_eq := tmTInst_iff.mp htinst
    simp only [UNat.toNat_z] at hr_eq
    subst hr_eq
    have hcomm_t : ∀ (l : List Tp) (x : Tp) (y : Tm),
        applyTmTpListAt 0 l (tmTInst 0 x y) =
        tmTInst 0 (applyTpListAt 0 l x) (applyTmTpListAt 1 l y) := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons t rest ihl =>
        intro x y
        simp only [applyTmTpListAt, applyTpListAt]
        rw [tmTInst_tmTInst (d1 := 0) (d2 := 0) (Nat.le_refl 0)]
        exact ihl (tpInst 0 (tpShift 0 rest.length t) x)
          (tmTInst 1 (tpShift 0 rest.length t) y)
    rw [applyTmListAt_fv_noop (by rw [tmFv_applyTmTpListAt, tmFv_tinst]; omega),
        hcomm_t σ a b] at hq_nf
    have hinst_nf := tmTInst_preserves_normTT henv hnorm ha_sub_sh hb_sub_bc hb_sub_gp hb_nf
    have heq_nf : q_nf = tmTInst 0 (applyTpListAt 0 σ a) b_nf := tmNormTT_unique hq_nf hinst_nf
    subst heq_nf
    exact hsem_inst
  | @typeLam d0 e0 q0 he0 ihe =>
    cases hc
    cases hγ
    have hσ_sh : ∀ t ∈ σ, tpPlainShape t = true := fun t ht => (tpPlain_rel_iff.mp (hσ_pl t ht)).1
    have hσ_ftv : ∀ t ∈ σ, tpFtv t ≤ d_tgt.toNat := fun t ht => (tpPlain_rel_iff.mp (hσ_pl t ht)).2
    have he0_prot : pfProt e0 = true := he_prot
    obtain ⟨hq0_bc, hq0_ftv, hq0_gp⟩ :=
      pfRefIdx_props henv hkt_ext (fun _ _ hi => by simp [tmsNthFn] at hi) he0_prot he0
    simp only [UNat.toNat_s] at hq0_ftv
    simp only [applyTmTpListAt_typeAll, applyTmListAt] at hq_nf
    cases hq_nf with
    | mk hd_tall hnf_tall =>
      cases hd_tall with
      | typeAll hd_q0 =>
        cases hnf_tall with
        | typeAll hnf_q0 =>
          rename_i q0_nf
          have hq0_nf : TmNormTT env.tt (applyTmTpListAt 1 σ q0) q0_nf := .mk hd_q0 hnf_q0
          rw [semDerives_typeAll_iff]
          refine ⟨?_, ?_⟩
          · -- Direct witness in empty `(ts_tgt, hs_tgt)`
            rintro ⟨rfl, rfl, hpref⟩
            set σ' : List Tp := .var .z :: σ.map (tpShift 0 1)
            have hσ'_len : σ'.length = (UNat.s d0).toNat := by
              simp [σ', hσ_len, UNat.toNat_s]
            have hσ'_pl : ∀ t ∈ σ', TpPlain (.s d_tgt) t .t := by
              intro t ht
              rcases List.mem_cons.mp ht with rfl | hmem
              · rw [tpPlain_rel_iff]; simp [tpPlainShape, tpFtv, UNat.toNat_s]
              · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
                have ⟨hsh, hftv⟩ := tpPlain_rel_iff.mp (hσ_pl u hu)
                rw [tpPlain_rel_iff]
                refine ⟨by rw [tpPlainShape_shift]; exact hsh, ?_⟩
                have := tpFtv_shift_le 0 1 u
                simp only [UNat.toNat_s]; omega
            have hkeep : applyTmTpListAt 0 σ' q0 = applyTmTpListAt 1 σ q0 :=
              applyTmTpListAt_keep_eq (off := 0) (by omega)
            have hsem_body := ihe (hs_tgt := .nil) he_prot (fun _ _ hi => by cases hi) plainCtx_nil
              hσ'_len hσ'_pl .nil (fun _ _ hi => by cases hi) (by simp [applyTmListAt, hkeep]; exact hq0_nf) rfl
            obtain ⟨e_b, hbp, hbpf⟩ := semDerives_extract hpref hsem_body
            exact ⟨.typeLam e_b, hbp, .typeLam hbpf⟩
          · -- Instantiation with any plain type `a` in any extended context
            intro d2 ts2 hs2 a hext hpl_a
            obtain ⟨hle, ⟨ts_extra, hts_extra_pl, rfl⟩, _⟩ := hext
            have hσ'_len : (a :: σ).length = (UNat.s d0).toNat := by
              simp [hσ_len, UNat.toNat_s]
            have hσ'_pl : ∀ t ∈ (a :: σ), TpPlain d2 t .t := by
              intro t ht
              rcases List.mem_cons.mp ht with rfl | hmem
              · exact hpl_a
              · exact tpPlain_mono hle (hσ_pl t hmem)
            have ha_sh := (tpPlain_rel_iff.mp hpl_a).1
            have hq0_sub_bc : tmBindClosed (applyTmTpListAt 1 σ q0) = true := by
              rw [tmBindClosed_applyTmTpListAt]; exact hq0_bc
            have hq0_sub_gp : TmGenProp env .nil (applyTmTpListAt 1 σ q0) := by
              simpa [applyTpsTpListAt] using tmGenProp_applyTmTpListAt (off := 1) henv hσ_sh hq0_gp
            have hinst_nf : TmNormTT env.tt (applyTmTpListAt 0 (a :: σ) q0) (tmTInst 0 a q0_nf) := by
              rw [applyTmTpListAt_cons_eq]
              exact tmTInst_preserves_normTT henv hnorm ha_sh hq0_sub_bc hq0_sub_gp hq0_nf
            exact ihe he_prot (fun _ _ hi => by cases hi) (plainCtx_append hts_tgt hts_extra_pl)
              hσ'_len hσ'_pl .nil (fun _ _ hi => by cases hi) (by simpa [applyTmListAt] using hinst_nf) rfl

/-! ### Section 3.7: Unrestricted Polymorphic Cut & Concrete `KernelSystem` -/

/-- **Unrestricted Polymorphic Reference Cut (`pfRefIdx_cut_poly`):**
If `e` proves `q` (where `TmNormTT env.tt P q`, `TmIsPropEnv env .z .nil P`) in an extended
theory `kt_ext`, and every known `(n, p)` of `kt_ext` is either already in `kt_base` OR filled
by an arbitrary closed protected (possibly polymorphic `Pf.typeLam`) proof `eh` in `kt_base`,
then there exists a closed protected proof `e'` of `q` in `kt_base` directly! -/
theorem pfRefIdx_cut_poly {env : TermEnv} {kt_ext kt_base : KnownTrie}
    (henv : WellTypedEnv env) (hkt_ext : WellFormedKnowns env kt_ext)
    (hkt_base : WellFormedKnowns env kt_base) (hacyc : RankedAcyclic env.tt)
    (hholes : ∀ n p, ktGetFn kt_ext n = .known p →
      ktGetFn kt_base n = .known p ∨
      (∃ eh, pfProt eh = true ∧
        ∀ q_nf, TmNormTT env.tt p q_nf → PfRefIdx env kt_base (.ctx .z .nil .nil) eh q_nf))
    {P q : Tm} {e : Pf}
    (hP_prot : tmProt P = true) (hP_isprop : TmIsPropEnv env .z .nil P)
    (hP_norm : TmNormTT env.tt P q)
    (he_prot : pfProt e = true)
    (hpf : PfRefIdx env kt_ext (.ctx .z .nil .nil) e q) :
    ∃ e' : Pf, pfProt e' = true ∧ PfRefIdx env kt_base (.ctx .z .nil .nil) e' q := by
  have hnorm : NormalizingGenEnv env := normalizingGenEnv_of_wellTyped henv hacyc
  have tmNormTT_idemp : ∀ {p0 q0 : Tm}, tmProt p0 = true → TmIsPropEnv env .z .nil p0 →
      TmNormTT env.tt p0 q0 → TmNormTT env.tt q0 q0 := by
    intro p0 q0 hp0_prot hp0_prop hn0
    have hp0_bc := tmBindClosed_of_prot hp0_prot
    have hp0_gp := tmGenProp_of_isPropEnv hp0_prop
    cases hn0 with
    | mk hd hnf =>
      have hdbc := tmDeltaTT_bindClosed henv.closedProtDefs hd hp0_bc
      obtain ⟨hbc_q, hbn_q, hef_q, _⟩ := tmNf_props hnf hdbc
      have hgp_q := tmNf_preserves_genProp henv hnf hdbc (tmDeltaTT_preserves_genProp henv hd hp0_gp)
      have hd_self : TmDeltaTT env.tt q0 q0 :=
        tmDeltaTT_of_defsFree (tmNf_defsFree hnf (tmDeltaTT_defsFree hd))
      obtain ⟨q1, hq1⟩ := hnorm.norm_genProp .nil q0 hbc_q hgp_q
      have heq : q1 = q0 := by
        cases hq1 with
        | mk hd1 hnf1 =>
          have hdeq := tmDeltaTT_unique hd1 hd_self; subst hdeq
          obtain ⟨_, hbn1, hef1, hs1⟩ := tmNf_props hnf1 hbc_q
          have hgp1 := tmNf_preserves_genProp henv hnf1 hbc_q hgp_q
          have ht1 := genProp_betaNormal_tAppNoLam henv plainCtx_nil hbn1 hgp1
          have ht0 := genProp_betaNormal_tAppNoLam henv plainCtx_nil hbn_q hgp_q
          have her := eConv_normal_eq (.symm (eConv_of_star hs1))
            (isENormal_of_betaNormal_etaFree_tAppNoLam hbn1 hef1 ht1)
            (isENormal_of_betaNormal_etaFree_tAppNoLam hbn_q hef_q ht0)
          exact eq_of_erase_eq_of_genProp hbn1 hbn_q her hgp1 hgp_q
      subst heq; exact hq1
  have hknown : ∀ n p q0, KtGet kt_ext n (.known p) → TmNormTT env.tt p q0 →
      ∀ d ts hs, PlainCtx ts → SemDerives env kt_base d ts hs q0 := by
    intro n p q0 hget hnorm0 d ts hs hts
    rcases hholes n p (ktGet_iff.mp hget).symm with hbase | ⟨eh, heh_prot, heh_pf⟩
    · exact semDerives_of_known_base henv hkt_base (ktGet_iff.mpr hbase.symm) hnorm0 d ts hs
    · have ⟨hp_prot, hp_prop⟩ := hkt_ext n p (ktGet_iff.mp hget).symm
      have hq0_self := tmNormTT_idemp hp_prot hp_prop hnorm0
      have hsem0 : SemDerives env kt_base .z .nil .nil q0 :=
        pfRefIdx_sem henv hkt_base hkt_base hacyc
          (fun m p' q' hg hn d' ts' hs' _ => semDerives_of_known_base henv hkt_base hg hn d' ts' hs')
          (heh_pf q0 hnorm0) heh_prot (fun _ _ hi => by simp [tmsNthFn] at hi) plainCtx_nil
          (σ := []) rfl (fun _ hu => by simp at hu) (γ := []) .nil (fun _ _ hi => by simp [tmsNthFn] at hi)
          (by simpa [applyTmListAt, applyTmTpListAt] using hq0_self)
      have hext : CtxExt .z .nil .nil d ts hs :=
        ⟨Nat.zero_le _, ⟨ts, hts, rfl⟩, ⟨id, fun _ _ hi => by simp [tmsNthFn] at hi⟩⟩
      exact semDerives_weaken hext hsem0
  have hq_self := tmNormTT_idemp hP_prot hP_isprop hP_norm
  have hsem : SemDerives env kt_base .z .nil .nil q :=
    pfRefIdx_sem henv hkt_ext hkt_base hacyc hknown hpf he_prot (fun _ _ hi => by simp [tmsNthFn] at hi)
      plainCtx_nil (σ := []) rfl (fun _ hu => by simp at hu) (γ := []) .nil (fun _ _ hi => by simp [tmsNthFn] at hi)
      (by simpa [applyTmListAt, applyTmTpListAt] using hq_self)
  have hq_pref : tmPrefixTypeAll q = true := by
    have ⟨_, _, hpr⟩ := tmNormTT_typeAll_invariants henv (tmGenProp_of_isPropEnv hP_isprop) hP_norm
    exact hpr.trans (tmIsPropEnv_prefixTypeAll hP_isprop)
  exact semDerives_extract hq_pref hsem

/-- **Unrestricted Megalodon Derivability (`MegDerives`):**
A closed proposition `P` is derivable in `(env, kt)` if there exists ANY proof `e : Pf`
(monomorphic OR polymorphic, with arbitrary `Pf.typeLam` and `Pf.typeApp`) accepted by
`ThmCheckIdx env kt P e`. Zero `pfNoTypeLam` or `pfPlainTypes` restrictions! -/
def MegDerives (env : TermEnv) (kt : KnownTrie) (P : Tm) : Prop :=
  ∃ e : Pf, ThmCheckIdx env kt P e

/-- **Headline Theorem 1 (End-to-End Polymorphic Relative Soundness for `ThmCheckLazy` → `ThmCheckIdx`):**
If `thm.check.lazy` checks theorem `P` with ANY proof `e` (monomorphic or polymorphic) in a
well-typed ranked-acyclic indexed theory `(env, kt_ext)` containing typed hole hypotheses, and
every hole `(n, p)` in `kt_ext` not present in `kt_base` is filled by ANY closed proof `eh`
(monomorphic or polymorphic) accepted by `thm.check.lazy` in `(env, kt_base)`, then `P` is
derivable in the hole-free base theory `kt_base` by the reference kernel `ThmCheckIdx`. -/
theorem thmCheckLazy_relative_sound {env : TermEnv} {kt_ext kt_base : KnownTrie}
    (henv : WellTypedEnv env) (hkt_ext : WellFormedKnowns env kt_ext)
    (hkt_base : WellFormedKnowns env kt_base) (hacyc : RankedAcyclic env.tt)
    (hholes : ∀ n p, ktGetFn kt_ext n = .known p →
      ktGetFn kt_base n = .known p ∨ ∃ eh, ThmCheckLazy env kt_base p eh)
    {P : Tm} {e : Pf}
    (hlazy : ThmCheckLazy env kt_ext P e) :
    MegDerives env kt_base P := by
  obtain ⟨hP_prot, he_prot, hP_isprop, q, hP_norm, hpf_ref⟩ :=
    thmCheckLazy_refines_thmCheck henv hkt_ext hacyc hlazy
  have hholes_ref : ∀ n p, ktGetFn kt_ext n = .known p →
      ktGetFn kt_base n = .known p ∨
      (∃ eh, pfProt eh = true ∧
        ∀ q_nf, TmNormTT env.tt p q_nf → PfRefIdx env kt_base (.ctx .z .nil .nil) eh q_nf) := by
    intro n p hget
    rcases hholes n p hget with hbase | ⟨eh, hfill⟩
    · exact Or.inl hbase
    · obtain ⟨_, heh_prot, _, q_fill, hfill_norm, hfill_ref⟩ :=
        thmCheckLazy_refines_thmCheck henv hkt_base hacyc hfill
      refine Or.inr ⟨eh, heh_prot, fun q_nf hnorm => ?_⟩
      have heq := tmNormTT_unique hfill_norm hnorm
      subst heq; exact hfill_ref
  obtain ⟨e', he'_prot, hpf'⟩ :=
    pfRefIdx_cut_poly henv hkt_ext hkt_base hacyc hholes_ref hP_prot hP_isprop hP_norm he_prot hpf_ref
  exact ⟨e', hP_prot, he'_prot, hP_isprop, q, hP_norm, hpf'⟩

/-- Inserting a fresh name into `KnownTrie` preserves all prior entries. -/
theorem ktPutFn_fresh_sub {kt : KnownTrie} {h : Name} {S : Tm}
    (hfresh : ktGetFn kt h = .absent) :
    ∀ n p, ktGetFn kt n = .known p → ktGetFn (ktPutFn kt h (.known S)) n = .known p := by
  intro n p hget
  by_cases heq : n = h
  · subst heq; rw [hfresh] at hget; cases hget
  · have hput : KtPut kt h (.known S) (ktPutFn kt h (.known S)) := ktPut_iff.mpr rfl
    exact (ktGet_iff.mp (ktGet_ktPut_ne (Ne.symm heq) hput (ktGet_iff.mpr hget.symm))).symm

theorem wellFormedKnowns_put {env : TermEnv} {kt : KnownTrie} {h : Name} {S : Tm}
    (hkt : WellFormedKnowns env kt)
    (hS : tmProt S = true ∧ TmIsPropEnv env .z .nil S) :
    WellFormedKnowns env (ktPutFn kt h (.known S)) := by
  intro n p hget
  by_cases heq : n = h
  · subst heq
    have hput : KtPut kt n (.known S) (ktPutFn kt n (.known S)) := ktPut_iff.mpr rfl
    have hgetS : ktGetFn (ktPutFn kt n (.known S)) n = .known S :=
      (ktGet_iff.mp (ktGet_ktPut_eq hput)).symm
    rw [hgetS] at hget; cases hget; exact hS
  · have hput : KtPut kt h (.known S) (ktPutFn kt h (.known S)) := ktPut_iff.mpr rfl
    have hsame : ktGetFn kt n = ktGetFn (ktPutFn kt h (.known S)) n := by
      have h0 : KtGet kt n (ktGetFn kt n) := ktGet_iff.mpr rfl
      exact ktGet_iff.mp (ktGet_ktPut_ne (Ne.symm heq) hput h0)
    rw [← hsame] at hget
    exact hkt n p hget

/-- Unrestricted single-hole cut for `MegDerives` on a hole `h` (supports arbitrary polymorphic
proofs and polymorphic hole fills). -/
theorem megDerives_cut_hole {env : TermEnv} {kt : KnownTrie}
    (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    (hkt : WellFormedKnowns env kt) {h : Name} {S P : Tm}
    (hRel : MegDerives env (ktPutFn kt h (.known S)) P)
    (hFill : MegDerives env kt S) :
    MegDerives env kt P := by
  obtain ⟨e, hP_prot, he_prot, hP_isprop, q, hP_norm, hpf⟩ := hRel
  obtain ⟨eh, hS_prot, heh_prot, hS_isprop, qS, hS_norm, hpfS⟩ := hFill
  have hkt_ext : WellFormedKnowns env (ktPutFn kt h (.known S)) :=
    wellFormedKnowns_put hkt ⟨hS_prot, hS_isprop⟩
  have hholes : ∀ n p, ktGetFn (ktPutFn kt h (.known S)) n = .known p →
      ktGetFn kt n = .known p ∨
      (∃ eh', pfProt eh' = true ∧
        ∀ q_nf, TmNormTT env.tt p q_nf → PfRefIdx env kt (.ctx .z .nil .nil) eh' q_nf) := by
    intro n p hget
    by_cases heq : n = h
    · subst heq
      have hput : KtPut kt n (.known S) (ktPutFn kt n (.known S)) := ktPut_iff.mpr rfl
      have hgetS : ktGetFn (ktPutFn kt n (.known S)) n = .known S :=
        (ktGet_iff.mp (ktGet_ktPut_eq hput)).symm
      rw [hgetS] at hget; cases hget
      refine Or.inr ⟨eh, heh_prot, fun q_nf hnorm => ?_⟩
      have heqn := tmNormTT_unique hS_norm hnorm; subst heqn; exact hpfS
    · have hput : KtPut kt h (.known S) (ktPutFn kt h (.known S)) := ktPut_iff.mpr rfl
      have hsame : ktGetFn kt n = ktGetFn (ktPutFn kt h (.known S)) n := by
        have h0 : KtGet kt n (ktGetFn kt n) := ktGet_iff.mpr rfl
        exact ktGet_iff.mp (ktGet_ktPut_ne (Ne.symm heq) hput h0)
      rw [← hsame] at hget
      exact Or.inl hget
  obtain ⟨e', he'_prot, hpf'⟩ :=
    pfRefIdx_cut_poly henv hkt_ext hkt hacyc hholes hP_prot hP_isprop hP_norm he_prot hpf
  exact ⟨e', hP_prot, he'_prot, hP_isprop, q, hP_norm, hpf'⟩

/-- **Concrete Unrestricted `KernelSystem` instance for `MegalodonKernel.module`:**
Operates over well-formed indexed known-theories and closed protected propositions (`TmIsPropEnv`),
discharging arbitrary polymorphic holes and polymorphic proofs with zero `pfNoTypeLam` restriction. -/
def megalodonKernelSystem (env : TermEnv)
    (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt) : KernelSystem where
  Theory := { kt : KnownTrie // WellFormedKnowns env kt }
  Name := Name
  Stmt := { S : Tm // tmProt S = true ∧ TmIsPropEnv env .z .nil S }
  Derives := fun kt S => MegDerives env kt.1 S.1
  addHole := fun kt h S =>
    match hcur : ktGetFn kt.1 h with
    | .absent => ⟨ktPutFn kt.1 h (.known S.1), wellFormedKnowns_put kt.2 S.2⟩
    | .known _ => kt
  weaken_addHole := by
    intro ⟨kt, hkt⟩ h ⟨S, hS⟩ ⟨P, hP⟩ ⟨e, hP_prot, he_prot, hP_isprop, q, hP_norm, hpf⟩
    dsimp only
    split
    · next hcur =>
      exact ⟨e, hP_prot, he_prot, hP_isprop, q, hP_norm,
        pfRefIdx_mono_kt (ktPutFn_fresh_sub hcur) hpf⟩
    · exact ⟨e, hP_prot, he_prot, hP_isprop, q, hP_norm, hpf⟩
  cut_addHole := by
    intro ⟨kt, hkt⟩ h ⟨S, hS⟩ ⟨P, hP⟩ hRel hFill
    dsimp only at hRel hFill ⊢
    split at hRel
    · exact megDerives_cut_hole henv hacyc hkt hRel hFill
    · exact hRel

/-- **Headline Theorem 3 (Unrestricted Megalodon Acyclic Fill-Chain Soundness):**
Any theorem checked once by `ThmCheckLazy` relative to a list of fresh well-formed holes `H`
over a well-typed ranked-acyclic theory `(env, kt)` — with arbitrary polymorphic proofs and
arbitrary polymorphic hole fills — is derivable in the base theory `(env, kt)` with zero holes
once `H` is discharged by any acyclic `AcyclicFillChain`, with **no rechecking** of the theorem! -/
theorem megalodon_relative_derivation_sound {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    {kt : KnownTrie} (hkt : WellFormedKnowns env kt)
    {H : List (Name × { S : Tm // tmProt S = true ∧ TmIsPropEnv env .z .nil S })}
    {P : Tm} {e : Pf}
    (hlazy : ThmCheckLazy env
      (RelativeDerivationSound.addHoles (megalodonKernelSystem env henv hacyc) ⟨kt, hkt⟩ H).1 P e)
    (hChain : RelativeDerivationSound.AcyclicFillChain (megalodonKernelSystem env henv hacyc) ⟨kt, hkt⟩ H) :
    MegDerives env kt P := by
  let K := megalodonKernelSystem env henv hacyc
  let T_ext := RelativeDerivationSound.addHoles K ⟨kt, hkt⟩ H
  have href_idx : ThmCheckIdx env T_ext.1 P e :=
    thmCheckLazy_refines_thmCheck henv T_ext.2 hacyc hlazy
  have hP_wf : tmProt P = true ∧ TmIsPropEnv env .z .nil P := ⟨href_idx.1, href_idx.2.2.1⟩
  have hrel : K.Derives T_ext ⟨P, hP_wf⟩ := ⟨e, href_idx⟩
  exact RelativeDerivationSound.discharge_acyclic_chain K hrel hChain

/-! ## Section 4: Positive and Negative Examples + Axiom Audit -/

section Examples

private def holeName0 : Name := .o .nil
private def holeName1 : Name := .i .nil
private def propName0 : Name := .o (.o .nil)
private def propName1 : Name := .i (.o .nil)

/-- Positive example 1: `NsEq` accepts identical `NameSet` tries and `ns.has` finds
both elements of a union. -/
example :
    let s := nsUnionFn (nsSingleFn holeName0) (nsSingleFn holeName1)
    NsEq s s .t ∧ nsHasFn s holeName0 = true ∧ nsHasFn s holeName1 = true := by
  refine ⟨nsEq_iff.mpr rfl, ?_, ?_⟩
  · simp [nsHasFn_union, nsHasFn_single]
  · simp [nsHasFn_union, nsHasFn_single]

/-- Positive example 2: `p → p` checked by `ThmCheckLazy` relative to open hole `holeName0`,
then discharged via `thmCheckLazy_relative_sound` by filling `holeName0 := proofLam p (hyp 0)`. -/
example :
    let tt := ttPutFn .nil propName0 (.param .prop) .z
    let env : TermEnv := { ps := .nil, tt := tt }
    let p : Tm := .named propName0
    let stmt : Tm := .imp p p
    let kt_ext := ktPutFn .nil holeName0 (.known stmt)
    ThmCheckLazy env kt_ext stmt (.known holeName0) ∧
    MegDerives env .nil stmt := by
  intro tt env p stmt kt_ext
  let fill : Pf := .proofLam p (.hyp .z)
  have hgetP : ttGetFn tt propName0 = .param .prop :=
    ttGetFn_ttPutFn_eq .nil propName0 (.param .prop) .z
  have hp_inf : TmInferEnv env .z .nil p .prop := .named (ttGet_iff.mpr hgetP.symm) .param
  have hstmt_prop : TmIsPropEnv env .z .nil stmt := .imp (.imp hp_inf hp_inf)
  have hgetH : KtGet kt_ext holeName0 (.known stmt) :=
    ktGet_ktPut_eq (ktPut_iff.mpr rfl)
  have hlazy_rel : ThmCheckLazy env kt_ext stmt (.known holeName0) :=
    ⟨rfl, rfl, hstmt_prop, stmt, .known hgetH, .mk (tmEq_iff.mpr rfl) .eq⟩
  have hlazy_fill : ThmCheckLazy env .nil stmt fill :=
    ⟨rfl, rfl, hstmt_prop, stmt, .proofLam hp_inf (.hyp .z), .mk (tmEq_iff.mpr rfl) .eq⟩
  have henv : WellTypedEnv env :=
    { prims_closed := fun i a h => by cases i <;> simp [env, primsNthFn] at h
      params_closed := fun n a h => by
        by_cases hn : n = propName0
        · subst hn; rw [ttGetFn_ttPutFn_eq] at h; cases h; exact ⟨rfl, rfl⟩
        · rw [ttGetFn_ttPutFn_ne _ (Ne.symm hn)] at h; cases h
      defs_ok := fun n a b h => by
        by_cases hn : n = propName0
        · subst hn; rw [ttGetFn_ttPutFn_eq] at h; cases h
        · rw [ttGetFn_ttPutFn_ne _ (Ne.symm hn)] at h; cases h }
  have hacyc : RankedAcyclic env.tt := fun n rk a b h => by
    by_cases hn : n = propName0
    · subst hn; rw [ttGetRankedFn_ttPutFn_eq] at h; cases h
    · rw [ttGetRankedFn_ttPutFn_ne _ (Ne.symm hn)] at h; cases h
  have hkt_base : WellFormedKnowns env .nil := fun _ _ h => by cases h
  have hkt_ext : WellFormedKnowns env kt_ext := wellFormedKnowns_put hkt_base ⟨rfl, hstmt_prop⟩
  have hholes : ∀ n q, ktGetFn kt_ext n = .known q →
      ktGetFn .nil n = .known q ∨ ∃ eh, ThmCheckLazy env .nil q eh := by
    intro n q hq
    by_cases hn : n = holeName0
    · subst hn
      have h1 : ktGetFn kt_ext holeName0 = .known stmt := (ktGet_iff.mp hgetH).symm
      rw [h1] at hq; cases hq
      exact Or.inr ⟨fill, hlazy_fill⟩
    · have hput : KtPut .nil holeName0 (.known stmt) kt_ext := ktPut_iff.mpr rfl
      have h1 := ktGet_iff.mp (ktGet_ktPut_ne (Ne.symm hn) hput (ktGet_iff.mpr (rfl : ktGetFn .nil n = .absent).symm))
      rw [← h1] at hq; cases hq
  exact ⟨hlazy_rel, thmCheckLazy_relative_sound henv hkt_ext hkt_base hacyc hholes hlazy_rel⟩

/-- Positive example 3: 2-step acyclic fill chain (`holeName0 := known holeName1`,
`holeName1 := proofLam p (hyp 0)`) discharging `p → p` with `megalodon_relative_derivation_sound`. -/
example :
    let tt := ttPutFn .nil propName0 (.param .prop) .z
    let env : TermEnv := { ps := .nil, tt := tt }
    let p : Tm := .named propName0
    let stmt : Tm := .imp p p
    MegDerives env .nil stmt := by
  intro tt env p stmt
  have hgetP : ttGetFn tt propName0 = .param .prop :=
    ttGetFn_ttPutFn_eq .nil propName0 (.param .prop) .z
  have hp_inf : TmInferEnv env .z .nil p .prop := .named (ttGet_iff.mpr hgetP.symm) .param
  have hstmt_prop : TmIsPropEnv env .z .nil stmt := .imp (.imp hp_inf hp_inf)
  have henv : WellTypedEnv env :=
    { prims_closed := fun i a h => by cases i <;> simp [env, primsNthFn] at h
      params_closed := fun n a h => by
        by_cases hn : n = propName0
        · subst hn; rw [ttGetFn_ttPutFn_eq] at h; cases h; exact ⟨rfl, rfl⟩
        · rw [ttGetFn_ttPutFn_ne _ (Ne.symm hn)] at h; cases h
      defs_ok := fun n a b h => by
        by_cases hn : n = propName0
        · subst hn; rw [ttGetFn_ttPutFn_eq] at h; cases h
        · rw [ttGetFn_ttPutFn_ne _ (Ne.symm hn)] at h; cases h }
  have hacyc : RankedAcyclic env.tt := fun n rk a b h => by
    by_cases hn : n = propName0
    · subst hn; rw [ttGetRankedFn_ttPutFn_eq] at h; cases h
    · rw [ttGetRankedFn_ttPutFn_ne _ (Ne.symm hn)] at h; cases h
  have hkt_base : WellFormedKnowns env .nil := fun _ _ h => by cases h
  let K := megalodonKernelSystem env henv hacyc
  let stmtS : K.Stmt := ⟨stmt, rfl, hstmt_prop⟩
  let H : List (Name × K.Stmt) := [(holeName0, stmtS), (holeName1, stmtS)]
  have hdp : TmDeltaTT tt p p := .named (ttGet_iff.mpr hgetP.symm) .param
  have hnorm_p : TmNormTT tt p p := .mk hdp .named
  have hnorm_stmt : TmNormTT tt stmt stmt := .mk (.imp hdp hdp) (.imp .named .named)
  have hfill1 : K.Derives ⟨.nil, hkt_base⟩ stmtS :=
    ⟨.proofLam p (.hyp .z), rfl, rfl, hstmt_prop, stmt, hnorm_stmt,
      .proofLam hp_inf hnorm_p (.hyp .z)⟩
  have hkt1_val : (RelativeDerivationSound.addHoles K ⟨.nil, hkt_base⟩ [(holeName1, stmtS)]).1 =
      ktPutFn .nil holeName1 (.known stmt) := rfl
  have hfill0 : K.Derives (RelativeDerivationSound.addHoles K ⟨.nil, hkt_base⟩ [(holeName1, stmtS)]) stmtS := by
    refine ⟨.known holeName1, rfl, rfl, hstmt_prop, stmt, hnorm_stmt, ?_⟩
    rw [hkt1_val]
    exact .known (ktGet_ktPut_eq (ktPut_iff.mpr rfl)) hnorm_stmt
  have hchain : RelativeDerivationSound.AcyclicFillChain K ⟨.nil, hkt_base⟩ H :=
    .cons hfill0 (.cons hfill1 .nil)
  have hne : holeName0 ≠ holeName1 := by decide
  have hfresh0 : ktGetFn (ktPutFn .nil holeName1 (.known stmt)) holeName0 = .absent := by
    have hput : KtPut .nil holeName1 (.known stmt) (ktPutFn .nil holeName1 (.known stmt)) :=
      ktPut_iff.mpr rfl
    exact (ktGet_iff.mp (ktGet_ktPut_ne hne.symm hput (ktGet_iff.mpr rfl))).symm
  have hlazy_rel : ThmCheckLazy env (RelativeDerivationSound.addHoles K ⟨.nil, hkt_base⟩ H).1
      stmt (.known holeName0) := by
    refine ⟨rfl, rfl, hstmt_prop, stmt, ?_, .mk (tmEq_iff.mpr rfl) .eq⟩
    have hktH : (RelativeDerivationSound.addHoles K ⟨.nil, hkt_base⟩ H).1 =
        ktPutFn (ktPutFn .nil holeName1 (.known stmt)) holeName0 (.known stmt) := by
      show (K.addHole (RelativeDerivationSound.addHoles K ⟨.nil, hkt_base⟩ [(holeName1, stmtS)])
        holeName0 stmtS).1 = _
      change (match ktGetFn (RelativeDerivationSound.addHoles K ⟨.nil, hkt_base⟩ [(holeName1, stmtS)]).1 holeName0 with
        | .absent => ktPutFn (RelativeDerivationSound.addHoles K ⟨.nil, hkt_base⟩ [(holeName1, stmtS)]).1 holeName0 (.known stmt)
        | .known _ => (RelativeDerivationSound.addHoles K ⟨.nil, hkt_base⟩ [(holeName1, stmtS)]).1) = _
      rw [hkt1_val, hfresh0]
    rw [hktH]
    exact .known (ktGet_ktPut_eq (ktPut_iff.mpr rfl))
  exact megalodon_relative_derivation_sound henv hacyc hkt_base hlazy_rel hchain

/-- Positive example 4 (Polymorphic Hole Fill with `Pf.typeLam`):
Hole `holeName0 : ∀ α. ∀ x : α. p → p` is instantiated at `.prop` and applied to `p` INSIDE
a non-empty hypothesis context (`proofLam p`), then discharged via `thmCheckLazy_relative_sound`
by filling `holeName0 := Pf.typeLam (Pf.termLam (.var .z) (Pf.proofLam p (.hyp .z)))` (a
polymorphic proof with `pfNoTypeLam = false`). -/
example :
    let tt := ttPutFn .nil propName0 (.param .prop) .z
    let env : TermEnv := { ps := .nil, tt := tt }
    let p : Tm := .named propName0
    let polyStmt : Tm := .typeAll (.all (.var .z) (.imp p p))
    let polyFill : Pf := .typeLam (.termLam (.var .z) (.proofLam p (.hyp .z)))
    let depStmt : Tm := .imp p p
    let depPf : Pf := .proofLam p (.proofApp (.termApp (.typeApp (.known holeName0) .prop) p) (.hyp .z))
    let kt_ext := ktPutFn .nil holeName0 (.known polyStmt)
    pfNoTypeLam polyFill = false ∧
    ThmCheckLazy env kt_ext depStmt depPf ∧
    ThmCheckLazy env .nil polyStmt polyFill ∧
    MegDerives env .nil depStmt := by
  intro tt env p polyStmt polyFill depStmt depPf kt_ext
  have hgetP : ttGetFn tt propName0 = .param .prop :=
    ttGetFn_ttPutFn_eq .nil propName0 (.param .prop) .z
  have hp_inf : TmInferEnv env .z .nil p .prop := .named (ttGet_iff.mpr hgetP.symm) .param
  have hp_inf1 : TmInferEnv env (.s .z) (.cons (.var .z) .nil) p .prop :=
    .named (ttGet_iff.mpr hgetP.symm) .param
  have hvar0_pl : TpPlain (.s .z) (.var .z) .t :=
    tpPlain_rel_iff.mpr ⟨rfl, by simp [tpFtv, UNat.toNat_s, UNat.toNat_z]⟩
  have hpoly_prop : TmIsPropEnv env .z .nil polyStmt :=
    .typeAll (.all (.all hvar0_pl (.imp hp_inf1 hp_inf1)))
  have hdep_prop : TmIsPropEnv env .z .nil depStmt := .imp (.imp hp_inf hp_inf)
  have hgetH : KtGet kt_ext holeName0 (.known polyStmt) :=
    ktGet_ktPut_eq (ktPut_iff.mpr rfl)
  have hwh_tall : WhnfHead env.tt polyStmt (.tall (.all (.var .z) (.imp p p))) :=
    .mk (.mk .typeAll) .tall .tall
  have hwh_all : WhnfHead env.tt (.all .prop (.imp p p)) (.all .prop (.imp p p)) :=
    .mk (.mk .all) .all .all
  have hwh_imp : WhnfHead env.tt (.imp p p) (.imp p p) :=
    .mk (.mk .imp) .imp .imp
  have hlazy_dep : ThmCheckLazy env kt_ext depStmt depPf := by
    refine ⟨rfl, rfl, hdep_prop, depStmt, ?_, .mk (tmEq_iff.mpr rfl) .eq⟩
    refine .proofLam hp_inf (.proofApp ?_ hwh_imp (.hyp .z) (.mk (tmEq_iff.mpr rfl) .eq))
    refine .termApp ?_ hwh_all hp_inf (tmInst_iff.mpr rfl)
    exact .typeApp (tpPlain_rel_iff.mpr ⟨rfl, by simp [tpFtv]⟩) (.known hgetH) hwh_tall (tmTInst_iff.mpr rfl)
  have hlazy_poly : ThmCheckLazy env .nil polyStmt polyFill :=
    ⟨rfl, rfl, hpoly_prop, polyStmt,
      .typeLam (.termLam hvar0_pl (tmsShift1_iff.mpr rfl) (.proofLam hp_inf1 (.hyp .z))),
      .mk (tmEq_iff.mpr rfl) .eq⟩
  have henv : WellTypedEnv env :=
    { prims_closed := fun i a h => by cases i <;> simp [env, primsNthFn] at h
      params_closed := fun n a h => by
        by_cases hn : n = propName0
        · subst hn; rw [ttGetFn_ttPutFn_eq] at h; cases h; exact ⟨rfl, rfl⟩
        · rw [ttGetFn_ttPutFn_ne _ (Ne.symm hn)] at h; cases h
      defs_ok := fun n a b h => by
        by_cases hn : n = propName0
        · subst hn; rw [ttGetFn_ttPutFn_eq] at h; cases h
        · rw [ttGetFn_ttPutFn_ne _ (Ne.symm hn)] at h; cases h }
  have hacyc : RankedAcyclic env.tt := fun n rk a b h => by
    by_cases hn : n = propName0
    · subst hn; rw [ttGetRankedFn_ttPutFn_eq] at h; cases h
    · rw [ttGetRankedFn_ttPutFn_ne _ (Ne.symm hn)] at h; cases h
  have hkt_base : WellFormedKnowns env .nil := fun _ _ h => by cases h
  have hkt_ext : WellFormedKnowns env kt_ext := wellFormedKnowns_put hkt_base ⟨rfl, hpoly_prop⟩
  have hholes : ∀ n q, ktGetFn kt_ext n = .known q →
      ktGetFn .nil n = .known q ∨ ∃ eh, ThmCheckLazy env .nil q eh := by
    intro n q hq
    by_cases hn : n = holeName0
    · subst hn
      have h1 : ktGetFn kt_ext holeName0 = .known polyStmt := (ktGet_iff.mp hgetH).symm
      rw [h1] at hq; cases hq
      exact Or.inr ⟨polyFill, hlazy_poly⟩
    · have hput : KtPut .nil holeName0 (.known polyStmt) kt_ext := ktPut_iff.mpr rfl
      have h1 := ktGet_iff.mp (ktGet_ktPut_ne (Ne.symm hn) hput (ktGet_iff.mpr (rfl : ktGetFn .nil n = .absent).symm))
      rw [← h1] at hq; cases hq
  exact ⟨rfl, hlazy_dep, hlazy_poly,
    thmCheckLazy_relative_sound henv hkt_ext hkt_base hacyc hholes hlazy_dep⟩

/-- Negative example 1: circular self-fill (`holeName0 := Pf.known holeName0`) violates the
anti-circularity guard `nsHasFn (pfDepsFn getDeps e).holes holeName0 = false` of `thy.fill-hole`. -/
example :
    let getDeps : Name → Deps := fun n =>
      if n = holeName0 then ⟨.nil, nsSingleFn holeName0⟩ else depsEmpty
    nsHasFn (pfDepsFn getDeps (.known holeName0)).holes holeName0 = true := by
  simp [pfDepsFn, nsHasFn_single]

/-- Negative example 2: a planted error outside a hole in a proof containing a valid hole
`holeName0 : p → p` (trying to prove `p → q` with `p ≠ q` by returning `holeName0 (hyp 0)`)
is REJECTED by `ThmCheckLazy`. -/
example :
    let tt := ttPutFn (ttPutFn .nil propName0 (.param .prop) .z) propName1 (.param .prop) (.s .z)
    let env : TermEnv := { ps := .nil, tt := tt }
    let p : Tm := .named propName0
    let q : Tm := .named propName1
    let kt := ktPutFn .nil holeName0 (.known (.imp p p))
    let badPf : Pf := .proofLam p (.proofApp (.known holeName0) (.hyp .z))
    ¬ ThmCheckLazy env kt (.imp p q) badPf := by
  intro tt env p q kt badPf hlazy
  have hne : propName1 ≠ propName0 := by decide
  obtain ⟨_, _, _, inferred, hpf, hconv⟩ := hlazy
  dsimp only [badPf] at hpf
  cases hpf with
  | proofLam _ hbody =>
    cases hbody with
    | proofApp hfn hwh _ _ =>
      cases hfn with
      | known hget =>
        have h1 : ktGetFn kt holeName0 = .known (.imp p p) :=
          (ktGet_iff.mp (ktGet_ktPut_eq (ktPut_iff.mpr rfl))).symm
        have h2 := (ktGet_iff.mp hget).symm
        rw [h1] at h2; cases h2
        cases hwh with
        | mk hwhnf hcls hhead =>
          cases hwhnf with
          | mk hpeel =>
            cases hpeel
            cases hcls
            cases hhead
            have hclosed : ClosedProtDefs tt := by
              intro n a b hg
              by_cases h1 : n = propName1
              · subst h1; rw [ttGetFn_ttPutFn_eq] at hg; cases hg
              · rw [ttGetFn_ttPutFn_ne _ (Ne.symm h1)] at hg
                by_cases h0 : n = propName0
                · subst h0; rw [ttGetFn_ttPutFn_eq] at hg; cases hg
                · rw [ttGetFn_ttPutFn_ne _ (Ne.symm h0)] at hg; cases hg
            have hdp : TmDeltaTT tt p p :=
              .named (ttGet_iff.mpr (by rw [ttGetFn_ttPutFn_ne _ hne, ttGetFn_ttPutFn_eq])) .param
            have hdq : TmDeltaTT tt q q :=
              .named (ttGet_iff.mpr (by rw [ttGetFn_ttPutFn_eq])) .param
            have hec := convLazy_econv hclosed hconv rfl rfl rfl (.imp hdp hdp) (.imp hdp hdq)
            have hn1 : IsENormal (ETm.imp (.named propName0) (.named propName0)) := by
              intro v hs
              rcases hs with hpb | heta
              · cases hpb with
                | bin h1 h2 => cases h1; cases h2; rfl
              · cases heta with
                | binL h1 => cases h1
                | binR h2 => cases h2
            have hn2 : IsENormal (ETm.imp (.named propName0) (.named propName1)) := by
              intro v hs
              rcases hs with hpb | heta
              · cases hpb with
                | bin h1 h2 => cases h1; cases h2; rfl
              · cases heta with
                | binL h1 => cases h1
                | binR h2 => cases h2
            have heq := eConv_normal_eq hec hn1 hn2
            cases heq

end Examples

end Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness

/-! ### Axiom audit on all headline theorems -/
#print axioms Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness.RelativeDerivationSound.discharge_all
#print axioms Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness.RelativeDerivationSound.discharge_acyclic_chain
#print axioms Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness.nsEq_binding
#print axioms Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness.pfDepsFn_contains_knowns
#print axioms Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness.acyclic_fill_step
#print axioms Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness.pfRefIdx_substKnown
#print axioms Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness.pfRefIdx_cut_poly
#print axioms Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness.thmCheckLazy_relative_sound
#print axioms Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness.thmCheckLazy_cut_exact
#print axioms Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness.megalodon_relative_derivation_sound

