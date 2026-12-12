module

public import Mettapedia.Languages.HOLLight.RuleModulePrimitives

/-!
# Refinement of finite symbol maps (`rc_symmap`) against AA-tree rules

A rule module can represent a finite map `Key -> Val` over an ordered key sort (`RC_REP_BYTES`,
ordered by `cmpStr` / `rc_bytes_cmp`) as a balanced binary search tree (AA-tree) with
constructors `nil` and `node lv k v l r` and rewrite rules for lookup (`sm.get`), rebalancing
(`sm.skew`, `sm.split`), and insertion/update (`sm.put`).

The generic component `rc_symmap` represents such a sort (`(rep SORT symmap NIL NODE)`) as an
open-addressed hash table updated in place with linear version checks, keyed by interned byte
strings (where `cmpStr a b = .eq ↔ a = b` and interning makes equality coincide with pointer
identity).  Its read-back (`rc_symmap_readback`) sorts the stored entries strictly ascending by
`rc_bytes_cmp` and constructs a balanced BST (`toAATree`).

Because AA-tree shape depends on insertion order whereas a hash table records only the finite
map, refinement holds modulo map extensionality (equivalently, identical strictly-sorted
in-order traversals of BSTs):

* `StrictOrd`: strict total order laws on `Ord`, instantiated for `nativeCmp` (`List UInt8`) and
  `cmpStr` (`Str`).
* `AATree`, `aaGet`, `aaSkew`, `aaSplit`, `aaPut`: direct transcription of the module's AA-tree
  rules, one equation per rule.
* `BST`: the binary search tree ordering invariant, preserved by `aaSkew`, `aaSplit`, and `aaPut`,
  together with exact map lookup semantics (`aaPut_get`).
* `inorder`: in-order traversal of a BST is strictly sorted (`inorder_strictlySorted`), determines
  all lookups (`aaGet_eq_lookup_inorder`), and uniquely identifies a finite map
  (`bst_equiv_of_inorder_eq`, backing `rc_symmap_tree_equiv` in `-DRC_CHECK_NATIVE`).
* `NSymMap` and `toAATree`: the native finite-map model (unique-key association list) and its
  sorted balanced BST read-back, proving:
  - `symmapEmpty_refines`
  - `symmapGet_refines`
  - `symmapPut_refines`
  - `symmapPut_equiv_inorder`
* Concrete `Str` / `cmpStr` corollaries (`strSymMapEmpty_refines`, `strSymMapGet_refines`,
  `strSymMapPut_refines`, `strSymMapPut_equiv_inorder`), plus positive and negative examples.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.HOLLight.RuleModuleSymMap

open Mettapedia.Languages.HOLLight.RuleModulePrimitives

universe u v

/-! ## Strict total orders over `Ord` -/

/-- A comparison function `cmp : K → K → Ord` forming a strict total order. -/
structure StrictOrd (K : Type u) (cmp : K → K → Ord) : Prop where
  eq_iff : ∀ a b, cmp a b = .eq ↔ a = b
  lt_trans : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt
  gt_iff : ∀ a b, cmp a b = .gt ↔ cmp b a = .lt

namespace StrictOrd

variable {K : Type u} {cmp : K → K → Ord}

theorem refl (h : StrictOrd K cmp) (a : K) : cmp a a = .eq :=
  (h.eq_iff a a).2 rfl

theorem lt_irrefl (h : StrictOrd K cmp) {a : K} : cmp a a ≠ .lt := by
  rw [h.refl a]; exact nofun

theorem lt_asymm (h : StrictOrd K cmp) {a b : K} (hab : cmp a b = .lt) : cmp b a ≠ .lt :=
  fun hba => h.lt_irrefl (h.lt_trans a b a hab hba)

theorem ne_of_lt (h : StrictOrd K cmp) {a b : K} (hab : cmp a b = .lt) : a ≠ b :=
  fun heq => h.lt_irrefl (heq ▸ hab)

theorem ne_of_gt (h : StrictOrd K cmp) {a b : K} (hab : cmp a b = .gt) : a ≠ b :=
  fun heq => h.lt_irrefl (heq ▸ (h.gt_iff a b).1 hab)

theorem lt_of_gt (h : StrictOrd K cmp) {a b : K} (hab : cmp a b = .gt) : cmp b a = .lt :=
  (h.gt_iff a b).1 hab

theorem gt_of_lt (h : StrictOrd K cmp) {a b : K} (hab : cmp a b = .lt) : cmp b a = .gt :=
  (h.gt_iff b a).2 hab

theorem trichotomy (h : StrictOrd K cmp) (a b : K) :
    cmp a b = .lt ∨ a = b ∨ cmp b a = .lt := by
  cases hc : cmp a b with
  | lt => exact Or.inl rfl
  | eq => exact Or.inr (Or.inl ((h.eq_iff a b).1 hc))
  | gt => exact Or.inr (Or.inr ((h.gt_iff a b).1 hc))

end StrictOrd

/-! ### `nativeCmp` (`List UInt8`) and `cmpStr` (`Str`) are `StrictOrd` -/

private theorem compare_nat_lt_iff (a b : Nat) : compare a b = .lt ↔ a < b := by
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · simp [h1]
  · by_cases h2 : a = b <;> simp [h1, h2]

private theorem compare_nat_eq_iff (a b : Nat) : compare a b = .eq ↔ a = b := by
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · have hne : a ≠ b := by omega
    simp [h1, hne]
  · by_cases h2 : a = b <;> simp [h1, h2]

private theorem compare_nat_gt_iff (a b : Nat) : compare a b = .gt ↔ b < a := by
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · have h2 : ¬ b < a := by omega
    simp [h1, h2]
  · by_cases h2 : a = b
    · subst h2; simp [h1]
    · have h3 : b < a := by omega
      simp [h1, h2, h3]

theorem nativeCmp_lt_trans : ∀ a b c : List UInt8,
    nativeCmp a b = .lt → nativeCmp b c = .lt → nativeCmp a c = .lt
  | [], [], _, h1, _ => by simp [nativeCmp] at h1
  | [], _ :: _, [], _, h2 => by simp [nativeCmp] at h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [nativeCmp] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [nativeCmp] at h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [nativeCmp] at h1 h2 ⊢
    cases hab : compare a.toNat b.toNat <;> rw [hab] at h1
    · have hab_lt : a.toNat < b.toNat := (compare_nat_lt_iff _ _).1 hab
      cases hbc : compare b.toNat c.toNat <;> rw [hbc] at h2
      · have hbc_lt : b.toNat < c.toNat := (compare_nat_lt_iff _ _).1 hbc
        rw [(compare_nat_lt_iff _ _).2 (Nat.lt_trans hab_lt hbc_lt)]
      · have hbc_eq : b.toNat = c.toNat := (compare_nat_eq_iff _ _).1 hbc
        rw [(compare_nat_lt_iff _ _).2 (hbc_eq ▸ hab_lt)]
      · cases h2
    · have hab_eq : a.toNat = b.toNat := (compare_nat_eq_iff _ _).1 hab
      cases hbc : compare b.toNat c.toNat <;> rw [hbc] at h2
      · have hbc_lt : b.toNat < c.toNat := (compare_nat_lt_iff _ _).1 hbc
        rw [(compare_nat_lt_iff _ _).2 (hab_eq ▸ hbc_lt)]
      · have hbc_eq : b.toNat = c.toNat := (compare_nat_eq_iff _ _).1 hbc
        rw [(compare_nat_eq_iff _ _).2 (hab_eq.trans hbc_eq)]
        exact nativeCmp_lt_trans as bs cs h1 h2
      · cases h2
    · cases h1

theorem nativeCmp_gt_iff : ∀ a b : List UInt8,
    nativeCmp a b = .gt ↔ nativeCmp b a = .lt
  | [], [] => by simp [nativeCmp]
  | [], _ :: _ => by simp [nativeCmp]
  | _ :: _, [] => by simp [nativeCmp]
  | a :: as, b :: bs => by
    simp only [nativeCmp]
    cases hab : compare a.toNat b.toNat
    · have hlt : a.toNat < b.toNat := (compare_nat_lt_iff _ _).1 hab
      rw [(compare_nat_gt_iff _ _).2 hlt]
      simp
    · have heq : a.toNat = b.toNat := (compare_nat_eq_iff _ _).1 hab
      rw [(compare_nat_eq_iff _ _).2 heq.symm]
      exact nativeCmp_gt_iff as bs
    · have hgt : b.toNat < a.toNat := (compare_nat_gt_iff _ _).1 hab
      rw [(compare_nat_lt_iff _ _).2 hgt]
      simp

/-- `nativeCmp` (unsigned lexicographic byte order, `rc_bytes_cmp`) is a strict total order. -/
theorem strictOrd_nativeCmp : StrictOrd (List UInt8) nativeCmp where
  eq_iff := nativeCmp_eq_eq_iff
  lt_trans := nativeCmp_lt_trans
  gt_iff := nativeCmp_gt_iff

/-- `cmpStr` (the rule module's nibble-by-nibble byte-string order) is a strict total order. -/
theorem strictOrd_cmpStr : StrictOrd Str cmpStr where
  eq_iff := cmpStr_eq_eq_iff
  lt_trans a b c h1 h2 := by
    rw [cmpStr_refines] at h1 h2 ⊢
    exact nativeCmp_lt_trans _ _ _ h1 h2
  gt_iff a b := by
    rw [cmpStr_refines, cmpStr_refines]
    exact nativeCmp_gt_iff _ _

/-! ## AA-tree syntax and rules -/

/-- AA-tree (`SymMap`: `sm.nil` and `sm.node lv k v l r`). -/
inductive AATree (K : Type u) (V : Type v) : Type (max u v)
  | nil : AATree K V
  | node (lv : Nat) (k : K) (v : V) (l r : AATree K V) : AATree K V
  deriving DecidableEq, Repr

/-- `sm.get`: lookup in an AA-tree (rules `sm-get-nil`, `sm-get-node`, `sm-get-1-{lt,eq,gt}`). -/
def aaGet {K : Type u} {V : Type v} (cmp : K → K → Ord) : AATree K V → K → Option V
  | .nil, _ => none
  | .node _ nk nv l r, k =>
    match cmp k nk with
    | .lt => aaGet cmp l k
    | .eq => some nv
    | .gt => aaGet cmp r k

/-- `sm.skew`: right rotation when left child has equal level (`sm-skew-*`). -/
def aaSkew {K : Type u} {V : Type v} : AATree K V → AATree K V
  | .nil => .nil
  | .node lv k v .nil r => .node lv k v .nil r
  | .node lv k v (.node lvL lk lval a b) r =>
    if lv == lvL then .node lvL lk lval a (.node lv k v b r)
    else .node lv k v (.node lvL lk lval a b) r

/-- `sm.split`: left rotation and level bump on two consecutive right links (`sm-split-*`). -/
def aaSplit {K : Type u} {V : Type v} : AATree K V → AATree K V
  | .nil => .nil
  | .node lv k v a .nil => .node lv k v a .nil
  | .node lv k v a (.node lvR rk rv b .nil) => .node lv k v a (.node lvR rk rv b .nil)
  | .node lv k v a (.node lvR rk rv b (.node lvRR rrk rrv c d)) =>
    if lv == lvRR then .node (lvR + 1) rk rv (.node lv k v a b) (.node lvRR rrk rrv c d)
    else .node lv k v a (.node lvR rk rv b (.node lvRR rrk rrv c d))

/-- `sm.put`: insert or replace `(k, v)` with AA rebalancing (`sm-put-*`). -/
def aaPut {K : Type u} {V : Type v} (cmp : K → K → Ord) : AATree K V → K → V → AATree K V
  | .nil, k, v => .node 1 k v .nil .nil
  | .node lv nk nv l r, k, v =>
    match cmp k nk with
    | .lt => aaSplit (aaSkew (.node lv nk nv (aaPut cmp l k v) r))
    | .eq => .node lv nk v l r
    | .gt => aaSplit (aaSkew (.node lv nk nv l (aaPut cmp r k v)))

/-! ## BST invariant and lookup semantics -/

section BSTTheory

variable {K : Type u} {V : Type v} {cmp : K → K → Ord}

/-- Every key in an AA-tree satisfies `P`. -/
def AllKeys (P : K → Prop) : AATree K V → Prop
  | .nil => True
  | .node _ k _ l r => P k ∧ AllKeys P l ∧ AllKeys P r

/-- Strict binary search tree ordering with respect to `cmp`. -/
def BST (cmp : K → K → Ord) : AATree K V → Prop
  | .nil => True
  | .node _ k _ l r =>
    AllKeys (fun x => cmp x k = .lt) l ∧
    AllKeys (fun x => cmp k x = .lt) r ∧
    BST cmp l ∧ BST cmp r

theorem AllKeys.imp {P Q : K → Prop} (h : ∀ x, P x → Q x) :
    ∀ {t : AATree K V}, AllKeys P t → AllKeys Q t
  | .nil, _ => trivial
  | .node _ _ _ _ _, ⟨hk, hl, hr⟩ => ⟨h _ hk, hl.imp h, hr.imp h⟩

theorem aaGet_eq_none_of_allKeys (hord : StrictOrd K cmp) {P : K → Prop} {t : AATree K V} {q : K}
    (hall : AllKeys P t) (hnot : ¬ P q) : aaGet cmp t q = none := by
  induction t with
  | nil => rfl
  | node lv nk nv l r ihl ihr =>
    rcases hall with ⟨hnk, hl, hr⟩
    simp only [aaGet]
    cases hc : cmp q nk with
    | lt => exact ihl hl
    | eq => exact absurd ((hord.eq_iff q nk).1 hc ▸ hnk) hnot
    | gt => exact ihr hr

theorem aaGet_eq_none_of_lt_all (hord : StrictOrd K cmp) {t : AATree K V} {k q : K}
    (hall : AllKeys (fun x => cmp x k = .lt) t) (hq : cmp q k ≠ .lt) :
    aaGet cmp t q = none :=
  aaGet_eq_none_of_allKeys hord hall hq

theorem aaGet_eq_none_of_gt_all (hord : StrictOrd K cmp) {t : AATree K V} {k q : K}
    (hall : AllKeys (fun x => cmp k x = .lt) t) (hq : cmp k q ≠ .lt) :
    aaGet cmp t q = none :=
  aaGet_eq_none_of_allKeys hord hall hq

theorem aaSkew_allKeys {P : K → Prop} {t : AATree K V} (h : AllKeys P t) :
    AllKeys P (aaSkew t) := by
  cases t with
  | nil => trivial
  | node lv k v l r =>
    cases l with
    | nil => exact h
    | node lvL lk lval a b =>
      simp only [aaSkew]
      split
      · rcases h with ⟨hk, ⟨hlk, ha, hb⟩, hr⟩
        exact ⟨hlk, ha, hk, hb, hr⟩
      · exact h

theorem aaSplit_allKeys {P : K → Prop} {t : AATree K V} (h : AllKeys P t) :
    AllKeys P (aaSplit t) := by
  cases t with
  | nil => trivial
  | node lv k v a r =>
    cases r with
    | nil => exact h
    | node lvR rk rv b rr =>
      cases rr with
      | nil => exact h
      | node lvRR rrk rrv c d =>
        simp only [aaSplit]
        split
        · rcases h with ⟨hk, ha, hrk, hb, hrrk, hc, hd⟩
          exact ⟨hrk, ⟨hk, ha, hb⟩, hrrk, hc, hd⟩
        · exact h

theorem aaSkew_bst (hord : StrictOrd K cmp) {t : AATree K V} (h : BST cmp t) :
    BST cmp (aaSkew t) := by
  cases t with
  | nil => trivial
  | node lv k v l r =>
    cases l with
    | nil => exact h
    | node lvL lk lval a b =>
      simp only [aaSkew]
      split
      · rcases h with ⟨⟨hlk_lt_k, ha_lt_k, hb_lt_k⟩, hr_gt_k, ⟨ha_lt_lk, hb_gt_lk, hba, hbb⟩, hbr⟩
        refine ⟨ha_lt_lk, ⟨hlk_lt_k, hb_gt_lk, hr_gt_k.imp (fun x hx => hord.lt_trans lk k x hlk_lt_k hx)⟩, hba, ?_⟩
        exact ⟨hb_lt_k, hr_gt_k, hbb, hbr⟩
      · exact h

theorem aaSplit_bst (hord : StrictOrd K cmp) {t : AATree K V} (h : BST cmp t) :
    BST cmp (aaSplit t) := by
  cases t with
  | nil => trivial
  | node lv k v a r =>
    cases r with
    | nil => exact h
    | node lvR rk rv b rr =>
      cases rr with
      | nil => exact h
      | node lvRR rrk rrv c d =>
        simp only [aaSplit]
        split
        · rcases h with ⟨ha_lt_k, ⟨hk_lt_rk, hb_gt_k, hrr_gt_k⟩, hba, ⟨hb_lt_rk, hrr_gt_rk, hbb, hbrr⟩⟩
          refine ⟨⟨hk_lt_rk, ha_lt_k.imp (fun x hx => hord.lt_trans x k rk hx hk_lt_rk), hb_lt_rk⟩, hrr_gt_rk, ?_, hbrr⟩
          exact ⟨ha_lt_k, hb_gt_k, hba, hbb⟩
        · exact h

theorem aaSkew_get (hord : StrictOrd K cmp) {t : AATree K V} (h : BST cmp t) (q : K) :
    aaGet cmp (aaSkew t) q = aaGet cmp t q := by
  cases t with
  | nil => rfl
  | node lv k v l r =>
    cases l with
    | nil => rfl
    | node lvL lk lval a b =>
      simp only [aaSkew]
      split
      · rcases h with ⟨⟨hlk_lt_k, ha_lt_k, hb_lt_k⟩, hr_gt_k, ⟨ha_lt_lk, hb_gt_lk, hba, hbb⟩, hbr⟩
        simp only [aaGet]
        cases hq_lk : cmp q lk with
        | lt =>
          have hq_k : cmp q k = .lt := hord.lt_trans q lk k hq_lk hlk_lt_k
          simp [hq_k]
        | eq =>
          have hq_eq : q = lk := (hord.eq_iff q lk).1 hq_lk
          subst hq_eq
          simp [hlk_lt_k]
        | gt =>
          cases hq_k : cmp q k with
          | lt => simp
          | eq => simp
          | gt => simp
      · rfl

theorem aaSplit_get (hord : StrictOrd K cmp) {t : AATree K V} (h : BST cmp t) (q : K) :
    aaGet cmp (aaSplit t) q = aaGet cmp t q := by
  cases t with
  | nil => rfl
  | node lv k v a r =>
    cases r with
    | nil => rfl
    | node lvR rk rv b rr =>
      cases rr with
      | nil => rfl
      | node lvRR rrk rrv c d =>
        simp only [aaSplit]
        split
        · rcases h with ⟨ha_lt_k, ⟨hk_lt_rk, hb_gt_k, hrr_gt_k⟩, hba, ⟨hb_lt_rk, hrr_gt_rk, hbb, hbrr⟩⟩
          simp only [aaGet]
          cases hq_rk : cmp q rk with
          | lt =>
            cases hq_k : cmp q k with
            | lt => simp
            | eq => simp
            | gt => simp
          | eq =>
            have hq_eq : q = rk := (hord.eq_iff q rk).1 hq_rk
            subst hq_eq
            have hq_gt_k : cmp q k = .gt := hord.gt_of_lt hk_lt_rk
            simp [hq_gt_k]
          | gt =>
            have hrk_q : cmp rk q = .lt := hord.lt_of_gt hq_rk
            have hq_gt_k : cmp q k = .gt := hord.gt_of_lt (hord.lt_trans k rk q hk_lt_rk hrk_q)
            simp [hq_gt_k]
        · rfl

theorem aaPut_allKeys {P : K → Prop} {t : AATree K V} {k : K} {v : V}
    (ht : AllKeys P t) (hk : P k) : AllKeys P (aaPut cmp t k v) := by
  induction t with
  | nil => exact ⟨hk, trivial, trivial⟩
  | node lv nk nv l r ihl ihr =>
    rcases ht with ⟨hnk, hl, hr⟩
    simp only [aaPut]
    cases hc : cmp k nk with
    | lt => exact aaSplit_allKeys (aaSkew_allKeys ⟨hnk, ihl hl, hr⟩)
    | eq => exact ⟨hnk, hl, hr⟩
    | gt => exact aaSplit_allKeys (aaSkew_allKeys ⟨hnk, hl, ihr hr⟩)

/-- `aaPut` preserves the strict BST invariant. -/
theorem aaPut_bst (hord : StrictOrd K cmp) {t : AATree K V} (ht : BST cmp t) (k : K) (v : V) :
    BST cmp (aaPut cmp t k v) := by
  induction t with
  | nil => exact ⟨trivial, trivial, trivial, trivial⟩
  | node lv nk nv l r ihl ihr =>
    rcases ht with ⟨hl_lt, hr_gt, hbl, hbr⟩
    simp only [aaPut]
    cases hc : cmp k nk with
    | lt =>
      exact aaSplit_bst hord (aaSkew_bst hord ⟨aaPut_allKeys hl_lt hc, hr_gt, ihl hbl, hbr⟩)
    | eq =>
      exact ⟨hl_lt, hr_gt, hbl, hbr⟩
    | gt =>
      exact aaSplit_bst hord (aaSkew_bst hord ⟨hl_lt, aaPut_allKeys hr_gt (hord.lt_of_gt hc), hbl, ihr hbr⟩)

/-- Exact finite-map semantics of `aaPut` + `aaGet` on any BST. -/
theorem aaPut_get (hord : StrictOrd K cmp) [DecidableEq K]
    {t : AATree K V} (ht : BST cmp t) (k : K) (v : V) (q : K) :
    aaGet cmp (aaPut cmp t k v) q = if q = k then some v else aaGet cmp t q := by
  induction t with
  | nil =>
    simp only [aaPut, aaGet]
    cases hqk : cmp q k with
    | lt => simp [hord.ne_of_lt hqk]
    | eq => simp [(hord.eq_iff q k).1 hqk]
    | gt => simp [hord.ne_of_gt hqk]
  | node lv nk nv l r ihl ihr =>
    rcases ht with ⟨hl_lt, hr_gt, hbl, hbr⟩
    simp only [aaPut]
    cases hkn : cmp k nk with
    | lt =>
      have hbst' : BST cmp (.node lv nk nv (aaPut cmp l k v) r) :=
        ⟨aaPut_allKeys hl_lt hkn, hr_gt, aaPut_bst hord hbl k v, hbr⟩
      rw [aaSplit_get hord (aaSkew_bst hord hbst'), aaSkew_get hord hbst']
      simp only [aaGet]
      cases hqn : cmp q nk with
      | lt => exact ihl hbl
      | eq =>
        have hne : q ≠ k := fun h => by
          rw [h] at hqn; rw [hkn] at hqn; cases hqn
        simp [hne]
      | gt =>
        have hne : q ≠ k := fun h => by
          rw [h] at hqn; rw [hkn] at hqn; cases hqn
        simp [hne]
    | eq =>
      have hk_eq : k = nk := (hord.eq_iff k nk).1 hkn
      subst hk_eq
      simp only [aaGet]
      cases hqk : cmp q k with
      | lt => simp [hord.ne_of_lt hqk]
      | eq => simp [(hord.eq_iff q k).1 hqk]
      | gt => simp [hord.ne_of_gt hqk]
    | gt =>
      have hbst' : BST cmp (.node lv nk nv l (aaPut cmp r k v)) :=
        ⟨hl_lt, aaPut_allKeys hr_gt (hord.lt_of_gt hkn), hbl, aaPut_bst hord hbr k v⟩
      rw [aaSplit_get hord (aaSkew_bst hord hbst'), aaSkew_get hord hbst']
      simp only [aaGet]
      cases hqn : cmp q nk with
      | lt =>
        have hne : q ≠ k := fun h => by
          rw [h] at hqn; rw [hkn] at hqn; cases hqn
        simp [hne]
      | eq =>
        have hne : q ≠ k := fun h => by
          rw [h] at hqn; rw [hkn] at hqn; cases hqn
        simp [hne]
      | gt => exact ihr hbr

/-! ## In-order traversal and extensionality of BSTs -/

/-- In-order traversal of an AA-tree as a list of `(key, value)` pairs. -/
def inorder : AATree K V → List (K × V)
  | .nil => []
  | .node _ k v l r => inorder l ++ (k, v) :: inorder r

/-- Strictly ascending list of `(key, value)` pairs with respect to `cmp`. -/
def StrictlySorted (cmp : K → K → Ord) : List (K × V) → Prop
  | [] => True
  | (k, _) :: xs => (∀ p ∈ xs, cmp k p.1 = .lt) ∧ StrictlySorted cmp xs

theorem mem_inorder_allKeys {P : K → Prop} {t : AATree K V} (h : AllKeys P t) :
    ∀ p ∈ inorder t, P p.1 := by
  induction t with
  | nil => intro p hp; cases hp
  | node lv k v l r ihl ihr =>
    rcases h with ⟨hk, hl, hr⟩
    intro p hp
    simp only [inorder, List.mem_append, List.mem_cons] at hp
    rcases hp with hp | rfl | hp
    · exact ihl hl p hp
    · exact hk
    · exact ihr hr p hp

theorem strictlySorted_append {xs ys : List (K × V)}
    (hx : StrictlySorted cmp xs) (hy : StrictlySorted cmp ys)
    (hxy : ∀ p ∈ xs, ∀ q ∈ ys, cmp p.1 q.1 = .lt) :
    StrictlySorted cmp (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
    rcases a with ⟨k, v⟩
    rcases hx with ⟨hk, hxs⟩
    simp only [List.cons_append]
    refine ⟨?_, ih hxs (fun p hp q hq => hxy p (List.mem_cons_of_mem _ hp) q hq)⟩
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with hq | hq
    · exact hk q hq
    · exact hxy (k, v) (List.mem_cons_self ..) q hq

/-- The in-order traversal of any BST is strictly ascending. -/
theorem inorder_strictlySorted (hord : StrictOrd K cmp) {t : AATree K V} (h : BST cmp t) :
    StrictlySorted cmp (inorder t) := by
  induction t with
  | nil => trivial
  | node lv k v l r ihl ihr =>
    rcases h with ⟨hl_lt, hr_gt, hbl, hbr⟩
    simp only [inorder]
    refine strictlySorted_append (ihl hbl) ⟨mem_inorder_allKeys hr_gt, ihr hbr⟩ ?_
    intro p hp q hq
    have hpk : cmp p.1 k = .lt := mem_inorder_allKeys hl_lt p hp
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hpk
    · exact hord.lt_trans p.1 k q.1 hpk (mem_inorder_allKeys hr_gt q hq)

/-- Association-list lookup by key equality. -/
def assocGet [DecidableEq K] : List (K × V) → K → Option V
  | [], _ => none
  | (k, v) :: xs, q => if q = k then some v else assocGet xs q

theorem assocGet_eq_none_of_not_mem [DecidableEq K] {xs : List (K × V)} {q : K}
    (h : ∀ p ∈ xs, p.1 ≠ q) : assocGet xs q = none := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨k, v⟩
    have hne : q ≠ k := Ne.symm (h (k, v) (List.mem_cons_self ..))
    simp [assocGet, hne, ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]

theorem assocGet_append [DecidableEq K] (xs ys : List (K × V)) (q : K) :
    assocGet (xs ++ ys) q = (assocGet xs q).or (assocGet ys q) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨k, v⟩
    simp only [List.cons_append, assocGet]
    split
    · rfl
    · exact ih

/-- Lookup in a BST equals association-list lookup in its in-order traversal. -/
theorem aaGet_eq_assocGet_inorder (hord : StrictOrd K cmp) [DecidableEq K]
    {t : AATree K V} (ht : BST cmp t) (q : K) :
    aaGet cmp t q = assocGet (inorder t) q := by
  induction t with
  | nil => rfl
  | node lv k v l r ihl ihr =>
    rcases ht with ⟨hl_lt, hr_gt, hbl, hbr⟩
    simp only [aaGet, inorder, assocGet_append, assocGet]
    cases hqk : cmp q k with
    | lt =>
      rw [ihl hbl]
      have hnotr : ∀ p ∈ inorder r, p.1 ≠ q := fun p hp heq => by
        have hkp := mem_inorder_allKeys hr_gt p hp
        rw [heq] at hkp
        exact hord.lt_asymm hqk hkp
      have hne : q ≠ k := hord.ne_of_lt hqk
      rw [ite_eq_right hne, assocGet_eq_none_of_not_mem hnotr]
      cases assocGet (inorder l) q <;> rfl
    | eq =>
      have hqe : q = k := (hord.eq_iff q k).1 hqk
      subst hqe
      have hnotl : ∀ p ∈ inorder l, p.1 ≠ q := fun p hp heq => by
        have hpk := mem_inorder_allKeys hl_lt p hp
        rw [heq] at hpk
        exact hord.lt_irrefl hpk
      rw [assocGet_eq_none_of_not_mem hnotl, ite_eq_left rfl]
      rfl
    | gt =>
      have hkq : cmp k q = .lt := hord.lt_of_gt hqk
      have hne : q ≠ k := hord.ne_of_gt hqk
      have hnotl : ∀ p ∈ inorder l, p.1 ≠ q := fun p hp heq => by
        have hpk := mem_inorder_allKeys hl_lt p hp
        rw [heq] at hpk
        exact hord.lt_asymm hpk hkq
      rw [assocGet_eq_none_of_not_mem hnotl, ite_eq_right hne, ihr hbr]
      rfl

/-- Two strictly sorted association lists with the same lookup function are equal. -/
theorem strictlySorted_ext (hord : StrictOrd K cmp) [DecidableEq K] :
    ∀ {xs ys : List (K × V)}, StrictlySorted cmp xs → StrictlySorted cmp ys →
      (∀ q, assocGet xs q = assocGet ys q) → xs = ys
  | [], [], _, _, _ => rfl
  | [], (k, v) :: _, _, _, heq => by
    have h := heq k
    simp [assocGet] at h
  | (k, v) :: _, [], _, _, heq => by
    have h := heq k
    simp [assocGet] at h
  | (k1, v1) :: xs, (k2, v2) :: ys, ⟨hk1, hxs⟩, ⟨hk2, hys⟩, heq => by
    rcases hord.trichotomy k1 k2 with hlt | rfl | hgt
    · have h := heq k1
      simp only [assocGet, ite_true, ite_eq_right (hord.ne_of_lt hlt)] at h
      have hnot : ∀ p ∈ ys, p.1 ≠ k1 := fun p hp he => by
        have h2p := hk2 p hp
        rw [he] at h2p
        exact hord.lt_asymm hlt h2p
      rw [assocGet_eq_none_of_not_mem hnot] at h
      cases h
    · have hv : v1 = v2 := by
        have h := heq k1
        simp [assocGet] at h
        exact h
      subst hv
      congr 1
      apply strictlySorted_ext hord hxs hys
      intro q
      by_cases hqk : q = k1
      · subst hqk
        have hn1 : ∀ p ∈ xs, p.1 ≠ q := fun p hp he => hord.lt_irrefl (he ▸ hk1 p hp)
        have hn2 : ∀ p ∈ ys, p.1 ≠ q := fun p hp he => hord.lt_irrefl (he ▸ hk2 p hp)
        rw [assocGet_eq_none_of_not_mem hn1, assocGet_eq_none_of_not_mem hn2]
      · have h := heq q
        simp only [assocGet, ite_eq_right hqk] at h
        exact h
    · have h := heq k2
      simp only [assocGet, ite_true, ite_eq_right (hord.ne_of_lt hgt)] at h
      have hnot : ∀ p ∈ xs, p.1 ≠ k2 := fun p hp he => by
        have h1p := hk1 p hp
        rw [he] at h1p
        exact hord.lt_asymm hgt h1p
      rw [assocGet_eq_none_of_not_mem hnot] at h
      cases h

/-- **Soundness and completeness of `rc_symmap_tree_equiv`**: two BSTs agree on every `aaGet`
query if and only if their in-order traversals are equal. -/
theorem bst_equiv_iff_inorder_eq (hord : StrictOrd K cmp) [DecidableEq K]
    {t₁ t₂ : AATree K V} (h₁ : BST cmp t₁) (h₂ : BST cmp t₂) :
    (∀ q, aaGet cmp t₁ q = aaGet cmp t₂ q) ↔ inorder t₁ = inorder t₂ := by
  constructor
  · intro heq
    apply strictlySorted_ext hord (inorder_strictlySorted hord h₁) (inorder_strictlySorted hord h₂)
    intro q
    rw [← aaGet_eq_assocGet_inorder hord h₁, ← aaGet_eq_assocGet_inorder hord h₂]
    exact heq q
  · intro hin q
    rw [aaGet_eq_assocGet_inorder hord h₁, aaGet_eq_assocGet_inorder hord h₂, hin]

end BSTTheory

/-! ## Native hash-map model (`NSymMap`) and balanced BST read-back (`toAATree`) -/

/-- Model of a native `rc_symmap` hash table: a list of `(key, value)` entries whose keys are
strictly sorted (equivalently, the canonical sorted entry sequence returned by
`sm_sorted_entries` in `rc_symmap.c`).  In C, the open-addressed table maintains unique keys
and `sm_sorted_entries` sorts them by `rc_bytes_cmp` on read-back; lookup by key equality
agrees with searching the sorted list. -/
structure NSymMap (K : Type u) (V : Type v) (cmp : K → K → Ord) : Type (max u v) where
  entries : List (K × V)
  sorted : StrictlySorted cmp entries

namespace NSymMap

variable {K : Type u} {V : Type v} {cmp : K → K → Ord}

/-- Empty native map (`rc_symmap_empty`). -/
def empty : NSymMap K V cmp := ⟨[], trivial⟩

/-- Lookup in the native map (`rc_symmap_lookup`). -/
def get [DecidableEq K] (m : NSymMap K V cmp) (q : K) : Option V :=
  assocGet m.entries q

/-- Insert or replace `(k, v)` keeping entries strictly sorted. -/
def insertSorted (cmp : K → K → Ord) (k : K) (v : V) : List (K × V) → List (K × V)
  | [] => [(k, v)]
  | (k', v') :: xs =>
    match cmp k k' with
    | .lt => (k, v) :: (k', v') :: xs
    | .eq => (k', v) :: xs
    | .gt => (k', v') :: insertSorted cmp k v xs

theorem mem_insertSorted (hord : StrictOrd K cmp) (k : K) (v : V) :
    ∀ {xs : List (K × V)} {p : K × V}, p ∈ insertSorted cmp k v xs →
      p.1 = k ∨ ∃ q ∈ xs, p.1 = q.1
  | [], p, hp => by
    simp [insertSorted] at hp
    exact Or.inl (congrArg Prod.fst hp)
  | (k', v') :: xs, p, hp => by
    simp only [insertSorted] at hp
    cases hc : cmp k k' with
    | lt =>
      rw [hc] at hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hp
      · exact Or.inl rfl
      · exact Or.inr ⟨(k', v'), List.mem_cons_self .., rfl⟩
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
    | eq =>
      rw [hc] at hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact Or.inr ⟨(k', v'), List.mem_cons_self .., rfl⟩
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
    | gt =>
      rw [hc] at hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact Or.inr ⟨(k', v'), List.mem_cons_self .., rfl⟩
      · rcases mem_insertSorted hord k v hp with heq | ⟨q, hq, heq⟩
        · exact Or.inl heq
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, heq⟩

theorem strictlySorted_insertSorted (hord : StrictOrd K cmp) (k : K) (v : V) :
    ∀ {xs : List (K × V)}, StrictlySorted cmp xs → StrictlySorted cmp (insertSorted cmp k v xs)
  | [], _ => ⟨(fun _ hp => by cases hp), trivial⟩
  | (k', v') :: xs, ⟨hk', hxs⟩ => by
    simp only [insertSorted]
    cases hc : cmp k k' with
    | lt =>
      refine ⟨?_, hk', hxs⟩
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hc
      · exact hord.lt_trans k k' p.1 hc (hk' p hp)
    | eq =>
      exact ⟨hk', hxs⟩
    | gt =>
      refine ⟨?_, strictlySorted_insertSorted hord k v hxs⟩
      intro p hp
      rcases mem_insertSorted hord k v hp with heq | ⟨q, hq, heq⟩
      · rw [heq]; exact hord.lt_of_gt hc
      · rw [heq]; exact hk' q hq

/-- Insert or update in the native map (`rc_symmap_put`). -/
def put (hord : StrictOrd K cmp) (m : NSymMap K V cmp) (k : K) (v : V) : NSymMap K V cmp :=
  ⟨insertSorted cmp k v m.entries, strictlySorted_insertSorted hord k v m.sorted⟩

theorem assocGet_insertSorted (hord : StrictOrd K cmp) [DecidableEq K] (k : K) (v : V) (q : K) :
    ∀ {xs : List (K × V)}, StrictlySorted cmp xs →
      assocGet (insertSorted cmp k v xs) q = if q = k then some v else assocGet xs q
  | [], _ => by simp [insertSorted, assocGet]
  | (k', v') :: xs, ⟨hk', hxs⟩ => by
    simp only [insertSorted]
    cases hc : cmp k k' with
    | lt =>
      simp only [assocGet]
    | eq =>
      have heq : k = k' := (hord.eq_iff k k').1 hc
      subst heq
      simp only [assocGet]
      split <;> rfl
    | gt =>
      simp only [assocGet]
      by_cases hq : q = k'
      · subst hq
        have hne : q ≠ k := Ne.symm (hord.ne_of_gt hc)
        simp [hne]
      · simp [hq, assocGet_insertSorted hord k v q hxs]

theorem get_empty [DecidableEq K] (q : K) : (empty : NSymMap K V cmp).get q = none := rfl

theorem get_put (hord : StrictOrd K cmp) [DecidableEq K] (m : NSymMap K V cmp) (k : K) (v : V) (q : K) :
    (m.put hord k v).get q = if q = k then some v else m.get q :=
  assocGet_insertSorted hord k v q m.sorted

/-! ### Balanced midpoint-split BST read-back (`sm_build_tree` in `rc_symmap.c`) -/

/-- Height of a balanced midpoint-split tree of `n` elements (`sm_balanced_height`). -/
def balancedHeight : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let mid := (n + 1) / 2
    1 + max (balancedHeight mid) (balancedHeight (n - mid))
termination_by n => n

/-- Build a balanced AA-tree from a sorted list by splitting at `xs.length / 2`
(`sm_build_tree` in `rc_symmap.c`). -/
def buildBalanced (xs : List (K × V)) : AATree K V :=
  if xs.length = 0 then
    .nil
  else
    let mid := xs.length / 2
    let left := xs.take mid
    let right := xs.drop (mid + 1)
    match xs[mid]? with
    | none => .nil
    | some (k, v) =>
      .node (balancedHeight xs.length) k v (buildBalanced left) (buildBalanced right)
termination_by xs.length
decreasing_by
  · simp; omega
  · simp; omega

private theorem list_take_cons_drop {α : Type u} :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length),
      xs.take i ++ xs[i] :: xs.drop (i + 1) = xs
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | x :: xs, i + 1, hi => by
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (list_take_cons_drop xs i (Nat.lt_of_succ_lt_succ hi))

/-- In-order traversal of `buildBalanced xs` recovers `xs` identically. -/
theorem inorder_buildBalanced (xs : List (K × V)) : inorder (buildBalanced xs) = xs := by
  unfold buildBalanced
  by_cases h0 : xs.length = 0
  · simp only [ite_eq_left h0, inorder]
    exact (List.eq_nil_of_length_eq_zero h0).symm
  · simp only [ite_eq_right h0]
    have hmid : xs.length / 2 < xs.length := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
    have hget : xs[xs.length / 2]? = some xs[xs.length / 2] := List.getElem?_eq_getElem hmid
    rw [hget]
    rcases hkv : xs[xs.length / 2] with ⟨k, v⟩
    simp only [inorder]
    rw [inorder_buildBalanced (xs.take (xs.length / 2)),
        inorder_buildBalanced (xs.drop (xs.length / 2 + 1))]
    rw [← hkv, list_take_cons_drop xs (xs.length / 2) hmid]
termination_by xs.length
decreasing_by
  · simp; omega
  · simp; omega

theorem allKeys_of_inorder {P : K → Prop} :
    ∀ {t : AATree K V}, (∀ p ∈ inorder t, P p.1) → AllKeys P t
  | .nil, _ => trivial
  | .node _ k v l r, h => by
    refine ⟨h (k, v) (by simp [inorder]), ?_, ?_⟩
    · exact allKeys_of_inorder (fun p hp => h p (by simp [inorder, hp]))
    · exact allKeys_of_inorder (fun p hp => h p (by simp [inorder, hp]))

theorem strictlySorted_take {xs : List (K × V)} (h : StrictlySorted cmp xs) (m : Nat) :
    StrictlySorted cmp (xs.take m) := by
  induction xs generalizing m with
  | nil => simp [StrictlySorted]
  | cons a xs ih =>
    cases m with
    | zero => simp [StrictlySorted]
    | succ m =>
      rcases a with ⟨k, v⟩
      rcases h with ⟨hk, hxs⟩
      refine ⟨fun p hp => hk p (List.mem_of_mem_take hp), ih hxs m⟩

theorem strictlySorted_drop {xs : List (K × V)} (h : StrictlySorted cmp xs) (m : Nat) :
    StrictlySorted cmp (xs.drop m) := by
  induction xs generalizing m with
  | nil => simp [StrictlySorted]
  | cons a xs ih =>
    cases m with
    | zero => exact h
    | succ m =>
      rcases a with ⟨k, v⟩
      rcases h with ⟨_, hxs⟩
      exact ih hxs m

theorem strictlySorted_split_lt (hord : StrictOrd K cmp) :
    ∀ {xs : List (K × V)} {i j : Nat}, StrictlySorted cmp xs →
      (hi : i < xs.length) → (hj : j < xs.length) → i < j →
      cmp xs[i].1 xs[j].1 = .lt
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | (k, v) :: xs, 0, j + 1, ⟨hk, _⟩, _, hj, _ => by
    exact hk (xs[j]'(Nat.lt_of_succ_lt_succ hj)) (List.getElem_mem _)
  | _ :: xs, i + 1, j + 1, ⟨_, hxs⟩, hi, hj, hij => by
    exact strictlySorted_split_lt hord hxs (Nat.lt_of_succ_lt_succ hi)
      (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)

/-- `buildBalanced` on any strictly sorted list yields a valid BST. -/
theorem bst_buildBalanced (hord : StrictOrd K cmp) (xs : List (K × V))
    (hxs : StrictlySorted cmp xs) : BST cmp (buildBalanced xs) := by
  unfold buildBalanced
  by_cases h0 : xs.length = 0
  · simp only [ite_eq_left h0, BST]
  · simp only [ite_eq_right h0]
    have hmid : xs.length / 2 < xs.length := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
    have hget : xs[xs.length / 2]? = some xs[xs.length / 2] := List.getElem?_eq_getElem hmid
    rw [hget]
    rcases hkv : xs[xs.length / 2] with ⟨k, v⟩
    have hbl := bst_buildBalanced hord (xs.take (xs.length / 2)) (strictlySorted_take hxs _)
    have hbr := bst_buildBalanced hord (xs.drop (xs.length / 2 + 1)) (strictlySorted_drop hxs _)
    refine ⟨allKeys_of_inorder ?_, allKeys_of_inorder ?_, hbl, hbr⟩
    · intro p hp
      rw [inorder_buildBalanced] at hp
      rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
      have hi' : i < xs.length / 2 := by simp at hi; omega
      have hi_lt : i < xs.length := Nat.lt_trans hi' hmid
      rw [List.getElem_take]
      have hlt := strictlySorted_split_lt hord hxs hi_lt hmid hi'
      rw [hkv] at hlt
      exact hlt
    · intro p hp
      rw [inorder_buildBalanced] at hp
      rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
      have hi_lt : xs.length / 2 + 1 + i < xs.length := by simp at hi; omega
      rw [List.getElem_drop]
      have hlt := strictlySorted_split_lt hord hxs hmid hi_lt (by omega)
      rw [hkv] at hlt
      exact hlt
termination_by xs.length
decreasing_by
  · simp; omega
  · simp; omega

/-- Read-back of a native `NSymMap` into a balanced AA-tree (`rc_symmap_readback`). -/
def toAATree (m : NSymMap K V cmp) : AATree K V := buildBalanced m.entries

theorem inorder_toAATree (m : NSymMap K V cmp) : inorder (toAATree m) = m.entries :=
  inorder_buildBalanced m.entries

theorem bst_toAATree (hord : StrictOrd K cmp) (m : NSymMap K V cmp) : BST cmp (toAATree m) :=
  bst_buildBalanced hord m.entries m.sorted

end NSymMap

/-! ## Main refinement theorems -/

section Refinement

variable {K : Type u} {V : Type v} {cmp : K → K → Ord}

/-- Empty map refinement (`RC_NUL_symmap` / `rc_symmap_empty`). -/
theorem symmapEmpty_refines :
    NSymMap.toAATree (NSymMap.empty : NSymMap K V cmp) = .nil ∧
    ∀ q, aaGet cmp (NSymMap.toAATree (NSymMap.empty : NSymMap K V cmp)) q = aaGet cmp .nil q := by
  have h : NSymMap.toAATree (NSymMap.empty : NSymMap K V cmp) = .nil := by
    simp [NSymMap.toAATree, NSymMap.empty, NSymMap.buildBalanced]
  exact ⟨h, fun q => by rw [h]⟩

/-- Lookup refinement (`(symmap-get NONE SOME)` / `rc_symmap_lookup`). -/
theorem symmapGet_refines (hord : StrictOrd K cmp) [DecidableEq K]
    (m : NSymMap K V cmp) (q : K) :
    m.get q = aaGet cmp (NSymMap.toAATree m) q := by
  rw [aaGet_eq_assocGet_inorder hord (NSymMap.bst_toAATree hord m), NSymMap.inorder_toAATree]
  rfl

/-- Insertion/update refinement modulo map extensionality (`(symmap-put)` / `rc_symmap_put`). -/
theorem symmapPut_refines (hord : StrictOrd K cmp) [DecidableEq K]
    (m : NSymMap K V cmp) (k : K) (v : V) (q : K) :
    aaGet cmp (NSymMap.toAATree (m.put hord k v)) q =
    aaGet cmp (aaPut cmp (NSymMap.toAATree m) k v) q := by
  rw [← symmapGet_refines hord (m.put hord k v) q,
      NSymMap.get_put hord m k v q,
      aaPut_get hord (NSymMap.bst_toAATree hord m) k v q,
      ← symmapGet_refines hord m q]

/-- Insertion/update read-back has the exact same strictly-sorted in-order traversal as the
module's AA-tree `aaPut` (backing `rc_symmap_tree_equiv` under `-DRC_CHECK_NATIVE`). -/
theorem symmapPut_equiv_inorder (hord : StrictOrd K cmp) [DecidableEq K]
    (m : NSymMap K V cmp) (k : K) (v : V) :
    inorder (NSymMap.toAATree (m.put hord k v)) =
    inorder (aaPut cmp (NSymMap.toAATree m) k v) :=
  (bst_equiv_iff_inorder_eq hord
    (NSymMap.bst_toAATree hord (m.put hord k v))
    (aaPut_bst hord (NSymMap.bst_toAATree hord m) k v)).1
    (symmapPut_refines hord m k v)

end Refinement

/-! ## Concrete `Str` / `cmpStr` (`RC_REP_BYTES`) corollaries -/

theorem strSymMapEmpty_refines {V : Type v} :
    NSymMap.toAATree (NSymMap.empty : NSymMap Str V cmpStr) = .nil ∧
    ∀ q, aaGet cmpStr (NSymMap.toAATree (NSymMap.empty : NSymMap Str V cmpStr)) q = aaGet cmpStr .nil q :=
  symmapEmpty_refines

theorem strSymMapGet_refines {V : Type v} (m : NSymMap Str V cmpStr) (q : Str) :
    m.get q = aaGet cmpStr (NSymMap.toAATree m) q :=
  symmapGet_refines strictOrd_cmpStr m q

theorem strSymMapPut_refines {V : Type v} (m : NSymMap Str V cmpStr) (k : Str) (v : V) (q : Str) :
    aaGet cmpStr (NSymMap.toAATree (m.put strictOrd_cmpStr k v)) q =
    aaGet cmpStr (aaPut cmpStr (NSymMap.toAATree m) k v) q :=
  symmapPut_refines strictOrd_cmpStr m k v q

theorem strSymMapPut_equiv_inorder {V : Type v} (m : NSymMap Str V cmpStr) (k : Str) (v : V) :
    inorder (NSymMap.toAATree (m.put strictOrd_cmpStr k v)) =
    inorder (aaPut cmpStr (NSymMap.toAATree m) k v) :=
  symmapPut_equiv_inorder strictOrd_cmpStr m k v

/-! ## Positive and negative examples -/

private def sA : Str := encodeStr [0x61]
private def sB : Str := encodeStr [0x62]
private def sC : Str := encodeStr [0x63]

/-- Positive example: inserting `sB ↦ 1`, `sA ↦ 2`, `sC ↦ 3` in the AA-tree and in `NSymMap`
produces identical lookups and identical strictly-sorted in-order traversals. -/
example :
    let m0 : NSymMap Str Nat cmpStr := NSymMap.empty
    let m3 := ((m0.put strictOrd_cmpStr sB 1).put strictOrd_cmpStr sA 2).put strictOrd_cmpStr sC 3
    let t3 := aaPut cmpStr (aaPut cmpStr (aaPut cmpStr .nil sB 1) sA 2) sC 3
    m3.get sA = some 2 ∧ m3.get sB = some 1 ∧ m3.get sC = some 3 ∧
    inorder (NSymMap.toAATree m3) = inorder t3 := by
  dsimp only
  rw [NSymMap.inorder_toAATree]
  decide

/-- Negative example 1: without the `BST` invariant, `aaGet` can miss a stored key. -/
example :
    let bad : AATree Str Nat := .node 1 sA 1 (.node 1 sB 2 .nil .nil) .nil
    ¬ BST cmpStr bad ∧ aaGet cmpStr bad sB = none := by
  constructor
  · intro h
    have hlt : cmpStr sB sA = .lt := h.1.1
    have hgt : cmpStr sB sA = .gt := by decide
    rw [hgt] at hlt
    cases hlt
  · decide

/-- Negative example 2: two valid AA-trees representing the same finite map can have different
shapes (`aaPut` on `[sA, sB]` gives a level-1 right-leaning tree, whereas balanced midpoint
read-back `buildBalanced` gives a level-2 left-leaning tree), so refinement is modulo map
extensionality / `inorder` equivalence (`symmapPut_equiv_inorder`), not raw tree identity. -/
example :
    let tAB := aaPut cmpStr (aaPut cmpStr .nil sA 1) sB 2
    let tBal : AATree Str Nat := .node 2 sB 2 (.node 1 sA 1 .nil .nil) .nil
    BST cmpStr tAB ∧ BST cmpStr tBal ∧ tAB ≠ tBal ∧ inorder tAB = inorder tBal := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · have h0 : BST cmpStr (.nil : AATree Str Nat) := trivial
    exact aaPut_bst strictOrd_cmpStr (aaPut_bst strictOrd_cmpStr h0 sA 1) sB 2
  · exact ⟨⟨by decide, trivial, trivial⟩, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩

#print axioms Mettapedia.Languages.HOLLight.RuleModuleSymMap.strictOrd_cmpStr
#print axioms Mettapedia.Languages.HOLLight.RuleModuleSymMap.aaPut_bst
#print axioms Mettapedia.Languages.HOLLight.RuleModuleSymMap.aaPut_get
#print axioms Mettapedia.Languages.HOLLight.RuleModuleSymMap.bst_equiv_iff_inorder_eq
#print axioms Mettapedia.Languages.HOLLight.RuleModuleSymMap.symmapEmpty_refines
#print axioms Mettapedia.Languages.HOLLight.RuleModuleSymMap.symmapGet_refines
#print axioms Mettapedia.Languages.HOLLight.RuleModuleSymMap.symmapPut_refines
#print axioms Mettapedia.Languages.HOLLight.RuleModuleSymMap.symmapPut_equiv_inorder
#print axioms Mettapedia.Languages.HOLLight.RuleModuleSymMap.strSymMapPut_equiv_inorder

end Mettapedia.Languages.HOLLight.RuleModuleSymMap
