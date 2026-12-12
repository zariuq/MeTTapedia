module

public import Mettapedia.Languages.Megalodon.RuleModuleLazyConv

/-!
# A head step keeps the weak head

Megalodon's weak head (`WhnfHead`) contracts head redexes and unfolds a defined head name. A
**head step** (`HeadStep`) is one such contraction: beta or type beta at the head of an application
spine, or the unfolding of a defined head name, under the spine. Its contractum has the weak head of
its redex (`whnfHead_expand`, `whnfHead_expand_star`). So a weak head can be computed by head steps,
in any order a program chooses, and the result is the weak head the kernel model reads.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.RuleModuleLazyConv

open Mettapedia.Languages.Megalodon.RuleModuleBindings (UNat Name Tp Tm)

/-- **One head step**: beta or type beta at the head of an application spine, or the unfolding of a
defined head name. -/
inductive HeadStep (tt : TermTrie) : Tm → Tm → Prop
  | beta {a : Tp} {b x t : Tm} : TmInst .z x b t → HeadStep tt (.app (.lam a b) x) t
  | tbeta {b t : Tm} {a : Tp} : TmTInst .z a b t → HeadStep tt (.typeApp (.typeLam b) a) t
  | delta {n : Name} {rk : UNat} {a : Tp} {b : Tm} :
      TtGetRanked tt n (.defn rk a b) → HeadStep tt (.named n) b
  | app {f f' x : Tm} : HeadStep tt f f' → HeadStep tt (.app f x) (.app f' x)
  | typeApp {f f' : Tm} {a : Tp} : HeadStep tt f f' → HeadStep tt (.typeApp f a) (.typeApp f' a)

/-- The weak head reached from a term applied to a spine. -/
def PeelHead (tt : TermTrie) (t : Tm) (sp : Spine) (r : WhClass) : Prop :=
  ∃ w c, WhnfPeel t sp w ∧ WhClassOf w c ∧ WhnfHeadCls tt c r

theorem whnfHead_iff_peelHead {tt : TermTrie} {t : Tm} {r : WhClass} :
    WhnfHead tt t r ↔ PeelHead tt t .nil r := by
  constructor
  · rintro ⟨⟨peel⟩, classified, head⟩
    exact ⟨_, _, peel, classified, head⟩
  · rintro ⟨w, c, peel, classified, head⟩
    exact .mk (.mk peel) classified head

/-- A head step keeps the weak head of a term applied to any spine. -/
theorem peelHead_expand {tt : TermTrie} {t t' : Tm} (step : HeadStep tt t t') :
    ∀ {sp : Spine} {r : WhClass}, PeelHead tt t' sp r → PeelHead tt t sp r := by
  induction step with
  | beta inst =>
      rintro sp r ⟨w, c, peel, classified, head⟩
      exact ⟨w, c, .app (.lamBeta inst peel), classified, head⟩
  | tbeta inst =>
      rintro sp r ⟨w, c, peel, classified, head⟩
      exact ⟨w, c, .typeApp (.tlamBeta inst peel), classified, head⟩
  | delta get =>
      rintro sp r ⟨w, c, peel, classified, head⟩
      exact ⟨_, _, .named, .named, .neu (.named get) (.defn peel classified head)⟩
  | app _ ih =>
      rintro sp r ⟨w, c, peel, classified, head⟩
      cases peel with
      | app inner =>
          obtain ⟨w', c', peel', classified', head'⟩ := ih ⟨w, c, inner, classified, head⟩
          exact ⟨w', c', .app peel', classified', head'⟩
  | typeApp _ ih =>
      rintro sp r ⟨w, c, peel, classified, head⟩
      cases peel with
      | typeApp inner =>
          obtain ⟨w', c', peel', classified', head'⟩ := ih ⟨w, c, inner, classified, head⟩
          exact ⟨w', c', .typeApp peel', classified', head'⟩

/-- **A head step keeps the weak head.** -/
theorem whnfHead_expand {tt : TermTrie} {t t' : Tm} (step : HeadStep tt t t') {r : WhClass}
    (head : WhnfHead tt t' r) : WhnfHead tt t r :=
  whnfHead_iff_peelHead.mpr (peelHead_expand step (whnfHead_iff_peelHead.mp head))

/-- **Head steps keep the weak head**, however many and in whatever order. -/
theorem whnfHead_expand_star {tt : TermTrie} {t t' : Tm} (steps : Relation.ReflTransGen (HeadStep tt) t t')
    {r : WhClass} (head : WhnfHead tt t' r) : WhnfHead tt t r := by
  induction steps using Relation.ReflTransGen.head_induction_on with
  | refl => exact head
  | head step _ ih => exact whnfHead_expand step ih

/-- The weak head of an implication is itself. -/
theorem whnfHead_imp_self (tt : TermTrie) (p q : Tm) : WhnfHead tt (.imp p q) (.imp p q) :=
  .mk (.mk .imp) .imp .imp

/-- The weak head of a universal is itself. -/
theorem whnfHead_all_self (tt : TermTrie) (a : Tp) (b : Tm) : WhnfHead tt (.all a b) (.all a b) :=
  .mk (.mk .all) .all .all

/-- The weak head of a type universal is itself. -/
theorem whnfHead_typeAll_self (tt : TermTrie) (b : Tm) : WhnfHead tt (.typeAll b) (.tall b) :=
  .mk (.mk .typeAll) .tall .tall

/-! ## Head unfolding reads the definition trie -/

/-- A definition read without its rank has a rank. -/
theorem ttGetRankedFn_of_ttGetFn {tt : TermTrie} {n : Name} {a : Tp} {b : Tm}
    (get : ttGetFn tt n = .defn a b) : ∃ rk, ttGetRankedFn tt n = .defn rk a b := by
  induction tt generalizing n with
  | nil => cases get
  | node e rk l r ihl ihr =>
      cases n with
      | nil =>
          change e = .defn a b at get
          subst get
          exact ⟨rk, rfl⟩
      | o n => exact ihl get
      | i n => exact ihr get

/-- A ranked definition is a definition. -/
theorem ttGetFn_of_ttGetRankedFn {tt : TermTrie} {n : Name} {rk : UNat} {a : Tp} {b : Tm}
    (get : ttGetRankedFn tt n = .defn rk a b) : ttGetFn tt n = .defn a b := by
  induction tt generalizing n with
  | nil => cases get
  | node e rk' l r ihl ihr =>
      cases n with
      | nil =>
          change ttEntryRankedFn e rk' = .defn rk a b at get
          cases e with
          | absent => cases get
          | param _ => cases get
          | defn a' b' =>
              cases get
              rfl
      | o n => exact ihl get
      | i n => exact ihr get

/-- **Unfolding a defined name is a head step.** -/
theorem headStep_named {tt : TermTrie} {n : Name} {a : Tp} {b : Tm} (get : ttGetFn tt n = .defn a b) :
    HeadStep tt (.named n) b := by
  obtain ⟨rk, ranked⟩ := ttGetRankedFn_of_ttGetFn get
  exact .delta (ttGetRanked_iff.mpr ranked.symm)

/-! ## Free term variables under shifting -/

/-- Shifting by `k` at cutoff `c` raises the free-variable bound by `k` exactly when a variable at or
above the cutoff is free. -/
theorem tmFv_shift_eq (c k : Nat) (m : Tm) :
    tmFv (tmShift c k m) = if tmFv m ≤ c then tmFv m else tmFv m + k := by
  induction m generalizing c with
  | db i =>
      by_cases h : i.toNat < c
      · have h' : tmFv (.db i) ≤ c := by simp only [tmFv]; omega
        simp only [h', ↓reduceIte]
        simp only [tmShift, h, ↓reduceIte]
      · have h' : ¬ tmFv (.db i) ≤ c := by simp only [tmFv]; omega
        simp only [h', ↓reduceIte]
        simp only [tmShift, h, ↓reduceIte, tmFv, UNat.toNat_ofNat]
        omega
  | named _ | prim _ => simp [tmShift, tmFv]
  | app f x ihf ihx =>
      simp only [tmShift, tmFv, ihf, ihx, Nat.max_def]
      split_ifs <;> omega
  | lam a b ih =>
      by_cases h : tmFv b ≤ c + 1
      · have h' : tmFv (.lam a b) ≤ c := by simp only [tmFv]; omega
        simp only [h', ↓reduceIte]
        simp only [tmShift, tmFv, ih, h, ↓reduceIte]
      · have h' : ¬ tmFv (.lam a b) ≤ c := by simp only [tmFv]; omega
        simp only [h', ↓reduceIte]
        simp only [tmShift, tmFv, ih, h, ↓reduceIte]
        omega
  | imp p q ihp ihq =>
      simp only [tmShift, tmFv, ihp, ihq, Nat.max_def]
      split_ifs <;> omega
  | all a b ih =>
      by_cases h : tmFv b ≤ c + 1
      · have h' : tmFv (.all a b) ≤ c := by simp only [tmFv]; omega
        simp only [h', ↓reduceIte]
        simp only [tmShift, tmFv, ih, h, ↓reduceIte]
      · have h' : ¬ tmFv (.all a b) ≤ c := by simp only [tmFv]; omega
        simp only [h', ↓reduceIte]
        simp only [tmShift, tmFv, ih, h, ↓reduceIte]
        omega
  | typeApp f _ ih | typeLam f ih | typeAll f ih =>
      simp only [tmShift, tmFv]
      exact ih c

/-! ## Axiom audit -/

#print axioms peelHead_expand
#print axioms whnfHead_expand
#print axioms whnfHead_expand_star
#print axioms headStep_named
#print axioms tmFv_shift_eq

end Mettapedia.Languages.Megalodon.RuleModuleLazyConv
