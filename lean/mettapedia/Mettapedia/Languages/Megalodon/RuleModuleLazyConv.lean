module

public import Mettapedia.Languages.Megalodon.RuleModuleBindings
public import Mettapedia.Languages.Megalodon.RuleModuleHolBridge
public import Mettapedia.Logic.Relation.Normalization
public import Mettapedia.Logic.PolymorphicBetaEtaConfluence
import all Mettapedia.Languages.Megalodon.RuleModuleBindings
import all Mettapedia.Languages.Megalodon.RuleModuleHolBridge
meta import Mettapedia.Tools.ExposedRepr

@[expose] public section

/-!
# Soundness of lazy conversion, indexed tries, and bindings for the Megalodon kernel rule module

The Megalodon kernel rule module (`Mettapedia/metta/gslt/module/MegalodonKernel.module`) contains:
* the reference beta-eta-delta normalizer (`tm.delta`, `tm.nf`, `tm.norm`) and reference conversion
  (`CONV-NORMAL-FORMS`) and proof checking (`pf.ref`, `thm.check`);
* radix-trie indexed theory tables (`TermTrie`, `KnownTrie`, `SelTrie`) with admission ranks;
* a free-variable bound (`tm.fv`) that short-circuits shifting and instantiation on closed terms;
* lazy conversion (`whnf.peel`, `tm.whnf`, `conv.lazy`, `conv.cls`, `conv.neu`, `conv.sp`) and
  lazy proof inference (`whnf.head`, `pf.lazy`, `thm.check.lazy`);
* two additional generic compiled-component bindings in `mgk.bindings`: `nat.max` (`rc_nat_max`)
  and `sp.eq` (pointer identity on interned spines).

This file proves:
1. **Bindings (`nat.max`, `sp.eq`)**: `natMax_iff`, `natMax_binding`, `spaEq_iff`, `spEq_iff`,
   `spEq_binding`, and `spEq_interned`.
2. **Radix-trie correctness**: `ttGet_ttPut_eq`, `ttGet_ttPut_ne`, `ttGetRanked_ttPut_eq`,
   `ttGetRanked_ttPut_ne`, `ttGetRanked_def_imp_ttGet`, `ktGet_ktPut_eq`, `ktGet_ktPut_ne`,
   `stGet_stPut_eq`, `stGet_stPut_ne`.
3. **Free-variable short-circuits**: `tmFv_iff`, `tmShift_fv_noop`, `tmInst_fv_noop`,
   `tmShift_iff`, `tmInst_iff`, `tmDown_sound`, `tmTDown_sound`, `tmTShift_iff`, `tmTInst_iff`.
4. **Confluence of erased beta-tbeta-eta-teta reduction**: via Takahashi parallel `β + tβ`
   reduction, structural `η + tη` confluence, and Hindley-Rosen commutation on type-erased terms
   `ETm` (where Church-style `Tm.lam` binder annotations are erased so `β + η` is unconditionally
   confluent), followed by subject reduction and erasure injectivity on well-typed beta-normal
   terms.
5. **Lazy conversion soundness (`convLazy_refines_convNormalForms` and
   `convLazy_refines_convNormalForms_prop`)**: under closed, well-typed definitions, if two
   well-typed terms (or well-formed propositions) are accepted by `conv.lazy`, then their full
   beta-eta-delta normal forms under `tm.norm.tt` are syntactically identical.
6. **Lazy proof inference soundness (`whnfHead_sound`, `pfLazy_refines_pfRef`,
   `thmCheckLazy_refines_thmCheck`)**: every proposition derived by `pf.lazy` normalizes to the
   exact normal proposition derived by the reference rules `pf.ref`, and `thm.check.lazy` refines
   `thm.check`.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.RuleModuleLazyConv

open Mettapedia.Languages.HOLLight.RuleModuleInterning
  (Tree Store Node readback Interning interning_eq_iff intern interning_intern prefix_intern
    lt_length_intern readback_intern readback_of_prefix interning_nil)

open Mettapedia.Languages.Megalodon.RuleModuleBindings
  (UNat MBool Cmp Name Tp Tm BoolAnd NatCmp NatEq NatAdd NameEq TpEq TmEq
    boolAnd_ite_iff natCmp_iff natCmp_total natCmp_functional natCmp_eq_iff
    natEq_iff natAdd_iff nameEq_iff tpEq_iff tmEq_iff cmpOfOrdering cmpOfOrdering_compare)

open Mettapedia.Logic
open Mettapedia.Logic.PolymorphicBetaEtaConfluence (PolyTm)

/-! ## Section 1: Additional bindings (`nat.max`, `nat.pred0`, `bool.or`, `bool.not`, `sp.eq`) -/

/-- `"bool.or"`. -/
inductive BoolOr : MBool → MBool → MBool → Prop
  | t {b : MBool} : BoolOr .t b .t
  | f {b : MBool} : BoolOr .f b b

theorem boolOr_ite_iff {p q : Prop} [Decidable p] [Decidable q] {r : MBool} :
    BoolOr (if p then .t else .f) (if q then .t else .f) r ↔ r = if p ∨ q then .t else .f := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (Or.inl hp)]
    exact ⟨fun h => by cases h; rfl, fun h => by subst h; exact .t⟩
  · by_cases hq : q
    · rw [ite_eq_right hp, ite_eq_left hq, ite_eq_left (Or.inr hq)]
      exact ⟨fun h => by cases h; rfl, fun h => by subst h; exact .f⟩
    · rw [ite_eq_right hp, ite_eq_right hq, ite_eq_right (show ¬ (p ∨ q) from fun h => h.elim hp hq)]
      exact ⟨fun h => by cases h; rfl, fun h => by subst h; exact .f⟩

/-- `"bool.not"`. -/
inductive BoolNot : MBool → MBool → Prop
  | t : BoolNot .t .f
  | f : BoolNot .f .t

/-- Embed Lean's `Bool` into the module's `MBool`. -/
def ofBool : Bool → MBool
  | true => .t
  | false => .f

@[simp] theorem ofBool_true : ofBool true = .t := rfl
@[simp] theorem ofBool_false : ofBool false = .f := rfl

theorem boolAnd_ofBool (a b : Bool) : BoolAnd (ofBool a) (ofBool b) (ofBool (a && b)) := by
  cases a <;> cases b <;> constructor

theorem boolAnd_ofBool_iff {a b : Bool} {r : MBool} :
    BoolAnd (ofBool a) (ofBool b) r ↔ r = ofBool (a && b) := by
  cases a <;> cases b <;> constructor <;> intro h <;> cases h <;> constructor

theorem boolOr_ofBool (a b : Bool) : BoolOr (ofBool a) (ofBool b) (ofBool (a || b)) := by
  cases a <;> cases b <;> constructor

theorem boolOr_ofBool_iff {a b : Bool} {r : MBool} :
    BoolOr (ofBool a) (ofBool b) r ↔ r = ofBool (a || b) := by
  cases a <;> cases b <;> constructor <;> intro h <;> cases h <;> constructor

theorem ofBool_decide (p : Prop) [Decidable p] : ofBool (decide p) = if p then .t else .f := by
  by_cases h : p <;> simp [h, ofBool]

/-- `"nat.max.cmp"`. -/
inductive NatMaxCmp : Cmp → UNat → UNat → UNat → Prop
  | lt {a b : UNat} : NatMaxCmp .lt a b b
  | eq {a b : UNat} : NatMaxCmp .eq a b a
  | gt {a b : UNat} : NatMaxCmp .gt a b a

/-- `"nat.max"`. -/
inductive NatMax : UNat → UNat → UNat → Prop
  | max {a b r : UNat} {o : Cmp} : NatCmp a b o → NatMaxCmp o a b r → NatMax a b r

/-- **`nat.max` is the maximum of two numerals.** -/
theorem natMax_iff {a b r : UNat} : NatMax a b r ↔ r = UNat.ofNat (max a.toNat b.toNat) := by
  constructor
  · rintro ⟨hcmp, hmc⟩
    rw [natCmp_iff, cmpOfOrdering_compare] at hcmp
    by_cases hlt : a.toNat < b.toNat
    · rw [ite_eq_left hlt] at hcmp
      subst hcmp
      cases hmc
      have hm : max a.toNat b.toNat = b.toNat := Nat.max_eq_right (Nat.le_of_lt hlt)
      rw [hm, UNat.ofNat_toNat]
    · by_cases heq : a.toNat = b.toNat
      · rw [ite_eq_right hlt, ite_eq_left heq] at hcmp
        subst hcmp
        cases hmc
        have hm : max a.toNat b.toNat = a.toNat := Nat.max_eq_left (Nat.le_of_eq heq.symm)
        rw [hm, UNat.ofNat_toNat]
      · rw [ite_eq_right hlt, ite_eq_right heq] at hcmp
        subst hcmp
        cases hmc
        have hm : max a.toNat b.toNat = a.toNat := Nat.max_eq_left (by omega)
        rw [hm, UNat.ofNat_toNat]
  · rintro rfl
    obtain ⟨o, ho⟩ := natCmp_total a b
    have ho' := natCmp_iff.mp ho
    rw [cmpOfOrdering_compare] at ho'
    by_cases hlt : a.toNat < b.toNat
    · rw [ite_eq_left hlt] at ho'
      subst ho'
      have hm : max a.toNat b.toNat = b.toNat := Nat.max_eq_right (Nat.le_of_lt hlt)
      rw [hm, UNat.ofNat_toNat]
      exact .max ho .lt
    · by_cases heq : a.toNat = b.toNat
      · rw [ite_eq_right hlt, ite_eq_left heq] at ho'
        subst ho'
        have hm : max a.toNat b.toNat = a.toNat := Nat.max_eq_left (Nat.le_of_eq heq.symm)
        rw [hm, UNat.ofNat_toNat]
        exact .max ho .eq
      · rw [ite_eq_right hlt, ite_eq_right heq] at ho'
        subst ho'
        have hm : max a.toNat b.toNat = a.toNat := Nat.max_eq_left (by omega)
        rw [hm, UNat.ofNat_toNat]
        exact .max ho .gt

/-- **The `nat.max` component**: `rc_nat_max` (`x < y ? y : x`) computes `nat.max` on immediates. -/
theorem natMax_binding {x y : Nat} {r : UNat} :
    NatMax (UNat.ofNat x) (UNat.ofNat y) r ↔ r = UNat.ofNat (if x < y then y else x) := by
  rw [natMax_iff, UNat.toNat_ofNat, UNat.toNat_ofNat]
  by_cases h : x < y
  · rw [ite_eq_left h, Nat.max_eq_right (Nat.le_of_lt h)]
  · rw [ite_eq_right h, Nat.max_eq_left (Nat.not_lt.mp h)]

/-- `"nat.pred0"`. -/
inductive NatPred0 : UNat → UNat → Prop
  | z : NatPred0 .z .z
  | s {n : UNat} : NatPred0 (.s n) n

theorem natPred0_iff {a r : UNat} : NatPred0 a r ↔ r = UNat.ofNat (a.toNat - 1) := by
  constructor
  · rintro (rfl | rfl)
    · rfl
    · simp [UNat.ofNat_toNat]
  · rintro rfl
    cases a with
    | z => exact .z
    | s n => simpa [UNat.ofNat_toNat] using (NatPred0.s (n := n))

/-! ### Spine arguments, spines, and `sp.eq` -/

/-- Sort `SpArg`: a term or type argument on a weak-head spine. -/
inductive SpArg
  | tm (x : Tm)
  | tp (a : Tp)
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.SpArg

/-- Sort `Spine`: list of spine arguments applied from head outward. -/
inductive Spine
  | nil
  | cons (arg : SpArg) (rest : Spine)
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.Spine

/-- `"spa.eq"`. -/
inductive SpaEq : SpArg → SpArg → MBool → Prop
  | tmtm {x y : Tm} {r : MBool} : TmEq x y r → SpaEq (.tm x) (.tm y) r
  | tmtp {x : Tm} {a : Tp} : SpaEq (.tm x) (.tp a) .f
  | tptm {a : Tp} {x : Tm} : SpaEq (.tp a) (.tm x) .f
  | tptp {a b : Tp} {r : MBool} : TpEq a b r → SpaEq (.tp a) (.tp b) r

theorem spaEq_iff {a b : SpArg} {r : MBool} :
    SpaEq a b r ↔ r = if a = b then .t else .f := by
  constructor
  · intro h
    cases h with
    | tmtm hx => rw [tmEq_iff.mp hx]; simp
    | tmtp => simp
    | tptm => simp
    | tptp ha => rw [tpEq_iff.mp ha]; simp
  · rintro rfl
    cases a <;> cases b with
    | tm y =>
      first
      | exact .tptm
      | (simpa using SpaEq.tmtm (tmEq_iff.mpr rfl))
    | tp b =>
      first
      | exact .tmtp
      | (simpa using SpaEq.tptp (tpEq_iff.mpr rfl))

/-- `"sp.eq"`. -/
inductive SpEq : Spine → Spine → MBool → Prop
  | nn : SpEq .nil .nil .t
  | nc {a : SpArg} {r : Spine} : SpEq .nil (.cons a r) .f
  | cn {a : SpArg} {r : Spine} : SpEq (.cons a r) .nil .f
  | cc {a b : SpArg} {ra rb : Spine} {x y r : MBool} :
      SpaEq a b x → SpEq ra rb y → BoolAnd x y r → SpEq (.cons a ra) (.cons b rb) r

/-- **`sp.eq` is structural equality of spines.** -/
theorem spEq_iff {a b : Spine} {r : MBool} : SpEq a b r ↔ r = if a = b then .t else .f := by
  constructor
  · intro h
    induction h with
    | nn => simp
    | nc => simp
    | cn => simp
    | cc ha _ hand ih =>
      rw [spaEq_iff.mp ha, ih] at hand
      rw [boolAnd_ite_iff.mp hand]
      simp
  · rintro rfl
    induction a generalizing b with
    | nil =>
      cases b with
      | nil => simpa using SpEq.nn
      | cons arg rest => simpa using SpEq.nc (a := arg) (r := rest)
    | cons arg rest ih =>
      cases b with
      | nil => simpa using SpEq.cn (a := arg) (r := rest)
      | cons arg' rest' =>
        have h1 : SpaEq arg arg' (if arg = arg' then .t else .f) := spaEq_iff.mpr rfl
        have h2 := ih (b := rest')
        have h3 := (boolAnd_ite_iff (p := arg = arg') (q := rest = rest')).mpr rfl
        simpa using SpEq.cc h1 h2 h3

/-- Extended interning-store labels covering `Name`, `Tp`, `Tm`, `SpArg`, and `Spine`. -/
inductive MgExtLabel
  | base (l : RuleModuleBindings.MgLabel)
  | spaTm
  | spaTp
  | spNil
  | spCons
  deriving DecidableEq, Inhabited

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.MgExtLabel

/-- Lift a tree over `MgLabel` into `MgExtLabel`. -/
def liftTree : Tree RuleModuleBindings.MgLabel → Tree MgExtLabel
  | .node l cs => .node (.base l) (cs.map liftTree)

mutual
theorem liftTree_injective : ∀ {a b : Tree RuleModuleBindings.MgLabel},
    liftTree a = liftTree b → a = b
  | .node l cs, .node l' cs', h => by
    simp only [liftTree, Tree.node.injEq, MgExtLabel.base.injEq] at h
    obtain ⟨rfl, hcs⟩ := h
    exact congrArg (Tree.node l) (liftTreeList_injective hcs)

theorem liftTreeList_injective : ∀ {as bs : List (Tree RuleModuleBindings.MgLabel)},
    as.map liftTree = bs.map liftTree → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [liftTree_injective h.1, liftTreeList_injective h.2]
end

def encSpArg : SpArg → Tree MgExtLabel
  | .tm x => .node .spaTm [liftTree (RuleModuleBindings.encTm x)]
  | .tp a => .node .spaTp [liftTree (RuleModuleBindings.encTp a)]

def encSpine : Spine → Tree MgExtLabel
  | .nil => .node .spNil []
  | .cons a r => .node .spCons [encSpArg a, encSpine r]

theorem encSpArg_injective : Function.Injective encSpArg := by
  intro a b h
  cases a with
  | tm x =>
    cases b with
    | tm y =>
      simp only [encSpArg, Tree.node.injEq, List.cons.injEq, true_and, and_true] at h
      exact congrArg SpArg.tm (RuleModuleBindings.encTm_injective (liftTree_injective h))
    | tp b => simp [encSpArg] at h
  | tp a =>
    cases b with
    | tm y => simp [encSpArg] at h
    | tp b =>
      simp only [encSpArg, Tree.node.injEq, List.cons.injEq, true_and, and_true] at h
      exact congrArg SpArg.tp (RuleModuleBindings.encTp_injective (liftTree_injective h))

theorem encSpine_injective : Function.Injective encSpine := by
  intro a
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => rfl
    | cons _ _ => simp [encSpine] at h
  | cons x r ih =>
    intro b h
    cases b with
    | nil => simp [encSpine] at h
    | cons y r' =>
      simp only [encSpine, Tree.node.injEq, List.cons.injEq, true_and, and_true] at h
      rw [encSpArg_injective h.1, ih h.2]

/-- **The `sp.eq` component**: in an interning store, `sp.eq` on the spines that two nodes in range
read back as answers `bool.t` exactly when the nodes are the same node. -/
theorem spEq_binding {s : Store MgExtLabel} (hs : Interning s) {i j : Nat} (hi : i < s.length)
    (hj : j < s.length) {x y : Spine} (hx : readback s i = encSpine x)
    (hy : readback s j = encSpine y) {r : MBool} :
    SpEq x y r ↔ r = if i = j then .t else .f := by
  have e : x = y ↔ i = j := by
    rw [← interning_eq_iff hs hi hj, hx, hy, encSpine_injective.eq_iff]
  rw [spEq_iff]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left (e.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.mp h'))]

/-! ## Section 2: Radix-trie indexed theory (`TermTrie`, `KnownTrie`, `SelTrie`) -/

inductive PrimEntry
  | none
  | some (a : Tp)
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.PrimEntry

inductive Prims
  | nil
  | cons (e : PrimEntry) (rest : Prims)
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.Prims

inductive TpList
  | nil
  | cons (a : Tp) (rest : TpList)
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.TpList

inductive TmList
  | nil
  | cons (m : Tm) (rest : TmList)
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.TmList

inductive TermEntry
  | absent
  | param (a : Tp)
  | defn (a : Tp) (b : Tm)
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.TermEntry

inductive TermRanked
  | absent
  | param (a : Tp)
  | defn (rk : UNat) (a : Tp) (b : Tm)
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.TermRanked

inductive TermTrie
  | nil
  | node (e : TermEntry) (rk : UNat) (l r : TermTrie)
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.TermTrie

inductive KnownEntry
  | absent
  | known (p : Tm)
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.KnownEntry

inductive KnownTrie
  | nil
  | node (e : KnownEntry) (l r : KnownTrie)
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.KnownTrie

inductive SelEntry
  | absent
  | param (a : Tp)
  | known (p : Tm)
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.SelEntry

inductive SelTrie
  | nil
  | node (e : SelEntry) (l r : SelTrie)
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.SelTrie

structure TermEnv where
  ps : Prims
  tt : TermTrie
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.TermEnv

inductive TtGet : TermTrie → Name → TermEntry → Prop
  | nil {n : Name} : TtGet .nil n .absent
  | here {e : TermEntry} {rk : UNat} {l r : TermTrie} : TtGet (.node e rk l r) .nil e
  | o {e : TermEntry} {rk : UNat} {l r : TermTrie} {n : Name} {res : TermEntry} :
      TtGet l n res → TtGet (.node e rk l r) (.o n) res
  | i {e : TermEntry} {rk : UNat} {l r : TermTrie} {n : Name} {res : TermEntry} :
      TtGet r n res → TtGet (.node e rk l r) (.i n) res

inductive TtEntryRanked : TermEntry → UNat → TermRanked → Prop
  | absent {rk : UNat} : TtEntryRanked .absent rk .absent
  | param {a : Tp} {rk : UNat} : TtEntryRanked (.param a) rk (.param a)
  | defn {a : Tp} {b : Tm} {rk : UNat} : TtEntryRanked (.defn a b) rk (.defn rk a b)

inductive TtGetRanked : TermTrie → Name → TermRanked → Prop
  | nil {n : Name} : TtGetRanked .nil n .absent
  | here {e : TermEntry} {rk : UNat} {l r : TermTrie} {res : TermRanked} :
      TtEntryRanked e rk res → TtGetRanked (.node e rk l r) .nil res
  | o {e : TermEntry} {rk : UNat} {l r : TermTrie} {n : Name} {res : TermRanked} :
      TtGetRanked l n res → TtGetRanked (.node e rk l r) (.o n) res
  | i {e : TermEntry} {rk : UNat} {l r : TermTrie} {n : Name} {res : TermRanked} :
      TtGetRanked r n res → TtGetRanked (.node e rk l r) (.i n) res

inductive TtPut : TermTrie → Name → TermEntry → UNat → TermTrie → Prop
  | nilHere {e : TermEntry} {rk : UNat} : TtPut .nil .nil e rk (.node e rk .nil .nil)
  | nilO {n : Name} {e : TermEntry} {rk : UNat} {l2 : TermTrie} :
      TtPut .nil n e rk l2 → TtPut .nil (.o n) e rk (.node .absent .z l2 .nil)
  | nilI {n : Name} {e : TermEntry} {rk : UNat} {r2 : TermTrie} :
      TtPut .nil n e rk r2 → TtPut .nil (.i n) e rk (.node .absent .z .nil r2)
  | nodeHere {old : TermEntry} {ork : UNat} {l r : TermTrie} {e : TermEntry} {rk : UNat} :
      TtPut (.node old ork l r) .nil e rk (.node e rk l r)
  | nodeO {old : TermEntry} {ork : UNat} {l r : TermTrie} {n : Name} {e : TermEntry} {rk : UNat}
      {l2 : TermTrie} :
      TtPut l n e rk l2 → TtPut (.node old ork l r) (.o n) e rk (.node old ork l2 r)
  | nodeI {old : TermEntry} {ork : UNat} {l r : TermTrie} {n : Name} {e : TermEntry} {rk : UNat}
      {r2 : TermTrie} :
      TtPut r n e rk r2 → TtPut (.node old ork l r) (.i n) e rk (.node old ork l r2)

def ttGetFn : TermTrie → Name → TermEntry
  | .nil, _ => .absent
  | .node e _ _ _, .nil => e
  | .node _ _ l _, .o n => ttGetFn l n
  | .node _ _ _ r, .i n => ttGetFn r n

def ttEntryRankedFn : TermEntry → UNat → TermRanked
  | .absent, _ => .absent
  | .param a, _ => .param a
  | .defn a b, rk => .defn rk a b

def ttGetRankedFn : TermTrie → Name → TermRanked
  | .nil, _ => .absent
  | .node e rk _ _, .nil => ttEntryRankedFn e rk
  | .node _ _ l _, .o n => ttGetRankedFn l n
  | .node _ _ _ r, .i n => ttGetRankedFn r n

def ttPutFn : TermTrie → Name → TermEntry → UNat → TermTrie
  | .nil, .nil, e, rk => .node e rk .nil .nil
  | .nil, .o n, e, rk => .node .absent .z (ttPutFn .nil n e rk) .nil
  | .nil, .i n, e, rk => .node .absent .z .nil (ttPutFn .nil n e rk)
  | .node _ _ l r, .nil, e, rk => .node e rk l r
  | .node old ork l r, .o n, e, rk => .node old ork (ttPutFn l n e rk) r
  | .node old ork l r, .i n, e, rk => .node old ork l (ttPutFn r n e rk)

theorem ttGet_iff {tt : TermTrie} {n : Name} {e : TermEntry} :
    TtGet tt n e ↔ e = ttGetFn tt n := by
  constructor
  · intro h; induction h <;> simp [ttGetFn, *]
  · rintro rfl
    induction tt generalizing n with
    | nil => exact .nil
    | node e rk l r ihl ihr =>
      cases n with
      | nil => exact .here
      | o n => exact .o (ihl (n := n))
      | i n => exact .i (ihr (n := n))

theorem ttEntryRanked_iff {e : TermEntry} {rk : UNat} {res : TermRanked} :
    TtEntryRanked e rk res ↔ res = ttEntryRankedFn e rk := by
  constructor
  · rintro ⟨⟩ <;> rfl
  · rintro rfl; cases e <;> constructor

theorem ttGetRanked_iff {tt : TermTrie} {n : Name} {res : TermRanked} :
    TtGetRanked tt n res ↔ res = ttGetRankedFn tt n := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | here he => exact ttEntryRanked_iff.mp he
    | o _ ih => exact ih
    | i _ ih => exact ih
  · rintro rfl
    induction tt generalizing n with
    | nil => exact .nil
    | node e rk l r ihl ihr =>
      cases n with
      | nil => exact .here (ttEntryRanked_iff.mpr rfl)
      | o n => exact .o (ihl (n := n))
      | i n => exact .i (ihr (n := n))

theorem ttPut_iff {tt : TermTrie} {n : Name} {e : TermEntry} {rk : UNat} {tt' : TermTrie} :
    TtPut tt n e rk tt' ↔ tt' = ttPutFn tt n e rk := by
  constructor
  · intro h; induction h <;> simp [ttPutFn, *]
  · rintro rfl
    induction n generalizing tt with
    | nil => cases tt <;> constructor
    | o n ih =>
      cases tt with
      | nil => exact .nilO (ih (tt := .nil))
      | node old ork l r => exact .nodeO (ih (tt := l))
    | i n ih =>
      cases tt with
      | nil => exact .nilI (ih (tt := .nil))
      | node old ork l r => exact .nodeI (ih (tt := r))

theorem ttGetFn_ttPutFn_eq (tt : TermTrie) (n : Name) (e : TermEntry) (rk : UNat) :
    ttGetFn (ttPutFn tt n e rk) n = e := by
  induction n generalizing tt with
  | nil => cases tt <;> rfl
  | o n ih => cases tt <;> simpa [ttPutFn, ttGetFn] using ih _
  | i n ih => cases tt <;> simpa [ttPutFn, ttGetFn] using ih _

theorem ttGetFn_ttPutFn_ne (tt : TermTrie) {n m : Name} (h : n ≠ m) (e : TermEntry) (rk : UNat) :
    ttGetFn (ttPutFn tt n e rk) m = ttGetFn tt m := by
  induction n generalizing tt m with
  | nil =>
    cases tt <;> cases m with
    | nil => exact absurd rfl h
    | o m => rfl
    | i m => rfl
  | o n ih =>
    cases tt <;> cases m with
    | nil => rfl
    | o m => exact ih _ (fun hm => h (congrArg Name.o hm))
    | i m => rfl
  | i n ih =>
    cases tt <;> cases m with
    | nil => rfl
    | o m => rfl
    | i m => exact ih _ (fun hm => h (congrArg Name.i hm))

theorem ttGetRankedFn_ttPutFn_eq (tt : TermTrie) (n : Name) (e : TermEntry) (rk : UNat) :
    ttGetRankedFn (ttPutFn tt n e rk) n = ttEntryRankedFn e rk := by
  induction n generalizing tt with
  | nil => cases tt <;> rfl
  | o n ih => cases tt <;> simpa [ttPutFn, ttGetRankedFn] using ih _
  | i n ih => cases tt <;> simpa [ttPutFn, ttGetRankedFn] using ih _

theorem ttGetRankedFn_ttPutFn_ne (tt : TermTrie) {n m : Name} (h : n ≠ m) (e : TermEntry)
    (rk : UNat) :
    ttGetRankedFn (ttPutFn tt n e rk) m = ttGetRankedFn tt m := by
  induction n generalizing tt m with
  | nil =>
    cases tt <;> cases m with
    | nil => exact absurd rfl h
    | o m => rfl
    | i m => rfl
  | o n ih =>
    cases tt <;> cases m with
    | nil => rfl
    | o m => exact ih _ (fun hm => h (congrArg Name.o hm))
    | i m => rfl
  | i n ih =>
    cases tt <;> cases m with
    | nil => rfl
    | o m => rfl
    | i m => exact ih _ (fun hm => h (congrArg Name.i hm))

/-- Radix-trie lookup after insert at the same key. -/
theorem ttGet_ttPut_eq {tt tt' : TermTrie} {n : Name} {e : TermEntry} {rk : UNat}
    (h : TtPut tt n e rk tt') : TtGet tt' n e := by
  rw [ttPut_iff] at h; subst h; exact ttGet_iff.mpr (ttGetFn_ttPutFn_eq tt n e rk).symm

/-- Radix-trie lookup after insert at a different key is unchanged. -/
theorem ttGet_ttPut_ne {tt tt' : TermTrie} {n m : Name} {e e' : TermEntry} {rk : UNat}
    (hne : n ≠ m) (hput : TtPut tt n e rk tt') (hget : TtGet tt m e') : TtGet tt' m e' := by
  rw [ttPut_iff] at hput; rw [ttGet_iff] at hget ⊢; subst hput
  rw [ttGetFn_ttPutFn_ne tt hne e rk, ← hget]

/-- Ranked trie lookup of a definition agrees with unranked `tt.get`. -/
theorem ttGetRankedFn_def_imp_ttGetFn {tt : TermTrie} {n : Name} {rk : UNat} {a : Tp} {b : Tm}
    (h : ttGetRankedFn tt n = .defn rk a b) : ttGetFn tt n = .defn a b := by
  induction tt generalizing n with
  | nil => cases h
  | node e ork l r ihl ihr =>
    cases n with
    | nil =>
      cases e with
      | absent => cases h
      | param _ => cases h
      | defn a' b' =>
        simp only [ttGetRankedFn, ttEntryRankedFn, TermRanked.defn.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        rfl
    | o n => exact ihl h
    | i n => exact ihr h

theorem ttGetRanked_def_imp_ttGet {tt : TermTrie} {n : Name} {rk : UNat} {a : Tp} {b : Tm}
    (h : TtGetRanked tt n (.defn rk a b)) : TtGet tt n (.defn a b) :=
  ttGet_iff.mpr (ttGetRankedFn_def_imp_ttGetFn (ttGetRanked_iff.mp h).symm).symm

inductive KtGet : KnownTrie → Name → KnownEntry → Prop
  | nil {n : Name} : KtGet .nil n .absent
  | here {e : KnownEntry} {l r : KnownTrie} : KtGet (.node e l r) .nil e
  | o {e : KnownEntry} {l r : KnownTrie} {n : Name} {res : KnownEntry} :
      KtGet l n res → KtGet (.node e l r) (.o n) res
  | i {e : KnownEntry} {l r : KnownTrie} {n : Name} {res : KnownEntry} :
      KtGet r n res → KtGet (.node e l r) (.i n) res

inductive KtPut : KnownTrie → Name → KnownEntry → KnownTrie → Prop
  | nilHere {e : KnownEntry} : KtPut .nil .nil e (.node e .nil .nil)
  | nilO {n : Name} {e : KnownEntry} {l2 : KnownTrie} :
      KtPut .nil n e l2 → KtPut .nil (.o n) e (.node .absent l2 .nil)
  | nilI {n : Name} {e : KnownEntry} {r2 : KnownTrie} :
      KtPut .nil n e r2 → KtPut .nil (.i n) e (.node .absent .nil r2)
  | nodeHere {old : KnownEntry} {l r : KnownTrie} {e : KnownEntry} :
      KtPut (.node old l r) .nil e (.node e l r)
  | nodeO {old : KnownEntry} {l r : KnownTrie} {n : Name} {e : KnownEntry} {l2 : KnownTrie} :
      KtPut l n e l2 → KtPut (.node old l r) (.o n) e (.node old l2 r)
  | nodeI {old : KnownEntry} {l r : KnownTrie} {n : Name} {e : KnownEntry} {r2 : KnownTrie} :
      KtPut r n e r2 → KtPut (.node old l r) (.i n) e (.node old l r2)

def ktGetFn : KnownTrie → Name → KnownEntry
  | .nil, _ => .absent
  | .node e _ _, .nil => e
  | .node _ l _, .o n => ktGetFn l n
  | .node _ _ r, .i n => ktGetFn r n

def ktPutFn : KnownTrie → Name → KnownEntry → KnownTrie
  | .nil, .nil, e => .node e .nil .nil
  | .nil, .o n, e => .node .absent (ktPutFn .nil n e) .nil
  | .nil, .i n, e => .node .absent .nil (ktPutFn .nil n e)
  | .node _ l r, .nil, e => .node e l r
  | .node old l r, .o n, e => .node old (ktPutFn l n e) r
  | .node old l r, .i n, e => .node old l (ktPutFn r n e)

theorem ktGet_iff {kt : KnownTrie} {n : Name} {e : KnownEntry} :
    KtGet kt n e ↔ e = ktGetFn kt n := by
  constructor
  · intro h; induction h <;> simp [ktGetFn, *]
  · rintro rfl
    induction kt generalizing n with
    | nil => exact .nil
    | node e l r ihl ihr =>
      cases n with
      | nil => exact .here
      | o n => exact .o (ihl (n := n))
      | i n => exact .i (ihr (n := n))

theorem ktPut_iff {kt : KnownTrie} {n : Name} {e : KnownEntry} {kt' : KnownTrie} :
    KtPut kt n e kt' ↔ kt' = ktPutFn kt n e := by
  constructor
  · intro h; induction h <;> simp [ktPutFn, *]
  · rintro rfl
    induction n generalizing kt with
    | nil => cases kt <;> constructor
    | o n ih => cases kt with | nil => exact .nilO (ih (kt := .nil)) | node _ l _ => exact .nodeO (ih (kt := l))
    | i n ih => cases kt with | nil => exact .nilI (ih (kt := .nil)) | node _ _ r => exact .nodeI (ih (kt := r))

theorem ktGet_ktPut_eq {kt kt' : KnownTrie} {n : Name} {e : KnownEntry} (h : KtPut kt n e kt') :
    KtGet kt' n e := by
  rw [ktPut_iff] at h; subst h; rw [ktGet_iff]
  induction n generalizing kt with
  | nil => cases kt <;> rfl
  | o n ih => cases kt <;> simpa [ktPutFn, ktGetFn] using ih (kt := _)
  | i n ih => cases kt <;> simpa [ktPutFn, ktGetFn] using ih (kt := _)

theorem ktGet_ktPut_ne {kt kt' : KnownTrie} {n m : Name} {e e' : KnownEntry} (hne : n ≠ m)
    (hput : KtPut kt n e kt') (hget : KtGet kt m e') : KtGet kt' m e' := by
  rw [ktPut_iff] at hput; rw [ktGet_iff] at hget ⊢; subst hput; subst hget
  induction n generalizing kt m with
  | nil => cases kt <;> cases m with | nil => exact absurd rfl hne | o _ => rfl | i _ => rfl
  | o n ih =>
    cases kt with
    | nil =>
      cases m with
      | nil => rfl
      | o m => exact ih (kt := .nil) (m := m) (fun hm => hne (congrArg Name.o hm))
      | i _ => rfl
    | node old l r =>
      cases m with
      | nil => rfl
      | o m => exact ih (kt := l) (m := m) (fun hm => hne (congrArg Name.o hm))
      | i _ => rfl
  | i n ih =>
    cases kt with
    | nil =>
      cases m with
      | nil => rfl
      | o _ => rfl
      | i m => exact ih (kt := .nil) (m := m) (fun hm => hne (congrArg Name.i hm))
    | node old l r =>
      cases m with
      | nil => rfl
      | o _ => rfl
      | i m => exact ih (kt := r) (m := m) (fun hm => hne (congrArg Name.i hm))

/-! ## Section 3: Two-sorted de Bruijn operations and `tm.fv` short-circuits -/

/-- Total type shifting `tp.shift`. -/
def tpShift (c k : Nat) : Tp → Tp
  | .var i => .var (if i.toNat < c then i else UNat.ofNat (k + i.toNat))
  | .prop => .prop
  | .base i => .base i
  | .arr a b => .arr (tpShift c k a) (tpShift c k b)
  | .all a => .all (tpShift (c + 1) k a)

/-- Total type instantiation `tp.inst`. -/
def tpInst (d : Nat) (b : Tp) : Tp → Tp
  | .var i =>
    if i.toNat < d then .var i
    else if i.toNat = d then tpShift 0 d b
    else .var (UNat.ofNat (i.toNat - 1))
  | .prop => .prop
  | .base i => .base i
  | .arr x y => .arr (tpInst d b x) (tpInst d b y)
  | .all x => .all (tpInst (d + 1) b x)

/-- Total free type-variable predicate `tp.free`. -/
def tpFree (k : Nat) : Tp → Bool
  | .var i => i.toNat == k
  | .prop => false
  | .base _ => false
  | .arr a b => tpFree k a || tpFree k b
  | .all a => tpFree (k + 1) a

/-- Total plain-type formation `tp.plain`. -/
def tpPlain (d : Nat) : Tp → Bool
  | .var i => i.toNat < d
  | .prop => true
  | .base _ => true
  | .arr a b => tpPlain d a && tpPlain d b
  | .all _ => false

/-- Total free-variable upper bound `tm.fv`. -/
def tmFv : Tm → Nat
  | .db i => i.toNat + 1
  | .named _ => 0
  | .prim _ => 0
  | .app f x => max (tmFv f) (tmFv x)
  | .lam _ b => tmFv b - 1
  | .imp p q => max (tmFv p) (tmFv q)
  | .all _ b => tmFv b - 1
  | .typeApp f _ => tmFv f
  | .typeLam b => tmFv b
  | .typeAll b => tmFv b

/-- Total free type-variable upper bound on types and terms (used for closed definitions). -/
def tpFtv : Tp → Nat
  | .var i => i.toNat + 1
  | .prop => 0
  | .base _ => 0
  | .arr a b => max (tpFtv a) (tpFtv b)
  | .all a => tpFtv a - 1

def tmFtv : Tm → Nat
  | .db _ => 0
  | .named _ => 0
  | .prim _ => 0
  | .app f x => max (tmFtv f) (tmFtv x)
  | .lam a b => max (tpFtv a) (tmFtv b)
  | .imp p q => max (tmFtv p) (tmFtv q)
  | .all a b => max (tpFtv a) (tmFtv b)
  | .typeApp f a => max (tmFtv f) (tpFtv a)
  | .typeLam b => tmFtv b - 1
  | .typeAll b => tmFtv b - 1

/-- Total term shifting `tm.shift`. -/
def tmShift (c k : Nat) : Tm → Tm
  | .db i => .db (if i.toNat < c then i else UNat.ofNat (k + i.toNat))
  | .named n => .named n
  | .prim i => .prim i
  | .app f x => .app (tmShift c k f) (tmShift c k x)
  | .lam a b => .lam a (tmShift (c + 1) k b)
  | .imp p q => .imp (tmShift c k p) (tmShift c k q)
  | .all a b => .all a (tmShift (c + 1) k b)
  | .typeApp f a => .typeApp (tmShift c k f) a
  | .typeLam b => .typeLam (tmShift c k b)
  | .typeAll b => .typeAll (tmShift c k b)

/-- Total term instantiation `tm.inst`. -/
def tmInst (d : Nat) (n : Tm) : Tm → Tm
  | .db i =>
    if i.toNat < d then .db i
    else if i.toNat = d then tmShift 0 d n
    else .db (UNat.ofNat (i.toNat - 1))
  | .named k => .named k
  | .prim i => .prim i
  | .app f x => .app (tmInst d n f) (tmInst d n x)
  | .lam a b => .lam a (tmInst (d + 1) n b)
  | .imp p q => .imp (tmInst d n p) (tmInst d n q)
  | .all a b => .all a (tmInst (d + 1) n b)
  | .typeApp f a => .typeApp (tmInst d n f) a
  | .typeLam b => .typeLam (tmInst d n b)
  | .typeAll b => .typeAll (tmInst d n b)

/-- Total type shifting in terms `tm.tshift`. -/
def tmTShift (c k : Nat) : Tm → Tm
  | .db i => .db i
  | .named n => .named n
  | .prim i => .prim i
  | .app f x => .app (tmTShift c k f) (tmTShift c k x)
  | .lam a b => .lam (tpShift c k a) (tmTShift c k b)
  | .imp p q => .imp (tmTShift c k p) (tmTShift c k q)
  | .all a b => .all (tpShift c k a) (tmTShift c k b)
  | .typeApp f a => .typeApp (tmTShift c k f) (tpShift c k a)
  | .typeLam b => .typeLam (tmTShift (c + 1) k b)
  | .typeAll b => .typeAll (tmTShift (c + 1) k b)

/-- Total type instantiation in terms `tm.tinst`. -/
def tmTInst (d : Nat) (t : Tp) : Tm → Tm
  | .db i => .db i
  | .named n => .named n
  | .prim i => .prim i
  | .app f x => .app (tmTInst d t f) (tmTInst d t x)
  | .lam a b => .lam (tpInst d t a) (tmTInst d t b)
  | .imp p q => .imp (tmTInst d t p) (tmTInst d t q)
  | .all a b => .all (tpInst d t a) (tmTInst d t b)
  | .typeApp f a => .typeApp (tmTInst d t f) (tpInst d t a)
  | .typeLam b => .typeLam (tmTInst (d + 1) t b)
  | .typeAll b => .typeAll (tmTInst (d + 1) t b)

/-- Total free term-variable occurrence test `tm.free`. -/
def tmFree (k : Nat) : Tm → Bool
  | .db i => i.toNat == k
  | .named _ => false
  | .prim _ => false
  | .app f x => tmFree k f || tmFree k x
  | .lam _ b => tmFree (k + 1) b
  | .imp p q => tmFree k p || tmFree k q
  | .all _ b => tmFree (k + 1) b
  | .typeApp f _ => tmFree k f
  | .typeLam b => tmFree k b
  | .typeAll b => tmFree k b

/-- Total free type-variable occurrence test `tm.tfree`. -/
def tmTFree (k : Nat) : Tm → Bool
  | .db _ => false
  | .named _ => false
  | .prim _ => false
  | .app f x => tmTFree k f || tmTFree k x
  | .lam a b => tpFree k a || tmTFree k b
  | .imp p q => tmTFree k p || tmTFree k q
  | .all a b => tpFree k a || tmTFree k b
  | .typeApp f a => tmTFree k f || tpFree k a
  | .typeLam b => tmTFree (k + 1) b
  | .typeAll b => tmTFree (k + 1) b

/-! ### Module judgments for `tm.fv`, `tm.shift`, `tm.inst`, `tm.down`, `tm.tshift`, `tm.tinst`, `tm.tdown` -/

inductive TpShift : UNat → UNat → Tp → Tp → Prop
  | varLt {c k i : UNat} : NatCmp i c .lt → TpShift c k (.var i) (.var i)
  | varEq {c k i j : UNat} : NatCmp i c .eq → NatAdd k i j → TpShift c k (.var i) (.var j)
  | varGt {c k i j : UNat} : NatCmp i c .gt → NatAdd k i j → TpShift c k (.var i) (.var j)
  | prop {c k : UNat} : TpShift c k .prop .prop
  | base {c k i : UNat} : TpShift c k (.base i) (.base i)
  | arr {c k : UNat} {a b a2 b2 : Tp} :
      TpShift c k a a2 → TpShift c k b b2 → TpShift c k (.arr a b) (.arr a2 b2)
  | all {c k : UNat} {a a2 : Tp} : TpShift (.s c) k a a2 → TpShift c k (.all a) (.all a2)

inductive TpDown : UNat → Tp → Tp → Prop
  | varLt {c i : UNat} : NatCmp i c .lt → TpDown c (.var i) (.var i)
  | varGt {c j : UNat} : NatCmp (.s j) c .gt → TpDown c (.var (.s j)) (.var j)
  | prop {c : UNat} : TpDown c .prop .prop
  | base {c i : UNat} : TpDown c (.base i) (.base i)
  | arr {c : UNat} {a b a2 b2 : Tp} :
      TpDown c a a2 → TpDown c b b2 → TpDown c (.arr a b) (.arr a2 b2)
  | all {c : UNat} {a a2 : Tp} : TpDown (.s c) a a2 → TpDown c (.all a) (.all a2)

inductive TpInst : UNat → Tp → Tp → Tp → Prop
  | varLt {d i : UNat} {b : Tp} : NatCmp i d .lt → TpInst d b (.var i) (.var i)
  | varEq {d i : UNat} {b r : Tp} :
      NatCmp i d .eq → TpShift .z d b r → TpInst d b (.var i) r
  | varGt {d j : UNat} {b : Tp} : NatCmp (.s j) d .gt → TpInst d b (.var (.s j)) (.var j)
  | prop {d : UNat} {b : Tp} : TpInst d b .prop .prop
  | base {d i : UNat} {b : Tp} : TpInst d b (.base i) (.base i)
  | arr {d : UNat} {b x y x2 y2 : Tp} :
      TpInst d b x x2 → TpInst d b y y2 → TpInst d b (.arr x y) (.arr x2 y2)
  | all {d : UNat} {b x x2 : Tp} : TpInst (.s d) b x x2 → TpInst d b (.all x) (.all x2)

inductive TpPlain : UNat → Tp → MBool → Prop
  | varLt {d i : UNat} : NatCmp i d .lt → TpPlain d (.var i) .t
  | varEq {d i : UNat} : NatCmp i d .eq → TpPlain d (.var i) .f
  | varGt {d i : UNat} : NatCmp i d .gt → TpPlain d (.var i) .f
  | prop {d : UNat} : TpPlain d .prop .t
  | base {d i : UNat} : TpPlain d (.base i) .t
  | arr {d : UNat} {a b : Tp} {x y r : MBool} :
      TpPlain d a x → TpPlain d b y → BoolAnd x y r → TpPlain d (.arr a b) r
  | all {d : UNat} {a : Tp} : TpPlain d (.all a) .f

inductive TpFree : UNat → Tp → MBool → Prop
  | var {k i : UNat} {r : MBool} : NatEq i k r → TpFree k (.var i) r
  | prop {k : UNat} : TpFree k .prop .f
  | base {k i : UNat} : TpFree k (.base i) .f
  | arr {k : UNat} {a b : Tp} {x y r : MBool} :
      TpFree k a x → TpFree k b y → BoolOr x y r → TpFree k (.arr a b) r
  | all {k : UNat} {a : Tp} {r : MBool} : TpFree (.s k) a r → TpFree k (.all a) r

inductive TmFv : Tm → UNat → Prop
  | db {i : UNat} : TmFv (.db i) (.s i)
  | named {n : Name} : TmFv (.named n) .z
  | prim {i : UNat} : TmFv (.prim i) .z
  | app {f x : Tm} {a b r : UNat} : TmFv f a → TmFv x b → NatMax a b r → TmFv (.app f x) r
  | lam {a : Tp} {b : Tm} {n r : UNat} : TmFv b n → NatPred0 n r → TmFv (.lam a b) r
  | imp {p q : Tm} {a b r : UNat} : TmFv p a → TmFv q b → NatMax a b r → TmFv (.imp p q) r
  | all {a : Tp} {b : Tm} {n r : UNat} : TmFv b n → NatPred0 n r → TmFv (.all a b) r
  | tapp {f : Tm} {a : Tp} {r : UNat} : TmFv f r → TmFv (.typeApp f a) r
  | tlam {b : Tm} {r : UNat} : TmFv b r → TmFv (.typeLam b) r
  | tall {b : Tm} {r : UNat} : TmFv b r → TmFv (.typeAll b) r

mutual
inductive TmShift : UNat → UNat → Tm → Tm → Prop
  | zero {c : UNat} {m : Tm} : TmShift c .z m m
  | pos {c k fv : UNat} {m r : Tm} {o : Cmp} :
      TmFv m fv → NatCmp c fv o → TmShiftGo o c (.s k) m r → TmShift c (.s k) m r

inductive TmShiftGo : Cmp → UNat → UNat → Tm → Tm → Prop
  | eq {c k : UNat} {m : Tm} : TmShiftGo .eq c k m m
  | gt {c k : UNat} {m : Tm} : TmShiftGo .gt c k m m
  | lt {c k : UNat} {m r : Tm} : TmShiftRec c k m r → TmShiftGo .lt c k m r

inductive TmShiftRec : UNat → UNat → Tm → Tm → Prop
  | dbLt {c k i : UNat} : NatCmp i c .lt → TmShiftRec c k (.db i) (.db i)
  | dbEq {c k i j : UNat} : NatCmp i c .eq → NatAdd k i j → TmShiftRec c k (.db i) (.db j)
  | dbGt {c k i j : UNat} : NatCmp i c .gt → NatAdd k i j → TmShiftRec c k (.db i) (.db j)
  | named {c k : UNat} {n : Name} : TmShiftRec c k (.named n) (.named n)
  | prim {c k i : UNat} : TmShiftRec c k (.prim i) (.prim i)
  | app {c k : UNat} {f x f2 x2 : Tm} :
      TmShift c k f f2 → TmShift c k x x2 → TmShiftRec c k (.app f x) (.app f2 x2)
  | lam {c k : UNat} {a : Tp} {b b2 : Tm} :
      TmShift (.s c) k b b2 → TmShiftRec c k (.lam a b) (.lam a b2)
  | imp {c k : UNat} {p q p2 q2 : Tm} :
      TmShift c k p p2 → TmShift c k q q2 → TmShiftRec c k (.imp p q) (.imp p2 q2)
  | all {c k : UNat} {a : Tp} {b b2 : Tm} :
      TmShift (.s c) k b b2 → TmShiftRec c k (.all a b) (.all a b2)
  | tapp {c k : UNat} {f f2 : Tm} {a : Tp} :
      TmShift c k f f2 → TmShiftRec c k (.typeApp f a) (.typeApp f2 a)
  | tlam {c k : UNat} {b b2 : Tm} :
      TmShift c k b b2 → TmShiftRec c k (.typeLam b) (.typeLam b2)
  | tall {c k : UNat} {b b2 : Tm} :
      TmShift c k b b2 → TmShiftRec c k (.typeAll b) (.typeAll b2)
end

inductive TmDown : UNat → Tm → Tm → Prop
  | dbLt {c i : UNat} : NatCmp i c .lt → TmDown c (.db i) (.db i)
  | dbGt {c j : UNat} : NatCmp (.s j) c .gt → TmDown c (.db (.s j)) (.db j)
  | named {c : UNat} {n : Name} : TmDown c (.named n) (.named n)
  | prim {c i : UNat} : TmDown c (.prim i) (.prim i)
  | app {c : UNat} {f x f2 x2 : Tm} :
      TmDown c f f2 → TmDown c x x2 → TmDown c (.app f x) (.app f2 x2)
  | lam {c : UNat} {a : Tp} {b b2 : Tm} :
      TmDown (.s c) b b2 → TmDown c (.lam a b) (.lam a b2)
  | imp {c : UNat} {p q p2 q2 : Tm} :
      TmDown c p p2 → TmDown c q q2 → TmDown c (.imp p q) (.imp p2 q2)
  | all {c : UNat} {a : Tp} {b b2 : Tm} :
      TmDown (.s c) b b2 → TmDown c (.all a b) (.all a b2)
  | tapp {c : UNat} {f f2 : Tm} {a : Tp} :
      TmDown c f f2 → TmDown c (.typeApp f a) (.typeApp f2 a)
  | tlam {c : UNat} {b b2 : Tm} : TmDown c b b2 → TmDown c (.typeLam b) (.typeLam b2)
  | tall {c : UNat} {b b2 : Tm} : TmDown c b b2 → TmDown c (.typeAll b) (.typeAll b2)

mutual
inductive TmInst : UNat → Tm → Tm → Tm → Prop
  | entry {d fv : UNat} {n m r : Tm} {o : Cmp} :
      TmFv m fv → NatCmp d fv o → TmInstGo o d n m r → TmInst d n m r

inductive TmInstGo : Cmp → UNat → Tm → Tm → Tm → Prop
  | eq {d : UNat} {n m : Tm} : TmInstGo .eq d n m m
  | gt {d : UNat} {n m : Tm} : TmInstGo .gt d n m m
  | lt {d : UNat} {n m r : Tm} : TmInstRec d n m r → TmInstGo .lt d n m r

inductive TmInstRec : UNat → Tm → Tm → Tm → Prop
  | dbLt {d i : UNat} {n : Tm} : NatCmp i d .lt → TmInstRec d n (.db i) (.db i)
  | dbEq {d i : UNat} {n r : Tm} :
      NatCmp i d .eq → TmShift .z d n r → TmInstRec d n (.db i) r
  | dbGt {d j : UNat} {n : Tm} : NatCmp (.s j) d .gt → TmInstRec d n (.db (.s j)) (.db j)
  | named {d : UNat} {n : Tm} {k : Name} : TmInstRec d n (.named k) (.named k)
  | prim {d i : UNat} {n : Tm} : TmInstRec d n (.prim i) (.prim i)
  | app {d : UNat} {n f x f2 x2 : Tm} :
      TmInst d n f f2 → TmInst d n x x2 → TmInstRec d n (.app f x) (.app f2 x2)
  | lam {d : UNat} {n : Tm} {a : Tp} {b b2 : Tm} :
      TmInst (.s d) n b b2 → TmInstRec d n (.lam a b) (.lam a b2)
  | imp {d : UNat} {n p q p2 q2 : Tm} :
      TmInst d n p p2 → TmInst d n q q2 → TmInstRec d n (.imp p q) (.imp p2 q2)
  | all {d : UNat} {n : Tm} {a : Tp} {b b2 : Tm} :
      TmInst (.s d) n b b2 → TmInstRec d n (.all a b) (.all a b2)
  | tapp {d : UNat} {n f f2 : Tm} {a : Tp} :
      TmInst d n f f2 → TmInstRec d n (.typeApp f a) (.typeApp f2 a)
  | tlam {d : UNat} {n b b2 : Tm} :
      TmInst d n b b2 → TmInstRec d n (.typeLam b) (.typeLam b2)
  | tall {d : UNat} {n b b2 : Tm} :
      TmInst d n b b2 → TmInstRec d n (.typeAll b) (.typeAll b2)
end

mutual
inductive TmTShift : UNat → UNat → Tm → Tm → Prop
  | zero {c : UNat} {m : Tm} : TmTShift c .z m m
  | pos {c k : UNat} {m r : Tm} : TmTShiftRec c (.s k) m r → TmTShift c (.s k) m r

inductive TmTShiftRec : UNat → UNat → Tm → Tm → Prop
  | db {c k i : UNat} : TmTShiftRec c k (.db i) (.db i)
  | named {c k : UNat} {n : Name} : TmTShiftRec c k (.named n) (.named n)
  | prim {c k i : UNat} : TmTShiftRec c k (.prim i) (.prim i)
  | app {c k : UNat} {f x f2 x2 : Tm} :
      TmTShift c k f f2 → TmTShift c k x x2 → TmTShiftRec c k (.app f x) (.app f2 x2)
  | lam {c k : UNat} {a a2 : Tp} {b b2 : Tm} :
      TpShift c k a a2 → TmTShift c k b b2 → TmTShiftRec c k (.lam a b) (.lam a2 b2)
  | imp {c k : UNat} {p q p2 q2 : Tm} :
      TmTShift c k p p2 → TmTShift c k q q2 → TmTShiftRec c k (.imp p q) (.imp p2 q2)
  | all {c k : UNat} {a a2 : Tp} {b b2 : Tm} :
      TpShift c k a a2 → TmTShift c k b b2 → TmTShiftRec c k (.all a b) (.all a2 b2)
  | tapp {c k : UNat} {f f2 : Tm} {a a2 : Tp} :
      TmTShift c k f f2 → TpShift c k a a2 → TmTShiftRec c k (.typeApp f a) (.typeApp f2 a2)
  | tlam {c k : UNat} {b b2 : Tm} :
      TmTShift (.s c) k b b2 → TmTShiftRec c k (.typeLam b) (.typeLam b2)
  | tall {c k : UNat} {b b2 : Tm} :
      TmTShift (.s c) k b b2 → TmTShiftRec c k (.typeAll b) (.typeAll b2)
end

inductive TmTDown : UNat → Tm → Tm → Prop
  | db {c i : UNat} : TmTDown c (.db i) (.db i)
  | named {c : UNat} {n : Name} : TmTDown c (.named n) (.named n)
  | prim {c i : UNat} : TmTDown c (.prim i) (.prim i)
  | app {c : UNat} {f x f2 x2 : Tm} :
      TmTDown c f f2 → TmTDown c x x2 → TmTDown c (.app f x) (.app f2 x2)
  | lam {c : UNat} {a a2 : Tp} {b b2 : Tm} :
      TpDown c a a2 → TmTDown c b b2 → TmTDown c (.lam a b) (.lam a2 b2)
  | imp {c : UNat} {p q p2 q2 : Tm} :
      TmTDown c p p2 → TmTDown c q q2 → TmTDown c (.imp p q) (.imp p2 q2)
  | all {c : UNat} {a a2 : Tp} {b b2 : Tm} :
      TpDown c a a2 → TmTDown c b b2 → TmTDown c (.all a b) (.all a2 b2)
  | tapp {c : UNat} {f f2 : Tm} {a a2 : Tp} :
      TmTDown c f f2 → TpDown c a a2 → TmTDown c (.typeApp f a) (.typeApp f2 a2)
  | tlam {c : UNat} {b b2 : Tm} : TmTDown (.s c) b b2 → TmTDown c (.typeLam b) (.typeLam b2)
  | tall {c : UNat} {b b2 : Tm} : TmTDown (.s c) b b2 → TmTDown c (.typeAll b) (.typeAll b2)

inductive TmTInst : UNat → Tp → Tm → Tm → Prop
  | db {d i : UNat} {t : Tp} : TmTInst d t (.db i) (.db i)
  | named {d : UNat} {t : Tp} {n : Name} : TmTInst d t (.named n) (.named n)
  | prim {d i : UNat} {t : Tp} : TmTInst d t (.prim i) (.prim i)
  | app {d : UNat} {t : Tp} {f x f2 x2 : Tm} :
      TmTInst d t f f2 → TmTInst d t x x2 → TmTInst d t (.app f x) (.app f2 x2)
  | lam {d : UNat} {t a a2 : Tp} {b b2 : Tm} :
      TpInst d t a a2 → TmTInst d t b b2 → TmTInst d t (.lam a b) (.lam a2 b2)
  | imp {d : UNat} {t : Tp} {p q p2 q2 : Tm} :
      TmTInst d t p p2 → TmTInst d t q q2 → TmTInst d t (.imp p q) (.imp p2 q2)
  | all {d : UNat} {t a a2 : Tp} {b b2 : Tm} :
      TpInst d t a a2 → TmTInst d t b b2 → TmTInst d t (.all a b) (.all a2 b2)
  | tapp {d : UNat} {t a a2 : Tp} {f f2 : Tm} :
      TmTInst d t f f2 → TpInst d t a a2 → TmTInst d t (.typeApp f a) (.typeApp f2 a2)
  | tlam {d : UNat} {t : Tp} {b b2 : Tm} :
      TmTInst (.s d) t b b2 → TmTInst d t (.typeLam b) (.typeLam b2)
  | tall {d : UNat} {t : Tp} {b b2 : Tm} :
      TmTInst (.s d) t b b2 → TmTInst d t (.typeAll b) (.typeAll b2)

inductive TmFree : UNat → Tm → MBool → Prop
  | db {k i : UNat} {r : MBool} : NatEq i k r → TmFree k (.db i) r
  | named {k : UNat} {n : Name} : TmFree k (.named n) .f
  | prim {k i : UNat} : TmFree k (.prim i) .f
  | app {k : UNat} {f x : Tm} {a b r : MBool} :
      TmFree k f a → TmFree k x b → BoolOr a b r → TmFree k (.app f x) r
  | lam {k : UNat} {a : Tp} {b : Tm} {r : MBool} : TmFree (.s k) b r → TmFree k (.lam a b) r
  | imp {k : UNat} {p q : Tm} {a b r : MBool} :
      TmFree k p a → TmFree k q b → BoolOr a b r → TmFree k (.imp p q) r
  | all {k : UNat} {a : Tp} {b : Tm} {r : MBool} : TmFree (.s k) b r → TmFree k (.all a b) r
  | tapp {k : UNat} {f : Tm} {a : Tp} {r : MBool} : TmFree k f r → TmFree k (.typeApp f a) r
  | tlam {k : UNat} {b : Tm} {r : MBool} : TmFree k b r → TmFree k (.typeLam b) r
  | tall {k : UNat} {b : Tm} {r : MBool} : TmFree k b r → TmFree k (.typeAll b) r

inductive TmTFree : UNat → Tm → MBool → Prop
  | db {k i : UNat} : TmTFree k (.db i) .f
  | named {k : UNat} {n : Name} : TmTFree k (.named n) .f
  | prim {k i : UNat} : TmTFree k (.prim i) .f
  | app {k : UNat} {f x : Tm} {a b r : MBool} :
      TmTFree k f a → TmTFree k x b → BoolOr a b r → TmTFree k (.app f x) r
  | lam {k : UNat} {a : Tp} {b : Tm} {x y r : MBool} :
      TpFree k a x → TmTFree k b y → BoolOr x y r → TmTFree k (.lam a b) r
  | imp {k : UNat} {p q : Tm} {a b r : MBool} :
      TmTFree k p a → TmTFree k q b → BoolOr a b r → TmTFree k (.imp p q) r
  | all {k : UNat} {a : Tp} {b : Tm} {x y r : MBool} :
      TpFree k a x → TmTFree k b y → BoolOr x y r → TmTFree k (.all a b) r
  | tapp {k : UNat} {f : Tm} {a : Tp} {x y r : MBool} :
      TmTFree k f x → TpFree k a y → BoolOr x y r → TmTFree k (.typeApp f a) r
  | tlam {k : UNat} {b : Tm} {r : MBool} : TmTFree (.s k) b r → TmTFree k (.typeLam b) r
  | tall {k : UNat} {b : Tm} {r : MBool} : TmTFree (.s k) b r → TmTFree k (.typeAll b) r

/-! ### Exact equivalence between judgments and total functions, including `tm.fv` short-circuits -/

theorem tpShift_zero (c : Nat) (a : Tp) : tpShift c 0 a = a := by
  induction a generalizing c with
  | var i => simp [tpShift, UNat.ofNat_toNat]
  | prop => rfl
  | base i => rfl
  | arr a b iha ihb => simp [tpShift, iha, ihb]
  | all a ih => simp [tpShift, ih]

theorem tmShift_zero (c : Nat) (m : Tm) : tmShift c 0 m = m := by
  induction m generalizing c with
  | db i => simp [tmShift, UNat.ofNat_toNat]
  | named _ => rfl
  | prim _ => rfl
  | app f x ihf ihx => simp [tmShift, ihf, ihx]
  | lam a b ih => simp [tmShift, ih]
  | imp p q ihp ihq => simp [tmShift, ihp, ihq]
  | all a b ih => simp [tmShift, ih]
  | typeApp f a ih => simp [tmShift, ih]
  | typeLam b ih => simp [tmShift, ih]
  | typeAll b ih => simp [tmShift, ih]

theorem tmTShift_zero (c : Nat) (m : Tm) : tmTShift c 0 m = m := by
  induction m generalizing c with
  | db _ => rfl
  | named _ => rfl
  | prim _ => rfl
  | app f x ihf ihx => simp [tmTShift, ihf, ihx]
  | lam a b ih => simp [tmTShift, tpShift_zero, ih]
  | imp p q ihp ihq => simp [tmTShift, ihp, ihq]
  | all a b ih => simp [tmTShift, tpShift_zero, ih]
  | typeApp f a ih => simp [tmTShift, tpShift_zero, ih]
  | typeLam b ih => simp [tmTShift, ih]
  | typeAll b ih => simp [tmTShift, ih]

/-- **`tm.fv` short-circuit for shifting**: when `tmFv m ≤ c`, shifting at cutoff `c` is a no-op. -/
theorem tmShift_fv_noop {c k : Nat} {m : Tm} (h : tmFv m ≤ c) : tmShift c k m = m := by
  induction m generalizing c with
  | db i =>
    simp only [tmFv] at h
    have hlt : i.toNat < c := by omega
    simp [tmShift, hlt]
  | named _ => rfl
  | prim _ => rfl
  | app f x ihf ihx =>
    simp only [tmFv, Nat.max_le] at h
    simp [tmShift, ihf h.1, ihx h.2]
  | lam a b ih =>
    simp only [tmFv] at h
    simp [tmShift, ih (c := c + 1) (by omega)]
  | imp p q ihp ihq =>
    simp only [tmFv, Nat.max_le] at h
    simp [tmShift, ihp h.1, ihq h.2]
  | all a b ih =>
    simp only [tmFv] at h
    simp [tmShift, ih (c := c + 1) (by omega)]
  | typeApp f a ih => exact congrArg (fun u => Tm.typeApp u a) (ih h)
  | typeLam b ih => exact congrArg Tm.typeLam (ih h)
  | typeAll b ih => exact congrArg Tm.typeAll (ih h)

/-- **`tm.fv` short-circuit for instantiation**: when `tmFv m ≤ d`, instantiating at depth `d` is a no-op. -/
theorem tmInst_fv_noop {d : Nat} {n m : Tm} (h : tmFv m ≤ d) : tmInst d n m = m := by
  induction m generalizing d with
  | db i =>
    simp only [tmFv] at h
    have hlt : i.toNat < d := by omega
    simp [tmInst, hlt]
  | named _ => rfl
  | prim _ => rfl
  | app f x ihf ihx =>
    simp only [tmFv, Nat.max_le] at h
    simp [tmInst, ihf h.1, ihx h.2]
  | lam a b ih =>
    simp only [tmFv] at h
    simp [tmInst, ih (d := d + 1) (by omega)]
  | imp p q ihp ihq =>
    simp only [tmFv, Nat.max_le] at h
    simp [tmInst, ihp h.1, ihq h.2]
  | all a b ih =>
    simp only [tmFv] at h
    simp [tmInst, ih (d := d + 1) (by omega)]
  | typeApp f a ih => exact congrArg (fun u => Tm.typeApp u a) (ih h)
  | typeLam b ih => exact congrArg Tm.typeLam (ih h)
  | typeAll b ih => exact congrArg Tm.typeAll (ih h)

theorem tpShift_ftv_noop {c k : Nat} {a : Tp} (h : tpFtv a ≤ c) : tpShift c k a = a := by
  induction a generalizing c with
  | var i =>
    simp only [tpFtv] at h
    have hlt : i.toNat < c := by omega
    simp [tpShift, hlt]
  | prop => rfl
  | base _ => rfl
  | arr x y ihx ihy =>
    simp only [tpFtv, Nat.max_le] at h
    simp [tpShift, ihx h.1, ihy h.2]
  | all x ih =>
    simp only [tpFtv] at h
    simp [tpShift, ih (c := c + 1) (by omega)]

theorem tpInst_ftv_noop {d : Nat} {b a : Tp} (h : tpFtv a ≤ d) : tpInst d b a = a := by
  induction a generalizing d with
  | var i =>
    simp only [tpFtv] at h
    have hlt : i.toNat < d := by omega
    simp [tpInst, hlt]
  | prop => rfl
  | base _ => rfl
  | arr x y ihx ihy =>
    simp only [tpFtv, Nat.max_le] at h
    simp [tpInst, ihx h.1, ihy h.2]
  | all x ih =>
    simp only [tpFtv] at h
    simp [tpInst, ih (d := d + 1) (by omega)]

theorem tmTShift_ftv_noop {c k : Nat} {m : Tm} (h : tmFtv m ≤ c) : tmTShift c k m = m := by
  induction m generalizing c with
  | db _ => rfl
  | named _ => rfl
  | prim _ => rfl
  | app f x ihf ihx =>
    simp only [tmFtv, Nat.max_le] at h
    simp [tmTShift, ihf h.1, ihx h.2]
  | lam a b ih =>
    simp only [tmFtv, Nat.max_le] at h
    simp [tmTShift, tpShift_ftv_noop h.1, ih h.2]
  | imp p q ihp ihq =>
    simp only [tmFtv, Nat.max_le] at h
    simp [tmTShift, ihp h.1, ihq h.2]
  | all a b ih =>
    simp only [tmFtv, Nat.max_le] at h
    simp [tmTShift, tpShift_ftv_noop h.1, ih h.2]
  | typeApp f a ih =>
    simp only [tmFtv, Nat.max_le] at h
    simp [tmTShift, ih h.1, tpShift_ftv_noop h.2]
  | typeLam b ih =>
    simp only [tmFtv] at h
    simp [tmTShift, ih (c := c + 1) (by omega)]
  | typeAll b ih =>
    simp only [tmFtv] at h
    simp [tmTShift, ih (c := c + 1) (by omega)]

theorem tmTInst_ftv_noop {d : Nat} {t : Tp} {m : Tm} (h : tmFtv m ≤ d) : tmTInst d t m = m := by
  induction m generalizing d with
  | db _ => rfl
  | named _ => rfl
  | prim _ => rfl
  | app f x ihf ihx =>
    simp only [tmFtv, Nat.max_le] at h
    simp [tmTInst, ihf h.1, ihx h.2]
  | lam a b ih =>
    simp only [tmFtv, Nat.max_le] at h
    simp [tmTInst, tpInst_ftv_noop h.1, ih h.2]
  | imp p q ihp ihq =>
    simp only [tmFtv, Nat.max_le] at h
    simp [tmTInst, ihp h.1, ihq h.2]
  | all a b ih =>
    simp only [tmFtv, Nat.max_le] at h
    simp [tmTInst, tpInst_ftv_noop h.1, ih h.2]
  | typeApp f a ih =>
    simp only [tmFtv, Nat.max_le] at h
    simp [tmTInst, ih h.1, tpInst_ftv_noop h.2]
  | typeLam b ih =>
    simp only [tmFtv] at h
    simp [tmTInst, ih (d := d + 1) (by omega)]
  | typeAll b ih =>
    simp only [tmFtv] at h
    simp [tmTInst, ih (d := d + 1) (by omega)]

theorem tmFv_iff {m : Tm} {n : UNat} : TmFv m n ↔ n = UNat.ofNat (tmFv m) := by
  constructor
  · intro h
    induction h with
    | db => simp [tmFv, UNat.ofNat_toNat]
    | named => rfl
    | prim => rfl
    | app _ _ hmax ihf ihx =>
      rw [natMax_iff.mp hmax, ihf, ihx, UNat.toNat_ofNat, UNat.toNat_ofNat]; rfl
    | lam _ hpred ih =>
      rw [natPred0_iff.mp hpred, ih, UNat.toNat_ofNat]; rfl
    | imp _ _ hmax ihp ihq =>
      rw [natMax_iff.mp hmax, ihp, ihq, UNat.toNat_ofNat, UNat.toNat_ofNat]; rfl
    | all _ hpred ih =>
      rw [natPred0_iff.mp hpred, ih, UNat.toNat_ofNat]; rfl
    | tapp _ ih => exact ih
    | tlam _ ih => exact ih
    | tall _ ih => exact ih
  · rintro rfl
    induction m with
    | db i => simpa [tmFv, UNat.ofNat_toNat] using (TmFv.db (i := i))
    | named n => exact .named
    | prim i => exact .prim
    | app f x ihf ihx =>
      exact .app ihf ihx (natMax_iff.mpr (by rw [UNat.toNat_ofNat, UNat.toNat_ofNat]; rfl))
    | lam a b ih =>
      exact .lam ih (natPred0_iff.mpr (by rw [UNat.toNat_ofNat]; rfl))
    | imp p q ihp ihq =>
      exact .imp ihp ihq (natMax_iff.mpr (by rw [UNat.toNat_ofNat, UNat.toNat_ofNat]; rfl))
    | all a b ih =>
      exact .all ih (natPred0_iff.mpr (by rw [UNat.toNat_ofNat]; rfl))
    | typeApp f a ih => exact .tapp ih
    | typeLam b ih => exact .tlam ih
    | typeAll b ih => exact .tall ih

private theorem natCmp_lt_iff {a b : UNat} : NatCmp a b .lt ↔ a.toNat < b.toNat := by
  rw [natCmp_iff, cmpOfOrdering_compare]
  by_cases h₁ : a.toNat < b.toNat
  · simp [h₁]
  · by_cases h₂ : a.toNat = b.toNat <;> simp [h₁, h₂]

private theorem natCmp_gt_iff {a b : UNat} : NatCmp a b .gt ↔ b.toNat < a.toNat := by
  rw [natCmp_iff, cmpOfOrdering_compare]
  by_cases h₁ : a.toNat < b.toNat
  · simp [h₁]; omega
  · by_cases h₂ : a.toNat = b.toNat
    · simp [h₂]
    · simp [h₁, h₂]; omega

theorem tpShift_iff {c k : UNat} {a r : Tp} :
    TpShift c k a r ↔ r = tpShift c.toNat k.toNat a := by
  constructor
  · intro h
    induction h with
    | varLt hlt =>
      have hlt' := natCmp_lt_iff.mp hlt
      simp [tpShift, hlt']
    | @varEq c k i j heq hadd =>
      have heq' : i.toNat = c.toNat := congrArg UNat.toNat (natCmp_eq_iff.mp heq)
      have hnot : ¬ i.toNat < c.toNat := by omega
      rw [natAdd_iff.mp hadd]; simp [tpShift, hnot]
    | @varGt c k i j hgt hadd =>
      have hgt' : c.toNat < i.toNat := natCmp_gt_iff.mp hgt
      have hnot : ¬ i.toNat < c.toNat := by omega
      rw [natAdd_iff.mp hadd]; simp [tpShift, hnot]
    | prop => rfl
    | base => rfl
    | arr _ _ ih₁ ih₂ => simp [tpShift, ih₁, ih₂]
    | all _ ih => simpa [tpShift, UNat.toNat_s] using congrArg Tp.all ih
  · rintro rfl
    induction a generalizing c with
    | var i =>
      by_cases hlt : i.toNat < c.toNat
      · simp only [tpShift, ite_eq_left hlt]
        exact .varLt (natCmp_lt_iff.mpr hlt)
      · simp only [tpShift, ite_eq_right hlt]
        by_cases heq : i.toNat = c.toNat
        · exact .varEq (natCmp_eq_iff.mpr (UNat.toNat_injective heq)) (natAdd_iff.mpr rfl)
        · exact .varGt (natCmp_gt_iff.mpr (by omega)) (natAdd_iff.mpr rfl)
    | prop => exact .prop
    | base i => exact .base
    | arr a b iha ihb => exact .arr (iha (c := c)) (ihb (c := c))
    | all a ih => exact .all (by simpa [UNat.toNat_s] using ih (c := .s c))

theorem tpInst_iff {d : UNat} {b a r : Tp} :
    TpInst d b a r ↔ r = tpInst d.toNat b a := by
  constructor
  · intro h
    induction h with
    | varLt hlt =>
      have hlt' := natCmp_lt_iff.mp hlt
      simp [tpInst, hlt']
    | @varEq d i b r heq hsh =>
      have heq' : i.toNat = d.toNat := congrArg UNat.toNat (natCmp_eq_iff.mp heq)
      rw [tpShift_iff.mp hsh]; simp [tpInst, heq']
    | @varGt d j b hgt =>
      have hgt' : d.toNat < (UNat.s j).toNat := natCmp_gt_iff.mp hgt
      simp only [UNat.toNat_s] at hgt'
      have h1 : ¬ j.toNat + 1 < d.toNat := by omega
      have h2 : ¬ j.toNat + 1 = d.toNat := by omega
      simp [tpInst, UNat.toNat_s, h1, h2, UNat.ofNat_toNat]
    | prop => rfl
    | base => rfl
    | arr _ _ ih₁ ih₂ => simp [tpInst, ih₁, ih₂]
    | all _ ih => simpa [tpInst, UNat.toNat_s] using congrArg Tp.all ih
  · rintro rfl
    induction a generalizing d with
    | var i =>
      by_cases hlt : i.toNat < d.toNat
      · simp only [tpInst, ite_eq_left hlt]
        exact .varLt (natCmp_lt_iff.mpr hlt)
      · by_cases heq : i.toNat = d.toNat
        · simp only [tpInst, ite_eq_right hlt, ite_eq_left heq]
          exact .varEq (natCmp_eq_iff.mpr (UNat.toNat_injective heq)) (tpShift_iff.mpr rfl)
        · simp only [tpInst, ite_eq_right hlt, ite_eq_right heq]
          cases i with
          | z => simp at hlt heq; omega
          | s j =>
            simp only [UNat.toNat_s, Nat.add_sub_cancel, UNat.ofNat_toNat]
            simp only [UNat.toNat_s] at hlt heq
            exact .varGt (natCmp_gt_iff.mpr (by rw [UNat.toNat_s]; omega))
    | prop => exact .prop
    | base i => exact .base
    | arr x y ihx ihy => exact .arr (ihx (d := d)) (ihy (d := d))
    | all x ih => exact .all (by simpa [UNat.toNat_s] using ih (d := .s d))

mutual
theorem tmShift_sound_aux : ∀ {c k : UNat} {m r : Tm},
    TmShift c k m r → r = tmShift c.toNat k.toNat m
  | c, .z, m, _, .zero => (tmShift_zero c.toNat m).symm
  | c, .s k, m, r, .pos hfv hcmp hgo => by
    have hfv' := tmFv_iff.mp hfv
    subst hfv'
    exact tmShiftGo_sound_aux hcmp hgo

theorem tmShiftGo_sound_aux : ∀ {o : Cmp} {c k : UNat} {m r : Tm},
    NatCmp c (UNat.ofNat (tmFv m)) o → TmShiftGo o c k m r → r = tmShift c.toNat k.toNat m
  | .eq, c, _, m, _, hcmp, .eq => by
    have heq := congrArg UNat.toNat (natCmp_eq_iff.mp hcmp)
    rw [UNat.toNat_ofNat] at heq
    exact (tmShift_fv_noop (by omega)).symm
  | .gt, c, _, m, _, hcmp, .gt => by
    have hgt := natCmp_gt_iff.mp hcmp
    rw [UNat.toNat_ofNat] at hgt
    exact (tmShift_fv_noop (by omega)).symm
  | .lt, _, _, _, _, _, .lt hrec => tmShiftRec_sound_aux hrec

theorem tmShiftRec_sound_aux : ∀ {c k : UNat} {m r : Tm},
    TmShiftRec c k m r → r = tmShift c.toNat k.toNat m
  | c, k, .db i, _, .dbLt hlt => by
    have h := natCmp_lt_iff.mp hlt; simp [tmShift, h]
  | c, k, .db i, _, .dbEq heq hadd => by
    have h := congrArg UNat.toNat (natCmp_eq_iff.mp heq)
    have hnot : ¬ i.toNat < c.toNat := by omega
    rw [natAdd_iff.mp hadd]; simp [tmShift, hnot]
  | c, k, .db i, _, .dbGt hgt hadd => by
    have h := natCmp_gt_iff.mp hgt
    have hnot : ¬ i.toNat < c.toNat := by omega
    rw [natAdd_iff.mp hadd]; simp [tmShift, hnot]
  | _, _, .named _, _, .named => rfl
  | _, _, .prim _, _, .prim => rfl
  | c, k, .app f x, _, .app hf hx => by
    simp [tmShift, tmShift_sound_aux hf, tmShift_sound_aux hx]
  | c, k, .lam a b, _, .lam hb => by
    simpa [tmShift, UNat.toNat_s] using congrArg (Tm.lam a) (tmShift_sound_aux hb)
  | c, k, .imp p q, _, .imp hp hq => by
    simp [tmShift, tmShift_sound_aux hp, tmShift_sound_aux hq]
  | c, k, .all a b, _, .all hb => by
    simpa [tmShift, UNat.toNat_s] using congrArg (Tm.all a) (tmShift_sound_aux hb)
  | c, k, .typeApp f a, _, .tapp hf => by
    simp [tmShift, tmShift_sound_aux hf]
  | c, k, .typeLam b, _, .tlam hb => by
    simp [tmShift, tmShift_sound_aux hb]
  | c, k, .typeAll b, _, .tall hb => by
    simp [tmShift, tmShift_sound_aux hb]
end

theorem tmShift_complete : ∀ (m : Tm) (c k : UNat), TmShift c k m (tmShift c.toNat k.toNat m) := by
  intro m
  induction m with
  | db i =>
    intro c k
    cases k with
    | z => simpa [tmShift_zero] using (TmShift.zero (c := c) (m := .db i))
    | s k =>
      by_cases hlt : c.toNat < tmFv (.db i)
      · refine .pos (tmFv_iff.mpr rfl) (natCmp_lt_iff.mpr (by simpa [UNat.toNat_ofNat] using hlt)) (.lt ?_)
        have hnot : ¬ i.toNat < c.toNat := by simp [tmFv] at hlt; omega
        simp only [tmShift, ite_eq_right hnot]
        by_cases heq : i.toNat = c.toNat
        · exact .dbEq (natCmp_eq_iff.mpr (UNat.toNat_injective heq)) (natAdd_iff.mpr rfl)
        · exact .dbGt (natCmp_gt_iff.mpr (by omega)) (natAdd_iff.mpr rfl)
      · have hle : tmFv (.db i) ≤ c.toNat := Nat.not_lt.mp hlt
        rw [tmShift_fv_noop hle]
        by_cases heq : c.toNat = tmFv (.db i)
        · exact .pos (tmFv_iff.mpr rfl) (natCmp_eq_iff.mpr (UNat.toNat_injective (by simpa [UNat.toNat_ofNat] using heq))) .eq
        · exact .pos (tmFv_iff.mpr rfl) (natCmp_gt_iff.mpr (by rw [UNat.toNat_ofNat]; omega)) .gt
  | named n =>
    intro c k
    cases k with
    | z => exact .zero
    | s k =>
      cases c with
      | z => exact .pos .named .zz .eq
      | s c => exact .pos .named .sz .gt
  | prim i =>
    intro c k
    cases k with
    | z => exact .zero
    | s k =>
      cases c with
      | z => exact .pos .prim .zz .eq
      | s c => exact .pos .prim .sz .gt
  | app f x ihf ihx =>
    intro c k
    cases k with
    | z => simpa [tmShift_zero] using (TmShift.zero (c := c) (m := .app f x))
    | s k =>
      by_cases hlt : c.toNat < tmFv (.app f x)
      · exact .pos (tmFv_iff.mpr rfl) (natCmp_lt_iff.mpr (by simpa [UNat.toNat_ofNat] using hlt))
          (.lt (.app (ihf c (.s k)) (ihx c (.s k))))
      · rw [tmShift_fv_noop (Nat.not_lt.mp hlt)]
        by_cases heq : c.toNat = tmFv (.app f x)
        · exact .pos (tmFv_iff.mpr rfl) (natCmp_eq_iff.mpr (UNat.toNat_injective (by simpa [UNat.toNat_ofNat] using heq))) .eq
        · exact .pos (tmFv_iff.mpr rfl) (natCmp_gt_iff.mpr (by rw [UNat.toNat_ofNat]; omega)) .gt
  | lam a b ih =>
    intro c k
    cases k with
    | z => simpa [tmShift_zero] using (TmShift.zero (c := c) (m := .lam a b))
    | s k =>
      by_cases hlt : c.toNat < tmFv (.lam a b)
      · exact .pos (tmFv_iff.mpr rfl) (natCmp_lt_iff.mpr (by simpa [UNat.toNat_ofNat] using hlt))
          (.lt (.lam (by simpa [UNat.toNat_s] using ih (.s c) (.s k))))
      · rw [tmShift_fv_noop (Nat.not_lt.mp hlt)]
        by_cases heq : c.toNat = tmFv (.lam a b)
        · exact .pos (tmFv_iff.mpr rfl) (natCmp_eq_iff.mpr (UNat.toNat_injective (by simpa [UNat.toNat_ofNat] using heq))) .eq
        · exact .pos (tmFv_iff.mpr rfl) (natCmp_gt_iff.mpr (by rw [UNat.toNat_ofNat]; omega)) .gt
  | imp p q ihp ihq =>
    intro c k
    cases k with
    | z => simpa [tmShift_zero] using (TmShift.zero (c := c) (m := .imp p q))
    | s k =>
      by_cases hlt : c.toNat < tmFv (.imp p q)
      · exact .pos (tmFv_iff.mpr rfl) (natCmp_lt_iff.mpr (by simpa [UNat.toNat_ofNat] using hlt))
          (.lt (.imp (ihp c (.s k)) (ihq c (.s k))))
      · rw [tmShift_fv_noop (Nat.not_lt.mp hlt)]
        by_cases heq : c.toNat = tmFv (.imp p q)
        · exact .pos (tmFv_iff.mpr rfl) (natCmp_eq_iff.mpr (UNat.toNat_injective (by simpa [UNat.toNat_ofNat] using heq))) .eq
        · exact .pos (tmFv_iff.mpr rfl) (natCmp_gt_iff.mpr (by rw [UNat.toNat_ofNat]; omega)) .gt
  | all a b ih =>
    intro c k
    cases k with
    | z => simpa [tmShift_zero] using (TmShift.zero (c := c) (m := .all a b))
    | s k =>
      by_cases hlt : c.toNat < tmFv (.all a b)
      · exact .pos (tmFv_iff.mpr rfl) (natCmp_lt_iff.mpr (by simpa [UNat.toNat_ofNat] using hlt))
          (.lt (.all (by simpa [UNat.toNat_s] using ih (.s c) (.s k))))
      · rw [tmShift_fv_noop (Nat.not_lt.mp hlt)]
        by_cases heq : c.toNat = tmFv (.all a b)
        · exact .pos (tmFv_iff.mpr rfl) (natCmp_eq_iff.mpr (UNat.toNat_injective (by simpa [UNat.toNat_ofNat] using heq))) .eq
        · exact .pos (tmFv_iff.mpr rfl) (natCmp_gt_iff.mpr (by rw [UNat.toNat_ofNat]; omega)) .gt
  | typeApp f a ih =>
    intro c k
    cases k with
    | z => simpa [tmShift_zero] using (TmShift.zero (c := c) (m := .typeApp f a))
    | s k =>
      by_cases hlt : c.toNat < tmFv (.typeApp f a)
      · exact .pos (tmFv_iff.mpr rfl) (natCmp_lt_iff.mpr (by simpa [UNat.toNat_ofNat] using hlt))
          (.lt (.tapp (ih c (.s k))))
      · rw [tmShift_fv_noop (Nat.not_lt.mp hlt)]
        by_cases heq : c.toNat = tmFv (.typeApp f a)
        · exact .pos (tmFv_iff.mpr rfl) (natCmp_eq_iff.mpr (UNat.toNat_injective (by simpa [UNat.toNat_ofNat] using heq))) .eq
        · exact .pos (tmFv_iff.mpr rfl) (natCmp_gt_iff.mpr (by rw [UNat.toNat_ofNat]; omega)) .gt
  | typeLam b ih =>
    intro c k
    cases k with
    | z => simpa [tmShift_zero] using (TmShift.zero (c := c) (m := .typeLam b))
    | s k =>
      by_cases hlt : c.toNat < tmFv (.typeLam b)
      · exact .pos (tmFv_iff.mpr rfl) (natCmp_lt_iff.mpr (by simpa [UNat.toNat_ofNat] using hlt))
          (.lt (.tlam (ih c (.s k))))
      · rw [tmShift_fv_noop (Nat.not_lt.mp hlt)]
        by_cases heq : c.toNat = tmFv (.typeLam b)
        · exact .pos (tmFv_iff.mpr rfl) (natCmp_eq_iff.mpr (UNat.toNat_injective (by simpa [UNat.toNat_ofNat] using heq))) .eq
        · exact .pos (tmFv_iff.mpr rfl) (natCmp_gt_iff.mpr (by rw [UNat.toNat_ofNat]; omega)) .gt
  | typeAll b ih =>
    intro c k
    cases k with
    | z => simpa [tmShift_zero] using (TmShift.zero (c := c) (m := .typeAll b))
    | s k =>
      by_cases hlt : c.toNat < tmFv (.typeAll b)
      · exact .pos (tmFv_iff.mpr rfl) (natCmp_lt_iff.mpr (by simpa [UNat.toNat_ofNat] using hlt))
          (.lt (.tall (ih c (.s k))))
      · rw [tmShift_fv_noop (Nat.not_lt.mp hlt)]
        by_cases heq : c.toNat = tmFv (.typeAll b)
        · exact .pos (tmFv_iff.mpr rfl) (natCmp_eq_iff.mpr (UNat.toNat_injective (by simpa [UNat.toNat_ofNat] using heq))) .eq
        · exact .pos (tmFv_iff.mpr rfl) (natCmp_gt_iff.mpr (by rw [UNat.toNat_ofNat]; omega)) .gt

/-- **`tm.shift` with the `tm.fv` and zero-shift short-circuits is equivalent to canonical shifting.** -/
theorem tmShift_iff {c k : UNat} {m r : Tm} :
    TmShift c k m r ↔ r = tmShift c.toNat k.toNat m :=
  ⟨tmShift_sound_aux, fun h => h ▸ tmShift_complete m c k⟩

mutual
theorem tmInst_sound_aux : ∀ {d : UNat} {n m r : Tm},
    TmInst d n m r → r = tmInst d.toNat n m
  | d, n, m, r, .entry hfv hcmp hgo => by
    have hfv' := tmFv_iff.mp hfv
    subst hfv'
    exact tmInstGo_sound_aux hcmp hgo

theorem tmInstGo_sound_aux : ∀ {o : Cmp} {d : UNat} {n m r : Tm},
    NatCmp d (UNat.ofNat (tmFv m)) o → TmInstGo o d n m r → r = tmInst d.toNat n m
  | .eq, d, n, m, _, hcmp, .eq => by
    have heq := congrArg UNat.toNat (natCmp_eq_iff.mp hcmp)
    rw [UNat.toNat_ofNat] at heq
    exact (tmInst_fv_noop (by omega)).symm
  | .gt, d, n, m, _, hcmp, .gt => by
    have hgt := natCmp_gt_iff.mp hcmp
    rw [UNat.toNat_ofNat] at hgt
    exact (tmInst_fv_noop (by omega)).symm
  | .lt, _, _, _, _, _, .lt hrec => tmInstRec_sound_aux hrec

theorem tmInstRec_sound_aux : ∀ {d : UNat} {n m r : Tm},
    TmInstRec d n m r → r = tmInst d.toNat n m
  | d, n, .db i, _, .dbLt hlt => by
    have h := natCmp_lt_iff.mp hlt; simp [tmInst, h]
  | d, n, .db i, _, .dbEq heq hsh => by
    have h := congrArg UNat.toNat (natCmp_eq_iff.mp heq)
    rw [tmShift_iff.mp hsh]; simp [tmInst, h]
  | d, n, .db (.s j), _, .dbGt hgt => by
    have h := natCmp_gt_iff.mp hgt
    simp only [UNat.toNat_s] at h
    have h1 : ¬ j.toNat + 1 < d.toNat := by omega
    have h2 : ¬ j.toNat + 1 = d.toNat := by omega
    simp [tmInst, UNat.toNat_s, h1, h2, UNat.ofNat_toNat]
  | _, _, .named _, _, .named => rfl
  | _, _, .prim _, _, .prim => rfl
  | d, n, .app f x, _, .app hf hx => by
    simp [tmInst, tmInst_sound_aux hf, tmInst_sound_aux hx]
  | d, n, .lam a b, _, .lam hb => by
    simpa [tmInst, UNat.toNat_s] using congrArg (Tm.lam a) (tmInst_sound_aux hb)
  | d, n, .imp p q, _, .imp hp hq => by
    simp [tmInst, tmInst_sound_aux hp, tmInst_sound_aux hq]
  | d, n, .all a b, _, .all hb => by
    simpa [tmInst, UNat.toNat_s] using congrArg (Tm.all a) (tmInst_sound_aux hb)
  | d, n, .typeApp f a, _, .tapp hf => by
    simp [tmInst, tmInst_sound_aux hf]
  | d, n, .typeLam b, _, .tlam hb => by
    simp [tmInst, tmInst_sound_aux hb]
  | d, n, .typeAll b, _, .tall hb => by
    simp [tmInst, tmInst_sound_aux hb]
end

theorem tmInst_complete : ∀ (m : Tm) (d : UNat) (n : Tm), TmInst d n m (tmInst d.toNat n m) := by
  intro m
  induction m with
  | db i =>
    intro d n
    by_cases hlt : d.toNat < tmFv (.db i)
    · refine .entry (tmFv_iff.mpr rfl) (natCmp_lt_iff.mpr (by simpa [UNat.toNat_ofNat] using hlt)) (.lt ?_)
      have hnot : ¬ i.toNat < d.toNat := by simp [tmFv] at hlt; omega
      simp only [tmInst, ite_eq_right hnot]
      by_cases heq : i.toNat = d.toNat
      · simp only [ite_eq_left heq]
        exact .dbEq (natCmp_eq_iff.mpr (UNat.toNat_injective heq)) (tmShift_iff.mpr rfl)
      · simp only [ite_eq_right heq]
        cases i with
        | z => simp [tmFv, UNat.toNat_z] at hlt hnot heq; omega
        | s j =>
          simp only [UNat.toNat_s, Nat.add_sub_cancel, UNat.ofNat_toNat]
          simp only [tmFv, UNat.toNat_s] at hlt hnot heq
          exact .dbGt (natCmp_gt_iff.mpr (by rw [UNat.toNat_s]; omega))
    · rw [tmInst_fv_noop (Nat.not_lt.mp hlt)]
      by_cases heq : d.toNat = tmFv (.db i)
      · exact .entry (tmFv_iff.mpr rfl) (natCmp_eq_iff.mpr (UNat.toNat_injective (by simpa [UNat.toNat_ofNat] using heq))) .eq
      · exact .entry (tmFv_iff.mpr rfl) (natCmp_gt_iff.mpr (by rw [UNat.toNat_ofNat]; omega)) .gt
  | named k =>
    intro d n
    cases d with
    | z => exact .entry .named .zz .eq
    | s d => exact .entry .named .sz .gt
  | prim i =>
    intro d n
    cases d with
    | z => exact .entry .prim .zz .eq
    | s d => exact .entry .prim .sz .gt
  | app f x ihf ihx =>
    intro d n
    by_cases hlt : d.toNat < tmFv (.app f x)
    · exact .entry (tmFv_iff.mpr rfl) (natCmp_lt_iff.mpr (by simpa [UNat.toNat_ofNat] using hlt))
        (.lt (.app (ihf d n) (ihx d n)))
    · rw [tmInst_fv_noop (Nat.not_lt.mp hlt)]
      by_cases heq : d.toNat = tmFv (.app f x)
      · exact .entry (tmFv_iff.mpr rfl) (natCmp_eq_iff.mpr (UNat.toNat_injective (by simpa [UNat.toNat_ofNat] using heq))) .eq
      · exact .entry (tmFv_iff.mpr rfl) (natCmp_gt_iff.mpr (by rw [UNat.toNat_ofNat]; omega)) .gt
  | lam a b ih =>
    intro d n
    by_cases hlt : d.toNat < tmFv (.lam a b)
    · exact .entry (tmFv_iff.mpr rfl) (natCmp_lt_iff.mpr (by simpa [UNat.toNat_ofNat] using hlt))
        (.lt (.lam (by simpa [UNat.toNat_s] using ih (.s d) n)))
    · rw [tmInst_fv_noop (Nat.not_lt.mp hlt)]
      by_cases heq : d.toNat = tmFv (.lam a b)
      · exact .entry (tmFv_iff.mpr rfl) (natCmp_eq_iff.mpr (UNat.toNat_injective (by simpa [UNat.toNat_ofNat] using heq))) .eq
      · exact .entry (tmFv_iff.mpr rfl) (natCmp_gt_iff.mpr (by rw [UNat.toNat_ofNat]; omega)) .gt
  | imp p q ihp ihq =>
    intro d n
    by_cases hlt : d.toNat < tmFv (.imp p q)
    · exact .entry (tmFv_iff.mpr rfl) (natCmp_lt_iff.mpr (by simpa [UNat.toNat_ofNat] using hlt))
        (.lt (.imp (ihp d n) (ihq d n)))
    · rw [tmInst_fv_noop (Nat.not_lt.mp hlt)]
      by_cases heq : d.toNat = tmFv (.imp p q)
      · exact .entry (tmFv_iff.mpr rfl) (natCmp_eq_iff.mpr (UNat.toNat_injective (by simpa [UNat.toNat_ofNat] using heq))) .eq
      · exact .entry (tmFv_iff.mpr rfl) (natCmp_gt_iff.mpr (by rw [UNat.toNat_ofNat]; omega)) .gt
  | all a b ih =>
    intro d n
    by_cases hlt : d.toNat < tmFv (.all a b)
    · exact .entry (tmFv_iff.mpr rfl) (natCmp_lt_iff.mpr (by simpa [UNat.toNat_ofNat] using hlt))
        (.lt (.all (by simpa [UNat.toNat_s] using ih (.s d) n)))
    · rw [tmInst_fv_noop (Nat.not_lt.mp hlt)]
      by_cases heq : d.toNat = tmFv (.all a b)
      · exact .entry (tmFv_iff.mpr rfl) (natCmp_eq_iff.mpr (UNat.toNat_injective (by simpa [UNat.toNat_ofNat] using heq))) .eq
      · exact .entry (tmFv_iff.mpr rfl) (natCmp_gt_iff.mpr (by rw [UNat.toNat_ofNat]; omega)) .gt
  | typeApp f a ih =>
    intro d n
    by_cases hlt : d.toNat < tmFv (.typeApp f a)
    · exact .entry (tmFv_iff.mpr rfl) (natCmp_lt_iff.mpr (by simpa [UNat.toNat_ofNat] using hlt))
        (.lt (.tapp (ih d n)))
    · rw [tmInst_fv_noop (Nat.not_lt.mp hlt)]
      by_cases heq : d.toNat = tmFv (.typeApp f a)
      · exact .entry (tmFv_iff.mpr rfl) (natCmp_eq_iff.mpr (UNat.toNat_injective (by simpa [UNat.toNat_ofNat] using heq))) .eq
      · exact .entry (tmFv_iff.mpr rfl) (natCmp_gt_iff.mpr (by rw [UNat.toNat_ofNat]; omega)) .gt
  | typeLam b ih =>
    intro d n
    by_cases hlt : d.toNat < tmFv (.typeLam b)
    · exact .entry (tmFv_iff.mpr rfl) (natCmp_lt_iff.mpr (by simpa [UNat.toNat_ofNat] using hlt))
        (.lt (.tlam (ih d n)))
    · rw [tmInst_fv_noop (Nat.not_lt.mp hlt)]
      by_cases heq : d.toNat = tmFv (.typeLam b)
      · exact .entry (tmFv_iff.mpr rfl) (natCmp_eq_iff.mpr (UNat.toNat_injective (by simpa [UNat.toNat_ofNat] using heq))) .eq
      · exact .entry (tmFv_iff.mpr rfl) (natCmp_gt_iff.mpr (by rw [UNat.toNat_ofNat]; omega)) .gt
  | typeAll b ih =>
    intro d n
    by_cases hlt : d.toNat < tmFv (.typeAll b)
    · exact .entry (tmFv_iff.mpr rfl) (natCmp_lt_iff.mpr (by simpa [UNat.toNat_ofNat] using hlt))
        (.lt (.tall (ih d n)))
    · rw [tmInst_fv_noop (Nat.not_lt.mp hlt)]
      by_cases heq : d.toNat = tmFv (.typeAll b)
      · exact .entry (tmFv_iff.mpr rfl) (natCmp_eq_iff.mpr (UNat.toNat_injective (by simpa [UNat.toNat_ofNat] using heq))) .eq
      · exact .entry (tmFv_iff.mpr rfl) (natCmp_gt_iff.mpr (by rw [UNat.toNat_ofNat]; omega)) .gt

/-- **`tm.inst` with the `tm.fv` short-circuit is equivalent to canonical instantiation.** -/
theorem tmInst_iff {d : UNat} {n m r : Tm} :
    TmInst d n m r ↔ r = tmInst d.toNat n m :=
  ⟨tmInst_sound_aux, fun h => h ▸ tmInst_complete m d n⟩

mutual
theorem tmTShift_sound_aux : ∀ {c k : UNat} {m r : Tm},
    TmTShift c k m r → r = tmTShift c.toNat k.toNat m
  | c, _, m, _, .zero => (tmTShift_zero c.toNat m).symm
  | _, _, _, _, .pos hrec => tmTShiftRec_sound_aux hrec

theorem tmTShiftRec_sound_aux : ∀ {c k : UNat} {m r : Tm},
    TmTShiftRec c k m r → r = tmTShift c.toNat k.toNat m
  | _, _, .db _, _, .db => rfl
  | _, _, .named _, _, .named => rfl
  | _, _, .prim _, _, .prim => rfl
  | c, k, .app f x, _, .app hf hx => by
    simp [tmTShift, tmTShift_sound_aux hf, tmTShift_sound_aux hx]
  | c, k, .lam a b, _, .lam ha hb => by
    simp [tmTShift, tpShift_iff.mp ha, tmTShift_sound_aux hb]
  | c, k, .imp p q, _, .imp hp hq => by
    simp [tmTShift, tmTShift_sound_aux hp, tmTShift_sound_aux hq]
  | c, k, .all a b, _, .all ha hb => by
    simp [tmTShift, tpShift_iff.mp ha, tmTShift_sound_aux hb]
  | c, k, .typeApp f a, _, .tapp hf ha => by
    simp [tmTShift, tmTShift_sound_aux hf, tpShift_iff.mp ha]
  | c, k, .typeLam b, _, .tlam hb => by
    simpa [tmTShift, UNat.toNat_s] using congrArg Tm.typeLam (tmTShift_sound_aux hb)
  | c, k, .typeAll b, _, .tall hb => by
    simpa [tmTShift, UNat.toNat_s] using congrArg Tm.typeAll (tmTShift_sound_aux hb)
end

theorem tmTShift_complete : ∀ (m : Tm) (c k : UNat), TmTShift c k m (tmTShift c.toNat k.toNat m) := by
  intro m
  induction m with
  | db i => intro c k; cases k with | z => exact .zero | s k => exact .pos .db
  | named n => intro c k; cases k with | z => exact .zero | s k => exact .pos .named
  | prim i => intro c k; cases k with | z => exact .zero | s k => exact .pos .prim
  | app f x ihf ihx =>
    intro c k; cases k with
    | z => simpa [tmTShift_zero] using (TmTShift.zero (c := c) (m := .app f x))
    | s k => exact .pos (.app (ihf c (.s k)) (ihx c (.s k)))
  | lam a b ih =>
    intro c k; cases k with
    | z => simpa [tmTShift_zero] using (TmTShift.zero (c := c) (m := .lam a b))
    | s k => exact .pos (.lam (tpShift_iff.mpr rfl) (ih c (.s k)))
  | imp p q ihp ihq =>
    intro c k; cases k with
    | z => simpa [tmTShift_zero] using (TmTShift.zero (c := c) (m := .imp p q))
    | s k => exact .pos (.imp (ihp c (.s k)) (ihq c (.s k)))
  | all a b ih =>
    intro c k; cases k with
    | z => simpa [tmTShift_zero] using (TmTShift.zero (c := c) (m := .all a b))
    | s k => exact .pos (.all (tpShift_iff.mpr rfl) (ih c (.s k)))
  | typeApp f a ih =>
    intro c k; cases k with
    | z => simpa [tmTShift_zero] using (TmTShift.zero (c := c) (m := .typeApp f a))
    | s k => exact .pos (.tapp (ih c (.s k)) (tpShift_iff.mpr rfl))
  | typeLam b ih =>
    intro c k; cases k with
    | z => simpa [tmTShift_zero] using (TmTShift.zero (c := c) (m := .typeLam b))
    | s k => exact .pos (.tlam (by simpa [UNat.toNat_s] using ih (.s c) (.s k)))
  | typeAll b ih =>
    intro c k; cases k with
    | z => simpa [tmTShift_zero] using (TmTShift.zero (c := c) (m := .typeAll b))
    | s k => exact .pos (.tall (by simpa [UNat.toNat_s] using ih (.s c) (.s k)))

theorem tmTShift_iff {c k : UNat} {m r : Tm} :
    TmTShift c k m r ↔ r = tmTShift c.toNat k.toNat m :=
  ⟨tmTShift_sound_aux, fun h => h ▸ tmTShift_complete m c k⟩

theorem tmTInst_iff {d : UNat} {t : Tp} {m r : Tm} :
    TmTInst d t m r ↔ r = tmTInst d.toNat t m := by
  constructor
  · intro h
    induction h with
    | db => rfl
    | named => rfl
    | prim => rfl
    | app _ _ ihf ihx => simp [tmTInst, ihf, ihx]
    | lam ha _ ihb => simp [tmTInst, tpInst_iff.mp ha, ihb]
    | imp _ _ ihp ihq => simp [tmTInst, ihp, ihq]
    | all ha _ ihb => simp [tmTInst, tpInst_iff.mp ha, ihb]
    | tapp _ ha ihf => simp [tmTInst, ihf, tpInst_iff.mp ha]
    | tlam _ ih => simpa [tmTInst, UNat.toNat_s] using congrArg Tm.typeLam ih
    | tall _ ih => simpa [tmTInst, UNat.toNat_s] using congrArg Tm.typeAll ih
  · rintro rfl
    induction m generalizing d with
    | db i => exact .db
    | named n => exact .named
    | prim i => exact .prim
    | app f x ihf ihx => exact .app (ihf (d := d)) (ihx (d := d))
    | lam a b ih => exact .lam (tpInst_iff.mpr rfl) (ih (d := d))
    | imp p q ihp ihq => exact .imp (ihp (d := d)) (ihq (d := d))
    | all a b ih => exact .all (tpInst_iff.mpr rfl) (ih (d := d))
    | typeApp f a ih => exact .tapp (ih (d := d)) (tpInst_iff.mpr rfl)
    | typeLam b ih => exact .tlam (by simpa [UNat.toNat_s] using ih (d := .s d))
    | typeAll b ih => exact .tall (by simpa [UNat.toNat_s] using ih (d := .s d))

/-- `tp.down` is a right inverse of `tp.shift _ 1`. -/
theorem tpDown_sound {c : UNat} {a r : Tp} (h : TpDown c a r) : tpShift c.toNat 1 r = a := by
  induction h with
  | varLt hlt =>
    have h := natCmp_lt_iff.mp hlt; simp [tpShift, h]
  | @varGt c j hgt =>
    have h : c.toNat < (UNat.s j).toNat := natCmp_gt_iff.mp hgt
    simp only [UNat.toNat_s] at h
    have hnot : ¬ j.toNat < c.toNat := by omega
    simp only [tpShift, ite_eq_right hnot, Nat.one_add]
    exact congrArg Tp.var (by rw [UNat.ofNat_succ, UNat.ofNat_toNat])
  | prop => rfl
  | base => rfl
  | arr _ _ iha ihb => simp [tpShift, iha, ihb]
  | all _ ih => simpa [tpShift, UNat.toNat_s] using congrArg Tp.all ih

/-- `tm.down` is a right inverse of `tm.shift _ 1` (used for η-reduction). -/
theorem tmDown_sound {c : UNat} {m r : Tm} (h : TmDown c m r) : tmShift c.toNat 1 r = m := by
  induction h with
  | dbLt hlt =>
    have h := natCmp_lt_iff.mp hlt; simp [tmShift, h]
  | @dbGt c j hgt =>
    have h : c.toNat < (UNat.s j).toNat := natCmp_gt_iff.mp hgt
    simp only [UNat.toNat_s] at h
    have hnot : ¬ j.toNat < c.toNat := by omega
    simp only [tmShift, ite_eq_right hnot, Nat.one_add]
    exact congrArg Tm.db (by rw [UNat.ofNat_succ, UNat.ofNat_toNat])
  | named => rfl
  | prim => rfl
  | app _ _ ihf ihx => simp [tmShift, ihf, ihx]
  | @lam c a b b2 _ ih => simpa [tmShift, UNat.toNat_s] using congrArg (Tm.lam a) ih
  | imp _ _ ihp ihq => simp [tmShift, ihp, ihq]
  | @all c a b b2 _ ih => simpa [tmShift, UNat.toNat_s] using congrArg (Tm.all a) ih
  | tapp _ ih => simp [tmShift, ih]
  | tlam _ ih => simp [tmShift, ih]
  | tall _ ih => simp [tmShift, ih]

/-- `tm.tdown` is a right inverse of `tm.tshift _ 1` (used for type-level η-reduction). -/
theorem tmTDown_sound {c : UNat} {m r : Tm} (h : TmTDown c m r) : tmTShift c.toNat 1 r = m := by
  induction h with
  | db => rfl
  | named => rfl
  | prim => rfl
  | app _ _ ihf ihx => simp [tmTShift, ihf, ihx]
  | lam ha _ ihb => simp [tmTShift, tpDown_sound ha, ihb]
  | imp _ _ ihp ihq => simp [tmTShift, ihp, ihq]
  | all ha _ ihb => simp [tmTShift, tpDown_sound ha, ihb]
  | tapp _ ha ihf => simp [tmTShift, ihf, tpDown_sound ha]
  | tlam _ ih => simpa [tmTShift, UNat.toNat_s] using congrArg Tm.typeLam ih
  | tall _ ih => simpa [tmTShift, UNat.toNat_s] using congrArg Tm.typeAll ih

theorem tpFree_iff {k : UNat} {a : Tp} {r : MBool} :
    TpFree k a r ↔ r = ofBool (tpFree k.toNat a) := by
  constructor
  · intro h
    induction h with
    | @var k i r heq =>
      rw [natEq_iff.mp heq]
      by_cases e : i = k
      · simp [tpFree, e, ofBool]
      · have e' : i.toNat ≠ k.toNat := fun h => e (UNat.toNat_injective h)
        simp [tpFree, e, beq_eq_false_iff_ne.mpr e', ofBool]
    | prop => rfl
    | base => rfl
    | arr _ _ hor iha ihb =>
      rw [iha, ihb] at hor; exact boolOr_ofBool_iff.mp hor
    | all _ ih => exact ih
  · rintro rfl
    induction a generalizing k with
    | var i =>
      refine .var (natEq_iff.mpr ?_)
      by_cases e : i = k
      · simp [tpFree, e, ofBool]
      · have e' : i.toNat ≠ k.toNat := fun h => e (UNat.toNat_injective h)
        simp [tpFree, e, beq_eq_false_iff_ne.mpr e', ofBool]
    | prop => exact .prop
    | base i => exact .base
    | arr a b iha ihb => exact .arr (iha (k := k)) (ihb (k := k)) (boolOr_ofBool _ _)
    | all a ih => exact .all (ih (k := .s k))

theorem tmFree_iff {k : UNat} {m : Tm} {r : MBool} :
    TmFree k m r ↔ r = ofBool (tmFree k.toNat m) := by
  constructor
  · intro h
    induction h with
    | @db k i r heq =>
      rw [natEq_iff.mp heq]
      by_cases e : i = k
      · simp [tmFree, e, ofBool]
      · have e' : i.toNat ≠ k.toNat := fun h => e (UNat.toNat_injective h)
        simp [tmFree, e, beq_eq_false_iff_ne.mpr e', ofBool]
    | named => rfl
    | prim => rfl
    | app _ _ hor ihf ihx => rw [ihf, ihx] at hor; exact boolOr_ofBool_iff.mp hor
    | lam _ ih => exact ih
    | imp _ _ hor ihp ihq => rw [ihp, ihq] at hor; exact boolOr_ofBool_iff.mp hor
    | all _ ih => exact ih
    | tapp _ ih => exact ih
    | tlam _ ih => exact ih
    | tall _ ih => exact ih
  · rintro rfl
    induction m generalizing k with
    | db i =>
      refine .db (natEq_iff.mpr ?_)
      by_cases e : i = k
      · simp [tmFree, e, ofBool]
      · have e' : i.toNat ≠ k.toNat := fun h => e (UNat.toNat_injective h)
        simp [tmFree, e, beq_eq_false_iff_ne.mpr e', ofBool]
    | named n => exact .named
    | prim i => exact .prim
    | app f x ihf ihx => exact .app (ihf (k := k)) (ihx (k := k)) (boolOr_ofBool _ _)
    | lam a b ih => exact .lam (ih (k := .s k))
    | imp p q ihp ihq => exact .imp (ihp (k := k)) (ihq (k := k)) (boolOr_ofBool _ _)
    | all a b ih => exact .all (ih (k := .s k))
    | typeApp f a ih => exact .tapp (ih (k := k))
    | typeLam b ih => exact .tlam (ih (k := k))
    | typeAll b ih => exact .tall (ih (k := k))

theorem tmTFree_iff {k : UNat} {m : Tm} {r : MBool} :
    TmTFree k m r ↔ r = ofBool (tmTFree k.toNat m) := by
  constructor
  · intro h
    induction h with
    | db => rfl
    | named => rfl
    | prim => rfl
    | app _ _ hor ihf ihx => rw [ihf, ihx] at hor; exact boolOr_ofBool_iff.mp hor
    | lam ha _ hor ihb => rw [tpFree_iff.mp ha, ihb] at hor; exact boolOr_ofBool_iff.mp hor
    | imp _ _ hor ihp ihq => rw [ihp, ihq] at hor; exact boolOr_ofBool_iff.mp hor
    | all ha _ hor ihb => rw [tpFree_iff.mp ha, ihb] at hor; exact boolOr_ofBool_iff.mp hor
    | tapp _ ha hor ihf => rw [ihf, tpFree_iff.mp ha] at hor; exact boolOr_ofBool_iff.mp hor
    | tlam _ ih => exact ih
    | tall _ ih => exact ih
  · rintro rfl
    induction m generalizing k with
    | db i => exact .db
    | named n => exact .named
    | prim i => exact .prim
    | app f x ihf ihx => exact .app (ihf (k := k)) (ihx (k := k)) (boolOr_ofBool _ _)
    | lam a b ih => exact .lam (tpFree_iff.mpr rfl) (ih (k := k)) (boolOr_ofBool _ _)
    | imp p q ihp ihq => exact .imp (ihp (k := k)) (ihq (k := k)) (boolOr_ofBool _ _)
    | all a b ih => exact .all (tpFree_iff.mpr rfl) (ih (k := k)) (boolOr_ofBool _ _)
    | typeApp f a ih => exact .tapp (ih (k := k)) (tpFree_iff.mpr rfl) (boolOr_ofBool _ _)
    | typeLam b ih => exact .tlam (ih (k := .s k))
    | typeAll b ih => exact .tall (ih (k := .s k))

theorem tpPlain_iff {d : UNat} {a : Tp} {r : MBool} :
    TpPlain d a r ↔ r = ofBool (tpPlain d.toNat a) := by
  constructor
  · intro h
    induction h with
    | varLt hlt => simp [tpPlain, natCmp_lt_iff.mp hlt, ofBool]
    | varEq heq =>
      have h := congrArg UNat.toNat (natCmp_eq_iff.mp heq)
      have hnot : ¬ _ < _ := Nat.not_lt_of_ge (Nat.le_of_eq h.symm)
      simp [tpPlain, hnot, ofBool]
    | varGt hgt =>
      have h := natCmp_gt_iff.mp hgt
      have hnot : ¬ _ < _ := Nat.not_lt_of_ge (Nat.le_of_lt h)
      simp [tpPlain, hnot, ofBool]
    | prop => rfl
    | base => rfl
    | arr _ _ hand iha ihb => rw [iha, ihb] at hand; exact boolAnd_ofBool_iff.mp hand
    | all => rfl
  · rintro rfl
    induction a with
    | var i =>
      by_cases hlt : i.toNat < d.toNat
      · simp only [tpPlain, decide_eq_true hlt, ofBool_true]
        exact .varLt (natCmp_lt_iff.mpr hlt)
      · simp only [tpPlain, decide_eq_false hlt, ofBool_false]
        by_cases heq : i.toNat = d.toNat
        · exact .varEq (natCmp_eq_iff.mpr (UNat.toNat_injective heq))
        · exact .varGt (natCmp_gt_iff.mpr (by omega))
    | prop => exact .prop
    | base i => exact .base
    | arr a b iha ihb => exact .arr iha ihb (boolAnd_ofBool _ _)
    | all a => exact .all

/-! ## Section 4: Type-erased terms (`ETm`) and Church-Rosser confluence for `β + tβ + η + tη` -/

/-! ### Type-level de Bruijn algebra -/

theorem tpShift_comm {c1 c2 k1 k2 : Nat} (hle : c1 ≤ c2) (a : Tp) :
    tpShift (c2 + k1) k2 (tpShift c1 k1 a) = tpShift c1 k1 (tpShift c2 k2 a) := by
  induction a generalizing c1 c2 with
  | var i =>
    simp only [tpShift]
    by_cases h1 : i.toNat < c1
    · have h2 : i.toNat < c2 := by omega
      have h3 : i.toNat < c2 + k1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : i.toNat < c2
      · have h3 : k1 + i.toNat < c2 + k1 := by omega
        simp [h1, h2, h3, UNat.toNat_ofNat]
      · have h3 : ¬ k1 + i.toNat < c2 + k1 := by omega
        have h4 : ¬ k2 + i.toNat < c1 := by omega
        simp only [h1, h2, ite_false, UNat.toNat_ofNat, h3, h4]
        exact congrArg Tp.var (congrArg UNat.ofNat (by omega))
  | prop => rfl
  | base _ => rfl
  | arr x y ihx ihy => simp [tpShift, ihx hle, ihy hle]
  | all x ih =>
    simp only [tpShift, Tp.all.injEq]
    have := ih (c1 := c1 + 1) (c2 := c2 + 1) (by omega)
    simpa [Nat.add_right_comm] using this

theorem tpShift_le_add {c1 c2 k1 k2 : Nat} (h1 : c1 ≤ c2) (h2 : c2 ≤ c1 + k1) (a : Tp) :
    tpShift c2 k2 (tpShift c1 k1 a) = tpShift c1 (k1 + k2) a := by
  induction a generalizing c1 c2 with
  | var i =>
    simp only [tpShift]
    by_cases hi : i.toNat < c1
    · have hi2 : i.toNat < c2 := by omega
      simp [hi, hi2]
    · have hi2 : ¬ k1 + i.toNat < c2 := by omega
      simp only [hi, ite_false, UNat.toNat_ofNat, hi2]
      exact congrArg Tp.var (congrArg UNat.ofNat (by omega))
  | prop => rfl
  | base _ => rfl
  | arr x y ihx ihy => simp [tpShift, ihx h1 h2, ihy h1 h2]
  | all x ih =>
    simp only [tpShift, Tp.all.injEq]
    exact ih (c1 := c1 + 1) (c2 := c2 + 1) (by omega) (by omega)

theorem tpInst_tpShift_cancel (d : Nat) (b a : Tp) : tpInst d b (tpShift d 1 a) = a := by
  induction a generalizing d with
  | var i =>
    simp only [tpShift, tpInst]
    by_cases hi : i.toNat < d
    · simp [hi]
    · have h1 : ¬ 1 + i.toNat < d := by omega
      have h2 : ¬ 1 + i.toNat = d := by omega
      simp [hi, UNat.toNat_ofNat, h1, h2, UNat.ofNat_toNat]
  | prop => rfl
  | base _ => rfl
  | arr x y ihx ihy => simp [tpShift, tpInst, ihx, ihy]
  | all x ih => simp [tpShift, tpInst, ih]

theorem tpInst_var0_tpShift1_gen (d : Nat) (a : Tp) :
    tpInst d (.var .z) (tpShift (d + 1) 1 a) = a := by
  induction a generalizing d with
  | var i =>
    simp only [tpShift, tpInst]
    by_cases hlt : i.toNat < d
    · have hlt1 : i.toNat < d + 1 := by omega
      simp [hlt, hlt1]
    · by_cases heq : i.toNat = d
      · have hlt1 : i.toNat < d + 1 := by omega
        rw [ite_eq_left hlt1, ite_eq_right hlt, ite_eq_left heq]
        simp only [UNat.toNat_z, Nat.not_lt_zero, ite_false, Nat.add_zero]
        exact congrArg Tp.var (heq ▸ UNat.ofNat_toNat i)
      · have hlt1 : ¬ i.toNat < d + 1 := by omega
        have h1 : ¬ 1 + i.toNat < d := by omega
        have h2 : ¬ 1 + i.toNat = d := by omega
        simp [hlt1, UNat.toNat_ofNat, h1, h2, UNat.ofNat_toNat]
  | prop => rfl
  | base _ => rfl
  | arr x y ihx ihy => simp [tpShift, tpInst, ihx, ihy]
  | all x ih => simp [tpShift, tpInst, ih]

theorem tpShift_tpInst_ge {c d k : Nat} (hle : c ≤ d) (b a : Tp) :
    tpShift c k (tpInst d b a) = tpInst (d + k) b (tpShift c k a) := by
  induction a generalizing c d with
  | var i =>
    simp only [tpShift, tpInst]
    by_cases h1 : i.toNat < c
    · have h2 : i.toNat < d := by omega
      have h3 : i.toNat < d + k := by omega
      simp [h1, h2, h3, tpShift]
    · by_cases h2 : i.toNat < d
      · have h3 : k + i.toNat < d + k := by omega
        simp [h1, h2, h3, tpShift, UNat.toNat_ofNat]
      · by_cases h3 : i.toNat = d
        · have h4 : ¬ k + i.toNat < d + k := by omega
          have h5 : k + i.toNat = d + k := by omega
          rw [ite_eq_right h2, ite_eq_left h3, ite_eq_right h1]
          simp only [UNat.toNat_ofNat, ite_eq_right h4, ite_eq_left h5]
          exact tpShift_le_add (c1 := 0) (c2 := c) (k1 := d) (k2 := k) (Nat.zero_le c) (by omega) b
        · have h4 : ¬ i.toNat - 1 < c := by omega
          have h5 : ¬ k + i.toNat < d + k := by omega
          have h6 : ¬ k + i.toNat = d + k := by omega
          rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right h1]
          simp only [tpShift, UNat.toNat_ofNat, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]
          exact congrArg Tp.var (congrArg UNat.ofNat (by omega))
  | prop => rfl
  | base _ => rfl
  | arr x y ihx ihy => simp [tpShift, tpInst, ihx hle, ihy hle]
  | all x ih =>
    simp only [tpShift, tpInst, Tp.all.injEq]
    have := ih (c := c + 1) (d := d + 1) (by omega)
    simpa [Nat.add_right_comm] using this

theorem tpShift_tpInst_le {c d k : Nat} (hle : d ≤ c) (b a : Tp) :
    tpShift c k (tpInst d b a) = tpInst d (tpShift (c - d) k b) (tpShift (c + 1) k a) := by
  induction a generalizing c d with
  | var i =>
    simp only [tpShift, tpInst]
    by_cases h1 : i.toNat < d
    · have h2 : i.toNat < c := by omega
      have h3 : i.toNat < c + 1 := by omega
      simp [h1, h2, h3, tpShift]
    · by_cases h2 : i.toNat = d
      · have h3 : i.toNat < c + 1 := by omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h1, ite_eq_left h2]
        have := tpShift_comm (c1 := 0) (c2 := c - d) (k1 := d) (k2 := k) (Nat.zero_le _) b
        have hcd : c - d + d = c := Nat.sub_add_cancel hle
        rw [hcd] at this
        exact this
      · by_cases h3 : i.toNat < c + 1
        · have h4 : i.toNat - 1 < c := by omega
          simp [h1, h2, h3, h4, tpShift, UNat.toNat_ofNat]
        · have h4 : ¬ i.toNat - 1 < c := by omega
          have h5 : ¬ k + i.toNat < d := by omega
          have h6 : ¬ k + i.toNat = d := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          simp only [tpShift, UNat.toNat_ofNat, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]
          exact congrArg Tp.var (congrArg UNat.ofNat (by omega))
  | prop => rfl
  | base _ => rfl
  | arr x y ihx ihy => simp [tpShift, tpInst, ihx hle, ihy hle]
  | all x ih =>
    simp only [tpShift, tpInst, Tp.all.injEq]
    have := ih (c := c + 1) (d := d + 1) (by omega)
    simpa [Nat.succ_sub_succ] using this

theorem tpInst_tpInst {d1 d2 : Nat} (hle : d1 ≤ d2) (u v a : Tp) :
    tpInst d2 u (tpInst d1 v a) = tpInst d1 (tpInst (d2 - d1) u v) (tpInst (d2 + 1) u a) := by
  induction a generalizing d1 d2 with
  | var i =>
    simp only [tpInst]
    by_cases h1 : i.toNat < d1
    · have h2 : i.toNat < d2 := by omega
      have h3 : i.toNat < d2 + 1 := by omega
      simp [h1, h2, h3, tpInst]
    · by_cases h2 : i.toNat = d1
      · have h3 : i.toNat < d2 + 1 := by omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3]
        simp only [tpInst, ite_eq_right h1, ite_eq_left h2]
        have := (tpShift_tpInst_ge (c := 0) (d := d2 - d1) (k := d1) (Nat.zero_le _) u v).symm
        have hcd : d2 - d1 + d1 = d2 := Nat.sub_add_cancel hle
        rw [hcd] at this
        exact this
      · by_cases h3 : i.toNat < d2 + 1
        · have h4 : i.toNat - 1 < d2 := by omega
          simp [h1, h2, h3, h4, tpInst, UNat.toNat_ofNat]
        · by_cases h4 : i.toNat = d2 + 1
          · have h5 : ¬ i.toNat - 1 < d2 := by omega
            have h6 : i.toNat - 1 = d2 := by omega
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
            simp only [tpInst, UNat.toNat_ofNat, ite_eq_right h5, ite_eq_left h6]
            have hsh : tpShift 0 (d2 + 1) u = tpShift d1 1 (tpShift 0 d2 u) :=
              (tpShift_le_add (c1 := 0) (c2 := d1) (k1 := d2) (k2 := 1) (Nat.zero_le _) (by omega) u).symm
            rw [hsh, tpInst_tpShift_cancel]
          · have h5 : ¬ i.toNat - 1 < d2 := by omega
            have h6 : ¬ i.toNat - 1 = d2 := by omega
            have h7 : ¬ i.toNat - 1 < d1 := by omega
            have h8 : ¬ i.toNat - 1 = d1 := by omega
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
            simp only [tpInst, UNat.toNat_ofNat, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8]
  | prop => rfl
  | base _ => rfl
  | arr x y ihx ihy => simp [tpInst, ihx hle, ihy hle]
  | all x ih =>
    simp only [tpInst, Tp.all.injEq]
    have := ih (d1 := d1 + 1) (d2 := d2 + 1) (by omega)
    simpa [Nat.succ_sub_succ] using this

theorem tpShift_eq_tpShift_inv {d c k : Nat} (hle : d ≤ c) {a b : Tp}
    (h : tpShift (c + 1) k a = tpShift d 1 b) :
    ∃ a0, a = tpShift d 1 a0 ∧ b = tpShift c k a0 := by
  induction a generalizing d c b with
  | var i =>
    cases b with
    | var j =>
      simp only [tpShift, Tp.var.injEq] at h
      by_cases hid : i.toNat < d
      · have hic : i.toNat < c + 1 := by omega
        have hic0 : i.toNat < c := by omega
        simp only [hic, ite_true] at h
        by_cases hjd : j.toNat < d
        · simp only [hjd, ite_true] at h
          subst h
          exact ⟨.var i, by simp [tpShift, hid], by simp [tpShift, hic0]⟩
        · simp only [hjd, ite_false] at h
          have heq := congrArg UNat.toNat h
          rw [UNat.toNat_ofNat] at heq; omega
      · by_cases hieq : i.toNat = d
        · have hic : i.toNat < c + 1 := by omega
          simp only [hic, ite_true] at h
          by_cases hjd : j.toNat < d
          · simp only [hjd, ite_true] at h
            have := congrArg UNat.toNat h; omega
          · simp only [hjd, ite_false] at h
            have := congrArg UNat.toNat h
            rw [UNat.toNat_ofNat] at this; omega
        · cases i with
          | z => simp [UNat.toNat_z] at hid hieq; omega
          | s i' =>
            simp only [UNat.toNat_s] at hid hieq
            have hge : ¬ i'.toNat < d := by omega
            refine ⟨.var i', ?_, ?_⟩
            · simp only [tpShift, ite_eq_right hge, Nat.one_add, UNat.ofNat_succ, UNat.ofNat_toNat]
            · by_cases hjd : j.toNat < d
              · simp only [hjd, ite_true] at h
                by_cases hic : (UNat.s i').toNat < c + 1
                · simp only [hic, ite_true] at h
                  have := congrArg UNat.toNat h; simp [UNat.toNat_s] at this; omega
                · simp only [hic, ite_false] at h
                  have := congrArg UNat.toNat h; simp [UNat.toNat_s, UNat.toNat_ofNat] at this; omega
              · simp only [hjd, ite_false] at h
                by_cases hic' : i'.toNat < c
                · have hic : (UNat.s i').toNat < c + 1 := by simp [UNat.toNat_s]; omega
                  simp only [hic, ite_true] at h
                  have heq := congrArg UNat.toNat h
                  simp only [UNat.toNat_s, UNat.toNat_ofNat] at heq
                  simp only [tpShift, hic', ite_true, Tp.var.injEq]
                  exact UNat.toNat_injective (by omega)
                · have hic : ¬ (UNat.s i').toNat < c + 1 := by simp [UNat.toNat_s]; omega
                  simp only [hic, ite_false] at h
                  have heq := congrArg UNat.toNat h
                  simp only [UNat.toNat_s, UNat.toNat_ofNat] at heq
                  simp only [tpShift, hic', ite_false, Tp.var.injEq]
                  exact UNat.toNat_injective (by rw [UNat.toNat_ofNat]; omega)
    | _ => simp [tpShift] at h
  | prop =>
    cases b <;> simp [tpShift] at h
    exact ⟨.prop, rfl, rfl⟩
  | base i =>
    cases b with
    | base j =>
      simp only [tpShift, Tp.base.injEq] at h; subst h; exact ⟨.base i, rfl, rfl⟩
    | _ => simp [tpShift] at h
  | arr x y ihx ihy =>
    cases b with
    | arr u v =>
      simp only [tpShift, Tp.arr.injEq] at h
      obtain ⟨x0, rfl, rfl⟩ := ihx hle h.1
      obtain ⟨y0, rfl, rfl⟩ := ihy hle h.2
      exact ⟨.arr x0 y0, rfl, rfl⟩
    | _ => simp [tpShift] at h
  | all x ih =>
    cases b with
    | all u =>
      simp only [tpShift, Tp.all.injEq] at h
      obtain ⟨x0, rfl, rfl⟩ := ih (d := d + 1) (c := c + 1) (by omega) h
      exact ⟨.all x0, rfl, rfl⟩
    | _ => simp [tpShift] at h

/-! ### Type-erased terms `ETm` (instantiating `Mettapedia.Logic.PolymorphicBetaEtaConfluence`) -/

/-- Atomic non-variable heads in Megalodon's erased term syntax. -/
inductive MgEAtom
  | named (n : Name)
  | prim (i : UNat)
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.MgEAtom

/-- Megalodon's `Tp` instantiates the shared `TypeOps` algebra from
`Mettapedia.Logic.PolymorphicBetaEtaConfluence`. -/
def mgTypeOps : Mettapedia.Logic.PolymorphicBetaEtaConfluence.TypeOps Tp where
  var0 := .var .z
  shift := tpShift
  inst := tpInst
  shift_zero := tpShift_zero
  shift_comm := tpShift_comm
  inst_shift_cancel := tpInst_tpShift_cancel
  inst_var0_shift1 := tpInst_var0_tpShift1_gen
  shift_inst_ge := tpShift_tpInst_ge
  shift_inst_le := tpShift_tpInst_le
  inst_inst := tpInst_tpInst
  shift_eq_shift_inv := by
    intro c1 c2 k2 hle a b h
    obtain ⟨t0, ha, hb⟩ := tpShift_eq_tpShift_inv hle h.symm
    exact ⟨t0, hb, ha⟩
  shift_var0_lt := fun c k => by
    simp [tpShift, UNat.toNat_z]
  shift_var0_eq := by
    intro c k t ht
    cases t with
    | var i =>
      simp only [tpShift, Tp.var.injEq] at ht
      by_cases hlt : i.toNat < c + 1
      · simp only [hlt, ite_true] at ht; subst ht; rfl
      · simp only [hlt, ite_false] at ht
        have := congrArg UNat.toNat ht; simp [UNat.toNat_ofNat] at this; omega
    | _ => simp [tpShift] at ht
  inst_var0_gt := fun d u => by
    simp [tpInst, UNat.toNat_z]
  inst_var0_zero := fun u => by
    simp [tpInst, UNat.toNat_z, tpShift_zero]

/-- Terms with `Tm.lam` binder type annotations erased, instantiated directly from the shared
parametric `PolyTm` in `Mettapedia.Logic.PolymorphicBetaEtaConfluence`. -/
abbrev ETm := Mettapedia.Logic.PolymorphicBetaEtaConfluence.PolyTm MgEAtom Tp PEmpty.{1} Unit Unit Unit

@[match_pattern] abbrev ETm.named (n : Name) : ETm := .atom (.named n)
@[match_pattern] abbrev ETm.prim (i : UNat) : ETm := .atom (.prim i)
@[match_pattern] abbrev ETm.imp (p q : ETm) : ETm := .bin () p q
@[match_pattern] abbrev ETm.all (a : Tp) (b : ETm) : ETm := .bind () a b
@[match_pattern] abbrev ETm.typeAll (b : ETm) : ETm := .tbind () b

/-- Erase `Tm.lam` binder annotations into `ETm`. -/
def erase : Tm → ETm
  | .db i => .db i.toNat
  | .named n => .named n
  | .prim i => .prim i
  | .app f x => .app (erase f) (erase x)
  | .lam _ b => .lam (erase b)
  | .imp p q => .imp (erase p) (erase q)
  | .all a b => .all a (erase b)
  | .typeApp f a => .typeApp (erase f) a
  | .typeLam b => .typeLam (erase b)
  | .typeAll b => .typeAll (erase b)

abbrev eshift (c k : Nat) (m : ETm) : ETm :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.pshift c k m

abbrev etshift (c k : Nat) (m : ETm) : ETm :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.ptshift mgTypeOps c k m

abbrev einst (d : Nat) (n m : ETm) : ETm :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.pinst mgTypeOps d n m

abbrev etinst (d : Nat) (t : Tp) (m : ETm) : ETm :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.ptinst mgTypeOps d t m

abbrev efv (m : ETm) : Nat :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.pfv m

def tmProt : Tm → Bool
  | .db _ => true
  | .named _ => true
  | .prim _ => true
  | .app f x => tmProt f && tmProt x
  | .lam _ b => tmProt b
  | .imp p q => tmProt p && tmProt q
  | .all _ b => tmProt b
  | .typeApp f _ => (tmFv f == 0) && tmProt f
  | .typeLam b => (tmFv b == 0) && tmProt b
  | .typeAll b => (tmFv b == 0) && tmProt b

@[simp] theorem efv_erase (m : Tm) : efv (erase m) = tmFv m := by
  induction m <;> simp [efv, Mettapedia.Logic.PolymorphicBetaEtaConfluence.pfv, erase,
    ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll, tmFv, *]

theorem einst_efv_noop {d : Nat} {n m : ETm} (h : efv m ≤ d) : einst d n m = m :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.pinst_pfv_noop mgTypeOps h

@[simp] theorem erase_shift (c k : Nat) (m : Tm) :
    erase (tmShift c k m) = eshift c k (erase m) := by
  induction m generalizing c with
  | db i =>
    simp only [tmShift, eshift, Mettapedia.Logic.PolymorphicBetaEtaConfluence.pshift, erase]
    split <;> simp [UNat.toNat_ofNat]
  | _ => simp [erase, tmShift, eshift, Mettapedia.Logic.PolymorphicBetaEtaConfluence.pshift,
      ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll, *]

theorem erase_inst_of_prot {d : Nat} {n m : Tm} (hp : tmProt m = true) :
    erase (tmInst d n m) = einst d (erase n) (erase m) := by
  induction m generalizing d with
  | db i =>
    simp only [tmInst, einst, Mettapedia.Logic.PolymorphicBetaEtaConfluence.pinst, erase]
    split
    · rfl
    · split
      · exact erase_shift 0 d n
      · simp [erase, UNat.toNat_ofNat]
  | named _ => rfl
  | prim _ => rfl
  | app f x ihf ihx =>
    simp only [tmProt, Bool.and_eq_true] at hp
    simp [erase, tmInst, einst, Mettapedia.Logic.PolymorphicBetaEtaConfluence.pinst, ihf hp.1, ihx hp.2]
  | lam a b ih =>
    simp [erase, tmInst, einst, Mettapedia.Logic.PolymorphicBetaEtaConfluence.pinst, ih hp]
  | imp p q ihp ihq =>
    simp only [tmProt, Bool.and_eq_true] at hp
    simp [erase, ETm.imp, tmInst, einst, Mettapedia.Logic.PolymorphicBetaEtaConfluence.pinst,
      ihp hp.1, ihq hp.2]
  | all a b ih =>
    simp [erase, ETm.all, tmInst, einst, Mettapedia.Logic.PolymorphicBetaEtaConfluence.pinst, ih hp]
  | typeApp f a ih =>
    simp only [tmProt, Bool.and_eq_true] at hp
    simp [erase, tmInst, einst, Mettapedia.Logic.PolymorphicBetaEtaConfluence.pinst, ih hp.2]
  | typeLam b _ =>
    simp only [tmProt, Bool.and_eq_true, beq_iff_eq] at hp
    have h1 : tmInst d n b = b := tmInst_fv_noop (by omega)
    have h2 : einst d (etshift 0 1 (erase n)) (erase b) = erase b :=
      einst_efv_noop (by rw [efv_erase]; omega)
    simp [erase, tmInst, einst, Mettapedia.Logic.PolymorphicBetaEtaConfluence.pinst, h1, h2]
  | typeAll b _ =>
    simp only [tmProt, Bool.and_eq_true, beq_iff_eq] at hp
    have h1 : tmInst d n b = b := tmInst_fv_noop (by omega)
    have h2 : einst d (etshift 0 1 (erase n)) (erase b) = erase b :=
      einst_efv_noop (by rw [efv_erase]; omega)
    simp [erase, ETm.typeAll, tmInst, einst, Mettapedia.Logic.PolymorphicBetaEtaConfluence.pinst, h1, h2]

@[simp] theorem erase_tshift (c k : Nat) (m : Tm) :
    erase (tmTShift c k m) = etshift c k (erase m) := by
  induction m generalizing c <;>
    simp [erase, tmTShift, etshift, Mettapedia.Logic.PolymorphicBetaEtaConfluence.ptshift,
      mgTypeOps, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll, *]

@[simp] theorem erase_tinst (d : Nat) (t : Tp) (m : Tm) :
    erase (tmTInst d t m) = etinst d t (erase m) := by
  induction m generalizing d <;>
    simp [erase, tmTInst, etinst, Mettapedia.Logic.PolymorphicBetaEtaConfluence.ptinst,
      mgTypeOps, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll, *]

abbrev eshift_zero (c : Nat) (m : ETm) :=
  PolymorphicBetaEtaConfluence.pshift_zero c m
abbrev etshift_zero (c : Nat) (m : ETm) :=
  PolymorphicBetaEtaConfluence.ptshift_zero mgTypeOps c m
abbrev eshift_comm {c1 c2 k1 k2 : Nat} (hle : c1 ≤ c2) (m : ETm) :=
  PolymorphicBetaEtaConfluence.pshift_comm (k1 := k1) (k2 := k2) hle m
abbrev eshift_le_add {c1 c2 k1 k2 : Nat} (h1 : c1 ≤ c2) (h2 : c2 ≤ c1 + k1) (m : ETm) :=
  PolymorphicBetaEtaConfluence.pshift_le_add (k1 := k1) (k2 := k2) h1 h2 m
abbrev einst_eshift_cancel (d : Nat) (n m : ETm) :=
  PolymorphicBetaEtaConfluence.pinst_pshift_cancel mgTypeOps d n m
abbrev eshift0_injective {a b : ETm} (h : eshift 0 1 a = eshift 0 1 b) :=
  PolymorphicBetaEtaConfluence.pshift0_injective mgTypeOps h
abbrev einst_db0_eshift1_gen (d : Nat) (m : ETm) :=
  PolymorphicBetaEtaConfluence.pinst_db0_pshift1_gen mgTypeOps d m
abbrev eshift_etshift (c1 k1 c2 k2 : Nat) (m : ETm) :=
  PolymorphicBetaEtaConfluence.pshift_ptshift mgTypeOps c1 k1 c2 k2 m
abbrev eshift_etinst (c k d : Nat) (t : Tp) (m : ETm) :=
  PolymorphicBetaEtaConfluence.pshift_ptinst mgTypeOps c k d t m
abbrev eshift_einst_ge {c d k : Nat} (hle : c ≤ d) (n m : ETm) :=
  PolymorphicBetaEtaConfluence.pshift_pinst_ge mgTypeOps (k := k) hle n m
abbrev eshift_einst_le {c d k : Nat} (hle : d ≤ c) (n m : ETm) :=
  PolymorphicBetaEtaConfluence.pshift_pinst_le mgTypeOps (k := k) hle n m
abbrev etshift_comm {c1 c2 k1 k2 : Nat} (hle : c1 ≤ c2) (m : ETm) :=
  PolymorphicBetaEtaConfluence.ptshift_comm mgTypeOps (k1 := k1) (k2 := k2) hle m
abbrev etinst_etshift_cancel (d : Nat) (t : Tp) (m : ETm) :=
  PolymorphicBetaEtaConfluence.ptinst_ptshift_cancel mgTypeOps d t m
abbrev etshift0_injective {a b : ETm} (h : etshift 0 1 a = etshift 0 1 b) :=
  PolymorphicBetaEtaConfluence.ptshift0_injective mgTypeOps h
abbrev etinst_var0_etshift1_gen (d : Nat) (m : ETm) :=
  PolymorphicBetaEtaConfluence.ptinst_var0_ptshift1_gen mgTypeOps d m
abbrev etshift_etinst_ge {c d k : Nat} (hle : c ≤ d) (t : Tp) (m : ETm) :=
  PolymorphicBetaEtaConfluence.ptshift_ptinst_ge mgTypeOps (k := k) hle t m
abbrev etshift_etinst_le {c d k : Nat} (hle : d ≤ c) (t : Tp) (m : ETm) :=
  PolymorphicBetaEtaConfluence.ptshift_ptinst_le mgTypeOps (k := k) hle t m
abbrev etinst_etinst {d1 d2 : Nat} (hle : d1 ≤ d2) (u v : Tp) (m : ETm) :=
  PolymorphicBetaEtaConfluence.ptinst_ptinst mgTypeOps hle u v m
abbrev etshift_einst (c k d : Nat) (n m : ETm) :=
  PolymorphicBetaEtaConfluence.ptshift_pinst mgTypeOps c k d n m
abbrev etinst_einst (dt : Nat) (t : Tp) (d : Nat) (n m : ETm) :=
  PolymorphicBetaEtaConfluence.ptinst_pinst mgTypeOps dt t d n m
abbrev einst_einst {d1 d2 : Nat} (hle : d1 ≤ d2) (u v m : ETm) :=
  PolymorphicBetaEtaConfluence.pinst_pinst mgTypeOps hle u v m

abbrev EParBeta : ETm → ETm → Prop :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.ParBeta mgTypeOps
abbrev eParBeta_refl (m : ETm) : EParBeta m m :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.parBeta_refl mgTypeOps m
abbrev eParBeta_eshift {c k : Nat} {u v : ETm} (h : EParBeta u v) :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.parBeta_pshift (c := c) (k := k) h
abbrev eParBeta_etshift {c k : Nat} {u v : ETm} (h : EParBeta u v) :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.parBeta_ptshift (c := c) (k := k) h
abbrev eParBeta_einst {d : Nat} {n n' u v : ETm} (hn : EParBeta n n') (hu : EParBeta u v) :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.parBeta_pinst (d := d) hn hu
abbrev eParBeta_etinst {d : Nat} {t : Tp} {u v : ETm} (hu : EParBeta u v) :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.parBeta_ptinst (d := d) (t := t) hu

abbrev EEta1 : ETm → ETm → Prop :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.Eta1 mgTypeOps
abbrev eEta1_eshift {c k : Nat} {u v : ETm} (h : EEta1 u v) :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.eta1_pshift (c := c) (k := k) h
abbrev eEta1_etshift {c k : Nat} {u v : ETm} (h : EEta1 u v) :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.eta1_ptshift (c := c) (k := k) h
abbrev eEta1_einst_body {d : Nat} {n u v : ETm} (h : EEta1 u v) :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.eta1_pinst_body (d := d) (n := n) h
abbrev eEta1_etinst {d : Nat} {t : Tp} {u v : ETm} (h : EEta1 u v) :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.eta1_ptinst (d := d) (t := t) h

abbrev EStep : ETm → ETm → Prop :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.Step mgTypeOps
abbrev EConv : ETm → ETm → Prop :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.Conv mgTypeOps
abbrev EConv.refl {a : ETm} : EConv a a :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.Conv.refl
abbrev EConv.step {a b : ETm} (h : EStep a b) : EConv a b :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.Conv.step h
abbrev EConv.symm {a b : ETm} (h : EConv a b) : EConv b a :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.Conv.symm h
abbrev EConv.trans {a b c : ETm} (h1 : EConv a b) (h2 : EConv b c) : EConv a c :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.Conv.trans h1 h2
abbrev IsENormal (u : ETm) : Prop :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.IsReflNormal EStep u

abbrev eConv_of_star {a b : ETm} (h : Relation.ReflTransGen EStep a b) : EConv a b :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.conv_of_star h
abbrev eConv_to_eqvGen {a b : ETm} (h : EConv a b) : Relation.EqvGen EStep a b :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.conv_to_eqvGen h
abbrev eStep_confluent : Mettapedia.Logic.Relation.Confluent EStep :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.step_confluent mgTypeOps
abbrev eConv_church_rosser {a b : ETm} (h : EConv a b) :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.conv_church_rosser h
abbrev isENormal_star_eq {u v : ETm} (hn : IsENormal u) (h : Relation.ReflTransGen EStep u v) :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.isReflNormal_star_eq hn h
abbrev eConv_normal_eq {a b : ETm} (hconv : EConv a b) (ha : IsENormal a) (hb : IsENormal b) :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.conv_normal_eq hconv ha hb

abbrev eConv_app {f f' x x' : ETm} (hf : EConv f f') (hx : EConv x x') : EConv (.app f x) (.app f' x') :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.conv_app hf hx
abbrev eConv_lam {b b' : ETm} (hb : EConv b b') : EConv (.lam b) (.lam b') :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.conv_lam hb
abbrev eConv_imp {p p' q q' : ETm} (hp : EConv p p') (hq : EConv q q') : EConv (.imp p q) (.imp p' q') :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.conv_bin hp hq
abbrev eConv_all {a : Tp} {b b' : ETm} (hb : EConv b b') : EConv (.all a b) (.all a b') :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.conv_bind hb
abbrev eConv_typeApp {f f' : ETm} {a : Tp} (hf : EConv f f') : EConv (.typeApp f a) (.typeApp f' a) :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.conv_typeApp hf
abbrev eConv_typeLam {b b' : ETm} (hb : EConv b b') : EConv (.typeLam b) (.typeLam b') :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.conv_typeLam hb
abbrev eConv_typeAll {b b' : ETm} (hb : EConv b b') : EConv (.typeAll b) (.typeAll b') :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.conv_tbind hb
abbrev eConv_eshift {c k : Nat} {u v : ETm} (h : EConv u v) : EConv (eshift c k u) (eshift c k v) :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.conv_pshift h
abbrev eConv_etshift {c k : Nat} {u v : ETm} (h : EConv u v) : EConv (etshift c k u) (etshift c k v) :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.conv_ptshift h
abbrev eConv_einst {d : Nat} {n n' m m' : ETm} (hn : EConv n n') (hm : EConv m m') :
    EConv (einst d n m) (einst d n' m') :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.conv_pinst hn hm
abbrev eConv_etinst {d : Nat} {t : Tp} {m m' : ETm} (hm : EConv m m') :
    EConv (etinst d t m) (etinst d t m') :=
  Mettapedia.Logic.PolymorphicBetaEtaConfluence.conv_ptinst hm

/-! ## Section 5: Delta expansion, normal forms, lazy conversion, and WHNF head reduction -/

/-- Weakened protection invariant: term-variable closed under `typeLam` and `typeAll` binders.
Strictly weaker than `tmProt` (does not require `tmFv f = 0` inside `typeApp`), so it is preserved
by `CONV-CLS-TLAM-NEU` / `CONV-CLS-NEU-TLAM` while still guaranteeing exact commutation of
`erase` with `tmInst`. -/
def tmBindClosed : Tm → Bool
  | .db _ => true
  | .named _ => true
  | .prim _ => true
  | .app f x => tmBindClosed f && tmBindClosed x
  | .lam _ b => tmBindClosed b
  | .imp p q => tmBindClosed p && tmBindClosed q
  | .all _ b => tmBindClosed b
  | .typeApp f _ => tmBindClosed f
  | .typeLam b => (tmFv b == 0) && tmBindClosed b
  | .typeAll b => (tmFv b == 0) && tmBindClosed b

theorem tmBindClosed_of_prot {m : Tm} (h : tmProt m = true) : tmBindClosed m = true := by
  induction m with
  | db _ | named _ | prim _ => rfl
  | app f x ihf ihx =>
    simp only [tmProt, Bool.and_eq_true] at h
    simp [tmBindClosed, ihf h.1, ihx h.2]
  | lam _ b ih => exact ih h
  | imp p q ihp ihq =>
    simp only [tmProt, Bool.and_eq_true] at h
    simp [tmBindClosed, ihp h.1, ihq h.2]
  | all _ b ih => exact ih h
  | typeApp f _ ih =>
    simp only [tmProt, Bool.and_eq_true] at h
    exact ih h.2
  | typeLam b ih =>
    simp only [tmProt, Bool.and_eq_true] at h
    simp [tmBindClosed, h.1, ih h.2]
  | typeAll b ih =>
    simp only [tmProt, Bool.and_eq_true] at h
    simp [tmBindClosed, h.1, ih h.2]

theorem erase_inst_of_bindClosed {d : Nat} {n m : Tm} (hp : tmBindClosed m = true) :
    erase (tmInst d n m) = einst d (erase n) (erase m) := by
  induction m generalizing d with
  | db i =>
    simp only [tmInst, einst, Mettapedia.Logic.PolymorphicBetaEtaConfluence.pinst, erase]
    split
    · rfl
    · split
      · exact erase_shift 0 d n
      · simp [erase, UNat.toNat_ofNat]
  | named _ => rfl
  | prim _ => rfl
  | app f x ihf ihx =>
    simp only [tmBindClosed, Bool.and_eq_true] at hp
    simp [tmInst, einst, Mettapedia.Logic.PolymorphicBetaEtaConfluence.pinst, erase, ihf hp.1, ihx hp.2]
  | lam a b ih =>
    simp [tmInst, einst, Mettapedia.Logic.PolymorphicBetaEtaConfluence.pinst, erase, ih hp]
  | imp p q ihp ihq =>
    simp only [tmBindClosed, Bool.and_eq_true] at hp
    simp [tmInst, einst, Mettapedia.Logic.PolymorphicBetaEtaConfluence.pinst, erase, ETm.imp,
      ihp hp.1, ihq hp.2]
  | all a b ih =>
    simp [tmInst, einst, Mettapedia.Logic.PolymorphicBetaEtaConfluence.pinst, erase, ETm.all, ih hp]
  | typeApp f a ih =>
    simp [tmInst, einst, Mettapedia.Logic.PolymorphicBetaEtaConfluence.pinst, erase, ih hp]
  | typeLam b _ =>
    simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at hp
    have h1 : tmInst d n b = b := tmInst_fv_noop (by omega)
    have h2 : einst d (etshift 0 1 (erase n)) (erase b) = erase b :=
      einst_efv_noop (by rw [efv_erase]; omega)
    simp [tmInst, einst, Mettapedia.Logic.PolymorphicBetaEtaConfluence.pinst, erase, h1, h2]
  | typeAll b _ =>
    simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at hp
    have h1 : tmInst d n b = b := tmInst_fv_noop (by omega)
    have h2 : einst d (etshift 0 1 (erase n)) (erase b) = erase b :=
      einst_efv_noop (by rw [efv_erase]; omega)
    simp [tmInst, einst, Mettapedia.Logic.PolymorphicBetaEtaConfluence.pinst, erase, ETm.typeAll, h1, h2]

@[simp] theorem tmFv_tshift (c k : Nat) (m : Tm) : tmFv (tmTShift c k m) = tmFv m := by
  induction m generalizing c <;> simp [tmFv, tmTShift, *]

@[simp] theorem tmFv_tinst (d : Nat) (t : Tp) (m : Tm) : tmFv (tmTInst d t m) = tmFv m := by
  induction m generalizing d <;> simp [tmFv, tmTInst, *]

theorem tmBindClosed_shift {c k : Nat} {m : Tm} (h : tmBindClosed m = true) :
    tmBindClosed (tmShift c k m) = true := by
  induction m generalizing c with
  | db i =>
    simp only [tmShift]
    split <;> rfl
  | named _ | prim _ => rfl
  | app f x ihf ihx =>
    simp only [tmBindClosed, Bool.and_eq_true] at h
    simp [tmShift, tmBindClosed, ihf h.1, ihx h.2]
  | lam _ b ih => exact ih h
  | imp p q ihp ihq =>
    simp only [tmBindClosed, Bool.and_eq_true] at h
    simp [tmShift, tmBindClosed, ihp h.1, ihq h.2]
  | all _ b ih => exact ih h
  | typeApp f _ ih => exact ih h
  | typeLam b _ =>
    simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at h
    have hs : tmShift c k b = b := tmShift_fv_noop (by omega)
    simp [tmShift, tmBindClosed, hs, h.1, h.2]
  | typeAll b _ =>
    simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at h
    have hs : tmShift c k b = b := tmShift_fv_noop (by omega)
    simp [tmShift, tmBindClosed, hs, h.1, h.2]

theorem tmBindClosed_inst {d : Nat} {n m : Tm}
    (hn : tmBindClosed n = true) (hm : tmBindClosed m = true) :
    tmBindClosed (tmInst d n m) = true := by
  induction m generalizing d with
  | db i =>
    simp only [tmInst]
    split
    · rfl
    · split
      · exact tmBindClosed_shift hn
      · rfl
  | named _ | prim _ => rfl
  | app f x ihf ihx =>
    simp only [tmBindClosed, Bool.and_eq_true] at hm
    simp [tmInst, tmBindClosed, ihf hm.1, ihx hm.2]
  | lam _ b ih => exact ih hm
  | imp p q ihp ihq =>
    simp only [tmBindClosed, Bool.and_eq_true] at hm
    simp [tmInst, tmBindClosed, ihp hm.1, ihq hm.2]
  | all _ b ih => exact ih hm
  | typeApp f _ ih => exact ih hm
  | typeLam b _ =>
    simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at hm
    have hi : tmInst d n b = b := tmInst_fv_noop (by omega)
    simp [tmInst, tmBindClosed, hi, hm.1, hm.2]
  | typeAll b _ =>
    simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at hm
    have hi : tmInst d n b = b := tmInst_fv_noop (by omega)
    simp [tmInst, tmBindClosed, hi, hm.1, hm.2]

@[simp] theorem tmBindClosed_tshift (c k : Nat) (m : Tm) :
    tmBindClosed (tmTShift c k m) = tmBindClosed m := by
  induction m generalizing c <;> simp [tmTShift, tmBindClosed, *]

@[simp] theorem tmBindClosed_tinst (d : Nat) (t : Tp) (m : Tm) :
    tmBindClosed (tmTInst d t m) = tmBindClosed m := by
  induction m generalizing d <;> simp [tmTInst, tmBindClosed, *]

theorem tmFv_le_of_shift_le {c k n : Nat} {m : Tm} (h : tmFv (tmShift c k m) ≤ n) :
    tmFv m ≤ n := by
  induction m generalizing c n with
  | db i =>
    simp only [tmShift] at h
    split at h
    · exact h
    · simp only [tmFv, UNat.toNat_ofNat] at h ⊢; omega
  | named _ | prim _ => exact Nat.zero_le _
  | app f x ihf ihx =>
    simp only [tmShift, tmFv, Nat.max_le] at h
    exact Nat.max_le.mpr ⟨ihf h.1, ihx h.2⟩
  | lam _ b ih =>
    simp only [tmShift, tmFv] at h ⊢
    have := ih (c := c + 1) (n := n + 1) (by omega); omega
  | imp p q ihp ihq =>
    simp only [tmShift, tmFv, Nat.max_le] at h
    exact Nat.max_le.mpr ⟨ihp h.1, ihq h.2⟩
  | all _ b ih =>
    simp only [tmShift, tmFv] at h ⊢
    have := ih (c := c + 1) (n := n + 1) (by omega); omega
  | typeApp f _ ih => exact ih h
  | typeLam b ih => exact ih h
  | typeAll b ih => exact ih h

theorem tmFv_shift_le_zero {c k : Nat} {m : Tm} (h : tmFv (tmShift c k m) = 0) : tmFv m = 0 :=
  Nat.le_zero.mp (tmFv_le_of_shift_le (Nat.le_of_eq h))

theorem tmBindClosed_of_shift {c k : Nat} {m : Tm} (h : tmBindClosed (tmShift c k m) = true) :
    tmBindClosed m = true := by
  induction m generalizing c with
  | db _ | named _ | prim _ => rfl
  | app f x ihf ihx =>
    simp only [tmShift, tmBindClosed, Bool.and_eq_true] at h
    simp [tmBindClosed, ihf h.1, ihx h.2]
  | lam _ b ih => exact ih h
  | imp p q ihp ihq =>
    simp only [tmShift, tmBindClosed, Bool.and_eq_true] at h
    simp [tmBindClosed, ihp h.1, ihq h.2]
  | all _ b ih => exact ih h
  | typeApp f _ ih => exact ih h
  | typeLam b ih =>
    simp only [tmShift, tmBindClosed, Bool.and_eq_true, beq_iff_eq] at h
    simp [tmBindClosed, tmFv_shift_le_zero h.1, ih h.2]
  | typeAll b ih =>
    simp only [tmShift, tmBindClosed, Bool.and_eq_true, beq_iff_eq] at h
    simp [tmBindClosed, tmFv_shift_le_zero h.1, ih h.2]

theorem tmBindClosed_of_tmDown {c : UNat} {m r : Tm}
    (hd : TmDown c m r) (hm : tmBindClosed m = true) : tmBindClosed r = true :=
  tmBindClosed_of_shift (tmDown_sound hd ▸ hm)

theorem tmBindClosed_of_tmTDown {c : UNat} {m r : Tm}
    (hd : TmTDown c m r) (hm : tmBindClosed m = true) : tmBindClosed r = true := by
  have hs := tmTDown_sound hd
  rw [← hs, tmBindClosed_tshift] at hm
  exact hm

/-- Every admitted definition body in `tt` is closed in both term and type variables and protected. -/
def ClosedProtDefs (tt : TermTrie) : Prop :=
  ∀ n a b, ttGetFn tt n = .defn a b → tmFv b = 0 ∧ tmFtv b = 0 ∧ tmProt b = true

/-! ### `tm.delta.tt` and `delta.tt.named` -/

mutual
  inductive TmDeltaTT : TermTrie → Tm → Tm → Prop
    | db {tt : TermTrie} {i : UNat} : TmDeltaTT tt (.db i) (.db i)
    | named {tt : TermTrie} {n : Name} {e : TermEntry} {r : Tm} :
        TtGet tt n e → DeltaTTNamed tt n e r → TmDeltaTT tt (.named n) r
    | prim {tt : TermTrie} {i : UNat} : TmDeltaTT tt (.prim i) (.prim i)
    | app {tt : TermTrie} {f x f2 x2 : Tm} :
        TmDeltaTT tt f f2 → TmDeltaTT tt x x2 → TmDeltaTT tt (.app f x) (.app f2 x2)
    | lam {tt : TermTrie} {a : Tp} {b b2 : Tm} :
        TmDeltaTT tt b b2 → TmDeltaTT tt (.lam a b) (.lam a b2)
    | imp {tt : TermTrie} {p q p2 q2 : Tm} :
        TmDeltaTT tt p p2 → TmDeltaTT tt q q2 → TmDeltaTT tt (.imp p q) (.imp p2 q2)
    | all {tt : TermTrie} {a : Tp} {b b2 : Tm} :
        TmDeltaTT tt b b2 → TmDeltaTT tt (.all a b) (.all a b2)
    | typeApp {tt : TermTrie} {f f2 : Tm} {a : Tp} :
        TmDeltaTT tt f f2 → TmDeltaTT tt (.typeApp f a) (.typeApp f2 a)
    | typeLam {tt : TermTrie} {b b2 : Tm} :
        TmDeltaTT tt b b2 → TmDeltaTT tt (.typeLam b) (.typeLam b2)
    | typeAll {tt : TermTrie} {b b2 : Tm} :
        TmDeltaTT tt b b2 → TmDeltaTT tt (.typeAll b) (.typeAll b2)

  inductive DeltaTTNamed : TermTrie → Name → TermEntry → Tm → Prop
    | unfold {tt : TermTrie} {n : Name} {a : Tp} {b r : Tm} :
        TmDeltaTT tt b r → DeltaTTNamed tt n (.defn a b) r
    | param {tt : TermTrie} {n : Name} {a : Tp} :
        DeltaTTNamed tt n (.param a) (.named n)
    | absent {tt : TermTrie} {n : Name} :
        DeltaTTNamed tt n .absent (.named n)
end

mutual
  theorem tmDeltaTT_unique {tt : TermTrie} : ∀ {m d1 d2 : Tm},
      TmDeltaTT tt m d1 → TmDeltaTT tt m d2 → d1 = d2
    | _, _, _, .db, .db => rfl
    | _, _, _, .named hg1 hd1, .named hg2 hd2 => by
      have heq := (ttGet_iff.mp hg1).trans (ttGet_iff.mp hg2).symm
      cases heq
      exact deltaTTNamed_unique hd1 hd2
    | _, _, _, .prim, .prim => rfl
    | _, _, _, .app hf1 hx1, .app hf2 hx2 => by
      rw [tmDeltaTT_unique hf1 hf2, tmDeltaTT_unique hx1 hx2]
    | _, _, _, .lam hb1, .lam hb2 => by rw [tmDeltaTT_unique hb1 hb2]
    | _, _, _, .imp hp1 hq1, .imp hp2 hq2 => by
      rw [tmDeltaTT_unique hp1 hp2, tmDeltaTT_unique hq1 hq2]
    | _, _, _, .all hb1, .all hb2 => by rw [tmDeltaTT_unique hb1 hb2]
    | _, _, _, .typeApp hf1, .typeApp hf2 => by rw [tmDeltaTT_unique hf1 hf2]
    | _, _, _, .typeLam hb1, .typeLam hb2 => by rw [tmDeltaTT_unique hb1 hb2]
    | _, _, _, .typeAll hb1, .typeAll hb2 => by rw [tmDeltaTT_unique hb1 hb2]

  theorem deltaTTNamed_unique {tt : TermTrie} : ∀ {n : Name} {e : TermEntry} {d1 d2 : Tm},
      DeltaTTNamed tt n e d1 → DeltaTTNamed tt n e d2 → d1 = d2
    | _, _, _, _, .unfold hb1, .unfold hb2 => tmDeltaTT_unique hb1 hb2
    | _, _, _, _, .param, .param => rfl
    | _, _, _, _, .absent, .absent => rfl
end

mutual
  theorem tmDeltaTT_fv_le {tt : TermTrie} (hclosed : ClosedProtDefs tt) :
      ∀ {m d : Tm}, TmDeltaTT tt m d → tmFv d ≤ tmFv m
    | _, _, .db => Nat.le_refl _
    | _, _, .named hg hd => deltaTTNamed_fv_le hclosed (ttGet_iff.mp hg) hd
    | _, _, .prim => Nat.le_refl _
    | _, _, .app hf hx => by
      simp only [tmFv]
      exact Nat.max_le.mpr ⟨Nat.le_trans (tmDeltaTT_fv_le hclosed hf) (Nat.le_max_left _ _),
        Nat.le_trans (tmDeltaTT_fv_le hclosed hx) (Nat.le_max_right _ _)⟩
    | _, _, .lam hb => by
      simp only [tmFv]; have := tmDeltaTT_fv_le hclosed hb; omega
    | _, _, .imp hp hq => by
      simp only [tmFv]
      exact Nat.max_le.mpr ⟨Nat.le_trans (tmDeltaTT_fv_le hclosed hp) (Nat.le_max_left _ _),
        Nat.le_trans (tmDeltaTT_fv_le hclosed hq) (Nat.le_max_right _ _)⟩
    | _, _, .all hb => by
      simp only [tmFv]; have := tmDeltaTT_fv_le hclosed hb; omega
    | _, _, .typeApp hf => by simpa only [tmFv] using tmDeltaTT_fv_le hclosed hf
    | _, _, .typeLam hb => by simpa only [tmFv] using tmDeltaTT_fv_le hclosed hb
    | _, _, .typeAll hb => by simpa only [tmFv] using tmDeltaTT_fv_le hclosed hb

  theorem deltaTTNamed_fv_le {tt : TermTrie} (hclosed : ClosedProtDefs tt) :
      ∀ {n : Name} {e : TermEntry} {d : Tm}, e = ttGetFn tt n → DeltaTTNamed tt n e d →
      tmFv d ≤ 0
    | n, _, _, he, .unfold hb => by
      have ⟨hfv, _, _⟩ := hclosed n _ _ he.symm
      have := tmDeltaTT_fv_le hclosed hb; omega
    | _, _, _, _, .param => Nat.le_refl _
    | _, _, _, _, .absent => Nat.le_refl _
end

mutual
  theorem tmDeltaTT_ftv_le {tt : TermTrie} (hclosed : ClosedProtDefs tt) :
      ∀ {m d : Tm}, TmDeltaTT tt m d → tmFtv d ≤ tmFtv m
    | _, _, .db => Nat.le_refl _
    | _, _, .named hg hd => deltaTTNamed_ftv_le hclosed (ttGet_iff.mp hg) hd
    | _, _, .prim => Nat.le_refl _
    | _, _, .app hf hx => by
      simp only [tmFtv]
      exact Nat.max_le.mpr ⟨Nat.le_trans (tmDeltaTT_ftv_le hclosed hf) (Nat.le_max_left _ _),
        Nat.le_trans (tmDeltaTT_ftv_le hclosed hx) (Nat.le_max_right _ _)⟩
    | _, _, .lam hb => by
      simp only [tmFtv]
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        Nat.le_trans (tmDeltaTT_ftv_le hclosed hb) (Nat.le_max_right _ _)⟩
    | _, _, .imp hp hq => by
      simp only [tmFtv]
      exact Nat.max_le.mpr ⟨Nat.le_trans (tmDeltaTT_ftv_le hclosed hp) (Nat.le_max_left _ _),
        Nat.le_trans (tmDeltaTT_ftv_le hclosed hq) (Nat.le_max_right _ _)⟩
    | _, _, .all hb => by
      simp only [tmFtv]
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        Nat.le_trans (tmDeltaTT_ftv_le hclosed hb) (Nat.le_max_right _ _)⟩
    | _, _, .typeApp hf => by
      simp only [tmFtv]
      exact Nat.max_le.mpr ⟨Nat.le_trans (tmDeltaTT_ftv_le hclosed hf) (Nat.le_max_left _ _),
        Nat.le_max_right _ _⟩
    | _, _, .typeLam hb => by
      simp only [tmFtv]; have := tmDeltaTT_ftv_le hclosed hb; omega
    | _, _, .typeAll hb => by
      simp only [tmFtv]; have := tmDeltaTT_ftv_le hclosed hb; omega

  theorem deltaTTNamed_ftv_le {tt : TermTrie} (hclosed : ClosedProtDefs tt) :
      ∀ {n : Name} {e : TermEntry} {d : Tm}, e = ttGetFn tt n → DeltaTTNamed tt n e d →
      tmFtv d ≤ 0
    | n, _, _, he, .unfold hb => by
      have ⟨_, hftv, _⟩ := hclosed n _ _ he.symm
      have := tmDeltaTT_ftv_le hclosed hb; omega
    | _, _, _, _, .param => Nat.le_refl _
    | _, _, _, _, .absent => Nat.le_refl _
end

mutual
  theorem tmDeltaTT_bindClosed {tt : TermTrie} (hclosed : ClosedProtDefs tt) :
      ∀ {m d : Tm}, TmDeltaTT tt m d → tmBindClosed m = true → tmBindClosed d = true
    | _, _, .db, _ => rfl
    | _, _, .named hg hd, _ => deltaTTNamed_bindClosed hclosed (ttGet_iff.mp hg) hd
    | _, _, .prim, _ => rfl
    | _, _, .app hf hx, hp => by
      simp only [tmBindClosed, Bool.and_eq_true] at hp ⊢
      exact ⟨tmDeltaTT_bindClosed hclosed hf hp.1, tmDeltaTT_bindClosed hclosed hx hp.2⟩
    | _, _, .lam hb, hp => by
      simp only [tmBindClosed] at hp ⊢
      exact tmDeltaTT_bindClosed hclosed hb hp
    | _, _, .imp hp1 hq1, hp => by
      simp only [tmBindClosed, Bool.and_eq_true] at hp ⊢
      exact ⟨tmDeltaTT_bindClosed hclosed hp1 hp.1, tmDeltaTT_bindClosed hclosed hq1 hp.2⟩
    | _, _, .all hb, hp => by
      simp only [tmBindClosed] at hp ⊢
      exact tmDeltaTT_bindClosed hclosed hb hp
    | _, _, .typeApp hf, hp => by
      simp only [tmBindClosed] at hp ⊢
      exact tmDeltaTT_bindClosed hclosed hf hp
    | _, _, .typeLam hb, hp => by
      simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at hp ⊢
      have hfv := tmDeltaTT_fv_le hclosed hb
      exact ⟨by omega, tmDeltaTT_bindClosed hclosed hb hp.2⟩
    | _, _, .typeAll hb, hp => by
      simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at hp ⊢
      have hfv := tmDeltaTT_fv_le hclosed hb
      exact ⟨by omega, tmDeltaTT_bindClosed hclosed hb hp.2⟩

  theorem deltaTTNamed_bindClosed {tt : TermTrie} (hclosed : ClosedProtDefs tt) :
      ∀ {n : Name} {e : TermEntry} {d : Tm}, e = ttGetFn tt n → DeltaTTNamed tt n e d →
      tmBindClosed d = true
    | n, _, _, he, .unfold hb => by
      have ⟨_, _, hprot⟩ := hclosed n _ _ he.symm
      exact tmDeltaTT_bindClosed hclosed hb (tmBindClosed_of_prot hprot)
    | _, _, _, _, .param => rfl
    | _, _, _, _, .absent => rfl
end

theorem tmDeltaTT_shift {tt : TermTrie} (hclosed : ClosedProtDefs tt) :
    ∀ {c k : Nat} {m d : Tm}, TmDeltaTT tt m d →
    TmDeltaTT tt (tmShift c k m) (tmShift c k d)
  | _, _, _, _, .db => by simp only [tmShift]; split <;> exact .db
  | c, k, _, d, .named hg hd => by
    have hfv := tmDeltaTT_fv_le hclosed (.named hg hd)
    simp only [tmFv] at hfv
    have hs : tmShift c k d = d := tmShift_fv_noop (by omega)
    simp only [tmShift, hs]
    exact .named hg hd
  | _, _, _, _, .prim => .prim
  | _, _, _, _, .app hf hx => .app (tmDeltaTT_shift hclosed hf) (tmDeltaTT_shift hclosed hx)
  | _, _, _, _, .lam hb => .lam (tmDeltaTT_shift hclosed hb)
  | _, _, _, _, .imp hp hq => .imp (tmDeltaTT_shift hclosed hp) (tmDeltaTT_shift hclosed hq)
  | _, _, _, _, .all hb => .all (tmDeltaTT_shift hclosed hb)
  | _, _, _, _, .typeApp hf => .typeApp (tmDeltaTT_shift hclosed hf)
  | _, _, _, _, .typeLam hb => .typeLam (tmDeltaTT_shift hclosed hb)
  | _, _, _, _, .typeAll hb => .typeAll (tmDeltaTT_shift hclosed hb)

theorem tmDeltaTT_inst {tt : TermTrie} (hclosed : ClosedProtDefs tt)
    {n dn : Tm} (hn : TmDeltaTT tt n dn) :
    ∀ {d : Nat} {m dm : Tm}, TmDeltaTT tt m dm →
    TmDeltaTT tt (tmInst d n m) (tmInst d dn dm)
  | _, _, _, .db => by
    simp only [tmInst]
    split
    · exact .db
    · split
      · exact tmDeltaTT_shift hclosed hn
      · exact .db
  | d, _, dm, .named hg hd => by
    have hfv := tmDeltaTT_fv_le hclosed (.named hg hd)
    simp only [tmFv] at hfv
    have hi : tmInst d dn dm = dm := tmInst_fv_noop (by omega)
    simp only [tmInst, hi]
    exact .named hg hd
  | _, _, _, .prim => .prim
  | _, _, _, .app hf hx => .app (tmDeltaTT_inst hclosed hn hf) (tmDeltaTT_inst hclosed hn hx)
  | _, _, _, .lam hb => .lam (tmDeltaTT_inst hclosed hn hb)
  | _, _, _, .imp hp hq => .imp (tmDeltaTT_inst hclosed hn hp) (tmDeltaTT_inst hclosed hn hq)
  | _, _, _, .all hb => .all (tmDeltaTT_inst hclosed hn hb)
  | _, _, _, .typeApp hf => .typeApp (tmDeltaTT_inst hclosed hn hf)
  | _, _, _, .typeLam hb => .typeLam (tmDeltaTT_inst hclosed hn hb)
  | _, _, _, .typeAll hb => .typeAll (tmDeltaTT_inst hclosed hn hb)

theorem tmDeltaTT_tshift {tt : TermTrie} (hclosed : ClosedProtDefs tt) :
    ∀ {c k : Nat} {m d : Tm}, TmDeltaTT tt m d →
    TmDeltaTT tt (tmTShift c k m) (tmTShift c k d)
  | _, _, _, _, .db => .db
  | c, k, _, d, .named hg hd => by
    have hftv := tmDeltaTT_ftv_le hclosed (.named hg hd)
    simp only [tmFtv] at hftv
    have hs : tmTShift c k d = d := tmTShift_ftv_noop (by omega)
    simp only [tmTShift, hs]
    exact .named hg hd
  | _, _, _, _, .prim => .prim
  | _, _, _, _, .app hf hx => .app (tmDeltaTT_tshift hclosed hf) (tmDeltaTT_tshift hclosed hx)
  | _, _, _, _, .lam hb => .lam (tmDeltaTT_tshift hclosed hb)
  | _, _, _, _, .imp hp hq => .imp (tmDeltaTT_tshift hclosed hp) (tmDeltaTT_tshift hclosed hq)
  | _, _, _, _, .all hb => .all (tmDeltaTT_tshift hclosed hb)
  | _, _, _, _, .typeApp hf => .typeApp (tmDeltaTT_tshift hclosed hf)
  | _, _, _, _, .typeLam hb => .typeLam (tmDeltaTT_tshift hclosed hb)
  | _, _, _, _, .typeAll hb => .typeAll (tmDeltaTT_tshift hclosed hb)

theorem tmDeltaTT_tinst {tt : TermTrie} (hclosed : ClosedProtDefs tt) {t : Tp} :
    ∀ {d : Nat} {m dm : Tm}, TmDeltaTT tt m dm →
    TmDeltaTT tt (tmTInst d t m) (tmTInst d t dm)
  | _, _, _, .db => .db
  | d, _, dm, .named hg hd => by
    have hftv := tmDeltaTT_ftv_le hclosed (.named hg hd)
    simp only [tmFtv] at hftv
    have hi : tmTInst d t dm = dm := tmTInst_ftv_noop (by omega)
    simp only [tmTInst, hi]
    exact .named hg hd
  | _, _, _, .prim => .prim
  | _, _, _, .app hf hx => .app (tmDeltaTT_tinst hclosed hf) (tmDeltaTT_tinst hclosed hx)
  | _, _, _, .lam hb => .lam (tmDeltaTT_tinst hclosed hb)
  | _, _, _, .imp hp hq => .imp (tmDeltaTT_tinst hclosed hp) (tmDeltaTT_tinst hclosed hq)
  | _, _, _, .all hb => .all (tmDeltaTT_tinst hclosed hb)
  | _, _, _, .typeApp hf => .typeApp (tmDeltaTT_tinst hclosed hf)
  | _, _, _, .typeLam hb => .typeLam (tmDeltaTT_tinst hclosed hb)
  | _, _, _, .typeAll hb => .typeAll (tmDeltaTT_tinst hclosed hb)

theorem tmDeltaTT_named_unfold {tt : TermTrie} {n : Name} {a : Tp} {b d : Tm}
    (hget : ttGetFn tt n = .defn a b) :
    TmDeltaTT tt (.named n) d ↔ TmDeltaTT tt b d := by
  constructor
  · intro h
    cases h with
    | named hg hd =>
      rw [ttGet_iff, hget] at hg; subst hg
      cases hd with
      | unfold hb => exact hb
  · intro hb
    exact .named (ttGet_iff.mpr hget.symm) (.unfold hb)

mutual
  theorem tmDeltaTT_idempotent {tt : TermTrie} : ∀ {m d : Tm},
      TmDeltaTT tt m d → TmDeltaTT tt d d
    | _, _, .db => .db
    | _, _, .named hg hd => deltaTTNamed_idempotent hg hd
    | _, _, .prim => .prim
    | _, _, .app hf hx => .app (tmDeltaTT_idempotent hf) (tmDeltaTT_idempotent hx)
    | _, _, .lam hb => .lam (tmDeltaTT_idempotent hb)
    | _, _, .imp hp hq => .imp (tmDeltaTT_idempotent hp) (tmDeltaTT_idempotent hq)
    | _, _, .all hb => .all (tmDeltaTT_idempotent hb)
    | _, _, .typeApp hf => .typeApp (tmDeltaTT_idempotent hf)
    | _, _, .typeLam hb => .typeLam (tmDeltaTT_idempotent hb)
    | _, _, .typeAll hb => .typeAll (tmDeltaTT_idempotent hb)

  theorem deltaTTNamed_idempotent {tt : TermTrie} : ∀ {n : Name} {e : TermEntry} {d : Tm},
      TtGet tt n e → DeltaTTNamed tt n e d → TmDeltaTT tt d d
    | _, _, _, _, .unfold hb => tmDeltaTT_idempotent hb
    | _, _, _, hg, .param => .named hg .param
    | _, _, _, hg, .absent => .named hg .absent
end

/-! ### `tm.nf`, `nf.*`, and `tm.norm.tt` -/

mutual
  inductive TmNf : Tm → Tm → Prop
    | db {i : UNat} : TmNf (.db i) (.db i)
    | named {n : Name} : TmNf (.named n) (.named n)
    | prim {i : UNat} : TmNf (.prim i) (.prim i)
    | app {f x f2 x2 r : Tm} :
        TmNf f f2 → TmNf x x2 → NfApp f2 x2 r → TmNf (.app f x) r
    | lam {a : Tp} {b b2 r : Tm} :
        TmNf b b2 → NfLam a b2 r → TmNf (.lam a b) r
    | imp {p q p2 q2 : Tm} :
        TmNf p p2 → TmNf q q2 → TmNf (.imp p q) (.imp p2 q2)
    | all {a : Tp} {b b2 : Tm} :
        TmNf b b2 → TmNf (.all a b) (.all a b2)
    | typeApp {f f2 r : Tm} {a : Tp} :
        TmNf f f2 → NfTApp f2 a r → TmNf (.typeApp f a) r
    | typeLam {b b2 r : Tm} :
        TmNf b b2 → NfTLam b2 r → TmNf (.typeLam b) r
    | typeAll {b b2 : Tm} :
        TmNf b b2 → TmNf (.typeAll b) (.typeAll b2)

  inductive NfApp : Tm → Tm → Tm → Prop
    | beta {a : Tp} {b x t r : Tm} :
        TmInst .z x b t → TmNf t r → NfApp (.lam a b) x r
    | db {i : UNat} {x : Tm} : NfApp (.db i) x (.app (.db i) x)
    | named {n : Name} {x : Tm} : NfApp (.named n) x (.app (.named n) x)
    | prim {i : UNat} {x : Tm} : NfApp (.prim i) x (.app (.prim i) x)
    | app {f y x : Tm} : NfApp (.app f y) x (.app (.app f y) x)
    | imp {p q x : Tm} : NfApp (.imp p q) x (.app (.imp p q) x)
    | all {a : Tp} {b x : Tm} : NfApp (.all a b) x (.app (.all a b) x)
    | typeApp {f : Tm} {a : Tp} {x : Tm} : NfApp (.typeApp f a) x (.app (.typeApp f a) x)
    | typeLam {b x : Tm} : NfApp (.typeLam b) x (.app (.typeLam b) x)
    | typeAll {b x : Tm} : NfApp (.typeAll b) x (.app (.typeAll b) x)

  inductive NfLam : Tp → Tm → Tm → Prop
    | app {a : Tp} {f x r : Tm} : NfEta a f x r → NfLam a (.app f x) r
    | db {a : Tp} {i : UNat} : NfLam a (.db i) (.lam a (.db i))
    | named {a : Tp} {n : Name} : NfLam a (.named n) (.lam a (.named n))
    | prim {a : Tp} {i : UNat} : NfLam a (.prim i) (.lam a (.prim i))
    | lam {a s : Tp} {b : Tm} : NfLam a (.lam s b) (.lam a (.lam s b))
    | imp {a : Tp} {p q : Tm} : NfLam a (.imp p q) (.lam a (.imp p q))
    | all {a s : Tp} {b : Tm} : NfLam a (.all s b) (.lam a (.all s b))
    | typeApp {a s : Tp} {f : Tm} : NfLam a (.typeApp f s) (.lam a (.typeApp f s))
    | typeLam {a : Tp} {b : Tm} : NfLam a (.typeLam b) (.lam a (.typeLam b))
    | typeAll {a : Tp} {b : Tm} : NfLam a (.typeAll b) (.lam a (.typeAll b))

  inductive NfEta : Tp → Tm → Tm → Tm → Prop
    | eta {a : Tp} {f r : Tm} :
        TmFree .z f .f → TmDown .z f r → NfEta a f (.db .z) r
    | etaFree {a : Tp} {f : Tm} :
        TmFree .z f .t → NfEta a f (.db .z) (.lam a (.app f (.db .z)))
    | noDb {a : Tp} {f : Tm} {i : UNat} :
        NfEta a f (.db (.s i)) (.lam a (.app f (.db (.s i))))
    | noNamed {a : Tp} {f : Tm} {n : Name} :
        NfEta a f (.named n) (.lam a (.app f (.named n)))
    | noPrim {a : Tp} {f : Tm} {i : UNat} :
        NfEta a f (.prim i) (.lam a (.app f (.prim i)))
    | noApp {a : Tp} {f g y : Tm} :
        NfEta a f (.app g y) (.lam a (.app f (.app g y)))
    | noLam {a s : Tp} {f b : Tm} :
        NfEta a f (.lam s b) (.lam a (.app f (.lam s b)))
    | noImp {a : Tp} {f p q : Tm} :
        NfEta a f (.imp p q) (.lam a (.app f (.imp p q)))
    | noAll {a s : Tp} {f b : Tm} :
        NfEta a f (.all s b) (.lam a (.app f (.all s b)))
    | noTApp {a s : Tp} {f g : Tm} :
        NfEta a f (.typeApp g s) (.lam a (.app f (.typeApp g s)))
    | noTLam {a : Tp} {f b : Tm} :
        NfEta a f (.typeLam b) (.lam a (.app f (.typeLam b)))
    | noTAll {a : Tp} {f b : Tm} :
        NfEta a f (.typeAll b) (.lam a (.app f (.typeAll b)))

  inductive NfTApp : Tm → Tp → Tm → Prop
    | tbeta {b : Tm} {a : Tp} {t r : Tm} :
        TmTInst .z a b t → TmNf t r → NfTApp (.typeLam b) a r
    | db {i : UNat} {a : Tp} : NfTApp (.db i) a (.typeApp (.db i) a)
    | named {n : Name} {a : Tp} : NfTApp (.named n) a (.typeApp (.named n) a)
    | prim {i : UNat} {a : Tp} : NfTApp (.prim i) a (.typeApp (.prim i) a)
    | app {f x : Tm} {a : Tp} : NfTApp (.app f x) a (.typeApp (.app f x) a)
    | lam {s a : Tp} {b : Tm} : NfTApp (.lam s b) a (.typeApp (.lam s b) a)
    | imp {p q : Tm} {a : Tp} : NfTApp (.imp p q) a (.typeApp (.imp p q) a)
    | all {s a : Tp} {b : Tm} : NfTApp (.all s b) a (.typeApp (.all s b) a)
    | typeApp {f : Tm} {s a : Tp} : NfTApp (.typeApp f s) a (.typeApp (.typeApp f s) a)
    | typeAll {b : Tm} {a : Tp} : NfTApp (.typeAll b) a (.typeApp (.typeAll b) a)

  inductive NfTLam : Tm → Tm → Prop
    | typeApp {f : Tm} {a : Tp} {r : Tm} : NfTEta f a r → NfTLam (.typeApp f a) r
    | db {i : UNat} : NfTLam (.db i) (.typeLam (.db i))
    | named {n : Name} : NfTLam (.named n) (.typeLam (.named n))
    | prim {i : UNat} : NfTLam (.prim i) (.typeLam (.prim i))
    | app {f x : Tm} : NfTLam (.app f x) (.typeLam (.app f x))
    | lam {s : Tp} {b : Tm} : NfTLam (.lam s b) (.typeLam (.lam s b))
    | imp {p q : Tm} : NfTLam (.imp p q) (.typeLam (.imp p q))
    | all {s : Tp} {b : Tm} : NfTLam (.all s b) (.typeLam (.all s b))
    | typeLam {b : Tm} : NfTLam (.typeLam b) (.typeLam (.typeLam b))
    | typeAll {b : Tm} : NfTLam (.typeAll b) (.typeLam (.typeAll b))

  inductive NfTEta : Tm → Tp → Tm → Prop
    | teta {f r : Tm} :
        TmTFree .z f .f → TmTDown .z f r → NfTEta f (.var .z) r
    | tetaFree {f : Tm} :
        TmTFree .z f .t → NfTEta f (.var .z) (.typeLam (.typeApp f (.var .z)))
    | noVar {f : Tm} {i : UNat} :
        NfTEta f (.var (.s i)) (.typeLam (.typeApp f (.var (.s i))))
    | noProp {f : Tm} :
        NfTEta f .prop (.typeLam (.typeApp f .prop))
    | noBase {f : Tm} {i : UNat} :
        NfTEta f (.base i) (.typeLam (.typeApp f (.base i)))
    | noArr {f : Tm} {a b : Tp} :
        NfTEta f (.arr a b) (.typeLam (.typeApp f (.arr a b)))
    | noAll {f : Tm} {a : Tp} :
        NfTEta f (.all a) (.typeLam (.typeApp f (.all a)))
end

inductive TmNormTT : TermTrie → Tm → Tm → Prop
  | mk {tt : TermTrie} {m d r : Tm} :
      TmDeltaTT tt m d → TmNf d r → TmNormTT tt m r

/-- Syntactic beta-normal predicate on `Tm` (no `app (lam _ _) _` or `typeApp (typeLam _) _`). -/
def isBetaNormal : Tm → Bool
  | .db _ => true
  | .named _ => true
  | .prim _ => true
  | .app (.lam _ _) _ => false
  | .app f x => isBetaNormal f && isBetaNormal x
  | .lam _ b => isBetaNormal b
  | .imp p q => isBetaNormal p && isBetaNormal q
  | .all _ b => isBetaNormal b
  | .typeApp (.typeLam _) _ => false
  | .typeApp f _ => isBetaNormal f
  | .typeLam b => isBetaNormal b
  | .typeAll b => isBetaNormal b

/-- Syntactic eta-free predicate on `Tm` (no `lam _ (app f (db 0))` with `db 0` not free in `f`,
and no `typeLam (typeApp f (var 0))` with `var 0` not free in `f`). -/
def isEtaFree : Tm → Bool
  | .db _ => true
  | .named _ => true
  | .prim _ => true
  | .app f x => isEtaFree f && isEtaFree x
  | .lam _ (.app f (.db .z)) => tmFree 0 f && isEtaFree f
  | .lam _ b => isEtaFree b
  | .imp p q => isEtaFree p && isEtaFree q
  | .all _ b => isEtaFree b
  | .typeApp f _ => isEtaFree f
  | .typeLam (.typeApp f (.var .z)) => tmTFree 0 f && isEtaFree f
  | .typeLam b => isEtaFree b
  | .typeAll b => isEtaFree b

/-- A term containing no `Tm.lam` constructors. -/
def tmNoLam : Tm → Bool
  | .db _ => true
  | .named _ => true
  | .prim _ => true
  | .app f x => tmNoLam f && tmNoLam x
  | .lam _ _ => false
  | .imp p q => tmNoLam p && tmNoLam q
  | .all _ b => tmNoLam b
  | .typeApp f _ => tmNoLam f
  | .typeLam b => tmNoLam b
  | .typeAll b => tmNoLam b

/-- Every `typeApp f _` inside the term has `tmNoLam f = true` (true for all well-typed beta-normal
Megalodon terms, since `Tp.all` only appears at prefix position). -/
def isTAppNoLam : Tm → Bool
  | .db _ => true
  | .named _ => true
  | .prim _ => true
  | .app f x => isTAppNoLam f && isTAppNoLam x
  | .lam _ b => isTAppNoLam b
  | .imp p q => isTAppNoLam p && isTAppNoLam q
  | .all _ b => isTAppNoLam b
  | .typeApp f _ => tmNoLam f && isTAppNoLam f
  | .typeLam b => isTAppNoLam b
  | .typeAll b => isTAppNoLam b

theorem isBetaNormal_app_left {f x : Tm} (h : isBetaNormal (.app f x) = true) :
    isBetaNormal f = true ∧ isBetaNormal x = true := by
  cases f with
  | lam _ _ => simp [isBetaNormal] at h
  | _ => simpa only [isBetaNormal, Bool.and_eq_true] using h

theorem isBetaNormal_typeApp_left {f : Tm} {a : Tp} (h : isBetaNormal (.typeApp f a) = true) :
    isBetaNormal f = true := by
  cases f with
  | typeLam _ => simp [isBetaNormal] at h
  | _ => exact h

theorem isEtaFree_lam_body {a : Tp} {b : Tm} (h : isEtaFree (.lam a b) = true) :
    isEtaFree b = true := by
  cases b with
  | app f x =>
    cases x with
    | db i =>
      cases i with
      | z =>
        simp only [isEtaFree, Bool.and_eq_true] at h ⊢
        exact ⟨h.2, trivial⟩
      | s j => exact h
    | _ => exact h
  | _ => exact h

theorem isEtaFree_typeLam_body {b : Tm} (h : isEtaFree (.typeLam b) = true) :
    isEtaFree b = true := by
  cases b with
  | typeApp f a =>
    cases a with
    | var i =>
      cases i with
      | z =>
        simp only [isEtaFree, Bool.and_eq_true] at h ⊢
        exact h.2
      | s j => exact h
    | _ => exact h
  | _ => exact h

theorem eshift_ne_of_tmFree {c : Nat} {f : Tm} (hf : tmFree c f = true) (g : ETm) :
    eshift c 1 g ≠ erase f := by
  induction f generalizing c g with
  | db i =>
    simp only [tmFree, beq_iff_eq] at hf
    intro heq
    cases g with
    | db j =>
      simp only [eshift, PolymorphicBetaEtaConfluence.pshift, erase,
        PolymorphicBetaEtaConfluence.PolyTm.db.injEq] at heq
      split at heq <;> omega
    | _ => simp [eshift, PolymorphicBetaEtaConfluence.pshift, erase] at heq
  | named _ | prim _ => simp [tmFree] at hf
  | app f x ihf ihx =>
    simp only [tmFree, Bool.or_eq_true] at hf
    intro heq
    cases g with
    | app gf gx =>
      simp only [eshift, PolymorphicBetaEtaConfluence.pshift, erase,
        PolymorphicBetaEtaConfluence.PolyTm.app.injEq] at heq
      rcases hf with h1 | h2
      · exact ihf h1 gf heq.1
      · exact ihx h2 gx heq.2
    | _ => simp [eshift, PolymorphicBetaEtaConfluence.pshift, erase] at heq
  | lam _ b ih =>
    intro heq
    cases g with
    | lam gb =>
      simp only [eshift, PolymorphicBetaEtaConfluence.pshift, erase,
        PolymorphicBetaEtaConfluence.PolyTm.lam.injEq] at heq
      exact ih hf gb heq
    | _ => simp [eshift, PolymorphicBetaEtaConfluence.pshift, erase] at heq
  | imp p q ihp ihq =>
    simp only [tmFree, Bool.or_eq_true] at hf
    intro heq
    cases g with
    | bin _ gp gq =>
      simp only [eshift, PolymorphicBetaEtaConfluence.pshift, erase, ETm.imp,
        PolymorphicBetaEtaConfluence.PolyTm.bin.injEq, true_and] at heq
      rcases hf with h1 | h2
      · exact ihp h1 gp heq.1
      · exact ihq h2 gq heq.2
    | _ => simp [eshift, PolymorphicBetaEtaConfluence.pshift, erase, ETm.imp] at heq
  | all _ b ih =>
    intro heq
    cases g with
    | bind _ _ gb =>
      simp only [eshift, PolymorphicBetaEtaConfluence.pshift, erase, ETm.all,
        PolymorphicBetaEtaConfluence.PolyTm.bind.injEq, true_and] at heq
      exact ih hf gb heq.2
    | _ => simp [eshift, PolymorphicBetaEtaConfluence.pshift, erase, ETm.all] at heq
  | typeApp f _ ih =>
    intro heq
    cases g with
    | typeApp gf _ =>
      simp only [eshift, PolymorphicBetaEtaConfluence.pshift, erase,
        PolymorphicBetaEtaConfluence.PolyTm.typeApp.injEq] at heq
      exact ih hf gf heq.1
    | _ => simp [eshift, PolymorphicBetaEtaConfluence.pshift, erase] at heq
  | typeLam b ih =>
    intro heq
    cases g with
    | typeLam gb =>
      simp only [eshift, PolymorphicBetaEtaConfluence.pshift, erase,
        PolymorphicBetaEtaConfluence.PolyTm.typeLam.injEq] at heq
      exact ih hf gb heq
    | _ => simp [eshift, PolymorphicBetaEtaConfluence.pshift, erase] at heq
  | typeAll b ih =>
    intro heq
    cases g with
    | tbind _ gb =>
      simp only [eshift, PolymorphicBetaEtaConfluence.pshift, erase, ETm.typeAll,
        PolymorphicBetaEtaConfluence.PolyTm.tbind.injEq, true_and] at heq
      exact ih hf gb heq
    | _ => simp [eshift, PolymorphicBetaEtaConfluence.pshift, erase, ETm.typeAll] at heq

theorem tpShift_ne_of_tpFree {c : Nat} {a : Tp} (ha : tpFree c a = true) (g : Tp) :
    tpShift c 1 g ≠ a := by
  induction a generalizing c g with
  | var i =>
    simp only [tpFree, beq_iff_eq] at ha
    intro heq
    cases g with
    | var j =>
      simp only [tpShift, Tp.var.injEq] at heq
      split at heq
      · have := congrArg UNat.toNat heq; omega
      · have := congrArg UNat.toNat heq; rw [UNat.toNat_ofNat] at this; omega
    | _ => simp [tpShift] at heq
  | prop | base _ => simp [tpFree] at ha
  | arr x y ihx ihy =>
    simp only [tpFree, Bool.or_eq_true] at ha
    intro heq
    cases g with
    | arr gx gy =>
      simp only [tpShift, Tp.arr.injEq] at heq
      rcases ha with h1 | h2
      · exact ihx h1 gx heq.1
      · exact ihy h2 gy heq.2
    | _ => simp [tpShift] at heq
  | all b ih =>
    intro heq
    cases g with
    | all gb =>
      simp only [tpShift, Tp.all.injEq] at heq
      exact ih ha gb heq
    | _ => simp [tpShift] at heq

theorem etshift_ne_of_tmTFree_of_noLam {c : Nat} {f : Tm}
    (hnl : tmNoLam f = true) (hf : tmTFree c f = true) (g : ETm) :
    etshift c 1 g ≠ erase f := by
  induction f generalizing c g with
  | db _ | named _ | prim _ => simp [tmTFree] at hf
  | app f x ihf ihx =>
    simp only [tmNoLam, Bool.and_eq_true] at hnl
    simp only [tmTFree, Bool.or_eq_true] at hf
    intro heq
    cases g with
    | app gf gx =>
      simp only [etshift, PolymorphicBetaEtaConfluence.ptshift, erase,
        PolymorphicBetaEtaConfluence.PolyTm.app.injEq] at heq
      rcases hf with h1 | h2
      · exact ihf hnl.1 h1 gf heq.1
      · exact ihx hnl.2 h2 gx heq.2
    | _ => simp [etshift, PolymorphicBetaEtaConfluence.ptshift, erase] at heq
  | lam _ _ => simp [tmNoLam] at hnl
  | imp p q ihp ihq =>
    simp only [tmNoLam, Bool.and_eq_true] at hnl
    simp only [tmTFree, Bool.or_eq_true] at hf
    intro heq
    cases g with
    | bin _ gp gq =>
      simp only [etshift, PolymorphicBetaEtaConfluence.ptshift, erase, ETm.imp,
        PolymorphicBetaEtaConfluence.PolyTm.bin.injEq, true_and] at heq
      rcases hf with h1 | h2
      · exact ihp hnl.1 h1 gp heq.1
      · exact ihq hnl.2 h2 gq heq.2
    | _ => simp [etshift, PolymorphicBetaEtaConfluence.ptshift, erase, ETm.imp] at heq
  | all a b ih =>
    simp only [tmTFree, Bool.or_eq_true] at hf
    intro heq
    cases g with
    | bind _ ga gb =>
      simp only [etshift, PolymorphicBetaEtaConfluence.ptshift, mgTypeOps, erase, ETm.all,
        PolymorphicBetaEtaConfluence.PolyTm.bind.injEq, true_and] at heq
      rcases hf with h1 | h2
      · exact tpShift_ne_of_tpFree h1 ga heq.1
      · exact ih hnl h2 gb heq.2
    | _ => simp [etshift, PolymorphicBetaEtaConfluence.ptshift, erase, ETm.all] at heq
  | typeApp f a ih =>
    simp only [tmTFree, Bool.or_eq_true] at hf
    intro heq
    cases g with
    | typeApp gf ga =>
      simp only [etshift, PolymorphicBetaEtaConfluence.ptshift, mgTypeOps, erase,
        PolymorphicBetaEtaConfluence.PolyTm.typeApp.injEq] at heq
      rcases hf with h1 | h2
      · exact ih hnl h1 gf heq.1
      · exact tpShift_ne_of_tpFree h2 ga heq.2
    | _ => simp [etshift, PolymorphicBetaEtaConfluence.ptshift, erase] at heq
  | typeLam b ih =>
    intro heq
    cases g with
    | typeLam gb =>
      simp only [etshift, PolymorphicBetaEtaConfluence.ptshift, erase,
        PolymorphicBetaEtaConfluence.PolyTm.typeLam.injEq] at heq
      exact ih hnl hf gb heq
    | _ => simp [etshift, PolymorphicBetaEtaConfluence.ptshift, erase] at heq
  | typeAll b ih =>
    intro heq
    cases g with
    | tbind _ gb =>
      simp only [etshift, PolymorphicBetaEtaConfluence.ptshift, erase, ETm.typeAll,
        PolymorphicBetaEtaConfluence.PolyTm.tbind.injEq, true_and] at heq
      exact ih hnl hf gb heq
    | _ => simp [etshift, PolymorphicBetaEtaConfluence.ptshift, erase, ETm.typeAll] at heq

theorem isBetaNormal_of_shift {c k : Nat} {m : Tm} (h : isBetaNormal (tmShift c k m) = true) :
    isBetaNormal m = true := by
  induction m generalizing c with
  | db _ | named _ | prim _ => rfl
  | app f x ihf ihx =>
    have ⟨h1, h2⟩ := isBetaNormal_app_left h
    have hf := ihf h1
    have hx := ihx h2
    cases f with
    | lam _ _ => simp [tmShift, isBetaNormal] at h
    | _ =>
      change (isBetaNormal _ && isBetaNormal x) = true
      rw [Bool.and_eq_true]; exact ⟨hf, hx⟩
  | lam _ b ih => exact ih h
  | imp p q ihp ihq =>
    simp only [tmShift, isBetaNormal, Bool.and_eq_true] at h ⊢
    exact ⟨ihp h.1, ihq h.2⟩
  | all _ b ih => exact ih h
  | typeApp f a ih =>
    have hf := ih (isBetaNormal_typeApp_left h)
    cases f with
    | typeLam _ => simp [tmShift, isBetaNormal] at h
    | _ => exact hf
  | typeLam b ih => exact ih h
  | typeAll b ih => exact ih h

theorem isBetaNormal_of_tshift {c k : Nat} {m : Tm} (h : isBetaNormal (tmTShift c k m) = true) :
    isBetaNormal m = true := by
  induction m generalizing c with
  | db _ | named _ | prim _ => rfl
  | app f x ihf ihx =>
    have ⟨h1, h2⟩ := isBetaNormal_app_left h
    have hf := ihf h1
    have hx := ihx h2
    cases f with
    | lam _ _ => simp [tmTShift, isBetaNormal] at h
    | _ =>
      change (isBetaNormal _ && isBetaNormal x) = true
      rw [Bool.and_eq_true]; exact ⟨hf, hx⟩
  | lam _ b ih => exact ih h
  | imp p q ihp ihq =>
    simp only [tmTShift, isBetaNormal, Bool.and_eq_true] at h ⊢
    exact ⟨ihp h.1, ihq h.2⟩
  | all _ b ih => exact ih h
  | typeApp f a ih =>
    have hf := ih (isBetaNormal_typeApp_left h)
    cases f with
    | typeLam _ => simp [tmTShift, isBetaNormal] at h
    | _ => exact hf
  | typeLam b ih => exact ih h
  | typeAll b ih => exact ih h

theorem tmFree_shift_lt {k c j : Nat} (hlt : k < c) (m : Tm) :
    tmFree k (tmShift c j m) = tmFree k m := by
  induction m generalizing k c with
  | db i =>
    simp only [tmShift]
    split
    · rfl
    · simp only [tmFree, UNat.toNat_ofNat]
      have h1 : j + i.toNat ≠ k := by omega
      have h2 : i.toNat ≠ k := by omega
      rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
  | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmShift, tmFree, ihf hlt, ihx hlt]
  | lam _ b ih => exact ih (by omega)
  | imp p q ihp ihq => simp [tmShift, tmFree, ihp hlt, ihq hlt]
  | all _ b ih => exact ih (by omega)
  | typeApp f _ ih => exact ih hlt
  | typeLam b ih => exact ih hlt
  | typeAll b ih => exact ih hlt

theorem tmFree_shift_ge {k c j : Nat} (hle : c ≤ k) (m : Tm) :
    tmFree (k + j) (tmShift c j m) = tmFree k m := by
  induction m generalizing k c with
  | db i =>
    simp only [tmShift]
    split
    · simp only [tmFree]
      have h1 : i.toNat ≠ k + j := by omega
      have h2 : i.toNat ≠ k := by omega
      rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
    · simp only [tmFree, UNat.toNat_ofNat]
      by_cases h : i.toNat = k
      · have hsum : j + i.toNat = k + j := by omega
        rw [beq_iff_eq.mpr hsum, beq_iff_eq.mpr h]
      · have h1 : j + i.toNat ≠ k + j := by omega
        rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h]
  | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmShift, tmFree, ihf hle, ihx hle]
  | lam _ b ih =>
    have h' := ih (k := k + 1) (c := c + 1) (by omega)
    simpa [tmShift, tmFree, Nat.add_right_comm] using h'
  | imp p q ihp ihq => simp [tmShift, tmFree, ihp hle, ihq hle]
  | all _ b ih =>
    have h' := ih (k := k + 1) (c := c + 1) (by omega)
    simpa [tmShift, tmFree, Nat.add_right_comm] using h'
  | typeApp f _ ih => exact ih hle
  | typeLam b ih => exact ih hle
  | typeAll b ih => exact ih hle

@[simp] theorem tmTFree_shift (k c j : Nat) (m : Tm) :
    tmTFree k (tmShift c j m) = tmTFree k m := by
  induction m generalizing k c with
  | db i => simp only [tmShift]; split <;> rfl
  | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmShift, tmTFree, ihf, ihx]
  | lam _ b ih => simp [tmShift, tmTFree, ih]
  | imp p q ihp ihq => simp [tmShift, tmTFree, ihp, ihq]
  | all _ b ih => simp [tmShift, tmTFree, ih]
  | typeApp f _ ih => simp [tmShift, tmTFree, ih]
  | typeLam b ih => exact ih (k := k + 1) (c := c)
  | typeAll b ih => exact ih (k := k + 1) (c := c)

@[simp] theorem tmFree_tshift (k c j : Nat) (m : Tm) :
    tmFree k (tmTShift c j m) = tmFree k m := by
  induction m generalizing k c <;> simp [tmTShift, tmFree, *]

theorem tpFree_shift_lt {k c j : Nat} (hlt : k < c) (a : Tp) :
    tpFree k (tpShift c j a) = tpFree k a := by
  induction a generalizing k c with
  | var i =>
    simp only [tpShift]
    split
    · rfl
    · simp only [tpFree, UNat.toNat_ofNat]
      have h1 : j + i.toNat ≠ k := by omega
      have h2 : i.toNat ≠ k := by omega
      rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
  | prop | base _ => rfl
  | arr x y ihx ihy => simp [tpShift, tpFree, ihx hlt, ihy hlt]
  | all b ih => exact ih (by omega)

theorem tmTFree_tshift_lt {k c j : Nat} (hlt : k < c) (m : Tm) :
    tmTFree k (tmTShift c j m) = tmTFree k m := by
  induction m generalizing k c with
  | db _ | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmTShift, tmTFree, ihf hlt, ihx hlt]
  | lam a b ih => simp [tmTShift, tmTFree, tpFree_shift_lt hlt, ih hlt]
  | imp p q ihp ihq => simp [tmTShift, tmTFree, ihp hlt, ihq hlt]
  | all a b ih => simp [tmTShift, tmTFree, tpFree_shift_lt hlt, ih hlt]
  | typeApp f a ih => simp [tmTShift, tmTFree, tpFree_shift_lt hlt, ih hlt]
  | typeLam b ih => exact ih (by omega)
  | typeAll b ih => exact ih (by omega)

theorem isEtaFree_shift {c k : Nat} {m : Tm} (h : isEtaFree m = true) :
    isEtaFree (tmShift c k m) = true := by
  induction m generalizing c with
  | db i => simp only [tmShift]; split <;> rfl
  | named _ | prim _ => rfl
  | app f x ihf ihx =>
    simp only [isEtaFree, Bool.and_eq_true] at h
    simp only [tmShift, isEtaFree, Bool.and_eq_true]
    exact ⟨ihf h.1, ihx h.2⟩
  | lam a b ih =>
    cases b with
    | app f x =>
      cases x with
      | db i =>
        cases i with
        | z =>
          simp only [isEtaFree, Bool.and_eq_true] at h
          have h0 : (0 : Nat) < c + 1 := Nat.zero_lt_succ c
          have hh := ih (c := c + 1) (by simp only [isEtaFree, Bool.and_eq_true]; exact ⟨h.2, trivial⟩)
          simp only [tmShift, UNat.toNat_z, h0, ite_true, isEtaFree, Bool.and_eq_true] at hh ⊢
          exact ⟨by rw [tmFree_shift_lt h0]; exact h.1, hh.1⟩
        | s j =>
          have hh := ih (c := c + 1) h
          simp only [tmShift] at hh ⊢
          split
          · exact hh
          · have hne : UNat.ofNat (k + (UNat.s j).toNat) ≠ .z := by
              intro hz; have := congrArg UNat.toNat hz; rw [UNat.toNat_ofNat] at this; simp [UNat.toNat] at this
            cases hof : UNat.ofNat (k + (UNat.s j).toNat) with
            | z => exact absurd hof hne
            | s j' =>
              rw [hof] at hh
              exact hh
      | named _ | prim _ | app _ _ | lam _ _ | imp _ _ | all _ _ | typeApp _ _ | typeLam _ | typeAll _ =>
        exact ih (c := c + 1) h
    | db _ => simp only [tmShift]; split <;> rfl
    | named _ | prim _ => rfl
    | lam _ _ | imp _ _ | all _ _ | typeApp _ _ | typeLam _ | typeAll _ => exact ih (c := c + 1) h
  | imp p q ihp ihq =>
    simp only [isEtaFree, Bool.and_eq_true] at h
    simp only [tmShift, isEtaFree, Bool.and_eq_true]
    exact ⟨ihp h.1, ihq h.2⟩
  | all _ b ih => exact ih h
  | typeApp f _ ih => exact ih h
  | typeLam b ih =>
    cases b with
    | typeApp f a =>
      cases a with
      | var i =>
        cases i with
        | z =>
          simp only [isEtaFree, Bool.and_eq_true] at h
          have hh := ih (c := c) h.2
          simp only [tmShift, isEtaFree, Bool.and_eq_true, tmTFree_shift] at hh ⊢
          exact ⟨h.1, hh⟩
        | s j => exact ih (c := c) h
      | _ => exact ih (c := c) h
    | db _ => simp only [tmShift]; split <;> rfl
    | named _ | prim _ => rfl
    | app _ _ | lam _ _ | imp _ _ | all _ _ | typeLam _ | typeAll _ => exact ih (c := c) h
  | typeAll b ih => exact ih h

theorem isEtaFree_of_shift {c k : Nat} {m : Tm} (h : isEtaFree (tmShift c k m) = true) :
    isEtaFree m = true := by
  induction m generalizing c with
  | db _ | named _ | prim _ => rfl
  | app f x ihf ihx =>
    simp only [tmShift, isEtaFree, Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1, ihx h.2⟩
  | lam a b ih =>
    cases b with
    | app f x =>
      cases x with
      | db i =>
        cases i with
        | z =>
          have h0 : (0 : Nat) < c + 1 := Nat.zero_lt_succ c
          simp only [tmShift, UNat.toNat_z, h0, ite_true, isEtaFree, Bool.and_eq_true] at h ⊢
          rw [tmFree_shift_lt h0] at h
          have hf := ih (c := c + 1) (by simp [tmShift, isEtaFree, h.2])
          simp only [isEtaFree, Bool.and_eq_true] at hf
          exact ⟨h.1, hf.1⟩
        | s j =>
          simp only [tmShift] at h
          have hb := isEtaFree_lam_body h
          exact ih hb
      | _ => exact ih (isEtaFree_lam_body h)
    | _ => exact ih (isEtaFree_lam_body h)
  | imp p q ihp ihq =>
    simp only [tmShift, isEtaFree, Bool.and_eq_true] at h ⊢
    exact ⟨ihp h.1, ihq h.2⟩
  | all _ b ih => exact ih h
  | typeApp f _ ih => exact ih h
  | typeLam b ih =>
    cases b with
    | typeApp f a =>
      cases a with
      | var i =>
        cases i with
        | z =>
          simp only [tmShift, isEtaFree, Bool.and_eq_true, tmTFree_shift] at h ⊢
          exact ⟨h.1, ih (c := c) (by simp [tmShift, isEtaFree, h.2])⟩
        | s j => exact ih (isEtaFree_typeLam_body h)
      | _ => exact ih (isEtaFree_typeLam_body h)
    | _ => exact ih (isEtaFree_typeLam_body h)
  | typeAll b ih => exact ih h

theorem isEtaFree_of_tshift {c k : Nat} {m : Tm} (h : isEtaFree (tmTShift c k m) = true) :
    isEtaFree m = true := by
  induction m generalizing c with
  | db _ | named _ | prim _ => rfl
  | app f x ihf ihx =>
    simp only [tmTShift, isEtaFree, Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1, ihx h.2⟩
  | lam a b ih =>
    cases b with
    | app f x =>
      cases x with
      | db i =>
        cases i with
        | z =>
          simp only [tmTShift, isEtaFree, Bool.and_eq_true, tmFree_tshift] at h ⊢
          have hf := ih (c := c) (by simp [tmTShift, isEtaFree, h.2])
          simp only [isEtaFree, Bool.and_eq_true] at hf
          exact ⟨h.1, hf.1⟩
        | s j => exact ih (isEtaFree_lam_body h)
      | _ => exact ih (isEtaFree_lam_body h)
    | _ => exact ih (isEtaFree_lam_body h)
  | imp p q ihp ihq =>
    simp only [tmTShift, isEtaFree, Bool.and_eq_true] at h ⊢
    exact ⟨ihp h.1, ihq h.2⟩
  | all _ b ih => exact ih h
  | typeApp f _ ih => exact ih h
  | typeLam b ih =>
    cases b with
    | typeApp f a =>
      cases a with
      | var i =>
        cases i with
        | z =>
          have h0 : (0 : Nat) < c + 1 := Nat.zero_lt_succ c
          simp only [tmTShift, tpShift, UNat.toNat_z, h0, ite_true, isEtaFree, Bool.and_eq_true] at h ⊢
          rw [tmTFree_tshift_lt h0] at h
          exact ⟨h.1, ih (c := c + 1) (by simp [tmTShift, isEtaFree, h.2])⟩
        | s j => exact ih (isEtaFree_typeLam_body h)
      | _ => exact ih (isEtaFree_typeLam_body h)
    | _ => exact ih (isEtaFree_typeLam_body h)
  | typeAll b ih => exact ih h

@[simp] theorem efv_etshift (c k : Nat) (m : ETm) : efv (etshift c k m) = efv m :=
  PolymorphicBetaEtaConfluence.pfv_ptshift mgTypeOps c k m

@[simp] theorem efv_etinst (d : Nat) (t : Tp) (m : ETm) : efv (etinst d t m) = efv m :=
  PolymorphicBetaEtaConfluence.pfv_ptinst mgTypeOps d t m

theorem efv_eStep_star_le {u v : ETm} (h : Relation.ReflTransGen EStep u v) : efv v ≤ efv u :=
  PolymorphicBetaEtaConfluence.pfv_step_star_le h

/-! Every `TmNf` result preserves `tmBindClosed`, is beta-normal and eta-free, and is reachable
by `Relation.ReflTransGen EStep` on erasures. -/
mutual
  theorem tmNf_props : ∀ {m r : Tm}, TmNf m r → tmBindClosed m = true →
      tmBindClosed r = true ∧ isBetaNormal r = true ∧ isEtaFree r = true ∧
        Relation.ReflTransGen EStep (erase m) (erase r)
    | _, _, .db, _ => ⟨rfl, rfl, rfl, .refl⟩
    | _, _, .named, _ => ⟨rfl, rfl, rfl, .refl⟩
    | _, _, .prim, _ => ⟨rfl, rfl, rfl, .refl⟩
    | .app f x, r, .app hf hx happ, hp => by
      simp only [tmBindClosed, Bool.and_eq_true] at hp
      obtain ⟨hpf, hbf, hef, hsf⟩ := tmNf_props hf hp.1
      obtain ⟨hpx, hbx, hex, hsx⟩ := tmNf_props hx hp.2
      obtain ⟨hpr, hbr, her, hsr⟩ := nfApp_props happ hpf hpx hbf hbx hef hex
      have h1 : Relation.ReflTransGen EStep (PolyTm.app (erase f) (erase x)) (PolyTm.app (erase _) (erase _)) :=
        Relation.ReflTransGen.trans
          (hsf.lift (fun u => PolyTm.app u (erase x))
            (fun _ _ s => s.elim (fun p => Or.inl (.app p (eParBeta_refl _))) (fun e => Or.inr (.appL e))))
          (hsx.lift (fun u => PolyTm.app (erase _) u)
            (fun _ _ s => s.elim (fun p => Or.inl (.app (eParBeta_refl _) p)) (fun e => Or.inr (.appR e))))
      exact ⟨hpr, hbr, her, Relation.ReflTransGen.trans h1 hsr⟩
    | .lam a b, r, .lam hb hlam, hp => by
      obtain ⟨hpb, hbb, heb, hsb⟩ := tmNf_props hb hp
      obtain ⟨hpr, hbr, her, hsr⟩ := nfLam_props hlam hpb hbb heb
      have h1 : Relation.ReflTransGen EStep (PolyTm.lam (erase b)) (PolyTm.lam (erase _)) :=
        hsb.lift PolyTm.lam
          (fun _ _ s => s.elim (fun p => Or.inl (.lam p)) (fun e => Or.inr (.lam e)))
      exact ⟨hpr, hbr, her, Relation.ReflTransGen.trans h1 hsr⟩
    | .imp p q, _, .imp hp1 hq1, hp => by
      simp only [tmBindClosed, Bool.and_eq_true] at hp
      obtain ⟨hpp, hbp, hep, hsp⟩ := tmNf_props hp1 hp.1
      obtain ⟨hpq, hbq, heq, hsq⟩ := tmNf_props hq1 hp.2
      have h1 : Relation.ReflTransGen EStep (ETm.imp (erase p) (erase q)) (ETm.imp (erase _) (erase _)) :=
        Relation.ReflTransGen.trans
          (hsp.lift (fun u => ETm.imp u (erase q))
            (fun _ _ s => s.elim (fun p => Or.inl (.bin p (eParBeta_refl _))) (fun e => Or.inr (.binL e))))
          (hsq.lift (fun u => ETm.imp (erase _) u)
            (fun _ _ s => s.elim (fun p => Or.inl (.bin (eParBeta_refl _) p)) (fun e => Or.inr (.binR e))))
      exact ⟨by simp only [tmBindClosed, Bool.and_eq_true]; exact ⟨hpp, hpq⟩,
        by simp only [isBetaNormal, Bool.and_eq_true]; exact ⟨hbp, hbq⟩,
        by simp only [isEtaFree, Bool.and_eq_true]; exact ⟨hep, heq⟩, h1⟩
    | .all a b, _, .all hb, hp => by
      obtain ⟨hpb, hbb, heb, hsb⟩ := tmNf_props hb hp
      have h1 : Relation.ReflTransGen EStep (ETm.all a (erase b)) (ETm.all a (erase _)) :=
        hsb.lift (ETm.all a)
          (fun _ _ s => s.elim (fun p => Or.inl (.bind p)) (fun e => Or.inr (.bind e)))
      exact ⟨hpb, hbb, heb, h1⟩
    | .typeApp f a, r, .typeApp hf htapp, hp => by
      obtain ⟨hpf, hbf, hef, hsf⟩ := tmNf_props hf hp
      obtain ⟨hpr, hbr, her, hsr⟩ := nfTApp_props htapp hpf hbf hef
      have h1 : Relation.ReflTransGen EStep (PolyTm.typeApp (erase f) a) (PolyTm.typeApp (erase _) a) :=
        hsf.lift (fun u => PolyTm.typeApp u a)
          (fun _ _ s => s.elim (fun p => Or.inl (.typeApp p)) (fun e => Or.inr (.typeApp e)))
      exact ⟨hpr, hbr, her, Relation.ReflTransGen.trans h1 hsr⟩
    | .typeLam b, r, .typeLam (b2 := b2) hb htlam, hp => by
      simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨hpb, hbb, heb, hsb⟩ := tmNf_props hb hp.2
      have hfv : tmFv b2 = 0 := by
        have hle := efv_eStep_star_le hsb
        rw [efv_erase, efv_erase, hp.1] at hle; omega
      obtain ⟨hpr, hbr, her, hsr⟩ := nfTLam_props htlam hfv hpb hbb heb
      have h1 : Relation.ReflTransGen EStep (PolyTm.typeLam (erase b)) (PolyTm.typeLam (erase b2)) :=
        hsb.lift PolyTm.typeLam
          (fun _ _ s => s.elim (fun p => Or.inl (.typeLam p)) (fun e => Or.inr (.typeLam e)))
      exact ⟨hpr, hbr, her, Relation.ReflTransGen.trans h1 hsr⟩
    | .typeAll b, _, .typeAll (b2 := b2) hb, hp => by
      simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨hpb, hbb, heb, hsb⟩ := tmNf_props hb hp.2
      have hfv : tmFv b2 = 0 := by
        have hle := efv_eStep_star_le hsb
        rw [efv_erase, efv_erase, hp.1] at hle; omega
      have h1 : Relation.ReflTransGen EStep (ETm.typeAll (erase b)) (ETm.typeAll (erase b2)) :=
        hsb.lift ETm.typeAll
          (fun _ _ s => s.elim (fun p => Or.inl (.tbind p)) (fun e => Or.inr (.tbind e)))
      exact ⟨by change ((tmFv b2 == 0) && tmBindClosed b2) = true; rw [Bool.and_eq_true, beq_iff_eq]; exact ⟨hfv, hpb⟩, hbb, heb, h1⟩

  theorem nfApp_props : ∀ {f x r : Tm}, NfApp f x r →
      tmBindClosed f = true → tmBindClosed x = true →
      isBetaNormal f = true → isBetaNormal x = true →
      isEtaFree f = true → isEtaFree x = true →
      tmBindClosed r = true ∧ isBetaNormal r = true ∧ isEtaFree r = true ∧
        Relation.ReflTransGen EStep (PolyTm.app (erase f) (erase x)) (erase r)
    | .lam a b, x, r, .beta (t := t) hinst hnf, hpf, hpx, _, _, _, _ => by
      have ht : t = tmInst 0 x b := tmInst_iff.mp hinst
      have hpb : tmBindClosed b = true := hpf
      have hpt : tmBindClosed t = true := ht ▸ tmBindClosed_inst hpx hpb
      obtain ⟨hpr, hbr, her, hsr⟩ := tmNf_props hnf hpt
      have hstep : EStep (PolyTm.app (PolyTm.lam (erase b)) (erase x)) (erase t) := by
        rw [ht, erase_inst_of_bindClosed hpb]
        exact Or.inl (.beta (eParBeta_refl _) (eParBeta_refl _))
      exact ⟨hpr, hbr, her, Relation.ReflTransGen.head hstep hsr⟩
    | .db _, _, _, .db, hpf, hpx, hbf, hbx, hef, hex =>
      ⟨by change tmBindClosed _ && tmBindClosed _ = true; rw [Bool.and_eq_true]; exact ⟨hpf, hpx⟩,
       by change isBetaNormal _ && isBetaNormal _ = true; rw [Bool.and_eq_true]; exact ⟨hbf, hbx⟩,
       by change isEtaFree _ && isEtaFree _ = true; rw [Bool.and_eq_true]; exact ⟨hef, hex⟩, .refl⟩
    | .named _, _, _, .named, hpf, hpx, hbf, hbx, hef, hex =>
      ⟨by change tmBindClosed _ && tmBindClosed _ = true; rw [Bool.and_eq_true]; exact ⟨hpf, hpx⟩,
       by change isBetaNormal _ && isBetaNormal _ = true; rw [Bool.and_eq_true]; exact ⟨hbf, hbx⟩,
       by change isEtaFree _ && isEtaFree _ = true; rw [Bool.and_eq_true]; exact ⟨hef, hex⟩, .refl⟩
    | .prim _, _, _, .prim, hpf, hpx, hbf, hbx, hef, hex =>
      ⟨by change tmBindClosed _ && tmBindClosed _ = true; rw [Bool.and_eq_true]; exact ⟨hpf, hpx⟩,
       by change isBetaNormal _ && isBetaNormal _ = true; rw [Bool.and_eq_true]; exact ⟨hbf, hbx⟩,
       by change isEtaFree _ && isEtaFree _ = true; rw [Bool.and_eq_true]; exact ⟨hef, hex⟩, .refl⟩
    | .app _ _, _, _, .app, hpf, hpx, hbf, hbx, hef, hex =>
      ⟨by change tmBindClosed _ && tmBindClosed _ = true; rw [Bool.and_eq_true]; exact ⟨hpf, hpx⟩,
       by change isBetaNormal _ && isBetaNormal _ = true; rw [Bool.and_eq_true]; exact ⟨hbf, hbx⟩,
       by change isEtaFree _ && isEtaFree _ = true; rw [Bool.and_eq_true]; exact ⟨hef, hex⟩, .refl⟩
    | .imp _ _, _, _, .imp, hpf, hpx, hbf, hbx, hef, hex =>
      ⟨by change tmBindClosed _ && tmBindClosed _ = true; rw [Bool.and_eq_true]; exact ⟨hpf, hpx⟩,
       by change isBetaNormal _ && isBetaNormal _ = true; rw [Bool.and_eq_true]; exact ⟨hbf, hbx⟩,
       by change isEtaFree _ && isEtaFree _ = true; rw [Bool.and_eq_true]; exact ⟨hef, hex⟩, .refl⟩
    | .all _ _, _, _, .all, hpf, hpx, hbf, hbx, hef, hex =>
      ⟨by change tmBindClosed _ && tmBindClosed _ = true; rw [Bool.and_eq_true]; exact ⟨hpf, hpx⟩,
       by change isBetaNormal _ && isBetaNormal _ = true; rw [Bool.and_eq_true]; exact ⟨hbf, hbx⟩,
       by change isEtaFree _ && isEtaFree _ = true; rw [Bool.and_eq_true]; exact ⟨hef, hex⟩, .refl⟩
    | .typeApp _ _, _, _, .typeApp, hpf, hpx, hbf, hbx, hef, hex =>
      ⟨by change tmBindClosed _ && tmBindClosed _ = true; rw [Bool.and_eq_true]; exact ⟨hpf, hpx⟩,
       by change isBetaNormal _ && isBetaNormal _ = true; rw [Bool.and_eq_true]; exact ⟨hbf, hbx⟩,
       by change isEtaFree _ && isEtaFree _ = true; rw [Bool.and_eq_true]; exact ⟨hef, hex⟩, .refl⟩
    | .typeLam _, _, _, .typeLam, hpf, hpx, hbf, hbx, hef, hex =>
      ⟨by change tmBindClosed _ && tmBindClosed _ = true; rw [Bool.and_eq_true]; exact ⟨hpf, hpx⟩,
       by change isBetaNormal _ && isBetaNormal _ = true; rw [Bool.and_eq_true]; exact ⟨hbf, hbx⟩,
       by change isEtaFree _ && isEtaFree _ = true; rw [Bool.and_eq_true]; exact ⟨hef, hex⟩, .refl⟩
    | .typeAll _, _, _, .typeAll, hpf, hpx, hbf, hbx, hef, hex =>
      ⟨by change tmBindClosed _ && tmBindClosed _ = true; rw [Bool.and_eq_true]; exact ⟨hpf, hpx⟩,
       by change isBetaNormal _ && isBetaNormal _ = true; rw [Bool.and_eq_true]; exact ⟨hbf, hbx⟩,
       by change isEtaFree _ && isEtaFree _ = true; rw [Bool.and_eq_true]; exact ⟨hef, hex⟩, .refl⟩

  theorem nfLam_props : ∀ {a : Tp} {b r : Tm}, NfLam a b r →
      tmBindClosed b = true → isBetaNormal b = true → isEtaFree b = true →
      tmBindClosed r = true ∧ isBetaNormal r = true ∧ isEtaFree r = true ∧
        Relation.ReflTransGen EStep (PolyTm.lam (erase b)) (erase r)
    | _, _, _, .app heta, hpb, hbb, heb => nfEta_props heta hpb hbb heb
    | _, _, _, .db, hpb, hbb, heb => ⟨hpb, hbb, heb, .refl⟩
    | _, _, _, .named, hpb, hbb, heb => ⟨hpb, hbb, heb, .refl⟩
    | _, _, _, .prim, hpb, hbb, heb => ⟨hpb, hbb, heb, .refl⟩
    | _, _, _, .lam, hpb, hbb, heb => ⟨hpb, hbb, heb, .refl⟩
    | _, _, _, .imp, hpb, hbb, heb => ⟨hpb, hbb, heb, .refl⟩
    | _, _, _, .all, hpb, hbb, heb => ⟨hpb, hbb, heb, .refl⟩
    | _, _, _, .typeApp, hpb, hbb, heb => ⟨hpb, hbb, heb, .refl⟩
    | _, _, _, .typeLam, hpb, hbb, heb => ⟨hpb, hbb, heb, .refl⟩
    | _, _, _, .typeAll, hpb, hbb, heb => ⟨hpb, hbb, heb, .refl⟩

  theorem nfEta_props : ∀ {a : Tp} {f x r : Tm}, NfEta a f x r →
      tmBindClosed (.app f x) = true → isBetaNormal (.app f x) = true →
      isEtaFree (.app f x) = true →
      tmBindClosed r = true ∧ isBetaNormal r = true ∧ isEtaFree r = true ∧
        Relation.ReflTransGen EStep (PolyTm.lam (PolyTm.app (erase f) (erase x))) (erase r)
    | _, f, _, r, .eta _ hdown, hp, hb, he => by
      simp only [tmBindClosed, Bool.and_eq_true] at hp
      have ⟨hbf, _⟩ := isBetaNormal_app_left hb
      simp only [isEtaFree, Bool.and_eq_true] at he
      have hs := tmDown_sound hdown
      have hstep : EStep (PolyTm.lam (PolyTm.app (erase f) (.db 0))) (erase r) := by
        rw [← hs, erase_shift]
        exact Or.inr .eta
      exact ⟨tmBindClosed_of_tmDown hdown hp.1, isBetaNormal_of_shift (hs ▸ hbf),
        isEtaFree_of_shift (hs ▸ he.1), .single hstep⟩
    | _, f, _, _, .etaFree hfree, hp, hb, he => by
      simp only [tmBindClosed, Bool.and_eq_true] at hp
      simp only [isEtaFree, Bool.and_eq_true] at he
      rw [tmFree_iff] at hfree
      have hft : tmFree 0 f = true := by
        cases hf : tmFree 0 f
        · simp [hf, ofBool] at hfree
        · rfl
      exact ⟨by change tmBindClosed f && true = true; simp [hp.1],
        hb, by change tmFree 0 f && isEtaFree f = true; rw [Bool.and_eq_true]; exact ⟨hft, he.1⟩, .refl⟩
    | _, _, _, _, .noDb, hp, hb, he => ⟨hp, hb, he, .refl⟩
    | _, _, _, _, .noNamed, hp, hb, he => ⟨hp, hb, he, .refl⟩
    | _, _, _, _, .noPrim, hp, hb, he => ⟨hp, hb, he, .refl⟩
    | _, _, _, _, .noApp, hp, hb, he => ⟨hp, hb, he, .refl⟩
    | _, _, _, _, .noLam, hp, hb, he => ⟨hp, hb, he, .refl⟩
    | _, _, _, _, .noImp, hp, hb, he => ⟨hp, hb, he, .refl⟩
    | _, _, _, _, .noAll, hp, hb, he => ⟨hp, hb, he, .refl⟩
    | _, _, _, _, .noTApp, hp, hb, he => ⟨hp, hb, he, .refl⟩
    | _, _, _, _, .noTLam, hp, hb, he => ⟨hp, hb, he, .refl⟩
    | _, _, _, _, .noTAll, hp, hb, he => ⟨hp, hb, he, .refl⟩

  theorem nfTApp_props : ∀ {f : Tm} {a : Tp} {r : Tm}, NfTApp f a r →
      tmBindClosed f = true → isBetaNormal f = true → isEtaFree f = true →
      tmBindClosed r = true ∧ isBetaNormal r = true ∧ isEtaFree r = true ∧
        Relation.ReflTransGen EStep (PolyTm.typeApp (erase f) a) (erase r)
    | .typeLam b, a, r, .tbeta (t := t) htinst hnf, hpf, _, _ => by
      have ht : t = tmTInst 0 a b := tmTInst_iff.mp htinst
      simp only [tmBindClosed, Bool.and_eq_true] at hpf
      have hpt : tmBindClosed t = true := by rw [ht, tmBindClosed_tinst]; exact hpf.2
      obtain ⟨hpr, hbr, her, hsr⟩ := tmNf_props hnf hpt
      have hstep : EStep (PolyTm.typeApp (PolyTm.typeLam (erase b)) a) (erase t) := by
        rw [ht, erase_tinst]
        exact Or.inl (.tbeta (eParBeta_refl _))
      exact ⟨hpr, hbr, her, Relation.ReflTransGen.head hstep hsr⟩
    | .db _, _, _, .db, hpf, hbf, hef => ⟨hpf, hbf, hef, .refl⟩
    | .named _, _, _, .named, hpf, hbf, hef => ⟨hpf, hbf, hef, .refl⟩
    | .prim _, _, _, .prim, hpf, hbf, hef => ⟨hpf, hbf, hef, .refl⟩
    | .app _ _, _, _, .app, hpf, hbf, hef => ⟨hpf, hbf, hef, .refl⟩
    | .lam _ _, _, _, .lam, hpf, hbf, hef => ⟨hpf, hbf, hef, .refl⟩
    | .imp _ _, _, _, .imp, hpf, hbf, hef => ⟨hpf, hbf, hef, .refl⟩
    | .all _ _, _, _, .all, hpf, hbf, hef => ⟨hpf, hbf, hef, .refl⟩
    | .typeApp _ _, _, _, .typeApp, hpf, hbf, hef => ⟨hpf, hbf, hef, .refl⟩
    | .typeAll _, _, _, .typeAll, hpf, hbf, hef => ⟨hpf, hbf, hef, .refl⟩

  theorem nfTLam_props : ∀ {b r : Tm}, NfTLam b r →
      tmFv b = 0 → tmBindClosed b = true →
      isBetaNormal b = true → isEtaFree b = true →
      tmBindClosed r = true ∧ isBetaNormal r = true ∧ isEtaFree r = true ∧
        Relation.ReflTransGen EStep (PolyTm.typeLam (erase b)) (erase r)
    | _, _, .typeApp hteta, hfv, hpb, hbb, heb => nfTEta_props hteta hfv hpb hbb heb
    | _, _, .db, hfv, hpb, hbb, heb =>
      ⟨by rw [tmBindClosed, Bool.and_eq_true, beq_iff_eq]; exact ⟨hfv, hpb⟩, hbb, heb, .refl⟩
    | _, _, .named, hfv, hpb, hbb, heb =>
      ⟨by rw [tmBindClosed, Bool.and_eq_true, beq_iff_eq]; exact ⟨hfv, hpb⟩, hbb, heb, .refl⟩
    | _, _, .prim, hfv, hpb, hbb, heb =>
      ⟨by rw [tmBindClosed, Bool.and_eq_true, beq_iff_eq]; exact ⟨hfv, hpb⟩, hbb, heb, .refl⟩
    | _, _, .app, hfv, hpb, hbb, heb =>
      ⟨by rw [tmBindClosed, Bool.and_eq_true, beq_iff_eq]; exact ⟨hfv, hpb⟩, hbb, heb, .refl⟩
    | _, _, .lam, hfv, hpb, hbb, heb =>
      ⟨by rw [tmBindClosed, Bool.and_eq_true, beq_iff_eq]; exact ⟨hfv, hpb⟩, hbb, heb, .refl⟩
    | _, _, .imp, hfv, hpb, hbb, heb =>
      ⟨by rw [tmBindClosed, Bool.and_eq_true, beq_iff_eq]; exact ⟨hfv, hpb⟩, hbb, heb, .refl⟩
    | _, _, .all, hfv, hpb, hbb, heb =>
      ⟨by rw [tmBindClosed, Bool.and_eq_true, beq_iff_eq]; exact ⟨hfv, hpb⟩, hbb, heb, .refl⟩
    | _, _, .typeLam, hfv, hpb, hbb, heb =>
      ⟨by rw [tmBindClosed, Bool.and_eq_true, beq_iff_eq]; exact ⟨hfv, hpb⟩, hbb, heb, .refl⟩
    | _, _, .typeAll, hfv, hpb, hbb, heb =>
      ⟨by rw [tmBindClosed, Bool.and_eq_true, beq_iff_eq]; exact ⟨hfv, hpb⟩, hbb, heb, .refl⟩

  theorem nfTEta_props : ∀ {f : Tm} {a : Tp} {r : Tm}, NfTEta f a r →
      tmFv (.typeApp f a) = 0 → tmBindClosed (.typeApp f a) = true →
      isBetaNormal (.typeApp f a) = true → isEtaFree (.typeApp f a) = true →
      tmBindClosed r = true ∧ isBetaNormal r = true ∧ isEtaFree r = true ∧
        Relation.ReflTransGen EStep (PolyTm.typeLam (PolyTm.typeApp (erase f) a)) (erase r)
    | f, _, r, .teta _ htdown, _, hp, hb, he => by
      have hbf := isBetaNormal_typeApp_left hb
      have hs := tmTDown_sound htdown
      have hstep : EStep (PolyTm.typeLam (PolyTm.typeApp (erase f) (.var .z))) (erase r) := by
        rw [← hs, erase_tshift]
        exact Or.inr .teta
      exact ⟨tmBindClosed_of_tmTDown htdown hp, isBetaNormal_of_tshift (hs ▸ hbf),
        isEtaFree_of_tshift (hs ▸ he), .single hstep⟩
    | f, _, _, .tetaFree hfree, hfv, hp, hb, he => by
      rw [tmTFree_iff] at hfree
      have hft : tmTFree 0 f = true := by
        cases hf : tmTFree 0 f
        · simp [hf, ofBool] at hfree
        · rfl
      exact ⟨by change ((tmFv f == 0) && tmBindClosed f) = true; rw [Bool.and_eq_true, beq_iff_eq]; exact ⟨hfv, hp⟩,
        hb, by change (tmTFree 0 f && isEtaFree f) = true; rw [Bool.and_eq_true]; exact ⟨hft, he⟩, .refl⟩
    | f, _, _, .noVar, hfv, hp, hb, he =>
      ⟨by change ((tmFv f == 0) && tmBindClosed f) = true; rw [Bool.and_eq_true, beq_iff_eq]; exact ⟨hfv, hp⟩, hb, he, .refl⟩
    | f, _, _, .noProp, hfv, hp, hb, he =>
      ⟨by change ((tmFv f == 0) && tmBindClosed f) = true; rw [Bool.and_eq_true, beq_iff_eq]; exact ⟨hfv, hp⟩, hb, he, .refl⟩
    | f, _, _, .noBase, hfv, hp, hb, he =>
      ⟨by change ((tmFv f == 0) && tmBindClosed f) = true; rw [Bool.and_eq_true, beq_iff_eq]; exact ⟨hfv, hp⟩, hb, he, .refl⟩
    | f, _, _, .noArr, hfv, hp, hb, he =>
      ⟨by change ((tmFv f == 0) && tmBindClosed f) = true; rw [Bool.and_eq_true, beq_iff_eq]; exact ⟨hfv, hp⟩, hb, he, .refl⟩
    | f, _, _, .noAll, hfv, hp, hb, he =>
      ⟨by change ((tmFv f == 0) && tmBindClosed f) = true; rw [Bool.and_eq_true, beq_iff_eq]; exact ⟨hfv, hp⟩, hb, he, .refl⟩
end

/-- A beta-normal, eta-free term whose `typeApp` heads are `Tm.lam`-free erases to an `IsENormal`
erased term (no nontrivial `EParBeta` or `EEta1` step). -/
theorem isENormal_of_betaNormal_etaFree_tAppNoLam {m : Tm}
    (hb : isBetaNormal m = true) (he : isEtaFree m = true) (ht : isTAppNoLam m = true) :
    IsENormal (erase m) := by
  induction m with
  | db i =>
    intro v hs; rcases hs with hpb | heta
    · cases hpb; rfl
    · cases heta
  | named n =>
    intro v hs; rcases hs with hpb | heta
    · cases hpb; rfl
    · cases heta
  | prim i =>
    intro v hs; rcases hs with hpb | heta
    · cases hpb; rfl
    · cases heta
  | app f x ihf ihx =>
    intro v hs
    have ⟨hbf, hbx⟩ := isBetaNormal_app_left hb
    simp only [isEtaFree, Bool.and_eq_true] at he
    simp only [isTAppNoLam, Bool.and_eq_true] at ht
    simp only [erase] at hs ⊢
    rcases hs with hpb | heta
    · generalize hu : PolyTm.app (erase f) (erase x) = u at hpb
      cases hpb with
      | app hf hx =>
        simp only [PolymorphicBetaEtaConfluence.PolyTm.app.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
        rw [ihf hbf he.1 ht.1 _ (Or.inl hf), ihx hbx he.2 ht.2 _ (Or.inl hx)]
      | beta =>
        simp only [PolymorphicBetaEtaConfluence.PolyTm.app.injEq] at hu
        cases f <;> simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll, isBetaNormal] at hu hb
      | _ => cases hu
    · cases heta with
      | appL hf => rw [ihf hbf he.1 ht.1 _ (Or.inr hf)]
      | appR hx => rw [ihx hbx he.2 ht.2 _ (Or.inr hx)]
  | lam a b ih =>
    intro v hs
    have heb := isEtaFree_lam_body he
    simp only [erase] at hs ⊢
    rcases hs with hpb | heta
    · cases hpb with
      | lam hb' => rw [ih hb heb ht _ (Or.inl hb')]
    · generalize hu : PolyTm.lam (erase b) = u at heta
      cases heta with
      | eta =>
        simp only [PolymorphicBetaEtaConfluence.PolyTm.lam.injEq] at hu
        cases b with
        | app f x =>
          cases x with
          | db i =>
            cases i with
            | z =>
              simp only [erase, PolymorphicBetaEtaConfluence.PolyTm.app.injEq] at hu
              simp only [isEtaFree, Bool.and_eq_true] at he
              exact absurd hu.1.symm (eshift_ne_of_tmFree he.1 v)
            | s j => simp [erase, UNat.toNat_s] at hu
          | _ => simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll] at hu
        | _ => simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll] at hu
      | lam hb' =>
        simp only [PolymorphicBetaEtaConfluence.PolyTm.lam.injEq] at hu; subst hu
        rw [ih hb heb ht _ (Or.inr hb')]
      | _ => cases hu
  | imp p q ihp ihq =>
    intro v hs
    simp only [isBetaNormal, Bool.and_eq_true] at hb
    simp only [isEtaFree, Bool.and_eq_true] at he
    simp only [isTAppNoLam, Bool.and_eq_true] at ht
    simp only [erase] at hs ⊢
    rcases hs with hpb | heta
    · cases hpb with
      | bin hp hq => rw [ihp hb.1 he.1 ht.1 _ (Or.inl hp), ihq hb.2 he.2 ht.2 _ (Or.inl hq)]
    · cases heta with
      | binL hp => rw [ihp hb.1 he.1 ht.1 _ (Or.inr hp)]
      | binR hq => rw [ihq hb.2 he.2 ht.2 _ (Or.inr hq)]
  | all a b ih =>
    intro v hs
    simp only [erase] at hs ⊢
    rcases hs with hpb | heta
    · cases hpb with
      | bind hb' => rw [ih hb he ht _ (Or.inl hb')]
    · cases heta with
      | bind hb' => rw [ih hb he ht _ (Or.inr hb')]
  | typeApp f a ih =>
    intro v hs
    have hbf := isBetaNormal_typeApp_left hb
    simp only [isTAppNoLam, Bool.and_eq_true] at ht
    simp only [erase] at hs ⊢
    rcases hs with hpb | heta
    · generalize hu : PolyTm.typeApp (erase f) a = u at hpb
      cases hpb with
      | typeApp hf =>
        simp only [PolymorphicBetaEtaConfluence.PolyTm.typeApp.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
        rw [ih hbf he ht.2 _ (Or.inl hf)]
      | tbeta =>
        simp only [PolymorphicBetaEtaConfluence.PolyTm.typeApp.injEq] at hu
        cases f <;> simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll, isBetaNormal] at hu hb
      | _ => cases hu
    · cases heta with
      | typeApp hf => rw [ih hbf he ht.2 _ (Or.inr hf)]
  | typeLam b ih =>
    intro v hs
    have heb := isEtaFree_typeLam_body he
    simp only [erase] at hs ⊢
    rcases hs with hpb | heta
    · cases hpb with
      | typeLam hb' => rw [ih hb heb ht _ (Or.inl hb')]
    · generalize hu : PolyTm.typeLam (erase b) = u at heta
      cases heta with
      | teta =>
        simp only [PolymorphicBetaEtaConfluence.PolyTm.typeLam.injEq] at hu
        cases b with
        | typeApp f a =>
          cases a with
          | var i =>
            cases i with
            | z =>
              simp only [erase, PolymorphicBetaEtaConfluence.PolyTm.typeApp.injEq] at hu
              simp only [isEtaFree, Bool.and_eq_true] at he
              simp only [isTAppNoLam, Bool.and_eq_true] at ht
              exact absurd hu.1.symm (etshift_ne_of_tmTFree_of_noLam ht.1 he.1 v)
            | s j => simp [erase, mgTypeOps] at hu
          | _ => simp [erase, mgTypeOps] at hu
        | _ => simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll] at hu
      | typeLam hb' =>
        simp only [PolymorphicBetaEtaConfluence.PolyTm.typeLam.injEq] at hu; subst hu
        rw [ih hb heb ht _ (Or.inr hb')]
      | _ => cases hu
  | typeAll b ih =>
    intro v hs
    simp only [erase] at hs ⊢
    rcases hs with hpb | heta
    · cases hpb with
      | tbind hb' => rw [ih hb he ht _ (Or.inl hb')]
    · cases heta with
      | tbind hb' => rw [ih hb he ht _ (Or.inr hb')]

/-! ### `whnf.peel`, `tm.whnf`, `sp.rebuild`, `wh.class`, `tm.def-info` -/

inductive Whnf
  | wh (h : Tm) (sp : Spine)
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.Whnf

inductive WhClass
  | lam (a : Tp) (b : Tm)
  | tlam (b : Tm)
  | imp (p q : Tm)
  | all (a : Tp) (b : Tm)
  | tall (b : Tm)
  | neu (h : Tm) (sp : Spine)
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.WhClass

inductive WhnfPeel : Tm → Spine → Whnf → Prop
  | app {f x : Tm} {sp : Spine} {r : Whnf} :
      WhnfPeel f (.cons (.tm x) sp) r → WhnfPeel (.app f x) sp r
  | typeApp {f : Tm} {a : Tp} {sp : Spine} {r : Whnf} :
      WhnfPeel f (.cons (.tp a) sp) r → WhnfPeel (.typeApp f a) sp r
  | lamBeta {a : Tp} {b x : Tm} {rest : Spine} {b2 : Tm} {r : Whnf} :
      TmInst .z x b b2 → WhnfPeel b2 rest r →
      WhnfPeel (.lam a b) (.cons (.tm x) rest) r
  | lamNil {a : Tp} {b : Tm} : WhnfPeel (.lam a b) .nil (.wh (.lam a b) .nil)
  | lamTp {a : Tp} {b : Tm} {t : Tp} {rest : Spine} :
      WhnfPeel (.lam a b) (.cons (.tp t) rest) (.wh (.lam a b) (.cons (.tp t) rest))
  | tlamBeta {b : Tm} {a : Tp} {rest : Spine} {b2 : Tm} {r : Whnf} :
      TmTInst .z a b b2 → WhnfPeel b2 rest r →
      WhnfPeel (.typeLam b) (.cons (.tp a) rest) r
  | tlamNil {b : Tm} : WhnfPeel (.typeLam b) .nil (.wh (.typeLam b) .nil)
  | tlamTm {b x : Tm} {rest : Spine} :
      WhnfPeel (.typeLam b) (.cons (.tm x) rest) (.wh (.typeLam b) (.cons (.tm x) rest))
  | db {i : UNat} {sp : Spine} : WhnfPeel (.db i) sp (.wh (.db i) sp)
  | named {n : Name} {sp : Spine} : WhnfPeel (.named n) sp (.wh (.named n) sp)
  | prim {i : UNat} {sp : Spine} : WhnfPeel (.prim i) sp (.wh (.prim i) sp)
  | imp {p q : Tm} {sp : Spine} : WhnfPeel (.imp p q) sp (.wh (.imp p q) sp)
  | all {a : Tp} {b : Tm} {sp : Spine} : WhnfPeel (.all a b) sp (.wh (.all a b) sp)
  | typeAll {b : Tm} {sp : Spine} : WhnfPeel (.typeAll b) sp (.wh (.typeAll b) sp)

inductive TmWhnf : Tm → Whnf → Prop
  | mk {m : Tm} {r : Whnf} : WhnfPeel m .nil r → TmWhnf m r

inductive SpRebuild : Tm → Spine → Tm → Prop
  | nil {h : Tm} : SpRebuild h .nil h
  | tm {h x : Tm} {rest : Spine} {r : Tm} :
      SpRebuild (.app h x) rest r → SpRebuild h (.cons (.tm x) rest) r
  | tp {h : Tm} {a : Tp} {rest : Spine} {r : Tm} :
      SpRebuild (.typeApp h a) rest r → SpRebuild h (.cons (.tp a) rest) r

def spRebuildFn (h : Tm) : Spine → Tm
  | .nil => h
  | .cons (.tm x) rest => spRebuildFn (.app h x) rest
  | .cons (.tp a) rest => spRebuildFn (.typeApp h a) rest

theorem spRebuild_iff {h : Tm} {sp : Spine} {r : Tm} :
    SpRebuild h sp r ↔ r = spRebuildFn h sp := by
  constructor
  · intro hr
    induction hr with
    | nil => rfl
    | tm _ ih => exact ih
    | tp _ ih => exact ih
  · rintro rfl
    induction sp generalizing h with
    | nil => exact .nil
    | cons arg rest ih =>
      cases arg with
      | tm x => exact .tm (ih (h := .app h x))
      | tp a => exact .tp (ih (h := .typeApp h a))

def whClassToTm : WhClass → Tm
  | .lam a b => .lam a b
  | .tlam b => .typeLam b
  | .imp p q => .imp p q
  | .all a b => .all a b
  | .tall b => .typeAll b
  | .neu h sp => spRebuildFn h sp

inductive WhClassOf : Whnf → WhClass → Prop
  | lam {a : Tp} {b : Tm} : WhClassOf (.wh (.lam a b) .nil) (.lam a b)
  | lamSp {a : Tp} {b : Tm} {arg : SpArg} {rest : Spine} :
      WhClassOf (.wh (.lam a b) (.cons arg rest)) (.neu (.lam a b) (.cons arg rest))
  | tlam {b : Tm} : WhClassOf (.wh (.typeLam b) .nil) (.tlam b)
  | tlamSp {b : Tm} {arg : SpArg} {rest : Spine} :
      WhClassOf (.wh (.typeLam b) (.cons arg rest)) (.neu (.typeLam b) (.cons arg rest))
  | imp {p q : Tm} : WhClassOf (.wh (.imp p q) .nil) (.imp p q)
  | impSp {p q : Tm} {arg : SpArg} {rest : Spine} :
      WhClassOf (.wh (.imp p q) (.cons arg rest)) (.neu (.imp p q) (.cons arg rest))
  | all {a : Tp} {b : Tm} : WhClassOf (.wh (.all a b) .nil) (.all a b)
  | allSp {a : Tp} {b : Tm} {arg : SpArg} {rest : Spine} :
      WhClassOf (.wh (.all a b) (.cons arg rest)) (.neu (.all a b) (.cons arg rest))
  | tall {b : Tm} : WhClassOf (.wh (.typeAll b) .nil) (.tall b)
  | tallSp {b : Tm} {arg : SpArg} {rest : Spine} :
      WhClassOf (.wh (.typeAll b) (.cons arg rest)) (.neu (.typeAll b) (.cons arg rest))
  | db {i : UNat} {sp : Spine} : WhClassOf (.wh (.db i) sp) (.neu (.db i) sp)
  | named {n : Name} {sp : Spine} : WhClassOf (.wh (.named n) sp) (.neu (.named n) sp)
  | prim {i : UNat} {sp : Spine} : WhClassOf (.wh (.prim i) sp) (.neu (.prim i) sp)
  | app {f x : Tm} {sp : Spine} : WhClassOf (.wh (.app f x) sp) (.neu (.app f x) sp)
  | typeApp {f : Tm} {a : Tp} {sp : Spine} :
      WhClassOf (.wh (.typeApp f a) sp) (.neu (.typeApp f a) sp)

theorem whClassOf_tm {h : Tm} {sp : Spine} {c : WhClass} (hc : WhClassOf (.wh h sp) c) :
    whClassToTm c = spRebuildFn h sp := by
  cases hc <;> rfl

inductive TmDefInfo : TermTrie → Tm → TermRanked → Prop
  | named {tt : TermTrie} {n : Name} {r : TermRanked} :
      TtGetRanked tt n r → TmDefInfo tt (.named n) r
  | db {tt : TermTrie} {i : UNat} : TmDefInfo tt (.db i) .absent
  | prim {tt : TermTrie} {i : UNat} : TmDefInfo tt (.prim i) .absent
  | app {tt : TermTrie} {f x : Tm} : TmDefInfo tt (.app f x) .absent
  | lam {tt : TermTrie} {a : Tp} {b : Tm} : TmDefInfo tt (.lam a b) .absent
  | imp {tt : TermTrie} {p q : Tm} : TmDefInfo tt (.imp p q) .absent
  | all {tt : TermTrie} {a : Tp} {b : Tm} : TmDefInfo tt (.all a b) .absent
  | typeApp {tt : TermTrie} {f : Tm} {a : Tp} : TmDefInfo tt (.typeApp f a) .absent
  | typeLam {tt : TermTrie} {b : Tm} : TmDefInfo tt (.typeLam b) .absent
  | typeAll {tt : TermTrie} {b : Tm} : TmDefInfo tt (.typeAll b) .absent

theorem tmDefInfo_def_unfold {tt : TermTrie} {h : Tm} {rk : UNat} {a : Tp} {b : Tm}
    (hinfo : TmDefInfo tt h (.defn rk a b)) :
    ∃ n, h = .named n ∧ ttGetFn tt n = .defn a b := by
  cases hinfo with
  | named hg =>
    rw [ttGetRanked_iff] at hg
    exact ⟨_, rfl, ttGetRankedFn_def_imp_ttGetFn hg.symm⟩

/-! ### Spine helpers for `tmBindClosed`, `TmDeltaTT`, and `EConv` -/

def spineBindClosed : Spine → Bool
  | .nil => true
  | .cons (.tm x) rest => tmBindClosed x && spineBindClosed rest
  | .cons (.tp _) rest => spineBindClosed rest

theorem tmBindClosed_spRebuild (h : Tm) (sp : Spine) :
    tmBindClosed (spRebuildFn h sp) = (tmBindClosed h && spineBindClosed sp) := by
  induction sp generalizing h with
  | nil => simp [spRebuildFn, spineBindClosed]
  | cons arg rest ih =>
    cases arg with
    | tm x =>
      simp only [spRebuildFn, spineBindClosed, ih (.app h x), tmBindClosed, Bool.and_assoc]
    | tp a =>
      simp only [spRebuildFn, spineBindClosed, ih (.typeApp h a), tmBindClosed]

inductive SpineDeltaTT (tt : TermTrie) : Spine → Spine → Prop
  | nil : SpineDeltaTT tt .nil .nil
  | tm {x dx : Tm} {rest drest : Spine} :
      TmDeltaTT tt x dx → SpineDeltaTT tt rest drest →
      SpineDeltaTT tt (.cons (.tm x) rest) (.cons (.tm dx) drest)
  | tp {a : Tp} {rest drest : Spine} :
      SpineDeltaTT tt rest drest →
      SpineDeltaTT tt (.cons (.tp a) rest) (.cons (.tp a) drest)

theorem tmDeltaTT_spRebuild_iff {tt : TermTrie} {h : Tm} {sp : Spine} {d : Tm} :
    TmDeltaTT tt (spRebuildFn h sp) d ↔
      ∃ dh dsp, TmDeltaTT tt h dh ∧ SpineDeltaTT tt sp dsp ∧ d = spRebuildFn dh dsp := by
  induction sp generalizing h d with
  | nil =>
    constructor
    · intro hh; exact ⟨d, .nil, hh, .nil, rfl⟩
    · rintro ⟨dh, dsp, hh, hsp, rfl⟩; cases hsp; exact hh
  | cons arg rest ih =>
    cases arg with
    | tm x =>
      constructor
      · intro h0
        obtain ⟨dhx, drest, h1, hsp, rfl⟩ := (ih (h := .app h x)).mp h0
        cases h1 with
        | app hh hx => exact ⟨_, .cons (.tm _) drest, hh, .tm hx hsp, rfl⟩
      · rintro ⟨dh, dsp, hh, hsp, rfl⟩
        cases hsp with
        | tm hx hrest => exact (ih (h := .app h x)).mpr ⟨.app dh _, _, .app hh hx, hrest, rfl⟩
    | tp a =>
      constructor
      · intro h0
        obtain ⟨dha, drest, h1, hsp, rfl⟩ := (ih (h := .typeApp h a)).mp h0
        cases h1 with
        | typeApp hh => exact ⟨_, .cons (.tp a) drest, hh, .tp hsp, rfl⟩
      · rintro ⟨dh, dsp, hh, hsp, rfl⟩
        cases hsp with
        | tp hrest => exact (ih (h := .typeApp h a)).mpr ⟨.typeApp dh a, _, .typeApp hh, hrest, rfl⟩

theorem tmDeltaTT_spRebuild_replace {tt : TermTrie} {h1 h2 : Tm} {sp : Spine} {d : Tm}
    (hiff : ∀ dh, TmDeltaTT tt h1 dh → TmDeltaTT tt h2 dh)
    (h : TmDeltaTT tt (spRebuildFn h1 sp) d) :
    TmDeltaTT tt (spRebuildFn h2 sp) d := by
  obtain ⟨dh, dsp, hh, hsp, rfl⟩ := tmDeltaTT_spRebuild_iff.mp h
  exact tmDeltaTT_spRebuild_iff.mpr ⟨dh, dsp, hiff dh hh, hsp, rfl⟩

theorem eConv_spRebuild {h1 h2 : Tm} {sp : Spine} (heq : EConv (erase h1) (erase h2)) :
    EConv (erase (spRebuildFn h1 sp)) (erase (spRebuildFn h2 sp)) := by
  induction sp generalizing h1 h2 with
  | nil => exact heq
  | cons arg rest ih =>
    cases arg with
    | tm x => exact ih (eConv_app heq .refl)
    | tp a => exact ih (eConv_typeApp heq)

theorem whnfPeel_sound {tt : TermTrie} (hclosed : ClosedProtDefs tt)
    {m : Tm} {sp : Spine} {h : Tm} {sp' : Spine}
    (hw : WhnfPeel m sp (.wh h sp'))
    (hp : tmBindClosed (spRebuildFn m sp) = true)
    {d1 : Tm} (hd1 : TmDeltaTT tt (spRebuildFn m sp) d1) :
    tmBindClosed (spRebuildFn h sp') = true ∧
      ∃ d2, TmDeltaTT tt (spRebuildFn h sp') d2 ∧ EConv (erase d1) (erase d2) := by
  generalize hr : Whnf.wh h sp' = w at hw
  induction hw generalizing h sp' d1 with
  | app _ ih => exact ih hp hd1 hr
  | typeApp _ ih => exact ih hp hd1 hr
  | @lamBeta a b x rest b2 r hinst _ ih =>
    rw [tmInst_iff] at hinst; subst hinst
    simp only [spRebuildFn] at hp hd1
    rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hp
    simp only [tmBindClosed, Bool.and_eq_true] at hp
    have hp' : tmBindClosed (spRebuildFn (tmInst 0 x b) rest) = true := by
      rw [tmBindClosed_spRebuild, Bool.and_eq_true]
      exact ⟨tmBindClosed_inst hp.1.2 hp.1.1, hp.2⟩
    obtain ⟨dhx, drest, hhx, hsp, rfl⟩ := tmDeltaTT_spRebuild_iff.mp hd1
    match hhx with
    | .app (x2 := dx) hlam hx =>
      match hlam with
      | .lam (b2 := db) hb =>
        have hdb : TmDeltaTT tt (tmInst 0 x b) (tmInst 0 dx db) := tmDeltaTT_inst hclosed hx hb
        have hd_mid : TmDeltaTT tt (spRebuildFn (tmInst 0 x b) rest)
            (spRebuildFn (tmInst 0 dx db) drest) :=
          tmDeltaTT_spRebuild_iff.mpr ⟨tmInst 0 dx db, drest, hdb, hsp, rfl⟩
        obtain ⟨hp2, d2, hd2, hconv2⟩ := ih hp' hd_mid hr
        have hpb_db : tmBindClosed db = true := tmDeltaTT_bindClosed hclosed hb hp.1.1
        have hbeta : EConv (erase (.app (.lam a db) dx)) (erase (tmInst 0 dx db)) := by
          rw [erase_inst_of_bindClosed hpb_db]
          exact .step (Or.inl (.beta (eParBeta_refl _) (eParBeta_refl _)))
        have hstep : EConv (erase (spRebuildFn (.app (.lam a db) dx) drest))
            (erase (spRebuildFn (tmInst 0 dx db) drest)) := eConv_spRebuild hbeta
        exact ⟨hp2, d2, hd2, .trans hstep hconv2⟩
  | @tlamBeta b a rest b2 r htinst _ ih =>
    rw [tmTInst_iff] at htinst; subst htinst
    simp only [spRebuildFn] at hp hd1
    rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hp
    simp only [tmBindClosed, Bool.and_eq_true] at hp
    have hp' : tmBindClosed (spRebuildFn (tmTInst 0 a b) rest) = true := by
      rw [tmBindClosed_spRebuild, Bool.and_eq_true, tmBindClosed_tinst]
      exact ⟨hp.1.2, hp.2⟩
    obtain ⟨dha, drest, hha, hsp, rfl⟩ := tmDeltaTT_spRebuild_iff.mp hd1
    match hha with
    | .typeApp htlam =>
      match htlam with
      | .typeLam (b2 := db) hb =>
        have hdb : TmDeltaTT tt (tmTInst 0 a b) (tmTInst 0 a db) := tmDeltaTT_tinst hclosed hb
        have hd_mid : TmDeltaTT tt (spRebuildFn (tmTInst 0 a b) rest)
            (spRebuildFn (tmTInst 0 a db) drest) :=
          tmDeltaTT_spRebuild_iff.mpr ⟨tmTInst 0 a db, drest, hdb, hsp, rfl⟩
        obtain ⟨hp2, d2, hd2, hconv2⟩ := ih hp' hd_mid hr
        have htbeta : EConv (erase (.typeApp (.typeLam db) a)) (erase (tmTInst 0 a db)) := by
          rw [erase_tinst]
          exact .step (Or.inl (.tbeta (eParBeta_refl _)))
        have hstep : EConv (erase (spRebuildFn (.typeApp (.typeLam db) a) drest))
            (erase (spRebuildFn (tmTInst 0 a db) drest)) := eConv_spRebuild htbeta
        exact ⟨hp2, d2, hd2, .trans hstep hconv2⟩
  | lamNil | lamTp | tlamNil | tlamTm | db | named | prim | imp | all | typeAll =>
    cases hr
    exact ⟨hp, d1, hd1, .refl⟩

/-! ### `conv.lazy` and its helper judgments -/

mutual
  inductive ConvLazy : TermTrie → Tm → Tm → MBool → Prop
    | mk {tt : TermTrie} {a b : Tm} {e r : MBool} :
        TmEq a b e → ConvLazyNe tt e a b r → ConvLazy tt a b r

  inductive ConvLazyNe : TermTrie → MBool → Tm → Tm → MBool → Prop
    | eq {tt : TermTrie} {a b : Tm} : ConvLazyNe tt .t a b .t
    | ne {tt : TermTrie} {a b : Tm} {wa wb : Whnf} {ca cb : WhClass} {r : MBool} :
        TmWhnf a wa → TmWhnf b wb → WhClassOf wa ca → WhClassOf wb cb →
        ConvCls tt ca cb r → ConvLazyNe tt .f a b r

  inductive ConvGuard : TermTrie → MBool → Tm → Tm → MBool → Prop
    | f {tt : TermTrie} {a b : Tm} : ConvGuard tt .f a b .f
    | t {tt : TermTrie} {a b : Tm} {r : MBool} :
        ConvLazy tt a b r → ConvGuard tt .t a b r

  inductive ConvCls : TermTrie → WhClass → WhClass → MBool → Prop
    | lamLam {tt : TermTrie} {ta tb : Tp} {ba bb : Tm} {e r : MBool} :
        TpEq ta tb e → ConvGuard tt e ba bb r →
        ConvCls tt (.lam ta ba) (.lam tb bb) r
    | lamTlam {tt : TermTrie} {ta : Tp} {ba bb : Tm} :
        ConvCls tt (.lam ta ba) (.tlam bb) .f
    | lamImp {tt : TermTrie} {ta : Tp} {ba p q : Tm} :
        ConvCls tt (.lam ta ba) (.imp p q) .f
    | lamAll {tt : TermTrie} {ta tb : Tp} {ba bb : Tm} :
        ConvCls tt (.lam ta ba) (.all tb bb) .f
    | lamTall {tt : TermTrie} {ta : Tp} {ba bb : Tm} :
        ConvCls tt (.lam ta ba) (.tall bb) .f
    | lamNeu {tt : TermTrie} {ta : Tp} {ba hb : Tm} {sb : Spine} {mb mb1 : Tm} {r : MBool} :
        SpRebuild hb sb mb → TmShift .z (.s .z) mb mb1 →
        ConvLazy tt ba (.app mb1 (.db .z)) r →
        ConvCls tt (.lam ta ba) (.neu hb sb) r
    | tlamLam {tt : TermTrie} {ba : Tm} {tb : Tp} {bb : Tm} :
        ConvCls tt (.tlam ba) (.lam tb bb) .f
    | tlamTlam {tt : TermTrie} {ba bb : Tm} {r : MBool} :
        ConvLazy tt ba bb r → ConvCls tt (.tlam ba) (.tlam bb) r
    | tlamImp {tt : TermTrie} {ba p q : Tm} :
        ConvCls tt (.tlam ba) (.imp p q) .f
    | tlamAll {tt : TermTrie} {ba : Tm} {tb : Tp} {bb : Tm} :
        ConvCls tt (.tlam ba) (.all tb bb) .f
    | tlamTall {tt : TermTrie} {ba bb : Tm} :
        ConvCls tt (.tlam ba) (.tall bb) .f
    | tlamNeu {tt : TermTrie} {ba hb : Tm} {sb : Spine} {mb mb1 : Tm} {r : MBool} :
        SpRebuild hb sb mb → TmTShift .z (.s .z) mb mb1 →
        ConvLazy tt ba (.typeApp mb1 (.var .z)) r →
        ConvCls tt (.tlam ba) (.neu hb sb) r
    | impLam {tt : TermTrie} {p q : Tm} {tb : Tp} {bb : Tm} :
        ConvCls tt (.imp p q) (.lam tb bb) .f
    | impTlam {tt : TermTrie} {p q bb : Tm} :
        ConvCls tt (.imp p q) (.tlam bb) .f
    | impImp {tt : TermTrie} {p1 q1 p2 q2 : Tm} {e r : MBool} :
        ConvLazy tt p1 p2 e → ConvGuard tt e q1 q2 r →
        ConvCls tt (.imp p1 q1) (.imp p2 q2) r
    | impAll {tt : TermTrie} {p q : Tm} {tb : Tp} {bb : Tm} :
        ConvCls tt (.imp p q) (.all tb bb) .f
    | impTall {tt : TermTrie} {p q bb : Tm} :
        ConvCls tt (.imp p q) (.tall bb) .f
    | impNeu {tt : TermTrie} {p q hb : Tm} {sb : Spine} {r : MBool} :
        ConvUnfoldR tt (.imp p q) hb sb r → ConvCls tt (.imp p q) (.neu hb sb) r
    | allLam {tt : TermTrie} {ta tb : Tp} {ba bb : Tm} :
        ConvCls tt (.all ta ba) (.lam tb bb) .f
    | allTlam {tt : TermTrie} {ta : Tp} {ba bb : Tm} :
        ConvCls tt (.all ta ba) (.tlam bb) .f
    | allImp {tt : TermTrie} {ta : Tp} {ba p q : Tm} :
        ConvCls tt (.all ta ba) (.imp p q) .f
    | allAll {tt : TermTrie} {ta tb : Tp} {ba bb : Tm} {e r : MBool} :
        TpEq ta tb e → ConvGuard tt e ba bb r →
        ConvCls tt (.all ta ba) (.all tb bb) r
    | allTall {tt : TermTrie} {ta : Tp} {ba bb : Tm} :
        ConvCls tt (.all ta ba) (.tall bb) .f
    | allNeu {tt : TermTrie} {ta : Tp} {ba hb : Tm} {sb : Spine} {r : MBool} :
        ConvUnfoldR tt (.all ta ba) hb sb r → ConvCls tt (.all ta ba) (.neu hb sb) r
    | tallLam {tt : TermTrie} {ba : Tm} {tb : Tp} {bb : Tm} :
        ConvCls tt (.tall ba) (.lam tb bb) .f
    | tallTlam {tt : TermTrie} {ba bb : Tm} :
        ConvCls tt (.tall ba) (.tlam bb) .f
    | tallImp {tt : TermTrie} {ba p q : Tm} :
        ConvCls tt (.tall ba) (.imp p q) .f
    | tallAll {tt : TermTrie} {ba : Tm} {tb : Tp} {bb : Tm} :
        ConvCls tt (.tall ba) (.all tb bb) .f
    | tallTall {tt : TermTrie} {ba bb : Tm} {r : MBool} :
        ConvLazy tt ba bb r → ConvCls tt (.tall ba) (.tall bb) r
    | tallNeu {tt : TermTrie} {ba hb : Tm} {sb : Spine} {r : MBool} :
        ConvUnfoldR tt (.tall ba) hb sb r → ConvCls tt (.tall ba) (.neu hb sb) r
    | neuLam {tt : TermTrie} {ha : Tm} {sa : Spine} {tb : Tp} {bb ma ma1 : Tm} {r : MBool} :
        SpRebuild ha sa ma → TmShift .z (.s .z) ma ma1 →
        ConvLazy tt (.app ma1 (.db .z)) bb r →
        ConvCls tt (.neu ha sa) (.lam tb bb) r
    | neuTlam {tt : TermTrie} {ha : Tm} {sa : Spine} {bb ma ma1 : Tm} {r : MBool} :
        SpRebuild ha sa ma → TmTShift .z (.s .z) ma ma1 →
        ConvLazy tt (.typeApp ma1 (.var .z)) bb r →
        ConvCls tt (.neu ha sa) (.tlam bb) r
    | neuImp {tt : TermTrie} {ha : Tm} {sa : Spine} {p q : Tm} {r : MBool} :
        ConvUnfoldL tt ha sa (.imp p q) r → ConvCls tt (.neu ha sa) (.imp p q) r
    | neuAll {tt : TermTrie} {ha : Tm} {sa : Spine} {tb : Tp} {bb : Tm} {r : MBool} :
        ConvUnfoldL tt ha sa (.all tb bb) r → ConvCls tt (.neu ha sa) (.all tb bb) r
    | neuTall {tt : TermTrie} {ha : Tm} {sa : Spine} {bb : Tm} {r : MBool} :
        ConvUnfoldL tt ha sa (.tall bb) r → ConvCls tt (.neu ha sa) (.tall bb) r
    | neuNeu {tt : TermTrie} {ha : Tm} {sa : Spine} {hb : Tm} {sb : Spine} {r : MBool} :
        ConvNeu tt ha sa hb sb r → ConvCls tt (.neu ha sa) (.neu hb sb) r

  inductive ConvUnfoldR : TermTrie → WhClass → Tm → Spine → MBool → Prop
    | mk {tt : TermTrie} {ca : WhClass} {hb : Tm} {sb : Spine} {info : TermRanked} {r : MBool} :
        TmDefInfo tt hb info → ConvUnfoldRInfo tt ca sb info r → ConvUnfoldR tt ca hb sb r

  inductive ConvUnfoldRInfo : TermTrie → WhClass → Spine → TermRanked → MBool → Prop
    | absent {tt : TermTrie} {ca : WhClass} {sb : Spine} :
        ConvUnfoldRInfo tt ca sb .absent .f
    | param {tt : TermTrie} {ca : WhClass} {sb : Spine} {a : Tp} :
        ConvUnfoldRInfo tt ca sb (.param a) .f
    | defn {tt : TermTrie} {ca : WhClass} {sb : Spine} {rk : UNat} {a : Tp} {b : Tm}
        {wb : Whnf} {cb : WhClass} {r : MBool} :
        WhnfPeel b sb wb → WhClassOf wb cb → ConvCls tt ca cb r →
        ConvUnfoldRInfo tt ca sb (.defn rk a b) r

  inductive ConvUnfoldL : TermTrie → Tm → Spine → WhClass → MBool → Prop
    | mk {tt : TermTrie} {ha : Tm} {sa : Spine} {cb : WhClass} {info : TermRanked} {r : MBool} :
        TmDefInfo tt ha info → ConvUnfoldLInfo tt sa info cb r → ConvUnfoldL tt ha sa cb r

  inductive ConvUnfoldLInfo : TermTrie → Spine → TermRanked → WhClass → MBool → Prop
    | absent {tt : TermTrie} {sa : Spine} {cb : WhClass} :
        ConvUnfoldLInfo tt sa .absent cb .f
    | param {tt : TermTrie} {sa : Spine} {a : Tp} {cb : WhClass} :
        ConvUnfoldLInfo tt sa (.param a) cb .f
    | defn {tt : TermTrie} {sa : Spine} {rk : UNat} {a : Tp} {b : Tm} {cb : WhClass}
        {wa : Whnf} {ca : WhClass} {r : MBool} :
        WhnfPeel b sa wa → WhClassOf wa ca → ConvCls tt ca cb r →
        ConvUnfoldLInfo tt sa (.defn rk a b) cb r

  inductive ConvNeu : TermTrie → Tm → Spine → Tm → Spine → MBool → Prop
    | mk {tt : TermTrie} {ha : Tm} {sa : Spine} {hb : Tm} {sb : Spine} {same r : MBool} :
        TmEq ha hb same → ConvNeuEq tt same ha sa hb sb r → ConvNeu tt ha sa hb sb r

  inductive ConvNeuEq : TermTrie → MBool → Tm → Spine → Tm → Spine → MBool → Prop
    | t {tt : TermTrie} {ha : Tm} {sa : Spine} {hb : Tm} {sb : Spine} {ok r : MBool} :
        ConvSp tt sa sb ok → ConvNeuSame tt ok ha sa sb r →
        ConvNeuEq tt .t ha sa hb sb r
    | f {tt : TermTrie} {ha : Tm} {sa : Spine} {hb : Tm} {sb : Spine}
        {ia ib : TermRanked} {r : MBool} :
        TmDefInfo tt ha ia → TmDefInfo tt hb ib →
        ConvNeuDiff tt ha sa ia hb sb ib r → ConvNeuEq tt .f ha sa hb sb r

  inductive ConvNeuSame : TermTrie → MBool → Tm → Spine → Spine → MBool → Prop
    | t {tt : TermTrie} {ha : Tm} {sa sb : Spine} :
        ConvNeuSame tt .t ha sa sb .t
    | f {tt : TermTrie} {ha : Tm} {sa sb : Spine} {info : TermRanked} {r : MBool} :
        TmDefInfo tt ha info → ConvNeuSameInfo tt sa sb info r →
        ConvNeuSame tt .f ha sa sb r

  inductive ConvNeuSameInfo : TermTrie → Spine → Spine → TermRanked → MBool → Prop
    | absent {tt : TermTrie} {sa sb : Spine} : ConvNeuSameInfo tt sa sb .absent .f
    | param {tt : TermTrie} {sa sb : Spine} {a : Tp} : ConvNeuSameInfo tt sa sb (.param a) .f
    | defn {tt : TermTrie} {sa sb : Spine} {rk : UNat} {a : Tp} {b : Tm}
        {wa wb : Whnf} {ca cb : WhClass} {r : MBool} :
        WhnfPeel b sa wa → WhnfPeel b sb wb → WhClassOf wa ca → WhClassOf wb cb →
        ConvCls tt ca cb r → ConvNeuSameInfo tt sa sb (.defn rk a b) r

  inductive ConvNeuDiff : TermTrie → Tm → Spine → TermRanked → Tm → Spine → TermRanked → MBool → Prop
    | aa {tt : TermTrie} {ha : Tm} {sa : Spine} {hb : Tm} {sb : Spine} :
        ConvNeuDiff tt ha sa .absent hb sb .absent .f
    | ap {tt : TermTrie} {ha : Tm} {sa : Spine} {hb : Tm} {sb : Spine} {tb : Tp} :
        ConvNeuDiff tt ha sa .absent hb sb (.param tb) .f
    | pa {tt : TermTrie} {ha : Tm} {sa : Spine} {ta : Tp} {hb : Tm} {sb : Spine} :
        ConvNeuDiff tt ha sa (.param ta) hb sb .absent .f
    | pp {tt : TermTrie} {ha : Tm} {sa : Spine} {ta : Tp} {hb : Tm} {sb : Spine} {tb : Tp} :
        ConvNeuDiff tt ha sa (.param ta) hb sb (.param tb) .f
    | da {tt : TermTrie} {ha : Tm} {sa : Spine} {rka : UNat} {ta : Tp} {ba hb : Tm} {sb : Spine}
        {wa : Whnf} {ca : WhClass} {r : MBool} :
        WhnfPeel ba sa wa → WhClassOf wa ca → ConvCls tt ca (.neu hb sb) r →
        ConvNeuDiff tt ha sa (.defn rka ta ba) hb sb .absent r
    | dp {tt : TermTrie} {ha : Tm} {sa : Spine} {rka : UNat} {ta : Tp} {ba hb : Tm} {sb : Spine}
        {tb : Tp} {wa : Whnf} {ca : WhClass} {r : MBool} :
        WhnfPeel ba sa wa → WhClassOf wa ca → ConvCls tt ca (.neu hb sb) r →
        ConvNeuDiff tt ha sa (.defn rka ta ba) hb sb (.param tb) r
    | ad {tt : TermTrie} {ha : Tm} {sa : Spine} {hb : Tm} {sb : Spine}
        {rkb : UNat} {tb : Tp} {bb : Tm} {wb : Whnf} {cb : WhClass} {r : MBool} :
        WhnfPeel bb sb wb → WhClassOf wb cb → ConvCls tt (.neu ha sa) cb r →
        ConvNeuDiff tt ha sa .absent hb sb (.defn rkb tb bb) r
    | pd {tt : TermTrie} {ha : Tm} {sa : Spine} {ta : Tp} {hb : Tm} {sb : Spine}
        {rkb : UNat} {tb : Tp} {bb : Tm} {wb : Whnf} {cb : WhClass} {r : MBool} :
        WhnfPeel bb sb wb → WhClassOf wb cb → ConvCls tt (.neu ha sa) cb r →
        ConvNeuDiff tt ha sa (.param ta) hb sb (.defn rkb tb bb) r
    | dd {tt : TermTrie} {ha : Tm} {sa : Spine} {rka : UNat} {ta : Tp} {ba hb : Tm} {sb : Spine}
        {rkb : UNat} {tb : Tp} {bb : Tm} {ord : Cmp} {r : MBool} :
        NatCmp rka rkb ord → ConvNeuPick tt ord ha sa ba hb sb bb r →
        ConvNeuDiff tt ha sa (.defn rka ta ba) hb sb (.defn rkb tb bb) r

  inductive ConvNeuPick : TermTrie → Cmp → Tm → Spine → Tm → Tm → Spine → Tm → MBool → Prop
    | lt {tt : TermTrie} {ha : Tm} {sa : Spine} {ba hb : Tm} {sb : Spine} {bb : Tm}
        {wb : Whnf} {cb : WhClass} {r : MBool} :
        WhnfPeel bb sb wb → WhClassOf wb cb → ConvCls tt (.neu ha sa) cb r →
        ConvNeuPick tt .lt ha sa ba hb sb bb r
    | eq {tt : TermTrie} {ha : Tm} {sa : Spine} {ba hb : Tm} {sb : Spine} {bb : Tm}
        {wa : Whnf} {ca : WhClass} {r : MBool} :
        WhnfPeel ba sa wa → WhClassOf wa ca → ConvCls tt ca (.neu hb sb) r →
        ConvNeuPick tt .eq ha sa ba hb sb bb r
    | gt {tt : TermTrie} {ha : Tm} {sa : Spine} {ba hb : Tm} {sb : Spine} {bb : Tm}
        {wa : Whnf} {ca : WhClass} {r : MBool} :
        WhnfPeel ba sa wa → WhClassOf wa ca → ConvCls tt ca (.neu hb sb) r →
        ConvNeuPick tt .gt ha sa ba hb sb bb r

  inductive ConvSp : TermTrie → Spine → Spine → MBool → Prop
    | mk {tt : TermTrie} {sa sb : Spine} {same r : MBool} :
        SpEq sa sb same → ConvSpNe tt same sa sb r → ConvSp tt sa sb r

  inductive ConvSpNe : TermTrie → MBool → Spine → Spine → MBool → Prop
    | eq {tt : TermTrie} {sa sb : Spine} : ConvSpNe tt .t sa sb .t
    | nn {tt : TermTrie} : ConvSpNe tt .f .nil .nil .t
    | nc {tt : TermTrie} {b : SpArg} {rb : Spine} : ConvSpNe tt .f .nil (.cons b rb) .f
    | cn {tt : TermTrie} {a : SpArg} {ra : Spine} : ConvSpNe tt .f (.cons a ra) .nil .f
    | tmtm {tt : TermTrie} {x : Tm} {ra : Spine} {y : Tm} {rb : Spine} {ok r : MBool} :
        ConvLazy tt x y ok → ConvSpGuard tt ok ra rb r →
        ConvSpNe tt .f (.cons (.tm x) ra) (.cons (.tm y) rb) r
    | tmtp {tt : TermTrie} {x : Tm} {ra : Spine} {b : Tp} {rb : Spine} :
        ConvSpNe tt .f (.cons (.tm x) ra) (.cons (.tp b) rb) .f
    | tptm {tt : TermTrie} {a : Tp} {ra : Spine} {y : Tm} {rb : Spine} :
        ConvSpNe tt .f (.cons (.tp a) ra) (.cons (.tm y) rb) .f
    | tptp {tt : TermTrie} {a : Tp} {ra : Spine} {b : Tp} {rb : Spine} {ok r : MBool} :
        TpEq a b ok → ConvSpGuard tt ok ra rb r →
        ConvSpNe tt .f (.cons (.tp a) ra) (.cons (.tp b) rb) r

  inductive ConvSpGuard : TermTrie → MBool → Spine → Spine → MBool → Prop
    | f {tt : TermTrie} {sa sb : Spine} : ConvSpGuard tt .f sa sb .f
    | t {tt : TermTrie} {sa sb : Spine} {r : MBool} :
        ConvSp tt sa sb r → ConvSpGuard tt .t sa sb r
end

/-! Soundness of `conv.lazy` into `EConv` on erasures of delta-expanded terms. -/
mutual
  theorem convLazy_econv {tt : TermTrie} (hclosed : ClosedProtDefs tt)
      {a b : Tm} {r : MBool} (h : ConvLazy tt a b r) (hr : r = .t)
      (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
      {da db : Tm} (hda : TmDeltaTT tt a da) (hdb : TmDeltaTT tt b db) :
      EConv (erase da) (erase db) := by
    match h with
    | .mk heq hne =>
      exact convLazyNe_econv hclosed hne hr (tmEq_iff.mp heq) hpa hpb hda hdb
  termination_by structural h

  theorem convLazyNe_econv {tt : TermTrie} (hclosed : ClosedProtDefs tt)
      {e : MBool} {a b : Tm} {r : MBool} (h : ConvLazyNe tt e a b r) (hr : r = .t)
      (he : e = (if a = b then .t else .f))
      (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
      {da db : Tm} (hda : TmDeltaTT tt a da) (hdb : TmDeltaTT tt b db) :
      EConv (erase da) (erase db) := by
    match h with
    | .eq =>
      have hab : a = b := by
        by_cases h0 : a = b
        · exact h0
        · simp [h0] at he
      subst hab
      rw [tmDeltaTT_unique hda hdb]
      exact .refl
    | .ne (wa := .wh _ _) (wb := .wh _ _) (.mk hpa0) (.mk hpb0) hca hcb hcls =>
      obtain ⟨hpa', da', hda', hconva⟩ := whnfPeel_sound hclosed hpa0 hpa hda
      obtain ⟨hpb', db', hdb', hconvb⟩ := whnfPeel_sound hclosed hpb0 hpb hdb
      rw [← whClassOf_tm hca] at hpa' hda'
      rw [← whClassOf_tm hcb] at hpb' hdb'
      have hmid := convCls_econv hclosed hcls hr hpa' hpb' hda' hdb'
      exact .trans hconva (.trans hmid (.symm hconvb))
  termination_by structural h

  theorem convGuard_econv {tt : TermTrie} (hclosed : ClosedProtDefs tt)
      {e : MBool} {a b : Tm} {r : MBool} (h : ConvGuard tt e a b r) (hr : r = .t)
      (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
      {da db : Tm} (hda : TmDeltaTT tt a da) (hdb : TmDeltaTT tt b db) :
      e = .t ∧ EConv (erase da) (erase db) := by
    match h with
    | .f => cases hr
    | .t hl => exact ⟨rfl, convLazy_econv hclosed hl hr hpa hpb hda hdb⟩
  termination_by structural h

  theorem convCls_econv {tt : TermTrie} (hclosed : ClosedProtDefs tt)
      {ca cb : WhClass} {r : MBool} (h : ConvCls tt ca cb r) (hr : r = .t)
      (hpa : tmBindClosed (whClassToTm ca) = true) (hpb : tmBindClosed (whClassToTm cb) = true)
      {da db : Tm} (hda : TmDeltaTT tt (whClassToTm ca) da) (hdb : TmDeltaTT tt (whClassToTm cb) db) :
      EConv (erase da) (erase db) := by
    match h with
    | .lamLam _ hg =>
      match hda, hdb with
      | .lam hda', .lam hdb' => exact eConv_lam (convGuard_econv hclosed hg hr hpa hpb hda' hdb').2
    | .lamNeu (hb := hb) (sb := sb) (mb := mb) (mb1 := mb1) hreb hsh hl =>
      match hda with
      | .lam (b2 := da') hda' =>
        simp only [whClassToTm] at hpb hdb
        have hmb : mb = spRebuildFn hb sb := spRebuild_iff.mp hreb
        have hmb1 : mb1 = tmShift 0 1 mb := tmShift_iff.mp hsh
        have hpb' : tmBindClosed (.app mb1 (.db .z)) = true := by
          rw [hmb1, hmb]
          change (tmBindClosed (tmShift 0 1 (spRebuildFn hb sb)) && true) = true
          simp [tmBindClosed_shift hpb]
        have hdb' : TmDeltaTT tt (.app mb1 (.db .z)) (.app (tmShift 0 1 db) (.db .z)) := by
          rw [hmb1, hmb]; exact .app (tmDeltaTT_shift hclosed hdb) .db
        have hconv := convLazy_econv hclosed hl hr hpa hpb' hda' hdb'
        have hlam : EConv (.lam (erase da')) (.lam (.app (eshift 0 1 (erase db)) (.db 0))) := by
          simpa [erase, erase_shift] using eConv_lam hconv
        simpa [erase] using EConv.trans hlam (.step (Or.inr .eta))
    | .tlamTlam hl =>
      match hda, hdb with
      | .typeLam hda', .typeLam hdb' =>
        simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hpa hpb
        exact eConv_typeLam (convLazy_econv hclosed hl hr hpa.2 hpb.2 hda' hdb')
    | .tlamNeu (hb := hb) (sb := sb) (mb := mb) (mb1 := mb1) hreb htsh hl =>
      match hda with
      | .typeLam (b2 := da') hda' =>
        simp only [whClassToTm] at hpb hdb
        have hmb : mb = spRebuildFn hb sb := spRebuild_iff.mp hreb
        have hmb1 : mb1 = tmTShift 0 1 mb := tmTShift_iff.mp htsh
        simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hpa
        have hpb' : tmBindClosed (.typeApp mb1 (.var .z)) = true := by
          rw [hmb1, hmb]; simpa [tmBindClosed] using hpb
        have hdb' : TmDeltaTT tt (.typeApp mb1 (.var .z)) (.typeApp (tmTShift 0 1 db) (.var .z)) := by
          rw [hmb1, hmb]; exact .typeApp (tmDeltaTT_tshift hclosed hdb)
        have hconv := convLazy_econv hclosed hl hr hpa.2 hpb' hda' hdb'
        have htlam : EConv (.typeLam (erase da')) (.typeLam (.typeApp (etshift 0 1 (erase db)) (.var .z))) := by
          simpa [erase, erase_tshift] using eConv_typeLam hconv
        simpa [erase] using EConv.trans htlam (.step (Or.inr .teta))
    | .impImp hl hg =>
      match hda, hdb with
      | .imp hdp1 hdq1, .imp hdp2 hdq2 =>
        simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hpa hpb
        have ⟨he, hq⟩ := convGuard_econv hclosed hg hr hpa.2 hpb.2 hdq1 hdq2
        have hp := convLazy_econv hclosed hl he hpa.1 hpb.1 hdp1 hdp2
        exact eConv_imp hp hq
    | .impNeu hu => exact convUnfoldR_econv hclosed hu hr hpa hpb hda hdb
    | .allAll (ta := ta) (tb := tb) heq hg =>
      match hda, hdb with
      | .all hda', .all hdb' =>
        rw [tpEq_iff] at heq
        have ⟨het, hconv⟩ := convGuard_econv hclosed hg hr hpa hpb hda' hdb'
        have htp : ta = tb := by
          by_cases h0 : ta = tb
          · exact h0
          · simp [h0] at heq; rw [het] at heq; cases heq
        subst htp
        exact eConv_all hconv
    | .allNeu hu => exact convUnfoldR_econv hclosed hu hr hpa hpb hda hdb
    | .tallTall hl =>
      match hda, hdb with
      | .typeAll hda', .typeAll hdb' =>
        simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hpa hpb
        exact eConv_typeAll (convLazy_econv hclosed hl hr hpa.2 hpb.2 hda' hdb')
    | .tallNeu hu => exact convUnfoldR_econv hclosed hu hr hpa hpb hda hdb
    | .neuLam (ha := ha) (sa := sa) (ma := ma) (ma1 := ma1) hreb hsh hl =>
      match hdb with
      | .lam (b2 := db') hdb' =>
        simp only [whClassToTm] at hpa hda
        have hma : ma = spRebuildFn ha sa := spRebuild_iff.mp hreb
        have hma1 : ma1 = tmShift 0 1 ma := tmShift_iff.mp hsh
        have hpa' : tmBindClosed (.app ma1 (.db .z)) = true := by
          rw [hma1, hma]
          change (tmBindClosed (tmShift 0 1 (spRebuildFn ha sa)) && true) = true
          simp [tmBindClosed_shift hpa]
        have hda' : TmDeltaTT tt (.app ma1 (.db .z)) (.app (tmShift 0 1 da) (.db .z)) := by
          rw [hma1, hma]; exact .app (tmDeltaTT_shift hclosed hda) .db
        have hconv := convLazy_econv hclosed hl hr hpa' hpb hda' hdb'
        have hlam : EConv (.lam (.app (eshift 0 1 (erase da)) (.db 0))) (.lam (erase db')) := by
          simpa [erase, erase_shift] using eConv_lam hconv
        simpa [erase] using EConv.trans (.symm (.step (Or.inr .eta))) hlam
    | .neuTlam (ha := ha) (sa := sa) (ma := ma) (ma1 := ma1) hreb htsh hl =>
      match hdb with
      | .typeLam (b2 := db') hdb' =>
        simp only [whClassToTm] at hpa hda
        have hma : ma = spRebuildFn ha sa := spRebuild_iff.mp hreb
        have hma1 : ma1 = tmTShift 0 1 ma := tmTShift_iff.mp htsh
        simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hpb
        have hpa' : tmBindClosed (.typeApp ma1 (.var .z)) = true := by
          rw [hma1, hma]; simpa [tmBindClosed] using hpa
        have hda' : TmDeltaTT tt (.typeApp ma1 (.var .z)) (.typeApp (tmTShift 0 1 da) (.var .z)) := by
          rw [hma1, hma]; exact .typeApp (tmDeltaTT_tshift hclosed hda)
        have hconv := convLazy_econv hclosed hl hr hpa' hpb.2 hda' hdb'
        have htlam : EConv (.typeLam (.typeApp (etshift 0 1 (erase da)) (.var .z))) (.typeLam (erase db')) := by
          simpa [erase, erase_tshift] using eConv_typeLam hconv
        simpa [erase] using EConv.trans (.symm (.step (Or.inr .teta))) htlam
    | .neuImp hu => exact convUnfoldL_econv hclosed hu hr hpa hpb hda hdb
    | .neuAll hu => exact convUnfoldL_econv hclosed hu hr hpa hpb hda hdb
    | .neuTall hu => exact convUnfoldL_econv hclosed hu hr hpa hpb hda hdb
    | .neuNeu hneu => exact convNeu_econv hclosed hneu hr hpa hpb hda hdb
    | .lamTlam | .lamImp | .lamAll | .lamTall | .tlamLam | .tlamImp | .tlamAll | .tlamTall
    | .impLam | .impTlam | .impAll | .impTall | .allLam | .allTlam | .allImp | .allTall
    | .tallLam | .tallTlam | .tallImp | .tallAll => cases hr
  termination_by structural h

  theorem convUnfoldR_econv {tt : TermTrie} (hclosed : ClosedProtDefs tt)
      {ca : WhClass} {hb : Tm} {sb : Spine} {r : MBool}
      (h : ConvUnfoldR tt ca hb sb r) (hr : r = .t)
      (hpa : tmBindClosed (whClassToTm ca) = true) (hpb : tmBindClosed (spRebuildFn hb sb) = true)
      {da db : Tm} (hda : TmDeltaTT tt (whClassToTm ca) da)
      (hdb : TmDeltaTT tt (spRebuildFn hb sb) db) :
      EConv (erase da) (erase db) := by
    match h with
    | .mk hinfo hi => exact convUnfoldRInfo_econv hclosed hi hr hinfo hpa hpb hda hdb
  termination_by structural h

  theorem convUnfoldRInfo_econv {tt : TermTrie} (hclosed : ClosedProtDefs tt)
      {ca : WhClass} {hb : Tm} {sb : Spine} {info : TermRanked} {r : MBool}
      (h : ConvUnfoldRInfo tt ca sb info r) (hr : r = .t)
      (hinfo : TmDefInfo tt hb info)
      (hpa : tmBindClosed (whClassToTm ca) = true) (hpb : tmBindClosed (spRebuildFn hb sb) = true)
      {da db : Tm} (hda : TmDeltaTT tt (whClassToTm ca) da)
      (hdb : TmDeltaTT tt (spRebuildFn hb sb) db) :
      EConv (erase da) (erase db) := by
    match h with
    | .absent | .param => cases hr
    | .defn (a := a) (b := b) (wb := .wh _ _) hpeel hcls hrec =>
      obtain ⟨n, hhb, hget⟩ := tmDefInfo_def_unfold hinfo
      have ⟨_, _, hprot⟩ := hclosed n a b hget
      rw [hhb] at hpb hdb
      rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hpb
      have hpb_u : tmBindClosed (spRebuildFn b sb) = true := by
        rw [tmBindClosed_spRebuild, Bool.and_eq_true]
        exact ⟨tmBindClosed_of_prot hprot, hpb.2⟩
      have hdb_u : TmDeltaTT tt (spRebuildFn b sb) db :=
        tmDeltaTT_spRebuild_replace (fun _ hh => (tmDeltaTT_named_unfold hget).mp hh) hdb
      obtain ⟨hpb', db', hdb', hconvb⟩ := whnfPeel_sound hclosed hpeel hpb_u hdb_u
      rw [← whClassOf_tm hcls] at hpb' hdb'
      have hmid := convCls_econv hclosed hrec hr hpa hpb' hda hdb'
      exact .trans hmid (.symm hconvb)
  termination_by structural h

  theorem convUnfoldL_econv {tt : TermTrie} (hclosed : ClosedProtDefs tt)
      {ha : Tm} {sa : Spine} {cb : WhClass} {r : MBool}
      (h : ConvUnfoldL tt ha sa cb r) (hr : r = .t)
      (hpa : tmBindClosed (spRebuildFn ha sa) = true) (hpb : tmBindClosed (whClassToTm cb) = true)
      {da db : Tm} (hda : TmDeltaTT tt (spRebuildFn ha sa) da)
      (hdb : TmDeltaTT tt (whClassToTm cb) db) :
      EConv (erase da) (erase db) := by
    match h with
    | .mk hinfo hi => exact convUnfoldLInfo_econv hclosed hi hr hinfo hpa hpb hda hdb
  termination_by structural h

  theorem convUnfoldLInfo_econv {tt : TermTrie} (hclosed : ClosedProtDefs tt)
      {ha : Tm} {sa : Spine} {info : TermRanked} {cb : WhClass} {r : MBool}
      (h : ConvUnfoldLInfo tt sa info cb r) (hr : r = .t)
      (hinfo : TmDefInfo tt ha info)
      (hpa : tmBindClosed (spRebuildFn ha sa) = true) (hpb : tmBindClosed (whClassToTm cb) = true)
      {da db : Tm} (hda : TmDeltaTT tt (spRebuildFn ha sa) da)
      (hdb : TmDeltaTT tt (whClassToTm cb) db) :
      EConv (erase da) (erase db) := by
    match h with
    | .absent | .param => cases hr
    | .defn (a := a) (b := b) (wa := .wh _ _) hpeel hcls hrec =>
      obtain ⟨n, hha, hget⟩ := tmDefInfo_def_unfold hinfo
      have ⟨_, _, hprot⟩ := hclosed n a b hget
      rw [hha] at hpa hda
      rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hpa
      have hpa_u : tmBindClosed (spRebuildFn b sa) = true := by
        rw [tmBindClosed_spRebuild, Bool.and_eq_true]
        exact ⟨tmBindClosed_of_prot hprot, hpa.2⟩
      have hda_u : TmDeltaTT tt (spRebuildFn b sa) da :=
        tmDeltaTT_spRebuild_replace (fun _ hh => (tmDeltaTT_named_unfold hget).mp hh) hda
      obtain ⟨hpa', da', hda', hconva⟩ := whnfPeel_sound hclosed hpeel hpa_u hda_u
      rw [← whClassOf_tm hcls] at hpa' hda'
      have hmid := convCls_econv hclosed hrec hr hpa' hpb hda' hdb
      exact .trans hconva hmid
  termination_by structural h

  theorem convNeu_econv {tt : TermTrie} (hclosed : ClosedProtDefs tt)
      {ha : Tm} {sa : Spine} {hb : Tm} {sb : Spine} {r : MBool}
      (h : ConvNeu tt ha sa hb sb r) (hr : r = .t)
      (hpa : tmBindClosed (spRebuildFn ha sa) = true) (hpb : tmBindClosed (spRebuildFn hb sb) = true)
      {da db : Tm} (hda : TmDeltaTT tt (spRebuildFn ha sa) da)
      (hdb : TmDeltaTT tt (spRebuildFn hb sb) db) :
      EConv (erase da) (erase db) := by
    match h with
    | .mk heq hne => exact convNeuEq_econv hclosed hne hr (tmEq_iff.mp heq) hpa hpb hda hdb
  termination_by structural h

  theorem convNeuEq_econv {tt : TermTrie} (hclosed : ClosedProtDefs tt)
      {same : MBool} {ha : Tm} {sa : Spine} {hb : Tm} {sb : Spine} {r : MBool}
      (h : ConvNeuEq tt same ha sa hb sb r) (hr : r = .t)
      (hsame : same = (if ha = hb then .t else .f))
      (hpa : tmBindClosed (spRebuildFn ha sa) = true) (hpb : tmBindClosed (spRebuildFn hb sb) = true)
      {da db : Tm} (hda : TmDeltaTT tt (spRebuildFn ha sa) da)
      (hdb : TmDeltaTT tt (spRebuildFn hb sb) db) :
      EConv (erase da) (erase db) := by
    match h with
    | .t (ok := ok) hsp hsame' =>
      have hab : ha = hb := by
        by_cases h0 : ha = hb
        · exact h0
        · simp [h0] at hsame
      rw [← hab] at hpb hdb
      have hsp_ok : ok = MBool.t → EConv (erase da) (erase db) := fun hok => by
        have hpa' := (Bool.and_eq_true _ _).mp (tmBindClosed_spRebuild ha sa ▸ hpa)
        have hpb' := (Bool.and_eq_true _ _).mp (tmBindClosed_spRebuild ha sb ▸ hpb)
        obtain ⟨dha, dsa, hh1, hdsa, rfl⟩ := tmDeltaTT_spRebuild_iff.mp hda
        obtain ⟨dhb, dsb, hh2, hdsb, rfl⟩ := tmDeltaTT_spRebuild_iff.mp hdb
        rw [tmDeltaTT_unique hh1 hh2]
        exact convSp_econv hclosed hsp hok hpa'.2 hpb'.2 hdsa hdsb .refl
      exact convNeuSame_econv hclosed hsame' hr hsp_ok hpa hpb hda hdb
    | .f hia hib hdiff =>
      exact convNeuDiff_econv hclosed hdiff hr hia hib hpa hpb hda hdb
  termination_by structural h

  theorem convNeuSame_econv {tt : TermTrie} (hclosed : ClosedProtDefs tt)
      {ok : MBool} {ha : Tm} {sa sb : Spine} {r : MBool}
      (h : ConvNeuSame tt ok ha sa sb r) (hr : r = .t)
      {da db : Tm}
      (hsp_ok : ok = .t → EConv (erase da) (erase db))
      (hpa : tmBindClosed (spRebuildFn ha sa) = true) (hpb : tmBindClosed (spRebuildFn ha sb) = true)
      (hda : TmDeltaTT tt (spRebuildFn ha sa) da)
      (hdb : TmDeltaTT tt (spRebuildFn ha sb) db) :
      EConv (erase da) (erase db) := by
    match h with
    | .t => exact hsp_ok rfl
    | .f hinfo hi =>
      exact convNeuSameInfo_econv hclosed hi hr hinfo hpa hpb hda hdb
  termination_by structural h

  theorem convNeuSameInfo_econv {tt : TermTrie} (hclosed : ClosedProtDefs tt)
      {ha : Tm} {sa sb : Spine} {info : TermRanked} {r : MBool}
      (h : ConvNeuSameInfo tt sa sb info r) (hr : r = .t)
      (hinfo : TmDefInfo tt ha info)
      (hpa : tmBindClosed (spRebuildFn ha sa) = true) (hpb : tmBindClosed (spRebuildFn ha sb) = true)
      {da db : Tm} (hda : TmDeltaTT tt (spRebuildFn ha sa) da)
      (hdb : TmDeltaTT tt (spRebuildFn ha sb) db) :
      EConv (erase da) (erase db) := by
    match h with
    | .absent | .param => cases hr
    | .defn (a := a) (b := b) (wa := .wh _ _) (wb := .wh _ _) hpa0 hpb0 hca hcb hrec =>
      obtain ⟨n, hha, hget⟩ := tmDefInfo_def_unfold hinfo
      have ⟨_, _, hprot⟩ := hclosed n a b hget
      rw [hha] at hpa hpb hda hdb
      rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hpa hpb
      have hpa_u : tmBindClosed (spRebuildFn b sa) = true := by
        rw [tmBindClosed_spRebuild, Bool.and_eq_true]; exact ⟨tmBindClosed_of_prot hprot, hpa.2⟩
      have hpb_u : tmBindClosed (spRebuildFn b sb) = true := by
        rw [tmBindClosed_spRebuild, Bool.and_eq_true]; exact ⟨tmBindClosed_of_prot hprot, hpb.2⟩
      have hda_u := tmDeltaTT_spRebuild_replace (fun _ hh => (tmDeltaTT_named_unfold hget).mp hh) hda
      have hdb_u := tmDeltaTT_spRebuild_replace (fun _ hh => (tmDeltaTT_named_unfold hget).mp hh) hdb
      obtain ⟨hpa', da', hda', hconva⟩ := whnfPeel_sound hclosed hpa0 hpa_u hda_u
      obtain ⟨hpb', db', hdb', hconvb⟩ := whnfPeel_sound hclosed hpb0 hpb_u hdb_u
      rw [← whClassOf_tm hca] at hpa' hda'
      rw [← whClassOf_tm hcb] at hpb' hdb'
      have hmid := convCls_econv hclosed hrec hr hpa' hpb' hda' hdb'
      exact .trans hconva (.trans hmid (.symm hconvb))
  termination_by structural h

  theorem convNeuDiff_econv {tt : TermTrie} (hclosed : ClosedProtDefs tt)
      {ha : Tm} {sa : Spine} {ia : TermRanked} {hb : Tm} {sb : Spine} {ib : TermRanked} {r : MBool}
      (h : ConvNeuDiff tt ha sa ia hb sb ib r) (hr : r = .t)
      (hia : TmDefInfo tt ha ia) (hib : TmDefInfo tt hb ib)
      (hpa : tmBindClosed (spRebuildFn ha sa) = true) (hpb : tmBindClosed (spRebuildFn hb sb) = true)
      {da db : Tm} (hda : TmDeltaTT tt (spRebuildFn ha sa) da)
      (hdb : TmDeltaTT tt (spRebuildFn hb sb) db) :
      EConv (erase da) (erase db) := by
    match h with
    | .aa | .ap | .pa | .pp => cases hr
    | .da (ta := ta) (ba := ba) (wa := .wh _ _) hpeel hcls hrec
    | .dp (ta := ta) (ba := ba) (wa := .wh _ _) hpeel hcls hrec =>
      obtain ⟨n, hha, hget⟩ := tmDefInfo_def_unfold hia
      have ⟨_, _, hprot⟩ := hclosed n ta ba hget
      rw [hha] at hpa hda
      rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hpa
      have hpa_u : tmBindClosed (spRebuildFn ba sa) = true := by
        rw [tmBindClosed_spRebuild, Bool.and_eq_true]; exact ⟨tmBindClosed_of_prot hprot, hpa.2⟩
      have hda_u := tmDeltaTT_spRebuild_replace (fun _ hh => (tmDeltaTT_named_unfold hget).mp hh) hda
      obtain ⟨hpa', da', hda', hconva⟩ := whnfPeel_sound hclosed hpeel hpa_u hda_u
      rw [← whClassOf_tm hcls] at hpa' hda'
      exact .trans hconva (convCls_econv hclosed hrec hr hpa' hpb hda' hdb)
    | .ad (tb := tb) (bb := bb) (wb := .wh _ _) hpeel hcls hrec
    | .pd (tb := tb) (bb := bb) (wb := .wh _ _) hpeel hcls hrec =>
      obtain ⟨n, hhb, hget⟩ := tmDefInfo_def_unfold hib
      have ⟨_, _, hprot⟩ := hclosed n tb bb hget
      rw [hhb] at hpb hdb
      rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hpb
      have hpb_u : tmBindClosed (spRebuildFn bb sb) = true := by
        rw [tmBindClosed_spRebuild, Bool.and_eq_true]; exact ⟨tmBindClosed_of_prot hprot, hpb.2⟩
      have hdb_u := tmDeltaTT_spRebuild_replace (fun _ hh => (tmDeltaTT_named_unfold hget).mp hh) hdb
      obtain ⟨hpb', db', hdb', hconvb⟩ := whnfPeel_sound hclosed hpeel hpb_u hdb_u
      rw [← whClassOf_tm hcls] at hpb' hdb'
      exact .trans (convCls_econv hclosed hrec hr hpa hpb' hda hdb') (.symm hconvb)
    | .dd _ hpick =>
      exact convNeuPick_econv hclosed hpick hr hia hib hpa hpb hda hdb
  termination_by structural h

  theorem convNeuPick_econv {tt : TermTrie} (hclosed : ClosedProtDefs tt)
      {ord : Cmp} {ha : Tm} {sa : Spine} {ba hb : Tm} {sb : Spine} {bb : Tm} {r : MBool}
      {rka rkb : UNat} {ta tb : Tp}
      (h : ConvNeuPick tt ord ha sa ba hb sb bb r) (hr : r = .t)
      (hia : TmDefInfo tt ha (.defn rka ta ba)) (hib : TmDefInfo tt hb (.defn rkb tb bb))
      (hpa : tmBindClosed (spRebuildFn ha sa) = true) (hpb : tmBindClosed (spRebuildFn hb sb) = true)
      {da db : Tm} (hda : TmDeltaTT tt (spRebuildFn ha sa) da)
      (hdb : TmDeltaTT tt (spRebuildFn hb sb) db) :
      EConv (erase da) (erase db) := by
    match h with
    | .lt (wb := .wh _ _) hpeel hcls hrec =>
      obtain ⟨n, hhb, hget⟩ := tmDefInfo_def_unfold hib
      have ⟨_, _, hprot⟩ := hclosed n _ bb hget
      rw [hhb] at hpb hdb
      rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hpb
      have hpb_u : tmBindClosed (spRebuildFn bb sb) = true := by
        rw [tmBindClosed_spRebuild, Bool.and_eq_true]; exact ⟨tmBindClosed_of_prot hprot, hpb.2⟩
      have hdb_u := tmDeltaTT_spRebuild_replace (fun _ hh => (tmDeltaTT_named_unfold hget).mp hh) hdb
      obtain ⟨hpb', db', hdb', hconvb⟩ := whnfPeel_sound hclosed hpeel hpb_u hdb_u
      rw [← whClassOf_tm hcls] at hpb' hdb'
      exact .trans (convCls_econv hclosed hrec hr hpa hpb' hda hdb') (.symm hconvb)
    | .eq (wa := .wh _ _) hpeel hcls hrec | .gt (wa := .wh _ _) hpeel hcls hrec =>
      obtain ⟨n, hha, hget⟩ := tmDefInfo_def_unfold hia
      have ⟨_, _, hprot⟩ := hclosed n _ ba hget
      rw [hha] at hpa hda
      rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hpa
      have hpa_u : tmBindClosed (spRebuildFn ba sa) = true := by
        rw [tmBindClosed_spRebuild, Bool.and_eq_true]; exact ⟨tmBindClosed_of_prot hprot, hpa.2⟩
      have hda_u := tmDeltaTT_spRebuild_replace (fun _ hh => (tmDeltaTT_named_unfold hget).mp hh) hda
      obtain ⟨hpa', da', hda', hconva⟩ := whnfPeel_sound hclosed hpeel hpa_u hda_u
      rw [← whClassOf_tm hcls] at hpa' hda'
      exact .trans hconva (convCls_econv hclosed hrec hr hpa' hpb hda' hdb)
  termination_by structural h

  theorem convSp_econv {tt : TermTrie} (hclosed : ClosedProtDefs tt)
      {sa sb dsa dsb : Spine} {r : MBool}
      (h : ConvSp tt sa sb r) (hr : r = .t)
      (hpa : spineBindClosed sa = true) (hpb : spineBindClosed sb = true)
      (hdsa : SpineDeltaTT tt sa dsa) (hdsb : SpineDeltaTT tt sb dsb)
      {h1 h2 : Tm} (hh : EConv (erase h1) (erase h2)) :
      EConv (erase (spRebuildFn h1 dsa)) (erase (spRebuildFn h2 dsb)) := by
    match h with
    | .mk heq hne => exact convSpNe_econv hclosed hne hr (spEq_iff.mp heq) hpa hpb hdsa hdsb hh
  termination_by structural h

  theorem convSpNe_econv {tt : TermTrie} (hclosed : ClosedProtDefs tt)
      {same : MBool} {sa sb dsa dsb : Spine} {r : MBool}
      (h : ConvSpNe tt same sa sb r) (hr : r = .t)
      (hsame : same = (if sa = sb then .t else .f))
      (hpa : spineBindClosed sa = true) (hpb : spineBindClosed sb = true)
      (hdsa : SpineDeltaTT tt sa dsa) (hdsb : SpineDeltaTT tt sb dsb)
      {h1 h2 : Tm} (hh : EConv (erase h1) (erase h2)) :
      EConv (erase (spRebuildFn h1 dsa)) (erase (spRebuildFn h2 dsb)) := by
    match h with
    | .eq =>
      have hab : sa = sb := by
        by_cases h0 : sa = sb
        · exact h0
        · simp [h0] at hsame
      subst hab
      have hd_eq : dsa = dsb := by
        have huniq : ∀ {s ds1 ds2 : Spine}, SpineDeltaTT tt s ds1 → SpineDeltaTT tt s ds2 → ds1 = ds2 := by
          intro s ds1 ds2 h1 h2
          induction h1 generalizing ds2 with
          | nil => cases h2; rfl
          | tm hx _ ih =>
            cases h2 with
            | tm hx2 hrest2 => rw [tmDeltaTT_unique hx hx2, ih hrest2]
          | tp _ ih =>
            cases h2 with
            | tp hrest2 => rw [ih hrest2]
        exact huniq hdsa hdsb
      subst hd_eq
      exact eConv_spRebuild hh
    | .nn =>
      cases hdsa; cases hdsb; exact hh
    | .tmtm (ok := ok) hl hg =>
      match hdsa, hdsb with
      | .tm hdx hda_rest, .tm hdy hdb_rest =>
        simp only [spineBindClosed, Bool.and_eq_true] at hpa hpb
        have hok : ok = .t := by cases hg with | f => cases hr | t _ => rfl
        have hxy := convLazy_econv hclosed hl hok hpa.1 hpb.1 hdx hdy
        exact convSpGuard_econv hclosed hg hr hpa.2 hpb.2 hda_rest hdb_rest (eConv_app hh hxy)
    | .tptp (a := a) (b := b) (ok := ok) heq hg =>
      match hdsa, hdsb with
      | .tp hda_rest, .tp hdb_rest =>
        rw [tpEq_iff] at heq
        have hok : ok = .t := by cases hg with | f => cases hr | t _ => rfl
        have hab : a = b := by
          by_cases h0 : a = b
          · exact h0
          · simp [h0] at heq; rw [hok] at heq; cases heq
        subst hab
        exact convSpGuard_econv hclosed hg hr hpa hpb hda_rest hdb_rest (eConv_typeApp hh)
    | .nc | .cn | .tmtp | .tptm => cases hr
  termination_by structural h

  theorem convSpGuard_econv {tt : TermTrie} (hclosed : ClosedProtDefs tt)
      {ok : MBool} {sa sb dsa dsb : Spine} {r : MBool}
      (h : ConvSpGuard tt ok sa sb r) (hr : r = .t)
      (hpa : spineBindClosed sa = true) (hpb : spineBindClosed sb = true)
      (hdsa : SpineDeltaTT tt sa dsa) (hdsb : SpineDeltaTT tt sb dsb)
      {h1 h2 : Tm} (hh : EConv (erase h1) (erase h2)) :
      EConv (erase (spRebuildFn h1 dsa)) (erase (spRebuildFn h2 dsb)) := by
    match h with
    | .f => cases hr
    | .t hsp => exact convSp_econv hclosed hsp hr hpa hpb hdsa hdsb hh
  termination_by structural h
end

/-! ### `whnf.head` and its soundness into `EConv` -/

mutual
  inductive WhnfHead : TermTrie → Tm → WhClass → Prop
    | mk {tt : TermTrie} {m : Tm} {w : Whnf} {c r : WhClass} :
        TmWhnf m w → WhClassOf w c → WhnfHeadCls tt c r → WhnfHead tt m r

  inductive WhnfHeadCls : TermTrie → WhClass → WhClass → Prop
    | lam {tt : TermTrie} {a : Tp} {b : Tm} : WhnfHeadCls tt (.lam a b) (.lam a b)
    | tlam {tt : TermTrie} {b : Tm} : WhnfHeadCls tt (.tlam b) (.tlam b)
    | imp {tt : TermTrie} {p q : Tm} : WhnfHeadCls tt (.imp p q) (.imp p q)
    | all {tt : TermTrie} {a : Tp} {b : Tm} : WhnfHeadCls tt (.all a b) (.all a b)
    | tall {tt : TermTrie} {b : Tm} : WhnfHeadCls tt (.tall b) (.tall b)
    | neu {tt : TermTrie} {h : Tm} {sp : Spine} {info : TermRanked} {r : WhClass} :
        TmDefInfo tt h info → WhnfHeadNeu tt h sp info r → WhnfHeadCls tt (.neu h sp) r

  inductive WhnfHeadNeu : TermTrie → Tm → Spine → TermRanked → WhClass → Prop
    | absent {tt : TermTrie} {h : Tm} {sp : Spine} :
        WhnfHeadNeu tt h sp .absent (.neu h sp)
    | param {tt : TermTrie} {h : Tm} {sp : Spine} {a : Tp} :
        WhnfHeadNeu tt h sp (.param a) (.neu h sp)
    | defn {tt : TermTrie} {h : Tm} {sp : Spine} {rk : UNat} {a : Tp} {b : Tm}
        {w : Whnf} {c r : WhClass} :
        WhnfPeel b sp w → WhClassOf w c → WhnfHeadCls tt c r →
        WhnfHeadNeu tt h sp (.defn rk a b) r
end

mutual
  theorem whnfHead_sound {tt : TermTrie} (hclosed : ClosedProtDefs tt) :
      ∀ {m : Tm} {cls : WhClass}, WhnfHead tt m cls →
      tmBindClosed m = true → ∀ {dm : Tm}, TmDeltaTT tt m dm →
      tmBindClosed (whClassToTm cls) = true ∧
        ∃ dc, TmDeltaTT tt (whClassToTm cls) dc ∧ EConv (erase dm) (erase dc)
    | _, _, .mk (w := .wh _ _) (.mk hpeel) hc hcls, hp, _, hdm => by
      obtain ⟨hp1, d1, hd1, hconv1⟩ := whnfPeel_sound hclosed hpeel hp hdm
      rw [← whClassOf_tm hc] at hp1 hd1
      obtain ⟨hp2, dc, hdc, hconv2⟩ := whnfHeadCls_sound hclosed hcls hp1 hd1
      exact ⟨hp2, dc, hdc, .trans hconv1 hconv2⟩

  theorem whnfHeadCls_sound {tt : TermTrie} (hclosed : ClosedProtDefs tt) :
      ∀ {c r : WhClass}, WhnfHeadCls tt c r →
      tmBindClosed (whClassToTm c) = true → ∀ {dc : Tm}, TmDeltaTT tt (whClassToTm c) dc →
      tmBindClosed (whClassToTm r) = true ∧
        ∃ dr, TmDeltaTT tt (whClassToTm r) dr ∧ EConv (erase dc) (erase dr)
    | _, _, .lam, hp, dc, hdc => ⟨hp, dc, hdc, .refl⟩
    | _, _, .tlam, hp, dc, hdc => ⟨hp, dc, hdc, .refl⟩
    | _, _, .imp, hp, dc, hdc => ⟨hp, dc, hdc, .refl⟩
    | _, _, .all, hp, dc, hdc => ⟨hp, dc, hdc, .refl⟩
    | _, _, .tall, hp, dc, hdc => ⟨hp, dc, hdc, .refl⟩
    | _, _, .neu hinfo hneu, hp, _, hdc =>
      whnfHeadNeu_sound hclosed hneu hinfo hp hdc

  theorem whnfHeadNeu_sound {tt : TermTrie} (hclosed : ClosedProtDefs tt) :
      ∀ {h0 : Tm} {sp : Spine} {info : TermRanked} {r : WhClass},
      WhnfHeadNeu tt h0 sp info r → TmDefInfo tt h0 info →
      tmBindClosed (spRebuildFn h0 sp) = true →
      ∀ {dm : Tm}, TmDeltaTT tt (spRebuildFn h0 sp) dm →
      tmBindClosed (whClassToTm r) = true ∧
        ∃ dr, TmDeltaTT tt (whClassToTm r) dr ∧ EConv (erase dm) (erase dr)
    | _, _, _, _, .absent, _, hp, dm, hdm => ⟨hp, dm, hdm, .refl⟩
    | _, _, _, _, .param, _, hp, dm, hdm => ⟨hp, dm, hdm, .refl⟩
    | _, sp, .defn _ a b, _, .defn (w := .wh _ _) hpeel hc hcls, hinfo, hp, _, hdm => by
      obtain ⟨n, hh0, hget⟩ := tmDefInfo_def_unfold hinfo
      have ⟨_, _, hprot⟩ := hclosed n a b hget
      rw [hh0] at hp hdm
      rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hp
      have hp_u : tmBindClosed (spRebuildFn b sp) = true := by
        rw [tmBindClosed_spRebuild, Bool.and_eq_true]; exact ⟨tmBindClosed_of_prot hprot, hp.2⟩
      have hdm_u := tmDeltaTT_spRebuild_replace (fun _ hh => (tmDeltaTT_named_unfold hget).mp hh) hdm
      obtain ⟨hp1, d1, hd1, hconv1⟩ := whnfPeel_sound hclosed hpeel hp_u hdm_u
      rw [← whClassOf_tm hc] at hp1 hd1
      obtain ⟨hp2, dr, hdr, hconv2⟩ := whnfHeadCls_sound hclosed hcls hp1 hd1
      exact ⟨hp2, dr, hdr, .trans hconv1 hconv2⟩
end

/-! ## Section 6: Typing, subject reduction, erasure injectivity, and main soundness theorems -/

/-! ### List operations and Megalodon typing judgments (`tm.infer.env`, `tm.isprop.env`) -/

def primsNthFn : Prims → Nat → PrimEntry
  | .nil, _ => .none
  | .cons e _, 0 => e
  | .cons _ rest, n + 1 => primsNthFn rest n

inductive PrimsNth : Prims → UNat → PrimEntry → Prop
  | nil {i : UNat} : PrimsNth .nil i .none
  | z {e : PrimEntry} {rest : Prims} : PrimsNth (.cons e rest) .z e
  | s {e : PrimEntry} {rest : Prims} {i : UNat} {r : PrimEntry} :
      PrimsNth rest i r → PrimsNth (.cons e rest) (.s i) r

theorem primsNth_iff {ps : Prims} {i : UNat} {r : PrimEntry} :
    PrimsNth ps i r ↔ r = primsNthFn ps i.toNat := by
  induction ps generalizing i with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .nil
  | cons e rest ih =>
    cases i with
    | z =>
      constructor
      · intro h; cases h; rfl
      · rintro rfl; exact .z
    | s j =>
      constructor
      · intro h; cases h with | s hr => exact ih.mp hr
      · rintro rfl; exact .s (ih.mpr rfl)

def tpsNthFn : TpList → Nat → Option Tp
  | .nil, _ => none
  | .cons a _, 0 => some a
  | .cons _ rest, n + 1 => tpsNthFn rest n

inductive TpsNth : TpList → UNat → Tp → Prop
  | z {a : Tp} {rest : TpList} : TpsNth (.cons a rest) .z a
  | s {a : Tp} {rest : TpList} {i : UNat} {r : Tp} :
      TpsNth rest i r → TpsNth (.cons a rest) (.s i) r

theorem tpsNth_iff {ts : TpList} {i : UNat} {r : Tp} :
    TpsNth ts i r ↔ tpsNthFn ts i.toNat = some r := by
  induction ts generalizing i with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | cons a rest ih =>
    cases i with
    | z =>
      constructor
      · intro h; cases h; rfl
      · intro h; simp only [UNat.toNat, tpsNthFn, Option.some.injEq] at h; subst h; exact .z
    | s j =>
      constructor
      · intro h; cases h with | s hr => exact ih.mp hr
      · intro h; exact .s (ih.mpr h)

def tpsTShiftFn (c k : Nat) : TpList → TpList
  | .nil => .nil
  | .cons a rest => .cons (tpShift c k a) (tpsTShiftFn c k rest)

def tpsShift1Fn (ts : TpList) : TpList := tpsTShiftFn 0 1 ts

def tpsTInstFn (d : Nat) (t : Tp) : TpList → TpList
  | .nil => .nil
  | .cons a rest => .cons (tpInst d t a) (tpsTInstFn d t rest)

def tpsAppendFn : TpList → TpList → TpList
  | .nil, ts2 => ts2
  | .cons a rest, ts2 => .cons a (tpsAppendFn rest ts2)

def tpsLenFn : TpList → Nat
  | .nil => 0
  | .cons _ rest => tpsLenFn rest + 1

def tpsInsertFn : Nat → Tp → TpList → TpList
  | 0, u, ts => .cons u ts
  | _ + 1, u, .nil => .cons u .nil
  | c + 1, u, .cons a rest => .cons a (tpsInsertFn c u rest)

inductive TpsShift1 : TpList → TpList → Prop
  | nil : TpsShift1 .nil .nil
  | cons {a : Tp} {rest : TpList} {a2 : Tp} {rest2 : TpList} :
      TpShift .z (.s .z) a a2 → TpsShift1 rest rest2 →
      TpsShift1 (.cons a rest) (.cons a2 rest2)

theorem tpsShift1_iff {ts r : TpList} : TpsShift1 ts r ↔ r = tpsShift1Fn ts := by
  induction ts generalizing r with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .nil
  | cons a rest ih =>
    constructor
    · intro h; cases h with
      | cons ha hr =>
        rw [tpShift_iff.mp ha, ih.mp hr]; rfl
    · rintro rfl
      exact .cons (tpShift_iff.mpr rfl) (ih.mpr rfl)

theorem tpsNth_tshift (c k : Nat) (ts : TpList) (i : Nat) :
    tpsNthFn (tpsTShiftFn c k ts) i = (tpsNthFn ts i).map (tpShift c k) := by
  induction ts generalizing i with
  | nil => rfl
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

theorem tpsNth_tinst (d : Nat) (t : Tp) (ts : TpList) (i : Nat) :
    tpsNthFn (tpsTInstFn d t ts) i = (tpsNthFn ts i).map (tpInst d t) := by
  induction ts generalizing i with
  | nil => rfl
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

theorem tpsTShift_comm {c1 c2 k1 k2 : Nat} (hle : c1 ≤ c2) (ts : TpList) :
    tpsTShiftFn c1 k1 (tpsTShiftFn c2 k2 ts) = tpsTShiftFn (c2 + k1) k2 (tpsTShiftFn c1 k1 ts) := by
  induction ts with
  | nil => rfl
  | cons a rest ih => simp [tpsTShiftFn, tpShift_comm hle, ih]

theorem tpsTShift_tinst_ge {c d k : Nat} (hle : c ≤ d) (t : Tp) (ts : TpList) :
    tpsTShiftFn c k (tpsTInstFn d t ts) = tpsTInstFn (d + k) t (tpsTShiftFn c k ts) := by
  induction ts with
  | nil => rfl
  | cons a rest ih => simp [tpsTShiftFn, tpsTInstFn, tpShift_tpInst_ge hle, ih]

theorem tpsTInst_tshift_cancel (d : Nat) (t : Tp) (ts : TpList) :
    tpsTInstFn d t (tpsTShiftFn d 1 ts) = ts := by
  induction ts with
  | nil => rfl
  | cons a rest ih => simp [tpsTInstFn, tpsTShiftFn, tpInst_tpShift_cancel, ih]

theorem tpsNth_append_left {ts1 ts2 : TpList} {i : Nat} {a : Tp}
    (h : tpsNthFn ts1 i = some a) : tpsNthFn (tpsAppendFn ts1 ts2) i = some a := by
  induction ts1 generalizing i with
  | nil => cases h
  | cons b rest ih =>
    cases i with
    | zero => exact h
    | succ j => exact ih h

theorem tpsNth_append_lt {ts1 ts2 : TpList} {i : Nat} (hlt : i < tpsLenFn ts1) :
    tpsNthFn (tpsAppendFn ts1 ts2) i = tpsNthFn ts1 i := by
  induction ts1 generalizing i with
  | nil => simp [tpsLenFn] at hlt
  | cons b rest ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [tpsLenFn] at hlt
      exact ih (by omega)

theorem tpsNth_append_ge {ts1 ts2 : TpList} {i : Nat} (hle : tpsLenFn ts1 ≤ i) :
    tpsNthFn (tpsAppendFn ts1 ts2) i = tpsNthFn ts2 (i - tpsLenFn ts1) := by
  induction ts1 generalizing i with
  | nil => simp [tpsAppendFn, tpsLenFn]
  | cons b rest ih =>
    cases i with
    | zero => simp [tpsLenFn] at hle
    | succ j =>
      simp only [tpsLenFn] at hle ⊢
      have hsub : j + 1 - (tpsLenFn rest + 1) = j - tpsLenFn rest := by omega
      rw [hsub]
      exact ih (by omega)

theorem tpsShift1_append (ts1 ts2 : TpList) :
    tpsShift1Fn (tpsAppendFn ts1 ts2) = tpsAppendFn (tpsShift1Fn ts1) (tpsShift1Fn ts2) := by
  induction ts1 with
  | nil => rfl
  | cons a rest ih =>
    simp only [tpsAppendFn, tpsShift1Fn, tpsTShiftFn] at ih ⊢
    rw [ih]

theorem tpsLen_tshift (c k : Nat) (ts : TpList) : tpsLenFn (tpsTShiftFn c k ts) = tpsLenFn ts := by
  induction ts <;> simp [tpsTShiftFn, tpsLenFn, *]

theorem tpsLen_append (ts1 ts2 : TpList) :
    tpsLenFn (tpsAppendFn ts1 ts2) = tpsLenFn ts1 + tpsLenFn ts2 := by
  induction ts1 with
  | nil => simp [tpsAppendFn, tpsLenFn]
  | cons _ rest ih => simp [tpsAppendFn, tpsLenFn, ih]; omega

theorem tpsAppend_assoc (ts1 ts2 ts3 : TpList) :
    tpsAppendFn (tpsAppendFn ts1 ts2) ts3 = tpsAppendFn ts1 (tpsAppendFn ts2 ts3) := by
  induction ts1 with
  | nil => rfl
  | cons a rest ih => simp [tpsAppendFn, ih]

theorem tpsTShift_append (c k : Nat) (ts1 ts2 : TpList) :
    tpsTShiftFn c k (tpsAppendFn ts1 ts2) =
      tpsAppendFn (tpsTShiftFn c k ts1) (tpsTShiftFn c k ts2) := by
  induction ts1 with
  | nil => rfl
  | cons a rest ih => simp [tpsAppendFn, tpsTShiftFn, ih]

inductive InferNamed : TermEntry → Tp → Prop
  | param {a : Tp} : InferNamed (.param a) a
  | defn {a : Tp} {b : Tm} : InferNamed (.defn a b) a

inductive TmInferEnv : TermEnv → UNat → TpList → Tm → Tp → Prop
  | db {te : TermEnv} {d : UNat} {ts : TpList} {i : UNat} {a : Tp} :
      TpsNth ts i a → TmInferEnv te d ts (.db i) a
  | prim {ps : Prims} {tt : TermTrie} {d : UNat} {ts : TpList} {i : UNat} {a : Tp} :
      PrimsNth ps i (.some a) → TmInferEnv ⟨ps, tt⟩ d ts (.prim i) a
  | named {ps : Prims} {tt : TermTrie} {d : UNat} {ts : TpList} {n : Name} {e : TermEntry} {a : Tp} :
      TtGet tt n e → InferNamed e a → TmInferEnv ⟨ps, tt⟩ d ts (.named n) a
  | app {te : TermEnv} {d : UNat} {ts : TpList} {f x : Tm} {a b : Tp} :
      TmInferEnv te d ts f (.arr a b) → TmInferEnv te d ts x a →
      TmInferEnv te d ts (.app f x) b
  | typeApp {te : TermEnv} {d : UNat} {ts : TpList} {f : Tm} {a b r : Tp} :
      TpPlain d a .t → TmInferEnv te d ts f (.all b) → TpInst .z a b r →
      TmInferEnv te d ts (.typeApp f a) r
  | lam {te : TermEnv} {d : UNat} {ts : TpList} {a : Tp} {m : Tm} {b : Tp} :
      TpPlain d a .t → TmInferEnv te d (.cons a ts) m b →
      TmInferEnv te d ts (.lam a m) (.arr a b)
  | typeLam {te : TermEnv} {d : UNat} {ts : TpList} {m : Tm} {ts2 : TpList} {b : Tp} :
      TpsShift1 ts ts2 → TmInferEnv te (.s d) ts2 m b →
      TmInferEnv te d ts (.typeLam m) (.all b)
  | imp {te : TermEnv} {d : UNat} {ts : TpList} {p q : Tm} :
      TmInferEnv te d ts p .prop → TmInferEnv te d ts q .prop →
      TmInferEnv te d ts (.imp p q) .prop
  | all {te : TermEnv} {d : UNat} {ts : TpList} {a : Tp} {m : Tm} :
      TpPlain d a .t → TmInferEnv te d (.cons a ts) m .prop →
      TmInferEnv te d ts (.all a m) .prop

inductive TmIsPropEnv : TermEnv → UNat → TpList → Tm → Prop
  | typeAll {te : TermEnv} {d : UNat} {ts : TpList} {m : Tm} :
      TmIsPropEnv te (.s d) .nil m → TmIsPropEnv te d ts (.typeAll m)
  | db {te : TermEnv} {d : UNat} {ts : TpList} {i : UNat} :
      TmInferEnv te d ts (.db i) .prop → TmIsPropEnv te d ts (.db i)
  | named {te : TermEnv} {d : UNat} {ts : TpList} {n : Name} :
      TmInferEnv te d ts (.named n) .prop → TmIsPropEnv te d ts (.named n)
  | prim {te : TermEnv} {d : UNat} {ts : TpList} {i : UNat} :
      TmInferEnv te d ts (.prim i) .prop → TmIsPropEnv te d ts (.prim i)
  | app {te : TermEnv} {d : UNat} {ts : TpList} {f x : Tm} :
      TmInferEnv te d ts (.app f x) .prop → TmIsPropEnv te d ts (.app f x)
  | lam {te : TermEnv} {d : UNat} {ts : TpList} {a : Tp} {m : Tm} :
      TmInferEnv te d ts (.lam a m) .prop → TmIsPropEnv te d ts (.lam a m)
  | imp {te : TermEnv} {d : UNat} {ts : TpList} {p q : Tm} :
      TmInferEnv te d ts (.imp p q) .prop → TmIsPropEnv te d ts (.imp p q)
  | all {te : TermEnv} {d : UNat} {ts : TpList} {a : Tp} {m : Tm} :
      TmInferEnv te d ts (.all a m) .prop → TmIsPropEnv te d ts (.all a m)
  | typeApp {te : TermEnv} {d : UNat} {ts : TpList} {f : Tm} {a : Tp} :
      TmInferEnv te d ts (.typeApp f a) .prop → TmIsPropEnv te d ts (.typeApp f a)
  | typeLam {te : TermEnv} {d : UNat} {ts : TpList} {m : Tm} :
      TmInferEnv te d ts (.typeLam m) .prop → TmIsPropEnv te d ts (.typeLam m)

/-! ### Prefix-polymorphic shape predicates and depth-free typing (`TmPlainInfer`, `TmPlainProp`) -/

/-- A monomorphic (plain) type shape: contains no `Tp.all`. -/
def tpPlainShape : Tp → Bool
  | .var _ => true
  | .prop => true
  | .base _ => true
  | .arr a b => tpPlainShape a && tpPlainShape b
  | .all _ => false

/-- A prefix-polymorphic type shape: `Tp.all` only at the outermost prefix. -/
def tpPolyShape : Tp → Bool
  | .all a => tpPolyShape a
  | t => tpPlainShape t

theorem tpPlainShape_of_tpPlain {d : Nat} {a : Tp} (h : tpPlain d a = true) :
    tpPlainShape a = true := by
  induction a with
  | var _ | prop | base _ => rfl
  | arr x y ihx ihy =>
    simp only [tpPlain, Bool.and_eq_true] at h
    simp [tpPlainShape, ihx h.1, ihy h.2]
  | all _ => simp [tpPlain] at h

theorem tpPolyShape_of_plainShape {a : Tp} (h : tpPlainShape a = true) :
    tpPolyShape a = true := by
  cases a with
  | all _ => simp [tpPlainShape] at h
  | var _ | prop | base _ | arr _ _ => exact h

@[simp] theorem tpPlainShape_shift (c k : Nat) (a : Tp) :
    tpPlainShape (tpShift c k a) = tpPlainShape a := by
  induction a generalizing c with
  | var _ => simp only [tpShift]; split <;> rfl
  | prop | base _ => rfl
  | arr x y ihx ihy => simp [tpShift, tpPlainShape, ihx, ihy]
  | all _ => rfl

@[simp] theorem tpPolyShape_shift (c k : Nat) (a : Tp) :
    tpPolyShape (tpShift c k a) = tpPolyShape a := by
  induction a generalizing c with
  | var _ => simp only [tpShift]; split <;> rfl
  | prop | base _ => rfl
  | arr x y _ _ =>
    change tpPlainShape (tpShift c k (.arr x y)) = tpPlainShape (.arr x y)
    exact tpPlainShape_shift c k (.arr x y)
  | all b ih => exact ih (c + 1)

theorem tpPlainShape_inst {d : Nat} {t a : Tp}
    (ht : tpPlainShape t = true) (ha : tpPlainShape a = true) :
    tpPlainShape (tpInst d t a) = true := by
  induction a generalizing d with
  | var i =>
    simp only [tpInst]
    split
    · rfl
    · split
      · simp [ht]
      · rfl
  | prop | base _ => rfl
  | arr x y ihx ihy =>
    simp only [tpPlainShape, Bool.and_eq_true] at ha
    simp [tpInst, tpPlainShape, ihx ha.1, ihy ha.2]
  | all _ => simp [tpPlainShape] at ha

theorem tpPolyShape_inst {d : Nat} {t a : Tp}
    (ht : tpPlainShape t = true) (ha : tpPolyShape a = true) :
    tpPolyShape (tpInst d t a) = true := by
  induction a generalizing d with
  | all b ih => exact ih ha
  | var _ | prop | base _ | arr _ _ =>
    exact tpPolyShape_of_plainShape (tpPlainShape_inst ht ha)

/-- Context where every term-variable type is monomorphic (`tpPlainShape`). -/
def PlainCtx (ts : TpList) : Prop :=
  ∀ i a, tpsNthFn ts i = some a → tpPlainShape a = true

theorem plainCtx_nil : PlainCtx .nil := fun _ _ h => by cases h

theorem plainCtx_cons {a : Tp} {ts : TpList} (ha : tpPlainShape a = true) (hts : PlainCtx ts) :
    PlainCtx (.cons a ts) := by
  intro i b h
  cases i with
  | zero => simp only [tpsNthFn, Option.some.injEq] at h; subst h; exact ha
  | succ j => exact hts j b h

theorem plainCtx_tshift {c k : Nat} {ts : TpList} (hts : PlainCtx ts) :
    PlainCtx (tpsTShiftFn c k ts) := by
  intro i b h
  rw [tpsNth_tshift] at h
  cases h0 : tpsNthFn ts i with
  | none => rw [h0] at h; cases h
  | some a =>
    rw [h0] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    rw [tpPlainShape_shift]; exact hts i a h0

theorem plainCtx_tinst {d : Nat} {t : Tp} {ts : TpList}
    (ht : tpPlainShape t = true) (hts : PlainCtx ts) :
    PlainCtx (tpsTInstFn d t ts) := by
  intro i b h
  rw [tpsNth_tinst] at h
  cases h0 : tpsNthFn ts i with
  | none => rw [h0] at h; cases h
  | some a =>
    rw [h0] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    exact tpPlainShape_inst ht (hts i a h0)

theorem plainCtx_append {ts1 ts2 : TpList} (h1 : PlainCtx ts1) (h2 : PlainCtx ts2) :
    PlainCtx (tpsAppendFn ts1 ts2) := by
  intro i a h
  by_cases hlt : i < tpsLenFn ts1
  · rw [tpsNth_append_lt hlt] at h; exact h1 i a h
  · rw [tpsNth_append_ge (by omega)] at h; exact h2 _ a h

/-- Depth-free prefix-polymorphic typing judgment (strictly generalizes `TmInferEnv`). -/
inductive TmPlainInfer (env : TermEnv) : TpList → Tm → Tp → Prop
  | db {ts : TpList} {i : UNat} {a : Tp} :
      tpsNthFn ts i.toNat = some a → TmPlainInfer env ts (.db i) a
  | prim {ts : TpList} {i : UNat} {a : Tp} :
      primsNthFn env.ps i.toNat = .some a → TmPlainInfer env ts (.prim i) a
  | named {ts : TpList} {n : Name} {e : TermEntry} {a : Tp} :
      ttGetFn env.tt n = e → InferNamed e a → TmPlainInfer env ts (.named n) a
  | app {ts : TpList} {f x : Tm} {a b : Tp} :
      TmPlainInfer env ts f (.arr a b) → TmPlainInfer env ts x a →
      TmPlainInfer env ts (.app f x) b
  | typeApp {ts : TpList} {f : Tm} {a b : Tp} :
      tpPlainShape a = true → TmPlainInfer env ts f (.all b) →
      TmPlainInfer env ts (.typeApp f a) (tpInst 0 a b)
  | lam {ts : TpList} {a : Tp} {m : Tm} {b : Tp} :
      tpPlainShape a = true → TmPlainInfer env (.cons a ts) m b →
      TmPlainInfer env ts (.lam a m) (.arr a b)
  | typeLam {ts : TpList} {m : Tm} {b : Tp} :
      TmPlainInfer env (tpsShift1Fn ts) m b →
      TmPlainInfer env ts (.typeLam m) (.all b)
  | imp {ts : TpList} {p q : Tm} :
      TmPlainInfer env ts p .prop → TmPlainInfer env ts q .prop →
      TmPlainInfer env ts (.imp p q) .prop
  | all {ts : TpList} {a : Tp} {m : Tm} :
      tpPlainShape a = true → TmPlainInfer env (.cons a ts) m .prop →
      TmPlainInfer env ts (.all a m) .prop

inductive TmPlainProp (env : TermEnv) : TpList → Tm → Prop
  | typeAll {ts : TpList} {m : Tm} : TmPlainProp env .nil m → TmPlainProp env ts (.typeAll m)
  | ofInfer {ts : TpList} {m : Tm} : TmPlainInfer env ts m .prop → TmPlainProp env ts m

theorem tpPlainShape_of_TpPlain {d : UNat} {a : Tp} (hp : TpPlain d a .t) :
    tpPlainShape a = true := by
  have h0 := tpPlain_iff.mp hp
  have h1 : tpPlain d.toNat a = true := by
    cases h2 : tpPlain d.toNat a with
    | true => rfl
    | false => rw [h2] at h0; cases h0
  exact tpPlainShape_of_tpPlain h1

theorem tmPlainInfer_of_inferEnv {env : TermEnv} {d : UNat} {ts : TpList} {m : Tm} {ty : Tp}
    (h : TmInferEnv env d ts m ty) : TmPlainInfer env ts m ty := by
  induction h with
  | db hn => exact .db (tpsNth_iff.mp hn)
  | prim hp => exact .prim (primsNth_iff.mp hp).symm
  | named hg hi => exact .named (ttGet_iff.mp hg).symm hi
  | app _ _ ihf ihx => exact .app ihf ihx
  | typeApp hp _ hinst ih =>
    rw [tpInst_iff.mp hinst]
    exact .typeApp (tpPlainShape_of_TpPlain hp) ih
  | lam hp _ ih => exact .lam (tpPlainShape_of_TpPlain hp) ih
  | typeLam hsh _ ih =>
    rw [tpsShift1_iff.mp hsh] at ih
    exact .typeLam ih
  | imp _ _ ihp ihq => exact .imp ihp ihq
  | all hp _ ih => exact .all (tpPlainShape_of_TpPlain hp) ih

theorem tmPlainProp_of_isPropEnv {env : TermEnv} {d : UNat} {ts : TpList} {m : Tm}
    (h : TmIsPropEnv env d ts m) : TmPlainProp env ts m := by
  induction h with
  | typeAll _ ih => exact .typeAll ih
  | db hi | named hi | prim hi | app hi | lam hi | imp hi | all hi | typeApp hi | typeLam hi =>
    exact .ofInfer (tmPlainInfer_of_inferEnv hi)

/-- Well-typed environment contract matching `ADMIT-PARAM-IDX` and `ADMIT-DEF-IDX`:
every primitive, parameter, and definition has a closed prefix-polymorphic type, and every
definition body is closed, protected, and well-typed at its declared type in the empty context. -/
structure WellTypedEnv (env : TermEnv) : Prop where
  prims_closed : ∀ i a, primsNthFn env.ps i = .some a → tpFtv a = 0 ∧ tpPolyShape a = true
  params_closed : ∀ n a, ttGetFn env.tt n = .param a → tpFtv a = 0 ∧ tpPolyShape a = true
  defs_ok : ∀ n a b, ttGetFn env.tt n = .defn a b →
    tpFtv a = 0 ∧ tpPolyShape a = true ∧ tmFv b = 0 ∧ tmFtv b = 0 ∧ tmProt b = true ∧
      TmInferEnv env .z .nil b a

theorem WellTypedEnv.closedProtDefs {env : TermEnv} (h : WellTypedEnv env) :
    ClosedProtDefs env.tt := fun n a b hget =>
  let ⟨_, _, hfv, hftv, hprot, _⟩ := h.defs_ok n a b hget
  ⟨hfv, hftv, hprot⟩

theorem WellTypedEnv.inferNamed_ok {env : TermEnv} (h : WellTypedEnv env)
    {n : Name} {e : TermEntry} {a : Tp} (hg : ttGetFn env.tt n = e) (hi : InferNamed e a) :
    tpFtv a = 0 ∧ tpPolyShape a = true := by
  cases hi with
  | param => exact h.params_closed n a hg
  | defn =>
    have ⟨hftv, hpoly, _⟩ := h.defs_ok n a _ hg
    exact ⟨hftv, hpoly⟩

/-! ### Subject reduction for `TmPlainInfer` and `TmPlainProp` -/

theorem tmPlainInfer_append {env : TermEnv} {ts1 ts2 : TpList} {m : Tm} {ty : Tp}
    (h : TmPlainInfer env ts1 m ty) : TmPlainInfer env (tpsAppendFn ts1 ts2) m ty := by
  induction h generalizing ts2 with
  | db hn => exact .db (tpsNth_append_left hn)
  | prim hp => exact .prim hp
  | named hg hi => exact .named hg hi
  | app _ _ ihf ihx => exact .app (ihf) (ihx)
  | typeApp hp _ ih => exact .typeApp hp ih
  | lam hp _ ih => exact .lam hp ih
  | typeLam _ ih =>
    apply TmPlainInfer.typeLam
    rw [tpsShift1_append]
    exact ih (ts2 := tpsShift1Fn ts2)
  | imp _ _ ihp ihq => exact .imp ihp ihq
  | all hp _ ih => exact .all hp ih

theorem tmPlainInfer_shift_pre {env : TermEnv} {pre mid rest : TpList} {m : Tm} {ty : Tp}
    (h : TmPlainInfer env (tpsAppendFn pre rest) m ty) :
    TmPlainInfer env (tpsAppendFn pre (tpsAppendFn mid rest))
      (tmShift (tpsLenFn pre) (tpsLenFn mid) m) ty := by
  generalize hts : tpsAppendFn pre rest = ts at h
  induction h generalizing pre mid rest with
  | @db ts i a hn =>
    subst hts
    simp only [tmShift]
    split
    · next hlt =>
      apply TmPlainInfer.db
      rw [tpsNth_append_lt hlt] at hn ⊢
      exact hn
    · next hge =>
      apply TmPlainInfer.db
      rw [tpsNth_append_ge (by omega)] at hn
      rw [UNat.toNat_ofNat]
      have hge1 : tpsLenFn pre ≤ tpsLenFn mid + i.toNat := by omega
      rw [tpsNth_append_ge hge1]
      have hge2 : tpsLenFn mid ≤ tpsLenFn mid + i.toNat - tpsLenFn pre := by omega
      rw [tpsNth_append_ge hge2]
      have hidx : tpsLenFn mid + i.toNat - tpsLenFn pre - tpsLenFn mid = i.toNat - tpsLenFn pre := by omega
      rw [hidx]; exact hn
  | prim hp => exact .prim hp
  | named hg hi => exact .named hg hi
  | app _ _ ihf ihx => exact .app (ihf hts) (ihx hts)
  | typeApp hp _ ih => exact .typeApp hp (ih hts)
  | @lam ts a m b hp _ ih =>
    subst hts
    have h' := ih (pre := .cons a pre) (mid := mid) (rest := rest) rfl
    simpa [tmShift, tpsLenFn] using TmPlainInfer.lam hp h'
  | typeLam _ ih =>
    subst hts
    have h' := ih (pre := tpsShift1Fn pre) (mid := tpsShift1Fn mid) (rest := tpsShift1Fn rest)
      (by rw [tpsShift1_append])
    simp only [tpsShift1Fn, tpsLen_tshift] at h'
    apply TmPlainInfer.typeLam
    rw [tpsShift1_append, tpsShift1_append]
    exact h'
  | imp _ _ ihp ihq => exact .imp (ihp hts) (ihq hts)
  | @all ts a m hp _ ih =>
    subst hts
    have h' := ih (pre := .cons a pre) (mid := mid) (rest := rest) rfl
    simpa [tmShift, tpsLenFn] using TmPlainInfer.all hp h'

theorem tmPlainInfer_shift1_zero {env : TermEnv} {a : Tp} {ts : TpList} {m : Tm} {ty : Tp}
    (h : TmPlainInfer env ts m ty) :
    TmPlainInfer env (.cons a ts) (tmShift 0 1 m) ty :=
  tmPlainInfer_shift_pre (pre := .nil) (mid := .cons a .nil) (rest := ts) h

theorem tmPlainInfer_shift_inv_pre {env : TermEnv} {pre mid rest : TpList} {m : Tm} {ty : Tp}
    (h : TmPlainInfer env (tpsAppendFn pre (tpsAppendFn mid rest))
      (tmShift (tpsLenFn pre) (tpsLenFn mid) m) ty) :
    TmPlainInfer env (tpsAppendFn pre rest) m ty := by
  induction m generalizing pre mid rest ty with
  | db i =>
    simp only [tmShift] at h
    split at h
    · next hlt =>
      cases h with
      | db hn =>
        rw [tpsNth_append_lt hlt] at hn
        exact .db (by rw [tpsNth_append_lt hlt]; exact hn)
    · next hge =>
      cases h with
      | db hn =>
        rw [UNat.toNat_ofNat] at hn
        have hge1 : tpsLenFn pre ≤ tpsLenFn mid + i.toNat := by omega
        rw [tpsNth_append_ge hge1] at hn
        have hge2 : tpsLenFn mid ≤ tpsLenFn mid + i.toNat - tpsLenFn pre := by omega
        rw [tpsNth_append_ge hge2] at hn
        have hidx : tpsLenFn mid + i.toNat - tpsLenFn pre - tpsLenFn mid = i.toNat - tpsLenFn pre := by omega
        rw [hidx] at hn
        exact .db (by rw [tpsNth_append_ge (by omega)]; exact hn)
  | named n => cases h with | named hg hi => exact .named hg hi
  | prim i => cases h with | prim hp => exact .prim hp
  | app f x ihf ihx =>
    cases h with
    | app hf hx => exact .app (ihf hf) (ihx hx)
  | lam a b ih =>
    cases h with
    | lam hp hb =>
      exact .lam hp (ih (pre := .cons a pre) (mid := mid) (rest := rest) (by simpa [tpsAppendFn, tpsLenFn] using hb))
  | imp p q ihp ihq =>
    cases h with
    | imp hp hq => exact .imp (ihp hp) (ihq hq)
  | all a b ih =>
    cases h with
    | all hp hb =>
      exact .all hp (ih (pre := .cons a pre) (mid := mid) (rest := rest) (by simpa [tpsAppendFn, tpsLenFn] using hb))
  | typeApp f a ih =>
    cases h with
    | typeApp hp hf => exact .typeApp hp (ih hf)
  | typeLam b ih =>
    cases h with
    | typeLam hb =>
      rw [tpsShift1_append, tpsShift1_append] at hb
      have h' := ih (pre := tpsShift1Fn pre) (mid := tpsShift1Fn mid) (rest := tpsShift1Fn rest)
        (by simpa [tpsShift1Fn, tpsLen_tshift] using hb)
      rw [← tpsShift1_append] at h'
      exact .typeLam h'
  | typeAll _ => cases h

theorem tmPlainInfer_ctx_agree {env : TermEnv} {ts1 ts2 : TpList} {m : Tm} {ty : Tp}
    (hagree : ∀ i, i < tmFv m → tpsNthFn ts1 i = tpsNthFn ts2 i)
    (h : TmPlainInfer env ts1 m ty) : TmPlainInfer env ts2 m ty := by
  induction h generalizing ts2 with
  | @db ts i a hn =>
    have heq := hagree i.toNat (by simp [tmFv])
    exact .db (heq ▸ hn)
  | prim hp => exact .prim hp
  | named hg hi => exact .named hg hi
  | app _ _ ihf ihx =>
    exact .app
      (ihf (fun i hi => hagree i (by simp only [tmFv]; omega)))
      (ihx (fun i hi => hagree i (by simp only [tmFv]; omega)))
  | typeApp hp _ ih => exact .typeApp hp (ih hagree)
  | @lam ts a m b hp _ ih =>
    apply TmPlainInfer.lam hp
    apply ih
    intro i hi
    cases i with
    | zero => rfl
    | succ j => exact hagree j (by simp only [tmFv]; omega)
  | typeLam _ ih =>
    apply TmPlainInfer.typeLam
    apply ih
    intro i hi
    rw [tpsShift1Fn, tpsShift1Fn, tpsNth_tshift, tpsNth_tshift, hagree i hi]
  | imp _ _ ihp ihq =>
    exact .imp
      (ihp (fun i hi => hagree i (by simp only [tmFv]; omega)))
      (ihq (fun i hi => hagree i (by simp only [tmFv]; omega)))
  | @all ts a m hp _ ih =>
    apply TmPlainInfer.all hp
    apply ih
    intro i hi
    cases i with
    | zero => rfl
    | succ j => exact hagree j (by simp only [tmFv]; omega)

theorem tmPlainInfer_inst_pre {env : TermEnv} {pre rest : TpList} {u : Tp} {n m : Tm} {ty : Tp}
    (hn : TmPlainInfer env rest n u) (hbc : tmBindClosed m = true)
    (hm : TmPlainInfer env (tpsAppendFn pre (.cons u rest)) m ty) :
    TmPlainInfer env (tpsAppendFn pre rest) (tmInst (tpsLenFn pre) n m) ty := by
  generalize hts : tpsAppendFn pre (.cons u rest) = ts at hm
  induction hm generalizing pre rest with
  | @db ts i a hnth =>
    subst hts
    simp only [tmInst]
    split
    · next hlt =>
      rw [tpsNth_append_lt hlt] at hnth
      exact .db (by rw [tpsNth_append_lt hlt]; exact hnth)
    · split
      · next hge heq =>
        rw [tpsNth_append_ge (by omega)] at hnth
        have hz : i.toNat - tpsLenFn pre = 0 := by omega
        rw [hz] at hnth; simp only [tpsNthFn, Option.some.injEq] at hnth; subst hnth
        exact tmPlainInfer_shift_pre (pre := .nil) (mid := pre) (rest := rest) hn
      · next hge hne =>
        rw [tpsNth_append_ge (by omega)] at hnth
        have hpos : ∃ k, i.toNat - tpsLenFn pre = k + 1 := ⟨i.toNat - tpsLenFn pre - 1, by omega⟩
        obtain ⟨k, hk⟩ := hpos
        rw [hk] at hnth; simp only [tpsNthFn] at hnth
        apply TmPlainInfer.db
        rw [UNat.toNat_ofNat, tpsNth_append_ge (by omega)]
        have hidx : i.toNat - 1 - tpsLenFn pre = k := by omega
        rw [hidx]; exact hnth
  | prim hp => exact .prim hp
  | named hg hi => exact .named hg hi
  | app _ _ ihf ihx =>
    simp only [tmBindClosed, Bool.and_eq_true] at hbc
    exact .app (ihf hn hbc.1 hts) (ihx hn hbc.2 hts)
  | typeApp hp _ ih => exact .typeApp hp (ih hn hbc hts)
  | @lam ts a m b hp _ ih =>
    subst hts
    have h' := ih (pre := .cons a pre) (rest := rest) hn hbc rfl
    simpa [tmInst, tpsLenFn] using TmPlainInfer.lam hp h'
  | @typeLam ts b ty0 hb _ =>
    subst hts
    simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at hbc
    have hi : tmInst (tpsLenFn pre) n b = b := tmInst_fv_noop (by omega)
    simp only [tmInst, hi]
    exact .typeLam (tmPlainInfer_ctx_agree (fun i hi0 => by omega) hb)
  | imp _ _ ihp ihq =>
    simp only [tmBindClosed, Bool.and_eq_true] at hbc
    exact .imp (ihp hn hbc.1 hts) (ihq hn hbc.2 hts)
  | @all ts a m hp _ ih =>
    subst hts
    have h' := ih (pre := .cons a pre) (rest := rest) hn hbc rfl
    simpa [tmInst, tpsLenFn] using TmPlainInfer.all hp h'

theorem tmPlainInfer_inst0 {env : TermEnv} {ts : TpList} {u : Tp} {n m : Tm} {ty : Tp}
    (hn : TmPlainInfer env ts n u) (hbc : tmBindClosed m = true)
    (hm : TmPlainInfer env (.cons u ts) m ty) :
    TmPlainInfer env ts (tmInst 0 n m) ty :=
  tmPlainInfer_inst_pre (pre := .nil) (rest := ts) hn hbc hm

theorem tmPlainInfer_tshift {env : TermEnv} (henv : WellTypedEnv env)
    {c k : Nat} {ts : TpList} {m : Tm} {ty : Tp}
    (h : TmPlainInfer env ts m ty) :
    TmPlainInfer env (tpsTShiftFn c k ts) (tmTShift c k m) (tpShift c k ty) := by
  induction h generalizing c with
  | @db ts i a hn =>
    apply TmPlainInfer.db
    rw [tpsNth_tshift, hn]; rfl
  | @prim ts i a hp =>
    have ⟨hftv, _⟩ := henv.prims_closed i.toNat a hp
    rw [tpShift_ftv_noop (by omega)]
    exact .prim hp
  | @named ts n e a hg hi =>
    have ⟨hftv, _⟩ := henv.inferNamed_ok hg hi
    rw [tpShift_ftv_noop (by omega)]
    exact .named hg hi
  | app _ _ ihf ihx => exact .app ihf ihx
  | @typeApp ts f a b hp _ ih =>
    have hcomm := tpShift_tpInst_le (c := c) (d := 0) (k := k) (Nat.zero_le c) a b
    rw [hcomm]
    exact .typeApp (by rw [tpPlainShape_shift]; exact hp) ih
  | lam hp _ ih => exact .lam (by rw [tpPlainShape_shift]; exact hp) ih
  | typeLam _ ih =>
    simp only [tmTShift, tpShift]
    apply TmPlainInfer.typeLam
    rw [tpsShift1Fn, tpsTShift_comm (Nat.zero_le c)]
    exact ih (c := c + 1)
  | imp _ _ ihp ihq => exact .imp ihp ihq
  | all hp _ ih => exact .all (by rw [tpPlainShape_shift]; exact hp) ih

theorem tpShift_injective {c k : Nat} {a b : Tp} (h : tpShift c k a = tpShift c k b) : a = b := by
  induction a generalizing b c with
  | var i =>
    cases b with
    | var j =>
      simp only [tpShift, Tp.var.injEq] at h
      split at h <;> split at h
      · exact congrArg Tp.var h
      · have := congrArg UNat.toNat h; rw [UNat.toNat_ofNat] at this; omega
      · have := congrArg UNat.toNat h; rw [UNat.toNat_ofNat] at this; omega
      · have := congrArg UNat.toNat h; rw [UNat.toNat_ofNat, UNat.toNat_ofNat] at this
        have hij : i.toNat = j.toNat := by omega
        exact congrArg Tp.var (by rw [← UNat.ofNat_toNat i, ← UNat.ofNat_toNat j, hij])
    | _ => simp [tpShift] at h
  | prop => cases b <;> simp [tpShift] at h ⊢
  | base i =>
    cases b with
    | base j => simp only [tpShift, Tp.base.injEq] at h; rw [h]
    | _ => simp [tpShift] at h
  | arr x y ihx ihy =>
    cases b with
    | arr x2 y2 =>
      simp only [tpShift, Tp.arr.injEq] at h
      rw [ihx h.1, ihy h.2]
    | _ => simp [tpShift] at h
  | all x ih =>
    cases b with
    | all x2 =>
      simp only [tpShift, Tp.all.injEq] at h
      rw [ih h]
    | _ => simp [tpShift] at h

theorem tmPlainInfer_tshift_inv {env : TermEnv} (henv : WellTypedEnv env)
    {c : Nat} {ts : TpList} {m : Tm} {ty : Tp}
    (h : TmPlainInfer env (tpsTShiftFn c 1 ts) (tmTShift c 1 m) ty) :
    ∃ ty0, ty = tpShift c 1 ty0 ∧ TmPlainInfer env ts m ty0 := by
  induction m generalizing c ts ty with
  | db i =>
    cases h with
    | db hn =>
      rw [tpsNth_tshift] at hn
      cases h0 : tpsNthFn ts i.toNat with
      | none => rw [h0] at hn; cases hn
      | some a =>
        rw [h0] at hn; simp only [Option.map_some, Option.some.injEq] at hn
        exact ⟨a, hn.symm, .db h0⟩
  | prim i =>
    cases h with
    | prim hp =>
      have ⟨hftv, _⟩ := henv.prims_closed i.toNat ty hp
      exact ⟨ty, (tpShift_ftv_noop (by omega)).symm, .prim hp⟩
  | named n =>
    cases h with
    | named hg hi =>
      have ⟨hftv, _⟩ := henv.inferNamed_ok hg hi
      exact ⟨ty, (tpShift_ftv_noop (by omega)).symm, .named hg hi⟩
  | app f x ihf ihx =>
    cases h with
    | app hf hx =>
      obtain ⟨tf, htf, hpf⟩ := ihf hf
      obtain ⟨tx, htx, hpx⟩ := ihx hx
      cases tf with
      | arr a0 b0 =>
        simp only [tpShift, Tp.arr.injEq] at htf
        have htxa : tx = a0 := tpShift_injective (htx.symm.trans htf.1)
        subst htxa
        exact ⟨b0, htf.2, .app hpf hpx⟩
      | var _ => simp only [tpShift] at htf; split at htf <;> cases htf
      | _ => simp [tpShift] at htf
  | typeApp f a ih =>
    cases h with
    | typeApp hp hf =>
      obtain ⟨tf, htf, hpf⟩ := ih hf
      cases tf with
      | all b0 =>
        simp only [tpShift, Tp.all.injEq] at htf
        rw [tpPlainShape_shift] at hp
        have hcomm := tpShift_tpInst_le (c := c) (d := 0) (k := 1) (Nat.zero_le c) a b0
        exact ⟨tpInst 0 a b0, by rw [htf, hcomm, Nat.sub_zero], .typeApp hp hpf⟩
      | var _ => simp only [tpShift] at htf; split at htf <;> cases htf
      | _ => simp [tpShift] at htf
  | lam a b ih =>
    cases h with
    | lam hp hb =>
      rw [tpPlainShape_shift] at hp
      obtain ⟨tb, htb, hpb⟩ := ih (ts := .cons a ts) hb
      exact ⟨.arr a tb, by simp [tpShift, htb], .lam hp hpb⟩
  | typeLam b ih =>
    cases h with
    | typeLam hb =>
      rw [tpsShift1Fn, tpsTShift_comm (Nat.zero_le c)] at hb
      obtain ⟨tb, htb, hpb⟩ := ih (c := c + 1) (ts := tpsShift1Fn ts) hb
      exact ⟨.all tb, by simp [tpShift, htb], .typeLam hpb⟩
  | imp p q ihp ihq =>
    cases h with
    | imp hp hq =>
      obtain ⟨tp0, htp, hpp⟩ := ihp hp
      obtain ⟨tq0, htq, hpq⟩ := ihq hq
      have hp0 : tp0 = .prop := tpShift_injective (htp.symm)
      have hq0 : tq0 = .prop := tpShift_injective (htq.symm)
      subst hp0; subst hq0
      exact ⟨.prop, rfl, .imp hpp hpq⟩
  | all a b ih =>
    cases h with
    | all hp hb =>
      rw [tpPlainShape_shift] at hp
      obtain ⟨tb, htb, hpb⟩ := ih (ts := .cons a ts) hb
      have hb0 : tb = .prop := tpShift_injective (htb.symm)
      subst hb0
      exact ⟨.prop, rfl, .all hp hpb⟩
  | typeAll _ => cases h

theorem tmPlainInfer_tinst {env : TermEnv} (henv : WellTypedEnv env)
    {d : Nat} {t : Tp} (ht : tpPlainShape t = true) {ts : TpList} {m : Tm} {ty : Tp}
    (h : TmPlainInfer env ts m ty) :
    TmPlainInfer env (tpsTInstFn d t ts) (tmTInst d t m) (tpInst d t ty) := by
  induction h generalizing d with
  | @db ts i a hn =>
    apply TmPlainInfer.db
    rw [tpsNth_tinst, hn]; rfl
  | @prim ts i a hp =>
    have ⟨hftv, _⟩ := henv.prims_closed i.toNat a hp
    rw [tpInst_ftv_noop (by omega)]
    exact .prim hp
  | @named ts n e a hg hi =>
    have ⟨hftv, _⟩ := henv.inferNamed_ok hg hi
    rw [tpInst_ftv_noop (by omega)]
    exact .named hg hi
  | app _ _ ihf ihx => exact .app ihf ihx
  | @typeApp ts f a b hp _ ih =>
    have hcomm := tpInst_tpInst (d1 := 0) (d2 := d) (Nat.zero_le d) t a b
    simp only [Nat.sub_zero] at hcomm
    rw [hcomm]
    exact .typeApp (tpPlainShape_inst ht hp) ih
  | lam hp _ ih => exact .lam (tpPlainShape_inst ht hp) ih
  | typeLam _ ih =>
    simp only [tmTInst, tpInst]
    apply TmPlainInfer.typeLam
    rw [tpsShift1Fn, tpsTShift_tinst_ge (Nat.zero_le d)]
    exact ih (d := d + 1)
  | imp _ _ ihp ihq => exact .imp ihp ihq
  | all hp _ ih => exact .all (tpPlainShape_inst ht hp) ih

theorem tmPlainProp_shift1_zero {env : TermEnv} {a : Tp} {ts : TpList} {m : Tm}
    (h : TmPlainProp env ts m) : TmPlainProp env (.cons a ts) (tmShift 0 1 m) := by
  cases h with
  | @typeAll _ b hb =>
    -- Wait: for `typeAll b`, `tmShift 0 1 (.typeAll b) = .typeAll (tmShift 0 1 b)`;
    -- if `tmBindClosed (.typeAll b) = true`, `tmFv b = 0`, so `tmShift 0 1 b = b`!
    -- Even better: `TmPlainProp env .nil b` has `tmFv b = 0` automatically (no free db vars in `.nil`)!
    have hfv0 : ∀ {u : Tm}, TmPlainProp env .nil u → tmShift 0 1 u = u := by
      intro u hu
      have hinf : ∀ {ts0 : TpList} {w : Tm} {ty : Tp}, TmPlainInfer env ts0 w ty →
          tmFv w ≤ tpsLenFn ts0 := by
        intro ts0 w ty hw
        induction hw with
        | db hn =>
          have hlt : ∀ {l : TpList} {i : Nat} {a : Tp}, tpsNthFn l i = some a → i < tpsLenFn l := by
            intro l i a h0; induction l generalizing i with
            | nil => cases h0
            | cons _ rest ihr =>
              cases i with
              | zero => simp [tpsLenFn]
              | succ j => simp only [tpsLenFn]; have := ihr h0; omega
          have := hlt hn; simp only [tmFv]; omega
        | prim _ | named _ _ => exact Nat.zero_le _
        | app _ _ ihf ihx => simp only [tmFv]; omega
        | typeApp _ _ ih => exact ih
        | lam _ _ ih => simp only [tmFv, tpsLenFn] at ih ⊢; omega
        | typeLam _ ih => simp only [tpsShift1Fn, tpsLen_tshift] at ih; exact ih
        | imp _ _ ihp ihq => simp only [tmFv]; omega
        | all _ _ ih => simp only [tmFv, tpsLenFn] at ih ⊢; omega
      have hp0 : ∀ {ts0 : TpList} {w : Tm}, TmPlainProp env ts0 w → tmFv w ≤ tpsLenFn ts0 := by
        intro ts0 w hw; induction hw with
        | typeAll _ ih => simp only [tpsLenFn] at ih; simp only [tmFv]; omega
        | ofInfer hi => exact hinf hi
      exact tmShift_fv_noop (by have := hp0 hu; simp only [tpsLenFn] at this; omega)
    simp only [tmShift, hfv0 hb]
    exact .typeAll hb
  | ofInfer hi => exact .ofInfer (tmPlainInfer_shift1_zero hi)

theorem tmPlainProp_tinst0 {env : TermEnv} (henv : WellTypedEnv env)
    {t : Tp} (ht : tpPlainShape t = true) {ts : TpList} {m : Tm}
    (h : TmPlainProp env (tpsShift1Fn ts) m) :
    TmPlainProp env ts (tmTInst 0 t m) := by
  generalize hts : tpsShift1Fn ts = ts0 at h
  have hgen : ∀ {d : Nat} {ts1 : TpList} {w : Tm}, TmPlainProp env ts1 w →
      TmPlainProp env (tpsTInstFn d t ts1) (tmTInst d t w) := by
    intro d ts1 w hw
    induction hw generalizing d with
    | typeAll _ ih => exact .typeAll (ih (d := d + 1))
    | ofInfer hi => exact .ofInfer (tmPlainInfer_tinst henv ht hi)
  have h1 := hgen (d := 0) h
  rw [← hts, tpsShift1Fn, tpsTInst_tshift_cancel] at h1
  exact h1

mutual
  theorem tmDeltaTT_preserves_plainInfer {env : TermEnv} (henv : WellTypedEnv env) :
      ∀ {ts : TpList} {m d : Tm} {ty : Tp},
      TmDeltaTT env.tt m d → TmPlainInfer env ts m ty → TmPlainInfer env ts d ty
    | _, _, _, _, .db, hi => hi
    | _, _, _, _, .named hg hd, .named hg' hi' => by
      have heq := (ttGet_iff.mp hg).trans hg'
      cases heq
      exact deltaTTNamed_preserves_plainInfer henv (ttGet_iff.mp hg) hd hi'
    | _, _, _, _, .prim, hi => hi
    | _, _, _, _, .app hf hx, .app hif hix =>
      .app (tmDeltaTT_preserves_plainInfer henv hf hif) (tmDeltaTT_preserves_plainInfer henv hx hix)
    | _, _, _, _, .lam hb, .lam hp hib =>
      .lam hp (tmDeltaTT_preserves_plainInfer henv hb hib)
    | _, _, _, _, .imp hp hq, .imp hip hiq =>
      .imp (tmDeltaTT_preserves_plainInfer henv hp hip) (tmDeltaTT_preserves_plainInfer henv hq hiq)
    | _, _, _, _, .all hb, .all hp hib =>
      .all hp (tmDeltaTT_preserves_plainInfer henv hb hib)
    | _, _, _, _, .typeApp hf, .typeApp hp hif =>
      .typeApp hp (tmDeltaTT_preserves_plainInfer henv hf hif)
    | _, _, _, _, .typeLam hb, .typeLam hib =>
      .typeLam (tmDeltaTT_preserves_plainInfer henv hb hib)
    | _, _, _, _, .typeAll _, hi => by cases hi

  theorem deltaTTNamed_preserves_plainInfer {env : TermEnv} (henv : WellTypedEnv env) :
      ∀ {ts : TpList} {n : Name} {e : TermEntry} {d : Tm} {ty : Tp},
      e = ttGetFn env.tt n → DeltaTTNamed env.tt n e d → InferNamed e ty →
      TmPlainInfer env ts d ty
    | ts, n, .defn a b, _, _, he, .unfold hb, .defn => by
      have ⟨_, _, _, _, _, hinf⟩ := henv.defs_ok n a b he.symm
      have hplain : TmPlainInfer env .nil b a := tmPlainInfer_of_inferEnv hinf
      exact tmPlainInfer_append (ts1 := .nil) (ts2 := ts) (tmDeltaTT_preserves_plainInfer henv hb hplain)
    | _, _, .param _, _, _, he, .param, .param => .named he.symm .param
    | _, _, .absent, _, _, _, .absent, hi => by cases hi
end

theorem tmDeltaTT_preserves_plainProp {env : TermEnv} (henv : WellTypedEnv env) :
    ∀ {ts : TpList} {m d : Tm},
    TmDeltaTT env.tt m d → TmPlainProp env ts m → TmPlainProp env ts d
  | _, _, _, .typeAll hb, .typeAll hp => .typeAll (tmDeltaTT_preserves_plainProp henv hb hp)
  | _, _, _, h, .ofInfer hi => .ofInfer (tmDeltaTT_preserves_plainInfer henv h hi)

/-! Subject reduction for `TmNf` under `TmPlainInfer` and `TmPlainProp`. -/
mutual
  theorem tmNf_preserves_plainInfer {env : TermEnv} (henv : WellTypedEnv env) :
      ∀ {ts : TpList} {m r : Tm} {ty : Tp},
      TmNf m r → tmBindClosed m = true → TmPlainInfer env ts m ty → TmPlainInfer env ts r ty
    | _, _, _, _, .db, _, hi => hi
    | _, _, _, _, .named, _, hi => hi
    | _, _, _, _, .prim, _, hi => hi
    | _, _, _, _, .app hf hx happ, hbc, .app hif hix => by
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      have ⟨hpf, _, _, _⟩ := tmNf_props hf hbc.1
      have ⟨hpx, _, _, _⟩ := tmNf_props hx hbc.2
      exact nfApp_preserves_plainInfer henv happ hpf hpx
        (tmNf_preserves_plainInfer henv hf hbc.1 hif)
        (tmNf_preserves_plainInfer henv hx hbc.2 hix)
    | _, _, _, _, .lam hb hlam, hbc, .lam hp hib =>
      nfLam_preserves_plainInfer hlam hp (tmNf_preserves_plainInfer henv hb hbc hib)
    | _, _, _, _, .imp hp hq, hbc, .imp hip hiq => by
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      exact .imp (tmNf_preserves_plainInfer henv hp hbc.1 hip) (tmNf_preserves_plainInfer henv hq hbc.2 hiq)
    | _, _, _, _, .all hb, hbc, .all hp hib =>
      .all hp (tmNf_preserves_plainInfer henv hb hbc hib)
    | _, _, _, _, .typeApp hf htapp, hbc, .typeApp hp hif => by
      have ⟨hpf, _, _, _⟩ := tmNf_props hf hbc
      exact nfTApp_preserves_plainInfer henv htapp hpf hp (tmNf_preserves_plainInfer henv hf hbc hif)
    | _, _, _, _, .typeLam hb htlam, hbc, .typeLam hib => by
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      exact nfTLam_preserves_plainInfer henv htlam (tmNf_preserves_plainInfer henv hb hbc.2 hib)
    | _, _, _, _, .typeAll _, _, hi => by cases hi

  theorem nfApp_preserves_plainInfer {env : TermEnv} (henv : WellTypedEnv env) :
      ∀ {ts : TpList} {f x r : Tm} {a b : Tp},
      NfApp f x r → tmBindClosed f = true → tmBindClosed x = true →
      TmPlainInfer env ts f (.arr a b) → TmPlainInfer env ts x a →
      TmPlainInfer env ts r b
    | _, .lam _ body, x, _, _, _, .beta (t := t) hinst hnf, hpf, hpx, .lam _ hib, hix => by
      have ht : t = tmInst 0 x body := tmInst_iff.mp hinst
      have hpb : tmBindClosed body = true := hpf
      exact tmNf_preserves_plainInfer henv hnf (ht ▸ tmBindClosed_inst hpx hpb)
        (ht ▸ tmPlainInfer_inst0 hix hpb hib)
    | _, _, _, _, _, _, .db, _, _, hif, hix => .app hif hix
    | _, _, _, _, _, _, .named, _, _, hif, hix => .app hif hix
    | _, _, _, _, _, _, .prim, _, _, hif, hix => .app hif hix
    | _, _, _, _, _, _, .app, _, _, hif, hix => .app hif hix
    | _, _, _, _, _, _, .imp, _, _, hif, hix => .app hif hix
    | _, _, _, _, _, _, .all, _, _, hif, hix => .app hif hix
    | _, _, _, _, _, _, .typeApp, _, _, hif, hix => .app hif hix
    | _, _, _, _, _, _, .typeLam, _, _, hif, hix => .app hif hix
    | _, _, _, _, _, _, .typeAll, _, _, hif, hix => .app hif hix

  theorem nfLam_preserves_plainInfer {env : TermEnv} :
      ∀ {ts : TpList} {a : Tp} {m r : Tm} {b : Tp},
      NfLam a m r → tpPlainShape a = true → TmPlainInfer env (.cons a ts) m b →
      TmPlainInfer env ts r (.arr a b)
    | _, _, _, _, _, .app heta, hp, him => nfEta_preserves_plainInfer heta hp him
    | _, _, _, _, _, .db, hp, him => .lam hp him
    | _, _, _, _, _, .named, hp, him => .lam hp him
    | _, _, _, _, _, .prim, hp, him => .lam hp him
    | _, _, _, _, _, .lam, hp, him => .lam hp him
    | _, _, _, _, _, .imp, hp, him => .lam hp him
    | _, _, _, _, _, .all, hp, him => .lam hp him
    | _, _, _, _, _, .typeApp, hp, him => .lam hp him
    | _, _, _, _, _, .typeLam, hp, him => .lam hp him
    | _, _, _, _, _, .typeAll, hp, him => .lam hp him

  theorem nfEta_preserves_plainInfer {env : TermEnv} :
      ∀ {ts : TpList} {a : Tp} {f x r : Tm} {b : Tp},
      NfEta a f x r → tpPlainShape a = true → TmPlainInfer env (.cons a ts) (.app f x) b →
      TmPlainInfer env ts r (.arr a b)
    | ts, a, f, _, r, b, .eta _ hdown, _, .app hif hix => by
      cases hix with
      | db hnth =>
        simp only [UNat.toNat_z, tpsNthFn, Option.some.injEq] at hnth; subst hnth
        have hs : tmShift 0 1 r = f := tmDown_sound hdown
        rw [← hs] at hif
        exact tmPlainInfer_shift_inv_pre (pre := .nil) (mid := .cons a .nil) (rest := ts) hif
    | _, _, _, _, _, _, .etaFree _, hp, him => .lam hp him
    | _, _, _, _, _, _, .noDb, hp, him => .lam hp him
    | _, _, _, _, _, _, .noNamed, hp, him => .lam hp him
    | _, _, _, _, _, _, .noPrim, hp, him => .lam hp him
    | _, _, _, _, _, _, .noApp, hp, him => .lam hp him
    | _, _, _, _, _, _, .noLam, hp, him => .lam hp him
    | _, _, _, _, _, _, .noImp, hp, him => .lam hp him
    | _, _, _, _, _, _, .noAll, hp, him => .lam hp him
    | _, _, _, _, _, _, .noTApp, hp, him => .lam hp him
    | _, _, _, _, _, _, .noTLam, hp, him => .lam hp him
    | _, _, _, _, _, _, .noTAll, hp, him => .lam hp him

  theorem nfTApp_preserves_plainInfer {env : TermEnv} (henv : WellTypedEnv env) :
      ∀ {ts : TpList} {f : Tm} {a : Tp} {r : Tm} {b : Tp},
      NfTApp f a r → tmBindClosed f = true → tpPlainShape a = true →
      TmPlainInfer env ts f (.all b) → TmPlainInfer env ts r (tpInst 0 a b)
    | ts, .typeLam body, a, _, _, .tbeta (t := t) htinst hnf, hpf, hp, .typeLam hib => by
      have ht : t = tmTInst 0 a body := tmTInst_iff.mp htinst
      simp only [tmBindClosed, Bool.and_eq_true] at hpf
      have hpt : tmBindClosed t = true := by rw [ht, tmBindClosed_tinst]; exact hpf.2
      have hi1 := tmPlainInfer_tinst henv (d := 0) hp hib
      rw [tpsShift1Fn, tpsTInst_tshift_cancel] at hi1
      exact tmNf_preserves_plainInfer henv hnf hpt (ht ▸ hi1)
    | _, _, _, _, _, .db, _, hp, hif => .typeApp hp hif
    | _, _, _, _, _, .named, _, hp, hif => .typeApp hp hif
    | _, _, _, _, _, .prim, _, hp, hif => .typeApp hp hif
    | _, _, _, _, _, .app, _, hp, hif => .typeApp hp hif
    | _, _, _, _, _, .lam, _, hp, hif => .typeApp hp hif
    | _, _, _, _, _, .imp, _, hp, hif => .typeApp hp hif
    | _, _, _, _, _, .all, _, hp, hif => .typeApp hp hif
    | _, _, _, _, _, .typeApp, _, hp, hif => .typeApp hp hif
    | _, _, _, _, _, .typeAll, _, hp, hif => .typeApp hp hif

  theorem nfTLam_preserves_plainInfer {env : TermEnv} (henv : WellTypedEnv env) :
      ∀ {ts : TpList} {m r : Tm} {b : Tp},
      NfTLam m r → TmPlainInfer env (tpsShift1Fn ts) m b →
      TmPlainInfer env ts r (.all b)
    | _, _, _, _, .typeApp hteta, him => nfTEta_preserves_plainInfer henv hteta him
    | _, _, _, _, .db, him => .typeLam him
    | _, _, _, _, .named, him => .typeLam him
    | _, _, _, _, .prim, him => .typeLam him
    | _, _, _, _, .app, him => .typeLam him
    | _, _, _, _, .lam, him => .typeLam him
    | _, _, _, _, .imp, him => .typeLam him
    | _, _, _, _, .all, him => .typeLam him
    | _, _, _, _, .typeLam, him => .typeLam him
    | _, _, _, _, .typeAll, him => .typeLam him

  theorem nfTEta_preserves_plainInfer {env : TermEnv} (henv : WellTypedEnv env) :
      ∀ {ts : TpList} {f : Tm} {a : Tp} {r : Tm} {b : Tp},
      NfTEta f a r → TmPlainInfer env (tpsShift1Fn ts) (.typeApp f a) b →
      TmPlainInfer env ts r (.all b)
    | ts, f, _, r, _, .teta _ htdown, .typeApp _ hif => by
      have hs : tmTShift 0 1 r = f := tmTDown_sound htdown
      rw [← hs, tpsShift1Fn] at hif
      obtain ⟨ty0, hty0, hir⟩ := tmPlainInfer_tshift_inv henv hif
      cases ty0 with
      | all b0 =>
        simp only [tpShift, Tp.all.injEq] at hty0
        rw [hty0, tpInst_var0_tpShift1_gen 0 b0]
        exact hir
      | var _ => simp only [tpShift] at hty0; split at hty0 <;> cases hty0
      | _ => simp [tpShift] at hty0
    | _, _, _, _, _, .tetaFree _, him => .typeLam him
    | _, _, _, _, _, .noVar, him => .typeLam him
    | _, _, _, _, _, .noProp, him => .typeLam him
    | _, _, _, _, _, .noBase, him => .typeLam him
    | _, _, _, _, _, .noArr, him => .typeLam him
    | _, _, _, _, _, .noAll, him => .typeLam him
end

theorem tmNf_preserves_plainProp {env : TermEnv} (henv : WellTypedEnv env) :
    ∀ {ts : TpList} {m r : Tm},
    TmNf m r → tmBindClosed m = true → TmPlainProp env ts m → TmPlainProp env ts r
  | _, _, _, .typeAll hb, hbc, .typeAll hp => by
    simp only [tmBindClosed, Bool.and_eq_true] at hbc
    exact .typeAll (tmNf_preserves_plainProp henv hb hbc.2 hp)
  | _, _, _, h, hbc, .ofInfer hi => .ofInfer (tmNf_preserves_plainInfer henv h hbc hi)

/-! ### Prefix-polymorphic `isTAppNoLam` and Erasure Injectivity on well-typed beta-normal terms -/

def isNeutralTm : Tm → Bool
  | .lam _ _ => false
  | .typeLam _ => false
  | _ => true

theorem neutral_plainInfer_polyShape {env : TermEnv} (henv : WellTypedEnv env) :
    ∀ {ts : TpList} {m : Tm} {ty : Tp},
    PlainCtx ts → isNeutralTm m = true → isBetaNormal m = true →
    TmPlainInfer env ts m ty → tpPolyShape ty = true
  | _, .db i, _, hctx, _, _, .db hn => tpPolyShape_of_plainShape (hctx i.toNat _ hn)
  | _, .prim i, _, _, _, _, .prim hp => (henv.prims_closed i.toNat _ hp).2
  | _, .named n, _, _, _, _, .named hg hi => (henv.inferNamed_ok hg hi).2
  | _, .app f x, _, hctx, _, hb, .app hif _ => by
    have ⟨hbf, _⟩ := isBetaNormal_app_left hb
    have hneu : isNeutralTm f = true := by
      cases f with
      | lam _ _ => simp [isBetaNormal] at hb
      | typeLam _ => cases hif
      | _ => rfl
    have hpoly := neutral_plainInfer_polyShape henv hctx hneu hbf hif
    simp only [tpPolyShape, tpPlainShape, Bool.and_eq_true] at hpoly
    exact tpPolyShape_of_plainShape hpoly.2
  | _, .typeApp f a, _, hctx, _, hb, .typeApp hp hif => by
    have hbf := isBetaNormal_typeApp_left hb
    have hneu : isNeutralTm f = true := by
      cases f with
      | typeLam _ => simp [isBetaNormal] at hb
      | lam _ _ => cases hif
      | _ => rfl
    have hpoly := neutral_plainInfer_polyShape henv hctx hneu hbf hif
    exact tpPolyShape_inst hp hpoly
  | _, .imp _ _, _, _, _, _, .imp _ _ => rfl
  | _, .all _ _, _, _, _, _, .all _ _ => rfl
  | _, .lam _ _, _, _, hneu, _, _ => by simp [isNeutralTm] at hneu
  | _, .typeLam _, _, _, hneu, _, _ => by simp [isNeutralTm] at hneu

theorem betaNormal_all_noLam {env : TermEnv} (henv : WellTypedEnv env)
    {ts : TpList} {m : Tm} {ty : Tp} (hctx : PlainCtx ts) (hneu : isNeutralTm m = true)
    (hb : isBetaNormal m = true) (hi : TmPlainInfer env ts m ty)
    (hall : ∃ b, ty = .all b) : tmNoLam m = true := by
  induction hi with
  | db hn =>
    obtain ⟨b, rfl⟩ := hall
    have hpl := hctx _ _ hn; simp [tpPlainShape] at hpl
  | prim _ => rfl
  | named _ _ => rfl
  | @app ts f x a b hif _ _ _ =>
    obtain ⟨b0, rfl⟩ := hall
    have ⟨hbf, _⟩ := isBetaNormal_app_left hb
    have hneuf : isNeutralTm f = true := by
      cases f with
      | lam _ _ => simp [isBetaNormal] at hb
      | typeLam _ => cases hif
      | _ => rfl
    have hpoly := neutral_plainInfer_polyShape henv hctx hneuf hbf hif
    simp [tpPolyShape, tpPlainShape] at hpoly
  | @typeApp ts f a b _ hif ih =>
    have hbf := isBetaNormal_typeApp_left hb
    have hneuf : isNeutralTm f = true := by
      cases f with
      | typeLam _ => simp [isBetaNormal] at hb
      | lam _ _ => cases hif
      | _ => rfl
    exact ih hctx hneuf hbf ⟨b, rfl⟩
  | lam _ _ _ => simp [isNeutralTm] at hneu
  | typeLam _ _ => simp [isNeutralTm] at hneu
  | imp _ _ _ _ => obtain ⟨_, h⟩ := hall; cases h
  | all _ _ _ => obtain ⟨_, h⟩ := hall; cases h

theorem plainInfer_betaNormal_tAppNoLam {env : TermEnv} (henv : WellTypedEnv env) :
    ∀ {ts : TpList} {m : Tm} {ty : Tp},
    PlainCtx ts → isBetaNormal m = true → TmPlainInfer env ts m ty → isTAppNoLam m = true
  | _, .db _, _, _, _, .db _ => rfl
  | _, .prim _, _, _, _, .prim _ => rfl
  | _, .named _, _, _, _, .named _ _ => rfl
  | _, .app f x, _, hctx, hb, .app hif hix => by
    have ⟨hbf, hbx⟩ := isBetaNormal_app_left hb
    simp only [isTAppNoLam, Bool.and_eq_true]
    exact ⟨plainInfer_betaNormal_tAppNoLam henv hctx hbf hif,
      plainInfer_betaNormal_tAppNoLam henv hctx hbx hix⟩
  | _, .typeApp f a, _, hctx, hb, .typeApp _ hif => by
    have hbf := isBetaNormal_typeApp_left hb
    have hneu : isNeutralTm f = true := by
      cases f with
      | typeLam _ => simp [isBetaNormal] at hb
      | lam _ _ => cases hif
      | _ => rfl
    simp only [isTAppNoLam, Bool.and_eq_true]
    exact ⟨betaNormal_all_noLam henv hctx hneu hbf hif ⟨_, rfl⟩,
      plainInfer_betaNormal_tAppNoLam henv hctx hbf hif⟩
  | _, .lam _ _, _, hctx, hb, .lam hp hib => by
    simp only [isBetaNormal] at hb
    simp only [isTAppNoLam]
    exact plainInfer_betaNormal_tAppNoLam henv (plainCtx_cons hp hctx) hb hib
  | _, .typeLam _, _, hctx, hb, .typeLam hib => by
    simp only [isBetaNormal] at hb
    simp only [isTAppNoLam]
    exact plainInfer_betaNormal_tAppNoLam henv (plainCtx_tshift hctx) hb hib
  | _, .imp _ _, _, hctx, hb, .imp hip hiq => by
    simp only [isBetaNormal, Bool.and_eq_true] at hb
    simp only [isTAppNoLam, Bool.and_eq_true]
    exact ⟨plainInfer_betaNormal_tAppNoLam henv hctx hb.1 hip,
      plainInfer_betaNormal_tAppNoLam henv hctx hb.2 hiq⟩
  | _, .all _ _, _, hctx, hb, .all hp hib => by
    simp only [isBetaNormal] at hb
    simp only [isTAppNoLam]
    exact plainInfer_betaNormal_tAppNoLam henv (plainCtx_cons hp hctx) hb hib

theorem plainProp_betaNormal_tAppNoLam {env : TermEnv} (henv : WellTypedEnv env) :
    ∀ {ts : TpList} {m : Tm},
    PlainCtx ts → isBetaNormal m = true → TmPlainProp env ts m → isTAppNoLam m = true
  | _, .typeAll _, _, hb, .typeAll hp => by
    simp only [isBetaNormal] at hb
    simp only [isTAppNoLam]
    exact plainProp_betaNormal_tAppNoLam henv plainCtx_nil hb hp
  | _, _, hctx, hb, .ofInfer hi =>
    plainInfer_betaNormal_tAppNoLam henv hctx hb hi

theorem inferNamed_unique {e : TermEntry} {a b : Tp} (h1 : InferNamed e a) (h2 : InferNamed e b) :
    a = b := by
  cases h1 <;> cases h2 <;> rfl

/-! Erasure injectivity on well-typed beta-normal terms: two beta-normal terms of the same type
with equal erasures are syntactically identical (including all erased `Tm.lam` type annotations). -/
mutual
  theorem neutral_plainInfer_unique {env : TermEnv} :
      ∀ {ts : TpList} {x y : Tm} {tx ty : Tp},
      isNeutralTm x = true → isBetaNormal x = true → isBetaNormal y = true →
      erase x = erase y → TmPlainInfer env ts x tx → TmPlainInfer env ts y ty →
      tx = ty ∧ x = y
    | _, .db i, y, _, _, _, _, _, he, .db hn1, hiy => by
      cases y with
      | db j =>
        simp only [erase, PolymorphicBetaEtaConfluence.PolyTm.db.injEq] at he
        have hij : i = j := UNat.toNat_injective he
        subst hij
        cases hiy with
        | db hn2 =>
          rw [hn1] at hn2; simp only [Option.some.injEq] at hn2
          exact ⟨hn2, rfl⟩
      | _ => simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll] at he
    | _, .prim i, y, _, _, _, _, _, he, .prim hp1, hiy => by
      cases y with
      | prim j =>
        simp only [erase, ETm.prim, PolymorphicBetaEtaConfluence.PolyTm.atom.injEq,
          MgEAtom.prim.injEq] at he
        subst he
        cases hiy with
        | prim hp2 =>
          rw [hp1] at hp2; simp only [PrimEntry.some.injEq] at hp2
          exact ⟨hp2, rfl⟩
      | _ => simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll] at he
    | _, .named n, y, _, _, _, _, _, he, .named hg1 hi1, hiy => by
      cases y with
      | named m =>
        simp only [erase, ETm.named, PolymorphicBetaEtaConfluence.PolyTm.atom.injEq,
          MgEAtom.named.injEq] at he
        subst he
        cases hiy with
        | named hg2 hi2 =>
          rw [hg1] at hg2; subst hg2
          exact ⟨inferNamed_unique hi1 hi2, rfl⟩
      | _ => simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll] at he
    | _, .app f1 u1, y, _, _, _, hbx, hby, he, .app hif1 hiu1, hiy => by
      cases y with
      | app f2 u2 =>
        simp only [erase, PolymorphicBetaEtaConfluence.PolyTm.app.injEq] at he
        have ⟨hbf1, hbu1⟩ := isBetaNormal_app_left hbx
        have ⟨hbf2, hbu2⟩ := isBetaNormal_app_left hby
        cases hiy with
        | app hif2 hiu2 =>
          have hneu : isNeutralTm f1 = true := by
            cases f1 with
            | lam _ _ => simp [isBetaNormal] at hbx
            | typeLam _ => cases hif1
            | _ => rfl
          have ⟨htf, hf⟩ := neutral_plainInfer_unique hneu hbf1 hbf2 he.1 hif1 hif2
          simp only [Tp.arr.injEq] at htf
          obtain ⟨ha, hb⟩ := htf
          subst ha; subst hb; subst hf
          have hu := eq_of_erase_eq_of_plainInfer hbu1 hbu2 he.2 hiu1 hiu2
          subst hu
          exact ⟨rfl, rfl⟩
      | _ => simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll] at he
    | _, .typeApp f1 a1, y, _, _, _, hbx, hby, he, .typeApp _ hif1, hiy => by
      cases y with
      | typeApp f2 a2 =>
        simp only [erase, PolymorphicBetaEtaConfluence.PolyTm.typeApp.injEq] at he
        obtain ⟨hef, rfl⟩ := he
        have hbf1 := isBetaNormal_typeApp_left hbx
        have hbf2 := isBetaNormal_typeApp_left hby
        cases hiy with
        | typeApp _ hif2 =>
          have hneu : isNeutralTm f1 = true := by
            cases f1 with
            | typeLam _ => simp [isBetaNormal] at hbx
            | lam _ _ => cases hif1
            | _ => rfl
          have ⟨htf, hf⟩ := neutral_plainInfer_unique hneu hbf1 hbf2 hef hif1 hif2
          simp only [Tp.all.injEq] at htf
          subst htf; subst hf
          exact ⟨rfl, rfl⟩
      | _ => simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll] at he
    | _, .imp p1 q1, y, _, _, _, hbx, hby, he, .imp hip1 hiq1, hiy => by
      cases y with
      | imp p2 q2 =>
        simp only [erase, ETm.imp, PolymorphicBetaEtaConfluence.PolyTm.bin.injEq, true_and] at he
        simp only [isBetaNormal, Bool.and_eq_true] at hbx hby
        cases hiy with
        | imp hip2 hiq2 =>
          have hp := eq_of_erase_eq_of_plainInfer hbx.1 hby.1 he.1 hip1 hip2
          have hq := eq_of_erase_eq_of_plainInfer hbx.2 hby.2 he.2 hiq1 hiq2
          subst hp; subst hq; exact ⟨rfl, rfl⟩
      | _ => simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll] at he
    | _, .all a1 b1, y, _, _, _, hbx, hby, he, .all _ hib1, hiy => by
      cases y with
      | all a2 b2 =>
        simp only [erase, ETm.all, PolymorphicBetaEtaConfluence.PolyTm.bind.injEq, true_and] at he
        simp only [isBetaNormal] at hbx hby
        obtain ⟨rfl, heb⟩ := he
        cases hiy with
        | all _ hib2 =>
          have hb := eq_of_erase_eq_of_plainInfer hbx hby heb hib1 hib2
          subst hb; exact ⟨rfl, rfl⟩
      | _ => simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll] at he
    | _, .lam _ _, _, _, _, hneu, _, _, _, _, _ => by simp [isNeutralTm] at hneu
    | _, .typeLam _, _, _, _, hneu, _, _, _, _, _ => by simp [isNeutralTm] at hneu
    | _, .typeAll _, _, _, _, _, _, _, _, hix, _ => by cases hix
  termination_by _ x _ _ _ _ _ _ _ _ _ => (sizeOf x, 0)

  theorem eq_of_erase_eq_of_plainInfer {env : TermEnv} :
      ∀ {ts : TpList} {x y : Tm} {ty : Tp},
      isBetaNormal x = true → isBetaNormal y = true →
      erase x = erase y → TmPlainInfer env ts x ty → TmPlainInfer env ts y ty →
      x = y
    | _, .lam a1 b1, y, _, hbx, hby, he, .lam _ hib1, hiy => by
      cases y with
      | lam a2 b2 =>
        simp only [erase, PolymorphicBetaEtaConfluence.PolyTm.lam.injEq] at he
        simp only [isBetaNormal] at hbx hby
        cases hiy with
        | lam _ hib2 =>
          have hb := eq_of_erase_eq_of_plainInfer hbx hby he hib1 hib2
          subst hb; rfl
      | _ => simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll] at he
    | _, .typeLam b1, y, _, hbx, hby, he, .typeLam hib1, hiy => by
      cases y with
      | typeLam b2 =>
        simp only [erase, PolymorphicBetaEtaConfluence.PolyTm.typeLam.injEq] at he
        simp only [isBetaNormal] at hbx hby
        cases hiy with
        | typeLam hib2 =>
          have hb := eq_of_erase_eq_of_plainInfer hbx hby he hib1 hib2
          subst hb; rfl
      | _ => simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll] at he
    | _, .db _, _, _, hbx, hby, he, hix, hiy => (neutral_plainInfer_unique rfl hbx hby he hix hiy).2
    | _, .prim _, _, _, hbx, hby, he, hix, hiy => (neutral_plainInfer_unique rfl hbx hby he hix hiy).2
    | _, .named _, _, _, hbx, hby, he, hix, hiy => (neutral_plainInfer_unique rfl hbx hby he hix hiy).2
    | _, .app _ _, _, _, hbx, hby, he, hix, hiy => (neutral_plainInfer_unique rfl hbx hby he hix hiy).2
    | _, .typeApp _ _, _, _, hbx, hby, he, hix, hiy => (neutral_plainInfer_unique rfl hbx hby he hix hiy).2
    | _, .imp _ _, _, _, hbx, hby, he, hix, hiy => (neutral_plainInfer_unique rfl hbx hby he hix hiy).2
    | _, .all _ _, _, _, hbx, hby, he, hix, hiy => (neutral_plainInfer_unique rfl hbx hby he hix hiy).2
    | _, .typeAll _, _, _, _, _, _, hix, _ => by cases hix
  termination_by _ x _ _ _ _ _ _ _ => (sizeOf x, 1)
end

theorem eq_of_erase_eq_of_plainProp {env : TermEnv} :
    ∀ {ts : TpList} {x y : Tm},
    isBetaNormal x = true → isBetaNormal y = true →
    erase x = erase y → TmPlainProp env ts x → TmPlainProp env ts y → x = y
  | _, .typeAll b1, y, hbx, hby, he, .typeAll hp1, hpy => by
    cases y with
    | typeAll b2 =>
      simp only [erase, ETm.typeAll, PolymorphicBetaEtaConfluence.PolyTm.tbind.injEq, true_and] at he
      simp only [isBetaNormal] at hbx hby
      cases hpy with
      | typeAll hp2 =>
        have hb := eq_of_erase_eq_of_plainProp hbx hby he hp1 hp2
        subst hb; rfl
      | ofInfer hi => cases hi
    | _ => simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll] at he
  | _, _, _, hbx, hby, he, .ofInfer hix, .ofInfer hiy =>
    eq_of_erase_eq_of_plainInfer hbx hby he hix hiy
  | _, x, .typeAll _, _, _, he, .ofInfer hix, .typeAll _ => by
    cases x <;> simp [erase] at he
    cases hix

/-! ### Main conversion soundness theorems: `conv.lazy` refines `CONV-NORMAL-FORMS` -/

theorem convLazy_refines_convNormalForms_plain {env : TermEnv} (henv : WellTypedEnv env)
    {ts : TpList} (hctx : PlainCtx ts) {a b x y : Tm} {ty : Tp}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hia : TmPlainInfer env ts a ty) (hib : TmPlainInfer env ts b ty)
    (hconv : ConvLazy env.tt a b .t)
    (hnx : TmNormTT env.tt a x) (hny : TmNormTT env.tt b y) : x = y := by
  cases hnx with
  | mk hda hnfa =>
    cases hny with
    | mk hdb hnfb =>
      have hclosed := henv.closedProtDefs
      have heconv_d := convLazy_econv hclosed hconv rfl hpa hpb hda hdb
      have hpda := tmDeltaTT_bindClosed hclosed hda hpa
      have hpdb := tmDeltaTT_bindClosed hclosed hdb hpb
      obtain ⟨_, hbx, hex, hstarx⟩ := tmNf_props hnfa hpda
      obtain ⟨_, hby, hey, hstary⟩ := tmNf_props hnfb hpdb
      have hix := tmNf_preserves_plainInfer henv hnfa hpda (tmDeltaTT_preserves_plainInfer henv hda hia)
      have hiy := tmNf_preserves_plainInfer henv hnfb hpdb (tmDeltaTT_preserves_plainInfer henv hdb hib)
      have htx := plainInfer_betaNormal_tAppNoLam henv hctx hbx hix
      have hty := plainInfer_betaNormal_tAppNoLam henv hctx hby hiy
      have hnormx := isENormal_of_betaNormal_etaFree_tAppNoLam hbx hex htx
      have hnormy := isENormal_of_betaNormal_etaFree_tAppNoLam hby hey hty
      have heconv_xy : EConv (erase x) (erase y) :=
        .trans (.symm (eConv_of_star hstarx)) (.trans heconv_d (eConv_of_star hstary))
      have herase : erase x = erase y := eConv_normal_eq heconv_xy hnormx hnormy
      exact eq_of_erase_eq_of_plainInfer hbx hby herase hix hiy

/-- **Headline Theorem 1 (Typed Term Conversion Soundness):**
If `conv.lazy` accepts two protected well-typed terms `a` and `b` of the same type `ty`
under a well-typed theory `env` and plain term context `ts`, then their full beta-eta-delta
normal forms (`tm.norm.tt`, as used by `CONV-NORMAL-FORMS`) are syntactically identical. -/
theorem convLazy_refines_convNormalForms {env : TermEnv} (henv : WellTypedEnv env)
    {d : UNat} {ts : TpList} (hctx : PlainCtx ts) {a b x y : Tm} {ty : Tp}
    (hpa : tmProt a = true) (hpb : tmProt b = true)
    (hia : TmInferEnv env d ts a ty) (hib : TmInferEnv env d ts b ty)
    (hconv : ConvLazy env.tt a b .t)
    (hnx : TmNormTT env.tt a x) (hny : TmNormTT env.tt b y) : x = y :=
  convLazy_refines_convNormalForms_plain henv hctx
    (tmBindClosed_of_prot hpa) (tmBindClosed_of_prot hpb)
    (tmPlainInfer_of_inferEnv hia) (tmPlainInfer_of_inferEnv hib)
    hconv hnx hny

theorem convLazy_refines_convNormalForms_plainProp {env : TermEnv} (henv : WellTypedEnv env)
    {ts : TpList} (hctx : PlainCtx ts) {a b x y : Tm}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hia : TmPlainProp env ts a) (hib : TmPlainProp env ts b)
    (hconv : ConvLazy env.tt a b .t)
    (hnx : TmNormTT env.tt a x) (hny : TmNormTT env.tt b y) : x = y := by
  cases hnx with
  | mk hda hnfa =>
    cases hny with
    | mk hdb hnfb =>
      have hclosed := henv.closedProtDefs
      have heconv_d := convLazy_econv hclosed hconv rfl hpa hpb hda hdb
      have hpda := tmDeltaTT_bindClosed hclosed hda hpa
      have hpdb := tmDeltaTT_bindClosed hclosed hdb hpb
      obtain ⟨_, hbx, hex, hstarx⟩ := tmNf_props hnfa hpda
      obtain ⟨_, hby, hey, hstary⟩ := tmNf_props hnfb hpdb
      have hix := tmNf_preserves_plainProp henv hnfa hpda (tmDeltaTT_preserves_plainProp henv hda hia)
      have hiy := tmNf_preserves_plainProp henv hnfb hpdb (tmDeltaTT_preserves_plainProp henv hdb hib)
      have htx := plainProp_betaNormal_tAppNoLam henv hctx hbx hix
      have hty := plainProp_betaNormal_tAppNoLam henv hctx hby hiy
      have hnormx := isENormal_of_betaNormal_etaFree_tAppNoLam hbx hex htx
      have hnormy := isENormal_of_betaNormal_etaFree_tAppNoLam hby hey hty
      have heconv_xy : EConv (erase x) (erase y) :=
        .trans (.symm (eConv_of_star hstarx)) (.trans heconv_d (eConv_of_star hstary))
      have herase : erase x = erase y := eConv_normal_eq heconv_xy hnormx hnormy
      exact eq_of_erase_eq_of_plainProp hbx hby herase hix hiy

/-- **Headline Theorem 2 (Proposition Conversion Soundness):**
If `conv.lazy` accepts two protected propositions `a` and `b` (`tm.isprop.env`, including
outer `Tm.typeAll` prefixes), then their full beta-eta-delta normal forms are identical. -/
theorem convLazy_refines_convNormalForms_prop {env : TermEnv} (henv : WellTypedEnv env)
    {d : UNat} {ts : TpList} (hctx : PlainCtx ts) {a b x y : Tm}
    (hpa : tmProt a = true) (hpb : tmProt b = true)
    (hia : TmIsPropEnv env d ts a) (hib : TmIsPropEnv env d ts b)
    (hconv : ConvLazy env.tt a b .t)
    (hnx : TmNormTT env.tt a x) (hny : TmNormTT env.tt b y) : x = y :=
  convLazy_refines_convNormalForms_plainProp henv hctx
    (tmBindClosed_of_prot hpa) (tmBindClosed_of_prot hpb)
    (tmPlainProp_of_isPropEnv hia) (tmPlainProp_of_isPropEnv hib)
    hconv hnx hny

/-! ## Section 6B: Proof-level soundness (`pf.lazy` refines `pf.ref`, `thm.check.lazy` refines `thm.check`) -/

/-! ### Generalized proposition closure (`TmGenProp`) matching all propositions derivable by `pf.ref`/`pf.lazy` -/

/-- Propositions derivable by `pf.ref` and `pf.lazy` include base propositions (`TmPlainInfer ... .prop`),
closed by `Tm.typeAll`, `Tm.imp`, and `Tm.all` (since `KNOWN` can introduce a polymorphic theorem inside
a non-empty term context before `TERM-LAM` or `PROOF-LAM`). -/
inductive TmGenProp (env : TermEnv) : TpList → Tm → Prop
  | ofInfer {ts : TpList} {m : Tm} : TmPlainInfer env ts m .prop → TmGenProp env ts m
  | typeAll {ts : TpList} {m : Tm} : TmGenProp env .nil m → TmGenProp env ts (.typeAll m)
  | imp {ts : TpList} {p q : Tm} :
      TmGenProp env ts p → TmGenProp env ts q → TmGenProp env ts (.imp p q)
  | all {ts : TpList} {a : Tp} {b : Tm} :
      tpPlainShape a = true → TmGenProp env (.cons a ts) b → TmGenProp env ts (.all a b)

theorem tmGenProp_of_plainProp {env : TermEnv} {ts : TpList} {m : Tm}
    (h : TmPlainProp env ts m) : TmGenProp env ts m := by
  induction h with
  | typeAll _ ih => exact .typeAll ih
  | ofInfer hi => exact .ofInfer hi

theorem tmGenProp_of_isPropEnv {env : TermEnv} {d : UNat} {ts : TpList} {m : Tm}
    (h : TmIsPropEnv env d ts m) : TmGenProp env ts m :=
  tmGenProp_of_plainProp (tmPlainProp_of_isPropEnv h)

theorem tmGenProp_inv_imp {env : TermEnv} {ts : TpList} {p q : Tm}
    (h : TmGenProp env ts (.imp p q)) : TmGenProp env ts p ∧ TmGenProp env ts q := by
  cases h with
  | ofInfer hi =>
    cases hi with
    | imp hp hq => exact ⟨.ofInfer hp, .ofInfer hq⟩
  | imp hp hq => exact ⟨hp, hq⟩

theorem tmGenProp_inv_all {env : TermEnv} {ts : TpList} {a : Tp} {b : Tm}
    (h : TmGenProp env ts (.all a b)) : tpPlainShape a = true ∧ TmGenProp env (.cons a ts) b := by
  cases h with
  | ofInfer hi =>
    cases hi with
    | all ha hb => exact ⟨ha, .ofInfer hb⟩
  | all ha hb => exact ⟨ha, hb⟩

theorem tmGenProp_inv_typeAll {env : TermEnv} {ts : TpList} {b : Tm}
    (h : TmGenProp env ts (.typeAll b)) : TmGenProp env .nil b := by
  cases h with
  | ofInfer hi => cases hi
  | typeAll hb => exact hb

theorem tmPlainInfer_fv_le {env : TermEnv} {ts : TpList} {m : Tm} {ty : Tp}
    (h : TmPlainInfer env ts m ty) : tmFv m ≤ tpsLenFn ts := by
  induction h with
  | db hn =>
    have hlt : ∀ {l : TpList} {i : Nat} {a : Tp}, tpsNthFn l i = some a → i < tpsLenFn l := by
      intro l i a h0; induction l generalizing i with
      | nil => cases h0
      | cons _ rest ihr =>
        cases i with
        | zero => simp [tpsLenFn]
        | succ j => simp only [tpsLenFn]; have := ihr h0; omega
    have := hlt hn; simp only [tmFv]; omega
  | prim _ | named _ _ => exact Nat.zero_le _
  | app _ _ ihf ihx => simp only [tmFv]; omega
  | typeApp _ _ ih => exact ih
  | lam _ _ ih => simp only [tmFv, tpsLenFn] at ih ⊢; omega
  | typeLam _ ih => simp only [tpsShift1Fn, tpsLen_tshift] at ih; exact ih
  | imp _ _ ihp ihq => simp only [tmFv]; omega
  | all _ _ ih => simp only [tmFv, tpsLenFn] at ih ⊢; omega

theorem tmGenProp_fv_le {env : TermEnv} {ts : TpList} {m : Tm}
    (h : TmGenProp env ts m) : tmFv m ≤ tpsLenFn ts := by
  induction h with
  | ofInfer hi => exact tmPlainInfer_fv_le hi
  | typeAll _ ih => simp only [tpsLenFn] at ih; simp only [tmFv]; omega
  | imp _ _ ihp ihq => simp only [tmFv]; omega
  | all _ _ ih => simp only [tmFv, tpsLenFn] at ih ⊢; omega

theorem tmGenProp_append {env : TermEnv} {ts1 ts2 : TpList} {m : Tm}
    (h : TmGenProp env ts1 m) : TmGenProp env (tpsAppendFn ts1 ts2) m := by
  induction h with
  | ofInfer hi => exact .ofInfer (tmPlainInfer_append hi)
  | typeAll hb _ => exact .typeAll hb
  | imp _ _ ihp ihq => exact .imp ihp ihq
  | all ha _ ih => exact .all ha ih

theorem tmGenProp_shift_pre {env : TermEnv} {pre mid rest : TpList} {m : Tm}
    (h : TmGenProp env (tpsAppendFn pre rest) m) :
    TmGenProp env (tpsAppendFn pre (tpsAppendFn mid rest))
      (tmShift (tpsLenFn pre) (tpsLenFn mid) m) := by
  generalize hts : tpsAppendFn pre rest = ts at h
  induction h generalizing pre mid rest with
  | ofInfer hi => subst hts; exact .ofInfer (tmPlainInfer_shift_pre hi)
  | @typeAll _ b hb _ =>
    subst hts
    have hfv := tmGenProp_fv_le hb; simp only [tpsLenFn] at hfv
    have hnoop : tmShift (tpsLenFn pre) (tpsLenFn mid) b = b := tmShift_fv_noop (by omega)
    simp only [tmShift, hnoop]
    exact .typeAll hb
  | imp _ _ ihp ihq => exact .imp (ihp hts) (ihq hts)
  | @all ts a b ha _ ih =>
    subst hts
    have h' := ih (pre := .cons a pre) (mid := mid) (rest := rest) rfl
    simpa [tmShift, tpsLenFn] using TmGenProp.all ha h'

theorem tmGenProp_shift1_zero {env : TermEnv} {a : Tp} {ts : TpList} {m : Tm}
    (h : TmGenProp env ts m) : TmGenProp env (.cons a ts) (tmShift 0 1 m) :=
  tmGenProp_shift_pre (pre := .nil) (mid := .cons a .nil) (rest := ts) h

theorem tmGenProp_inst_pre {env : TermEnv} {pre rest : TpList} {u : Tp} {n m : Tm}
    (hn : TmPlainInfer env rest n u) (hbc : tmBindClosed m = true)
    (hm : TmGenProp env (tpsAppendFn pre (.cons u rest)) m) :
    TmGenProp env (tpsAppendFn pre rest) (tmInst (tpsLenFn pre) n m) := by
  generalize hts : tpsAppendFn pre (.cons u rest) = ts at hm
  induction hm generalizing pre rest with
  | ofInfer hi => subst hts; exact .ofInfer (tmPlainInfer_inst_pre hn hbc hi)
  | @typeAll _ b hb _ =>
    subst hts
    have hfv := tmGenProp_fv_le hb; simp only [tpsLenFn] at hfv
    have hnoop : tmInst (tpsLenFn pre) n b = b := tmInst_fv_noop (by omega)
    simp only [tmInst, hnoop]
    exact .typeAll hb
  | imp _ _ ihp ihq =>
    simp only [tmBindClosed, Bool.and_eq_true] at hbc
    exact .imp (ihp hn hbc.1 hts) (ihq hn hbc.2 hts)
  | @all ts a b ha _ ih =>
    subst hts
    have h' := ih (pre := .cons a pre) (rest := rest) hn hbc rfl
    simpa [tmInst, tpsLenFn] using TmGenProp.all ha h'

theorem tmGenProp_inst0 {env : TermEnv} {ts : TpList} {u : Tp} {n m : Tm}
    (hn : TmPlainInfer env ts n u) (hbc : tmBindClosed m = true)
    (hm : TmGenProp env (.cons u ts) m) :
    TmGenProp env ts (tmInst 0 n m) :=
  tmGenProp_inst_pre (pre := .nil) (rest := ts) hn hbc hm

theorem tmGenProp_tinst {env : TermEnv} (henv : WellTypedEnv env)
    {d : Nat} {t : Tp} (ht : tpPlainShape t = true) {ts : TpList} {m : Tm}
    (h : TmGenProp env ts m) :
    TmGenProp env (tpsTInstFn d t ts) (tmTInst d t m) := by
  induction h generalizing d with
  | ofInfer hi => exact .ofInfer (tmPlainInfer_tinst henv ht hi)
  | typeAll _ ih => exact .typeAll (ih (d := d + 1))
  | imp _ _ ihp ihq => exact .imp ihp ihq
  | all ha _ ih => exact .all (tpPlainShape_inst ht ha) ih

theorem tmDeltaTT_preserves_genProp {env : TermEnv} (henv : WellTypedEnv env) :
    ∀ {ts : TpList} {m d : Tm},
    TmDeltaTT env.tt m d → TmGenProp env ts m → TmGenProp env ts d
  | _, _, _, hd, .ofInfer hi => .ofInfer (tmDeltaTT_preserves_plainInfer henv hd hi)
  | _, _, _, .typeAll hb, .typeAll hp => .typeAll (tmDeltaTT_preserves_genProp henv hb hp)
  | _, _, _, .imp hp hq, .imp hgp hgq =>
    .imp (tmDeltaTT_preserves_genProp henv hp hgp) (tmDeltaTT_preserves_genProp henv hq hgq)
  | _, _, _, .all hb, .all ha hgb => .all ha (tmDeltaTT_preserves_genProp henv hb hgb)

theorem tmNf_preserves_genProp {env : TermEnv} (henv : WellTypedEnv env) :
    ∀ {ts : TpList} {m r : Tm},
    TmNf m r → tmBindClosed m = true → TmGenProp env ts m → TmGenProp env ts r
  | _, _, _, hnf, hbc, .ofInfer hi => .ofInfer (tmNf_preserves_plainInfer henv hnf hbc hi)
  | _, _, _, .typeAll hb, hbc, .typeAll hp => by
    simp only [tmBindClosed, Bool.and_eq_true] at hbc
    exact .typeAll (tmNf_preserves_genProp henv hb hbc.2 hp)
  | _, _, _, .imp hp hq, hbc, .imp hgp hgq => by
    simp only [tmBindClosed, Bool.and_eq_true] at hbc
    exact .imp (tmNf_preserves_genProp henv hp hbc.1 hgp) (tmNf_preserves_genProp henv hq hbc.2 hgq)
  | _, _, _, .all hb, hbc, .all ha hgb => .all ha (tmNf_preserves_genProp henv hb hbc hgb)

theorem genProp_betaNormal_tAppNoLam {env : TermEnv} (henv : WellTypedEnv env) :
    ∀ {ts : TpList} {m : Tm},
    PlainCtx ts → isBetaNormal m = true → TmGenProp env ts m → isTAppNoLam m = true
  | _, _, hctx, hb, .ofInfer hi => plainInfer_betaNormal_tAppNoLam henv hctx hb hi
  | _, .typeAll _, _, hb, .typeAll hp => by
    simp only [isBetaNormal] at hb; simp only [isTAppNoLam]
    exact genProp_betaNormal_tAppNoLam henv plainCtx_nil hb hp
  | _, .imp _ _, hctx, hb, .imp hp hq => by
    simp only [isBetaNormal, Bool.and_eq_true] at hb
    simp only [isTAppNoLam, Bool.and_eq_true]
    exact ⟨genProp_betaNormal_tAppNoLam henv hctx hb.1 hp,
      genProp_betaNormal_tAppNoLam henv hctx hb.2 hq⟩
  | _, .all _ _, hctx, hb, .all ha hp => by
    simp only [isBetaNormal] at hb; simp only [isTAppNoLam]
    exact genProp_betaNormal_tAppNoLam henv (plainCtx_cons ha hctx) hb hp

theorem eq_of_erase_eq_of_genProp {env : TermEnv} :
    ∀ {ts : TpList} {x y : Tm},
    isBetaNormal x = true → isBetaNormal y = true →
    erase x = erase y → TmGenProp env ts x → TmGenProp env ts y → x = y
  | _, .typeAll b1, y, hbx, hby, he, hgx, hgy => by
    cases y with
    | typeAll b2 =>
      simp only [erase, ETm.typeAll, PolymorphicBetaEtaConfluence.PolyTm.tbind.injEq, true_and] at he
      simp only [isBetaNormal] at hbx hby
      have hb := eq_of_erase_eq_of_genProp hbx hby he (tmGenProp_inv_typeAll hgx) (tmGenProp_inv_typeAll hgy)
      subst hb; rfl
    | _ => simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll] at he
  | _, .imp p1 q1, y, hbx, hby, he, hgx, hgy => by
    cases y with
    | imp p2 q2 =>
      simp only [erase, ETm.imp, PolymorphicBetaEtaConfluence.PolyTm.bin.injEq, true_and] at he
      simp only [isBetaNormal, Bool.and_eq_true] at hbx hby
      have ⟨hp1, hq1⟩ := tmGenProp_inv_imp hgx
      have ⟨hp2, hq2⟩ := tmGenProp_inv_imp hgy
      have hp := eq_of_erase_eq_of_genProp hbx.1 hby.1 he.1 hp1 hp2
      have hq := eq_of_erase_eq_of_genProp hbx.2 hby.2 he.2 hq1 hq2
      subst hp; subst hq; rfl
    | _ => simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll] at he
  | _, .all a1 b1, y, hbx, hby, he, hgx, hgy => by
    cases y with
    | all a2 b2 =>
      simp only [erase, ETm.all, PolymorphicBetaEtaConfluence.PolyTm.bind.injEq, true_and] at he
      simp only [isBetaNormal] at hbx hby
      obtain ⟨rfl, heb⟩ := he
      have ⟨_, hb1⟩ := tmGenProp_inv_all hgx
      have ⟨_, hb2⟩ := tmGenProp_inv_all hgy
      have hb := eq_of_erase_eq_of_genProp hbx hby heb hb1 hb2
      subst hb; rfl
    | _ => simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll] at he
  | _, .db i, y, hbx, hby, he, .ofInfer hix, hgy => by
    cases y with
    | db j =>
      simp only [erase, PolymorphicBetaEtaConfluence.PolyTm.db.injEq] at he
      have hij : i = j := UNat.toNat_injective he
      subst hij; rfl
    | _ => simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll] at he
  | _, .prim i, y, hbx, hby, he, .ofInfer hix, hgy => by
    cases y with
    | prim j =>
      simp only [erase, ETm.prim, PolymorphicBetaEtaConfluence.PolyTm.atom.injEq,
        MgEAtom.prim.injEq] at he
      subst he; rfl
    | _ => simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll] at he
  | _, .named n, y, hbx, hby, he, .ofInfer hix, hgy => by
    cases y with
    | named m =>
      simp only [erase, ETm.named, PolymorphicBetaEtaConfluence.PolyTm.atom.injEq,
        MgEAtom.named.injEq] at he
      subst he; rfl
    | _ => simp [erase, ETm.named, ETm.prim, ETm.imp, ETm.all, ETm.typeAll] at he
  | _, .app f1 x1, y, hbx, hby, he, .ofInfer hix, hgy => by
    cases y <;> simp only [erase] at he <;> try cases he
    cases hgy with | ofInfer hiy => exact eq_of_erase_eq_of_plainInfer hbx hby he hix hiy
  | _, .typeApp f1 a1, y, hbx, hby, he, .ofInfer hix, hgy => by
    cases y <;> simp only [erase] at he <;> try cases he
    cases hgy with | ofInfer hiy => exact eq_of_erase_eq_of_plainInfer hbx hby he hix hiy
  | _, .lam a1 b1, y, hbx, hby, he, .ofInfer hix, hgy => by
    cases y <;> simp only [erase] at he <;> try cases he
    cases hgy with | ofInfer hiy => exact eq_of_erase_eq_of_plainInfer hbx hby he hix hiy
  | _, .typeLam b1, y, hbx, hby, he, .ofInfer hix, hgy => by
    cases y <;> simp only [erase] at he <;> try cases he
    cases hgy with | ofInfer hiy => exact eq_of_erase_eq_of_plainInfer hbx hby he hix hiy

theorem convLazy_refines_convNormalForms_genProp {env : TermEnv} (henv : WellTypedEnv env)
    {ts : TpList} (hctx : PlainCtx ts) {a b x y : Tm}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hia : TmGenProp env ts a) (hib : TmGenProp env ts b)
    (hconv : ConvLazy env.tt a b .t)
    (hnx : TmNormTT env.tt a x) (hny : TmNormTT env.tt b y) : x = y := by
  cases hnx with
  | mk hda hnfa =>
    cases hny with
    | mk hdb hnfb =>
      have hclosed := henv.closedProtDefs
      have heconv_d := convLazy_econv hclosed hconv rfl hpa hpb hda hdb
      have hpda := tmDeltaTT_bindClosed hclosed hda hpa
      have hpdb := tmDeltaTT_bindClosed hclosed hdb hpb
      obtain ⟨_, hbx, hex, hstarx⟩ := tmNf_props hnfa hpda
      obtain ⟨_, hby, hey, hstary⟩ := tmNf_props hnfb hpdb
      have hix := tmNf_preserves_genProp henv hnfa hpda (tmDeltaTT_preserves_genProp henv hda hia)
      have hiy := tmNf_preserves_genProp henv hnfb hpdb (tmDeltaTT_preserves_genProp henv hdb hib)
      have htx := genProp_betaNormal_tAppNoLam henv hctx hbx hix
      have hty := genProp_betaNormal_tAppNoLam henv hctx hby hiy
      have hnormx := isENormal_of_betaNormal_etaFree_tAppNoLam hbx hex htx
      have hnormy := isENormal_of_betaNormal_etaFree_tAppNoLam hby hey hty
      have heconv_xy : EConv (erase x) (erase y) :=
        .trans (.symm (eConv_of_star hstarx)) (.trans heconv_d (eConv_of_star hstary))
      have herase : erase x = erase y := eConv_normal_eq heconv_xy hnormx hnormy
      exact eq_of_erase_eq_of_genProp hbx hby herase hix hiy

/-! ### `tmDefsFree`: terms with no unfoldable `defn` entries in `tt` -/

def tmDefsFree (tt : TermTrie) : Tm → Bool
  | .db _ => true
  | .prim _ => true
  | .named n => match ttGetFn tt n with | .defn _ _ => false | _ => true
  | .app f x => tmDefsFree tt f && tmDefsFree tt x
  | .lam _ b => tmDefsFree tt b
  | .imp p q => tmDefsFree tt p && tmDefsFree tt q
  | .all _ b => tmDefsFree tt b
  | .typeApp f _ => tmDefsFree tt f
  | .typeLam b => tmDefsFree tt b
  | .typeAll b => tmDefsFree tt b

theorem tmDefsFree_shift (tt : TermTrie) (c k : Nat) (m : Tm) :
    tmDefsFree tt (tmShift c k m) = tmDefsFree tt m := by
  induction m generalizing c with
  | db _ => simp only [tmShift]; split <;> rfl
  | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmShift, tmDefsFree, ihf, ihx]
  | lam _ b ih => exact ih (c + 1)
  | imp p q ihp ihq => simp [tmShift, tmDefsFree, ihp, ihq]
  | all _ b ih => exact ih (c + 1)
  | typeApp f _ ih => exact ih c
  | typeLam b ih | typeAll b ih => exact ih c

theorem tmDefsFree_inst {tt : TermTrie} {d : Nat} {n m : Tm}
    (hn : tmDefsFree tt n = true) (hm : tmDefsFree tt m = true) :
    tmDefsFree tt (tmInst d n m) = true := by
  induction m generalizing d with
  | db _ =>
    simp only [tmInst]; split
    · rfl
    · split
      · rw [tmDefsFree_shift]; exact hn
      · rfl
  | named _ | prim _ => exact hm
  | app f x ihf ihx =>
    simp only [tmInst, tmDefsFree, Bool.and_eq_true] at hm ⊢
    exact ⟨ihf hm.1, ihx hm.2⟩
  | lam _ b ih => exact ih hm
  | imp p q ihp ihq =>
    simp only [tmInst, tmDefsFree, Bool.and_eq_true] at hm ⊢
    exact ⟨ihp hm.1, ihq hm.2⟩
  | all _ b ih => exact ih hm
  | typeApp f _ ih => exact ih hm
  | typeLam b ih | typeAll b ih => exact ih hm

theorem tmDefsFree_tshift (tt : TermTrie) (c k : Nat) (m : Tm) :
    tmDefsFree tt (tmTShift c k m) = tmDefsFree tt m := by
  induction m generalizing c with
  | db _ | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmTShift, tmDefsFree, ihf, ihx]
  | lam _ b ih | all _ b ih | typeApp b _ ih => exact ih c
  | imp p q ihp ihq => simp [tmTShift, tmDefsFree, ihp, ihq]
  | typeLam b ih | typeAll b ih => exact ih (c + 1)

theorem tmDefsFree_tinst (tt : TermTrie) (d : Nat) (t : Tp) (m : Tm) :
    tmDefsFree tt (tmTInst d t m) = tmDefsFree tt m := by
  induction m generalizing d with
  | db _ | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmTInst, tmDefsFree, ihf, ihx]
  | lam _ b ih | all _ b ih | typeApp b _ ih => exact ih d
  | imp p q ihp ihq => simp [tmTInst, tmDefsFree, ihp, ihq]
  | typeLam b ih | typeAll b ih => exact ih (d + 1)

theorem tmDefsFree_of_tmDown {tt : TermTrie} {c : UNat} {m r : Tm}
    (hd : TmDown c m r) (hm : tmDefsFree tt m = true) : tmDefsFree tt r = true := by
  have hs := tmDown_sound hd
  rw [← hs, tmDefsFree_shift] at hm
  exact hm

theorem tmDefsFree_of_tmTDown {tt : TermTrie} {c : UNat} {m r : Tm}
    (hd : TmTDown c m r) (hm : tmDefsFree tt m = true) : tmDefsFree tt r = true := by
  have hs := tmTDown_sound hd
  rw [← hs, tmDefsFree_tshift] at hm
  exact hm

mutual
  theorem tmDeltaTT_defsFree {tt : TermTrie} : ∀ {m d : Tm},
      TmDeltaTT tt m d → tmDefsFree tt d = true
    | _, _, .db => rfl
    | _, _, .named hg hd => deltaTTNamed_defsFree (ttGet_iff.mp hg) hd
    | _, _, .prim => rfl
    | _, _, .app hf hx => by
      simp only [tmDefsFree, Bool.and_eq_true]
      exact ⟨tmDeltaTT_defsFree hf, tmDeltaTT_defsFree hx⟩
    | _, _, .lam hb => by simp only [tmDefsFree]; exact tmDeltaTT_defsFree hb
    | _, _, .imp hp hq => by
      simp only [tmDefsFree, Bool.and_eq_true]
      exact ⟨tmDeltaTT_defsFree hp, tmDeltaTT_defsFree hq⟩
    | _, _, .all hb => by simp only [tmDefsFree]; exact tmDeltaTT_defsFree hb
    | _, _, .typeApp hf => by simp only [tmDefsFree]; exact tmDeltaTT_defsFree hf
    | _, _, .typeLam hb => by simp only [tmDefsFree]; exact tmDeltaTT_defsFree hb
    | _, _, .typeAll hb => by simp only [tmDefsFree]; exact tmDeltaTT_defsFree hb

  theorem deltaTTNamed_defsFree {tt : TermTrie} : ∀ {n : Name} {e : TermEntry} {d : Tm},
      e = ttGetFn tt n → DeltaTTNamed tt n e d → tmDefsFree tt d = true
    | _, _, _, _, .unfold hb => tmDeltaTT_defsFree hb
    | n, .param _, _, he, .param => by simp only [tmDefsFree, ← he]
    | n, .absent, _, he, .absent => by simp only [tmDefsFree, ← he]
end

theorem tmDeltaTT_of_defsFree {tt : TermTrie} : ∀ {m : Tm},
    tmDefsFree tt m = true → TmDeltaTT tt m m
  | .db _, _ => .db
  | .prim _, _ => .prim
  | .named n, h => by
    simp only [tmDefsFree] at h
    cases hg : ttGetFn tt n with
    | absent => exact .named (ttGet_iff.mpr hg.symm) .absent
    | param a => exact .named (ttGet_iff.mpr hg.symm) .param
    | defn a b => rw [hg] at h; cases h
  | .app _ _, h => by
    simp only [tmDefsFree, Bool.and_eq_true] at h
    exact .app (tmDeltaTT_of_defsFree h.1) (tmDeltaTT_of_defsFree h.2)
  | .lam _ _, h => .lam (tmDeltaTT_of_defsFree h)
  | .imp _ _, h => by
    simp only [tmDefsFree, Bool.and_eq_true] at h
    exact .imp (tmDeltaTT_of_defsFree h.1) (tmDeltaTT_of_defsFree h.2)
  | .all _ _, h => .all (tmDeltaTT_of_defsFree h)
  | .typeApp _ _, h => .typeApp (tmDeltaTT_of_defsFree h)
  | .typeLam _, h => .typeLam (tmDeltaTT_of_defsFree h)
  | .typeAll _, h => .typeAll (tmDeltaTT_of_defsFree h)

mutual
  theorem tmNf_defsFree {tt : TermTrie} : ∀ {m r : Tm},
      TmNf m r → tmDefsFree tt m = true → tmDefsFree tt r = true
    | _, _, .db, _ => rfl
    | _, _, .named, hm => hm
    | _, _, .prim, _ => rfl
    | _, _, .app hf hx happ, hm => by
      simp only [tmDefsFree, Bool.and_eq_true] at hm
      exact nfApp_defsFree happ (tmNf_defsFree hf hm.1) (tmNf_defsFree hx hm.2)
    | _, _, .lam hb hlam, hm => nfLam_defsFree hlam (tmNf_defsFree hb hm)
    | _, _, .imp hp hq, hm => by
      simp only [tmDefsFree, Bool.and_eq_true] at hm ⊢
      exact ⟨tmNf_defsFree hp hm.1, tmNf_defsFree hq hm.2⟩
    | _, _, .all hb, hm => by simp only [tmDefsFree] at hm ⊢; exact tmNf_defsFree hb hm
    | _, _, .typeApp hf htapp, hm => nfTApp_defsFree htapp (tmNf_defsFree hf hm)
    | _, _, .typeLam hb htlam, hm => nfTLam_defsFree htlam (tmNf_defsFree hb hm)
    | _, _, .typeAll hb, hm => by simp only [tmDefsFree] at hm ⊢; exact tmNf_defsFree hb hm

  theorem nfApp_defsFree {tt : TermTrie} : ∀ {f x r : Tm},
      NfApp f x r → tmDefsFree tt f = true → tmDefsFree tt x = true → tmDefsFree tt r = true
    | _, _, _, .beta hinst hnf, hf, hx =>
      tmNf_defsFree hnf ((tmInst_iff.mp hinst) ▸ tmDefsFree_inst hx hf)
    | _, _, _, .db, hf, hx | _, _, _, .named, hf, hx | _, _, _, .prim, hf, hx
    | _, _, _, .app, hf, hx | _, _, _, .imp, hf, hx | _, _, _, .all, hf, hx
    | _, _, _, .typeApp, hf, hx | _, _, _, .typeLam, hf, hx | _, _, _, .typeAll, hf, hx => by
      change tmDefsFree tt _ && tmDefsFree tt _ = true
      rw [Bool.and_eq_true]; exact ⟨hf, hx⟩

  theorem nfLam_defsFree {tt : TermTrie} : ∀ {a : Tp} {m r : Tm},
      NfLam a m r → tmDefsFree tt m = true → tmDefsFree tt r = true
    | _, _, _, .app heta, hm => nfEta_defsFree heta hm
    | _, _, _, .db, hm | _, _, _, .named, hm | _, _, _, .prim, hm
    | _, _, _, .lam, hm | _, _, _, .imp, hm | _, _, _, .all, hm
    | _, _, _, .typeApp, hm | _, _, _, .typeLam, hm | _, _, _, .typeAll, hm => hm

  theorem nfEta_defsFree {tt : TermTrie} : ∀ {a : Tp} {f x r : Tm},
      NfEta a f x r → tmDefsFree tt (.app f x) = true → tmDefsFree tt r = true
    | _, _, _, _, .eta _ hdown, hm => by
      simp only [tmDefsFree, Bool.and_eq_true] at hm
      exact tmDefsFree_of_tmDown hdown hm.1
    | _, _, _, _, .etaFree _, hm | _, _, _, _, .noDb, hm | _, _, _, _, .noNamed, hm
    | _, _, _, _, .noPrim, hm | _, _, _, _, .noApp, hm | _, _, _, _, .noLam, hm
    | _, _, _, _, .noImp, hm | _, _, _, _, .noAll, hm | _, _, _, _, .noTApp, hm
    | _, _, _, _, .noTLam, hm | _, _, _, _, .noTAll, hm => hm

  theorem nfTApp_defsFree {tt : TermTrie} : ∀ {f : Tm} {a : Tp} {r : Tm},
      NfTApp f a r → tmDefsFree tt f = true → tmDefsFree tt r = true
    | _, _, _, .tbeta htinst hnf, hf =>
      tmNf_defsFree hnf (by rw [tmTInst_iff.mp htinst, tmDefsFree_tinst]; exact hf)
    | _, _, _, .db, hf | _, _, _, .named, hf | _, _, _, .prim, hf
    | _, _, _, .app, hf | _, _, _, .lam, hf | _, _, _, .imp, hf
    | _, _, _, .all, hf | _, _, _, .typeApp, hf | _, _, _, .typeAll, hf => hf

  theorem nfTLam_defsFree {tt : TermTrie} : ∀ {m r : Tm},
      NfTLam m r → tmDefsFree tt m = true → tmDefsFree tt r = true
    | _, _, .typeApp hteta, hm => nfTEta_defsFree hteta hm
    | _, _, .db, hm | _, _, .named, hm | _, _, .prim, hm | _, _, .app, hm
    | _, _, .lam, hm | _, _, .imp, hm | _, _, .all, hm | _, _, .typeLam, hm
    | _, _, .typeAll, hm => hm

  theorem nfTEta_defsFree {tt : TermTrie} : ∀ {f : Tm} {a : Tp} {r : Tm},
      NfTEta f a r → tmDefsFree tt (.typeApp f a) = true → tmDefsFree tt r = true
    | _, _, _, .teta _ htdown, hm => tmDefsFree_of_tmTDown htdown hm
    | _, _, _, .tetaFree _, hm | _, _, _, .noVar, hm | _, _, _, .noProp, hm
    | _, _, _, .noBase, hm | _, _, _, .noArr, hm | _, _, _, .noAll, hm => hm
end

theorem tmNormTT_defsFree {tt : TermTrie} {m r : Tm} (h : TmNormTT tt m r) :
    tmDefsFree tt r = true := by
  cases h with | mk hd hnf => exact tmNf_defsFree hnf (tmDeltaTT_defsFree hd)

/-! ### Subject reduction for `whnf.peel` and `whnf.head` -/

theorem tmPlainInfer_spRebuild_replace {env : TermEnv} {ts : TpList} {sp : Spine}
    {h1 h2 : Tm} {ty : Tp}
    (hrep : ∀ ty0, TmPlainInfer env ts h1 ty0 → TmPlainInfer env ts h2 ty0)
    (h : TmPlainInfer env ts (spRebuildFn h1 sp) ty) :
    TmPlainInfer env ts (spRebuildFn h2 sp) ty := by
  induction sp generalizing h1 h2 with
  | nil => exact hrep ty h
  | cons arg rest ih =>
    cases arg with
    | tm x =>
      exact ih (h1 := .app h1 x) (h2 := .app h2 x)
        (fun ty0 happ => by cases happ with | app hf hx => exact .app (hrep _ hf) hx) h
    | tp a =>
      exact ih (h1 := .typeApp h1 a) (h2 := .typeApp h2 a)
        (fun ty0 htapp => by cases htapp with | typeApp hp hf => exact .typeApp hp (hrep _ hf)) h

theorem tmPlainInfer_of_genProp_spRebuild_named {env : TermEnv} {ts : TpList}
    {n : Name} {sp : Spine} (h : TmGenProp env ts (spRebuildFn (.named n) sp)) :
    TmPlainInfer env ts (spRebuildFn (.named n) sp) .prop := by
  have hhead : ∀ {m : Tm} {s : Spine},
      (∀ p q, m ≠ .imp p q) → (∀ a b, m ≠ .all a b) → (∀ b, m ≠ .typeAll b) →
      TmGenProp env ts (spRebuildFn m s) → TmPlainInfer env ts (spRebuildFn m s) .prop := by
    intro m s himp hall htall hg
    induction s generalizing m with
    | nil =>
      cases hg with
      | ofInfer hi => exact hi
      | imp _ _ => exact absurd rfl (himp _ _)
      | all _ _ => exact absurd rfl (hall _ _)
      | typeAll _ => exact absurd rfl (htall _)
    | cons arg rest ih =>
      cases arg with
      | tm x => exact ih (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h) hg
      | tp a => exact ih (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h) hg
  exact hhead (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h) h

theorem whnfPeel_preserves_plainInfer {env : TermEnv} (henv : WellTypedEnv env)
    {ts : TpList} {m : Tm} {sp : Spine} {w : Whnf} {ty : Tp}
    (hpeel : WhnfPeel m sp w) (hbc : tmBindClosed (spRebuildFn m sp) = true)
    (hi : TmPlainInfer env ts (spRebuildFn m sp) ty) :
    match w with | .wh hw spw => TmPlainInfer env ts (spRebuildFn hw spw) ty := by
  induction hpeel with
  | app _ ih => exact ih hbc hi
  | typeApp _ ih => exact ih hbc hi
  | @lamBeta a b x rest b2 r hinst _ ih =>
    have hb2 : b2 = tmInst 0 x b := tmInst_iff.mp hinst
    simp only [spRebuildFn] at hbc hi
    have hbc_l : tmBindClosed (.app (.lam a b) x) = true ∧ spineBindClosed rest = true := by
      rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc; exact hbc
    simp only [tmBindClosed, Bool.and_eq_true] at hbc_l
    have hbc2 : tmBindClosed (spRebuildFn b2 rest) = true := by
      rw [tmBindClosed_spRebuild, Bool.and_eq_true]
      exact ⟨hb2 ▸ tmBindClosed_inst hbc_l.1.2 hbc_l.1.1, hbc_l.2⟩
    have hi2 : TmPlainInfer env ts (spRebuildFn b2 rest) ty :=
      tmPlainInfer_spRebuild_replace (fun ty0 happ => by
        cases happ with
        | app hf hx =>
          cases hf with
          | lam _ hib => exact hb2 ▸ tmPlainInfer_inst0 hx hbc_l.1.1 hib) hi
    exact ih hbc2 hi2
  | @tlamBeta b a rest b2 r htinst _ ih =>
    have hb2 : b2 = tmTInst 0 a b := tmTInst_iff.mp htinst
    simp only [spRebuildFn] at hbc hi
    have hbc_l : tmBindClosed (.typeApp (.typeLam b) a) = true ∧ spineBindClosed rest = true := by
      rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc; exact hbc
    simp only [tmBindClosed, Bool.and_eq_true] at hbc_l
    have hbc2 : tmBindClosed (spRebuildFn b2 rest) = true := by
      rw [tmBindClosed_spRebuild, Bool.and_eq_true]
      exact ⟨by rw [hb2, tmBindClosed_tinst]; exact hbc_l.1.2, hbc_l.2⟩
    have hi2 : TmPlainInfer env ts (spRebuildFn b2 rest) ty :=
      tmPlainInfer_spRebuild_replace (fun ty0 htapp => by
        cases htapp with
        | typeApp hp hf =>
          cases hf with
          | typeLam hib =>
            have hti := tmPlainInfer_tinst henv (d := 0) hp hib
            rw [tpsShift1Fn, tpsTInst_tshift_cancel] at hti
            exact hb2 ▸ hti) hi
    exact ih hbc2 hi2
  | lamNil | lamTp | tlamNil | tlamTm | db | named | prim | imp | all | typeAll => exact hi

theorem tmPlainInfer_of_genProp_spRebuild_nonPropHead {env : TermEnv} {ts : TpList}
    {m : Tm} {s : Spine}
    (himp : ∀ p q, m ≠ .imp p q) (hall : ∀ a b, m ≠ .all a b) (htall : ∀ b, m ≠ .typeAll b)
    (hg : TmGenProp env ts (spRebuildFn m s)) :
    TmPlainInfer env ts (spRebuildFn m s) .prop := by
  induction s generalizing m with
  | nil =>
    cases hg with
    | ofInfer hi => exact hi
    | imp _ _ => exact absurd rfl (himp _ _)
    | all _ _ => exact absurd rfl (hall _ _)
    | typeAll _ => exact absurd rfl (htall _)
  | cons arg rest ih =>
    cases arg with
    | tm _ => exact ih (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h) hg
    | tp _ => exact ih (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h) hg

theorem whnfPeel_bindClosed {m : Tm} {sp : Spine} {w : Whnf}
    (hpeel : WhnfPeel m sp w) (hbc : tmBindClosed (spRebuildFn m sp) = true) :
    match w with | .wh hw spw => tmBindClosed (spRebuildFn hw spw) = true := by
  induction hpeel with
  | app _ ih => exact ih hbc
  | typeApp _ ih => exact ih hbc
  | @lamBeta a b x rest b2 r hinst _ ih =>
    have hb2 : b2 = tmInst 0 x b := tmInst_iff.mp hinst
    simp only [spRebuildFn] at hbc
    rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc
    simp only [tmBindClosed, Bool.and_eq_true] at hbc
    apply ih
    rw [tmBindClosed_spRebuild, Bool.and_eq_true]
    exact ⟨hb2 ▸ tmBindClosed_inst hbc.1.2 hbc.1.1, hbc.2⟩
  | @tlamBeta b a rest b2 r htinst _ ih =>
    have hb2 : b2 = tmTInst 0 a b := tmTInst_iff.mp htinst
    simp only [spRebuildFn] at hbc
    rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc
    simp only [tmBindClosed, Bool.and_eq_true] at hbc
    apply ih
    rw [tmBindClosed_spRebuild, Bool.and_eq_true]
    exact ⟨by rw [hb2, tmBindClosed_tinst]; exact hbc.1.2, hbc.2⟩
  | lamNil | lamTp | tlamNil | tlamTm | db | named | prim | imp | all | typeAll => exact hbc

theorem whnfPeel_preserves_genProp {env : TermEnv} (henv : WellTypedEnv env)
    {ts : TpList} {m : Tm} {sp : Spine} {w : Whnf}
    (hpeel : WhnfPeel m sp w) (hbc : tmBindClosed (spRebuildFn m sp) = true)
    (hg : TmGenProp env ts (spRebuildFn m sp)) :
    match w with | .wh hw spw => TmGenProp env ts (spRebuildFn hw spw) := by
  cases hpeel with
  | imp | all | typeAll | lamNil | lamTp | tlamNil | tlamTm | db | named | prim => exact hg
  | app hsub =>
    have hinf := tmPlainInfer_of_genProp_spRebuild_nonPropHead
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h) hg
    have hr := whnfPeel_preserves_plainInfer henv (.app hsub) hbc hinf
    cases w with | wh hw spw => exact .ofInfer hr
  | typeApp hsub =>
    have hinf := tmPlainInfer_of_genProp_spRebuild_nonPropHead
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h) hg
    have hr := whnfPeel_preserves_plainInfer henv (.typeApp hsub) hbc hinf
    cases w with | wh hw spw => exact .ofInfer hr
  | lamBeta hinst hsub =>
    have hinf := tmPlainInfer_of_genProp_spRebuild_nonPropHead
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h) hg
    have hr := whnfPeel_preserves_plainInfer henv (.lamBeta hinst hsub) hbc hinf
    cases w with | wh hw spw => exact .ofInfer hr
  | tlamBeta htinst hsub =>
    have hinf := tmPlainInfer_of_genProp_spRebuild_nonPropHead
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h) hg
    have hr := whnfPeel_preserves_plainInfer henv (.tlamBeta htinst hsub) hbc hinf
    cases w with | wh hw spw => exact .ofInfer hr

mutual
  theorem whnfHead_preserves_genProp {env : TermEnv} (henv : WellTypedEnv env) :
      ∀ {ts : TpList} {m : Tm} {cls : WhClass},
      WhnfHead env.tt m cls → tmBindClosed m = true → TmGenProp env ts m →
      tmBindClosed (whClassToTm cls) = true ∧ TmGenProp env ts (whClassToTm cls)
    | ts, _, _, .mk (w := .wh hw spw) (.mk hpeel) hc hcls, hbc, hg => by
      have hbc1 : tmBindClosed (spRebuildFn hw spw) = true := whnfPeel_bindClosed hpeel hbc
      have hg1 : TmGenProp env ts (spRebuildFn hw spw) := whnfPeel_preserves_genProp henv hpeel hbc hg
      rw [← whClassOf_tm hc] at hbc1 hg1
      exact whnfHeadCls_preserves_genProp henv hcls hbc1 hg1

  theorem whnfHeadCls_preserves_genProp {env : TermEnv} (henv : WellTypedEnv env) :
      ∀ {ts : TpList} {c r : WhClass},
      WhnfHeadCls env.tt c r → tmBindClosed (whClassToTm c) = true → TmGenProp env ts (whClassToTm c) →
      tmBindClosed (whClassToTm r) = true ∧ TmGenProp env ts (whClassToTm r)
    | _, _, _, .lam, hbc, hg => ⟨hbc, hg⟩
    | _, _, _, .tlam, hbc, hg => ⟨hbc, hg⟩
    | _, _, _, .imp, hbc, hg => ⟨hbc, hg⟩
    | _, _, _, .all, hbc, hg => ⟨hbc, hg⟩
    | _, _, _, .tall, hbc, hg => ⟨hbc, hg⟩
    | _, _, _, .neu hinfo hneu, hbc, hg => whnfHeadNeu_preserves_genProp henv hneu hinfo hbc hg

  theorem whnfHeadNeu_preserves_genProp {env : TermEnv} (henv : WellTypedEnv env) :
      ∀ {ts : TpList} {h0 : Tm} {sp : Spine} {info : TermRanked} {r : WhClass},
      WhnfHeadNeu env.tt h0 sp info r → TmDefInfo env.tt h0 info →
      tmBindClosed (spRebuildFn h0 sp) = true → TmGenProp env ts (spRebuildFn h0 sp) →
      tmBindClosed (whClassToTm r) = true ∧ TmGenProp env ts (whClassToTm r)
    | _, _, _, _, _, .absent, _, hbc, hg => ⟨hbc, hg⟩
    | _, _, _, _, _, .param, _, hbc, hg => ⟨hbc, hg⟩
    | ts, _, sp, .defn _ a b, _, .defn (w := .wh hw spw) hpeel hc hcls, hinfo, hbc, hg => by
      obtain ⟨n, hh0, hget⟩ := tmDefInfo_def_unfold hinfo
      have ⟨_, _, _, _, hprot, hinf_b⟩ := henv.defs_ok n a b hget
      rw [hh0] at hbc hg
      rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbc
      have hbc_u : tmBindClosed (spRebuildFn b sp) = true := by
        rw [tmBindClosed_spRebuild, Bool.and_eq_true]
        exact ⟨tmBindClosed_of_prot hprot, hbc.2⟩
      have hinf_n : TmPlainInfer env ts (spRebuildFn (.named n) sp) .prop :=
        tmPlainInfer_of_genProp_spRebuild_named hg
      have hinf_u : TmPlainInfer env ts (spRebuildFn b sp) .prop :=
        tmPlainInfer_spRebuild_replace (fun ty0 hn => by
          cases hn with
          | named hg0 hi0 =>
            rw [hget] at hg0; subst hg0; cases hi0
            exact tmPlainInfer_append (ts1 := .nil) (ts2 := ts) (tmPlainInfer_of_inferEnv hinf_b)) hinf_n
      have hbc1 : tmBindClosed (spRebuildFn hw spw) = true := whnfPeel_bindClosed hpeel hbc_u
      have hg1 : TmGenProp env ts (spRebuildFn hw spw) :=
        .ofInfer (whnfPeel_preserves_plainInfer henv hpeel hbc_u hinf_u)
      rw [← whClassOf_tm hc] at hbc1 hg1
      exact whnfHeadCls_preserves_genProp henv hcls hbc1 hg1
end

/-! ### Normalizing theory predicate, `whnf.head` normal-form inversion, and shift/tinst preservation -/

/-- Normalization hypothesis for a well-typed theory: every `tmBindClosed` well-typed term or
generalized proposition reaches a beta-eta-delta normal form (`tm.norm.tt`). -/
structure NormalizingGenEnv (env : TermEnv) : Prop where
  norm_infer : ∀ ts m ty, tmBindClosed m = true → TmPlainInfer env ts m ty → ∃ r, TmNormTT env.tt m r
  norm_genProp : ∀ ts m, tmBindClosed m = true → TmGenProp env ts m → ∃ r, TmNormTT env.tt m r

theorem tmNormTT_eq_of_econv_genProp {env : TermEnv} (henv : WellTypedEnv env)
    {ts : TpList} (hctx : PlainCtx ts) {m1 m2 r1 r2 : Tm}
    (hp1 : tmBindClosed m1 = true) (hp2 : tmBindClosed m2 = true)
    (hg1 : TmGenProp env ts m1) (hg2 : TmGenProp env ts m2)
    (hn1 : TmNormTT env.tt m1 r1) (hn2 : TmNormTT env.tt m2 r2)
    (hconv : ∀ d1 d2, TmDeltaTT env.tt m1 d1 → TmDeltaTT env.tt m2 d2 → EConv (erase d1) (erase d2)) :
    r1 = r2 := by
  cases hn1 with
  | mk hd1 hnf1 =>
    cases hn2 with
    | mk hd2 hnf2 =>
      have hclosed := henv.closedProtDefs
      have hpd1 := tmDeltaTT_bindClosed hclosed hd1 hp1
      have hpd2 := tmDeltaTT_bindClosed hclosed hd2 hp2
      obtain ⟨_, hb1, he1, hs1⟩ := tmNf_props hnf1 hpd1
      obtain ⟨_, hb2, he2, hs2⟩ := tmNf_props hnf2 hpd2
      have hgr1 := tmNf_preserves_genProp henv hnf1 hpd1 (tmDeltaTT_preserves_genProp henv hd1 hg1)
      have hgr2 := tmNf_preserves_genProp henv hnf2 hpd2 (tmDeltaTT_preserves_genProp henv hd2 hg2)
      have ht1 := genProp_betaNormal_tAppNoLam henv hctx hb1 hgr1
      have ht2 := genProp_betaNormal_tAppNoLam henv hctx hb2 hgr2
      have hec : EConv (erase r1) (erase r2) :=
        .trans (.symm (eConv_of_star hs1)) (.trans (hconv _ _ hd1 hd2) (eConv_of_star hs2))
      have her := eConv_normal_eq hec
        (isENormal_of_betaNormal_etaFree_tAppNoLam hb1 he1 ht1)
        (isENormal_of_betaNormal_etaFree_tAppNoLam hb2 he2 ht2)
      exact eq_of_erase_eq_of_genProp hb1 hb2 her hgr1 hgr2

theorem whnfHead_norm_eq {env : TermEnv} (henv : WellTypedEnv env)
    {ts : TpList} (hctx : PlainCtx ts) {pe pe_nf r_nf : Tm} {cls : WhClass}
    (hbc : tmBindClosed pe = true) (hg : TmGenProp env ts pe)
    (hwh : WhnfHead env.tt pe cls)
    (hn_pe : TmNormTT env.tt pe pe_nf) (hn_c : TmNormTT env.tt (whClassToTm cls) r_nf) :
    pe_nf = r_nf := by
  have ⟨hbc_c, hg_c⟩ := whnfHead_preserves_genProp henv hwh hbc hg
  exact tmNormTT_eq_of_econv_genProp henv hctx hbc hbc_c hg hg_c hn_pe hn_c (fun d1 d2 hd1 hd2 => by
    obtain ⟨_, dc, hdc, hec⟩ := whnfHead_sound henv.closedProtDefs hwh hbc hd1
    have hEq := tmDeltaTT_unique hdc hd2
    subst hEq; exact hec)

theorem whnfHead_norm_all {env : TermEnv} (henv : WellTypedEnv env) (hnorm : NormalizingGenEnv env)
    {ts : TpList} (hctx : PlainCtx ts) {pe pe_nf : Tm} {a : Tp} {b : Tm}
    (hbc : tmBindClosed pe = true) (hg : TmGenProp env ts pe)
    (hwh : WhnfHead env.tt pe (.all a b)) (hn_pe : TmNormTT env.tt pe pe_nf) :
    tmBindClosed b = true ∧ tpPlainShape a = true ∧ TmGenProp env (.cons a ts) b ∧
      ∃ b_nf, pe_nf = .all a b_nf ∧ TmNormTT env.tt b b_nf := by
  have ⟨hbc_c, hg_c⟩ := whnfHead_preserves_genProp henv hwh hbc hg
  have ⟨ha, hgb⟩ := tmGenProp_inv_all hg_c
  obtain ⟨r_nf, hr_nf⟩ := hnorm.norm_genProp ts (.all a b) hbc_c hg_c
  have heq := whnfHead_norm_eq henv hctx hbc hg hwh hn_pe hr_nf
  cases hr_nf with
  | mk hd hnf =>
    cases hd with
    | all hdb =>
      cases hnf with
      | all hnfb =>
        exact ⟨hbc_c, ha, hgb, _, heq, .mk hdb hnfb⟩

theorem whnfHead_norm_imp {env : TermEnv} (henv : WellTypedEnv env) (hnorm : NormalizingGenEnv env)
    {ts : TpList} (hctx : PlainCtx ts) {pe pe_nf p q : Tm}
    (hbc : tmBindClosed pe = true) (hg : TmGenProp env ts pe)
    (hwh : WhnfHead env.tt pe (.imp p q)) (hn_pe : TmNormTT env.tt pe pe_nf) :
    tmBindClosed p = true ∧ tmBindClosed q = true ∧
      TmGenProp env ts p ∧ TmGenProp env ts q ∧
      ∃ p_nf q_nf, pe_nf = .imp p_nf q_nf ∧ TmNormTT env.tt p p_nf ∧ TmNormTT env.tt q q_nf := by
  have ⟨hbc_c, hg_c⟩ := whnfHead_preserves_genProp henv hwh hbc hg
  simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hbc_c
  have ⟨hgp, hgq⟩ := tmGenProp_inv_imp hg_c
  obtain ⟨r_nf, hr_nf⟩ := hnorm.norm_genProp ts (.imp p q) (by simp [tmBindClosed, hbc_c]) hg_c
  have heq := whnfHead_norm_eq henv hctx hbc hg hwh hn_pe hr_nf
  cases hr_nf with
  | mk hd hnf =>
    cases hd with
    | imp hdp hdq =>
      cases hnf with
      | imp hnfp hnfq =>
        exact ⟨hbc_c.1, hbc_c.2, hgp, hgq, _, _, heq, .mk hdp hnfp, .mk hdq hnfq⟩

theorem whnfHead_norm_tall {env : TermEnv} (henv : WellTypedEnv env) (hnorm : NormalizingGenEnv env)
    {ts : TpList} (hctx : PlainCtx ts) {pe pe_nf b : Tm}
    (hbc : tmBindClosed pe = true) (hg : TmGenProp env ts pe)
    (hwh : WhnfHead env.tt pe (.tall b)) (hn_pe : TmNormTT env.tt pe pe_nf) :
    tmBindClosed b = true ∧ TmGenProp env .nil b ∧
      ∃ b_nf, pe_nf = .typeAll b_nf ∧ TmNormTT env.tt b b_nf := by
  have ⟨hbc_c, hg_c⟩ := whnfHead_preserves_genProp henv hwh hbc hg
  have hbc_b : tmBindClosed b = true := by
    simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hbc_c; exact hbc_c.2
  have hgb := tmGenProp_inv_typeAll hg_c
  obtain ⟨r_nf, hr_nf⟩ := hnorm.norm_genProp ts (.typeAll b) hbc_c hg_c
  have heq := whnfHead_norm_eq henv hctx hbc hg hwh hn_pe hr_nf
  cases hr_nf with
  | mk hd hnf =>
    cases hd with
    | typeAll hdb =>
      cases hnf with
      | typeAll hnfb =>
        exact ⟨hbc_b, hgb, _, heq, .mk hdb hnfb⟩

/-! ### Preservation of `TmNormTT` under `tmShift 0 1` and `tmTInst 0 a` -/

theorem isBetaNormal_shift {c k : Nat} {m : Tm} (h : isBetaNormal m = true) :
    isBetaNormal (tmShift c k m) = true := by
  induction m generalizing c with
  | db _ => simp only [tmShift]; split <;> rfl
  | named _ | prim _ => rfl
  | app f x ihf ihx =>
    have ⟨hbf, hbx⟩ := isBetaNormal_app_left h
    have hf := ihf (c := c) hbf
    have hx := ihx (c := c) hbx
    cases f with
    | lam _ _ => simp [isBetaNormal] at h
    | db _ =>
      simp only [tmShift] at hf ⊢
      split <;> simp [isBetaNormal, hx]
    | named _ | prim _ | app _ _ | imp _ _ | all _ _ | typeApp _ _ | typeLam _ | typeAll _ =>
      change isBetaNormal (tmShift c k _) && isBetaNormal (tmShift c k x) = true
      rw [Bool.and_eq_true]; exact ⟨hf, hx⟩
  | lam _ _ ih => exact ih h
  | imp _ _ ihp ihq =>
    simp only [isBetaNormal, Bool.and_eq_true] at h
    simp only [tmShift, isBetaNormal, Bool.and_eq_true]
    exact ⟨ihp h.1, ihq h.2⟩
  | all _ _ ih => exact ih h
  | typeApp f _ ih =>
    have hbf := isBetaNormal_typeApp_left h
    have hf := ih (c := c) hbf
    cases f with
    | typeLam _ => simp [isBetaNormal] at h
    | db _ => simp only [tmShift]; split <;> rfl
    | named _ | prim _ | app _ _ | lam _ _ | imp _ _ | all _ _ | typeApp _ _ | typeAll _ =>
      exact hf
  | typeLam _ ih => exact ih h
  | typeAll _ ih => exact ih h

theorem isBetaNormal_tinst {d : Nat} {t : Tp} {m : Tm} (h : isBetaNormal m = true) :
    isBetaNormal (tmTInst d t m) = true := by
  induction m generalizing d with
  | db _ | named _ | prim _ => rfl
  | app f x ihf ihx =>
    have ⟨hbf, hbx⟩ := isBetaNormal_app_left h
    have hf := ihf (d := d) hbf
    have hx := ihx (d := d) hbx
    cases f with
    | lam _ _ => simp [isBetaNormal] at h
    | db _ | named _ | prim _ | app _ _ | imp _ _ | all _ _ | typeApp _ _ | typeLam _ | typeAll _ =>
      change isBetaNormal (tmTInst d t _) && isBetaNormal (tmTInst d t x) = true
      rw [Bool.and_eq_true]; exact ⟨hf, hx⟩
  | lam _ _ ih => exact ih h
  | imp _ _ ihp ihq =>
    simp only [isBetaNormal, Bool.and_eq_true] at h
    simp only [tmTInst, isBetaNormal, Bool.and_eq_true]
    exact ⟨ihp h.1, ihq h.2⟩
  | all _ _ ih => exact ih h
  | typeApp f _ ih =>
    have hbf := isBetaNormal_typeApp_left h
    have hf := ih (d := d) hbf
    cases f with
    | typeLam _ => simp [isBetaNormal] at h
    | db _ | named _ | prim _ | app _ _ | lam _ _ | imp _ _ | all _ _ | typeApp _ _ | typeAll _ =>
      exact hf
  | typeLam _ ih => exact ih h
  | typeAll _ ih => exact ih h

theorem tpInst_eq_var_z_iff {d : Nat} {t a : Tp} :
    tpInst (d + 1) t a = .var .z ↔ a = .var .z := by
  cases a with
  | var i =>
    simp only [tpInst]
    split
    · rfl
    · split
      · constructor
        · intro h
          cases t with
          | var j =>
            simp only [tpShift, Nat.not_lt_zero, ↓reduceIte, Tp.var.injEq] at h
            have := congrArg UNat.toNat h; rw [UNat.toNat_ofNat, UNat.toNat_z] at this; omega
          | _ => simp [tpShift] at h
        · intro h; injection h with hi; subst hi; simp [UNat.toNat_z] at *
      · constructor
        · intro h
          injection h with hi
          have := congrArg UNat.toNat hi; rw [UNat.toNat_ofNat, UNat.toNat_z] at this; omega
        · intro h; injection h with hi; subst hi; simp [UNat.toNat_z] at *
  | prop | base _ | arr _ _ | all _ => simp [tpInst]

theorem tpFree_tpInst_lt {k d : Nat} (hlt : k < d) (t a : Tp) :
    tpFree k (tpInst d t a) = tpFree k a := by
  induction a generalizing k d with
  | var i =>
    simp only [tpInst, tpFree]
    split
    · rfl
    · split
      · next hge heq =>
        have hfk : tpFree k (tpShift 0 d t) = false := by
          have hgen : ∀ (c j : Nat) (u : Tp), c ≤ j → j < c + d → tpFree j (tpShift c d u) = false := by
            intro c j u h1 h2
            induction u generalizing c j with
            | var v =>
              simp only [tpShift, tpFree]
              split
              · exact beq_false_of_ne (by omega)
              · rw [UNat.toNat_ofNat]; exact beq_false_of_ne (by omega)
            | prop | base _ => rfl
            | arr x y ihx ihy => simp [tpShift, tpFree, ihx c j h1 h2, ihy c j h1 h2]
            | all b ih => exact ih (c + 1) (j + 1) (by omega) (by omega)
          exact hgen 0 k t (Nat.zero_le _) (by omega)
        rw [hfk]; exact (beq_false_of_ne (by omega)).symm
      · next hge hne =>
        simp only [tpFree, UNat.toNat_ofNat]
        rw [beq_false_of_ne (by omega), beq_false_of_ne (by omega)]
  | prop | base _ => rfl
  | arr x y ihx ihy => simp [tpInst, tpFree, ihx hlt, ihy hlt]
  | all b ih => exact ih (Nat.succ_lt_succ hlt)

theorem tmFree_tmTInst (k d : Nat) (t : Tp) (m : Tm) :
    tmFree k (tmTInst d t m) = tmFree k m := by
  induction m generalizing k d with
  | db _ | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmTInst, tmFree, ihf, ihx]
  | lam _ b ih | all _ b ih => exact ih (k + 1) d
  | imp p q ihp ihq => simp [tmTInst, tmFree, ihp, ihq]
  | typeApp f _ ih => exact ih k d
  | typeLam b ih | typeAll b ih => exact ih k (d + 1)

theorem tmTFree_tmTInst_lt {k d : Nat} (hlt : k < d) (t : Tp) (m : Tm) :
    tmTFree k (tmTInst d t m) = tmTFree k m := by
  induction m generalizing k d with
  | db _ | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmTInst, tmTFree, ihf hlt, ihx hlt]
  | lam a b ih | all a b ih => simp [tmTInst, tmTFree, tpFree_tpInst_lt hlt, ih hlt]
  | imp p q ihp ihq => simp [tmTInst, tmTFree, ihp hlt, ihq hlt]
  | typeApp f a ih => simp [tmTInst, tmTFree, ih hlt, tpFree_tpInst_lt hlt]
  | typeLam b ih | typeAll b ih => exact ih (Nat.succ_lt_succ hlt)

theorem isEtaFree_tinst {d : Nat} {t : Tp} {m : Tm} (h : isEtaFree m = true) :
    isEtaFree (tmTInst d t m) = true := by
  induction m generalizing d with
  | db _ | named _ | prim _ => rfl
  | app f x ihf ihx =>
    simp only [isEtaFree, Bool.and_eq_true] at h
    simp only [tmTInst, isEtaFree, Bool.and_eq_true]
    exact ⟨ihf h.1, ihx h.2⟩
  | imp p q ihp ihq =>
    simp only [isEtaFree, Bool.and_eq_true] at h
    simp only [tmTInst, isEtaFree, Bool.and_eq_true]
    exact ⟨ihp h.1, ihq h.2⟩
  | all _ b ih | typeApp b _ ih | typeAll b ih => exact ih h
  | lam a b ih =>
    have hb := isEtaFree_lam_body h
    have hbt := ih (d := d) hb
    cases b with
    | app f x =>
      cases x with
      | db i =>
        cases i with
        | z =>
          simp only [isEtaFree, Bool.and_eq_true] at h
          simp only [tmTInst, isEtaFree, Bool.and_eq_true] at hbt ⊢
          rw [tmFree_tmTInst]
          exact ⟨h.1, hbt.1⟩
        | s _ => exact hbt
      | _ => exact hbt
    | _ => exact hbt
  | typeLam b ih =>
    have hb := isEtaFree_typeLam_body h
    have hbt := ih (d := d + 1) hb
    cases b with
    | typeApp f a =>
      cases ha : a with
      | var i =>
        cases i with
        | z =>
          subst ha
          have hz : tpInst (d + 1) t (.var .z) = .var .z := tpInst_eq_var_z_iff.mpr rfl
          simp only [isEtaFree, Bool.and_eq_true] at h
          simp only [tmTInst, hz, isEtaFree, Bool.and_eq_true] at hbt ⊢
          rw [tmTFree_tmTInst_lt (Nat.zero_lt_succ d)]
          exact ⟨h.1, hbt⟩
        | s j =>
          subst ha
          have hne : tpInst (d + 1) t (.var (.s j)) ≠ .var .z := by
            intro heq; have := tpInst_eq_var_z_iff.mp heq; cases this
          simp only [tmTInst]
          cases hinst : tpInst (d + 1) t (.var (.s j)) with
          | var v =>
            cases v with
            | z => exact absurd hinst hne
            | s _ => exact hbt
          | prop | base _ | arr _ _ | all _ => exact hbt
      | prop | base _ | arr _ _ | all _ =>
        subst ha
        simp only [tmTInst, tpInst]
        exact hbt
    | _ => exact hbt

theorem tmShift_preserves_normTT {env : TermEnv} (henv : WellTypedEnv env) (hnorm : NormalizingGenEnv env)
    {a : Tp} (ha : tpPlainShape a = true) {ts : TpList} (hctx : PlainCtx ts) {m r : Tm}
    (hbc : tmBindClosed m = true) (hg : TmGenProp env ts m)
    (hn : TmNormTT env.tt m r) :
    TmNormTT env.tt (tmShift 0 1 m) (tmShift 0 1 r) := by
  have hbc_s : tmBindClosed (tmShift 0 1 m) = true := by rw [tmBindClosed_shift]; exact hbc
  have hg_s : TmGenProp env (.cons a ts) (tmShift 0 1 m) := tmGenProp_shift1_zero hg
  obtain ⟨r', hr'⟩ := hnorm.norm_genProp (.cons a ts) (tmShift 0 1 m) hbc_s hg_s
  cases hn with
  | mk hd hnf =>
    rename_i d0
    cases hr' with
    | mk hd' hnf' =>
      have hclosed := henv.closedProtDefs
      have hds := tmDeltaTT_shift hclosed (c := 0) (k := 1) hd
      have hd_eq := tmDeltaTT_unique hd' hds
      subst hd_eq
      have hpd := tmDeltaTT_bindClosed hclosed hd hbc
      have hpds : tmBindClosed (tmShift 0 1 d0) = true := by rw [tmBindClosed_shift]; exact hpd
      obtain ⟨_, hbr, her, hsr⟩ := tmNf_props hnf hpd
      obtain ⟨_, hbr', her', hsr'⟩ := tmNf_props hnf' hpds
      have hgr := tmNf_preserves_genProp henv hnf hpd (tmDeltaTT_preserves_genProp henv hd hg)
      have hgrs := tmGenProp_shift1_zero (a := a) hgr
      have hgr' := tmNf_preserves_genProp henv hnf' hpds (tmDeltaTT_preserves_genProp henv hds hg_s)
      have hctx1 := plainCtx_cons ha hctx
      have hbrs := isBetaNormal_shift (c := 0) (k := 1) hbr
      have hers := isEtaFree_shift (c := 0) (k := 1) her
      have hts := genProp_betaNormal_tAppNoLam henv hctx1 hbrs hgrs
      have ht' := genProp_betaNormal_tAppNoLam henv hctx1 hbr' hgr'
      have hec : EConv (erase r') (erase (tmShift 0 1 r)) := by
        rw [erase_shift]
        have hs_shift : EConv (erase (tmShift 0 1 d0)) (eshift 0 1 (erase r)) := by
          rw [erase_shift]; exact eConv_eshift (eConv_of_star hsr)
        exact .trans (.symm (eConv_of_star hsr')) hs_shift
      have her_eq := eConv_normal_eq hec
        (isENormal_of_betaNormal_etaFree_tAppNoLam hbr' her' ht')
        (isENormal_of_betaNormal_etaFree_tAppNoLam hbrs hers hts)
      have hrr : r' = tmShift 0 1 r := eq_of_erase_eq_of_genProp hbr' hbrs her_eq hgr' hgrs
      subst hrr
      exact .mk hds hnf'

theorem tmTInst_preserves_normTT {env : TermEnv} (henv : WellTypedEnv env) (hnorm : NormalizingGenEnv env)
    {a : Tp} (ha : tpPlainShape a = true) {b r : Tm}
    (hbc : tmBindClosed b = true) (hg : TmGenProp env .nil b)
    (hn : TmNormTT env.tt b r) :
    TmNormTT env.tt (tmTInst 0 a b) (tmTInst 0 a r) := by
  have hbc_t : tmBindClosed (tmTInst 0 a b) = true := by rw [tmBindClosed_tinst]; exact hbc
  have hg_t : TmGenProp env .nil (tmTInst 0 a b) := tmGenProp_tinst henv ha hg
  obtain ⟨r', hr'⟩ := hnorm.norm_genProp .nil (tmTInst 0 a b) hbc_t hg_t
  cases hn with
  | mk hd hnf =>
    rename_i d0
    cases hr' with
    | mk hd' hnf' =>
      have hclosed := henv.closedProtDefs
      have hdt := tmDeltaTT_tinst hclosed (t := a) (d := 0) hd
      have hd_eq := tmDeltaTT_unique hd' hdt
      subst hd_eq
      have hpd := tmDeltaTT_bindClosed hclosed hd hbc
      have hpdt : tmBindClosed (tmTInst 0 a d0) = true := by rw [tmBindClosed_tinst]; exact hpd
      obtain ⟨_, hbr, her, hsr⟩ := tmNf_props hnf hpd
      obtain ⟨_, hbr', her', hsr'⟩ := tmNf_props hnf' hpdt
      have hgr := tmNf_preserves_genProp henv hnf hpd (tmDeltaTT_preserves_genProp henv hd hg)
      have hgrt := tmGenProp_tinst henv (d := 0) ha hgr
      have hgr' := tmNf_preserves_genProp henv hnf' hpdt (tmDeltaTT_preserves_genProp henv hdt hg_t)
      have hbrt := isBetaNormal_tinst (d := 0) (t := a) hbr
      have hert := isEtaFree_tinst (d := 0) (t := a) her
      have htt := genProp_betaNormal_tAppNoLam henv plainCtx_nil hbrt hgrt
      have ht' := genProp_betaNormal_tAppNoLam henv plainCtx_nil hbr' hgr'
      have hec : EConv (erase r') (erase (tmTInst 0 a r)) := by
        rw [erase_tinst]
        have ht_inst : EConv (erase (tmTInst 0 a d0)) (etinst 0 a (erase r)) := by
          rw [erase_tinst]; exact eConv_etinst (eConv_of_star hsr)
        exact .trans (.symm (eConv_of_star hsr')) ht_inst
      have her_eq := eConv_normal_eq hec
        (isENormal_of_betaNormal_etaFree_tAppNoLam hbr' her' ht')
        (isENormal_of_betaNormal_etaFree_tAppNoLam hbrt hert htt)
      have hrr : r' = tmTInst 0 a r := eq_of_erase_eq_of_genProp hbr' hbrt her_eq hgr' hgrt
      subst hrr
      exact .mk hdt hnf'

/-! ### Proof syntax, hypothesis lists, `pf.ref` (indexed), `pf.lazy`, and `thm.check(.lazy)` -/

inductive Pf
  | hyp (i : UNat)
  | known (n : Name)
  | termApp (d : Pf) (m : Tm)
  | proofApp (d e : Pf)
  | proofLam (p : Tm) (d : Pf)
  | termLam (a : Tp) (d : Pf)
  | typeApp (d : Pf) (a : Tp)
  | typeLam (d : Pf)
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.Pf

inductive Ctx
  | ctx (d : UNat) (ts : TpList) (hs : TmList)
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.RuleModuleLazyConv.Ctx

def pfProt : Pf → Bool
  | .hyp _ => true
  | .known _ => true
  | .termApp d m => pfProt d && tmProt m
  | .proofApp d e => pfProt d && pfProt e
  | .proofLam p d => tmProt p && pfProt d
  | .termLam _ d => pfProt d
  | .typeApp d _ => pfProt d
  | .typeLam d => pfProt d

def tmsNthFn : TmList → Nat → Option Tm
  | .nil, _ => none
  | .cons m _, 0 => some m
  | .cons _ rest, n + 1 => tmsNthFn rest n

inductive TmsNth : TmList → UNat → Tm → Prop
  | z {m : Tm} {rest : TmList} : TmsNth (.cons m rest) .z m
  | s {m : Tm} {rest : TmList} {i : UNat} {r : Tm} :
      TmsNth rest i r → TmsNth (.cons m rest) (.s i) r

theorem tmsNth_iff {hs : TmList} {i : UNat} {r : Tm} :
    TmsNth hs i r ↔ tmsNthFn hs i.toNat = some r := by
  induction hs generalizing i with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | cons m rest ih =>
    cases i with
    | z =>
      constructor
      · intro h; cases h; rfl
      · intro h; simp only [UNat.toNat_z, tmsNthFn, Option.some.injEq] at h; subst h; exact .z
    | s j =>
      constructor
      · intro h; cases h with | s hr => exact ih.mp hr
      · intro h; exact .s (ih.mpr h)

def tmsShift1Fn : TmList → TmList
  | .nil => .nil
  | .cons m rest => .cons (tmShift 0 1 m) (tmsShift1Fn rest)

inductive TmsShift1 : TmList → TmList → Prop
  | nil : TmsShift1 .nil .nil
  | cons {m m2 : Tm} {rest rest2 : TmList} :
      TmShift .z (.s .z) m m2 → TmsShift1 rest rest2 →
      TmsShift1 (.cons m rest) (.cons m2 rest2)

theorem tmsShift1_iff {hs hs2 : TmList} :
    TmsShift1 hs hs2 ↔ hs2 = tmsShift1Fn hs := by
  induction hs generalizing hs2 with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .nil
  | cons m rest ih =>
    constructor
    · intro h; cases h with
      | cons hsh hrest =>
        rw [tmShift_iff.mp hsh, ih.mp hrest]; rfl
    · rintro rfl
      exact .cons (tmShift_iff.mpr rfl) (ih.mpr rfl)

inductive TmsNormTT : TermTrie → TmList → TmList → Prop
  | nil {tt : TermTrie} : TmsNormTT tt .nil .nil
  | cons {tt : TermTrie} {m m2 : Tm} {rest rest2 : TmList} :
      TmNormTT tt m m2 → TmsNormTT tt rest rest2 →
      TmsNormTT tt (.cons m rest) (.cons m2 rest2)

def tmsBindClosed : TmList → Bool
  | .nil => true
  | .cons m rest => tmBindClosed m && tmsBindClosed rest

def TmsGenProps (env : TermEnv) (ts : TpList) : TmList → Prop
  | .nil => True
  | .cons m rest => TmGenProp env ts m ∧ TmsGenProps env ts rest

theorem tmsBindClosed_nth {hs : TmList} {i : Nat} {h : Tm}
    (hbc : tmsBindClosed hs = true) (hn : tmsNthFn hs i = some h) : tmBindClosed h = true := by
  induction hs generalizing i with
  | nil => cases hn
  | cons m rest ih =>
    simp only [tmsBindClosed, Bool.and_eq_true] at hbc
    cases i with
    | zero => simp only [tmsNthFn, Option.some.injEq] at hn; subst hn; exact hbc.1
    | succ j => exact ih hbc.2 hn

theorem tmsGenProps_nth {env : TermEnv} {ts : TpList} {hs : TmList} {i : Nat} {h : Tm}
    (hgp : TmsGenProps env ts hs) (hn : tmsNthFn hs i = some h) : TmGenProp env ts h := by
  induction hs generalizing i with
  | nil => cases hn
  | cons m rest ih =>
    cases i with
    | zero => simp only [tmsNthFn, Option.some.injEq] at hn; subst hn; exact hgp.1
    | succ j => exact ih hgp.2 hn

theorem tmsNormTT_nth {tt : TermTrie} {hs hs_nf : TmList} {i : Nat} {h : Tm}
    (hnf : TmsNormTT tt hs hs_nf) (hn : tmsNthFn hs i = some h) :
    ∃ h_nf, tmsNthFn hs_nf i = some h_nf ∧ TmNormTT tt h h_nf := by
  induction hnf generalizing i with
  | nil => cases hn
  | cons hm _ ih =>
    cases i with
    | zero => simp only [tmsNthFn, Option.some.injEq] at hn; subst hn; exact ⟨_, rfl, hm⟩
    | succ j => exact ih hn

theorem tmsBindClosed_shift1 {hs : TmList} (hbc : tmsBindClosed hs = true) :
    tmsBindClosed (tmsShift1Fn hs) = true := by
  induction hs with
  | nil => rfl
  | cons m rest ih =>
    simp only [tmsShift1Fn, tmsBindClosed, Bool.and_eq_true] at hbc ⊢
    exact ⟨by rw [tmBindClosed_shift]; exact hbc.1, ih hbc.2⟩

theorem tmsGenProps_shift1 {env : TermEnv} {a : Tp} {ts : TpList} {hs : TmList}
    (hgp : TmsGenProps env ts hs) : TmsGenProps env (.cons a ts) (tmsShift1Fn hs) := by
  induction hs with
  | nil => trivial
  | cons m rest ih => exact ⟨tmGenProp_shift1_zero hgp.1, ih hgp.2⟩

theorem tmsNormTT_shift1 {env : TermEnv} (henv : WellTypedEnv env) (hnorm : NormalizingGenEnv env)
    {a : Tp} (ha : tpPlainShape a = true) {ts : TpList} (hctx : PlainCtx ts) {hs hs_nf : TmList}
    (hbc : tmsBindClosed hs = true) (hgp : TmsGenProps env ts hs)
    (hnf : TmsNormTT env.tt hs hs_nf) :
    TmsNormTT env.tt (tmsShift1Fn hs) (tmsShift1Fn hs_nf) := by
  induction hnf with
  | nil => exact .nil
  | cons hm _ ih =>
    simp only [tmsBindClosed, Bool.and_eq_true] at hbc
    exact .cons (tmShift_preserves_normTT henv hnorm ha hctx hbc.1 hgp.1 hm) (ih hbc.2 hgp.2)

/-- Reference proof judgment `pf.ref` over an indexed theory `(env, kt)` (`MegalodonKernel.module` lines 708–715). -/
inductive PfRefIdx (env : TermEnv) (kt : KnownTrie) : Ctx → Pf → Tm → Prop
  | hyp {d : UNat} {ts : TpList} {hs : TmList} {i : UNat} {h : Tm} :
      TmsNth hs i h → PfRefIdx env kt (.ctx d ts hs) (.hyp i) h
  | known {c : Ctx} {n : Name} {p q : Tm} :
      KtGet kt n (.known p) → TmNormTT env.tt p q → PfRefIdx env kt c (.known n) q
  | termApp {d : UNat} {ts : TpList} {hs : TmList} {e : Pf} {m : Tm} {a : Tp} {b m2 i r : Tm} :
      PfRefIdx env kt (.ctx d ts hs) e (.all a b) →
      TmInferEnv env d ts m a →
      TmDeltaTT env.tt m m2 →
      TmInst .z m2 b i →
      TmNormTT env.tt i r →
      PfRefIdx env kt (.ctx d ts hs) (.termApp e m) r
  | proofApp {c : Ctx} {e f : Pf} {p q : Tm} :
      PfRefIdx env kt c e (.imp p q) →
      PfRefIdx env kt c f p →
      PfRefIdx env kt c (.proofApp e f) q
  | termLam {d : UNat} {ts : TpList} {hs hs2 : TmList} {a : Tp} {e : Pf} {b : Tm} :
      TpPlain d a .t →
      TmsShift1 hs hs2 →
      PfRefIdx env kt (.ctx d (.cons a ts) hs2) e b →
      PfRefIdx env kt (.ctx d ts hs) (.termLam a e) (.all a b)
  | proofLam {d : UNat} {ts : TpList} {hs : TmList} {p p2 q : Tm} {e : Pf} :
      TmInferEnv env d ts p .prop →
      TmNormTT env.tt p p2 →
      PfRefIdx env kt (.ctx d ts (.cons p2 hs)) e q →
      PfRefIdx env kt (.ctx d ts hs) (.proofLam p e) (.imp p2 q)
  | typeApp {d : UNat} {ts : TpList} {hs : TmList} {e : Pf} {a : Tp} {b r : Tm} :
      TpPlain d a .t →
      PfRefIdx env kt (.ctx d ts hs) e (.typeAll b) →
      TmTInst .z a b r →
      PfRefIdx env kt (.ctx d ts hs) (.typeApp e a) r
  | typeLam {d : UNat} {e : Pf} {q : Tm} :
      PfRefIdx env kt (.ctx (.s d) .nil .nil) e q →
      PfRefIdx env kt (.ctx d .nil .nil) (.typeLam e) (.typeAll q)

/-- Lazy proof judgment `pf.lazy` over an indexed theory `(env, kt)` (`MegalodonKernel.module` lines 1043–1050). -/
inductive PfLazy (env : TermEnv) (kt : KnownTrie) : Ctx → Pf → Tm → Prop
  | hyp {d : UNat} {ts : TpList} {hs : TmList} {i : UNat} {h : Tm} :
      TmsNth hs i h → PfLazy env kt (.ctx d ts hs) (.hyp i) h
  | known {c : Ctx} {n : Name} {p : Tm} :
      KtGet kt n (.known p) → PfLazy env kt c (.known n) p
  | termApp {d : UNat} {ts : TpList} {hs : TmList} {e : Pf} {m pe : Tm} {a : Tp} {b r : Tm} :
      PfLazy env kt (.ctx d ts hs) e pe →
      WhnfHead env.tt pe (.all a b) →
      TmInferEnv env d ts m a →
      TmInst .z m b r →
      PfLazy env kt (.ctx d ts hs) (.termApp e m) r
  | proofApp {c : Ctx} {e f : Pf} {pe p q pf : Tm} :
      PfLazy env kt c e pe →
      WhnfHead env.tt pe (.imp p q) →
      PfLazy env kt c f pf →
      ConvLazy env.tt pf p .t →
      PfLazy env kt c (.proofApp e f) q
  | termLam {d : UNat} {ts : TpList} {hs hs2 : TmList} {a : Tp} {e : Pf} {b : Tm} :
      TpPlain d a .t →
      TmsShift1 hs hs2 →
      PfLazy env kt (.ctx d (.cons a ts) hs2) e b →
      PfLazy env kt (.ctx d ts hs) (.termLam a e) (.all a b)
  | proofLam {d : UNat} {ts : TpList} {hs : TmList} {p q : Tm} {e : Pf} :
      TmInferEnv env d ts p .prop →
      PfLazy env kt (.ctx d ts (.cons p hs)) e q →
      PfLazy env kt (.ctx d ts hs) (.proofLam p e) (.imp p q)
  | typeApp {d : UNat} {ts : TpList} {hs : TmList} {e : Pf} {a : Tp} {pe b r : Tm} :
      TpPlain d a .t →
      PfLazy env kt (.ctx d ts hs) e pe →
      WhnfHead env.tt pe (.tall b) →
      TmTInst .z a b r →
      PfLazy env kt (.ctx d ts hs) (.typeApp e a) r
  | typeLam {d : UNat} {e : Pf} {q : Tm} :
      PfLazy env kt (.ctx (.s d) .nil .nil) e q →
      PfLazy env kt (.ctx d .nil .nil) (.typeLam e) (.typeAll q)

/-- Reference theorem check `thm.check` (`MegalodonKernel.module` line 722) on indexed theory `(env, kt)`. -/
def ThmCheckIdx (env : TermEnv) (kt : KnownTrie) (p : Tm) (e : Pf) : Prop :=
  tmProt p = true ∧ pfProt e = true ∧ TmIsPropEnv env .z .nil p ∧
    ∃ q, TmNormTT env.tt p q ∧ PfRefIdx env kt (.ctx .z .nil .nil) e q

/-- Lazy theorem check `thm.check.lazy` (`MegalodonKernel.module` line 1053) on indexed theory `(env, kt)`. -/
def ThmCheckLazy (env : TermEnv) (kt : KnownTrie) (p : Tm) (e : Pf) : Prop :=
  tmProt p = true ∧ pfProt e = true ∧ TmIsPropEnv env .z .nil p ∧
    ∃ q, PfLazy env kt (.ctx .z .nil .nil) e q ∧ ConvLazy env.tt q p .t

/-- Every admitted theorem/axiom in the `KnownTrie` is a protected closed proposition. -/
def WellFormedKnowns (env : TermEnv) (kt : KnownTrie) : Prop :=
  ∀ n p, ktGetFn kt n = .known p → tmProt p = true ∧ TmIsPropEnv env .z .nil p

section Normalization

open Mettapedia.Languages.Megalodon.RuleModuleHolBridge
open Mettapedia.Logic.HOL hiding Ctx
open Mettapedia.Logic.HOL.ContextualTrinity (BetaStep)
open Mettapedia.Logic.HOL.BetaNormalization (Reduces ReducesStar)
open Mettapedia.Logic.HOL.EtaConversion (EtaStep BetaEtaStep)

/-! ## Section 1: Ranked Acyclicity & Delta Termination -/

/-- Every defined symbol occurring in `m` has admission rank strictly less than `bound`. -/
def tmDefRankLt (tt : TermTrie) (bound : Nat) : Tm → Prop
  | .db _ => True
  | .prim _ => True
  | .named n => ∀ rk a b, ttGetRankedFn tt n = .defn rk a b → rk.toNat < bound
  | .app f x => tmDefRankLt tt bound f ∧ tmDefRankLt tt bound x
  | .lam _ b => tmDefRankLt tt bound b
  | .imp p q => tmDefRankLt tt bound p ∧ tmDefRankLt tt bound q
  | .all _ b => tmDefRankLt tt bound b
  | .typeApp f _ => tmDefRankLt tt bound f
  | .typeLam b => tmDefRankLt tt bound b
  | .typeAll b => tmDefRankLt tt bound b

/-- Maximum admission rank (+ 1) of all defined symbols occurring in `m`. -/
def tmMaxDefRank (tt : TermTrie) : Tm → Nat
  | .db _ => 0
  | .prim _ => 0
  | .named n =>
    match ttGetRankedFn tt n with
    | .defn rk _ _ => rk.toNat + 1
    | _ => 0
  | .app f x => max (tmMaxDefRank tt f) (tmMaxDefRank tt x)
  | .lam _ b => tmMaxDefRank tt b
  | .imp p q => max (tmMaxDefRank tt p) (tmMaxDefRank tt q)
  | .all _ b => tmMaxDefRank tt b
  | .typeApp f _ => tmMaxDefRank tt f
  | .typeLam b => tmMaxDefRank tt b
  | .typeAll b => tmMaxDefRank tt b

/-- Acyclicity of definitions in a ranked `TermTrie`: every definition's body only mentions
previously admitted definitions of strictly smaller admission rank. -/
def RankedAcyclic (tt : TermTrie) : Prop :=
  ∀ n rk a b, ttGetRankedFn tt n = .defn rk a b → tmDefRankLt tt rk.toNat b

theorem ttGetFn_def_imp_ttGetRankedFn {tt : TermTrie} {n : Name} {a : Tp} {b : Tm}
    (h : ttGetFn tt n = .defn a b) : ∃ rk, ttGetRankedFn tt n = .defn rk a b := by
  induction tt generalizing n with
  | nil => cases h
  | node e rk l r ihl ihr =>
    cases n with
    | nil =>
      simp only [ttGetFn] at h
      subst h
      exact ⟨rk, rfl⟩
    | o n' => exact ihl h
    | i n' => exact ihr h

theorem tmMaxDefRank_le_of_lt {tt : TermTrie} {bound : Nat} {m : Tm}
    (h : tmDefRankLt tt bound m) : tmMaxDefRank tt m ≤ bound := by
  induction m with
  | db _ | prim _ => exact Nat.zero_le _
  | named n =>
    simp only [tmMaxDefRank]
    cases hr : ttGetRankedFn tt n with
    | absent | param _ => exact Nat.zero_le _
    | defn rk a b =>
      simp only
      have := h rk a b hr
      omega
  | app f x ihf ihx =>
    simp only [tmDefRankLt] at h
    simp only [tmMaxDefRank]
    exact Nat.max_le.mpr ⟨ihf h.1, ihx h.2⟩
  | lam _ b ih | all _ b ih | typeApp b _ ih | typeLam b ih | typeAll b ih =>
    exact ih h
  | imp p q ihp ihq =>
    simp only [tmDefRankLt] at h
    simp only [tmMaxDefRank]
    exact Nat.max_le.mpr ⟨ihp h.1, ihq h.2⟩

theorem tmDefRankLt_of_max_le {tt : TermTrie} {bound : Nat} {m : Tm}
    (h : tmMaxDefRank tt m ≤ bound) : tmDefRankLt tt bound m := by
  induction m with
  | db _ | prim _ => trivial
  | named n =>
    intro rk a b hr
    simp only [tmMaxDefRank, hr] at h
    omega
  | app f x ihf ihx =>
    simp only [tmMaxDefRank] at h
    exact ⟨ihf (le_trans (Nat.le_max_left _ _) h), ihx (le_trans (Nat.le_max_right _ _) h)⟩
  | lam _ b ih | all _ b ih | typeApp b _ ih | typeLam b ih | typeAll b ih =>
    exact ih h
  | imp p q ihp ihq =>
    simp only [tmMaxDefRank] at h
    exact ⟨ihp (le_trans (Nat.le_max_left _ _) h), ihq (le_trans (Nat.le_max_right _ _) h)⟩

theorem tmDefRankLt_mono {tt : TermTrie} {b1 b2 : Nat} (hle : b1 ≤ b2) {m : Tm}
    (h : tmDefRankLt tt b1 m) : tmDefRankLt tt b2 m :=
  tmDefRankLt_of_max_le (le_trans (tmMaxDefRank_le_of_lt h) hle)

/-- Whether a named symbol `target` occurs in `m`. -/
def tmMentions (target : Name) : Tm → Bool
  | .db _ | .prim _ => false
  | .named n => n == target
  | .app f x => tmMentions target f || tmMentions target x
  | .lam _ b | .all _ b | .typeApp b _ | .typeLam b | .typeAll b => tmMentions target b
  | .imp p q => tmMentions target p || tmMentions target q

theorem tmDefRankLt_ttPutFn {tt : TermTrie} {n : Name} {e : TermEntry} {rk : UNat}
    {bound : Nat} {m : Tm} (hno : tmMentions n m = false) (hm : tmDefRankLt tt bound m) :
    tmDefRankLt (ttPutFn tt n e rk) bound m := by
  induction m with
  | db _ | prim _ => trivial
  | named k =>
    intro rk' a b hr
    simp only [tmMentions, beq_eq_false_iff_ne] at hno
    rw [ttGetRankedFn_ttPutFn_ne tt (Ne.symm hno)] at hr
    exact hm rk' a b hr
  | app f x ihf ihx =>
    simp only [tmMentions, Bool.or_eq_false_iff] at hno
    exact ⟨ihf hno.1 hm.1, ihx hno.2 hm.2⟩
  | lam _ b ih | all _ b ih | typeApp b _ ih | typeLam b ih | typeAll b ih =>
    exact ih hno hm
  | imp p q ihp ihq =>
    simp only [tmMentions, Bool.or_eq_false_iff] at hno
    exact ⟨ihp hno.1 hm.1, ihq hno.2 hm.2⟩

theorem ttPutFn_preserves_rankedAcyclic {tt : TermTrie} (hacyc : RankedAcyclic tt)
    {n : Name} {e : TermEntry} {rk : UNat}
    (hno_old : ∀ k rk' a' b', ttGetRankedFn tt k = .defn rk' a' b' → tmMentions n b' = false)
    (hnew : ∀ a b, e = .defn a b → tmMentions n b = false ∧ tmDefRankLt tt rk.toNat b) :
    RankedAcyclic (ttPutFn tt n e rk) := by
  intro k rk' a' b' hr
  by_cases hkn : k = n
  · subst hkn
    rw [ttGetRankedFn_ttPutFn_eq] at hr
    cases e with
    | absent | param _ => simp [ttEntryRankedFn] at hr
    | defn a b =>
      simp only [ttEntryRankedFn, TermRanked.defn.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      have ⟨hno, hlt⟩ := hnew a b rfl
      exact tmDefRankLt_ttPutFn hno hlt
  · rw [ttGetRankedFn_ttPutFn_ne tt (Ne.symm hkn)] at hr
    exact tmDefRankLt_ttPutFn (hno_old k rk' a' b' hr) (hacyc k rk' a' b' hr)

/-- Every term fully delta-expands in a ranked-acyclic `TermTrie`. -/
theorem tmDeltaTT_exists_of_rankedAcyclic {tt : TermTrie} (hacyc : RankedAcyclic tt) (m : Tm) :
    ∃ d, TmDeltaTT tt m d := by
  have haux : ∀ k : Nat, ∀ u : Tm, tmMaxDefRank tt u ≤ k → ∃ d, TmDeltaTT tt u d := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro u hle
      induction u with
      | db i => exact ⟨.db i, .db⟩
      | prim i => exact ⟨.prim i, .prim⟩
      | named n =>
        cases he : ttGetFn tt n with
        | absent => exact ⟨.named n, .named (ttGet_iff.mpr he.symm) .absent⟩
        | param a => exact ⟨.named n, .named (ttGet_iff.mpr he.symm) .param⟩
        | defn a b =>
          obtain ⟨rk, hrk⟩ := ttGetFn_def_imp_ttGetRankedFn he
          simp only [tmMaxDefRank, hrk] at hle
          have hlt : rk.toNat < k := by omega
          have hblt : tmMaxDefRank tt b ≤ rk.toNat :=
            tmMaxDefRank_le_of_lt (hacyc n rk a b hrk)
          obtain ⟨d, hd⟩ := ih rk.toNat hlt b hblt
          exact ⟨d, .named (ttGet_iff.mpr he.symm) (.unfold hd)⟩
      | app f x ihf ihx =>
        simp only [tmMaxDefRank] at hle
        obtain ⟨df, hdf⟩ := ihf (le_trans (Nat.le_max_left _ _) hle)
        obtain ⟨dx, hdx⟩ := ihx (le_trans (Nat.le_max_right _ _) hle)
        exact ⟨.app df dx, .app hdf hdx⟩
      | lam a b ihb =>
        obtain ⟨db, hdb⟩ := ihb hle
        exact ⟨.lam a db, .lam hdb⟩
      | imp p q ihp ihq =>
        simp only [tmMaxDefRank] at hle
        obtain ⟨dp, hdp⟩ := ihp (le_trans (Nat.le_max_left _ _) hle)
        obtain ⟨dq, hdq⟩ := ihq (le_trans (Nat.le_max_right _ _) hle)
        exact ⟨.imp dp dq, .imp hdp hdq⟩
      | all a b ihb =>
        obtain ⟨db, hdb⟩ := ihb hle
        exact ⟨.all a db, .all hdb⟩
      | typeApp f a ihf =>
        obtain ⟨df, hdf⟩ := ihf hle
        exact ⟨.typeApp df a, .typeApp hdf⟩
      | typeLam b ihb =>
        obtain ⟨db, hdb⟩ := ihb hle
        exact ⟨.typeLam db, .typeLam hdb⟩
      | typeAll b ihb =>
        obtain ⟨db, hdb⟩ := ihb hle
        exact ⟨.typeAll db, .typeAll hdb⟩
  exact haux (tmMaxDefRank tt m) m (Nat.le_refl _)

/-! ## Section 2: `TmDown` / `TmTDown` completeness & `TmNf` on normal forms -/

theorem tpDown_exists_of_free_false (a : Tp) : ∀ (c : UNat),
    tpFree c.toNat a = false → ∃ r, TpDown c a r := by
  induction a with
  | var i =>
    intro c hf
    simp only [tpFree, beq_eq_false_iff_ne] at hf
    by_cases hlt : i.toNat < c.toNat
    · exact ⟨.var i, .varLt (natCmp_iff.mpr (by
        simp only [RuleModuleBindings.cmpOfOrdering, compare, compareOfLessAndEq, hlt, ↓reduceIte]))⟩
    · cases i with
      | z => simp [UNat.toNat_z] at hlt hf; omega
      | s j =>
        simp only [UNat.toNat_s] at hlt hf
        exact ⟨.var j, .varGt (natCmp_iff.mpr (by
          simp only [RuleModuleBindings.cmpOfOrdering, compare, compareOfLessAndEq, UNat.toNat_s,
            hlt, hf, ↓reduceIte]))⟩
  | prop => intro c _; exact ⟨.prop, .prop⟩
  | base i => intro c _; exact ⟨.base i, .base⟩
  | arr x y ihx ihy =>
    intro c hf
    simp only [tpFree, Bool.or_eq_false_iff] at hf
    obtain ⟨rx, hrx⟩ := ihx c hf.1
    obtain ⟨ry, hry⟩ := ihy c hf.2
    exact ⟨.arr rx ry, .arr hrx hry⟩
  | all b ih =>
    intro c hf
    obtain ⟨rb, hrb⟩ := ih (.s c) (by simpa [tpFree, UNat.toNat_s] using hf)
    exact ⟨.all rb, .all hrb⟩

theorem tmDown_exists_of_free_false (m : Tm) : ∀ (c : UNat),
    tmFree c.toNat m = false → ∃ r, TmDown c m r := by
  induction m with
  | db i =>
    intro c hf
    simp only [tmFree, beq_eq_false_iff_ne] at hf
    by_cases hlt : i.toNat < c.toNat
    · exact ⟨.db i, .dbLt (natCmp_iff.mpr (by
        simp only [RuleModuleBindings.cmpOfOrdering, compare, compareOfLessAndEq, hlt, ↓reduceIte]))⟩
    · cases i with
      | z => simp [UNat.toNat_z] at hlt hf; omega
      | s j =>
        simp only [UNat.toNat_s] at hlt hf
        exact ⟨.db j, .dbGt (natCmp_iff.mpr (by
          simp only [RuleModuleBindings.cmpOfOrdering, compare, compareOfLessAndEq, UNat.toNat_s,
            hlt, hf, ↓reduceIte]))⟩
  | named n => intro c _; exact ⟨.named n, .named⟩
  | prim i => intro c _; exact ⟨.prim i, .prim⟩
  | app f x ihf ihx =>
    intro c hf
    simp only [tmFree, Bool.or_eq_false_iff] at hf
    obtain ⟨rf, hrf⟩ := ihf c hf.1
    obtain ⟨rx, hrx⟩ := ihx c hf.2
    exact ⟨.app rf rx, .app hrf hrx⟩
  | lam a b ih =>
    intro c hf
    obtain ⟨rb, hrb⟩ := ih (.s c) (by simpa [tmFree, UNat.toNat_s] using hf)
    exact ⟨.lam a rb, .lam hrb⟩
  | imp p q ihp ihq =>
    intro c hf
    simp only [tmFree, Bool.or_eq_false_iff] at hf
    obtain ⟨rp, hrp⟩ := ihp c hf.1
    obtain ⟨rq, hrq⟩ := ihq c hf.2
    exact ⟨.imp rp rq, .imp hrp hrq⟩
  | all a b ih =>
    intro c hf
    obtain ⟨rb, hrb⟩ := ih (.s c) (by simpa [tmFree, UNat.toNat_s] using hf)
    exact ⟨.all a rb, .all hrb⟩
  | typeApp f a ih =>
    intro c hf
    obtain ⟨rf, hrf⟩ := ih c hf
    exact ⟨.typeApp rf a, .tapp hrf⟩
  | typeLam b ih =>
    intro c hf
    obtain ⟨rb, hrb⟩ := ih c hf
    exact ⟨.typeLam rb, .tlam hrb⟩
  | typeAll b ih =>
    intro c hf
    obtain ⟨rb, hrb⟩ := ih c hf
    exact ⟨.typeAll rb, .tall hrb⟩

theorem tmTDown_exists_of_tfree_false (m : Tm) : ∀ (c : UNat),
    tmTFree c.toNat m = false → ∃ r, TmTDown c m r := by
  induction m with
  | db i => intro c _; exact ⟨.db i, .db⟩
  | named n => intro c _; exact ⟨.named n, .named⟩
  | prim i => intro c _; exact ⟨.prim i, .prim⟩
  | app f x ihf ihx =>
    intro c hf
    simp only [tmTFree, Bool.or_eq_false_iff] at hf
    obtain ⟨rf, hrf⟩ := ihf c hf.1
    obtain ⟨rx, hrx⟩ := ihx c hf.2
    exact ⟨.app rf rx, .app hrf hrx⟩
  | lam a b ih =>
    intro c hf
    simp only [tmTFree, Bool.or_eq_false_iff] at hf
    obtain ⟨ra, hra⟩ := tpDown_exists_of_free_false a c hf.1
    obtain ⟨rb, hrb⟩ := ih c hf.2
    exact ⟨.lam ra rb, .lam hra hrb⟩
  | imp p q ihp ihq =>
    intro c hf
    simp only [tmTFree, Bool.or_eq_false_iff] at hf
    obtain ⟨rp, hrp⟩ := ihp c hf.1
    obtain ⟨rq, hrq⟩ := ihq c hf.2
    exact ⟨.imp rp rq, .imp hrp hrq⟩
  | all a b ih =>
    intro c hf
    simp only [tmTFree, Bool.or_eq_false_iff] at hf
    obtain ⟨ra, hra⟩ := tpDown_exists_of_free_false a c hf.1
    obtain ⟨rb, hrb⟩ := ih c hf.2
    exact ⟨.all ra rb, .all hra hrb⟩
  | typeApp f a ih =>
    intro c hf
    simp only [tmTFree, Bool.or_eq_false_iff] at hf
    obtain ⟨rf, hrf⟩ := ih c hf.1
    obtain ⟨ra, hra⟩ := tpDown_exists_of_free_false a c hf.2
    exact ⟨.typeApp rf ra, .tapp hrf hra⟩
  | typeLam b ih =>
    intro c hf
    obtain ⟨rb, hrb⟩ := ih (.s c) (by simpa [tmTFree, UNat.toNat_s] using hf)
    exact ⟨.typeLam rb, .tlam hrb⟩
  | typeAll b ih =>
    intro c hf
    obtain ⟨rb, hrb⟩ := ih (.s c) (by simpa [tmTFree, UNat.toNat_s] using hf)
    exact ⟨.typeAll rb, .tall hrb⟩

theorem nfLam_exists (a : Tp) (b : Tm) : ∃ r, NfLam a b r := by
  cases b with
  | app f x =>
    cases x with
    | db i =>
      cases i with
      | z =>
        cases hf : tmFree 0 f with
        | true =>
          exact ⟨.lam a (.app f (.db .z)), .app (.etaFree (tmFree_iff.mpr (by simp [hf])))⟩
        | false =>
          obtain ⟨r, hr⟩ := tmDown_exists_of_free_false f .z (by simpa [UNat.toNat_z] using hf)
          exact ⟨r, .app (.eta (tmFree_iff.mpr (by simp [hf])) hr)⟩
      | s j => exact ⟨_, .app .noDb⟩
    | named _ => exact ⟨_, .app .noNamed⟩
    | prim _ => exact ⟨_, .app .noPrim⟩
    | app _ _ => exact ⟨_, .app .noApp⟩
    | lam _ _ => exact ⟨_, .app .noLam⟩
    | imp _ _ => exact ⟨_, .app .noImp⟩
    | all _ _ => exact ⟨_, .app .noAll⟩
    | typeApp _ _ => exact ⟨_, .app .noTApp⟩
    | typeLam _ => exact ⟨_, .app .noTLam⟩
    | typeAll _ => exact ⟨_, .app .noTAll⟩
  | db _ => exact ⟨_, .db⟩
  | named _ => exact ⟨_, .named⟩
  | prim _ => exact ⟨_, .prim⟩
  | lam _ _ => exact ⟨_, .lam⟩
  | imp _ _ => exact ⟨_, .imp⟩
  | all _ _ => exact ⟨_, .all⟩
  | typeApp _ _ => exact ⟨_, .typeApp⟩
  | typeLam _ => exact ⟨_, .typeLam⟩
  | typeAll _ => exact ⟨_, .typeAll⟩

theorem nfTLam_exists (b : Tm) : ∃ r, NfTLam b r := by
  cases b with
  | typeApp f a =>
    cases a with
    | var i =>
      cases i with
      | z =>
        cases hf : tmTFree 0 f with
        | true =>
          exact ⟨.typeLam (.typeApp f (.var .z)),
            .typeApp (.tetaFree (tmTFree_iff.mpr (by simp [hf])))⟩
        | false =>
          obtain ⟨r, hr⟩ := tmTDown_exists_of_tfree_false f .z (by simpa [UNat.toNat_z] using hf)
          exact ⟨r, .typeApp (.teta (tmTFree_iff.mpr (by simp [hf])) hr)⟩
      | s j => exact ⟨_, .typeApp .noVar⟩
    | prop => exact ⟨_, .typeApp .noProp⟩
    | base _ => exact ⟨_, .typeApp .noBase⟩
    | arr _ _ => exact ⟨_, .typeApp .noArr⟩
    | all _ => exact ⟨_, .typeApp .noAll⟩
  | db _ => exact ⟨_, .db⟩
  | named _ => exact ⟨_, .named⟩
  | prim _ => exact ⟨_, .prim⟩
  | app _ _ => exact ⟨_, .app⟩
  | lam _ _ => exact ⟨_, .lam⟩
  | imp _ _ => exact ⟨_, .imp⟩
  | all _ _ => exact ⟨_, .all⟩
  | typeLam _ => exact ⟨_, .typeLam⟩
  | typeAll _ => exact ⟨_, .typeAll⟩

/-- Every beta-normal eta-free term is a fixed point of `TmNf`. -/
theorem tmNf_of_betaNormal_etaFree {m : Tm}
    (hb : isBetaNormal m = true) (he : isEtaFree m = true) : TmNf m m := by
  induction m with
  | db _ => exact .db
  | named _ => exact .named
  | prim _ => exact .prim
  | app f x ihf ihx =>
    have ⟨hbf, hbx⟩ := isBetaNormal_app_left hb
    simp only [isEtaFree, Bool.and_eq_true] at he
    have hf := ihf hbf he.1
    have hx := ihx hbx he.2
    cases f with
    | lam _ _ => simp [isBetaNormal] at hb
    | db _ => exact .app hf hx .db
    | named _ => exact .app hf hx .named
    | prim _ => exact .app hf hx .prim
    | app _ _ => exact .app hf hx .app
    | imp _ _ => exact .app hf hx .imp
    | all _ _ => exact .app hf hx .all
    | typeApp _ _ => exact .app hf hx .typeApp
    | typeLam _ => exact .app hf hx .typeLam
    | typeAll _ => exact .app hf hx .typeAll
  | lam a b ih =>
    have hbb : isBetaNormal b = true := hb
    have hbe := isEtaFree_lam_body he
    have hnf := ih hbb hbe
    cases b with
    | app f x =>
      cases x with
      | db i =>
        cases i with
        | z =>
          simp only [isEtaFree, Bool.and_eq_true] at he
          exact .lam hnf (.app (.etaFree (tmFree_iff.mpr (by simp [he.1]))))
        | s _ => exact .lam hnf (.app .noDb)
      | named _ => exact .lam hnf (.app .noNamed)
      | prim _ => exact .lam hnf (.app .noPrim)
      | app _ _ => exact .lam hnf (.app .noApp)
      | lam _ _ => exact .lam hnf (.app .noLam)
      | imp _ _ => exact .lam hnf (.app .noImp)
      | all _ _ => exact .lam hnf (.app .noAll)
      | typeApp _ _ => exact .lam hnf (.app .noTApp)
      | typeLam _ => exact .lam hnf (.app .noTLam)
      | typeAll _ => exact .lam hnf (.app .noTAll)
    | db _ => exact .lam hnf .db
    | named _ => exact .lam hnf .named
    | prim _ => exact .lam hnf .prim
    | lam _ _ => exact .lam hnf .lam
    | imp _ _ => exact .lam hnf .imp
    | all _ _ => exact .lam hnf .all
    | typeApp _ _ => exact .lam hnf .typeApp
    | typeLam _ => exact .lam hnf .typeLam
    | typeAll _ => exact .lam hnf .typeAll
  | imp p q ihp ihq =>
    simp only [isBetaNormal, Bool.and_eq_true] at hb
    simp only [isEtaFree, Bool.and_eq_true] at he
    exact .imp (ihp hb.1 he.1) (ihq hb.2 he.2)
  | all a b ih => exact .all (ih hb he)
  | typeApp f a ih =>
    have hbf := isBetaNormal_typeApp_left hb
    have hf := ih hbf he
    cases f with
    | typeLam _ => simp [isBetaNormal] at hb
    | db _ => exact .typeApp hf .db
    | named _ => exact .typeApp hf .named
    | prim _ => exact .typeApp hf .prim
    | app _ _ => exact .typeApp hf .app
    | lam _ _ => exact .typeApp hf .lam
    | imp _ _ => exact .typeApp hf .imp
    | all _ _ => exact .typeApp hf .all
    | typeApp _ _ => exact .typeApp hf .typeApp
    | typeAll _ => exact .typeApp hf .typeAll
  | typeLam b ih =>
    have hbb : isBetaNormal b = true := hb
    have hbe := isEtaFree_typeLam_body he
    have hnf := ih hbb hbe
    cases b with
    | typeApp f a =>
      cases a with
      | var i =>
        cases i with
        | z =>
          simp only [isEtaFree, Bool.and_eq_true] at he
          exact .typeLam hnf (.typeApp (.tetaFree (tmTFree_iff.mpr (by simp [he.1]))))
        | s _ => exact .typeLam hnf (.typeApp .noVar)
      | prop => exact .typeLam hnf (.typeApp .noProp)
      | base _ => exact .typeLam hnf (.typeApp .noBase)
      | arr _ _ => exact .typeLam hnf (.typeApp .noArr)
      | all _ => exact .typeLam hnf (.typeApp .noAll)
    | db _ => exact .typeLam hnf .db
    | named _ => exact .typeLam hnf .named
    | prim _ => exact .typeLam hnf .prim
    | app _ _ => exact .typeLam hnf .app
    | lam _ _ => exact .typeLam hnf .lam
    | imp _ _ => exact .typeLam hnf .imp
    | all _ _ => exact .typeLam hnf .all
    | typeLam _ => exact .typeLam hnf .typeLam
    | typeAll _ => exact .typeLam hnf .typeAll
  | typeAll b ih => exact .typeAll (ih hb he)

/-! ## Section 3: Polymorphic Megalodon → intrinsically-typed HOL translation -/

/-- Structural AST size of a `Tm`. -/
def tmSize : Tm → Nat
  | .db _ | .named _ | .prim _ => 1
  | .app f x => tmSize f + tmSize x + 1
  | .lam _ b | .all _ b | .typeApp b _ | .typeLam b | .typeAll b => tmSize b + 1
  | .imp p q => tmSize p + tmSize q + 1

/-- Number of `Tp.all` binders along the right spine of a type. -/
def tpAllDepth : Tp → Nat
  | .var _ | .prop | .base _ => 0
  | .arr _ b => tpAllDepth b
  | .all b => tpAllDepth b + 1

theorem tpAllDepth_eq_zero_of_plain {a : Tp} (hp : tpPlainShape a = true) : tpAllDepth a = 0 := by
  induction a with
  | var _ | prop | base _ => rfl
  | arr _ y _ ihy =>
    simp only [tpPlainShape, Bool.and_eq_true] at hp
    exact ihy hp.2
  | all _ => simp [tpPlainShape] at hp

theorem tpAllDepth_tpShift (c k : Nat) (a : Tp) : tpAllDepth (tpShift c k a) = tpAllDepth a := by
  induction a generalizing c with
  | var _ => simp only [tpShift]; split <;> rfl
  | prop | base _ => rfl
  | arr _ y _ ihy => exact ihy c
  | all b ih => simp only [tpShift, tpAllDepth, ih]

theorem tpAllDepth_tpInst (d : Nat) {u : Tp} (hu : tpPlainShape u = true) (a : Tp) :
    tpAllDepth (tpInst d u a) = tpAllDepth a := by
  induction a generalizing d with
  | var _ =>
    simp only [tpInst]
    split
    · rfl
    · split
      · exact tpAllDepth_eq_zero_of_plain (by rw [tpPlainShape_shift]; exact hu)
      · rfl
  | prop | base _ => rfl
  | arr _ y _ ihy => exact ihy d
  | all b ih => simp only [tpInst, tpAllDepth, ih]

/-- Constant signature for the HOL target: one dummy constant at every HOL type. -/
abbrev MegConst : Ty UNat → Type := fun _ => Unit

/-- Default stream of HOL types used for unfilled `Tp.all` binders. -/
def defaultArgs : Nat → Ty UNat := fun _ => .prop

/-- Prepend a HOL type onto a type-variable valuation or pending type-argument stream. -/
def tCons (t : Ty UNat) (θ : Nat → Ty UNat) : Nat → Ty UNat
  | 0 => t
  | n + 1 => θ n

/-- Tail of a type-variable valuation or pending type-argument stream. -/
def tTail (θ : Nat → Ty UNat) : Nat → Ty UNat := fun n => θ (n + 1)

/-- Drop `k` positions starting at `c` (corresponding to `tpShift c k`). -/
def tDrop (c k : Nat) (θ : Nat → Ty UNat) : Nat → Ty UNat :=
  fun n => if n < c then θ n else θ (n + k)

/-- Insert `t` at index `d` (corresponding to `tpInst d u`). -/
def tInsert (d : Nat) (t : Ty UNat) (θ : Nat → Ty UNat) : Nat → Ty UNat :=
  fun n => if n < d then θ n else if n = d then t else θ (n - 1)

@[simp] theorem tCons_zero (t : Ty UNat) (θ : Nat → Ty UNat) : tCons t θ 0 = t := rfl
@[simp] theorem tCons_succ (t : Ty UNat) (θ : Nat → Ty UNat) (n : Nat) :
    tCons t θ (n + 1) = θ n := rfl
@[simp] theorem tTail_tCons (t : Ty UNat) (θ : Nat → Ty UNat) : tTail (tCons t θ) = θ := rfl

theorem tCons_head_tail (α : Nat → Ty UNat) : tCons (α 0) (tTail α) = α := by
  funext n; cases n <;> rfl

theorem tDrop_zero_zero (θ : Nat → Ty UNat) : tDrop 0 0 θ = θ := by
  funext n; simp [tDrop]

theorem tDrop_zero_one_tCons (t : Ty UNat) (θ : Nat → Ty UNat) :
    tDrop 0 1 (tCons t θ) = θ := by
  funext n; simp [tDrop, tCons]

theorem tDrop_succ_tCons (c k : Nat) (t : Ty UNat) (θ : Nat → Ty UNat) :
    tDrop (c + 1) k (tCons t θ) = tCons t (tDrop c k θ) := by
  funext n
  cases n with
  | zero => simp [tDrop, tCons]
  | succ m =>
    simp only [tDrop, tCons]
    by_cases h1 : m < c
    · have h1' : m + 1 < c + 1 := by omega
      simp [h1, h1']
    · have h1' : ¬ m + 1 < c + 1 := by omega
      have hadd : m + 1 + k = (m + k) + 1 := by omega
      simp only [h1, h1', ↓reduceIte, hadd]

theorem tInsert_zero (t : Ty UNat) (θ : Nat → Ty UNat) :
    tInsert 0 t θ = tCons t θ := by
  funext n; cases n <;> simp [tInsert, tCons]

theorem tInsert_succ_tCons (d : Nat) (t s : Ty UNat) (θ : Nat → Ty UNat) :
    tInsert (d + 1) t (tCons s θ) = tCons s (tInsert d t θ) := by
  funext n
  cases n with
  | zero => simp [tInsert, tCons]
  | succ m =>
    simp only [tInsert, tCons]
    by_cases h1 : m < d
    · have h1' : m + 1 < d + 1 := by omega
      simp [h1, h1']
    · by_cases h2 : m = d
      · subst h2; simp
      · have h1' : ¬ m + 1 < d + 1 := by omega
        have h2' : ¬ m + 1 = d + 1 := by omega
        have hpos : m - 1 + 1 = m := by omega
        simp only [h1, h2, h1', h2', ↓reduceIte, Nat.add_sub_cancel]
        rw [← hpos]; rfl

/-- Translate a Megalodon type `Tp` to a monomorphic `HOL.Ty UNat`. -/
def toHolTp (θ α : Nat → Ty UNat) : Tp → Ty UNat
  | .var i => θ i.toNat
  | .prop => .prop
  | .base i => .base i
  | .arr a b => .arr (toHolTp θ defaultArgs a) (toHolTp θ α b)
  | .all b => toHolTp (tCons (α 0) θ) (tTail α) b

theorem toHolTp_agreeOn (θ α β : Nat → Ty UNat) (a : Tp)
    (h : ∀ k, k < tpAllDepth a → α k = β k) :
    toHolTp θ α a = toHolTp θ β a := by
  induction a generalizing θ α β with
  | var _ | prop | base _ => rfl
  | arr x y _ ihy =>
    simp only [toHolTp]
    rw [ihy θ α β h]
  | all b ih =>
    simp only [toHolTp]
    have h0 : α 0 = β 0 := h 0 (by simp [tpAllDepth])
    rw [h0]
    exact ih (tCons (β 0) θ) (tTail α) (tTail β) (fun k hk =>
      h (k + 1) (by simp only [tpAllDepth]; omega))

theorem toHolTp_plain (θ α β : Nat → Ty UNat) {a : Tp} (hp : tpPlainShape a = true) :
    toHolTp θ α a = toHolTp θ β a :=
  toHolTp_agreeOn θ α β a (fun k hk => by rw [tpAllDepth_eq_zero_of_plain hp] at hk; omega)

theorem toHolTp_tpShift (c k : Nat) (θ α : Nat → Ty UNat) (a : Tp) :
    toHolTp θ α (tpShift c k a) = toHolTp (tDrop c k θ) α a := by
  induction a generalizing c θ α with
  | var i =>
    simp only [tpShift, toHolTp, tDrop]
    split
    · rfl
    · rw [UNat.toNat_ofNat, Nat.add_comm]
  | prop | base _ => rfl
  | arr x y ihx ihy => simp [tpShift, toHolTp, ihx, ihy]
  | all b ih =>
    simp only [tpShift, toHolTp]
    rw [ih, tDrop_succ_tCons]

theorem toHolTp_tpInst (d : Nat) {u : Tp} (hu : tpPlainShape u = true)
    (θ α : Nat → Ty UNat) (a : Tp) :
    toHolTp θ α (tpInst d u a) =
      toHolTp (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) α a := by
  induction a generalizing d θ α with
  | var i =>
    simp only [tpInst, toHolTp, tInsert]
    split
    · rfl
    · split
      · rw [toHolTp_plain θ α defaultArgs (by rw [tpPlainShape_shift]; exact hu),
            toHolTp_tpShift]
      · simp only [toHolTp, UNat.toNat_ofNat]
  | prop | base _ => rfl
  | arr x y ihx ihy => simp [tpInst, toHolTp, ihx, ihy]
  | all b ih =>
    simp only [tpInst, toHolTp]
    rw [ih (d + 1) (tCons (α 0) θ) (tTail α)]
    have hdrop : tDrop 0 (d + 1) (tCons (α 0) θ) = tDrop 0 d θ := by
      funext n; simp [tDrop, tCons]
    rw [hdrop, tInsert_succ_tCons]

theorem toHolTp_tpInst0 {u : Tp} (hu : tpPlainShape u = true)
    (θ α : Nat → Ty UNat) (a : Tp) :
    toHolTp θ α (tpInst 0 u a) = toHolTp (tCons (toHolTp θ defaultArgs u) θ) α a := by
  have h := toHolTp_tpInst 0 hu θ α a
  rw [tDrop_zero_zero, tInsert_zero] at h
  exact h

theorem tpPlainShape_tpInst_eq (d : Nat) {u : Tp} (hu : tpPlainShape u = true) (a : Tp) :
    tpPlainShape (tpInst d u a) = tpPlainShape a := by
  induction a generalizing d with
  | var i =>
    simp only [tpInst, tpPlainShape]
    split
    · rfl
    · split
      · rw [tpPlainShape_shift]; exact hu
      · rfl
  | prop | base _ => rfl
  | arr x y ihx ihy => simp [tpInst, tpPlainShape, ihx, ihy]
  | all _ => rfl

/-- Translate a Megalodon typing context `TpList` to a `HOL.Mettapedia.Logic.HOL.Ctx UNat`. -/
def toHolCtx (θ : Nat → Ty UNat) : TpList → Mettapedia.Logic.HOL.Ctx UNat
  | .nil => []
  | .cons a rest => toHolTp θ defaultArgs a :: toHolCtx θ rest

theorem tpsAppend_nil (ts : TpList) : tpsAppendFn ts .nil = ts := by
  induction ts with
  | nil => rfl
  | cons a rest ih => simp [tpsAppendFn, ih]

theorem toHolCtx_tshift (c k : Nat) (θ : Nat → Ty UNat) (ts : TpList) :
    toHolCtx θ (tpsTShiftFn c k ts) = toHolCtx (tDrop c k θ) ts := by
  induction ts with
  | nil => rfl
  | cons a rest ih => simp [tpsTShiftFn, toHolCtx, toHolTp_tpShift, ih]

theorem toHolCtx_tinst (d : Nat) {u : Tp} (hu : tpPlainShape u = true)
    (θ : Nat → Ty UNat) (ts : TpList) :
    toHolCtx θ (tpsTInstFn d u ts) =
      toHolCtx (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) ts := by
  induction ts with
  | nil => rfl
  | cons a rest ih => simp [tpsTInstFn, toHolCtx, toHolTp_tpInst d hu, ih]

/-- Lookup a de Bruijn index in `toHolCtx`. -/
def toHolVar (θ : Nat → Ty UNat) :
    (ts : TpList) → (i : UNat) → (a : Tp) → tpsNthFn ts i.toNat = some a →
    Var (toHolCtx θ ts) (toHolTp θ defaultArgs a)
  | .nil, _, _, h => by cases h
  | .cons b rest, .z, a, h => by
    simp only [UNat.toNat_z, tpsNthFn, Option.some.injEq] at h
    subst h
    exact .vz
  | .cons b rest, .s j, a, h => by
    simp only [UNat.toNat_s, tpsNthFn] at h
    exact .vs (toHolVar θ rest j a h)

private theorem toHolVar_congr (θ : Nat → Ty UNat) (ts : TpList) {i j : UNat} (hij : i = j)
    (a : Tp) (h1 : tpsNthFn ts i.toNat = some a) (h2 : tpsNthFn ts j.toNat = some a) :
    toHolVar θ ts i a h1 = toHolVar θ ts j a h2 := by
  subst hij; rfl

private theorem var_vz_heq {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat}
    (hΓ : Γ₁ = Γ₂) (hτ : τ₁ = τ₂) :
    HEq (Var.vz : Var (τ₁ :: Γ₁) τ₁) (Var.vz : Var (τ₂ :: Γ₂) τ₂) := by
  subst hΓ; subst hτ; rfl

private theorem var_vs_heq {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {σ₁ σ₂ τ₁ τ₂ : Ty UNat}
    (hΓ : Γ₁ = Γ₂) (hσ : σ₁ = σ₂) (hτ : τ₁ = τ₂)
    {v₁ : Var Γ₁ τ₁} {v₂ : Var Γ₂ τ₂} (hv : HEq v₁ v₂) :
    HEq (Var.vs (σ := σ₁) v₁) (Var.vs (σ := σ₂) v₂) := by
  subst hΓ; subst hσ; subst hτ; cases eq_of_heq hv; rfl

/-- Computable type inference matching `TmPlainInfer`. -/
def inferTpFn (env : TermEnv) : TpList → Tm → Option Tp
  | ts, .db i => tpsNthFn ts i.toNat
  | _, .prim i =>
    match primsNthFn env.ps i.toNat with
    | .some a => some a
    | .none => none
  | _, .named n =>
    match ttGetFn env.tt n with
    | .param a => some a
    | .defn a _ => some a
    | .absent => none
  | ts, .app f _ =>
    match inferTpFn env ts f with
    | some (.arr _ b) => some b
    | _ => none
  | ts, .typeApp f a =>
    match inferTpFn env ts f with
    | some (.all b) => some (tpInst 0 a b)
    | _ => none
  | ts, .lam a b => (inferTpFn env (.cons a ts) b).map (Tp.arr a)
  | ts, .typeLam b => (inferTpFn env (tpsShift1Fn ts) b).map Tp.all
  | _, .imp _ _ => some .prop
  | _, .all _ _ => some .prop
  | _, .typeAll _ => none

def getArrDomain : Option Tp → Option Tp
  | some (.arr a _) => some a
  | _ => none

def getAllBody : Option Tp → Option Tp
  | some (.all b) => some b
  | _ => none

theorem inferTpFn_eq_of_plainInfer {env : TermEnv} {ts : TpList} {m : Tm} {ty : Tp}
    (h : TmPlainInfer env ts m ty) : inferTpFn env ts m = some ty := by
  induction h with
  | db hn => exact hn
  | prim hp => simp [inferTpFn, hp]
  | named hg hi =>
    cases hi <;> simp [inferTpFn, hg]
  | app _ _ ihf _ => simp [inferTpFn, ihf]
  | typeApp _ _ ih => simp [inferTpFn, ih]
  | lam _ _ ih => simp [inferTpFn, ih]
  | typeLam _ ih => simp [inferTpFn, ih]
  | imp _ _ _ _ => rfl
  | all _ _ _ => rfl

theorem tmPlainInfer_unique {env : TermEnv} {ts : TpList} {m : Tm} {t1 t2 : Tp}
    (h1 : TmPlainInfer env ts m t1) (h2 : TmPlainInfer env ts m t2) : t1 = t2 :=
  Option.some.inj ((inferTpFn_eq_of_plainInfer h1).symm.trans (inferTpFn_eq_of_plainInfer h2))

/-- Type cast on `HOL.Term` along a propositional equality of target types. -/
def castTy {Γ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat} (h : τ₁ = τ₂)
    (t : Term MegConst Γ τ₁) : Term MegConst Γ τ₂ := h ▸ t

@[simp] theorem castTy_rfl {Γ : Mettapedia.Logic.HOL.Ctx UNat} {τ : Ty UNat} (t : Term MegConst Γ τ) :
    castTy rfl t = t := rfl

theorem castTy_heq {Γ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat} (h : τ₁ = τ₂) (t : Term MegConst Γ τ₁) :
    HEq (castTy h t) t := by cases h; rfl

theorem rename_castTy {Γ Δ : Mettapedia.Logic.HOL.Ctx UNat} (ρ : Rename UNat Γ Δ)
    {τ₁ τ₂ : Ty UNat} (h : τ₁ = τ₂) (t : Term MegConst Γ τ₁) :
    rename ρ (castTy h t) = castTy h (rename ρ t) := by cases h; rfl

theorem subst_castTy {Γ Δ : Mettapedia.Logic.HOL.Ctx UNat} (σ : Subst MegConst Γ Δ)
    {τ₁ τ₂ : Ty UNat} (h : τ₁ = τ₂) (t : Term MegConst Γ τ₁) :
    subst σ (castTy h t) = castTy h (subst σ t) := by cases h; rfl

theorem betaEtaStar_castTy {Γ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat} (h : τ₁ = τ₂)
    {s t : Term MegConst Γ τ₁} (hs : BetaEtaStar s t) :
    BetaEtaStar (castTy h s) (castTy h t) := by cases h; exact hs

/-- Empty-context renaming into any context `Γ`. -/
def emptyRename (Γ : Mettapedia.Logic.HOL.Ctx UNat) : Rename UNat [] Γ := fun v => by cases v

/-- Weaken a closed HOL term (in empty context) into an arbitrary context `Γ`. -/
def weakenNil {Γ : Mettapedia.Logic.HOL.Ctx UNat} {τ : Ty UNat} (t : Term MegConst [] τ) : Term MegConst Γ τ :=
  rename (emptyRename Γ) t

theorem rename_weakenNil {Γ Δ : Mettapedia.Logic.HOL.Ctx UNat} (ρ : Rename UNat Γ Δ) {τ : Ty UNat}
    (t : Term MegConst [] τ) :
    rename ρ (weakenNil t) = weakenNil t := by
  unfold weakenNil
  rw [rename_comp]
  exact rename_ext (fun v => by cases v) t

theorem subst_weakenNil {Γ Δ : Mettapedia.Logic.HOL.Ctx UNat} (σ : Subst MegConst Γ Δ) {τ : Ty UNat}
    (t : Term MegConst [] τ) :
    subst σ (weakenNil t) = weakenNil t := by
  unfold weakenNil
  rw [subst_rename]
  have hsub : subst (fun {τ₀} (v : Var [] τ₀) => Term.var (emptyRename Δ v)) t =
      rename (emptyRename Δ) t := by
    have := subst_rename (σs := Subst.id (Const := MegConst) (Γ := Δ)) (emptyRename Δ) t
    simpa [subst_id, Subst.id] using this.symm
  rw [← hsub]
  exact subst_ext (fun v => by cases v) t

theorem weakenNil_heq {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat}
    (hΓ : Γ₁ = Γ₂) (hτ : τ₁ = τ₂)
    {t₁ : Term MegConst [] τ₁} {t₂ : Term MegConst [] τ₂} (ht : HEq t₁ t₂) :
    HEq (weakenNil (Γ := Γ₁) t₁) (weakenNil (Γ := Γ₂) t₂) := by
  subst hΓ; subst hτ; cases eq_of_heq ht; rfl

/-- Translate a `tmBindClosed` well-typed Megalodon term into an intrinsically-typed `HOL.Term`. -/
def toHolTm (env : TermEnv) (θ α : Nat → Ty UNat) :
    (ts : TpList) → (m : Tm) → (ty : Tp) →
    tmBindClosed m = true → TmPlainInfer env ts m ty →
    Term MegConst (toHolCtx θ ts) (toHolTp θ α ty)
  | ts, .db i, ty, _, hi =>
    if hp : tpPlainShape ty = true then
      have hn : tpsNthFn ts i.toNat = some ty := by cases hi with | db h => exact h
      castTy (toHolTp_plain θ defaultArgs α hp) (.var (toHolVar θ ts i ty hn))
    else
      .const ()
  | _, .prim _, _, _, _ => .const ()
  | _, .named _, _, _, _ => .const ()
  | ts, .app f x, ty, hbc, hi =>
    match hdom : getArrDomain (inferTpFn env ts f) with
    | some a =>
      have hbc' : tmBindClosed f = true ∧ tmBindClosed x = true := by
        simpa [tmBindClosed, Bool.and_eq_true] using hbc
      have hpair : TmPlainInfer env ts f (.arr a ty) ∧ TmPlainInfer env ts x a := by
        cases hi with
        | @app _ _ _ a' _ hf hx =>
          have h1 := inferTpFn_eq_of_plainInfer hf
          rw [h1] at hdom
          simp only [getArrDomain, Option.some.injEq] at hdom
          subst hdom
          exact ⟨hf, hx⟩
      .app (toHolTm env θ α ts f (.arr a ty) hbc'.1 hpair.1)
           (toHolTm env θ defaultArgs ts x a hbc'.2 hpair.2)
    | none =>
      False.elim (by
        cases hi with
        | app hf _ =>
          have h1 := inferTpFn_eq_of_plainInfer hf
          rw [h1] at hdom; simp [getArrDomain] at hdom)
  | ts, .lam a b, ty, hbc, hi =>
    match ty with
    | .arr a' c =>
      have hb : TmPlainInfer env (.cons a' ts) b c := by
        cases hi with | lam _ hb => exact hb
      .lam (toHolTm env θ α (.cons a' ts) b c hbc hb)
    | .var _ | .prop | .base _ | .all _ => False.elim (by cases hi)
  | ts, .imp p q, ty, hbc, hi =>
    match ty with
    | .prop =>
      have hbc' : tmBindClosed p = true ∧ tmBindClosed q = true := by
        simpa [tmBindClosed, Bool.and_eq_true] using hbc
      have hpair : TmPlainInfer env ts p .prop ∧ TmPlainInfer env ts q .prop := by
        cases hi with | imp hp hq => exact ⟨hp, hq⟩
      .imp (toHolTm env θ defaultArgs ts p .prop hbc'.1 hpair.1)
           (toHolTm env θ defaultArgs ts q .prop hbc'.2 hpair.2)
    | .var _ | .base _ | .arr _ _ | .all _ => False.elim (by cases hi)
  | ts, .all a b, ty, hbc, hi =>
    match ty with
    | .prop =>
      have hb : TmPlainInfer env (.cons a ts) b .prop := by
        cases hi with | all _ hb => exact hb
      .all (toHolTm env θ defaultArgs (.cons a ts) b .prop hbc hb)
    | .var _ | .base _ | .arr _ _ | .all _ => False.elim (by cases hi)
  | ts, .typeApp f a, ty, hbc, hi =>
    match hbody : getAllBody (inferTpFn env ts f) with
    | some b =>
      have hinfo : tpPlainShape a = true ∧ TmPlainInfer env ts f (.all b) ∧ ty = tpInst 0 a b := by
        cases hi with
        | @typeApp _ _ _ b' ha hf =>
          have h1 := inferTpFn_eq_of_plainInfer hf
          rw [h1] at hbody
          simp only [getAllBody, Option.some.injEq] at hbody
          subst hbody
          exact ⟨ha, hf, rfl⟩
      have hty : toHolTp θ (tCons (toHolTp θ defaultArgs a) α) (.all b) = toHolTp θ α ty := by
        rw [hinfo.2.2, toHolTp_tpInst0 hinfo.1]
        rfl
      castTy hty (toHolTm env θ (tCons (toHolTp θ defaultArgs a) α) ts f (.all b) hbc hinfo.2.1)
    | none =>
      False.elim (by
        cases hi with
        | typeApp _ hf =>
          have h1 := inferTpFn_eq_of_plainInfer hf
          rw [h1] at hbody; simp [getAllBody] at hbody)
  | ts, .typeLam b, ty, hbc, hi =>
    match ty with
    | .all c =>
      have hbc' : tmFv b = 0 ∧ tmBindClosed b = true := by
        simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
      have hb0 : TmPlainInfer env .nil b c := by
        cases hi with | typeLam hb => exact tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
      weakenNil (toHolTm env (tCons (α 0) θ) (tTail α) .nil b c hbc'.2 hb0)
    | .var _ | .prop | .base _ | .arr _ _ => False.elim (by cases hi)
  | _, .typeAll _, _, _, hi => False.elim (by cases hi)

/-! ### Unfolding equations & stream-irrelevance for `toHolTm` -/

theorem toHolTm_app {env : TermEnv} (θ α : Nat → Ty UNat) {ts : TpList} {f x : Tm} {a ty : Tp}
    (hbc : tmBindClosed (.app f x) = true) (hbc_f : tmBindClosed f = true)
    (hbc_x : tmBindClosed x = true)
    (hi : TmPlainInfer env ts (.app f x) ty)
    (hf : TmPlainInfer env ts f (.arr a ty)) (hx : TmPlainInfer env ts x a) :
    toHolTm env θ α ts (.app f x) ty hbc hi =
      .app (toHolTm env θ α ts f (.arr a ty) hbc_f hf)
           (toHolTm env θ defaultArgs ts x a hbc_x hx) := by
  conv_lhs => unfold toHolTm
  have hinf := inferTpFn_eq_of_plainInfer hf
  split
  · next a' heq =>
    rw [hinf] at heq
    simp only [getArrDomain, Option.some.injEq] at heq
    subst heq; rfl
  · next heq =>
    rw [hinf] at heq; simp [getArrDomain] at heq

theorem toHolTm_lam {env : TermEnv} (θ α : Nat → Ty UNat) {ts : TpList} {a b : Tp} {m : Tm}
    (hbc : tmBindClosed (.lam a m) = true) (hi : TmPlainInfer env ts (.lam a m) (.arr a b))
    (hm : TmPlainInfer env (.cons a ts) m b) :
    toHolTm env θ α ts (.lam a m) (.arr a b) hbc hi =
      .lam (toHolTm env θ α (.cons a ts) m b hbc hm) := rfl

theorem toHolTm_imp {env : TermEnv} (θ α : Nat → Ty UNat) {ts : TpList} {p q : Tm}
    (hbc : tmBindClosed (.imp p q) = true) (hbc_p : tmBindClosed p = true)
    (hbc_q : tmBindClosed q = true)
    (hi : TmPlainInfer env ts (.imp p q) .prop)
    (hp : TmPlainInfer env ts p .prop) (hq : TmPlainInfer env ts q .prop) :
    toHolTm env θ α ts (.imp p q) .prop hbc hi =
      .imp (toHolTm env θ defaultArgs ts p .prop hbc_p hp)
           (toHolTm env θ defaultArgs ts q .prop hbc_q hq) := rfl

theorem toHolTm_all {env : TermEnv} (θ α : Nat → Ty UNat) {ts : TpList} {a : Tp} {m : Tm}
    (hbc : tmBindClosed (.all a m) = true) (hi : TmPlainInfer env ts (.all a m) .prop)
    (hm : TmPlainInfer env (.cons a ts) m .prop) :
    toHolTm env θ α ts (.all a m) .prop hbc hi =
      .all (toHolTm env θ defaultArgs (.cons a ts) m .prop hbc hm) := rfl

theorem toHolTm_typeApp {env : TermEnv} (θ α : Nat → Ty UNat) {ts : TpList}
    {f : Tm} {a b : Tp}
    (hbc : tmBindClosed (.typeApp f a) = true)
    (ha : tpPlainShape a = true)
    (hi : TmPlainInfer env ts (.typeApp f a) (tpInst 0 a b))
    (hf : TmPlainInfer env ts f (.all b)) :
    toHolTm env θ α ts (.typeApp f a) (tpInst 0 a b) hbc hi =
      castTy (by rw [toHolTp_tpInst0 ha]; rfl)
        (toHolTm env θ (tCons (toHolTp θ defaultArgs a) α) ts f (.all b) hbc hf) := by
  conv_lhs => unfold toHolTm
  have hinf := inferTpFn_eq_of_plainInfer hf
  split
  · next b' heq =>
    rw [hinf] at heq
    simp only [getAllBody, Option.some.injEq] at heq
    subst heq; rfl
  · next heq =>
    rw [hinf] at heq; simp [getAllBody] at heq

theorem toHolTm_typeLam {env : TermEnv} (θ α : Nat → Ty UNat) {ts : TpList}
    {b : Tm} {c : Tp}
    (hbc : tmBindClosed (.typeLam b) = true) (hbc_b : tmBindClosed b = true)
    (hi : TmPlainInfer env ts (.typeLam b) (.all c))
    (hb0 : TmPlainInfer env .nil b c) :
    toHolTm env θ α ts (.typeLam b) (.all c) hbc hi =
      weakenNil (toHolTm env (tCons (α 0) θ) (tTail α) .nil b c hbc_b hb0) := rfl

private theorem toHolTm_ty_heq {env : TermEnv} (θ α : Nat → Ty UNat) {ts : TpList}
    {m : Tm} {ty₁ ty₂ : Tp} (h : ty₁ = ty₂)
    (hbc : tmBindClosed m = true) (h1 : TmPlainInfer env ts m ty₁) (h2 : TmPlainInfer env ts m ty₂) :
    HEq (toHolTm env θ α ts m ty₁ hbc h1) (toHolTm env θ α ts m ty₂ hbc h2) := by
  subst h; rfl

private theorem toHolTm_alpha_heq {env : TermEnv} (θ : Nat → Ty UNat) {α₁ α₂ : Nat → Ty UNat}
    {ts : TpList} {m : Tm} {ty : Tp} (h : α₁ = α₂)
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty) :
    HEq (toHolTm env θ α₁ ts m ty hbc hi) (toHolTm env θ α₂ ts m ty hbc hi) := by
  subst h; rfl

private theorem term_app_heq {Γ : Mettapedia.Logic.HOL.Ctx UNat} {σ τ₁ τ₂ : Ty UNat} (hτ : τ₁ = τ₂)
    {f₁ : Term MegConst Γ (.arr σ τ₁)} {f₂ : Term MegConst Γ (.arr σ τ₂)}
    (hf : HEq f₁ f₂) (x : Term MegConst Γ σ) :
    HEq (Term.app f₁ x) (Term.app f₂ x) := by
  subst hτ; cases eq_of_heq hf; rfl

private theorem term_lam_heq {Γ : Mettapedia.Logic.HOL.Ctx UNat} {σ τ₁ τ₂ : Ty UNat} (hτ : τ₁ = τ₂)
    {b₁ : Term MegConst (σ :: Γ) τ₁} {b₂ : Term MegConst (σ :: Γ) τ₂}
    (hb : HEq b₁ b₂) :
    HEq (Term.lam b₁) (Term.lam b₂) := by
  subst hτ; cases eq_of_heq hb; rfl

private theorem term_const_heq {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat}
    (hΓ : Γ₁ = Γ₂) (hτ : τ₁ = τ₂) :
    HEq (Term.const (Const := MegConst) (Γ := Γ₁) (τ := τ₁) ())
        (Term.const (Const := MegConst) (Γ := Γ₂) (τ := τ₂) ()) := by
  subst hΓ; subst hτ; rfl

/-- `toHolTm` only inspects the first `tpAllDepth ty` entries of the pending type stream `α`. -/
theorem toHolTm_agreeOn {env : TermEnv} (θ α β : Nat → Ty UNat) {ts : TpList}
    {m : Tm} {ty : Tp} (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty)
    (hagree : ∀ k, k < tpAllDepth ty → α k = β k) :
    HEq (toHolTm env θ α ts m ty hbc hi) (toHolTm env θ β ts m ty hbc hi) := by
  induction m generalizing θ α β ts ty with
  | db i =>
    unfold toHolTm
    split
    · exact (castTy_heq _ _).trans (castTy_heq _ _).symm
    · exact term_const_heq rfl (toHolTp_agreeOn θ α β ty hagree)
  | prim _ | named _ =>
    exact term_const_heq rfl (toHolTp_agreeOn θ α β ty hagree)
  | app f x ihf _ =>
    cases hi with
    | @app _ _ _ a _ hf hx =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      rw [toHolTm_app θ α (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.app hf hx) hf hx,
          toHolTm_app θ β (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.app hf hx) hf hx]
      exact term_app_heq (toHolTp_agreeOn θ α β ty hagree)
        (ihf θ α β hbc.1 hf hagree) _
  | lam a b ih =>
    cases hi with
    | @lam _ _ _ c hp hb =>
      rw [toHolTm_lam θ α hbc (.lam hp hb) hb, toHolTm_lam θ β hbc (.lam hp hb) hb]
      exact term_lam_heq (toHolTp_agreeOn θ α β c hagree)
        (ih θ α β hbc hb hagree)
  | imp p q _ _ =>
    cases hi with
    | imp hp hq =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      rw [toHolTm_imp θ α (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.imp hp hq) hp hq,
          toHolTm_imp θ β (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.imp hp hq) hp hq]
      rfl
  | all a b _ =>
    cases hi with
    | all hp hb =>
      rw [toHolTm_all θ α hbc (.all hp hb) hb, toHolTm_all θ β hbc (.all hp hb) hb]
      rfl
  | typeApp f a ih =>
    cases hi with
    | @typeApp _ _ _ b ha hf =>
      rw [toHolTm_typeApp θ α hbc ha (.typeApp ha hf) hf,
          toHolTm_typeApp θ β hbc ha (.typeApp ha hf) hf]
      refine (castTy_heq _ _).trans ((ih θ (tCons (toHolTp θ defaultArgs a) α)
        (tCons (toHolTp θ defaultArgs a) β) hbc hf ?_).trans (castTy_heq _ _).symm)
      intro k hk
      cases k with
      | zero => rfl
      | succ j =>
        simp only [tpAllDepth] at hk
        rw [tpAllDepth_tpInst 0 ha] at hagree
        exact hagree j (by omega)
  | typeLam b ih =>
    cases hi with
    | @typeLam _ _ c hb =>
      have hbc' : tmFv b = 0 ∧ tmBindClosed b = true := by
        simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
      have hb0 : TmPlainInfer env .nil b c := tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
      rw [toHolTm_typeLam θ α hbc hbc'.2 (.typeLam hb) hb0,
          toHolTm_typeLam θ β hbc hbc'.2 (.typeLam hb) hb0]
      have h0 : α 0 = β 0 := hagree 0 (by simp [tpAllDepth])
      have htail : ∀ k, k < tpAllDepth c → tTail α k = tTail β k := fun k hk =>
        hagree (k + 1) (by simp only [tpAllDepth]; omega)
      have hinner : HEq (toHolTm env (tCons (α 0) θ) (tTail α) .nil b c hbc'.2 hb0)
                        (toHolTm env (tCons (β 0) θ) (tTail β) .nil b c hbc'.2 hb0) := by
        rw [h0]
        exact ih (tCons (β 0) θ) (tTail α) (tTail β) hbc'.2 hb0 htail
      exact weakenNil_heq rfl (by rw [h0]; exact toHolTp_agreeOn _ _ _ _ htail) hinner
  | typeAll _ => cases hi

theorem toHolTm_plain_alpha {env : TermEnv} (θ α β : Nat → Ty UNat) {ts : TpList}
    {m : Tm} {ty : Tp} (hp : tpPlainShape ty = true)
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty) :
    toHolTm env θ α ts m ty hbc hi =
      castTy (toHolTp_plain θ β α hp) (toHolTm env θ β ts m ty hbc hi) := by
  have h1 := toHolTm_agreeOn θ α β hbc hi (fun k hk => by rw [tpAllDepth_eq_zero_of_plain hp] at hk; omega)
  exact eq_of_heq (h1.trans (castTy_heq _ _).symm)

/-! ### Commutation with `tmShift` and `tmInst` -/

/-- Renaming corresponding to inserting `mid` between `pre` and `rest`. -/
def weakenMidRename (θ : Nat → Ty UNat) :
    (mid rest : TpList) → Rename UNat (toHolCtx θ rest) (toHolCtx θ (tpsAppendFn mid rest))
  | .nil, _ => fun v => v
  | .cons _ mid', rest => fun v => .vs (weakenMidRename θ mid' rest v)

/-- Renaming corresponding to `tmShift (tpsLenFn pre) (tpsLenFn mid)`. -/
def shiftRename (θ : Nat → Ty UNat) :
    (pre mid rest : TpList) →
    Rename UNat (toHolCtx θ (tpsAppendFn pre rest))
                (toHolCtx θ (tpsAppendFn pre (tpsAppendFn mid rest)))
  | .nil, mid, rest => weakenMidRename θ mid rest
  | .cons _ pre', mid, rest => Rename.lift (shiftRename θ pre' mid rest)

private theorem toHolVar_weakenMid (θ : Nat → Ty UNat) (mid rest : TpList) (i : UNat) (a : Tp)
    (h1 : tpsNthFn rest i.toNat = some a)
    (h2 : tpsNthFn (tpsAppendFn mid rest) (tpsLenFn mid + i.toNat) = some a) :
    weakenMidRename θ mid rest (toHolVar θ rest i a h1) =
      toHolVar θ (tpsAppendFn mid rest) (UNat.ofNat (tpsLenFn mid + i.toNat)) a
        (by rw [UNat.toNat_ofNat]; exact h2) := by
  induction mid with
  | nil =>
    have heq : i = UNat.ofNat (0 + i.toNat) := by simp [UNat.ofNat_toNat]
    exact toHolVar_congr θ rest heq a h1 _
  | cons b mid' ih =>
    simp only [tpsLenFn, tpsAppendFn, weakenMidRename]
    have hsucc : tpsLenFn mid' + 1 + i.toNat = (tpsLenFn mid' + i.toNat) + 1 := by omega
    have hof : .s (UNat.ofNat (tpsLenFn mid' + i.toNat)) =
        UNat.ofNat (tpsLenFn mid' + 1 + i.toNat) := by rw [hsucc]; rfl
    have h2' : tpsNthFn (tpsAppendFn mid' rest) (tpsLenFn mid' + i.toNat) = some a := by
      simp only [tpsLenFn, tpsAppendFn] at h2
      rw [hsucc] at h2; exact h2
    rw [ih h2']
    exact toHolVar_congr θ (.cons b (tpsAppendFn mid' rest)) hof a
      (by simpa [UNat.toNat_s, UNat.toNat_ofNat, tpsNthFn] using h2') _

private theorem toHolVar_shiftRename (θ : Nat → Ty UNat) (pre mid rest : TpList)
    (i : UNat) (a : Tp)
    (h1 : tpsNthFn (tpsAppendFn pre rest) i.toNat = some a)
    (h2 : tpsNthFn (tpsAppendFn pre (tpsAppendFn mid rest))
            (if i.toNat < tpsLenFn pre then i else UNat.ofNat (tpsLenFn mid + i.toNat)).toNat =
          some a) :
    shiftRename θ pre mid rest (toHolVar θ (tpsAppendFn pre rest) i a h1) =
      toHolVar θ (tpsAppendFn pre (tpsAppendFn mid rest))
        (if i.toNat < tpsLenFn pre then i else UNat.ofNat (tpsLenFn mid + i.toNat)) a h2 := by
  induction pre generalizing i with
  | nil =>
    simp only [tpsLenFn, Nat.not_lt_zero, ↓reduceIte, tpsAppendFn, shiftRename] at h1 h2 ⊢
    exact toHolVar_weakenMid θ mid rest i a h1 (by simpa [UNat.toNat_ofNat] using h2)
  | cons b pre' ih =>
    cases i with
    | z =>
      simp only [UNat.toNat_z, tpsLenFn, Nat.zero_lt_succ, ↓reduceIte, tpsAppendFn,
        tpsNthFn, Option.some.injEq] at h1 h2 ⊢
      subst h1; rfl
    | s j =>
      simp only [UNat.toNat_s, tpsLenFn, tpsAppendFn, shiftRename] at h1 h2 ⊢
      by_cases hlt : j.toNat < tpsLenFn pre'
      · have hlt' : j.toNat + 1 < tpsLenFn pre' + 1 := by omega
        simp only [hlt', ↓reduceIte]
        simp only [hlt', ↓reduceIte, UNat.toNat_s, tpsNthFn] at h2
        have hstep := ih j h1 (by simpa [hlt] using h2)
        simp only [hlt, ↓reduceIte] at hstep
        exact congrArg Var.vs hstep
      · have hlt' : ¬ j.toNat + 1 < tpsLenFn pre' + 1 := by omega
        simp only [hlt', ↓reduceIte]
        have hof : .s (UNat.ofNat (tpsLenFn mid + j.toNat)) =
            UNat.ofNat (tpsLenFn mid + (j.toNat + 1)) := by
          have : tpsLenFn mid + (j.toNat + 1) = (tpsLenFn mid + j.toNat) + 1 := by omega
          rw [this]; rfl
        have h2' : tpsNthFn (tpsAppendFn pre' (tpsAppendFn mid rest)) (tpsLenFn mid + j.toNat) = some a := by
          simp only [hlt', ↓reduceIte, UNat.toNat_ofNat] at h2
          have : tpsLenFn mid + (j.toNat + 1) = (tpsLenFn mid + j.toNat) + 1 := by omega
          rw [this] at h2; exact h2
        have hstep := ih j h1 (by simpa [hlt, UNat.toNat_ofNat] using h2')
        simp only [hlt, ↓reduceIte] at hstep
        change Var.vs (shiftRename θ pre' mid rest (toHolVar θ (tpsAppendFn pre' rest) j a h1)) = _
        rw [hstep]
        exact toHolVar_congr θ (.cons b (tpsAppendFn pre' (tpsAppendFn mid rest))) hof a
          (by simpa [UNat.toNat_s, UNat.toNat_ofNat, tpsNthFn] using h2') _

theorem toHolTm_tmShift_pre {env : TermEnv} (θ α : Nat → Ty UNat) (pre mid rest : TpList)
    (m : Tm) (ty : Tp)
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env (tpsAppendFn pre rest) m ty)
    (hbc' : tmBindClosed (tmShift (tpsLenFn pre) (tpsLenFn mid) m) = true)
    (hi' : TmPlainInfer env (tpsAppendFn pre (tpsAppendFn mid rest))
              (tmShift (tpsLenFn pre) (tpsLenFn mid) m) ty) :
    toHolTm env θ α (tpsAppendFn pre (tpsAppendFn mid rest))
        (tmShift (tpsLenFn pre) (tpsLenFn mid) m) ty hbc' hi' =
      rename (shiftRename θ pre mid rest)
        (toHolTm env θ α (tpsAppendFn pre rest) m ty hbc hi) := by
  induction m generalizing α pre ty with
  | db i =>
    simp only [tmShift] at hbc' hi' ⊢
    unfold toHolTm
    split
    · rw [rename_castTy]; simp only [rename]
      congr 2
      exact (toHolVar_shiftRename θ pre mid rest i ty _ _).symm
    · rfl
  | prim _ | named _ => rfl
  | app f x ihf ihx =>
    cases hi with
    | @app _ _ _ a _ hf hx =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      simp only [tmShift] at hbc' hi' ⊢
      simp only [tmBindClosed, Bool.and_eq_true] at hbc'
      have hf' := tmPlainInfer_shift_pre (pre := pre) (mid := mid) (rest := rest) hf
      have hx' := tmPlainInfer_shift_pre (pre := pre) (mid := mid) (rest := rest) hx
      rw [toHolTm_app θ α (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.app hf hx) hf hx,
          toHolTm_app θ α (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2 hi' hf' hx']
      simp only [rename]
      rw [ihf α pre (.arr a ty) hbc.1 hf hbc'.1 hf',
          ihx defaultArgs pre a hbc.2 hx hbc'.2 hx']
      rfl
  | lam a b ih =>
    cases hi with
    | @lam _ _ _ c hp hb =>
      simp only [tmShift] at hbc' hi' ⊢
      have hb' : TmPlainInfer env (.cons a (tpsAppendFn pre (tpsAppendFn mid rest)))
          (tmShift (tpsLenFn (.cons a pre)) (tpsLenFn mid) b) c := by
        simpa [tpsAppendFn, tpsLenFn] using
          tmPlainInfer_shift_pre (pre := .cons a pre) (mid := mid) (rest := rest) hb
      rw [toHolTm_lam θ α hbc (.lam hp hb) hb, toHolTm_lam θ α hbc' hi' hb']
      simp only [rename]
      exact congrArg Term.lam (ih α (.cons a pre) c hbc hb hbc' hb')
  | imp p q ihp ihq =>
    cases hi with
    | imp hp hq =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      simp only [tmShift] at hbc' hi' ⊢
      simp only [tmBindClosed, Bool.and_eq_true] at hbc'
      have hp' := tmPlainInfer_shift_pre (pre := pre) (mid := mid) (rest := rest) hp
      have hq' := tmPlainInfer_shift_pre (pre := pre) (mid := mid) (rest := rest) hq
      rw [toHolTm_imp θ α (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.imp hp hq) hp hq,
          toHolTm_imp θ α (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2 hi' hp' hq']
      simp only [rename]
      rw [ihp defaultArgs pre .prop hbc.1 hp hbc'.1 hp',
          ihq defaultArgs pre .prop hbc.2 hq hbc'.2 hq']
      rfl
  | all a b ih =>
    cases hi with
    | all hp hb =>
      simp only [tmShift] at hbc' hi' ⊢
      have hb' : TmPlainInfer env (.cons a (tpsAppendFn pre (tpsAppendFn mid rest)))
          (tmShift (tpsLenFn (.cons a pre)) (tpsLenFn mid) b) .prop := by
        simpa [tpsAppendFn, tpsLenFn] using
          tmPlainInfer_shift_pre (pre := .cons a pre) (mid := mid) (rest := rest) hb
      rw [toHolTm_all θ α hbc (.all hp hb) hb, toHolTm_all θ α hbc' hi' hb']
      simp only [rename]
      exact congrArg Term.all (ih defaultArgs (.cons a pre) .prop hbc hb hbc' hb')
  | typeApp f a ih =>
    cases hi with
    | @typeApp _ _ _ b ha hf =>
      simp only [tmShift] at hbc' hi' ⊢
      have hf' := tmPlainInfer_shift_pre (pre := pre) (mid := mid) (rest := rest) hf
      rw [toHolTm_typeApp θ α hbc ha (.typeApp ha hf) hf,
          toHolTm_typeApp θ α hbc' ha hi' hf', rename_castTy]
      congr 1
      exact ih (tCons (toHolTp θ defaultArgs a) α) pre (.all b) hbc hf hbc' hf'
  | typeLam b _ =>
    cases hi with
    | @typeLam _ _ c hb =>
      have hbc_parts : tmFv b = 0 ∧ tmBindClosed b = true := by
        simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
      have hnoop : tmShift (tpsLenFn pre) (tpsLenFn mid) b = b :=
        tmShift_fv_noop (by omega)
      have hb0 : TmPlainInfer env .nil b c := tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
      simp only [tmShift, hnoop] at hbc' hi' ⊢
      rw [toHolTm_typeLam θ α hbc hbc_parts.2 (.typeLam hb) hb0,
          toHolTm_typeLam θ α hbc' hbc_parts.2 hi' hb0]
      exact (rename_weakenNil (shiftRename θ pre mid rest)
        (toHolTm env (tCons (α 0) θ) (tTail α) .nil b c hbc_parts.2 hb0)).symm
  | typeAll _ => cases hi

theorem toHolTm_tmShift01 {env : TermEnv} (θ α : Nat → Ty UNat) (a : Tp) (ts : TpList)
    (m : Tm) (ty : Tp)
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty)
    (hbc' : tmBindClosed (tmShift 0 1 m) = true)
    (hi' : TmPlainInfer env (.cons a ts) (tmShift 0 1 m) ty) :
    toHolTm env θ α (.cons a ts) (tmShift 0 1 m) ty hbc' hi' =
      weaken (toHolTm env θ α ts m ty hbc hi) :=
  toHolTm_tmShift_pre θ α .nil (.cons a .nil) ts m ty hbc hi hbc' hi'

/-- A closed term (`tmFv m = 0`) translates as `weakenNil` of its translation in `.nil`. -/
theorem toHolTm_eq_weakenNil {env : TermEnv} (θ α : Nat → Ty UNat) (ts : TpList)
    (m : Tm) (ty : Tp) (hfv : tmFv m = 0)
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty)
    (hi0 : TmPlainInfer env .nil m ty) :
    toHolTm env θ α ts m ty hbc hi = weakenNil (toHolTm env θ α .nil m ty hbc hi0) := by
  have hnoop : tmShift 0 (tpsLenFn ts) m = m := tmShift_fv_noop (by omega)
  have h1 := toHolTm_tmShift_pre θ α .nil ts .nil m ty hbc hi0
    (by simpa [tpsLenFn, hnoop] using hbc)
    (by simpa [tpsLenFn, hnoop, tpsAppendFn, tpsAppend_nil] using hi)
  have haux : ∀ (ts' : TpList) (hts : ts' = tpsAppendFn ts .nil)
      (hi' : TmPlainInfer env ts' m ty),
      toHolTm env θ α ts' m ty hbc hi' = weakenNil (toHolTm env θ α .nil m ty hbc hi0) := by
    intro ts' hts hi'
    subst hts
    have h1' : toHolTm env θ α (tpsAppendFn ts .nil) m ty hbc hi' =
        rename (shiftRename θ .nil ts .nil) (toHolTm env θ α .nil m ty hbc hi0) := by
      simpa [tpsLenFn, tpsAppendFn, hnoop] using h1
    rw [h1']
    exact rename_ext (fun v => by cases v) _
  exact haux ts (tpsAppend_nil ts).symm hi

/-- Substitution corresponding to `tmInst (tpsLenFn pre) n` for `u` with `tpPlainShape u = true`. -/
def instSubst (θ : Nat → Ty UNat) (u : Tp) (rest : TpList)
    (t_n : Term MegConst (toHolCtx θ rest) (toHolTp θ defaultArgs u)) :
    (pre : TpList) →
    Subst MegConst (toHolCtx θ (tpsAppendFn pre (.cons u rest)))
                   (toHolCtx θ (tpsAppendFn pre rest))
  | .nil => Subst.single t_n
  | .cons _ pre' => Subst.lift (instSubst θ u rest t_n pre')

private theorem toHolVar_instSubst_lt (θ : Nat → Ty UNat) (u : Tp) (rest : TpList)
    (t_n : Term MegConst (toHolCtx θ rest) (toHolTp θ defaultArgs u))
    (pre : TpList) (i : UNat) (a : Tp) (hlt : i.toNat < tpsLenFn pre)
    (h1 : tpsNthFn (tpsAppendFn pre (.cons u rest)) i.toNat = some a)
    (h2 : tpsNthFn (tpsAppendFn pre rest) i.toNat = some a) :
    instSubst θ u rest t_n pre (toHolVar θ (tpsAppendFn pre (.cons u rest)) i a h1) =
      .var (toHolVar θ (tpsAppendFn pre rest) i a h2) := by
  induction pre generalizing i with
  | nil => simp [tpsLenFn] at hlt
  | cons b pre' ih =>
    cases i with
    | z =>
      simp only [UNat.toNat_z, tpsAppendFn, tpsNthFn, Option.some.injEq] at h1 h2
      subst h1; rfl
    | s j =>
      simp only [UNat.toNat_s, tpsLenFn] at hlt
      simp only [tpsAppendFn, instSubst, toHolVar, Subst.lift]
      rw [ih j (by omega) h1 h2]
      rfl

private theorem toHolVar_instSubst_eq (θ : Nat → Ty UNat) (u : Tp) (rest : TpList)
    (t_n : Term MegConst (toHolCtx θ rest) (toHolTp θ defaultArgs u))
    (pre : TpList) (i : UNat) (heq : i.toNat = tpsLenFn pre)
    (h1 : tpsNthFn (tpsAppendFn pre (.cons u rest)) i.toNat = some u) :
    instSubst θ u rest t_n pre (toHolVar θ (tpsAppendFn pre (.cons u rest)) i u h1) =
      rename (weakenMidRename θ pre rest) t_n := by
  induction pre generalizing i with
  | nil =>
    cases i with
    | z =>
      simp only [tpsAppendFn, instSubst, toHolVar, Subst.single, weakenMidRename]
      exact (rename_id t_n).symm
    | s _ => simp [UNat.toNat_s, tpsLenFn] at heq
  | cons b pre' ih =>
    cases i with
    | z => simp [UNat.toNat_z, tpsLenFn] at heq
    | s j =>
      simp only [UNat.toNat_s, tpsLenFn] at heq
      simp only [tpsAppendFn, instSubst, toHolVar, Subst.lift]
      rw [ih j (by omega) h1, rename_comp]
      rfl

private theorem toHolVar_instSubst_gt (θ : Nat → Ty UNat) (u : Tp) (rest : TpList)
    (t_n : Term MegConst (toHolCtx θ rest) (toHolTp θ defaultArgs u))
    (pre : TpList) (i : UNat) (a : Tp) (hgt : tpsLenFn pre < i.toNat)
    (h1 : tpsNthFn (tpsAppendFn pre (.cons u rest)) i.toNat = some a)
    (h2 : tpsNthFn (tpsAppendFn pre rest) (UNat.ofNat (i.toNat - 1)).toNat = some a) :
    instSubst θ u rest t_n pre (toHolVar θ (tpsAppendFn pre (.cons u rest)) i a h1) =
      .var (toHolVar θ (tpsAppendFn pre rest) (UNat.ofNat (i.toNat - 1)) a h2) := by
  induction pre generalizing i with
  | nil =>
    cases i with
    | z => simp [UNat.toNat_z, tpsLenFn] at hgt
    | s j =>
      have hof : j = UNat.ofNat ((UNat.s j).toNat - 1) := by
        simp [UNat.toNat_s, UNat.ofNat_toNat]
      exact congrArg Term.var (toHolVar_congr θ rest hof a h1 h2)
  | cons b pre' ih =>
    cases i with
    | z => simp [UNat.toNat_z, tpsLenFn] at hgt
    | s j =>
      simp only [UNat.toNat_s, tpsLenFn] at hgt
      have hpos : 0 < j.toNat := by omega
      have hof : .s (UNat.ofNat (j.toNat - 1)) = UNat.ofNat ((UNat.s j).toNat - 1) := by
        simp only [UNat.toNat_s, Nat.add_sub_cancel]
        cases j with
        | z => simp [UNat.toNat_z] at hpos
        | s j' => simp [UNat.toNat_s, UNat.ofNat_toNat]
      simp only [tpsAppendFn, instSubst, toHolVar, Subst.lift]
      have h2' : tpsNthFn (tpsAppendFn pre' rest) (UNat.ofNat (j.toNat - 1)).toNat = some a := by
        rw [UNat.toNat_ofNat] at h2 ⊢
        have hidx : (UNat.s j).toNat - 1 = (j.toNat - 1) + 1 := by simp [UNat.toNat_s]; omega
        rw [hidx] at h2; exact h2
      rw [ih j (by omega) h1 h2']
      exact congrArg Term.var (toHolVar_congr θ (.cons b (tpsAppendFn pre' rest)) hof a
        (by simpa [UNat.toNat_s, tpsNthFn] using h2') h2)

theorem toHolTm_tmInst_pre {env : TermEnv} (θ α : Nat → Ty UNat) (pre rest : TpList)
    {u : Tp} (hu : tpPlainShape u = true) (n m : Tm) (ty : Tp)
    (hbc_n : tmBindClosed n = true) (hn : TmPlainInfer env rest n u)
    (hbc_m : tmBindClosed m = true) (hm : TmPlainInfer env (tpsAppendFn pre (.cons u rest)) m ty)
    (hbc' : tmBindClosed (tmInst (tpsLenFn pre) n m) = true)
    (hi' : TmPlainInfer env (tpsAppendFn pre rest) (tmInst (tpsLenFn pre) n m) ty) :
    toHolTm env θ α (tpsAppendFn pre rest) (tmInst (tpsLenFn pre) n m) ty hbc' hi' =
      subst (instSubst θ u rest (toHolTm env θ defaultArgs rest n u hbc_n hn) pre)
        (toHolTm env θ α (tpsAppendFn pre (.cons u rest)) m ty hbc_m hm) := by
  induction m generalizing α pre ty with
  | db i =>
    cases hm with
    | db hnth =>
      simp only [tmInst] at hbc' hi' ⊢
      by_cases hlt : i.toNat < tpsLenFn pre
      · simp only [hlt, ↓reduceIte] at hbc' hi' ⊢
        unfold toHolTm
        split
        · rw [subst_castTy]; simp only [subst]
          rw [toHolVar_instSubst_lt θ u rest _ pre i ty hlt hnth]
        · rfl
      · by_cases heq : i.toNat = tpsLenFn pre
        · simp only [hlt, ↓reduceIte] at hbc' hi' ⊢
          simp only [heq, ↓reduceIte] at hbc' hi' ⊢
          have htyu : ty = u := by
            rw [heq, tpsNth_append_ge (Nat.le_refl _), Nat.sub_self] at hnth
            exact Option.some.inj hnth.symm
          subst htyu
          rw [toHolTm_plain_alpha θ α defaultArgs hu hbc' hi']
          have hshift := toHolTm_tmShift_pre θ defaultArgs .nil pre rest n ty hbc_n hn
            (by simpa [tpsLenFn] using hbc') (by simpa [tpsLenFn, tpsAppendFn] using hi')
          rw [show toHolTm env θ defaultArgs (tpsAppendFn pre rest) (tmShift 0 (tpsLenFn pre) n) ty hbc' hi' =
              rename (weakenMidRename θ pre rest) (toHolTm env θ defaultArgs rest n ty hbc_n hn) from hshift]
          unfold toHolTm
          simp only [hu, ↓reduceDIte, subst_castTy, subst]
          rw [toHolVar_instSubst_eq θ ty rest _ pre i heq hnth]
        · simp only [hlt, heq, ↓reduceIte] at hbc' hi' ⊢
          unfold toHolTm
          split
          · rw [subst_castTy]; simp only [subst]
            rw [toHolVar_instSubst_gt θ u rest _ pre i ty (by omega) hnth]
          · rfl
  | prim _ | named _ => rfl
  | app f x ihf ihx =>
    cases hm with
    | @app _ _ _ a _ hf hx =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc_m
      simp only [tmInst] at hbc' hi' ⊢
      simp only [tmBindClosed, Bool.and_eq_true] at hbc'
      have hf' := tmPlainInfer_inst_pre (pre := pre) (rest := rest) hn hbc_m.1 hf
      have hx' := tmPlainInfer_inst_pre (pre := pre) (rest := rest) hn hbc_m.2 hx
      rw [toHolTm_app θ α (by simp [tmBindClosed, hbc_m.1, hbc_m.2]) hbc_m.1 hbc_m.2 (.app hf hx) hf hx,
          toHolTm_app θ α (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2 hi' hf' hx']
      simp only [subst]
      rw [ihf α pre (.arr a ty) hbc_m.1 hf hbc'.1 hf',
          ihx defaultArgs pre a hbc_m.2 hx hbc'.2 hx']
      rfl
  | lam a b ih =>
    cases hm with
    | @lam _ _ _ c hp hb =>
      simp only [tmInst] at hbc' hi' ⊢
      have hb_bc : tmBindClosed b = true := hbc_m
      have hb' : TmPlainInfer env (.cons a (tpsAppendFn pre rest))
          (tmInst (tpsLenFn (.cons a pre)) n b) c := by
        simpa [tpsAppendFn, tpsLenFn] using
          tmPlainInfer_inst_pre (pre := .cons a pre) (rest := rest) hn hb_bc hb
      rw [toHolTm_lam θ α hbc_m (.lam hp hb) hb, toHolTm_lam θ α hbc' hi' hb']
      simp only [subst]
      exact congrArg Term.lam (ih α (.cons a pre) c hb_bc hb hbc' hb')
  | imp p q ihp ihq =>
    cases hm with
    | imp hp hq =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc_m
      simp only [tmInst] at hbc' hi' ⊢
      simp only [tmBindClosed, Bool.and_eq_true] at hbc'
      have hp' := tmPlainInfer_inst_pre (pre := pre) (rest := rest) hn hbc_m.1 hp
      have hq' := tmPlainInfer_inst_pre (pre := pre) (rest := rest) hn hbc_m.2 hq
      rw [toHolTm_imp θ α (by simp [tmBindClosed, hbc_m.1, hbc_m.2]) hbc_m.1 hbc_m.2 (.imp hp hq) hp hq,
          toHolTm_imp θ α (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2 hi' hp' hq']
      simp only [subst]
      rw [ihp defaultArgs pre .prop hbc_m.1 hp hbc'.1 hp',
          ihq defaultArgs pre .prop hbc_m.2 hq hbc'.2 hq']
      rfl
  | all a b ih =>
    cases hm with
    | all hp hb =>
      simp only [tmInst] at hbc' hi' ⊢
      have hb_bc : tmBindClosed b = true := hbc_m
      have hb' : TmPlainInfer env (.cons a (tpsAppendFn pre rest))
          (tmInst (tpsLenFn (.cons a pre)) n b) .prop := by
        simpa [tpsAppendFn, tpsLenFn] using
          tmPlainInfer_inst_pre (pre := .cons a pre) (rest := rest) hn hb_bc hb
      rw [toHolTm_all θ α hbc_m (.all hp hb) hb, toHolTm_all θ α hbc' hi' hb']
      simp only [subst]
      exact congrArg Term.all (ih defaultArgs (.cons a pre) .prop hb_bc hb hbc' hb')
  | typeApp f a ih =>
    cases hm with
    | @typeApp _ _ _ b ha hf =>
      simp only [tmInst] at hbc' hi' ⊢
      have hf_bc : tmBindClosed f = true := hbc_m
      have hf' := tmPlainInfer_inst_pre (pre := pre) (rest := rest) hn hf_bc hf
      rw [toHolTm_typeApp θ α hbc_m ha (.typeApp ha hf) hf,
          toHolTm_typeApp θ α hbc' ha hi' hf', subst_castTy]
      congr 1
      exact ih (tCons (toHolTp θ defaultArgs a) α) pre (.all b) hf_bc hf hbc' hf'
  | typeLam b _ =>
    cases hm with
    | @typeLam _ _ c hb =>
      have hbc_parts : tmFv b = 0 ∧ tmBindClosed b = true := by
        simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc_m
      have hnoop : tmInst (tpsLenFn pre) n b = b := tmInst_fv_noop (by omega)
      have hb0 : TmPlainInfer env .nil b c := tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
      simp only [tmInst, hnoop] at hbc' hi' ⊢
      rw [toHolTm_typeLam θ α hbc_m hbc_parts.2 (.typeLam hb) hb0,
          toHolTm_typeLam θ α hbc' hbc_parts.2 hi' hb0]
      exact (subst_weakenNil
        (instSubst θ u rest (toHolTm env θ defaultArgs rest n u hbc_n hn) pre)
        (toHolTm env (tCons (α 0) θ) (tTail α) .nil b c hbc_parts.2 hb0)).symm
  | typeAll _ => cases hm

theorem toHolTm_tmInst0 {env : TermEnv} (θ α : Nat → Ty UNat) (ts : TpList)
    {u : Tp} (hu : tpPlainShape u = true) (n m : Tm) (ty : Tp)
    (hbc_n : tmBindClosed n = true) (hn : TmPlainInfer env ts n u)
    (hbc_m : tmBindClosed m = true) (hm : TmPlainInfer env (.cons u ts) m ty)
    (hbc' : tmBindClosed (tmInst 0 n m) = true)
    (hi' : TmPlainInfer env ts (tmInst 0 n m) ty) :
    toHolTm env θ α ts (tmInst 0 n m) ty hbc' hi' =
      instantiate (toHolTm env θ defaultArgs ts n u hbc_n hn)
                  (toHolTm env θ α (.cons u ts) m ty hbc_m hm) :=
  toHolTm_tmInst_pre θ α .nil ts hu n m ty hbc_n hn hbc_m hm hbc' hi'

/-! ### Commutation with `tmTShift` and `tmTInst` (`tbeta` and `teta` invariance) -/

private theorem toHolVar_heq_tshift (c k : Nat) (θ : Nat → Ty UNat) (ts : TpList) (i : UNat) (a : Tp)
    (h1 : tpsNthFn (tpsTShiftFn c k ts) i.toNat = some (tpShift c k a))
    (h2 : tpsNthFn ts i.toNat = some a) :
    HEq (toHolVar θ (tpsTShiftFn c k ts) i (tpShift c k a) h1)
        (toHolVar (tDrop c k θ) ts i a h2) := by
  induction ts generalizing i with
  | nil => cases h2
  | cons b rest ih =>
    cases i with
    | z =>
      simp only [UNat.toNat_z, tpsTShiftFn, tpsNthFn, Option.some.injEq] at h1 h2
      subst h2
      exact var_vz_heq (toHolCtx_tshift c k θ rest) (toHolTp_tpShift c k θ defaultArgs b)
    | s j =>
      simp only [UNat.toNat_s, tpsTShiftFn, tpsNthFn] at h1 h2
      exact var_vs_heq (toHolCtx_tshift c k θ rest) (toHolTp_tpShift c k θ defaultArgs b)
        (toHolTp_tpShift c k θ defaultArgs a) (ih j h1 h2)

private theorem term_var_heq {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat}
    (hΓ : Γ₁ = Γ₂) (hτ : τ₁ = τ₂) {v₁ : Var Γ₁ τ₁} {v₂ : Var Γ₂ τ₂} (hv : HEq v₁ v₂) :
    HEq (Term.var (Const := MegConst) v₁) (Term.var (Const := MegConst) v₂) := by
  subst hΓ; subst hτ; cases eq_of_heq hv; rfl

private theorem term_app_heq_full {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {σ₁ σ₂ τ₁ τ₂ : Ty UNat}
    (hΓ : Γ₁ = Γ₂) (hσ : σ₁ = σ₂) (hτ : τ₁ = τ₂)
    {f₁ : Term MegConst Γ₁ (.arr σ₁ τ₁)} {f₂ : Term MegConst Γ₂ (.arr σ₂ τ₂)}
    {x₁ : Term MegConst Γ₁ σ₁} {x₂ : Term MegConst Γ₂ σ₂}
    (hf : HEq f₁ f₂) (hx : HEq x₁ x₂) :
    HEq (Term.app f₁ x₁) (Term.app f₂ x₂) := by
  subst hΓ; subst hσ; subst hτ; cases eq_of_heq hf; cases eq_of_heq hx; rfl

private theorem term_lam_heq_full {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {σ₁ σ₂ τ₁ τ₂ : Ty UNat}
    (hΓ : Γ₁ = Γ₂) (hσ : σ₁ = σ₂) (hτ : τ₁ = τ₂)
    {b₁ : Term MegConst (σ₁ :: Γ₁) τ₁} {b₂ : Term MegConst (σ₂ :: Γ₂) τ₂}
    (hb : HEq b₁ b₂) :
    HEq (Term.lam b₁) (Term.lam b₂) := by
  subst hΓ; subst hσ; subst hτ; cases eq_of_heq hb; rfl

private theorem term_imp_heq_full {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} (hΓ : Γ₁ = Γ₂)
    {p₁ q₁ : Formula MegConst Γ₁} {p₂ q₂ : Formula MegConst Γ₂}
    (hp : HEq p₁ p₂) (hq : HEq q₁ q₂) :
    HEq (Term.imp p₁ q₁) (Term.imp p₂ q₂) := by
  subst hΓ; cases eq_of_heq hp; cases eq_of_heq hq; rfl

private theorem term_all_heq_full {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {σ₁ σ₂ : Ty UNat}
    (hΓ : Γ₁ = Γ₂) (hσ : σ₁ = σ₂)
    {b₁ : Formula MegConst (σ₁ :: Γ₁)} {b₂ : Formula MegConst (σ₂ :: Γ₂)}
    (hb : HEq b₁ b₂) :
    HEq (Term.all b₁) (Term.all b₂) := by
  subst hΓ; subst hσ; cases eq_of_heq hb; rfl

theorem toHolTm_tmTShift {env : TermEnv} (henv : WellTypedEnv env)
    (c k : Nat) (θ α : Nat → Ty UNat) (ts : TpList) (m : Tm) (ty : Tp)
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty)
    (hbc' : tmBindClosed (tmTShift c k m) = true)
    (hi' : TmPlainInfer env (tpsTShiftFn c k ts) (tmTShift c k m) (tpShift c k ty)) :
    HEq (toHolTm env θ α (tpsTShiftFn c k ts) (tmTShift c k m) (tpShift c k ty) hbc' hi')
        (toHolTm env (tDrop c k θ) α ts m ty hbc hi) := by
  induction m generalizing c θ α ts ty with
  | db i =>
    cases hi with
    | db hnth =>
      simp only [tmTShift] at hbc' hi' ⊢
      unfold toHolTm
      by_cases hp : tpPlainShape ty = true
      · have hp' : tpPlainShape (tpShift c k ty) = true := by rw [tpPlainShape_shift]; exact hp
        simp only [hp, hp', ↓reduceDIte]
        refine (castTy_heq _ _).trans ?_
        refine (term_var_heq (toHolCtx_tshift c k θ ts) (toHolTp_tpShift c k θ defaultArgs ty)
          (toHolVar_heq_tshift c k θ ts i ty _ hnth)).trans (castTy_heq _ _).symm
      · have hp' : ¬ tpPlainShape (tpShift c k ty) = true := by rw [tpPlainShape_shift]; exact hp
        simp only [hp, hp']
        exact term_const_heq (toHolCtx_tshift c k θ ts) (toHolTp_tpShift c k θ α ty)
  | prim _ | named _ =>
    exact term_const_heq (toHolCtx_tshift c k θ ts) (toHolTp_tpShift c k θ α ty)
  | app f x ihf ihx =>
    cases hi with
    | @app _ _ _ a _ hf hx =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      simp only [tmTShift] at hbc' hi' ⊢
      simp only [tmBindClosed, Bool.and_eq_true] at hbc'
      have hf' := tmPlainInfer_tshift henv (c := c) (k := k) hf
      have hx' := tmPlainInfer_tshift henv (c := c) (k := k) hx
      rw [toHolTm_app (tDrop c k θ) α (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.app hf hx) hf hx,
          toHolTm_app θ α (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2 hi' hf' hx']
      exact term_app_heq_full (toHolCtx_tshift c k θ ts)
        (toHolTp_tpShift c k θ defaultArgs a) (toHolTp_tpShift c k θ α ty)
        (ihf c θ α ts (.arr a ty) hbc.1 hf hbc'.1 hf')
        (ihx c θ defaultArgs ts a hbc.2 hx hbc'.2 hx')
  | lam a b ih =>
    cases hi with
    | @lam _ _ _ d hp hb =>
      simp only [tmTShift, tpShift] at hbc' hi' ⊢
      have hb' := tmPlainInfer_tshift henv (c := c) (k := k) hb
      rw [toHolTm_lam (tDrop c k θ) α hbc (.lam hp hb) hb, toHolTm_lam θ α hbc' hi' hb']
      exact term_lam_heq_full (toHolCtx_tshift c k θ ts)
        (toHolTp_tpShift c k θ defaultArgs a) (toHolTp_tpShift c k θ α d)
        (ih c θ α (.cons a ts) d hbc hb hbc' hb')
  | imp p q ihp ihq =>
    cases hi with
    | imp hp hq =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      simp only [tmTShift, tpShift] at hbc' hi' ⊢
      simp only [tmBindClosed, Bool.and_eq_true] at hbc'
      have hp' := tmPlainInfer_tshift henv (c := c) (k := k) hp
      have hq' := tmPlainInfer_tshift henv (c := c) (k := k) hq
      rw [toHolTm_imp (tDrop c k θ) α (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.imp hp hq) hp hq,
          toHolTm_imp θ α (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2 hi' hp' hq']
      exact term_imp_heq_full (toHolCtx_tshift c k θ ts)
        (ihp c θ defaultArgs ts .prop hbc.1 hp hbc'.1 hp')
        (ihq c θ defaultArgs ts .prop hbc.2 hq hbc'.2 hq')
  | all a b ih =>
    cases hi with
    | all hp hb =>
      simp only [tmTShift, tpShift] at hbc' hi' ⊢
      have hb' := tmPlainInfer_tshift henv (c := c) (k := k) hb
      rw [toHolTm_all (tDrop c k θ) α hbc (.all hp hb) hb, toHolTm_all θ α hbc' hi' hb']
      exact term_all_heq_full (toHolCtx_tshift c k θ ts)
        (toHolTp_tpShift c k θ defaultArgs a)
        (ih c θ defaultArgs (.cons a ts) .prop hbc hb hbc' hb')
  | typeApp f a ih =>
    cases hi with
    | @typeApp _ _ _ b ha hf =>
      simp only [tmTShift] at hbc' hi' ⊢
      have ha' : tpPlainShape (tpShift c k a) = true := by rw [tpPlainShape_shift]; exact ha
      have hcomm : tpShift c k (tpInst 0 a b) = tpInst 0 (tpShift c k a) (tpShift (c + 1) k b) := by
        simpa using tpShift_tpInst_le (d := 0) (c := c) (k := k) (Nat.zero_le c) a b
      have hf' : TmPlainInfer env (tpsTShiftFn c k ts) (tmTShift c k f) (.all (tpShift (c + 1) k b)) :=
        tmPlainInfer_tshift henv (c := c) (k := k) hf
      have hrew := toHolTm_ty_heq θ α hcomm hbc' hi' (hcomm ▸ hi')
      refine hrew.trans ?_
      rw [toHolTm_typeApp θ α hbc' ha' (hcomm ▸ hi') hf',
          toHolTm_typeApp (tDrop c k θ) α hbc ha (.typeApp ha hf) hf]
      refine (castTy_heq _ _).trans ?_
      have hf_bc : tmBindClosed f = true := hbc
      have hih := ih c θ (tCons (toHolTp θ defaultArgs (tpShift c k a)) α) ts (.all b) hf_bc hf hbc' hf'
      have hα := toHolTm_alpha_heq (tDrop c k θ)
        (congrArg (fun t => tCons t α) (toHolTp_tpShift c k θ defaultArgs a)) hf_bc hf
      exact (hih.trans hα).trans (castTy_heq _ _).symm
  | typeLam b ih =>
    cases hi with
    | @typeLam _ _ d hb =>
      have hbc_parts : tmFv b = 0 ∧ tmBindClosed b = true := by
        simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
      have hb0 : TmPlainInfer env .nil b d := tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
      have hb0' : TmPlainInfer env .nil (tmTShift (c + 1) k b) (tpShift (c + 1) k d) :=
        tmPlainInfer_tshift henv (c := c + 1) (k := k) hb0
      simp only [tmTShift, tpShift] at hbc' hi' ⊢
      rw [toHolTm_typeLam (tDrop c k θ) α hbc hbc_parts.2 (.typeLam hb) hb0,
          toHolTm_typeLam θ α hbc' (by simp [hbc_parts.2]) hi' hb0']
      have hih := ih (c + 1) (tCons (α 0) θ) (tTail α) .nil d hbc_parts.2 hb0
        (by simp [hbc_parts.2]) hb0'
      rw [tDrop_succ_tCons] at hih
      exact weakenNil_heq (toHolCtx_tshift c k θ ts)
        (by rw [toHolTp_tpShift, tDrop_succ_tCons]) hih
  | typeAll _ => cases hi

private theorem toHolVar_heq_tinst (d : Nat) {u : Tp} (hu : tpPlainShape u = true)
    (θ : Nat → Ty UNat) (ts : TpList) (i : UNat) (a : Tp)
    (h1 : tpsNthFn (tpsTInstFn d u ts) i.toNat = some (tpInst d u a))
    (h2 : tpsNthFn ts i.toNat = some a) :
    HEq (toHolVar θ (tpsTInstFn d u ts) i (tpInst d u a) h1)
        (toHolVar (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) ts i a h2) := by
  induction ts generalizing i with
  | nil => cases h2
  | cons b rest ih =>
    cases i with
    | z =>
      simp only [UNat.toNat_z, tpsTInstFn, tpsNthFn, Option.some.injEq] at h1 h2
      subst h2
      exact var_vz_heq (toHolCtx_tinst d hu θ rest) (toHolTp_tpInst d hu θ defaultArgs b)
    | s j =>
      simp only [UNat.toNat_s, tpsTInstFn, tpsNthFn] at h1 h2
      exact var_vs_heq (toHolCtx_tinst d hu θ rest) (toHolTp_tpInst d hu θ defaultArgs b)
        (toHolTp_tpInst d hu θ defaultArgs a) (ih j h1 h2)

theorem toHolTm_tmTInst {env : TermEnv} (henv : WellTypedEnv env)
    (d : Nat) {u : Tp} (hu : tpPlainShape u = true)
    (θ α : Nat → Ty UNat) (ts : TpList) (m : Tm) (ty : Tp)
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty)
    (hbc' : tmBindClosed (tmTInst d u m) = true)
    (hi' : TmPlainInfer env (tpsTInstFn d u ts) (tmTInst d u m) (tpInst d u ty)) :
    HEq (toHolTm env θ α (tpsTInstFn d u ts) (tmTInst d u m) (tpInst d u ty) hbc' hi')
        (toHolTm env (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) α ts m ty hbc hi) := by
  induction m generalizing d θ α ts ty with
  | db i =>
    cases hi with
    | db hnth =>
      simp only [tmTInst] at hbc' hi' ⊢
      unfold toHolTm
      by_cases hp : tpPlainShape ty = true
      · have hp' : tpPlainShape (tpInst d u ty) = true := by rw [tpPlainShape_tpInst_eq d hu]; exact hp
        simp only [hp, hp', ↓reduceDIte]
        refine (castTy_heq _ _).trans ?_
        refine (term_var_heq (toHolCtx_tinst d hu θ ts) (toHolTp_tpInst d hu θ defaultArgs ty)
          (toHolVar_heq_tinst d hu θ ts i ty _ hnth)).trans (castTy_heq _ _).symm
      · have hp' : ¬ tpPlainShape (tpInst d u ty) = true := by rw [tpPlainShape_tpInst_eq d hu]; exact hp
        simp only [hp, hp']
        exact term_const_heq (toHolCtx_tinst d hu θ ts) (toHolTp_tpInst d hu θ α ty)
  | prim _ | named _ =>
    exact term_const_heq (toHolCtx_tinst d hu θ ts) (toHolTp_tpInst d hu θ α ty)
  | app f x ihf ihx =>
    cases hi with
    | @app _ _ _ a _ hf hx =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      simp only [tmTInst] at hbc' hi' ⊢
      simp only [tmBindClosed, Bool.and_eq_true] at hbc'
      have hf' := tmPlainInfer_tinst henv (d := d) hu hf
      have hx' := tmPlainInfer_tinst henv (d := d) hu hx
      rw [toHolTm_app (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) α
            (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.app hf hx) hf hx,
          toHolTm_app θ α (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2 hi' hf' hx']
      exact term_app_heq_full (toHolCtx_tinst d hu θ ts)
        (toHolTp_tpInst d hu θ defaultArgs a) (toHolTp_tpInst d hu θ α ty)
        (ihf d θ α ts (.arr a ty) hbc.1 hf hbc'.1 hf')
        (ihx d θ defaultArgs ts a hbc.2 hx hbc'.2 hx')
  | lam a b ih =>
    cases hi with
    | @lam _ _ _ c hp hb =>
      simp only [tmTInst, tpInst] at hbc' hi' ⊢
      have hb' := tmPlainInfer_tinst henv (d := d) hu hb
      rw [toHolTm_lam (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) α hbc (.lam hp hb) hb,
          toHolTm_lam θ α hbc' hi' hb']
      exact term_lam_heq_full (toHolCtx_tinst d hu θ ts)
        (toHolTp_tpInst d hu θ defaultArgs a) (toHolTp_tpInst d hu θ α c)
        (ih d θ α (.cons a ts) c hbc hb hbc' hb')
  | imp p q ihp ihq =>
    cases hi with
    | imp hp hq =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      simp only [tmTInst, tpInst] at hbc' hi' ⊢
      simp only [tmBindClosed, Bool.and_eq_true] at hbc'
      have hp' := tmPlainInfer_tinst henv (d := d) hu hp
      have hq' := tmPlainInfer_tinst henv (d := d) hu hq
      rw [toHolTm_imp (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) α
            (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.imp hp hq) hp hq,
          toHolTm_imp θ α (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2 hi' hp' hq']
      exact term_imp_heq_full (toHolCtx_tinst d hu θ ts)
        (ihp d θ defaultArgs ts .prop hbc.1 hp hbc'.1 hp')
        (ihq d θ defaultArgs ts .prop hbc.2 hq hbc'.2 hq')
  | all a b ih =>
    cases hi with
    | all hp hb =>
      simp only [tmTInst, tpInst] at hbc' hi' ⊢
      have hb' := tmPlainInfer_tinst henv (d := d) hu hb
      rw [toHolTm_all (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) α hbc (.all hp hb) hb,
          toHolTm_all θ α hbc' hi' hb']
      exact term_all_heq_full (toHolCtx_tinst d hu θ ts)
        (toHolTp_tpInst d hu θ defaultArgs a)
        (ih d θ defaultArgs (.cons a ts) .prop hbc hb hbc' hb')
  | typeApp f a ih =>
    cases hi with
    | @typeApp _ _ _ b ha hf =>
      simp only [tmTInst] at hbc' hi' ⊢
      have ha' : tpPlainShape (tpInst d u a) = true := tpPlainShape_inst hu ha
      have hcomm : tpInst d u (tpInst 0 a b) = tpInst 0 (tpInst d u a) (tpInst (d + 1) u b) := by
        simpa [Nat.sub_zero] using tpInst_tpInst (d1 := 0) (d2 := d) (Nat.zero_le d) u a b
      have hf' : TmPlainInfer env (tpsTInstFn d u ts) (tmTInst d u f) (.all (tpInst (d + 1) u b)) :=
        tmPlainInfer_tinst henv (d := d) hu hf
      have hrew := toHolTm_ty_heq θ α hcomm hbc' hi' (hcomm ▸ hi')
      refine hrew.trans ?_
      rw [toHolTm_typeApp θ α hbc' ha' (hcomm ▸ hi') hf',
          toHolTm_typeApp (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) α hbc ha (.typeApp ha hf) hf]
      refine (castTy_heq _ _).trans ?_
      have hf_bc : tmBindClosed f = true := hbc
      have hih := ih d θ (tCons (toHolTp θ defaultArgs (tpInst d u a)) α) ts (.all b) hf_bc hf hbc' hf'
      have hα := toHolTm_alpha_heq (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ)
        (congrArg (fun t => tCons t α) (toHolTp_tpInst d hu θ defaultArgs a)) hf_bc hf
      exact (hih.trans hα).trans (castTy_heq _ _).symm
  | typeLam b ih =>
    cases hi with
    | @typeLam _ _ c hb =>
      have hbc_parts : tmFv b = 0 ∧ tmBindClosed b = true := by
        simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
      have hb0 : TmPlainInfer env .nil b c := tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
      have hb0' : TmPlainInfer env .nil (tmTInst (d + 1) u b) (tpInst (d + 1) u c) :=
        tmPlainInfer_tinst henv (d := d + 1) hu hb0
      simp only [tmTInst, tpInst] at hbc' hi' ⊢
      rw [toHolTm_typeLam (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) α hbc hbc_parts.2 (.typeLam hb) hb0,
          toHolTm_typeLam θ α hbc' (by simp [hbc_parts.2]) hi' hb0']
      have hih := ih (d + 1) (tCons (α 0) θ) (tTail α) .nil c hbc_parts.2 hb0
        (by simp [hbc_parts.2]) hb0'
      have hdrop : tDrop 0 (d + 1) (tCons (α 0) θ) = tDrop 0 d θ := by
        funext n; simp [tDrop, tCons]
      rw [hdrop, tInsert_succ_tCons] at hih
      exact weakenNil_heq (toHolCtx_tinst d hu θ ts)
        (by rw [toHolTp_tpInst (d + 1) hu, hdrop, tInsert_succ_tCons]) hih
  | typeAll _ => cases hi

/-- Exact HOL invariance under `tbeta`: `(.typeApp (.typeLam b) a)` and `tmTInst 0 a b` map to
the exact same HOL term. -/
theorem toHolTm_tbeta {env : TermEnv} (henv : WellTypedEnv env)
    (θ α : Nat → Ty UNat) (ts : TpList) {b : Tm} {a c : Tp}
    (ha : tpPlainShape a = true)
    (hbc : tmBindClosed (.typeApp (.typeLam b) a) = true)
    (hf : TmPlainInfer env ts (.typeLam b) (.all c))
    (hi : TmPlainInfer env ts (.typeApp (.typeLam b) a) (tpInst 0 a c))
    (hbc_t : tmBindClosed (tmTInst 0 a b) = true)
    (hi_t : TmPlainInfer env ts (tmTInst 0 a b) (tpInst 0 a c)) :
    toHolTm env θ α ts (.typeApp (.typeLam b) a) (tpInst 0 a c) hbc hi =
      toHolTm env θ α ts (tmTInst 0 a b) (tpInst 0 a c) hbc_t hi_t := by
  have hbc_parts : tmFv b = 0 ∧ tmBindClosed b = true := by
    simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
  have hb0 : TmPlainInfer env .nil b c := by
    cases hf with
    | typeLam hb => exact tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
  have hi_t0 : TmPlainInfer env .nil (tmTInst 0 a b) (tpInst 0 a c) :=
    tmPlainInfer_tinst henv (d := 0) ha hb0
  rw [toHolTm_typeApp θ α hbc ha hi hf,
      toHolTm_typeLam θ (tCons (toHolTp θ defaultArgs a) α) hbc hbc_parts.2 hf hb0,
      toHolTm_eq_weakenNil θ α ts (tmTInst 0 a b) (tpInst 0 a c) (by simp [hbc_parts.1]) hbc_t hi_t hi_t0]
  have hinst := toHolTm_tmTInst henv 0 ha θ α .nil b c hbc_parts.2 hb0 hbc_t hi_t0
  rw [tDrop_zero_zero, tInsert_zero] at hinst
  exact eq_of_heq ((castTy_heq _ _).trans (weakenNil_heq rfl (toHolTp_tpInst0 ha θ α c).symm hinst.symm))

/-- Exact HOL invariance under `teta`: `(.typeLam (.typeApp f (.var .z)))` and `r` (where
`tmTShift 0 1 r = f`) map to the exact same HOL term. -/
theorem toHolTm_teta {env : TermEnv} (henv : WellTypedEnv env)
    (θ α : Nat → Ty UNat) (ts : TpList) {f r : Tm} {c : Tp}
    (hsh : tmTShift 0 1 r = f)
    (hbc : tmBindClosed (.typeLam (.typeApp f (.var .z))) = true)
    (hi : TmPlainInfer env ts (.typeLam (.typeApp f (.var .z))) (.all c))
    (hbc_r : tmBindClosed r = true)
    (hi_r : TmPlainInfer env ts r (.all c)) :
    toHolTm env θ α ts (.typeLam (.typeApp f (.var .z))) (.all c) hbc hi =
      toHolTm env θ α ts r (.all c) hbc_r hi_r := by
  have hbc_parts : tmFv f = 0 ∧ tmBindClosed f = true := by
    simpa [tmBindClosed, tmFv, Bool.and_eq_true, beq_iff_eq] using hbc
  have hfv_r : tmFv r = 0 := by rw [← tmFv_tshift 0 1 r, hsh]; exact hbc_parts.1
  have hr0 : TmPlainInfer env .nil r (.all c) :=
    tmPlainInfer_ctx_agree (fun i hlt => by omega) hi_r
  have hf0 : TmPlainInfer env .nil f (.all (tpShift 1 1 c)) := by
    simpa [hsh, tpShift, tpsTShiftFn] using tmPlainInfer_tshift henv (c := 0) (k := 1) hr0
  have hc_eq : tpInst 0 (.var .z) (tpShift 1 1 c) = c :=
    tpInst_var0_tpShift1_gen 0 c
  have hta0 : TmPlainInfer env .nil (.typeApp f (.var .z)) c :=
    hc_eq ▸ TmPlainInfer.typeApp rfl hf0
  rw [toHolTm_typeLam θ α hbc hbc_parts.2 hi hta0,
      toHolTm_eq_weakenNil θ α ts r (.all c) hfv_r hbc_r hi_r hr0]
  congr 1
  have hbc_ta : tmBindClosed (.typeApp f (.var .z)) = true := hbc_parts.2
  have hta_heq := toHolTm_ty_heq (tCons (α 0) θ) (tTail α) hc_eq.symm
    hbc_ta hta0 (.typeApp rfl hf0)
  have hshift := toHolTm_tmTShift henv 0 1 (tCons (α 0) θ) α .nil r (.all c) hbc_r hr0
    (by rw [hsh]; exact hbc_parts.2) (by simpa [hsh, tpShift, tpsTShiftFn] using hf0)
  rw [tDrop_zero_one_tCons] at hshift
  refine eq_of_heq (hta_heq.trans ?_)
  rw [toHolTm_typeApp (tCons (α 0) θ) (tTail α) hbc_parts.2 rfl (.typeApp rfl hf0) hf0]
  refine (castTy_heq _ _).trans ?_
  have hstream : tCons (toHolTp (tCons (α 0) θ) defaultArgs (.var .z)) (tTail α) = α := by
    simpa [toHolTp] using tCons_head_tail α
  have hα := toHolTm_alpha_heq (tCons (α 0) θ) hstream hbc_parts.2 hf0
  refine hα.trans ?_
  subst hsh
  exact hshift

/-! ## Section 4: Termination of `TmNf` and `normalizingGenEnv_of_wellTyped` -/

private theorem renSub_lift_betaEtaStar {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat}
    {s s' : Term MegConst Γ₁ τ₁} {t : Term MegConst Γ₂ τ₂}
    (h : RenSub ⟨Γ₁, τ₁, s⟩ ⟨Γ₂, τ₂, t⟩) (hstar : BetaEtaStar s s') :
    ∃ t', BetaEtaStar t t' ∧ RenSub ⟨Γ₁, τ₁, s'⟩ ⟨Γ₂, τ₂, t'⟩ := by
  induction hstar with
  | refl => exact ⟨t, .refl, h⟩
  | tail _ hstep ih =>
    obtain ⟨t₁, hs₁, hr₁⟩ := ih
    obtain ⟨t₂, hstep₂, hr₂⟩ := renSub_lift_betaEta hr₁ hstep
    exact ⟨t₂, hs₁.tail hstep₂, hr₂⟩

private theorem transGen_betaEtaOrSub_of_star_step {Γ : Mettapedia.Logic.HOL.Ctx UNat} {τ : Ty UNat}
    {t t₁ t₂ : Term MegConst Γ τ}
    (hstar : BetaEtaStar t t₁) (hstep : BetaEtaStep t₁ t₂) :
    Relation.TransGen (BetaEtaOrSub (Base := UNat) (Const := MegConst))
      ⟨Γ, τ, t₂⟩ ⟨Γ, τ, t⟩ := by
  induction hstar generalizing t₂ with
  | refl => exact .single (.step hstep)
  | @tail b c _ hbc ih =>
    exact .head (.step hstep) (ih hbc)

private theorem renSub_castTy_left {Γ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat} (h : τ₁ = τ₂)
    {t : Term MegConst Γ τ₁} {u : HolNode UNat MegConst}
    (hsub : RenSub ⟨Γ, τ₂, castTy h t⟩ u) : RenSub ⟨Γ, τ₁, t⟩ u := by
  cases h; exact hsub

/-- Every `tmBindClosed` well-typed term reaches a beta-eta normal form (`TmNf`) whose HOL
translation is reachable by `BetaEtaStar`. Reuses `BetaEtaNormalization.stronglyNormalizing`
directly via `acc_betaEtaOrSub`. -/
theorem tmNf_exists_of_plainInfer_aux {env : TermEnv} (henv : WellTypedEnv env)
    (node : HolNode UNat MegConst)
    (hacc : Acc (Relation.TransGen (BetaEtaOrSub (Base := UNat) (Const := MegConst))) node) :
    ∀ (sz : Nat) (θ α : Nat → Ty UNat) (ts : TpList) (m : Tm) (ty : Tp)
      (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty),
      tmSize m ≤ sz →
      RenSub ⟨toHolCtx θ ts, toHolTp θ α ty, toHolTm env θ α ts m ty hbc hi⟩ node →
      ∃ r, ∃ hnf : TmNf m r,
        BetaEtaStar (toHolTm env θ α ts m ty hbc hi)
          (toHolTm env θ α ts r ty (tmNf_props hnf hbc).1
            (tmNf_preserves_plainInfer henv hnf hbc hi)) := by
  induction hacc with
  | intro node _ ih_node =>
    intro sz
    induction sz with
    | zero =>
      intro θ α ts m ty hbc hi hsz _
      cases m <;> simp [tmSize] at hsz
    | succ k ih_sz =>
      intro θ α ts m ty hbc hi hsz hsub
      cases m with
      | db i => exact ⟨.db i, .db, .refl⟩
      | named n => exact ⟨.named n, .named, .refl⟩
      | prim i => exact ⟨.prim i, .prim, .refl⟩
      | app f x =>
        cases hi with
        | @app _ _ _ a _ hf hx =>
          have hbc_parts : tmBindClosed f = true ∧ tmBindClosed x = true := by
            simpa [tmBindClosed, Bool.and_eq_true] using hbc
          have happ_eq := toHolTm_app θ α hbc hbc_parts.1 hbc_parts.2 (.app hf hx) hf hx
          have hsub_app : RenSub
              ⟨toHolCtx θ ts, toHolTp θ α ty,
                .app (toHolTm env θ α ts f (.arr a ty) hbc_parts.1 hf)
                     (toHolTm env θ defaultArgs ts x a hbc_parts.2 hx)⟩ node := by
            simpa [happ_eq] using hsub
          have hlt_f : Relation.TransGen (BetaEtaOrSub (Base := UNat) (Const := MegConst))
              ⟨toHolCtx θ ts, toHolTp θ α (.arr a ty),
                toHolTm env θ α ts f (.arr a ty) hbc_parts.1 hf⟩ node := by
            cases hsub_app with
            | refl ρ _ =>
              exact .single (.sub (.refl ρ _) (.appFun _ _))
            | step hrm himm =>
              exact .single (.sub (renSub_trans (.step (renSub_refl_id _) (.appFun _ _)) hrm) himm)
          have hlt_x : Relation.TransGen (BetaEtaOrSub (Base := UNat) (Const := MegConst))
              ⟨toHolCtx θ ts, toHolTp θ defaultArgs a,
                toHolTm env θ defaultArgs ts x a hbc_parts.2 hx⟩ node := by
            cases hsub_app with
            | refl ρ _ =>
              exact .single (.sub (.refl ρ _) (.appArg _ _))
            | step hrm himm =>
              exact .single (.sub (renSub_trans (.step (renSub_refl_id _) (.appArg _ _)) hrm) himm)
          obtain ⟨f2, hnf_f, hstar_f⟩ :=
            ih_node _ hlt_f (tmSize f) θ α ts f (.arr a ty) hbc_parts.1 hf (Nat.le_refl _)
              (renSub_refl_id _)
          obtain ⟨x2, hnf_x, hstar_x⟩ :=
            ih_node _ hlt_x (tmSize x) θ defaultArgs ts x a hbc_parts.2 hx (Nat.le_refl _)
              (renSub_refl_id _)
          have hf2_bc := (tmNf_props hnf_f hbc_parts.1).1
          have hx2_bc := (tmNf_props hnf_x hbc_parts.2).1
          have hf2_inf := tmNf_preserves_plainInfer henv hnf_f hbc_parts.1 hf
          have hx2_inf := tmNf_preserves_plainInfer henv hnf_x hbc_parts.2 hx
          have hstar_fx : BetaEtaStar (toHolTm env θ α ts (.app f x) ty hbc (.app hf hx))
              (toHolTm env θ α ts (.app f2 x2) ty
                (by simp [tmBindClosed, hf2_bc, hx2_bc]) (.app hf2_inf hx2_inf)) := by
            rw [happ_eq, toHolTm_app θ α (by simp [tmBindClosed, hf2_bc, hx2_bc]) hf2_bc hx2_bc
                  (.app hf2_inf hx2_inf) hf2_inf hx2_inf]
            exact betaEtaStar_app hstar_f hstar_x
          cases f2 with
          | lam a' body =>
            cases hf2_inf with
            | lam ha_pl hbody_inf =>
              let t := tmInst 0 x2 body
              have hbody_bc : tmBindClosed body = true := hf2_bc
              have ht_bc : tmBindClosed t = true := tmBindClosed_inst hx2_bc hbody_bc
              have ht_inf : TmPlainInfer env ts t ty := tmPlainInfer_inst0 hx2_inf hbody_bc hbody_inf
              have hbeta_step : BetaEtaStep
                  (toHolTm env θ α ts (.app (.lam a body) x2) ty
                    (by simp [tmBindClosed, hbody_bc, hx2_bc]) (.app (.lam ha_pl hbody_inf) hx2_inf))
                  (toHolTm env θ α ts t ty ht_bc ht_inf) := by
                rw [toHolTm_app θ α (by simp [tmBindClosed, hbody_bc, hx2_bc]) hf2_bc hx2_bc
                      (.app (.lam ha_pl hbody_inf) hx2_inf) (.lam ha_pl hbody_inf) hx2_inf,
                    toHolTm_lam θ α hf2_bc (.lam ha_pl hbody_inf) hbody_inf,
                    toHolTm_tmInst0 θ α ts ha_pl x2 body ty hx2_bc hx2_inf hbody_bc hbody_inf ht_bc ht_inf]
                exact .inl ⟨.beta _ _⟩
              obtain ⟨node1, hstar_node, hsub1⟩ := renSub_lift_betaEtaStar hsub hstar_fx
              obtain ⟨node2, hstep_node, hsub2⟩ := renSub_lift_betaEta hsub1 hbeta_step
              have hlt_node : Relation.TransGen (BetaEtaOrSub (Base := UNat) (Const := MegConst))
                  ⟨node.1, node.2.1, node2⟩ node :=
                transGen_betaEtaOrSub_of_star_step hstar_node hstep_node
              obtain ⟨r, hnf_t, hstar_t⟩ :=
                ih_node _ hlt_node (tmSize t) θ α ts t ty ht_bc ht_inf (Nat.le_refl _) hsub2
              exact ⟨r, .app hnf_f hnf_x (.beta (tmInst_iff.mpr rfl) hnf_t),
                (hstar_fx.tail hbeta_step).trans hstar_t⟩
          | db _ => exact ⟨_, .app hnf_f hnf_x .db, hstar_fx⟩
          | named _ => exact ⟨_, .app hnf_f hnf_x .named, hstar_fx⟩
          | prim _ => exact ⟨_, .app hnf_f hnf_x .prim, hstar_fx⟩
          | app _ _ => exact ⟨_, .app hnf_f hnf_x .app, hstar_fx⟩
          | imp _ _ => exact ⟨_, .app hnf_f hnf_x .imp, hstar_fx⟩
          | all _ _ => exact ⟨_, .app hnf_f hnf_x .all, hstar_fx⟩
          | typeApp _ _ => exact ⟨_, .app hnf_f hnf_x .typeApp, hstar_fx⟩
          | typeLam _ => exact ⟨_, .app hnf_f hnf_x .typeLam, hstar_fx⟩
          | typeAll _ => exact ⟨_, .app hnf_f hnf_x .typeAll, hstar_fx⟩
      | lam a b =>
        cases hi with
        | @lam _ _ _ c ha_pl hb =>
          have hlam_eq := toHolTm_lam θ α hbc (.lam ha_pl hb) hb
          have hsub_lam : RenSub
              ⟨toHolCtx θ ts, toHolTp θ α (.arr a c),
                .lam (toHolTm env θ α (.cons a ts) b c hbc hb)⟩ node := by
            simpa [hlam_eq] using hsub
          have hlt_b : Relation.TransGen (BetaEtaOrSub (Base := UNat) (Const := MegConst))
              ⟨toHolCtx θ (.cons a ts), toHolTp θ α c,
                toHolTm env θ α (.cons a ts) b c hbc hb⟩ node := by
            cases hsub_lam with
            | refl ρ _ => exact .single (.sub (.refl (Rename.lift ρ) _) (.lam _))
            | step hrm himm =>
              exact .single (.sub (renSub_trans (.step (renSub_refl_id _) (.lam _)) hrm) himm)
          obtain ⟨b2, hnf_b, hstar_b⟩ :=
            ih_node _ hlt_b (tmSize b) θ α (.cons a ts) b c hbc hb (Nat.le_refl _) (renSub_refl_id _)
          have hb2_bc := (tmNf_props hnf_b hbc).1
          have hb2_inf := tmNf_preserves_plainInfer henv hnf_b hbc hb
          obtain ⟨r, hnflam⟩ := nfLam_exists a b2
          have hstar_lam : BetaEtaStar (toHolTm env θ α ts (.lam a b) (.arr a c) hbc (.lam ha_pl hb))
              (toHolTm env θ α ts (.lam a b2) (.arr a c) hb2_bc (.lam ha_pl hb2_inf)) := by
            rw [hlam_eq, toHolTm_lam θ α hb2_bc (.lam ha_pl hb2_inf) hb2_inf]
            exact betaEtaStar_lam hstar_b
          cases hnflam with
          | @app _ f0 _ _ heta =>
            cases heta with
            | eta hfree hdown =>
              have hsh : tmShift 0 1 r = f0 := tmDown_sound hdown
              have hr0_bc : tmBindClosed r = true :=
                tmBindClosed_of_tmDown hdown (by simpa [tmBindClosed] using hb2_bc)
              have hr0_inf : TmPlainInfer env ts r (.arr a c) :=
                nfLam_preserves_plainInfer (.app (.eta hfree hdown)) ha_pl hb2_inf
              have heta_step : BetaEtaStep
                  (toHolTm env θ α ts (.lam a (.app f0 (.db .z))) (.arr a c) hb2_bc (.lam ha_pl hb2_inf))
                  (toHolTm env θ α ts r (.arr a c) hr0_bc hr0_inf) := by
                cases hb2_inf with
                | @app _ _ _ a' _ hf0 hdb0 =>
                  cases hdb0 with
                  | db hnth =>
                    simp only [UNat.toNat_z, tpsNthFn, Option.some.injEq] at hnth
                    subst hnth
                    have hf0_bc : tmBindClosed f0 = true := by simpa [tmBindClosed] using hb2_bc
                    have hlam_bc : tmBindClosed (.lam a (.app f0 (.db .z))) = true := hb2_bc
                    have hdb_inf : TmPlainInfer env (.cons a ts) (.db .z) a := .db rfl
                    rw [toHolTm_lam θ α hlam_bc (.lam ha_pl (.app hf0 hdb_inf)) (.app hf0 hdb_inf),
                        toHolTm_app θ α hb2_bc hf0_bc rfl (.app hf0 hdb_inf) hf0 hdb_inf]
                    have hf0_hol : toHolTm env θ α (.cons a ts) f0 (.arr a c) hf0_bc hf0 =
                        weaken (toHolTm env θ α ts r (.arr a c) hr0_bc hr0_inf) := by
                      subst hsh
                      exact toHolTm_tmShift01 θ α a ts r (.arr a c) hr0_bc hr0_inf hf0_bc hf0
                    have hdb_hol : toHolTm env θ defaultArgs (.cons a ts) (.db .z) a rfl hdb_inf =
                        .var .vz := by
                      simp [toHolTm, ha_pl, toHolVar]
                    rw [hf0_hol, hdb_hol]
                    exact .inr (.eta _)
              exact ⟨r, .lam hnf_b (.app (.eta hfree hdown)), hstar_lam.tail heta_step⟩
            | etaFree hfree => exact ⟨_, .lam hnf_b (.app (.etaFree hfree)), hstar_lam⟩
            | noDb => exact ⟨_, .lam hnf_b (.app .noDb), hstar_lam⟩
            | noNamed => exact ⟨_, .lam hnf_b (.app .noNamed), hstar_lam⟩
            | noPrim => exact ⟨_, .lam hnf_b (.app .noPrim), hstar_lam⟩
            | noApp => exact ⟨_, .lam hnf_b (.app .noApp), hstar_lam⟩
            | noLam => exact ⟨_, .lam hnf_b (.app .noLam), hstar_lam⟩
            | noImp => exact ⟨_, .lam hnf_b (.app .noImp), hstar_lam⟩
            | noAll => exact ⟨_, .lam hnf_b (.app .noAll), hstar_lam⟩
            | noTApp => exact ⟨_, .lam hnf_b (.app .noTApp), hstar_lam⟩
            | noTLam => exact ⟨_, .lam hnf_b (.app .noTLam), hstar_lam⟩
            | noTAll => exact ⟨_, .lam hnf_b (.app .noTAll), hstar_lam⟩
          | db => exact ⟨_, .lam hnf_b .db, hstar_lam⟩
          | named => exact ⟨_, .lam hnf_b .named, hstar_lam⟩
          | prim => exact ⟨_, .lam hnf_b .prim, hstar_lam⟩
          | lam => exact ⟨_, .lam hnf_b .lam, hstar_lam⟩
          | imp => exact ⟨_, .lam hnf_b .imp, hstar_lam⟩
          | all => exact ⟨_, .lam hnf_b .all, hstar_lam⟩
          | typeApp => exact ⟨_, .lam hnf_b .typeApp, hstar_lam⟩
          | typeLam => exact ⟨_, .lam hnf_b .typeLam, hstar_lam⟩
          | typeAll => exact ⟨_, .lam hnf_b .typeAll, hstar_lam⟩
      | imp p q =>
        cases hi with
        | imp hp hq =>
          have hbc_parts : tmBindClosed p = true ∧ tmBindClosed q = true := by
            simpa [tmBindClosed, Bool.and_eq_true] using hbc
          have himp_eq := toHolTm_imp θ α hbc hbc_parts.1 hbc_parts.2 (.imp hp hq) hp hq
          have hsub_imp : RenSub
              ⟨toHolCtx θ ts, .prop,
                .imp (toHolTm env θ defaultArgs ts p .prop hbc_parts.1 hp)
                     (toHolTm env θ defaultArgs ts q .prop hbc_parts.2 hq)⟩ node := by
            simpa [himp_eq, toHolTp] using hsub
          have hlt_p : Relation.TransGen (BetaEtaOrSub (Base := UNat) (Const := MegConst))
              ⟨toHolCtx θ ts, .prop, toHolTm env θ defaultArgs ts p .prop hbc_parts.1 hp⟩ node := by
            cases hsub_imp with
            | refl ρ _ => exact .single (.sub (.refl ρ _) (.impLeft _ _))
            | step hrm himm =>
              exact .single (.sub (renSub_trans (.step (renSub_refl_id _) (.impLeft _ _)) hrm) himm)
          have hlt_q : Relation.TransGen (BetaEtaOrSub (Base := UNat) (Const := MegConst))
              ⟨toHolCtx θ ts, .prop, toHolTm env θ defaultArgs ts q .prop hbc_parts.2 hq⟩ node := by
            cases hsub_imp with
            | refl ρ _ => exact .single (.sub (.refl ρ _) (.impRight _ _))
            | step hrm himm =>
              exact .single (.sub (renSub_trans (.step (renSub_refl_id _) (.impRight _ _)) hrm) himm)
          obtain ⟨p2, hnf_p, hstar_p⟩ :=
            ih_node _ hlt_p (tmSize p) θ defaultArgs ts p .prop hbc_parts.1 hp (Nat.le_refl _)
              (renSub_refl_id _)
          obtain ⟨q2, hnf_q, hstar_q⟩ :=
            ih_node _ hlt_q (tmSize q) θ defaultArgs ts q .prop hbc_parts.2 hq (Nat.le_refl _)
              (renSub_refl_id _)
          refine ⟨.imp p2 q2, .imp hnf_p hnf_q, ?_⟩
          rw [himp_eq, toHolTm_imp θ α _ (tmNf_props hnf_p hbc_parts.1).1 (tmNf_props hnf_q hbc_parts.2).1 _
                (tmNf_preserves_plainInfer henv hnf_p hbc_parts.1 hp)
                (tmNf_preserves_plainInfer henv hnf_q hbc_parts.2 hq)]
          exact betaEtaStar_imp hstar_p hstar_q
      | all a b =>
        cases hi with
        | all ha_pl hb =>
          have hall_eq := toHolTm_all θ α hbc (.all ha_pl hb) hb
          have hsub_all : RenSub
              ⟨toHolCtx θ ts, .prop,
                .all (toHolTm env θ defaultArgs (.cons a ts) b .prop hbc hb)⟩ node := by
            simpa [hall_eq, toHolTp] using hsub
          have hlt_b : Relation.TransGen (BetaEtaOrSub (Base := UNat) (Const := MegConst))
              ⟨toHolCtx θ (.cons a ts), .prop,
                toHolTm env θ defaultArgs (.cons a ts) b .prop hbc hb⟩ node := by
            cases hsub_all with
            | refl ρ _ => exact .single (.sub (.refl (Rename.lift ρ) _) (.all _))
            | step hrm himm =>
              exact .single (.sub (renSub_trans (.step (renSub_refl_id _) (.all _)) hrm) himm)
          obtain ⟨b2, hnf_b, hstar_b⟩ :=
            ih_node _ hlt_b (tmSize b) θ defaultArgs (.cons a ts) b .prop hbc hb (Nat.le_refl _)
              (renSub_refl_id _)
          refine ⟨.all a b2, .all hnf_b, ?_⟩
          rw [hall_eq, toHolTm_all θ α _ _ (tmNf_preserves_plainInfer henv hnf_b hbc hb)]
          exact betaEtaStar_all hstar_b
      | typeApp f a =>
        cases hi with
        | @typeApp _ _ _ b ha hf =>
          have hta_eq := toHolTm_typeApp θ α hbc ha (.typeApp ha hf) hf
          have hsub_f : RenSub
              ⟨toHolCtx θ ts, toHolTp θ (tCons (toHolTp θ defaultArgs a) α) (.all b),
                toHolTm env θ (tCons (toHolTp θ defaultArgs a) α) ts f (.all b) hbc hf⟩ node := by
            rw [hta_eq] at hsub
            exact renSub_castTy_left _ hsub
          have hsz_f : tmSize f ≤ k := by simp only [tmSize] at hsz; omega
          obtain ⟨f2, hnf_f, hstar_f⟩ :=
            ih_sz θ (tCons (toHolTp θ defaultArgs a) α) ts f (.all b) hbc hf hsz_f hsub_f
          have ⟨hf2_bc, hf2_bn, hf2_ef, _⟩ := tmNf_props hnf_f hbc
          have hf2_inf := tmNf_preserves_plainInfer henv hnf_f hbc hf
          have hstar_ta : BetaEtaStar
              (toHolTm env θ α ts (.typeApp f a) (tpInst 0 a b) hbc (.typeApp ha hf))
              (toHolTm env θ α ts (.typeApp f2 a) (tpInst 0 a b) hf2_bc (.typeApp ha hf2_inf)) := by
            rw [hta_eq, toHolTm_typeApp θ α hf2_bc ha (.typeApp ha hf2_inf) hf2_inf]
            exact betaEtaStar_castTy _ hstar_f
          cases f2 with
          | typeLam body =>
            let t := tmTInst 0 a body
            have ht_bn : isBetaNormal t = true := isBetaNormal_tinst hf2_bn
            have ht_ef : isEtaFree t = true := isEtaFree_tinst (isEtaFree_typeLam_body hf2_ef)
            have hnf_t : TmNf t t := tmNf_of_betaNormal_etaFree ht_bn ht_ef
            have hnf_all : TmNf (.typeApp f a) t :=
              .typeApp hnf_f (.tbeta (tmTInst_iff.mpr rfl) hnf_t)
            refine ⟨t, hnf_all, ?_⟩
            have htb := toHolTm_tbeta henv θ α ts ha hf2_bc hf2_inf (.typeApp ha hf2_inf)
              (tmNf_props hnf_all hbc).1 (tmNf_preserves_plainInfer henv hnf_all hbc (.typeApp ha hf))
            exact htb ▸ hstar_ta
          | db _ => exact ⟨_, .typeApp hnf_f .db, hstar_ta⟩
          | named _ => exact ⟨_, .typeApp hnf_f .named, hstar_ta⟩
          | prim _ => exact ⟨_, .typeApp hnf_f .prim, hstar_ta⟩
          | app _ _ => exact ⟨_, .typeApp hnf_f .app, hstar_ta⟩
          | lam _ _ => exact ⟨_, .typeApp hnf_f .lam, hstar_ta⟩
          | imp _ _ => exact ⟨_, .typeApp hnf_f .imp, hstar_ta⟩
          | all _ _ => exact ⟨_, .typeApp hnf_f .all, hstar_ta⟩
          | typeApp _ _ => exact ⟨_, .typeApp hnf_f .typeApp, hstar_ta⟩
          | typeAll _ => exact ⟨_, .typeApp hnf_f .typeAll, hstar_ta⟩
      | typeLam b =>
        cases hi with
        | @typeLam _ _ c hb =>
          have hbc_parts : tmFv b = 0 ∧ tmBindClosed b = true := by
            simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
          have hb0 : TmPlainInfer env .nil b c := tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
          have htl_eq := toHolTm_typeLam θ α hbc hbc_parts.2 (.typeLam hb) hb0
          have hsub_b : RenSub
              ⟨toHolCtx (tCons (α 0) θ) .nil, toHolTp (tCons (α 0) θ) (tTail α) c,
                toHolTm env (tCons (α 0) θ) (tTail α) .nil b c hbc_parts.2 hb0⟩ node := by
            rw [htl_eq] at hsub
            exact renSub_trans (.refl (emptyRename (toHolCtx θ ts)) _) hsub
          have hsz_b : tmSize b ≤ k := by simp only [tmSize] at hsz; omega
          obtain ⟨b2, hnf_b, hstar_b⟩ :=
            ih_sz (tCons (α 0) θ) (tTail α) .nil b c hbc_parts.2 hb0 hsz_b hsub_b
          have hb2_bc := (tmNf_props hnf_b hbc_parts.2).1
          have hb2_inf0 := tmNf_preserves_plainInfer henv hnf_b hbc_parts.2 hb0
          have hb2_fv : tmFv b2 = 0 := by
            have := tmPlainInfer_fv_le hb2_inf0; simp only [tpsLenFn] at this; omega
          have htl2_bc : tmBindClosed (.typeLam b2) = true := by
            simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq]; exact ⟨hb2_fv, hb2_bc⟩
          have hb2_inf : TmPlainInfer env (tpsShift1Fn ts) b2 c :=
            tmPlainInfer_ctx_agree (fun i hlt => by omega) hb2_inf0
          have hstar_tl : BetaEtaStar
              (toHolTm env θ α ts (.typeLam b) (.all c) hbc (.typeLam hb))
              (toHolTm env θ α ts (.typeLam b2) (.all c) htl2_bc (.typeLam hb2_inf)) := by
            rw [htl_eq, toHolTm_typeLam θ α htl2_bc hb2_bc (.typeLam hb2_inf) hb2_inf0]
            exact betaEtaStar_rename (emptyRename (toHolCtx θ ts)) hstar_b
          obtain ⟨r, hnftlam⟩ := nfTLam_exists b2
          cases hnftlam with
          | @typeApp f0 _ _ hteta =>
            cases hteta with
            | teta htfree htdown =>
              have hsh : tmTShift 0 1 r = f0 := tmTDown_sound htdown
              have hnf_all : TmNf (.typeLam b) r :=
                .typeLam hnf_b (.typeApp (.teta htfree htdown))
              refine ⟨r, hnf_all, ?_⟩
              have hte := toHolTm_teta henv θ α ts hsh htl2_bc (.typeLam hb2_inf)
                (tmNf_props hnf_all hbc).1 (tmNf_preserves_plainInfer henv hnf_all hbc (.typeLam hb))
              exact hte ▸ hstar_tl
            | tetaFree htfree => exact ⟨_, .typeLam hnf_b (.typeApp (.tetaFree htfree)), hstar_tl⟩
            | noVar => exact ⟨_, .typeLam hnf_b (.typeApp .noVar), hstar_tl⟩
            | noProp => exact ⟨_, .typeLam hnf_b (.typeApp .noProp), hstar_tl⟩
            | noBase => exact ⟨_, .typeLam hnf_b (.typeApp .noBase), hstar_tl⟩
            | noArr => exact ⟨_, .typeLam hnf_b (.typeApp .noArr), hstar_tl⟩
            | noAll => exact ⟨_, .typeLam hnf_b (.typeApp .noAll), hstar_tl⟩
          | db => exact ⟨_, .typeLam hnf_b .db, hstar_tl⟩
          | named => exact ⟨_, .typeLam hnf_b .named, hstar_tl⟩
          | prim => exact ⟨_, .typeLam hnf_b .prim, hstar_tl⟩
          | app => exact ⟨_, .typeLam hnf_b .app, hstar_tl⟩
          | lam => exact ⟨_, .typeLam hnf_b .lam, hstar_tl⟩
          | imp => exact ⟨_, .typeLam hnf_b .imp, hstar_tl⟩
          | all => exact ⟨_, .typeLam hnf_b .all, hstar_tl⟩
          | typeLam => exact ⟨_, .typeLam hnf_b .typeLam, hstar_tl⟩
          | typeAll => exact ⟨_, .typeLam hnf_b .typeAll, hstar_tl⟩
      | typeAll _ => cases hi

/-- Every `tmBindClosed` well-typed term reaches a beta-eta normal form (`TmNf`). -/
theorem tmNf_exists_of_plainInfer {env : TermEnv} (henv : WellTypedEnv env)
    {ts : TpList} {m : Tm} {ty : Tp}
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty) :
    ∃ r, TmNf m r := by
  let t := toHolTm env defaultArgs defaultArgs ts m ty hbc hi
  have hacc : Acc (Relation.TransGen (BetaEtaOrSub (Base := UNat) (Const := MegConst)))
      ⟨toHolCtx defaultArgs ts, toHolTp defaultArgs defaultArgs ty, t⟩ :=
    (acc_betaEtaOrSub t).transGen
  obtain ⟨r, hnf, _⟩ :=
    tmNf_exists_of_plainInfer_aux henv _ hacc (tmSize m) defaultArgs defaultArgs ts m ty hbc hi
      (Nat.le_refl _) (renSub_refl_id t)
  exact ⟨r, hnf⟩

/-- Every `tmBindClosed` generalized proposition reaches a beta-eta normal form (`TmNf`). -/
theorem tmNf_exists_of_genProp {env : TermEnv} (henv : WellTypedEnv env)
    {ts : TpList} {m : Tm}
    (hbc : tmBindClosed m = true) (hg : TmGenProp env ts m) :
    ∃ r, TmNf m r := by
  induction hg with
  | @typeAll _ m' _ ih =>
    have hbc' : tmBindClosed m' = true := by
      simp only [tmBindClosed, Bool.and_eq_true] at hbc; exact hbc.2
    obtain ⟨r, hr⟩ := ih hbc'
    exact ⟨.typeAll r, .typeAll hr⟩
  | imp _ _ ihp ihq =>
    simp only [tmBindClosed, Bool.and_eq_true] at hbc
    obtain ⟨rp, hrp⟩ := ihp hbc.1
    obtain ⟨rq, hrq⟩ := ihq hbc.2
    exact ⟨.imp rp rq, .imp hrp hrq⟩
  | all _ _ ih =>
    obtain ⟨rb, hrb⟩ := ih hbc
    exact ⟨.all _ rb, .all hrb⟩
  | ofInfer hi =>
    exact tmNf_exists_of_plainInfer henv hbc hi

/-- **Step 2 Headline Theorem**: Every well-typed, ranked-acyclic Megalodon theory is
normalizing (`NormalizingGenEnv`), discharging the normalization assumption via
`Mettapedia.Logic.HOL.BetaEtaNormalization.stronglyNormalizing`. -/
theorem normalizingGenEnv_of_wellTyped {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt) :
    NormalizingGenEnv env where
  norm_infer ts m ty hbc hi := by
    obtain ⟨d, hd⟩ := tmDeltaTT_exists_of_rankedAcyclic hacyc m
    have hdbc := tmDeltaTT_bindClosed henv.closedProtDefs hd hbc
    have hdi := tmDeltaTT_preserves_plainInfer henv hd hi
    obtain ⟨r, hr⟩ := tmNf_exists_of_plainInfer henv hdbc hdi
    exact ⟨r, .mk hd hr⟩
  norm_genProp ts m hbc hg := by
    obtain ⟨d, hd⟩ := tmDeltaTT_exists_of_rankedAcyclic hacyc m
    have hdbc := tmDeltaTT_bindClosed henv.closedProtDefs hd hbc
    have hdg := tmDeltaTT_preserves_genProp henv hd hg
    obtain ⟨r, hr⟩ := tmNf_exists_of_genProp henv hdbc hdg
    exact ⟨r, .mk hd hr⟩


end Normalization

/-- **Headline Theorem 3 (Lazy Proof Inference Soundness):**
Under a well-typed ranked-acyclic theory `(env, kt)` with plain-typed `Pf.typeApp` arguments
(with normalization discharged automatically via `normalizingGenEnv_of_wellTyped`), every
proposition `q` inferred by `pf.lazy` is `tmBindClosed`, a generalized proposition `TmGenProp`,
and normalizes (`tm.norm.tt`) to the exact normal proposition `q_nf` inferred by reference `pf.ref`
in the normalized context! -/
theorem pfLazy_refines_pfRef {env : TermEnv} {kt : KnownTrie}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt) (hacyc : RankedAcyclic env.tt)
    {d : UNat} {ts : TpList} {hs hs_nf : TmList} {e : Pf} {q : Tm}
    (hctx : PlainCtx ts)
    (hhs_bc : tmsBindClosed hs = true) (hhs_gp : TmsGenProps env ts hs)
    (hhs_nf : TmsNormTT env.tt hs hs_nf)
    (he_prot : pfProt e = true)
    (hlazy : PfLazy env kt (.ctx d ts hs) e q) :
    tmBindClosed q = true ∧ TmGenProp env ts q ∧
      ∃ q_nf, PfRefIdx env kt (.ctx d ts hs_nf) e q_nf ∧ TmNormTT env.tt q q_nf := by
  have hnorm : NormalizingGenEnv env := normalizingGenEnv_of_wellTyped henv hacyc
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
    have hp_gp : TmGenProp env ts p := tmGenProp_append (ts1 := .nil) (ts2 := ts) (tmGenProp_of_isPropEnv hp_prop)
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
        have hbnf_gp := tmNf_preserves_genProp henv hnfb hdb_bc (tmDeltaTT_preserves_genProp henv hdb hb_gp)
        have hi_bc : tmBindClosed (tmInst 0 m2 b_nf) = true := tmBindClosed_inst hm2_bc hbnf_bc
        have hi_gp : TmGenProp env ts0 (tmInst 0 m2 b_nf) := tmGenProp_inst0 hm2_inf hbnf_bc hbnf_gp
        obtain ⟨r_nf, hr_nf⟩ := hnorm.norm_genProp ts0 (tmInst 0 m2 b_nf) hi_bc hi_gp
        obtain ⟨r_nf', hr_nf'⟩ := hnorm.norm_genProp ts0 r hr_bc hr_gp
        have hdi_self : TmDeltaTT env.tt (tmInst 0 m2 b_nf) (tmInst 0 m2 b_nf) :=
          tmDeltaTT_of_defsFree (tmDefsFree_inst (tmDeltaTT_defsFree hdm) (tmNf_defsFree hnfb (tmDeltaTT_defsFree hdb)))
        have hdr_inst : TmDeltaTT env.tt r (tmInst 0 m2 db) := hr_eq ▸ tmDeltaTT_inst hclosed hdm hdb
        have hrr_eq : r_nf = r_nf' :=
          tmNormTT_eq_of_econv_genProp henv hctx hi_bc hr_bc hi_gp hr_gp hr_nf hr_nf' (fun d1 d2 hd1 hd2 => by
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
      ih (plainCtx_cons ha hctx) (tmsBindClosed_shift1 hhs_bc) (tmsGenProps_shift1 hhs_gp) hhs2_nf he_prot rfl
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
    have hfv0 : tmFv q = 0 := by have := tmGenProp_fv_le hq_gp; simp only [tpsLenFn] at this; omega
    cases hq_nf with
    | mk hdq hnfq =>
      exact ⟨by simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq]; exact ⟨hfv0, hq_bc⟩,
        .typeAll hq_gp, .typeAll q_nf, .typeLam hq_ref, .mk (.typeAll hdq) (.typeAll hnfq)⟩

/-- **Headline Theorem 4 (Lazy Theorem Checking Soundness):**
If `thm.check.lazy` accepts theorem statement `p` with proof `e` in a well-typed ranked-acyclic
indexed theory `(env, kt)`, then the reference kernel `thm.check` accepts `(p, e)`.
Normalization is discharged via `normalizingGenEnv_of_wellTyped` and plain type arguments are
enforced by `LAZY-TYPE-APP` / `TYPE-APP` directly. -/
theorem thmCheckLazy_refines_thmCheck {env : TermEnv} {kt : KnownTrie}
    (henv : WellTypedEnv env) (hkt : WellFormedKnowns env kt) (hacyc : RankedAcyclic env.tt)
    {p : Tm} {e : Pf}
    (hlazy : ThmCheckLazy env kt p e) : ThmCheckIdx env kt p e := by
  have hnorm : NormalizingGenEnv env := normalizingGenEnv_of_wellTyped henv hacyc
  obtain ⟨hp_prot, he_prot, hp_isprop, q, hpf, hconv⟩ := hlazy
  obtain ⟨hq_bc, hq_gp, q_nf, hq_ref, hq_nf⟩ :=
    pfLazy_refines_pfRef henv hkt hacyc (hs := .nil) (hs_nf := .nil) plainCtx_nil rfl trivial .nil he_prot hpf
  have hp_bc := tmBindClosed_of_prot hp_prot
  have hp_gp := tmGenProp_of_isPropEnv hp_isprop
  obtain ⟨p_nf, hp_nf⟩ := hnorm.norm_genProp .nil p hp_bc hp_gp
  have hqp : q_nf = p_nf :=
    convLazy_refines_convNormalForms_genProp henv plainCtx_nil hq_bc hp_bc hq_gp hp_gp hconv hq_nf hp_nf
  subst hqp
  exact ⟨hp_prot, he_prot, hp_isprop, q_nf, hp_nf, hq_ref⟩

/-! ## Section 7: Positive and negative examples + axiom audit -/

section Examples

private def exName0 : Name := .o .nil
private def exName1 : Name := .i .nil

/-- Positive example 1: `NatMax` agrees with `Nat.max` (`max 2 1 = 2`). -/
example : NatMax (.s (.s .z)) (.s .z) (.s (.s .z)) :=
  natMax_iff.mpr rfl

/-- Positive example 2: `SpEq` accepts identical mixed term/type spines. -/
example : SpEq (.cons (.tm (.db .z)) (.cons (.tp .prop) .nil))
               (.cons (.tm (.db .z)) (.cons (.tp .prop) .nil)) .t :=
  spEq_iff.mpr (by decide)

/-- Negative example 1: `SpEq` rejects spines differing by argument kind (`tm` vs `tp`). -/
example : ¬ SpEq (.cons (.tm (.db .z)) .nil) (.cons (.tp .prop) .nil) .t := by
  rw [spEq_iff]; decide

/-- Positive example 3: `TtGet` retrieves a definition inserted into a radix `TermTrie` by `TtPut`. -/
example :
    let e := TermEntry.defn (.arr .prop .prop) (.lam .prop (.db .z))
    ∃ tt', TtPut .nil exName0 e .z tt' ∧ TtGet tt' exName0 e :=
  ⟨ttPutFn .nil exName0 (.defn (.arr .prop .prop) (.lam .prop (.db .z))) .z,
   ttPut_iff.mpr rfl,
   ttGet_iff.mpr (ttGetFn_ttPutFn_eq .nil exName0 _ .z).symm⟩

/-- Negative example 2: `ConvLazy` rejects two distinct parameters `p0 ≠ p1`. -/
example :
    let tt := ttPutFn (ttPutFn .nil exName0 (.param .prop) .z) exName1 (.param .prop) (.s .z)
    ¬ ConvLazy tt (.named exName0) (.named exName1) .t := by
  intro tt hconv
  have hclosed : ClosedProtDefs tt := by
    intro n a b hget
    by_cases h1 : n = exName1
    · subst h1; rw [ttGetFn_ttPutFn_eq] at hget; cases hget
    · rw [ttGetFn_ttPutFn_ne _ (Ne.symm h1)] at hget
      by_cases h0 : n = exName0
      · subst h0; rw [ttGetFn_ttPutFn_eq] at hget; cases hget
      · rw [ttGetFn_ttPutFn_ne _ (Ne.symm h0)] at hget; cases hget
  have hne01 : exName1 ≠ exName0 := by decide
  have hd0 : TmDeltaTT tt (.named exName0) (.named exName0) :=
    .named (ttGet_iff.mpr (by rw [ttGetFn_ttPutFn_ne _ hne01, ttGetFn_ttPutFn_eq])) .param
  have hd1 : TmDeltaTT tt (.named exName1) (.named exName1) :=
    .named (ttGet_iff.mpr (by rw [ttGetFn_ttPutFn_eq])) .param
  have hec := convLazy_econv hclosed hconv rfl rfl rfl hd0 hd1
  have hn0 : IsENormal (ETm.named exName0) := fun v hs => by
    rcases hs with hpb | heta
    · cases hpb; rfl
    · cases heta
  have hn1 : IsENormal (ETm.named exName1) := fun v hs => by
    rcases hs with hpb | heta
    · cases hpb; rfl
    · cases heta
  have heq := eConv_normal_eq hec hn0 hn1
  cases heq

/-- Negative example 3 (Church-style ill-typed counterexample showing why typing is essential):
`λ(x:Prop). x` and `λ(x:Base 0). x` are both beta-eta normal with IDENTICAL erasures (`ETm.lam (.db 0)`),
so `conv.lazy` returns `bool.t` on them when called on untyped terms of DIFFERENT types, even though
they are syntactically distinct! Typing at the SAME type (`TmInferEnv ... ty`) eliminates this. -/
example :
    let t1 := Tm.lam .prop (.db .z)
    let t2 := Tm.lam (.base .z) (.db .z)
    isBetaNormal t1 = true ∧ isBetaNormal t2 = true ∧
    isEtaFree t1 = true ∧ isEtaFree t2 = true ∧
    erase t1 = erase t2 ∧ t1 ≠ t2 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro h; cases h

/-- Positive example 4: end-to-end `ConvLazy` with delta unfolding + beta reduction (`(id p) ≡ p`),
where `id := λ(x:Prop). x` and `p : Prop` is a parameter. -/
example :
    let tt := ttPutFn (ttPutFn .nil exName0 (.param .prop) .z)
                exName1 (.defn (.arr .prop .prop) (.lam .prop (.db .z))) (.s .z)
    ConvLazy tt (.app (.named exName1) (.named exName0)) (.named exName0) .t := by
  intro tt
  have hne10 : exName1 ≠ exName0 := by decide
  refine .mk (tmEq_iff.mpr (by decide)) (.ne (.mk (.app .named)) (.mk .named) .named .named ?_)
  refine .neuNeu (.mk (tmEq_iff.mpr (by decide))
    (.f (ia := .defn (.s .z) (.arr .prop .prop) (.lam .prop (.db .z))) (ib := .param .prop) ?_ ?_ ?_))
  · exact .named (ttGetRanked_iff.mpr (by simp [tt, ttGetRankedFn_ttPutFn_eq, ttEntryRankedFn]))
  · exact .named (ttGetRanked_iff.mpr (by
      simp [tt, ttGetRankedFn_ttPutFn_ne _ hne10, ttGetRankedFn_ttPutFn_eq, ttEntryRankedFn]))
  · exact .dp (.lamBeta (tmInst_iff.mpr rfl) .named) .named
      (.neuNeu (.mk (tmEq_iff.mpr rfl) (.t (.mk (spEq_iff.mpr rfl) .eq) .t)))

/-- Positive example 5: end-to-end `ThmCheckLazy` + `thmCheckLazy_refines_thmCheck` on the identity
implication `p → p` proved by `Pf.proofLam p (Pf.hyp 0)`. -/
example :
    let tt := ttPutFn .nil exName0 (.param .prop) .z
    let env : TermEnv := { ps := .nil, tt := tt }
    let p : Tm := .named exName0
    let stmt : Tm := .imp p p
    let pf : Pf := .proofLam p (.hyp .z)
    ThmCheckLazy env .nil stmt pf ∧ ThmCheckIdx env .nil stmt pf := by
  intro tt env p stmt pf
  have hget : ttGetFn tt exName0 = .param .prop := ttGetFn_ttPutFn_eq .nil exName0 (.param .prop) .z
  have hp_inf : TmInferEnv env .z .nil p .prop := .named (ttGet_iff.mpr hget.symm) .param
  have hstmt_prop : TmIsPropEnv env .z .nil stmt := .imp (.imp hp_inf hp_inf)
  have hpf_lazy : PfLazy env .nil (.ctx .z .nil .nil) pf stmt := .proofLam hp_inf (.hyp .z)
  have hconv : ConvLazy tt stmt stmt .t := .mk (tmEq_iff.mpr rfl) .eq
  have hlazy : ThmCheckLazy env .nil stmt pf := ⟨rfl, rfl, hstmt_prop, stmt, hpf_lazy, hconv⟩
  have hdp : TmDeltaTT tt p p := .named (ttGet_iff.mpr hget.symm) .param
  have hnorm_p : TmNormTT tt p p := .mk hdp .named
  have hnorm_stmt : TmNormTT tt stmt stmt := .mk (.imp hdp hdp) (.imp .named .named)
  have hpf_ref : PfRefIdx env .nil (.ctx .z .nil .nil) pf stmt :=
    .proofLam hp_inf hnorm_p (.hyp .z)
  exact ⟨hlazy, rfl, rfl, hstmt_prop, stmt, hnorm_stmt, hpf_ref⟩

/-- Positive example 6: end-to-end `thmCheckLazy_refines_thmCheck` without any `NormalizingGenEnv`
hypothesis, using only `WellTypedEnv` + `RankedAcyclic`. -/
example :
    let tt := ttPutFn .nil exName0 (.param .prop) .z
    let env : TermEnv := { ps := .nil, tt := tt }
    let p : Tm := .named exName0
    let stmt : Tm := .imp p p
    let pf : Pf := .proofLam p (.hyp .z)
    ThmCheckIdx env .nil stmt pf := by
  intro tt env p stmt pf
  have hget : ttGetFn tt exName0 = .param .prop := ttGetFn_ttPutFn_eq .nil exName0 (.param .prop) .z
  have hp_inf : TmInferEnv env .z .nil p .prop := .named (ttGet_iff.mpr hget.symm) .param
  have hstmt_prop : TmIsPropEnv env .z .nil stmt := .imp (.imp hp_inf hp_inf)
  have hlazy : ThmCheckLazy env .nil stmt pf :=
    ⟨rfl, rfl, hstmt_prop, stmt, .proofLam hp_inf (.hyp .z), .mk (tmEq_iff.mpr rfl) .eq⟩
  have henv : WellTypedEnv env :=
    { prims_closed := fun i a h => by cases i <;> simp [env, primsNthFn] at h
      params_closed := fun n a h => by
        by_cases hn : n = exName0
        · subst hn; rw [ttGetFn_ttPutFn_eq] at h; cases h; exact ⟨rfl, rfl⟩
        · rw [ttGetFn_ttPutFn_ne _ (Ne.symm hn)] at h; cases h
      defs_ok := fun n a b h => by
        by_cases hn : n = exName0
        · subst hn; rw [ttGetFn_ttPutFn_eq] at h; cases h
        · rw [ttGetFn_ttPutFn_ne _ (Ne.symm hn)] at h; cases h }
  have hkt : WellFormedKnowns env .nil := fun _ _ h => by cases h
  have hacyc : RankedAcyclic env.tt := fun n rk a b h => by
    by_cases hn : n = exName0
    · subst hn; rw [ttGetRankedFn_ttPutFn_eq] at h; cases h
    · rw [ttGetRankedFn_ttPutFn_ne _ (Ne.symm hn)] at h; cases h
  exact thmCheckLazy_refines_thmCheck henv hkt hacyc hlazy

/-- Negative example 4: a self-referential definition violates `RankedAcyclic`, showing why
acyclicity of definition ranks is necessary for δ-termination. -/
example :
    let tt := ttPutFn .nil exName0 (.defn .prop (.named exName0)) .z
    ¬ RankedAcyclic tt := by
  intro tt hacyc
  have hget : ttGetRankedFn tt exName0 = .defn .z .prop (.named exName0) :=
    ttGetRankedFn_ttPutFn_eq .nil exName0 (.defn .prop (.named exName0)) .z
  have hlt := hacyc exName0 .z .prop (.named exName0) hget .z .prop (.named exName0) hget
  simp [UNat.toNat_z] at hlt

end Examples

end Mettapedia.Languages.Megalodon.RuleModuleLazyConv

/-! ### Axiom audit on all headline theorems -/
#print axioms Mettapedia.Languages.Megalodon.RuleModuleLazyConv.natMax_binding
#print axioms Mettapedia.Languages.Megalodon.RuleModuleLazyConv.spEq_binding
#print axioms Mettapedia.Languages.Megalodon.RuleModuleLazyConv.ttGet_ttPut_eq
#print axioms Mettapedia.Languages.Megalodon.RuleModuleLazyConv.tmShift_iff
#print axioms Mettapedia.Languages.Megalodon.RuleModuleLazyConv.tmInst_iff
#print axioms Mettapedia.Languages.Megalodon.RuleModuleLazyConv.eConv_normal_eq
#print axioms Mettapedia.Languages.Megalodon.RuleModuleLazyConv.convLazy_refines_convNormalForms
#print axioms Mettapedia.Languages.Megalodon.RuleModuleLazyConv.convLazy_refines_convNormalForms_prop
#print axioms Mettapedia.Languages.Megalodon.RuleModuleLazyConv.normalizingGenEnv_of_wellTyped
#print axioms Mettapedia.Languages.Megalodon.RuleModuleLazyConv.pfLazy_refines_pfRef
#print axioms Mettapedia.Languages.Megalodon.RuleModuleLazyConv.thmCheckLazy_refines_thmCheck








