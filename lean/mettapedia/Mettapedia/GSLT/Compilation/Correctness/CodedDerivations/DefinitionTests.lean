module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Pages

/-!
# Tests for definitions

Inferences are definitions of new judgments if three things hold, and all three can be computed.

* The conclusion of each determines its sort parameters and unknowns (`Page.Settled`).
* The conclusions of two definitions differ at some operation, whatever stands for their unknowns (`clash`, and
  `allApart` for a list of conclusions). With the first point, a judgment is defined in at most one way
  (`Page.determined_of`).
* Every judgment has a level. A definition assumes only judgments of smaller levels, and it asks for judgments of its
  own level or smaller ones (`InferenceCode.stratified`, `Page.stratified_of`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Local Facts Query)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open JudgmentsWithProofs
open RecordedProofs (concluded determined treeAt tree_concluded same_of_treeAt)

/-! ## Schemes without a common instance -/

namespace CodedDerivations

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill fillFields)

/-- Whether two operations stay different for all sorts. -/
def HeadCode.apart : HeadCode → HeadCode → Bool
  | .operation i _, .operation k _ => !Nat.beq i k
  | .judgment i _, .judgment k _ => !Nat.beq i k
  | _, _ => false

theorem HeadCode.apart_subst {a b : HeadCode} (apart : a.apart b = true) (sorts sorts' : List SortCode) :
    a.subst sorts ≠ b.subst sorts' := by
  cases a <;> cases b <;> try cases apart
  all_goals
    intro same
    simp only [HeadCode.apart, Bool.not_eq_true'] at apart
    simp only [HeadCode.subst] at same
    injection same with first _
    rw [first, Nat.beq_refl] at apart
    cases apart

mutual
/-- **Whether two schemes have different operations at the same place.** -/
def clash : SchemeTree → SchemeTree → Bool
  | .node (.inl a) xs, .node (.inl b) ys => a.apart b || clashAll xs ys
  | _, _ => false
termination_by structural s => s

def clashAll : Fields (HeadCode ⊕ Nat) → Fields (HeadCode ⊕ Nat) → Bool
  | .cons _ x xs, .cons _ y ys => clash x y || clashAll xs ys
  | _, _ => false
termination_by structural s => s
end

section Instances
variable (sorts sorts' : List SortCode) (values values' : Nat → Tree)

mutual
/-- **Such schemes have no common instance.** -/
theorem fill_ne (depth : Nat) : ∀ s t : SchemeTree, clash s t = true →
    fill (HeadCode.subst sorts) values depth s ≠ fill (HeadCode.subst sorts') values' depth t
  | .node (.inl a) xs, .node (.inl b) ys, clashes => fun same => by
      rw [clash, Bool.or_eq_true_iff] at clashes
      obtain ⟨heads, fields⟩ := SignatureIndexedABT.Term.node.inj same
      exact clashes.elim (fun apart => HeadCode.apart_subst apart sorts sorts' heads) fun others =>
        fillFields_ne depth xs ys others fields
  | .idx _, _, clashes => by simp [clash] at clashes
  | .node (.inr _) _, _, clashes => by simp [clash] at clashes
  | .node (.inl _) _, .idx _, clashes => by simp [clash] at clashes
  | .node (.inl _) _, .node (.inr _) _, clashes => by simp [clash] at clashes
termination_by structural s => s

theorem fillFields_ne (depth : Nat) : ∀ xs ys : Fields (HeadCode ⊕ Nat), clashAll xs ys = true →
    fillFields (HeadCode.subst sorts) values depth xs ≠ fillFields (HeadCode.subst sorts') values' depth ys
  | .cons n x xs, .cons k y ys, clashes => fun same => by
      rw [clashAll, Bool.or_eq_true_iff] at clashes
      obtain ⟨rfl, first, others⟩ := SignatureIndexedABT.Fields.cons.inj same
      exact clashes.elim (fun here => fill_ne (depth + n) x y here first) fun later =>
        fillFields_ne depth xs ys later others
  | .nil, _, clashes => by simp [clashAll] at clashes
  | .cons _ _ _, .nil, clashes => by simp [clashAll] at clashes
termination_by structural s => s
end
end Instances

/-- **Whether no two schemes of a list have a common instance.** -/
def allApart : List SchemeTree → Bool
  | [] => true
  | s :: ss => ss.all (clash s) && allApart ss

theorem clash_of_allApart : ∀ {ss : List SchemeTree} {i k : Nat} {s t : SchemeTree}, allApart ss = true → i < k →
    ss[i]? = some s → ss[k]? = some t → clash s t = true
  | s :: ss, 0, k + 1, s', t, all, _, first, second => by
      obtain rfl : s = s' := by simpa using first
      exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).1 t (List.mem_of_getElem? (by simpa using second))
  | _ :: ss, i + 1, k + 1, _, _, all, before, first, second =>
      clash_of_allApart (ss := ss) (Bool.and_eq_true_iff.mp all).2 (Nat.lt_of_succ_lt_succ before)
        (by simpa using first) (by simpa using second)
  | [], _, _, _, _, _, _, first, _ => by simp at first
  | _ :: _, _, 0, _, _, _, before, _, _ => by omega

/-! ## Levels in numbers -/

/-- The level of a judgment, from the levels of all judgments. -/
def levelOf (levels : List Nat) : SchemeTree → Nat
  | .node (.inl (.judgment i _)) _ => levels[i]?.getD 0
  | _ => 0

theorem level_le_sum : ∀ (levels : List Nat) (i : Nat), levels[i]?.getD 0 ≤ levels.sum
  | [], _ => by simp
  | l :: ls, 0 => by simp
  | l :: ls, i + 1 => by simpa using (level_le_sum ls i).trans (Nat.le_add_left _ _)

/-- **Whether a definition uses only what is defined before.** -/
def InferenceCode.stratified (levels : List Nat) (c : InferenceCode) : Bool :=
  Nat.blt 0 (levelOf levels c.conclusion) && c.premises.all fun a =>
    a.hypotheses.all (fun h => Nat.blt (levelOf levels h) (levelOf levels c.conclusion)) &&
      Nat.ble (levelOf levels a.judgment) (levelOf levels c.conclusion)
end CodedDerivations

/-! ## Definitions of a page -/

namespace JudgmentsWithProofs

open CodedDerivations

variable {H : Sorts} {V : Type} {cs : Schemes H Constructor} {own tests : Schemes H Relation}

section Pages
variable {P : Page cs own tests} (N : Numbers H cs own tests)

/-- **The conclusion of an inference determines all its sort parameters and unknowns.** -/
structure Page.Settled (P : Page cs own tests) (s : P.Site) : Prop where
  sorts : ∀ u, u ∈ (determined 0 (P.conclusion s)).sorts
  terms : ∀ n, n ∈ (determined 0 (P.conclusion s)).terms

/-- The conclusion of an inference in numbers. -/
abbrev Page.conclusionCode (P : Page cs own tests) (s : P.Site) (Y : Listed (P.Parameters s))
    (L : Listed (P.frame s).Names) : SchemeTree := codeScheme N Y.number L.number (P.conclusion s)

/-- An instance of the conclusion has the tree of an instance of its scheme. -/
theorem Page.exists_filled {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {Ω : List (Ty H V)}
    (I : P.InstanceAt B Ω) (Y : Listed (P.Parameters I.1)) (L : Listed (P.frame I.1).Names) : ∃ sorts values,
      (.node (codeSite N (fun _ => 0) (RecordedProofs.tree (concluded I.2 (P.conclusion I.1))).1)
        (Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.mapFieldHeads (codeHead N (fun _ => 0) fun _ => 0)
          (RecordedProofs.tree (concluded I.2 (P.conclusion I.1))).2) : Tree) =
        Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme.fill (HeadCode.subst sorts) values 0
          (P.conclusionCode N I.1 Y L) := by
  obtain ⟨s, σ, θ⟩ := I
  let values := L.all.map fun n => Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.mapHeads
    (codeHead N (fun _ => 0) fun _ => 0) (CommonABT.lower (θ n))
  refine ⟨Y.all.map fun u => codeTy N.formers (fun _ => 0) (σ u), fun n => values[n]?.getD (.idx 0), ?_⟩
  rw [tree_concluded]
  refine code_treeAt (values := values) (fun u => ?_) (fun n => ?_) 0 (P.conclusion s)
  · rw [List.getElem?_map, Y.found]
    rfl
  · rw [List.getElem?_map, L.found]
    rfl

/-- **The two tests are enough**: then every judgment is defined in at most one way. -/
theorem Page.determined_of {defs : P.Site → Prop} (settled : ∀ s, defs s → P.Settled s)
    (Y : ∀ s, Listed (P.Parameters s)) (L : ∀ s, Listed (P.frame s).Names)
    (apart : ∀ s t, defs s → defs t → s ≠ t →
      clash (P.conclusionCode N s (Y s) (L s)) (P.conclusionCode N t (Y t) (L t)) = true ∨
        clash (P.conclusionCode N t (Y t) (L t)) (P.conclusionCode N s (Y s) (L s)) = true)
    (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) : P.Determined B defs := by
  intro Ω I J first second same
  by_cases site : I.1 = J.1
  · obtain ⟨s, σ, θ⟩ := I
    obtain ⟨t, σ', θ'⟩ := J
    obtain rfl : s = t := site
    have known := same_of_treeAt ((tree_concluded _ _).symm.trans ((congrArg RecordedProofs.tree same).trans
      (tree_concluded _ _)))
    obtain rfl : σ = σ' := funext fun u => known.sorts u ((settled s first).sorts u)
    obtain rfl : θ = θ' := funext fun n => CommonABT.lower_injective _ _ (known.terms n ((settled s first).terms n))
    rfl
  · obtain ⟨sorts, values, left⟩ := P.exists_filled N I (Y _) (L _)
    obtain ⟨sorts', values', right⟩ := P.exists_filled N J (Y _) (L _)
    have equal := left.symm.trans ((congrArg (fun j => (.node (codeSite N (fun _ => 0) (RecordedProofs.tree j).1)
      (Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.mapFieldHeads (codeHead N (fun _ => 0) fun _ => 0)
        (RecordedProofs.tree j).2) : Tree)) same).trans right)
    exact (apart _ _ first second site).elim (fun clashes => (fill_ne _ _ _ _ 0 _ _ clashes equal).elim) fun clashes =>
      (fill_ne _ _ _ _ 0 _ _ clashes equal.symm).elim

theorem levelOf_codeScheme (levels : List Nat) {W : Type}
    {F : Frame (Constructor.signature (CollectionSplices.extend cs) W)} (y : W → Nat) (l : F.Names → Nat)
    {Ξ : List (Ty H W)} : ∀ j : JudgmentAt (arities (CollectionSplices.extend cs) (table own tests) W) F Ξ,
      levelOf levels (codeScheme N y l j) =
        levelIn (tests := tests) (fun i => levels[N.judgment i]?.getD 0) j.head.index
  | ⟨⟨.inl _, _⟩, _⟩ => rfl
  | ⟨⟨.inr _, _⟩, _⟩ => rfl

/-- The test for levels is right. -/
theorem Page.stratified_of {levels : List Nat} {s : P.Site} (Y : Listed (P.Parameters s)) (L : Listed (P.frame s).Names)
    (passes : (codeInference N Y L (P.asks s) (P.conclusion s)).stratified levels = true) :
    P.Stratified (fun i => levels[N.judgment i]?.getD 0) s := by
  obtain ⟨positive, premises⟩ := Bool.and_eq_true_iff.mp passes
  have above := Nat.blt_eq.mp positive
  rw [show (codeInference N Y L (P.asks s) (P.conclusion s)).conclusion =
    codeScheme N Y.number L.number (P.conclusion s) from rfl, levelOf_codeScheme] at above
  have each (a) (mem : a ∈ P.asks s) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp premises _ (List.mem_map_of_mem (f := codePremise N Y L) mem))
  refine ⟨above, fun a mem h inside => ?_, fun a mem => ?_⟩
  · have := Nat.blt_eq.mp (List.all_eq_true.mp (each a mem).1 _ (List.mem_map_of_mem
      (f := codeScheme N Y.number L.number) inside))
    rwa [levelOf_codeScheme, show (codeInference N Y L (P.asks s) (P.conclusion s)).conclusion =
      codeScheme N Y.number L.number (P.conclusion s) from rfl, levelOf_codeScheme] at this
  · have := Nat.le_of_ble_eq_true (each a mem).2
    rwa [show (codePremise N Y L a).judgment = codeScheme N Y.number L.number (plain a.judgment) from rfl,
      levelOf_codeScheme, show (codeInference N Y L (P.asks s) (P.conclusion s)).conclusion =
        codeScheme N Y.number L.number (P.conclusion s) from rfl, levelOf_codeScheme] at this
end Pages
end JudgmentsWithProofs
end Mettapedia.GSLT.Compilation.Correctness
