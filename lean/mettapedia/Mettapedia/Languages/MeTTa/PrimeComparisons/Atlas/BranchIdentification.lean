module

public import Mettapedia.GSLT.Dynamics.BranchReconstruction
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.BranchDisclosure

/-!
# When the unordered public interface recovers the ordered private view

The quantification is over two native computations from a common root,
not arbitrary batches. We also consider the implication with the weaker
conclusion of determining which answer carried which effect. The sharp
controls are programs admitted under the same declaration rules.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.BranchIdentification

open Mettapedia.GSLT.Dynamics
open ContextualEffectHandlers BranchLeaves BranchReconstruction
open Mettapedia.Languages.MeTTa.PrimeCandidates
open Presentation SharedJudgmentFragment ScopedComputation NativeExamples
open PublicObservations
open BranchDisclosure
open RetainedOccurrences (World)
open DeclarationBased.OpaqueRelatorScopedComputation (include_native_judgment)

abbrev Source := Code Tower.Head Operation 2

def admitted (p : Source) :=
  Judgment common.rules signature context (.sequenceSigma p body) (.sigma ground identityFamily)

theorem canonical (p : Source) (s : Bool) (b : BranchTrace) :
    Leaves b ((run p s b).map tag) := by
  have reached := execution (Code.interpret handler (ids : Sub Tower.Head 2 2) p) s b
  rw [Code.interpret_worlds handler primitiveWorlds handler_realizes] at reached
  exact reached

def single (w : World) : Multiset Term × Multiset Bool :=
  ({w.answer},{w.state})

theorem nonzero (w : World) : single w ≠ 0 := by
  intro e
  have one : ({w.answer} : Multiset Term) = 0 := congrArg Prod.fst e
  simp at one

theorem single_sum (ws : List World) :
    WithdrawalAggregates.total single ws = release .separate .producer ws :=
  (add_aggregate ws).1

def row (w : World) := (w.answer,w.state)

theorem read_order {xs ys : List World} (same : xs.map single = ys.map single) :
    xs.map row = ys.map row := by
  induction xs generalizing ys with
  | nil => simpa using same
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at same
      have head : row x = row y := by simpa [single,row] using same.1
      rw [List.map_cons,List.map_cons,head, ih same.2]

variable {allow : Set BranchTrace}

theorem recovered (chain : hiddenChain allow) (p q : Source) (s t : Bool) (b : BranchTrace)
    (same : compatible .separate allow (run p s b) (run q t b)) :
    common.observe .producer (run p s b) = common.observe .producer (run q t b) := by
  have eq := (compatible_iff ..).mp same
  simp only [channel, Prod.mk.injEq, funext_iff] at eq
  apply read_order
  apply (ordered tag single nonzero chain (canonical p s b) (canonical q t b)
    (by rw [single_sum,single_sum,eq.1]) ?_).2
  intro i a
  rw [WithdrawalAggregates.part,WithdrawalAggregates.part,single_sum,single_sum]
  exact eq.2 ⟨i,a⟩

/-- A producer is allowed to mark either variable with either bit.
    These assignments are chosen when authoring the code. No primitive
    is asked to read the current branch name. -/
def mark (old yes : Bool) : Source :=
  .call (if yes then .markTrue else .markFalse) (if old then older else newer)

def outcome (i j k : BranchTrace) : World :=
  ⟨k,if k = i then older else newer,decide (k = j),[if k = j then 10 else 20]⟩

theorem mark_typed (a d : Bool) : Typing Tower.rules signature context (mark a d) ground := by
  cases a <;> cases d <;>
    first
    | exact .call (operation_formation .markTrue) (.var 0)
    | exact .call (operation_formation .markTrue) (.var 1)
    | exact .call (operation_formation .markFalse) (.var 0)
    | exact .call (operation_formation .markFalse) (.var 1)

theorem realize {b : BranchTrace} {leaves : List BranchTrace}
    (shape : Leaves b leaves) (i j : BranchTrace) :
    ∃ p : Source, Typing Tower.rules signature context p ground ∧
      ∀ s, run p s b = leaves.map (outcome i j) := by
  induction shape with
  | stop k =>
    refine ⟨mark (decide (k = i)) (decide (k = j)),mark_typed ..,?_⟩
    intro s
    unfold outcome
    rw [List.map_singleton]
    split <;> split <;> simp_all <;> rfl
  | fork _ _ il ir =>
    obtain ⟨p,hp,one⟩ := il
    obtain ⟨q,hq,two⟩ := ir
    refine ⟨.choose p q,.choose hp hq,fun s => ?_⟩
    unfold run at *
    rw [Code.worlds,one,two,List.map_append]

theorem resume_admitted {p : Source} (h : Typing Tower.rules signature context p ground) :
    admitted p :=
  include_native_judgment common.declarations
    ⟨context_formed,.sequenceSigma sigma_formed (.sort _) h body_typing⟩

section Exchange

variable {i j : BranchTrace} {leaves : List BranchTrace}

theorem reindex (nd : leaves.Nodup) (hi : i ∈ leaves) (hj : j ∈ leaves) :
    (leaves.map (Equiv.swap i j)).Perm leaves := by
  apply (List.perm_ext_iff_of_nodup (nd.map (Equiv.swap i j).injective) nd).mpr
  intro t
  have stable (w : BranchTrace) (m : w ∈ leaves) : Equiv.swap i j w ∈ leaves := by
    by_cases ei : w = i
    · simpa [ei] using hj
    by_cases ej : w = j
    · simpa [ej] using hi
    rwa [Equiv.swap_apply_of_ne_of_ne ei ej]
  constructor
  · intro mem
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp mem
    exact stable w m
  intro m
  exact List.mem_map.mpr ⟨_,stable _ m,by simp⟩

theorem swap_report {A : Type*} (f : Bool → A)
    (nd : leaves.Nodup) (hi : i ∈ leaves) (hj : j ∈ leaves) :
    (leaves.map fun k => f (decide (k = i))).Perm (leaves.map fun k => f (decide (k = j))) := by
  have eq := (reindex nd hi hj).map (fun k => f (decide (k = i)))
  rw [List.map_map] at eq
  have swapped : (fun k => f (decide (k = i))) ∘ Equiv.swap i j =
      fun k => f (decide (k = j)) := by
    funext k
    simp [← Equiv.eq_symm_apply]
  rw [swapped] at eq
  exact eq.symm

theorem unseen_tag (a : BranchTrace) (aa : a ∈ allow) (hi : i ∉ allow) (hj : j ∉ allow)
    (leaves : List BranchTrace) (k l : BranchTrace) (hk : k ∉ allow) (hl : l ∉ allow) :
    ((leaves.map (outcome i j)).filter fun w => decide (w.branch = a)) =
    ((leaves.map (outcome k l)).filter fun w => decide (w.branch = a)) := by
  have diff (n : BranchTrace) (notIn : n ∉ allow) : a ≠ n := fun e => notIn (e ▸ aa)
  rw [List.filter_map,List.filter_map]
  apply List.map_congr_left
  intro x mem
  have same : x = a := of_decide_eq_true (List.mem_filter.mp mem).2
  subst x
  simp [outcome,diff _ hi,diff _ hj,diff _ hk,diff _ hl]

theorem separate_swap (nd : leaves.Nodup) (mi : i ∈ leaves) (mj : j ∈ leaves)
    (hi : i ∉ allow) (hj : j ∉ allow) :
    compatible .separate allow (leaves.map (outcome i i)) (leaves.map (outcome i j)) := by
  apply (compatible_iff ..).mpr
  simp only [channel, Prod.mk.injEq, funext_iff]
  constructor
  · have eq := swap_report id nd mi mj
    simp only [release,publish,summarize,common,ContextViews.readout,Multiset.map_coe,List.map_map]
    exact Prod.ext rfl (Multiset.coe_eq_coe.mpr eq)
  intro a
  exact congrArg (release .separate .producer) (unseen_tag a a.property hi hi leaves i j hi hj)

theorem association_differs (mi : i ∈ leaves) (ne : i ≠ j) :
    release .linked .producer (leaves.map (outcome i i)) ≠
    release .linked .producer (leaves.map (outcome i j)) := by
  intro eq
  have special : (older,true) ∈ (leaves.map (row ∘ outcome i i)) := by
    exact List.mem_map.mpr ⟨i,mi,by simp [row,outcome]⟩
  have e : (↑(leaves.map (row ∘ outcome i i)) : Multiset (Term × Bool)) =
      ↑(leaves.map (row ∘ outcome i j)) := by
    simp only [release,publish,summarize,common,ContextViews.readout,List.map_map] at eq
    exact eq
  have hit := Multiset.mem_coe.mpr special
  rw [e] at hit
  obtain ⟨k,_,data⟩ := List.mem_map.mp (Multiset.mem_coe.mp hit)
  by_cases same : k = i
  · simp [row,outcome,same,ne] at data
  simp [row,outcome,same,newer,older] at data

theorem linked_swap (nd : leaves.Nodup) (mi : i ∈ leaves) (mj : j ∈ leaves)
    (hi : i ∉ allow) (hj : j ∉ allow) :
    compatible .linked allow (leaves.map (outcome i i)) (leaves.map (outcome j j)) := by
  apply (compatible_iff ..).mpr
  simp only [channel, Prod.mk.injEq, funext_iff]
  constructor
  · have eq := swap_report (fun b => (if b then older else newer,b)) nd mi mj
    simp only [release,publish,summarize,common,ContextViews.readout,List.map_map]
    exact Multiset.coe_eq_coe.mpr (by simpa [Function.comp_def,outcome] using eq)
  intro a
  exact congrArg (release .linked .producer) (unseen_tag a a.property hi hi leaves j j hj hj)

theorem order_differs (mi : i ∈ leaves) (ne : i ≠ j) :
    common.observe .producer (leaves.map (outcome i i)) ≠
    common.observe .producer (leaves.map (outcome j j)) := by
  intro same
  have eq := RetainedOccurrences.qualified_answers RetainedOccurrences.common_views same
  rw [List.map_map,List.map_map] at eq
  have clash := List.map_inj_left.mp eq i mi
  simp [outcome,ne,older,newer] at clash

end Exchange

/-- A stronger interface implies agreement of the weaker one, even
    under arbitrary finite sequences of authorized deletions. -/
theorem forget_pairing {x y : List World} (same : compatible .linked allow x y) :
    compatible .separate allow x y := by
  intro es
  apply (equivalent_iff ..).mpr
  rw [← erase_links,← erase_links, (equivalent_iff ..).mp (same es)]

/-- A single test pair is not assumed to be a complete classification
    witness. Construct a pair for every violation of the tree condition. -/
theorem witnesses (bad : ¬ hiddenChain allow) :
    ∃ p q r : Source, admitted p ∧ admitted q ∧ admitted r ∧
      ∀ s,
      compatible .separate allow (run p s []) (run q s []) ∧
      release .linked .producer (run p s []) ≠ release .linked .producer (run q s []) ∧
      compatible .linked allow (run p s []) (run r s []) ∧
      common.observe .producer (run p s []) ≠ common.observe .producer (run r s []) := by
  unfold hiddenChain at bad
  push Not at bad
  obtain ⟨i,hi,j,hj,left,right⟩ := bad
  have ne : i ≠ j := fun eq => left ⟨[],by simp [eq]⟩
  obtain ⟨ys,h,mi,mj⟩ := two (x := i) (y := j) ⟨left,right⟩
  obtain ⟨p,hp,one⟩ := realize h i i
  obtain ⟨q,hq,two⟩ := realize h i j
  obtain ⟨r,hr,three⟩ := realize h j j
  refine ⟨p,q,r,resume_admitted hp,resume_admitted hq,resume_admitted hr,fun s => ?_⟩
  rw [one,two,three]
  exact ⟨separate_swap h.unique mi mj hi hj,association_differs mi ne,
    linked_swap h.unique mi mj hi hj,order_differs mi ne⟩

/-- Canonical order is recoverable for all admitted runs at a given
    interface exactly when the hidden names form a chain. -/
theorem order_iff (d : Disclosure) (allow : Set BranchTrace) :
    (∀ p q : Source, admitted p → admitted q → ∀ s t b,
      compatible d allow (run p s b) (run q t b) →
      common.observe .producer (run p s b) = common.observe .producer (run q t b)) ↔
    hiddenChain allow := by
  constructor
  · intro detect
    by_contra bad
    obtain ⟨p,_,r,hp,_,hr,diff⟩ := witnesses bad
    exact (diff false).2.2.2 (detect p r hp hr false false [] (by
      cases d
      · exact forget_pairing (diff false).2.2.1
      exact (diff false).2.2.1))
  intro chain p q _ _ s t b same
  apply recovered chain
  cases d
  · exact same
  exact forget_pairing same

/-- Giving up explicit linkage does not protect it on complete runs
    exactly in the same region. The actual tests are current answers
    and resumed intent suffixes. -/
theorem linkage_iff (allow : Set BranchTrace) :
    (∀ p q : Source, admitted p → admitted q → ∀ s t b,
      compatible .separate allow (run p s b) (run q t b) →
      release .linked .producer (run p s b) = release .linked .producer (run q t b)) ↔
    hiddenChain allow := by
  constructor
  · intro detect
    by_contra bad
    obtain ⟨p,q,_,hp,hq,_,diff⟩ := witnesses bad
    exact (diff false).2.1 (detect p q hp hq false false [] (diff false).1)
  intro chain p q _ _ s t b same
  exact congrArg (publish .linked .producer) (recovered chain p q s t b same)

/-- An infinite family of unaddressable names is possible: the
    all-left prefixes of the infinite left branch. -/
theorem hide_left :
    hiddenChain {i | true ∈ i} := by
  intro i hi j hj
  have asList (u : BranchTrace) (none : true ∉ u) :
      u = List.replicate u.length false := by
    induction u with
    | nil => rfl
    | cons a t ih =>
      rw [List.length_cons,List.replicate_succ]
      simp only [List.mem_cons,not_or] at none
      exact congrArg₂ List.cons (Bool.eq_false_iff.mpr (Ne.symm none.1)) (ih none.2)
  have short (u v : BranchTrace) (hu : true ∉ u) (hv : true ∉ v) (le : u.length ≤ v.length) :
      u <:+ v :=
    ⟨List.replicate (v.length - u.length) false,by
      conv => lhs; rhs; rw [asList u hu]
      rw [← List.replicate_add,Nat.sub_add_cancel le]
      exact (asList v hv).symm⟩
  exact (le_total i.length j.length).imp (short i j hi hj) (short j i hj hi)

theorem no_access : ¬ hiddenChain ∅ :=
  both_children_hidden (root := []) (by simp) (by simp)

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.BranchIdentification
