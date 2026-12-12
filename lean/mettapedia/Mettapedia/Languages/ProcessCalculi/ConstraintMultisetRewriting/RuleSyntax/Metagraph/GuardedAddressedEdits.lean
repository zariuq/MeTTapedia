module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralFiringProjection
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StableCountGuards
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FreshExchangeAdmission

/-! # Overlapping addressed edits with live permissions, tells, and guards
Extends literal addressed rewriting (`AddressedCriticalPairs`, `LiteralFiringProjection`)
with three live execution ingredients:
1. State-dependent live write permissions (`LivePerm := List Tree → Write Nat → Bool`);
2. First-order constraint tells checked for joint solvability (`unifyTotalStructural`)
   and compared up to exact semantic equivalence (`equivBool`, proved sound and complete
   via `unifyTotal_mgu`);
3. Whole-store Boolean guards (`StableCountGuards.Guard Tree`) evaluated afresh on the
   exposed visible parts of every root under the replacement map `mu`.

Every admitted step projects directly to a genuine `RuleDomains.Fires` step under
`auth := perm c.roots`. Under a decreasing additive tree rank `w`, `diagnose` and
`diagnoseData` decide confluence up to `ConfigEquiv` (data + knowledge equivalence)
and data-only equality respectively, returning `.unranked`, `.unique`, or a concrete
nonjoinable `.disagree` pair. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedAddressedEdits
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Logic.LP
open Mettapedia.Logic.Relation (IsNormal exists_normalForm_of_acc)
open RulePositions Publication RuleDomains AddressedCriticalPairs AddressedConfluenceCheck Relation
open FiniteOpeningObservation (FO)
open OneFrame (frames)
local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq

/-! ## Exact decision procedure for first-order knowledge entailment and equivalence -/

section KnowledgeEquiv
variable {σ : LPSignature} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

def entails (k₁ k₂ : EquationStore (Term σ)) : Bool :=
  match unifyTotalStructural k₁ with
  | none => true
  | some θ₁ => k₂.all fun p => decide (θ₁.applyTerm p.1 = θ₁.applyTerm p.2)

theorem entails_exact (k₁ k₂ : EquationStore (Term σ)) :
    entails k₁ k₂ = true ↔ ∀ θ : Subst σ, Unifies θ k₁ → Unifies θ k₂ := by
  rw [entails, unifyTotalStructural_eq_unifyTotal]
  cases h : unifyTotal k₁ with
  | none =>
    simp only [true_iff]
    intro θ hθ
    exact False.elim ((unifyTotal_none_iff_not_unifiable k₁).mp h ⟨θ, hθ⟩)
  | some θ₁ =>
    simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro hAll θ hθ
      obtain ⟨δ, hδ⟩ := unifyTotal_mgu k₁ θ₁ h θ hθ
      intro p hp
      have h1 : θ₁.applyTerm p.1 = θ₁.applyTerm p.2 := hAll p hp
      have hL : θ.applyTerm p.1 = δ.applyTerm (θ₁.applyTerm p.1) := by
        rw [← Subst.applyTerm_comp]; exact Subst.applyTerm_congr fun v _ => hδ v
      have hR : θ.applyTerm p.2 = δ.applyTerm (θ₁.applyTerm p.2) := by
        rw [← Subst.applyTerm_comp]; exact Subst.applyTerm_congr fun v _ => hδ v
      rw [hL, hR, h1]
    · intro hImp p hp
      exact hImp θ₁ (unifyTotal_sound k₁ θ₁ h) p hp

def equivBool (k₁ k₂ : EquationStore (Term σ)) : Bool :=
  entails k₁ k₂ && entails k₂ k₁

theorem equivBool_exact (k₁ k₂ : EquationStore (Term σ)) :
    equivBool k₁ k₂ = true ↔ (frames (FO σ)).Equivalent (a := PUnit.unit) k₁ k₂ := by
  simp only [equivBool, Bool.and_eq_true, entails_exact]
  constructor
  · rintro ⟨h12, h21⟩ _ θ
    exact ⟨fun hm => h12 θ hm, fun hm => h21 θ hm⟩
  · intro hEq
    exact ⟨fun θ hm => (hEq PUnit.unit θ).mp hm, fun θ hm => (hEq PUnit.unit θ).mpr hm⟩

end KnowledgeEquiv

/-! ## Exposed parts, guarded telling rules, and live permissions -/

/-- A live state-dependent write permission predicate on the current root list
and proposed `Publication.Write Nat`. -/
abbrev LivePerm := List Tree → Write Nat → Bool

/-- A ground addressed rewrite rule carrying an exposed-part Boolean guard and
a first-order constraint tell. -/
structure TellRule (σ : LPSignature) where
  lhs : Tree
  rhs : Tree
  guard : StableCountGuards.Guard Tree
  tell : EquationStore (Term σ)

/-- A concrete multi-root store paired with its accumulated first-order
constraint store. -/
structure Config (σ : LPSignature) where
  roots : List Tree
  knowledge : EquationStore (Term σ)

instance {σ : LPSignature} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] :
    DecidableEq (Config σ)
  | ⟨r₁, k₁⟩, ⟨r₂, k₂⟩ =>
    if h₁ : r₁ = r₂ then
      if h₂ : k₁ = k₂ then isTrue (h₁ ▸ h₂ ▸ rfl)
      else isFalse fun h => h₂ (Config.mk.inj h).2
    else isFalse fun h => h₁ (Config.mk.inj h).1

/-- All subtrees exposed at replacement-map-permitted paths across all roots. -/
def exposedParts (mu : Map) (xs : List Tree) : List Tree :=
  (List.range xs.length).flatMap fun o =>
    match xs[o]? with
    | none => []
    | some t => (addresses (replacementMap mu) t).sort.filterMap fun p =>
        probe (replacementMap mu) t p

def exposedCount (mu : Map) (xs : List Tree) (t : Tree) : Nat :=
  (exposedParts mu xs).count t

section StepRelation
variable {σ : LPSignature} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- Observable equivalence of configurations: identical root trees and
semantically equivalent constraint stores. -/
def ConfigEquiv (c₁ c₂ : Config σ) : Prop :=
  c₁.roots = c₂.roots ∧ (frames (FO σ)).Equivalent (a := PUnit.unit) c₁.knowledge c₂.knowledge

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem configEquiv_equivalence : Equivalence (ConfigEquiv (σ := σ)) where
  refl _ := ⟨rfl, fun _ _ => Iff.rfl⟩
  symm h := ⟨h.1.symm, fun b θ => (h.2 b θ).symm⟩
  trans h1 h2 := ⟨h1.1.trans h2.1, fun b θ => (h1.2 b θ).trans (h2.2 b θ)⟩

def configEquivBool (c₁ c₂ : Config σ) : Bool :=
  decide (c₁.roots = c₂.roots) && equivBool c₁.knowledge c₂.knowledge

theorem configEquivBool_exact (c₁ c₂ : Config σ) :
    configEquivBool c₁ c₂ = true ↔ ConfigEquiv c₁ c₂ := by
  simp only [configEquivBool, Bool.and_eq_true, decide_eq_true_eq, equivBool_exact, ConfigEquiv]

/-- One admitted guarded, telling, permission-checked addressed edit. -/
def Step (mu : Map) (perm : LivePerm) (rs : List (TellRule σ)) (c₁ c₂ : Config σ) : Prop :=
  ∃ (o : Nat) (t : Tree) (p : Path) (r : TellRule σ) (v : Tree),
    c₁.roots[o]? = some t ∧
    r ∈ rs ∧
    probe (replacementMap mu) t p = some r.lhs ∧
    Edit t p r.rhs v ∧
    perm c₁.roots (.put (o, p) r.rhs) = true ∧
    r.guard.eval (exposedCount mu c₁.roots) = true ∧
    (frames (FO σ)).Solvable (a := PUnit.unit) (c₁.knowledge ++ r.tell) ∧
    c₂ = ⟨c₁.roots.set o v, c₁.knowledge ++ r.tell⟩

/-- Executable enumeration of every admitted addressed edit with witness
root, path, rule, and successor configuration. -/
def choices (mu : Map) (perm : LivePerm) (rs : List (TellRule σ)) (c : Config σ) :
    List (Nat × Path × TellRule σ × Config σ) :=
  (List.range c.roots.length).flatMap fun o =>
    match c.roots[o]? with
    | none => []
    | some t =>
      (addresses (replacementMap mu) t).sort.flatMap fun p =>
        rs.filterMap fun r =>
          if probe (replacementMap mu) t p = some r.lhs ∧
              perm c.roots (.put (o, p) r.rhs) = true ∧
              r.guard.eval (exposedCount mu c.roots) = true ∧
              FreshExchangeAdmission.solves (c.knowledge ++ r.tell) = true then
            (replace? t p r.rhs).map fun v =>
              (o, p, r, ⟨c.roots.set o v, c.knowledge ++ r.tell⟩)
          else none

theorem choices_exact (mu : Map) (perm : LivePerm) (rs : List (TellRule σ))
    (c : Config σ) (o : Nat) (p : Path) (r : TellRule σ) (c' : Config σ) :
    (o, p, r, c') ∈ choices mu perm rs c ↔
      ∃ (t v : Tree),
        c.roots[o]? = some t ∧ r ∈ rs ∧
        probe (replacementMap mu) t p = some r.lhs ∧ Edit t p r.rhs v ∧
        perm c.roots (.put (o, p) r.rhs) = true ∧
        r.guard.eval (exposedCount mu c.roots) = true ∧
        (frames (FO σ)).Solvable (a := PUnit.unit) (c.knowledge ++ r.tell) ∧
        c' = ⟨c.roots.set o v, c.knowledge ++ r.tell⟩ := by
  constructor
  · intro hm
    obtain ⟨o', ho', h1⟩ := List.mem_flatMap.mp hm
    cases hget : c.roots[o']? with
    | none => simp [hget] at h1
    | some t =>
      simp only [hget] at h1
      obtain ⟨p', _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨r', hr', h3⟩ := List.mem_filterMap.mp h2
      split at h3
      · rename_i hcond
        obtain ⟨v, hv, heq⟩ := Option.map_eq_some_iff.mp h3
        cases heq
        exact ⟨t, v, hget, hr', hcond.1, (replace_exact ..).mp hv, hcond.2.1, hcond.2.2.1,
          (FreshExchangeAdmission.solves_exact _).mp hcond.2.2.2, rfl⟩
      · cases h3
  · rintro ⟨t, v, hget, hr, hprobe, hedit, hperm, hguard, hsolv, rfl⟩
    have hlt : o < c.roots.length := (List.getElem?_eq_some_iff.mp hget).1
    have hInAddr : p ∈ (addresses (replacementMap mu) t).sort := by
      simpa using (address_exact (replacementMap mu) t p).mpr (by simp [hprobe])
    refine List.mem_flatMap.mpr ⟨o, List.mem_range.mpr hlt, ?_⟩
    simp only [hget]
    refine List.mem_flatMap.mpr ⟨p, hInAddr, List.mem_filterMap.mpr ⟨r, hr, ?_⟩⟩
    have hcond : probe (replacementMap mu) t p = some r.lhs ∧
        perm c.roots (.put (o, p) r.rhs) = true ∧
        r.guard.eval (exposedCount mu c.roots) = true ∧
        FreshExchangeAdmission.solves (c.knowledge ++ r.tell) = true :=
      ⟨hprobe, hperm, hguard, (FreshExchangeAdmission.solves_exact _).mpr hsolv⟩
    simp [hcond, (replace_exact ..).mpr hedit]

def next (mu : Map) (perm : LivePerm) (rs : List (TellRule σ)) (c : Config σ) : List (Config σ) :=
  (choices mu perm rs c).map fun x => x.2.2.2

theorem next_exact (mu : Map) (perm : LivePerm) (rs : List (TellRule σ)) (c₁ c₂ : Config σ) :
    c₂ ∈ next mu perm rs c₁ ↔ Step mu perm rs c₁ c₂ := by
  constructor
  · intro h
    obtain ⟨⟨o, p, r, z⟩, hmem, rfl⟩ := List.mem_map.mp h
    obtain ⟨t, v, hget, hr, hprobe, hedit, hperm, hguard, hsolv, rfl⟩ := (choices_exact ..).mp hmem
    exact ⟨o, t, p, r, v, hget, hr, hprobe, hedit, hperm, hguard, hsolv, rfl⟩
  · rintro ⟨o, t, p, r, v, hget, hr, hprobe, hedit, hperm, hguard, hsolv, rfl⟩
    exact List.mem_map.mpr
      ⟨(o, p, r, ⟨c₁.roots.set o v, c₁.knowledge ++ r.tell⟩),
        (choices_exact ..).mpr ⟨t, v, hget, hr, hprobe, hedit, hperm, hguard, hsolv, rfl⟩, rfl⟩

/-! ## Grounding each data edit in `RuleDomains.Fires` (`LiteralFiringProjection`) -/

def toStore (xs : List Tree) (fallback : Tree := .leaf []) : Store Nat :=
  ⟨(List.range xs.length).toFinset, fun i => xs[i]?.getD fallback⟩

def rawRules (rs : List (TellRule σ)) : List AddressedCriticalPairs.Rule :=
  rs.map fun r => (r.lhs, r.rhs)

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
/-- Every admitted `Step` realizes a genuine `RuleDomains.Fires` addressed
step on `toStore c₁.roots` under `auth := perm c₁.roots`. -/
theorem step_realizes_fires {mu : Map} {perm : LivePerm} {rs : List (TellRule σ)}
    {c₁ c₂ : Config σ} (hStep : Step mu perm rs c₁ c₂)
    (k : EquationStore Tree) (valid : ClosedValues.ground.Models (a := ()) (b := ()) () k)
    (fallback : Tree := .leaf []) :
    ∃ r ∈ rs,
      Fires (E := CollectionPublication.E)
        (.parts (replacementMap mu) (LiteralFiringProjection.program (rawRules rs)))
        ClosedValues.ground
        ⟨(), k, (toStore c₁.roots fallback).live, (toStore c₁.roots fallback).label⟩
        ⟨(), k ++ [(r.lhs, r.lhs)], (toStore c₂.roots fallback).live, (toStore c₂.roots fallback).label⟩
        (perm c₁.roots) := by
  obtain ⟨o, t, p, r, v, hget, hr, hprobe, hedit, hperm, _, _, rfl⟩ := hStep
  have hlt : o < c₁.roots.length := (List.getElem?_eq_some_iff.mp hget).1
  have hLive : o ∈ (toStore c₁.roots fallback).live := by
    simp [toStore, hlt]
  have hLab : (toStore c₁.roots fallback).label o = t := by
    simp [toStore, hget]
  have hPick : (p, (r.lhs, r.rhs), v) ∈ AddressedCriticalPairs.choices mu (rawRules rs) ((toStore c₁.roots fallback).label o) := by
    rw [hLab]
    exact (AddressedCriticalPairs.choices_exact ..).mpr
      ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, hprobe, hedit⟩
  have hFires := (LiteralFiringProjection.exact_firing (toStore c₁.roots fallback) k mu (rawRules rs)
    (perm c₁.roots) _ valid).mpr ⟨o, p, (r.lhs, r.rhs), v, hLive, hPick, hperm, rfl⟩
  have hLiveEq : (toStore (c₁.roots.set o v) fallback).live = (toStore c₁.roots fallback).live := by
    simp [toStore]
  have hLabEq : (toStore (c₁.roots.set o v) fallback).label =
      Function.update (toStore c₁.roots fallback).label o v := by
    funext i
    by_cases hio : i = o
    · subst hio; simp [toStore, List.getElem?_set_self hlt]
    · simp [toStore, Function.update_of_ne hio, List.getElem?_set_ne (Ne.symm hio)]
  refine ⟨r, hr, ?_⟩
  rw [hLiveEq, hLabEq]
  exact hFires

/-! ## Bounded-rank completeness and exact confluence diagnosis -/

def storeRank (w : Weights) (xs : List Tree) : Nat :=
  (xs.map (AddressedConfluenceCheck.rank w)).sum

def ranked (w : Weights) (rs : List (TellRule σ)) : Bool :=
  rs.all fun r => decide (AddressedConfluenceCheck.rank w r.rhs < AddressedConfluenceCheck.rank w r.lhs)

private theorem set_rank_lt (w : Weights) (xs : List Tree) (o : Nat) (t v : Tree)
    (hget : xs[o]? = some t) (hlt : AddressedConfluenceCheck.rank w v < AddressedConfluenceCheck.rank w t) :
    storeRank w (xs.set o v) < storeRank w xs := by
  unfold storeRank
  induction xs generalizing o with
  | nil => simp at hget
  | cons x xs ih =>
    cases o with
    | zero => cases hget; simpa using hlt
    | succ o => simpa using ih o hget

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem falls {mu : Map} {perm : LivePerm} {w : Weights} {rs : List (TellRule σ)}
    (ok : ranked w rs = true) {c₁ c₂ : Config σ} (h : Step mu perm rs c₁ c₂) :
    storeRank w c₂.roots < storeRank w c₁.roots := by
  obtain ⟨o, t, p, r, v, hget, hr, hprobe, hedit, _, _, _, rfl⟩ := h
  have hRawRank : AddressedConfluenceCheck.ranked w (rawRules rs) = true := by
    simp only [AddressedConfluenceCheck.ranked, rawRules, List.all_map]
    exact ok
  have hLocal : AddressedCriticalPairs.Step mu (rawRules rs) t v :=
    ⟨p, (context_exact ..).mpr ⟨r.lhs, r.rhs, hprobe, List.mem_map.mpr ⟨r, hr, rfl⟩, hedit⟩⟩
  exact set_rank_lt w c₁.roots o t v hget (AddressedConfluenceCheck.falls hRawRank hLocal)

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem accessible {mu : Map} {perm : LivePerm} {w : Weights} {rs : List (TellRule σ)}
    (ok : ranked w rs = true) (c : Config σ) :
    Acc (fun y x => Step mu perm rs x y) c :=
  (Subrelation.wf (fun h => falls ok h) (measure fun x : Config σ => storeRank w x.roots).wf).apply c

def terminals (mu : Map) (perm : LivePerm) (rs : List (TellRule σ)) :
    Nat → Config σ → List (Config σ)
  | 0, c => if (next mu perm rs c).isEmpty then [c] else []
  | n + 1, c => if (next mu perm rs c).isEmpty then [c] else
      (next mu perm rs c).flatMap (terminals mu perm rs n)

private theorem stopped (mu : Map) (perm : LivePerm) (rs : List (TellRule σ)) (c : Config σ) :
    (next mu perm rs c).isEmpty = true ↔ IsNormal (Step mu perm rs) c := by
  rw [List.isEmpty_iff]
  constructor
  · intro hnil c' hstep
    have hmem := (next_exact ..).mpr hstep
    simp [hnil] at hmem
  · intro hnorm
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c' hmem
    exact hnorm c' ((next_exact ..).mp hmem)

theorem terminals_sound (mu : Map) (perm : LivePerm) (rs : List (TellRule σ))
    (n : Nat) (c₁ c₂ : Config σ) (hit : c₂ ∈ terminals mu perm rs n c₁) :
    ReflTransGen (Step mu perm rs) c₁ c₂ ∧ IsNormal (Step mu perm rs) c₂ := by
  induction n generalizing c₁ with
  | zero =>
    unfold terminals at hit; split at hit
    · obtain rfl := List.mem_singleton.mp hit
      exact ⟨.refl, (stopped ..).mp ‹_›⟩
    · cases hit
  | succ n ih =>
    unfold terminals at hit; split at hit
    · obtain rfl := List.mem_singleton.mp hit
      exact ⟨.refl, (stopped ..).mp ‹_›⟩
    · obtain ⟨u, hfirst, hmore⟩ := List.mem_flatMap.mp hit
      obtain ⟨htail, hnorm⟩ := ih u hmore
      exact ⟨.head ((next_exact ..).mp hfirst) htail, hnorm⟩

theorem terminals_complete {mu : Map} {perm : LivePerm} {w : Weights} {rs : List (TellRule σ)}
    (ok : ranked w rs = true) (n : Nat) (c₁ c₂ : Config σ)
    (bound : storeRank w c₁.roots ≤ n)
    (run : ReflTransGen (Step mu perm rs) c₁ c₂) (normal : IsNormal (Step mu perm rs) c₂) :
    c₂ ∈ terminals mu perm rs n c₁ := by
  induction n generalizing c₁ with
  | zero =>
    rcases run.cases_head with rfl | ⟨u, hstep, _⟩
    · simp [terminals, (stopped ..).mpr normal]
    · have := falls ok hstep; omega
  | succ n ih =>
    rcases run.cases_head with rfl | ⟨u, hstep, htail⟩
    · simp [terminals, (stopped ..).mpr normal]
    · have := falls ok hstep
      have hact : (next mu perm rs c₁).isEmpty = false :=
        Bool.eq_false_iff.mpr fun z => (stopped ..).mp z _ hstep
      simp only [terminals, hact, Bool.false_eq_true, ite_false, List.mem_flatMap]
      exact ⟨u, (next_exact ..).mpr hstep, ih u (by omega) htail⟩

def finals (w : Weights) (mu : Map) (perm : LivePerm) (rs : List (TellRule σ)) (c : Config σ) :
    List (Config σ) :=
  terminals mu perm rs (storeRank w c.roots) c

theorem finals_exact {mu : Map} {perm : LivePerm} {w : Weights} {rs : List (TellRule σ)}
    (ok : ranked w rs = true) (c₁ c₂ : Config σ) :
    c₂ ∈ finals w mu perm rs c₁ ↔
      ReflTransGen (Step mu perm rs) c₁ c₂ ∧ IsNormal (Step mu perm rs) c₂ :=
  ⟨fun h => terminals_sound mu perm rs _ c₁ c₂ h,
   fun ⟨run, norm⟩ => terminals_complete ok _ c₁ c₂ (Nat.le_refl _) run norm⟩

/-- Confluence from `s` up to an equivalence relation `R` on configurations. -/
def JoinsUpTo (mu : Map) (perm : LivePerm) (rs : List (TellRule σ))
    (R : Config σ → Config σ → Prop) (s : Config σ) : Prop :=
  ∀ l r, ReflTransGen (Step mu perm rs) s l → ReflTransGen (Step mu perm rs) s r →
    ∃ x y, ReflTransGen (Step mu perm rs) l x ∧ ReflTransGen (Step mu perm rs) r y ∧ R x y

theorem unique_up_to_iff {mu : Map} {perm : LivePerm} {w : Weights} {rs : List (TellRule σ)}
    (ok : ranked w rs = true) {R : Config σ → Config σ → Prop} (s : Config σ) :
    (∀ x ∈ finals w mu perm rs s, ∀ y ∈ finals w mu perm rs s, R x y) ↔
      JoinsUpTo mu perm rs R s := by
  constructor
  · intro hall l r hl hr
    obtain ⟨a, hla, ha⟩ := exists_normalForm_of_acc (accessible ok l)
    obtain ⟨b, hrb, hb⟩ := exists_normalForm_of_acc (accessible ok r)
    exact ⟨a, b, hla, hrb, hall a ((finals_exact ok ..).mpr ⟨hl.trans hla, ha⟩)
      b ((finals_exact ok ..).mpr ⟨hr.trans hrb, hb⟩)⟩
  · intro hjoin x hx y hy
    obtain ⟨hxs, hxn⟩ := (finals_exact ok ..).mp hx
    obtain ⟨hys, hyn⟩ := (finals_exact ok ..).mp hy
    obtain ⟨a, b, hxa, hyb, hab⟩ := hjoin x y hxs hys
    have hax : a = x := hxn.reflTransGen_eq hxa
    have hby : b = y := hyn.reflTransGen_eq hyb
    exact hax ▸ hby ▸ hab

private theorem inhabitedFinals {mu : Map} {perm : LivePerm} {w : Weights} {rs : List (TellRule σ)}
    (ok : ranked w rs = true) (s : Config σ) : finals w mu perm rs s ≠ [] := by
  obtain ⟨t, hrun, hnorm⟩ := exists_normalForm_of_acc (accessible ok s)
  intro hnil
  have hmem := (finals_exact ok ..).mpr ⟨hrun, hnorm⟩
  rw [hnil] at hmem; cases hmem

inductive Verdict (σ : LPSignature) where
  | unranked
  | unique (target : Config σ)
  | disagree (left right : Config σ)

instance : DecidableEq (Verdict σ)
  | .unranked, .unranked => isTrue rfl
  | .unique a, .unique b =>
    if h : a = b then isTrue (congrArg Verdict.unique h) else isFalse fun he => h (Verdict.unique.inj he)
  | .disagree a₁ a₂, .disagree b₁ b₂ =>
    if h₁ : a₁ = b₁ then
      if h₂ : a₂ = b₂ then isTrue (h₁ ▸ h₂ ▸ rfl)
      else isFalse fun he => h₂ (Verdict.disagree.inj he).2
    else isFalse fun he => h₁ (Verdict.disagree.inj he).1
  | .unranked, .unique _ | .unranked, .disagree _ _
  | .unique _, .unranked | .unique _, .disagree _ _
  | .disagree _ _, .unranked | .disagree _ _, .unique _ => isFalse fun h => by cases h

/-- Exact decision procedure for data + knowledge confluence (`ConfigEquiv`)
from a concrete starting configuration. -/
def diagnose (w : Weights) (mu : Map) (perm : LivePerm) (rs : List (TellRule σ))
    (s : Config σ) : Verdict σ :=
  if ranked w rs = true then
    match finals w mu perm rs s with
    | [] => .unranked
    | first :: rest =>
      match rest.find? (fun x => !(configEquivBool x first)) with
      | none => .unique first
      | some other => .disagree first other
  else .unranked

theorem diagnose_unique {mu : Map} {perm : LivePerm} {w : Weights} {rs : List (TellRule σ)}
    {s target : Config σ} (h : diagnose w mu perm rs s = .unique target) :
    ranked w rs = true ∧
    ReflTransGen (Step mu perm rs) s target ∧ IsNormal (Step mu perm rs) target ∧
    (∀ n, ReflTransGen (Step mu perm rs) s n → IsNormal (Step mu perm rs) n → ConfigEquiv n target) ∧
    JoinsUpTo mu perm rs ConfigEquiv s := by
  unfold diagnose at h
  split at h
  · rename_i ok
    cases hfin : finals w mu perm rs s with
    | nil => exact absurd hfin (inhabitedFinals ok s)
    | cons first rest =>
      rw [hfin] at h
      dsimp only at h
      split at h
      · rename_i hfind
        cases h
        have hHead : target ∈ finals w mu perm rs s := by rw [hfin]; exact List.mem_cons_self
        obtain ⟨hRun, hNorm⟩ := (finals_exact ok ..).mp hHead
        have hAll : ∀ x ∈ finals w mu perm rs s, ConfigEquiv x target := by
          intro x hx
          rw [hfin] at hx
          rcases List.mem_cons.mp hx with rfl | hrest
          · exact configEquiv_equivalence.refl _
          · have hnot := List.find?_eq_none.mp hfind x hrest
            simp only [Bool.not_eq_true'] at hnot
            exact (configEquivBool_exact x target).mp (Bool.eq_true_of_not_eq_false hnot)
        refine ⟨ok, hRun, hNorm, fun n hr hn => hAll n ((finals_exact ok ..).mpr ⟨hr, hn⟩), ?_⟩
        exact (unique_up_to_iff ok s).mp fun x hx y hy =>
          configEquiv_equivalence.trans (hAll x hx) (configEquiv_equivalence.symm (hAll y hy))
      · cases h
  · cases h

theorem diagnose_disagree {mu : Map} {perm : LivePerm} {w : Weights} {rs : List (TellRule σ)}
    {s left right : Config σ} (h : diagnose w mu perm rs s = .disagree left right) :
    ranked w rs = true ∧
    ReflTransGen (Step mu perm rs) s left ∧ IsNormal (Step mu perm rs) left ∧
    ReflTransGen (Step mu perm rs) s right ∧ IsNormal (Step mu perm rs) right ∧
    ¬ ConfigEquiv left right ∧ ¬ JoinsUpTo mu perm rs ConfigEquiv s := by
  unfold diagnose at h
  split at h
  · rename_i ok
    cases hfin : finals w mu perm rs s with
    | nil => exact absurd hfin (inhabitedFinals ok s)
    | cons first rest =>
      rw [hfin] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i other hfind
        cases h
        have hHead : left ∈ finals w mu perm rs s := by rw [hfin]; exact List.mem_cons_self
        have hOther : right ∈ finals w mu perm rs s := by
          rw [hfin]; exact List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hfind)
        have hPred := List.find?_some hfind
        simp only [Bool.not_eq_true'] at hPred
        have hNotEq : ¬ ConfigEquiv left right := fun heq => by
          have hsym := configEquiv_equivalence.symm heq
          have htrue := (configEquivBool_exact right left).mpr hsym
          rw [hPred] at htrue; cases htrue
        obtain ⟨hLRun, hLNorm⟩ := (finals_exact ok ..).mp hHead
        obtain ⟨hRRun, hRNorm⟩ := (finals_exact ok ..).mp hOther
        refine ⟨ok, hLRun, hLNorm, hRRun, hRNorm, hNotEq, fun hjoin => ?_⟩
        exact hNotEq ((unique_up_to_iff ok s).mpr hjoin left hHead right hOther)
  · cases h

/-- Exact decision procedure for data-only confluence (`c₁.roots = c₂.roots`),
intentionally ignoring non-equivalent constraint stores so data-vs-knowledge
divergence can be distinguished cleanly. -/
def diagnoseData (w : Weights) (mu : Map) (perm : LivePerm) (rs : List (TellRule σ))
    (s : Config σ) : Verdict σ :=
  if ranked w rs = true then
    match finals w mu perm rs s with
    | [] => .unranked
    | first :: rest =>
      match rest.find? (fun x => decide (x.roots ≠ first.roots)) with
      | none => .unique first
      | some other => .disagree first other
  else .unranked

theorem diagnoseData_unique {mu : Map} {perm : LivePerm} {w : Weights} {rs : List (TellRule σ)}
    {s target : Config σ} (h : diagnoseData w mu perm rs s = .unique target) :
    ranked w rs = true ∧
    ReflTransGen (Step mu perm rs) s target ∧ IsNormal (Step mu perm rs) target ∧
    JoinsUpTo mu perm rs (fun a b => a.roots = b.roots) s := by
  unfold diagnoseData at h
  split at h
  · rename_i ok
    cases hfin : finals w mu perm rs s with
    | nil => exact absurd hfin (inhabitedFinals ok s)
    | cons first rest =>
      rw [hfin] at h
      dsimp only at h
      split at h
      · rename_i hfind
        cases h
        have hHead : target ∈ finals w mu perm rs s := by rw [hfin]; exact List.mem_cons_self
        obtain ⟨hRun, hNorm⟩ := (finals_exact ok ..).mp hHead
        have hAll : ∀ x ∈ finals w mu perm rs s, x.roots = target.roots := by
          intro x hx
          rw [hfin] at hx
          rcases List.mem_cons.mp hx with rfl | hrest
          · rfl
          · have hnot := List.find?_eq_none.mp hfind x hrest
            simpa using hnot
        exact ⟨ok, hRun, hNorm, (unique_up_to_iff ok s).mp fun x hx y hy =>
          (hAll x hx).trans (hAll y hy).symm⟩
      · cases h
  · cases h

theorem diagnoseData_disagree {mu : Map} {perm : LivePerm} {w : Weights} {rs : List (TellRule σ)}
    {s left right : Config σ} (h : diagnoseData w mu perm rs s = .disagree left right) :
    ranked w rs = true ∧
    ReflTransGen (Step mu perm rs) s left ∧ IsNormal (Step mu perm rs) left ∧
    ReflTransGen (Step mu perm rs) s right ∧ IsNormal (Step mu perm rs) right ∧
    left.roots ≠ right.roots ∧ ¬ JoinsUpTo mu perm rs (fun a b => a.roots = b.roots) s := by
  unfold diagnoseData at h
  split at h
  · rename_i ok
    cases hfin : finals w mu perm rs s with
    | nil => exact absurd hfin (inhabitedFinals ok s)
    | cons first rest =>
      rw [hfin] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i other hfind
        cases h
        have hHead : left ∈ finals w mu perm rs s := by rw [hfin]; exact List.mem_cons_self
        have hOther : right ∈ finals w mu perm rs s := by
          rw [hfin]; exact List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hfind)
        have hPred := List.find?_some hfind
        have hNe : left.roots ≠ right.roots := (of_decide_eq_true hPred).symm
        obtain ⟨hLRun, hLNorm⟩ := (finals_exact ok ..).mp hHead
        obtain ⟨hRRun, hRNorm⟩ := (finals_exact ok ..).mp hOther
        refine ⟨ok, hLRun, hLNorm, hRRun, hRNorm, hNe, fun hjoin => ?_⟩
        exact hNe ((unique_up_to_iff ok s).mpr hjoin left hHead right hOther)
  · cases h

end StepRelation

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedAddressedEdits
