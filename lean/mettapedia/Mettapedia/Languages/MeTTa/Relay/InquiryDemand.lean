module

public import Mettapedia.Languages.MeTTa.Relay.FamilyMeaning
public import Mettapedia.Machines.DependentInspection

/-!
# Two demands on one dependent inquiry

At horizon k+1 an inquiry can ask at horizon k+1. The left subtree is
then indexed by k+1, the right by k. A method returning the entire
left result can demand either one or both before it returns.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.InquiryDemand

open Mettapedia.TypeTheory
open Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.Paths
open Mettapedia.Machines.DependentFold
open Mettapedia.GSLT.Dynamics.ResumptionAlgebra
open FamilyMeaning.TwoReplies

inductive Strategy where
  | left | both | reverse | repeatLeft

abbrev Key := ℕ × Bool

def coordinate : PEmpty.{1} ⊕ ((Σ _ : ℕ, U ⊕ U) ⊕ PEmpty.{1}) → Key
  | .inl v | .inr (.inr v) => nomatch v
  | .inr (.inl ⟨j,.inl _⟩) => (j,false)
  | .inr (.inl ⟨j,.inr _⟩) => (j,true)

def label : ∀ A n (s : meaning.Node A n), meaning.polynomial.Position s → Key
  | _,_,⟨⟨0,_⟩,(_, _),rfl⟩ => PEmpty.elim
  | _,_,⟨⟨1,_⟩,⟨_,_,_⟩,rfl⟩ => coordinate

def slot (j : ℕ) (b : Bool) : PEmpty.{1} ⊕ ((Σ _ : ℕ, U ⊕ U) ⊕ PEmpty.{1}) :=
  .inr (.inl ⟨j, if b then .inr .unit else .inl .unit⟩)

def inspectWith (z : Strategy) : Methods meaning.polynomial answer Key where
  label := label
  body
    | _,_,⟨⟨0,_⟩,(_, sample),rfl⟩,_ => pure (sample,.here)
    | A,_,⟨⟨1,_⟩,⟨k,f,_⟩,rfl⟩,_ => by
      have eq : f = (fun _ => ⟨PUnit.unit,PUnit.unit⟩) := by
        funext j
        cases f j with
        | mk u v => cases u; cases v; rfl
      subst f
      let l : meaning.polynomial.Position (surveyNode A k) := slot (k+1) false
      let r : meaning.polynomial.Position (surveyNode A k) := slot (k+1) true
      exact match z with
        | .left => perform l fun x => pure x
        | .both => perform l fun x => perform r fun _ => pure x
        | .reverse => perform r fun _ => perform l fun x => pure x
        | .repeatLeft => perform l fun x => perform l fun _ => pure x

noncomputable section

open IndexedPolynomial

/-- All four strategies implement the same displayed equations on
the full interpretation, including the horizon witness. -/
theorem agrees (z : Strategy) : (inspectWith z).algebra.initialSection.toFun = run := by
  apply meaning.unique answer method
  intro A i s children
  rcases s with ⟨⟨j,h⟩,data,rfl⟩
  change j < 2 at h
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · rcases data with ⟨n,x⟩
    rfl
  · rcases data with ⟨k, f, u⟩
    have eq : f = (fun _ => ⟨PUnit.unit, PUnit.unit⟩) := by
      funext i
      cases f i with
      | mk u v => cases u; cases v; rfl
    subst f
    cases u
    cases z <;> rfl

variable {A : Type} {n : ℕ}

def paths (z : Strategy) (t : Tree A n) (p : List Key) :=
  ((inspectWith z).visits A n t p).2

theorem same_paths (t : Fix meaning.polynomial A n) (p u : List Key) :
    u ∈ paths .both t p ↔ u ∈ paths .reverse t p := by
  refine Fix.rec (motive := fun _ x => ∀ q, u ∈ paths .both x q ↔ u ∈ paths .reverse x q) ?_ t p
  · intro i s children ih p
    rcases s with ⟨⟨j,h⟩,data,rfl⟩
    have hj : j < 2 := h
    rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
    · rcases data with ⟨_,_⟩
      rfl
    · rcases data with ⟨k, f, u'⟩
      have eq : f = (fun _ => ⟨PUnit.unit, PUnit.unit⟩) := by
        funext q; cases f q with
        | mk v w => cases v; cases w; rfl
      subst f
      cases u'
      let l : meaning.polynomial.Position (surveyNode A k) := slot (k+1) false
      let r : meaning.polynomial.Position (surveyNode A k) := slot (k+1) true
      let asked := fun z i => paths z (children i) (p ++ [coordinate i])
      change u ∈ p :: (asked .both l ++ (asked .both r ++ [])) ↔
        u ∈ p :: (asked .reverse r ++ (asked .reverse l ++ []))
      simp only [List.append_nil, List.mem_cons, List.mem_append]
      exact or_congr Iff.rfl ((or_congr (ih l _) (ih r _)).trans or_comm)

theorem order_preserves_delivery (t : Tree A n) (hidden : List Key → Bool) :
    forgetStop ((inspectWith .both).inspect hidden A n t []) =
    forgetStop ((inspectWith .reverse).inspect hidden A n t []) := by
  apply (Methods.same_delivery ..).mpr _ hidden
  rw [agrees, agrees]
  exact ⟨rfl,same_paths t []⟩

def sample (k : ℕ) : Tree ℕ (k+1) :=
  issue k (fun j => note j j) (fun _ => note k 0)

def observed (z : Strategy) (k : ℕ) (mask : List Key → Bool) :=
  (inspectWith z).inspect mask ℕ (k+1) (sample k) []

theorem first_objection (k : ℕ) :
    observed .both k (fun path => !path.isEmpty) = .inl [(k+1,false)] ∧
    observed .reverse k (fun path => !path.isEmpty) = .inl [(k+1,true)] :=
  ⟨rfl,rfl⟩

def hideRight : List Key → Bool
  | (_,true) :: _ => true
  | _ => false

theorem withheld (k : ℕ) :
    observed .both k hideRight = .inl [(k+1,true)] ∧
    observed .left k hideRight = .inr (k+1,.here) :=
  ⟨rfl,rfl⟩

theorem repeated (t : Fix meaning.polynomial A n) (p : List Key) (hide : List Key → Bool) :
    (inspectWith .repeatLeft).inspect hide A n t p = (inspectWith .left).inspect hide A n t p := by
  refine Fix.rec (motive := fun i x => ∀ q,
    (inspectWith .repeatLeft).inspect hide A i x q = (inspectWith .left).inspect hide A i x q)
    ?_ t p
  intro i s children ih path
  rcases s with ⟨⟨j,h⟩,data,rfl⟩
  have hj : j < 2 := h
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · rcases data with ⟨_,_⟩
    rfl
  · rcases data with ⟨k, f, u⟩
    have eq : f = (fun _ => ⟨PUnit.unit, PUnit.unit⟩) := by
      funext q; cases f q with
      | mk v w => cases v; cases w; rfl
    subst f
    cases u
    let l : meaning.polynomial.Position (surveyNode A k) := slot (k+1) false
    let q := path ++ [(k+1,false)]
    let askL := fun z => (inspectWith z).inspect hide A (k+1) (children l) q
    change (if hide path then Sum.inl path else
       (askL .repeatLeft).elim Sum.inl (fun x => (askL .repeatLeft).elim Sum.inl (fun _ => .inr x))) =
       (if hide path then Sum.inl path else (askL .left).elim Sum.inl Sum.inr)
    have same : askL .repeatLeft = askL .left := ih l q
    rw [same]
    cases askL .left <;> rfl

/-- Repeatedly inspect the same horizon-one reply. All other
horizons are available, but this particular client never requests them. -/
def chain : ℕ → Tree ℕ 1
  | 0 => note 1 1
  | k+1 => issue 0 (fun j => match j with
      | 0 => note 0 0
      | 1 => chain k
      | n+2 => note (n+2) (n+2)) (fun _ => note 0 0)

theorem entries (k : ℕ) (p : List Key) :
    (paths .left (chain k) p).length = k+1 ∧
    (paths .repeatLeft (chain k) p).length + 1 = 2^(k+1) := by
  induction k generalizing p with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    let q := p ++ [(1,false)]
    let once := paths .left (chain k) q
    let twice := paths .repeatLeft (chain k) q
    obtain ⟨one,two⟩ := ih q
    change once.length = k+1 at one
    change twice.length + 1 = 2^(k+1) at two
    change (p :: (once ++ [])).length = k+1+1 ∧
      (p :: (twice ++ (twice ++ []))).length + 1 = 2^(k+1+1)
    rw [pow_succ _ (k+1), ← two]
    simp only [List.append_nil, List.length_cons, List.length_append, one, true_and]
    omega

end

end Mettapedia.Languages.MeTTa.Relay.InquiryDemand
