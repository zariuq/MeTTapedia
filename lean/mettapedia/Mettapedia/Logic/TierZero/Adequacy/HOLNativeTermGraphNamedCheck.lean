module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphNamedMeaning

/-! # Cold validation of a submitted named HOL graph

Each named key is compiled using the actual address-only constructor, and its
stored canonical handle is compared with the submitted one. All canonical
type and term rows required by the submitted snapshot must already exist.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
open Mettapedia.Languages.OpenTheory

private theorem sameRows {a b : Array α} (size : a.size = b.size)
    (kept : ∀ (i : Nat) x, a[i]? = some x → b[i]? = some x) : a = b := by
  apply Array.ext_getElem?
  intro i
  by_cases live : i < a.size
  · have yes := Array.getElem?_eq_getElem (xs := a) live
    rw [kept i _ yes,yes]
  · have no : b.size ≤ i := by omega
    simp [Array.getElem?_eq_none_iff.mpr (by omega : a.size ≤ i),Array.getElem?_eq_none_iff.mpr no]

def frozen (g : Graph) (names : Array NamedNode) : Graph := {g with named := names}

structure NamePrefix (g : Graph) where
  rows : Array NamedNode
  proof : ∀ τ κ, FaithfulTypes g τ → NamedWF (frozen g rows) τ κ

def NamePrefix.start (g : Graph) : NamePrefix g :=
  ⟨#[],fun _ _ _ _ _ read => by simp [frozen] at read⟩

def NamePrefix.step (g : Graph) (s : NamePrefix g) (n : NamedNode) : Option (NamePrefix g) := do
  let before := frozen g s.rows
  match issued : pushNamed before n.key with
  | none => none
  | some (after,id) =>
    if size : after.types.size = g.types.size ∧ after.terms.size = g.terms.size then
      guard (id = s.rows.size ∧ after.named[id]? = some n ∧ after.named.size = s.rows.size+1)
      return ⟨after.named,by
        intro τ κ faithful
        have prev := s.proof τ κ faithful
        obtain ⟨⟨mid,root⟩,built,done⟩ := Option.bind_eq_some_iff.mp issued
        have f := Option.some.inj done
        have ext := (compileNamed_sound built prev faithful).1
        have om : mid.ops = after.ops := congrArg (fun x : Graph × Id => x.1.ops) f
        have mt : mid.types = after.types := congrArg (fun x : Graph × Id => x.1.types) f
        have mm : mid.terms = after.terms := congrArg (fun x : Graph × Id => x.1.terms) f
        have tyEq : g.types = after.types := sameRows size.1.symm
          (fun i r seen => mt ▸ ext.types seen)
        have tmEq : g.terms = after.terms := sameRows size.2.symm
          (fun i r seen => mm ▸ ext.terms seen)
        have e : Extends after (frozen g after.named) :=
          ⟨(ext.ops.trans om).symm,fun seen => tyEq ▸ seen,fun seen => tmEq ▸ seen⟩
        intro i node read
        obtain ⟨t,nt,ct⟩ := pushNamed_sound issued prev faithful i node read
        exact ⟨t,nt.later e (fun _ _ h => h),ct.later e⟩⟩
    else none

def validateNames (g : Graph) (s : NamePrefix g) : List NamedNode → Option (NamePrefix g)
  | [] => some s
  | n::rest => do validateNames g (← s.step g n) rest

def checkNamed (g : Graph) : Bool :=
  (validateNames g (.start g) g.named.toList).any (fun fin => decide (fin.rows = g.named))

theorem checkNamed_sound (ok : checkNamed g = true) (faithful : FaithfulTypes g τ) : NamedWF g τ κ := by
  obtain ⟨s,_,same⟩ := (Option.any_eq_true _ _).mp ok
  have eq := of_decide_eq_true same
  have wf := s.proof τ κ faithful
  simpa [frozen,eq] using wf

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
