module

public import Mettapedia.Languages.Lean.Spec.InstanceHistory

/-!
# An admitted example of the instance comparison

Start with equality and its recursor. Introduce A : Type, a postulate
K with two universe parameters at A, and the opaque identity f on A,
also with two parameters. The proofs below distinguish the universe of
the function from the universe of its argument. Both are absent from
the final result type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.InstanceObservation.Examples

open Revision (Theory Derives Grows)
open Revision.Controls (eqNew)
open EqualityModel (base)
open Lean4Lean (VLevel recName)
open _root_.Lean (Name)

abbrev carrierInfo := ConstInfo.axiomInfo `A 0 universeOne false
abbrev datumInfo := ConstInfo.axiomInfo `K 2 (ground `A) false
abbrev fnInfo := ConstInfo.opaqueInfo `f 2 (arrow `A) (.lam (ground `A) (.bvar 0)) false

abbrev start := base.append [carrierInfo]
abbrev middle := start.append [datumInfo]
abbrev full := middle.append [fnInfo]

theorem apart {x y : Name} (ne : nameEqB x y = false) : x ≠ y :=
  fun eq => Bool.false_ne_true (ne.symm.trans (nameEqB_iff.mpr eq))

private theorem notQuot {n : Name} (test : Check.quotNameB n = false) : isQuotFamily n = false :=
  (Check.isQuotFamily_eq n).trans test

theorem free {n : Name} (h : n ≠ eqName) (h' : n ≠ eqReflName) (h'' : n ≠ recName eqName) :
    base.env.lookup n = none := by
  cases present : base.env.lookup n with
  | none => rfl
  | some ci =>
    change (eqNew.records.foldl Env.extend Env.empty).lookup n = some ci at present
    rcases Env.lookup_foldl_extend present with ⟨hit,same⟩ | impossible
    · change ci ∈ [_,_,_] at hit
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
      rcases hit with rfl|rfl|rfl
      · exact False.elim (h same.symm)
      · exact False.elim (h' same.symm)
      · exact False.elim (h'' same.symm)
    · contradiction

theorem first : File {} start := by
  exact (initial.add (ci := carrierInfo) (free (apart rfl) (apart rfl) (apart rfl)) (notQuot rfl)
    (.assumption ⟨notQuot rfl,by simp,trivial⟩ (by simp) (by trivial)
      (.sortDF (l := .succ .zero) (by trivial) (by trivial) rfl)) rfl).1

def A : Entry start `A universeOne :=
  Entry.last initial.history.valid carrierInfo ⟨by simp [carrierInfo,ConstInfo.hideProof,ConstInfo.isUnsafe],
    by simp [carrierInfo,ConstInfo.hideProof,ConstInfo.isPartial]⟩ (apart rfl) (apart rfl)

theorem carrier_at {U : Nat} {Γ : List LocalDecl} :
    Derives start U .safe Γ (ground `A) (ground `A) universeOne :=
  .constDF A.present A.allowed (by trivial) (fun _ h => nomatch h) (fun _ h => nomatch h) rfl .nil

theorem second : File {} middle ∧ Grows start middle := by
  have empty : start.env.lookup `K = none := by
    change (base.env.extend carrierInfo).lookup `K = none
    rw [Env.lookup_extend_ne _ _ (apart rfl)]
    exact free (apart rfl) (apart rfl) (apart rfl)
  exact first.add (ci := datumInfo) empty (notQuot rfl)
    (.assumption ⟨notQuot rfl,by simp,trivial⟩ (by simp) (fun _ h => nomatch h) carrier_at) rfl

theorem third : File {} full ∧ Grows middle full := by
  have empty : middle.env.lookup `f = none := by
    change ((base.env.extend carrierInfo).extend datumInfo).lookup `f = none
    rw [Env.lookup_extend_ne _ _ (apart rfl),Env.lookup_extend_ne _ _ (apart rfl)]
    exact free (apart rfl) (apart rfl) (apart rfl)
  have visible {Γ : List LocalDecl} :
      Derives middle 2 .safe Γ (ground `A) (ground `A) universeOne :=
    carrier_at.weakenTheory second.2
  exact second.1.add (ci := fnInfo) empty (notQuot rfl)
    (.opaqueValue (by simp) (by simp [Expr.LevelWF])
      (by simp [Expr.LevelWF]) (.forallEDF visible visible)
      (.lamDF visible (.bvar .zeroC))) rfl

def domain : Entry full `A universeOne := A.grow (second.2.trans third.2)
def datum : Entry full `K (ground `A) :=
  (Entry.last first.history.valid datumInfo (by
    simp [datumInfo,ConstInfo.hideProof,constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial])
    (apart rfl) (apart rfl)).grow third.2
def function : Entry full `f (arrow `A) :=
  Entry.last second.1.history.valid fnInfo (by
    simp [fnInfo,ConstInfo.hideProof,constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial])
    (apart rfl) (apart rfl)

abbrev applied (ls xs : List VLevel) := Expr.app (.const `f ls) (.const `K xs)

theorem test {ls ms xs ys : List VLevel} (U : Nat)
    (left : ∀ l ∈ ls, l.WF U) (right : ∀ l ∈ ms, l.WF U)
    (in_left : ∀ l ∈ xs, l.WF U) (in_right : ∀ l ∈ ys, l.WF U)
    (len : ls.length = 2) (width : xs.length = 2) :
    (∃ T, Derives full U .safe [] (applied ls xs) (applied ms ys) T) ↔
      Equivalent ls ms ∧ Equivalent xs ys :=
  applied_iff third.1.fragment third.1.law .nil domain function datum left right in_left in_right len width

end Mettapedia.Languages.Lean.Spec.InstanceObservation.Examples
