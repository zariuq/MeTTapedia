module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.MegalodonHOTG.SetTheory

public meta import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.MegalodonHOTG.SetTheory
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.MegalodonHOTG.SetTheory
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# Typing and membership, in the judgment

The constants of set theory over the tower inside the sets (`MegalodonHOTG.SetTheory`) include three
coercions: `elem A a` takes a term `a` of a type `A` that is a set to a set, `member A a` is a
proof that this set is a member of `A`, and `the A x p` takes a set `x` with a proof `p` that
it is a member of `A` to a term of `A`. `MegalodonHOTG.SetTheory` gives their model. This file is
about what the judgment derives from their two equations, in every package over the set
theory that contains the steps of the family.

* `the A x p` is a term of `A` (`the_typed`).
* **The two round trips** (`elem_the_rule`, `the_elem_rule`): a set with a proof of membership,
  taken as a term and back as a set, is the set; a term, taken as a set and back as a term
  with any proof of the membership of that set, is the term.
* **The term does not depend on the proof** (`the_proof_independent`): for two proofs `p` and
  `q` that `x` is a member of `A`, `the A x p` and `the A x q` are equal terms of `A`. This is
  derived from the two round trips; no rule says that two proofs are equal.

Positive example: the universe at a level, taken as a set and back as a term of the universe
at the next level with the proof `member` gives, is the universe at the level
(`universe_roundTrip`). Negative example: the empty set, as a type, has no closed term in the
package of set theory (`empty_no_term`), relative to cofinally many inaccessible cardinals in
two universes; so no closed proof of a membership in the empty set is turned into a term by
`the`.
-/

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TowerInterpretation
namespace MegalodonHOTG

open Presentation Presentation.TypedEquality Presentation.TypedEquality.Annotated
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.Logic.HOL.Embedding

universe u

variable {L : Type} [LevelOrder L]

/-- **A package computes as the set theory** when it contains the steps of the family of the
constants of set theory, with their premises. -/
abbrev ComputesAsSetTheory {R' : Rules (Head L)} (Q : ChurchRules R') : Prop :=
  StepsWithin (familyChurch (rules L) (setDecls L) (setEquations L)) Q

/-- The package of the family computes as the set theory. -/
theorem setTheory_computes : ComputesAsSetTheory (setTheory L) :=
  StepsWithin.sum_right (bare L) (familyChurch (rules L) (setDecls L) (setEquations L))

omit [LevelOrder L] in
/-- The first round trip is an equation of the family. -/
theorem elemThe_member : elemThe L ∈ setEquations L :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

omit [LevelOrder L] in
/-- The second round trip is an equation of the family. -/
theorem theElem_member : theElem L ∈ setEquations L :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))

section Judgment

variable {R' : Rules (Head L)} {Q : ChurchRules R'} {n : Nat} {Γ : CCtx (Head L) n}

omit [LevelOrder L] in
/-- The type of `the A` at a set: the proofs that the set is a member of `A` give terms of
`A`. -/
theorem theApp_type (A y : CTm (Head L) n) :
    CTm.inst0 y (.pi (cHolds (cIn (.var 0) (A.rename Fin.succ)))
        ((A.rename Fin.succ).rename Fin.succ)) =
      .pi (cHolds (cIn y A)) (A.rename Fin.succ) := by
  have back : CTm.inst0 y (CTm.rename Fin.succ A) = A := CTm.inst0_rename_wk y A
  have lifted : CTm.subst (CTm.liftSub (CTm.subst0 y))
      (CTm.rename Fin.succ (CTm.rename Fin.succ A)) = CTm.rename Fin.succ A :=
    (CTm.subst_liftSub_wk (CTm.subst0 y) (CTm.rename Fin.succ A)).trans
      (congrArg (CTm.rename Fin.succ) back)
  show CTm.pi (cHolds (cIn y (CTm.inst0 y (CTm.rename Fin.succ A))))
    (CTm.subst (CTm.liftSub (CTm.subst0 y)) (CTm.rename Fin.succ (CTm.rename Fin.succ A))) = _
  rw [back, lifted]

variable (covers : OverSetTheory Q)

include covers in
/-- `the A` takes a set and a proof that it is a member of `A` to a term of `A`. -/
theorem theApp_typed {A : CTm (Head L) n} (hA : CTyped Q Γ A allSets) :
    CTyped Q Γ (.app (.const theN) A)
      (.pi allSets (.pi (cHolds (cIn (.var 0) (A.rename Fin.succ)))
        ((A.rename Fin.succ).rename Fin.succ))) :=
  .appElim (B := .pi allSets (.pi (cHolds (cIn (.var 0) (.var 1))) (.var 2)))
    (theConst_typed covers) hA

include covers in
/-- **A set proved to be a member of a type that is a set is a term of the type.** -/
theorem the_typed {A x p : CTm (Head L) n} (hA : CTyped Q Γ A allSets)
    (hx : CTyped Q Γ x allSets) (hp : CTyped Q Γ p (cHolds (cIn x A))) :
    CTyped Q Γ (cThe A x p) A := by
  have second := CDerivable.appElim (theApp_typed covers hA) hx
  rw [theApp_type] at second
  have third := CDerivable.appElim second hp
  have back : CTm.inst0 p (CTm.rename Fin.succ A) = A := CTm.inst0_rename_wk p A
  rw [back] at third
  exact third

variable (computes : ComputesAsSetTheory Q)

include covers computes in
/-- **A set with a proof of membership, taken as a term and back as a set, is the set.** -/
theorem elem_the_rule {A x p : CTm (Head L) n} (hA : CTyped Q Γ A allSets)
    (hx : CTyped Q Γ x allSets) (hp : CTyped Q Γ p (cHolds (cIn x A))) :
    CEqual Q Γ (cElem A (cThe A x p)) x allSets :=
  have typed : CSubstMor Q (elemThe L).telescope Γ
      (fun j : Fin 3 => match j with
        | ⟨0, _⟩ => p
        | ⟨1, _⟩ => x
        | ⟨2, _⟩ => A) :=
    fun j => match j with
      | ⟨0, _⟩ => hp
      | ⟨1, _⟩ => hx
      | ⟨2, _⟩ => hA
  family_equation_holds (rules L) computes elemThe_member _ typed
    (elem_typed covers hA (the_typed covers hA hx hp)) hx

include covers computes in
/-- **A term of a type that is a set, taken as a set and back as a term, is the term**, with
any proof that the set is a member of the type. -/
theorem the_elem_rule {A a q : CTm (Head L) n} (hA : CTyped Q Γ A allSets)
    (ha : CTyped Q Γ a A) (hq : CTyped Q Γ q (cHolds (cIn (cElem A a) A))) :
    CEqual Q Γ (cThe A (cElem A a) q) a A :=
  have typed : CSubstMor Q (theElem L).telescope Γ
      (fun j : Fin 3 => match j with
        | ⟨0, _⟩ => q
        | ⟨1, _⟩ => a
        | ⟨2, _⟩ => A) :=
    fun j => match j with
      | ⟨0, _⟩ => hq
      | ⟨1, _⟩ => ha
      | ⟨2, _⟩ => hA
  family_equation_holds (rules L) computes theElem_member _ typed
    (the_typed covers hA (elem_typed covers hA ha) hq) ha

include covers in
/-- Moving a set along conversion preserves the same membership proof.
No equality between different membership proofs is needed. -/
theorem the_congr {A x y p : CTm (Head L) n} (hA : CTyped Q Γ A allSets)
    (same : CEqual Q Γ x y allSets) (hp : CTyped Q Γ p (cHolds (cIn x A))) :
    CTyped Q Γ p (cHolds (cIn y A)) ∧ CEqual Q Γ (cThe A x p) (cThe A y p) A := by
  have atSet : CEqual Q Γ (.app (.const inN) x) (.app (.const inN) y) (.pi allSets cProp) :=
    .appCong (B := .pi allSets cProp) (.refl (in_typed covers)) same
  have statement : CEqual Q Γ (cIn x A) (cIn y A) cProp :=
    .appCong (B := cProp) atSet (.refl hA)
  have proofs : CEqual Q Γ (cHolds (cIn x A)) (cHolds (cIn y A)) U0 :=
    .appCong (B := U0) (.refl (holds_typed covers)) statement
  refine ⟨.conv hp proofs (covers.contains.isUniverse (.sort _)), ?_⟩
  have fn := CDerivable.appCong (.refl (theApp_typed covers hA)) same
  rw [theApp_type] at fn
  have result := CDerivable.appCong fn (.refl hp)
  have weaken : CTm.inst0 p (CTm.rename Fin.succ A) = A := CTm.inst0_rename_wk p A
  rw [weaken] at result
  exact result

include covers in
/-- Assume only the return with the specific evidence produced by
`member`, and the return to sets with arbitrary evidence. Forgetting
which proof was used is then equivalent to reflecting conversion. The
package need not admit the whole family of computation rules. -/
theorem the_independent_iff_elem_reflects {A : CTm (Head L) n} (hA : CTyped Q Γ A allSets)
    (back : ∀ {x p}, CTyped Q Γ x allSets → CTyped Q Γ p (cHolds (cIn x A)) →
      CEqual Q Γ (cElem A (cThe A x p)) x allSets)
    (canonical : ∀ {a}, CTyped Q Γ a A →
      CEqual Q Γ (cThe A (cElem A a) (cMember A a)) a A) :
    (∀ {x p q}, CTyped Q Γ x allSets → CTyped Q Γ p (cHolds (cIn x A)) →
      CTyped Q Γ q (cHolds (cIn x A)) → CEqual Q Γ (cThe A x p) (cThe A x q) A) ↔
    (∀ {a b}, CTyped Q Γ a A → CTyped Q Γ b A →
      CEqual Q Γ (cElem A a) (cElem A b) allSets → CEqual Q Γ a b A) := by
  constructor
  · intro independent a b ha hb same
    obtain ⟨use, change⟩ := the_congr covers hA same (member_typed covers hA ha)
    have agree := independent (elem_typed covers hA hb) use (member_typed covers hA hb)
    exact .trans (.symm (canonical ha)) (.trans change (.trans agree (canonical hb)))
  · intro reflects x p q hx hp hq
    exact reflects (the_typed covers hA hx hp) (the_typed covers hA hx hq)
      (.trans (back hx hp) (.symm (back hx hq)))

include covers computes in
theorem elem_reflects {A a b : CTm (Head L) n} (hA : CTyped Q Γ A allSets)
    (ha : CTyped Q Γ a A) (hb : CTyped Q Γ b A)
    (same : CEqual Q Γ (cElem A a) (cElem A b) allSets) : CEqual Q Γ a b A := by
  have member := member_typed covers hA ha
  obtain ⟨use, change⟩ := the_congr covers hA same member
  exact .trans (.symm (the_elem_rule covers computes hA ha member))
    (.trans change (the_elem_rule covers computes hA hb use))

include covers computes in
/-- Two proofs of membership give convertible terms of the set. -/
theorem the_proof_independent {A x p q : CTm (Head L) n} (hA : CTyped Q Γ A allSets)
    (hx : CTyped Q Γ x allSets) (hp : CTyped Q Γ p (cHolds (cIn x A)))
    (hq : CTyped Q Γ q (cHolds (cIn x A))) :
    CEqual Q Γ (cThe A x p) (cThe A x q) A :=
  (the_independent_iff_elem_reflects covers hA (elem_the_rule covers computes hA)
    (fun ha => the_elem_rule covers computes hA ha (member_typed covers hA ha))).mpr
      (elem_reflects covers computes hA) hx hp hq

include covers computes in
/-- Positive example: **the universe at a level, taken as a set and back as a term of the
universe at the next level, is the universe at the level.** -/
theorem universe_roundTrip (d : L) :
    CEqual Q Γ
      (cThe (universeAt (LevelOrder.succ d))
        (cElem (universeAt (LevelOrder.succ d)) (universeAt d))
        (cMember (universeAt (LevelOrder.succ d)) (universeAt d)))
      (universeAt d) (universeAt (LevelOrder.succ d)) :=
  the_elem_rule covers computes (universe_isSet covers.contains _)
    (universe_typed covers.contains d) (universe_member covers d)

end Judgment

/-! ## What has no term -/

section Refused

open ZFSetUniverseClosure (CofinalInaccessibles univOf)
open ZFSetUniverseLift (univOf_mem_carrierCode)

variable (small : CofinalInaccessibles.{u}) (large : CofinalInaccessibles.{u + 1})

include small large in
/-- Negative example: **the empty set, as a type, has no closed term** in the package of set
theory, relative to cofinally many inaccessible cardinals in two universes. So no closed
proof of a membership in the empty set is turned into a term by `the`. -/
theorem empty_no_term (t : CTm (Head L) 0) : ¬ CTyped (setTheory L) .nil t cEmpty := by
  have model := lowerSets_setTheory_setModel (L := L) small large (fun _ => LevelOrder.bot)
    (empty_mem_universeSet large ZFSet.omega (LevelOrder.bot : L)) (fun _ => ∅)
  refine CDerivable.no_closed_inhabitant model (fun z inside => ?_) t
  exact ZFSet.notMem_empty z inside

end Refused

end MegalodonHOTG
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TowerInterpretation

end
