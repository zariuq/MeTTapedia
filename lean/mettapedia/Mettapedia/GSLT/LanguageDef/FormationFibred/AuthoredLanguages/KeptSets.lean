module

public import Mettapedia.GSLT.LanguageDef.FormationFibred.SortedFramedAt

/-!
# A set whose kept member steps

A set of items, with a congruence into its members, and a root that turns the item `a` into `b`. A
keep fires inside the set: the member stays, and its contractum joins it. Read with the set laws, that
is a conversion at the set's sort. The set's repetitions are a normal form, not a law, so a keep whose
contractum is already a member is no conversion witness, and no set law relates a set to a
presentation that repeats a member.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred.Authored.KeptSets

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.FormationFibred.Authored
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites (TypingFrame)
open Mettapedia.GSLT.Control (PermStep)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon Same)
open Mettapedia.Logic.Relation.Fibred

def item (label : String) : GrammarRule := { label, category := "Item", params := [], syntaxPattern := [] }

def itemSet : GrammarRule :=
  { label := "ItemSet", category := "Items", params := [.simple "items" (.collection .hashSet (.base "Item"))],
    syntaxPattern := [] }

/-- The congruence into any member of a set. -/
def setCongruence : RewriteRule where
  name := "SetCong"
  typeContext := []
  premises := [.congruence (.fvar "S") (.fvar "T")]
  left := .collection .hashSet [.fvar "S"] (some "rest")
  right := .collection .hashSet [.fvar "T"] (some "rest")

def keptSets : LanguageDef.Source :=
  { LanguageDef.Source.empty "KeptSets" with
    types := ["Item", "Items"], terms := [itemSet, item "a", item "b", item "c"],
    rewrites := [setCongruence] }

def a : Pattern := .apply "a" []
def b : Pattern := .apply "b" []
def c : Pattern := .apply "c" []
def items : Index := (FreeTypeContext.empty, .base "Items")

/-- The root turns `a` into `b` at `Item`. -/
def turn (s : Index) (x y : Pattern) : Prop := s.2 = .base "Item" ∧ x = a ∧ y = b

def turnLaws : SortedRel (Carrier keptSets) →o SortedRel (Carrier keptSets) :=
  ⟨fun _ s x y => turn s x.1 y.1, fun _ _ _ _ _ _ holds => holds⟩

theorem canon_constant (label : String) : canon (.apply label []) = .apply label [] := by
  rw [Mettapedia.OSLF.MeTTaIL.CanonicalBags.canon_apply]
  rfl

/-- The number of a collection's listed members. -/
def memberCount : Pattern → Nat
  | .collection _ elems _ => elems.length
  | _ => 0

theorem PermStep.memberCount_eq {x y : Pattern} (step : PermStep x y) : memberCount x = memberCount y := by
  cases step with
  | permute _ permutation => exact permutation.length_eq
  | element _ _ => simp [memberCount]
  | _ => rfl

theorem b_formed (free : FreeTypeContext) : Formed keptSets (free, .base "Item") b := by
  have typed : HasType keptSets free [] (.apply (item "b").label []) (.base (item "b").category) :=
    .constructor (by simp [keptSets]) (by rintro ⟨_, _, _, bare⟩; cases bare) .nil
  exact ⟨typed, rfl, rfl, rfl⟩

theorem turn_formed {s : Index} {r r' : Pattern} (turned : turn s r r') (_ : Formed keptSets s r) :
    Formed keptSets s r' := by
  obtain ⟨sort, -, rfl⟩ := turned
  obtain ⟨free, t⟩ := s
  simp only at sort
  subst sort
  exact b_formed free

theorem setAC_formed : Formed keptSets items (.collection .hashSet [a, c] none) :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

/-- The kept step: `a` turns into `b` inside `{a, c}`, keeping `a`. -/
theorem kept_step :
    SortedFramedAt keptSets turn items (.collection .hashSet [a, c] none) [.keep 0]
      [.authoredCollection 0] (.collection .hashSet [b, a, c] none) :=
  .keep ⟨⟨itemSet, "items", rfl, rfl, rfl⟩, fun e member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact checkOpenPatternWellSorted_sound (by decide +kernel)
      · exact checkOpenPatternWellSorted_sound (by decide +kernel), rfl⟩
    (by decide +kernel) rfl (.root ⟨rfl, rfl, rfl⟩)

/-- **Positive control: a kept member stepping inside converts the set at its sort.** -/
theorem kept_converts :
    ∃ hb : Formed keptSets items (.collection .hashSet [b, a, c] none),
      Conversion (addressedDeclaration keptSets turnLaws) items
        ⟨_, setAC_formed⟩ ⟨_, hb⟩ :=
  sortedFramedAt_conversion turnLaws turn_formed (fun _ _ turned => turned) kept_step setAC_formed
    (.keep (by simp only [List.map, a, b, c, canon_constant]; decide) .here)

/-- **Negative control: a repeated member is no conversion witness.** Keeping `c` as `a` would give
`{a, a, c}`, which repeats a member; the set laws do not admit it. -/
theorem repeated_not_admitted :
    ¬ KeepsNew (.collection .hashSet [a, a, c] none) [.keep 1] := by
  intro admitted
  cases admitted with
  | keep nodup _ =>
      simp only [List.map, a, c, canon_constant] at nodup
      exact absurd nodup (by decide)

/-- **Negative control: idempotence is no law.** `{a, c}` and `{a, a, c}` present one set, yet no set
law relates them: a permutation keeps the members' number, and a keep admits no repeated member. -/
theorem idempotence_not_a_law :
    Same (.collection .hashSet [a, c] none) (.collection .hashSet [a, a, c] none) ∧
      ∀ (R : SortedRel (Carrier keptSets)) (x z : Carrier keptSets items),
        x.1 = .collection .hashSet [a, c] none → z.1 = .collection .hashSet [a, a, c] none →
          ¬ SetLaw keptSets R items x z := by
  refine ⟨Mettapedia.OSLF.MeTTaIL.CanonicalBags.same_of_bagStep (.members (by simp)), ?_⟩
  intro R x z hx hz law
  cases law with
  | permute _ _ step =>
      have counts := PermStep.memberCount_eq step
      rw [hx, hz] at counts
      exact absurd counts (by decide)
  | keep _ _ u v _ _ hx' at' hz' nodup _ =>
      rw [hx] at hx'
      rw [hz] at hz'
      cases hx'
      injection hz' with _ members _
      injection members with head _
      rw [← head] at nodup
      simp only [List.map, a, c, canon_constant] at nodup
      exact absurd nodup (by decide)

/-! ## Axiom audit -/

#print axioms kept_converts
#print axioms repeated_not_admitted
#print axioms idempotence_not_a_law

end Mettapedia.GSLT.LanguageDef.FormationFibred.Authored.KeptSets
