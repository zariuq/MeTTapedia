module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonComputationSource.Page
public import Mettapedia.GSLT.Compilation.Correctness.ReadingsWrittenOut
import all Init.Data.Repr

/-!
# The lines of a file and what they mean

A file of Megalodon reaches the kernel in three forms: `stands(c, t)` for a definition, `height(c, h)` as a hint, and
`shown(k, p)` for an axiom or a proved theorem. This file writes out what `MegalodonMeanings.module` says of them and
states it for terms, at any sorts and beside any hypotheses.

* `stands_of_equal`: `stands(c, t)` holds where `c == t` does.
* `height_stands`: `height(c, h)` always holds.
* `shown_of_theorem`: `shown(d, p)` holds where `theorem(p)` does.
* `theorem_of_checks` is the last inference of the kernel's page: what has been checked is a theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open CodedDerivations (found withRules)
open FamilyFormation (Reading two forall_nil forall_one written_eq writtenHyps_eq query conclusion_strict
  premise_strict equation)
open FamilyFormation.WrittenOut hiding J Terms

/-! ## Sorts, terms and judgments -/

theorem prop_arity : K "Prop" = some 0 := by decide +kernel
theorem height_arity : K "Height" = some 0 := by decide +kernel
theorem proof_arity : K "Proof" = some 0 := by decide +kernel

variable {U : Type}

/-- The formulas. -/
def prop : Ty K U := .con "Prop" [] prop_arity
/-- The heights of definitions. -/
def heights : Ty K U := .con "Height" [] height_arity
/-- The proofs. -/
def proofs : Ty K U := .con "Proof" [] proof_arity

/-- The operations of the page and of the framework. -/
abbrev Terms : Schemes K Constructor := FamilyFormation.WrittenOut.Terms kernel.constructors
/-- The judgments and claims of the page. -/
abbrev Judged : Schemes K Relation := ParametricSource.relationTable kernel.judgments
/-- The judgments and claims in the context `Γ`. -/
abbrev J (F : Frame (Constructor.signature Terms U)) (Γ : List (Ty K U)) :=
  FamilyFormation.WrittenOut.J kernel.judgments F Γ

abbrev A₁ : Parameter ["A"] := ⟨"A", by decide⟩

section
variable {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty K U)}

section
variable (τ : Parameter ["A"] → Ty K U) (υ : Parameter [] → Ty K U)

def standsAt (a b : T F Γ (τ A₁)) : J F Γ := ⟨⟨.inl (1 : Fin 15), τ⟩, .cons a (.cons b .nil)⟩
def heightAt (a : T F Γ (τ A₁)) (h : T F Γ heights) : J F Γ := ⟨⟨.inl (9 : Fin 15), τ⟩, .cons a (.cons h .nil)⟩
def theoremAt (p : T F Γ prop) : J F Γ := ⟨⟨.inl (0 : Fin 15), υ⟩, .cons p .nil⟩
def shownAt (d : T F Γ proofs) (p : T F Γ prop) : J F Γ := ⟨⟨.inl (12 : Fin 15), υ⟩, .cons d (.cons p .nil)⟩
def checksAt (d : T F Γ proofs) (p : T F Γ prop) : J F Γ := ⟨⟨.inl (14 : Fin 15), υ⟩, .cons d (.cons p .nil)⟩
end

/-- `stands(a, b)`: a definition gives `a` the value `b`. -/
abbrev stands {a : Ty K U} (c t : T F Γ a) : J F Γ := standsAt (sortsAt ["A"] [a] rfl) c t
/-- `height(a, h)`: how many definitions stand above one another below that of `a`. -/
abbrev height {a : Ty K U} (c : T F Γ a) (h : T F Γ heights) : J F Γ := heightAt (sortsAt ["A"] [a] rfl) c h
/-- `theorem(p)`. -/
abbrev «theorem» (p : T F Γ prop) : J F Γ := theoremAt noSorts p
/-- `shown(d, p)`: a hypothesis or a declaration `d` says `p`. -/
abbrev shown (d : T F Γ proofs) (p : T F Γ prop) : J F Γ := shownAt noSorts d p
/-- `checks(d, p)`: `d` is a proof of `p`. -/
abbrev checks (d : T F Γ proofs) (p : T F Γ prop) : J F Γ := checksAt noSorts d p

theorem stands_eq (τ : Parameter ["A"] → Ty K U) {a a' b b' : T F Γ (τ A₁)} (ha : a = a') (hb : b = b') :
    standsAt τ a b = stands a' b' := by
  subst ha hb
  obtain ⟨_, rfl⟩ := sorts_one τ
  kernel_rfl

theorem height_eq (τ : Parameter ["A"] → Ty K U) {a a' : T F Γ (τ A₁)} {h h' : T F Γ heights} (ha : a = a')
    (hh : h = h') : heightAt τ a h = height a' h' := by
  subst ha hh
  obtain ⟨_, rfl⟩ := sorts_one τ
  kernel_rfl

theorem theorem_eq (τ : Parameter [] → Ty K U) {p p' : T F Γ prop} (hp : p = p') :
    theoremAt τ p = «theorem» p' := by
  rw [sorts_none τ, hp]

theorem shown_eq (τ : Parameter [] → Ty K U) {d d' : T F Γ proofs} {p p' : T F Γ prop} (hd : d = d') (hp : p = p') :
    shownAt τ d p = shown d' p' := by
  rw [sorts_none τ, hd, hp]

theorem checks_eq (τ : Parameter [] → Ty K U) {d d' : T F Γ proofs} {p p' : T F Γ prop} (hd : d = d') (hp : p = p') :
    checksAt τ d p = checks d' p' := by
  rw [sorts_none τ, hd, hp]
end

/-! ## The definitions, and the last inference of the kernel -/

/-- `stands(a, b)` means `a == b`. -/
def defStands : Reading (withRules kernel meanings) :=
  let E := scope (names := ["A"]) [("a", .param A₁), ("b", .param A₁)]
  let a : T (unknowns E) [] (.param A₁) := .op (.inr (.mk (0 : Fin 2))) .nil
  let b : T (unknowns E) [] (.param A₁) := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk ["A"] E ([premise [] (equationRead a b)], stands a b)

/-- `height(a, h)` claims nothing. -/
def defHeight : Reading (withRules kernel meanings) :=
  let E := scope (names := ["A"]) [("a", .param A₁), ("h", heights)]
  let a : T (unknowns E) [] (.param A₁) := .op (.inr (.mk (0 : Fin 2))) .nil
  let h : T (unknowns E) [] heights := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk ["A"] E ([], height a h)

/-- `shown(d, p)` means `theorem(p)`. -/
def defShown : Reading (withRules kernel meanings) :=
  let E := scope (names := []) [("d", proofs), ("p", prop)]
  let d : T (unknowns E) [] proofs := .op (.inr (.mk (0 : Fin 2))) .nil
  let p : T (unknowns E) [] prop := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] («theorem» p)], shown d p)

/-- From `checks(d, p)` follows `theorem(p)`. -/
def meansChecks : Reading kernel :=
  let E := scope (names := []) [("d", proofs), ("p", prop)]
  let d : T (unknowns E) [] proofs := .op (.inr (.mk (0 : Fin 2))) .nil
  let p : T (unknowns E) [] prop := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] (checks d p)], «theorem» p)

theorem defStands_found : (found (withRules kernel meanings))[0]? = some defStands := by kernel_reflexivity
theorem defHeight_found : (found (withRules kernel meanings))[8]? = some defHeight := by kernel_reflexivity
theorem defShown_found : (found (withRules kernel meanings))[11]? = some defShown := by kernel_reflexivity
theorem meansChecks_found : (found kernel)[53]? = some meansChecks := by kernel_reflexivity

/-! ## At chosen terms -/

section
variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty K V)}
  {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop} (hs : Facts Judged B Ω)

/-- **`stands(c, t)` holds where `c == t` does.** -/
theorem stands_of_equal (holds : defStands.Holds B C D) {a : Ty K V} (c t : T B Ω a)
    (equal : D ⟨Ω, hs, equation (js := kernel.judgments) c t⟩) : D ⟨Ω, hs, stands c t⟩ := by
  let σ : Parameter ["A"] → Ty K V := sortsAt ["A"] [a] rfl
  refine (conclusion_strict σ _ hs _ ?_).mp (holds Ω σ (two (kernel! c) (kernel! t)) hs
    (forall_one.mpr ((premise_strict σ _ hs _ ?_).mpr equal)))
  · exact .trans (by kernel_rfl) (stands_eq (image σ ["A"] [.param A₁] rfl) (written_eq c) (written_eq t))
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (equated σ (.param A₁) (written_eq c) (written_eq t)))

/-- **`height(c, h)` always holds.** -/
theorem height_stands (holds : defHeight.Holds B C D) {a : Ty K V} (c : T B Ω a) (h : T B Ω heights) :
    D ⟨Ω, hs, height c h⟩ := by
  let σ : Parameter ["A"] → Ty K V := sortsAt ["A"] [a] rfl
  refine (conclusion_strict σ _ hs _ ?_).mp (holds Ω σ (two (kernel! c) (kernel! h)) hs (forall_nil.mpr trivial))
  exact .trans (by kernel_rfl) (height_eq (image σ ["A"] [.param A₁] rfl) (written_eq c) (written_eq h))

/-- **`shown(d, p)` holds where `theorem(p)` does.** -/
theorem shown_of_theorem (holds : defShown.Holds B C D) (d : T B Ω proofs) (p : T B Ω prop)
    (known : D ⟨Ω, hs, «theorem» p⟩) : D ⟨Ω, hs, shown d p⟩ := by
  let σ : Parameter [] → Ty K V := noSorts
  refine (conclusion_strict σ _ hs _ ?_).mp (holds Ω σ (two (kernel! d) (kernel! p)) hs
    (forall_one.mpr ((premise_strict σ _ hs _ ?_).mpr known)))
  · exact .trans (by kernel_rfl) (shown_eq (image σ [] [] rfl) (written_eq d) (written_eq p))
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (theorem_eq (image σ [] [] rfl) (written_eq p)))

/-- **What has been checked is a theorem.** -/
theorem theorem_of_checks (holds : meansChecks.Holds B C D) (d : T B Ω proofs) (p : T B Ω prop)
    (checked : D ⟨Ω, hs, checks d p⟩) : D ⟨Ω, hs, «theorem» p⟩ := by
  let σ : Parameter [] → Ty K V := noSorts
  refine (conclusion_strict σ _ hs _ ?_).mp (holds Ω σ (two (kernel! d) (kernel! p)) hs
    (forall_one.mpr ((premise_strict σ _ hs _ ?_).mpr checked)))
  · exact .trans (by kernel_rfl) (theorem_eq (image σ [] [] rfl) (written_eq p))
  · exact .trans (by kernel_rfl)
      (query (writtenHyps_eq hs) (checks_eq (image σ [] [] rfl) (written_eq d) (written_eq p)))
end

end Mettapedia.Logic.TierZero.Adequacy.MegalodonComputationSource
