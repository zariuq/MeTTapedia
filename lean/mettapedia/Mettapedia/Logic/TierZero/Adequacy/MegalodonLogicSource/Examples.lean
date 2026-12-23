module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Models
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Admission

/-!
# Examples for Megalodon's page

* A computation below a binder (`belowBinder_derived`) and a definition that is replaced there (`identity_derived`).
* A known theorem that is stated for all types, used at two types in one derivation (`nonempty_both`).
* Without constants, neither the page nor the kernel proves `forall p, p` (`falsum_not_derived`, `falsum_not_proved`).
* A type can be empty: a theorem that holds under a new variable need not hold without it, although it does not mention
  the variable (`variable_matters`). In HOL Light it does.
* A definition that mentions itself makes the page inconsistent (`curry_derives`). The kernel admits no environment with
  such a definition (`curry_not_admitted`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding (weaken)
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL (Ctx)
open GuardedPremises (Facts)
open FamilyFormation (below equation)

variable {d : Nat} {environment : Environment}

/-- The kernel's variable `i` is read as the variable with this index. -/
theorem Reads.db {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {a : Simple d} {i : Nat} (v : HOL.Var Γ a)
    (index : HOL.BetaEtaConfluence.varIdx v = i) : Reads environment σ [] (.db i) (.var v) := index ▸ .var v

/-! ## A computation below a binder -/

/-- `forall p, (fun q => q -> q) p`. -/
def belowBinder {Γ : List (Srt d)} : T (frame environment d) Γ prop :=
  All (a := prop) (Ap (a := prop) (Lam (Imp (.var .zero) (.var .zero))) (.var .zero))

theorem code_belowBinder : code (belowBinder : T (frame environment d) [] prop) =
    .all .prop (.app (.lam .prop (.imp (.db 0) (.db 0))) (.db 0)) := by kernel_rfl

/-- The page derives `forall p, (fun q => q -> q) p` from `forall p, p -> p`, by a computation below the quantifier. -/
theorem belowBinder_derived (C : GuardedPremises.Interpretation (frame environment d)) (Γ : List (Srt d)) :
    PageDerives environment C ⟨Γ, [], «theorem» belowBinder⟩ := by
  have page := pageTheory C
  refine page.closed.conversion [] (All (a := prop) (Imp (.var .zero) (.var .zero))) _ ?_ ?_
  · exact page.closed.termLam [] _ (page.closed.proofLam _ _ _ (page.closed.hypothesis (.head _)))
  · exact page.equality.symm (Same.all page.equality
      (fun hs => page.closed.beta hs (Imp (.var .zero) (.var .zero)) (.var .zero)) _)

/-! ## The empty environment -/

/-- An environment without constants and theorems is one that the kernel builds. -/
theorem empty_admitted : Admitted {} :=
  ⟨⟨.hoas, [], []⟩, 0, [], [], by simp, .nil _⟩

/-- A model in which `Set` is empty. -/
def withoutSets : Interpretation {} d := standard fun
  | .inr 0 => PEmpty
  | _ => PUnit

theorem withoutSets_interprets : Interprets {} (withoutSets (d := d)) := standard_interprets _

/-- **The page is consistent**: without constants it does not derive `forall p, p`. -/
theorem falsum_not_derived (C : GuardedPremises.Interpretation (frame {} d)) :
    ¬ PageDerives {} C ⟨[], [], «theorem» falsum⟩ := by
  intro derived
  have holds := (standard_interprets fun _ => PUnit).of_derives empty_admitted.checked (s := .all (.var .vz))
    (by simp [Pure]) derived
  exact holds (ULift.up False) trivial

/-- Nor does the checker accept a proof of it, with any bound. -/
theorem falsum_not_proved : ¬ HasProof {} (.all .prop (.db 0)) := by
  intro proved
  have holds := (standard_interprets (d := 0) fun _ => PUnit).of_proved empty_admitted.checked (s := .all (.var .vz))
    (.all .prop (.db .vz rfl)) proved
  exact holds (ULift.up False) trivial

/-! ## Types can be empty -/

/-- `forall p, (forall x : A, p) -> p`. It says that the type `A` has an element. -/
def nonempty (a : Srt d) {Γ : List (Srt d)} : T (frame environment d) Γ prop :=
  All (a := prop) (Imp (All (a := a) (.var (.succ .zero))) (.var .zero))

theorem nonempty_below (C : GuardedPremises.Interpretation (frame environment d)) (a : Srt d) :
    PageDerives environment C ⟨[a], [], «theorem» (nonempty a)⟩ := by
  have page := pageTheory C
  refine page.closed.termLam [] _ (page.closed.proofLam _ _ _ ?_)
  exact page.closed.termApp _ (a := a) (.var (.succ .zero)) (.var (.succ .zero)) (page.closed.hypothesis (.head _))

/-- **A variable that a theorem does not mention cannot be dropped.** With a variable of type `Set` the page derives
that `Set` has an element; without the variable it does not. -/
theorem variable_matters (C : GuardedPremises.Interpretation (frame {} d)) :
    PageDerives {} C ⟨[sets], [], «theorem» (nonempty sets)⟩ ∧
      ¬ PageDerives {} C ⟨[], [], «theorem» (nonempty sets)⟩ := by
  refine ⟨nonempty_below C sets, fun derived => ?_⟩
  have holds := withoutSets_interprets.of_derives empty_admitted.checked
    (s := .all (.imp (.all (σ := .base (.inr 0)) (.var (.vs .vz))) (.var .vz))) (by simp [Pure]) derived
  exact holds (ULift.up False) trivial fun x => nomatch x

/-! ## A known theorem at two types -/

/-- The environment in which one proposition is known: every type has an element. -/
def inhabited : Environment :=
  { known := [⟨"inhabited", .typeAll (.all .prop (.imp (.all (.var 0) (.db 1)) (.db 0)))⟩] }

theorem inhabited_admitted : Admitted inhabited :=
  ⟨⟨.hoas, [], inhabited.known⟩, 0, [], [.known "inhabited" _], by simp,
    .cons (.known rfl (by decide) (.head _)) (.nil _)⟩

theorem nonempty_known (C : GuardedPremises.Interpretation (frame inhabited d)) (a : Simple d) {Γ : List (Srt d)}
    (hs : Facts Judged (frame inhabited d) Γ) :
    PageDerives inhabited C ⟨Γ, hs, «theorem» (nonempty (sort a))⟩ :=
  (pageTheory C).stored _ _ (.known hs (h := "inhabited") (σ := [a])
    (q := .all .prop (.imp (.all (.var 0) (.db 1)) (.db 0)))
    (s := .all (.imp (.all (σ := a) (.var (.vs .vz))) (.var .vz))) rfl
    (.all .prop (.imp (.all (.var rfl) (.db (.vs .vz) rfl)) (.db .vz rfl)))) (by simp)

/-- There a variable that the theorem does not mention can be dropped. -/
theorem drop (C : GuardedPremises.Interpretation (frame inhabited d)) (a : Simple d) {Γ : List (Srt d)}
    {hs : Facts Judged (frame inhabited d) Γ} {q : T (frame inhabited d) Γ prop}
    (h : PageDerives inhabited C
      ⟨sort a :: Γ, below (sort a) hs, «theorem» (weaken (S := Ops (frame inhabited d)) q)⟩) :
    PageDerives inhabited C ⟨Γ, hs, «theorem» q⟩ := by
  have page := pageTheory C
  exact page.closed.proofApp _ (All (weaken (S := Ops (frame inhabited d)) q)) _
    (page.closed.termApp _ (a := prop) _ q (nonempty_known C a hs)) (page.closed.termLam _ _ h)

/-- **One known theorem at two types**: the page derives `forall p, (forall x : Set, forall f : Set -> Prop, p) -> p`,
with an element of `Set` and one of `Set -> Prop`. -/
theorem nonempty_both (C : GuardedPremises.Interpretation (frame inhabited d)) :
    PageDerives inhabited C ⟨[], [], «theorem» (All (a := prop)
      (Imp (All (a := sets) (All (a := fn sets prop) (.var (.succ (.succ .zero))))) (.var .zero)))⟩ := by
  have page := pageTheory C
  refine page.closed.termLam _ _ (page.closed.proofLam _ _ _ ?_)
  refine drop C (.base (.inr 0)) (drop C (.arr (.base (.inr 0)) .prop) ?_)
  have all : PageDerives inhabited C ⟨[fn sets prop, sets, prop],
      [«theorem» (All (a := sets) (All (a := fn sets prop) (.var (.succ (.succ (.succ (.succ .zero)))))))],
      «theorem» (All (a := sets) (All (a := fn sets prop) (.var (.succ (.succ (.succ (.succ .zero)))))))⟩ :=
    page.closed.hypothesis (.head _)
  exact page.closed.termApp _ (.var (.succ (.succ (.succ .zero)))) (.var .zero)
    (page.closed.termApp _ (All (a := fn sets prop) (.var (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ .zero))
      all)

/-! ## Definitions -/

/-- The environment with one definition: the identity function of every type. -/
def identity : Environment :=
  { terms := [⟨"id", .all (.arr (.var 0) (.var 0)), some (.typeLam (.lam (.var 0) (.db 0)))⟩] }

theorem identity_admitted : Admitted identity :=
  ⟨⟨.hoas, [], []⟩, 0, [], [.definition "id" _ _], by simp,
    .cons (.definition rfl (by decide) (by decide) (by decide)) (.nil _)⟩

/-- The identity function of a type. -/
def idAt (a : Simple d) : Constant identity (.arr a a) :=
  ⟨.named "id", _, rfl, [a], .all (.arr (S := []) (.var rfl) (.var rfl))⟩

/-- **A definition is replaced below a binder**: the page derives `forall p, id p -> p`. -/
theorem identity_derived (C : GuardedPremises.Interpretation (frame identity d)) :
    PageDerives identity C ⟨[], [], «theorem»
      (All (a := prop) (Imp (Ap (a := prop) (constant (idAt .prop)) (.var .zero)) (.var .zero)))⟩ := by
  have page := pageTheory C
  refine page.closed.conversion [] (All (a := prop) (Imp (.var .zero) (.var .zero))) _ ?_ ?_
  · exact page.closed.termLam [] _ (page.closed.proofLam _ _ _ (page.closed.hypothesis (.head _)))
  · refine page.equality.symm (Same.all page.equality (.imp page.equality ?_ (.refl page.equality _)) _)
    refine .trans page.equality (.ap page.equality (fun hs => ?_) (.refl page.equality _)) fun hs =>
      page.closed.beta hs (.var .zero) (.var .zero)
    exact page.stored _ _ (.definition hs (idAt .prop) (r := .lam (.var .vz)) rfl
      (.typeLam (.lam (S := []) (.var rfl) (.db .vz rfl)))) (by simp)

/-- An environment that no kernel builds: the definition of `c` is `c -> forall p, p`. -/
def curry : Environment := { terms := [⟨"c", .prop, some (.imp (.named "c") (.all .prop (.db 0)))⟩] }

def curried : Constant (d := d) curry .prop := ⟨.named "c", _, rfl, [], .prop⟩

/-- With such a definition the page derives `forall p, p`. -/
theorem curry_derives (C : GuardedPremises.Interpretation (frame curry d)) :
    PageDerives curry C ⟨[], [], «theorem» falsum⟩ := by
  have page := pageTheory C
  have same : ∀ {Γ : List (Srt d)} (hs : Facts Judged (frame curry d) Γ), PageDerives curry C
      ⟨Γ, hs, equation (js := judgments) (constant curried) (Imp (constant curried) falsum)⟩ := fun hs =>
    page.stored _ _ (.definition hs curried (r := .imp (.const curried) (.all (.var .vz))) rfl
      (.imp (.named curried rfl) (.all .prop (.db .vz rfl)))) (by simp)
  have refuted : PageDerives curry C ⟨[], [], «theorem» (Imp (constant curried) falsum)⟩ :=
    page.closed.proofLam _ _ _ (page.closed.proofApp _ (constant curried) _
      (page.closed.conversion _ _ _ (page.closed.hypothesis (.head _)) (same _)) (page.closed.hypothesis (.head _)))
  exact page.closed.proofApp _ _ _ refuted (page.closed.conversion _ _ _ refuted (page.equality.symm (same _)))

/-- The condition on environments excludes it. -/
theorem curry_not_admitted : ¬ Admitted curry := by
  intro admitted
  obtain ⟨t, found⟩ := admitted.checked.unfolds (.named "c")
  have body : curry.lookupTerm? "c" = some ⟨"c", .prop, some (.imp (.named "c") (.all .prop (.db 0)))⟩ := rfl
  have never : ∀ fuel, deltaNormalize curry fuel (.named "c") = none := by
    intro fuel
    induction fuel with
    | zero => simp [deltaNormalize, body]
    | succ n ih => cases n <;> simp [deltaNormalize, body, ih]
  rw [never] at found
  cases found

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
