module

public import Mettapedia.Logic.TierZero.Adequacy.SystemCheckers
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Examples

/-!
# Megalodon with every library

A library is an environment of the kernel: constants, definitions and known theorems. Its definitions and theorems are
closed statements (`Line`), and they are all that it adds to the core `HOL()` (`stored_eq`). So the checker that is
computed from the core needs nothing more for a library: a proof uses finitely many of the lines, as hypotheses. For a
known theorem it has a variable. A definition is an equation, and a proof for this checker does not show where it is
used. The checker that compares normal forms does not need the definitions as hypotheses (`LibrariesByNormalForms`).

`accepts_iff_checked`: the model of the kernel accepts a sequent over an environment that it admits exactly when this
checker accepts a proof of it from finitely many lines of the environment. The condition on the environment matters. A
definition that mentions itself is a line like the others, and it proves everything (`curry_derives`). That a definition
does not do so is checked when it is admitted, not when it is used.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding (bind)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL (ClosedTerm)
open JudgmentsWithProofs (ClosedJudgment Lines everywhere checkerFrame checked_lines_iff renamed_eq_moved)
open FamilyFormation (equation)
open GuardedPremises (Facts)

variable {d : Nat} {environment : Environment}

/-- **What an environment contributes to proofs**: the definition of a constant and a known theorem, both at simple
types for their type variables. -/
inductive Line (environment : Environment) (d : Nat) : ClosedJudgment Judged (frame environment d) → Prop
  | definition {a : Simple d} (c : Constant environment a) {b : Tm} {r : ClosedTerm (Constant environment) a} :
      c.head.body? environment = some b → Reads environment [] (c.types.map some) b r →
        Line environment d (equation (js := judgments) (constant c) (onPage constants r))
  | known {h : Name} {q : Tm} {σ : List (Simple d)} {s : ClosedTerm (Constant environment) .prop} :
      environment.lookupKnown? h = some (typeAlls σ.length q) → Reads environment σ [] q s →
        Line environment d («theorem» (onPage constants s))

/-- A theorem without free variables, in the context `Γ`. -/
theorem everywhere_theorem (Γ : List (Srt d)) (p : T (frame environment d) [] prop) :
    everywhere Γ («theorem» p) = «theorem» (inContext Γ p) :=
  (renamed_eq_moved _ _).trans (congrArg (fun σ => «theorem» (bind (S := Ops (frame environment d)) σ p))
    (funext fun _ => funext fun v => nomatch v))

/-- These lines are all that the environment adds to the page. -/
theorem stored_eq : Stored environment d = Lines (Line environment d) := by
  have same (Γ : List (Srt d)) {a : Simple d} (c : Constant environment a) (t : T (frame environment d) [] (sort a)) :
      everywhere Γ (equation (js := judgments) (constant c) t) =
        equation (js := judgments) (constant c) (inContext Γ t) :=
    (renamed_eq_moved _ _).trans (congrArg (fun σ => equation (js := judgments) (constant c)
      (bind (S := Ops (frame environment d)) σ t)) (funext fun _ => funext fun v => nomatch v))
  funext ps q
  refine propext ⟨?_, ?_⟩
  · rintro (⟨hs, c, body, reads⟩ | ⟨hs, found, reads⟩)
    · exact same _ c _ ▸ .line hs (.definition c body reads)
    · exact everywhere_theorem _ _ ▸ .line hs (.known found reads)
  · rintro ⟨hs, line⟩
    rcases line with ⟨c, body, reads⟩ | ⟨found, reads⟩
    · exact (same _ c _).symm ▸ .definition hs c body reads
    · exact (everywhere_theorem _ _).symm ▸ .known hs found reads

/-- **The checker of the core derives what the page derives with an environment**, from finitely many of its lines. -/
theorem pageDerives_iff_checked (C : GuardedPremises.Interpretation (frame environment d))
    (C' : GuardedPremises.Interpretation (checkerFrame signature no_proofs (frame environment d)))
    {Γ : List (Srt d)} {hs : Facts Judged (frame environment d) Γ} {j : J (frame environment d) Γ} :
    PageDerives environment C ⟨Γ, hs, j⟩ ↔
      ∃ used : List (ClosedJudgment Judged (frame environment d)), (∀ a ∈ used, Line environment d a) ∧
        JudgmentsWithProofs.Checked signature no_proofs C' ⟨Γ, hs ++ used.map (everywhere Γ), j⟩ := by
  rw [PageDerives, stored_eq]
  exact (checked_lines_iff core_fits no_proofs prop C C' (Line environment d)).symm

/-- **Megalodon, for every environment that the kernel admits**: the model of the kernel accepts a sequent exactly when
the checker computed from the core accepts a proof of it from finitely many lines of the environment. -/
theorem accepts_iff_checked (admitted : Admitted environment)
    (C : GuardedPremises.Interpretation (frame environment d))
    (C' : GuardedPremises.Interpretation (checkerFrame signature no_proofs (frame environment d)))
    {Γ : List (Simple d)} (hs : List (T (frame environment d) (Γ.map sort) prop))
    (p : T (frame environment d) (Γ.map sort) prop) (plain : ∀ q ∈ p :: hs, Plain q) :
    Accepts environment ⟨d, Γ.map reify, hs.map code⟩ (code p) ↔
      ∃ used : List (ClosedJudgment Judged (frame environment d)), (∀ a ∈ used, Line environment d a) ∧
        JudgmentsWithProofs.Checked signature no_proofs C'
          ⟨Γ.map sort, hs.map «theorem» ++ used.map (everywhere (Γ.map sort)), «theorem» p⟩ :=
  (agreement admitted C hs p plain).symm.trans (pageDerives_iff_checked C C')

/-! ## Examples -/

/-- The environment `inhabited` knows one theorem, that every type has an element. From this line, used at two types,
the checker accepts a proof of `forall p, (forall x : Set, forall f : Set -> Prop, p) -> p`. -/
theorem nonempty_both_checked (C : GuardedPremises.Interpretation (frame inhabited d))
    (C' : GuardedPremises.Interpretation (checkerFrame signature no_proofs (frame inhabited d))) :
    ∃ used : List (ClosedJudgment Judged (frame inhabited d)), (∀ a ∈ used, Line inhabited d a) ∧
      JudgmentsWithProofs.Checked signature no_proofs C' ⟨[], [] ++ used.map (everywhere []), «theorem» (All (a := prop)
        (Imp (All (a := sets) (All (a := fn sets prop) (.var (.succ (.succ .zero))))) (.var .zero)))⟩ :=
  (pageDerives_iff_checked C C').mp (nonempty_both C)

/-- Without the line it accepts no proof that `Set` has an element. -/
theorem nonempty_not_checked (C : GuardedPremises.Interpretation (frame {} d))
    (C' : GuardedPremises.Interpretation (checkerFrame signature no_proofs (frame {} d))) :
    ¬ JudgmentsWithProofs.Checked signature no_proofs C' ⟨[], [], «theorem» (nonempty sets)⟩ := fun checked =>
  (variable_matters C).2 ((pageDerives_iff_checked C C').mpr ⟨[], fun _ none => (List.not_mem_nil none).elim, checked⟩)

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
