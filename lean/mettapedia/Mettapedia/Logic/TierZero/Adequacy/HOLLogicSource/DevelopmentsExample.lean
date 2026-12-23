module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Developments

/-!
# A library with one definition

In HOL Light a user defines the constant `I` by `\x:A. x`. The kernel returns the theorem `I = \x:A. x`. Here this
theorem is the library.

* **With it HOL Light proves `I x = x`**, at every type (`applied`), because the checker of the page accepts a proof of
  `I x = x` from the line `I = λx. x` (`applied_checked`).
* **With it HOL Light does not prove `F`** (`falsity_not_proved`), so the checker accepts no proof of `F` from lines of
  this library (`falsity_not_checked`). The page's constant `I` can stand for `λx. x`, where the line says
  `(λx. x) = (λx. x)`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.OpenTheory.CanonicalTerm (equalityDB)
open Mettapedia.Languages.HOLLight.ModelInterpretation (selectionConstant)
open JudgmentsWithProofs (ClosedJudgment everywhere checkerFrame CheckedByInferences checkedByInferences_iff)

namespace Identity

/-! ## The definition in HOL Light -/

/-- `\x:A. x`, the text that the user gives. -/
def source : SourceTerm := .abs (.global "x") (.var (.global "A")) (.var (.global "x") (.var (.global "A")))

/-- The constant `I`. -/
def constant : Const := .mk (.global "I") (.defined source)

/-- `I = \x. x`, where `x` has the type `ty`. -/
def equation (ty : Kind) : DBTerm :=
  equalityDB (.function ty ty) (.const constant (.function ty ty)) (.abs ty (.bound 0))

theorem equation_typed (ty : Kind) : (equation ty).inferType [] = some .bool := by
  simp [equation, equalityDB, Ty.equality, DBTerm.inferType]

/-- `I = \x:A. x`. -/
def definition : CanonicalTerm := ⟨equation (.var (.global "A")), .bool, equation_typed _⟩

/-- **HOL Light accepts the definition** and returns this theorem without hypotheses. -/
theorem accepted : ∃ result, checkConstantDefinition (.global "I") source = some result ∧ result.constant = constant ∧
    result.definitionTheorem.sequent = ⟨∅, definition⟩ := by
  let a : Kind := .var (.global "A")
  let canonical : CanonicalTerm := ⟨.abs a (.bound 0), .function a a, by kernel_rfl⟩
  have checked : source.check = some canonical := (SourceTerm.check_eq_some_iff _ _).mpr (by kernel_rfl)
  have closed : canonical.term.hasNoFreeVariables = true := by kernel_rfl
  have types : canonical.term.typeVariables ⊆ canonical.ty.typeVariables := of_decide_eq_true (by kernel_rfl)
  refine ⟨makeConstantDefinition (.global "I") source canonical, ?_, rfl,
    congrArg (Sequent.mk ∅) (CanonicalTerm.ext_term rfl)⟩
  rw [checkConstantDefinition, checked]
  simp only [closed, types, ite_true]

theorem closed : ClosedPropositions (· = definition) := by
  rintro _ rfl
  exact ⟨rfl, .app (.app .const .const) (.abs .bound)⟩

/-- Its type instances are the equations at the types. -/
theorem instances {t : CanonicalTerm} : TypeInstance (closures (· = definition)) t ↔ ∃ ty, t.term = equation ty := by
  rw [closed.closures_eq]
  constructor
  · rintro ⟨_, rfl, types, rfl⟩
    refine ⟨types.apply (.var (.global "A")), (types_equality types _ _ _).trans ?_⟩
    simp [equation]
  · rintro ⟨ty, same⟩
    refine ⟨definition, rfl, ⟨[(.global "A", ty)]⟩, CanonicalTerm.ext_term (same.trans ?_)⟩
    refine ((types_equality _ _ _ _).trans ?_).symm
    simp [equation, apply_first, -TypeSubst.apply_var]

theorem boolean : ∀ t : CanonicalTerm, t = definition → t.IsBool := fun t known => (closed t known).1

theorem free : ∀ s, (Standard ⊔ library (· = definition)) s → s.hyp = ∅ := fun _ start => start.elim (·.cases.1) (·.1)

/-! ## The line on the page -/

/-- `I` is none of the constants that HOL Light has. -/
theorem constant_new (c : Names.Known standard) : Names.constant c ≠ constant := by
  rcases c with c | _
  · cases c <;> simp [Names.constant, Defined.constant, Defined.name, constant, Name.global]
  · simp [Names.constant, selectionConstant, constant, Name.global]

theorem constant_not_equality : constant ≠ .equality := by simp [constant, Const.equality, Name.global]

section
variable {a : Srt standard} (sort : PlainSort a)

/-- `I` at a sort of the page. -/
noncomputable def named : (allConstants (E := standard)).frame.Names :=
  ⟨(constant, fn a a), .fn sort sort, fun _ same => constant_not_equality (congrArg Prod.fst same)⟩

noncomputable def I {Γ : List (Srt standard)} : T (allConstants (E := standard)).frame Γ (fn a a) :=
  allConstants.constant (named sort)

/-- `I = λx. x`. -/
noncomputable def line : T (allConstants (E := standard)).frame [] bool := Page.Eq (I sort) (Abs (.var .zero))

theorem plain_I {Γ : List (Srt standard)} : Plain allConstants (I sort (Γ := Γ)) :=
  fun c same => constant_new c same.1.symm

/-- It is a line of the library. -/
theorem line_known : Line Standard (· = definition) («theorem» (line sort)) := by
  refine .line (t := closedTerm allConstants (line sort))
    (plain_eq _ (.fn sort sort) (plain_I sort) (plain_abs _ sort sort (plain_var _ _))) (instances.mpr ⟨kind a, ?_⟩)
      (KernelProvable.refl (closedTerm allConstants (line sort)).checked)
  kernel_rfl

/-- `I x = x`, for the variable `x` of the context. -/
noncomputable def applying : T (allConstants (E := standard)).frame [a] bool :=
  Page.Eq (Comb (I sort) (.var .zero)) (.var .zero)

theorem plain_applying : Plain allConstants (applying sort) :=
  plain_eq _ sort (plain_comb _ sort sort (plain_I sort) (plain_var _ _)) (plain_var _ _)

theorem applying_term (names : Naming [a]) : (names.term allConstants (applying sort)).term =
    equalityDB (kind a) (.app (.const constant (.function (kind a) (kind a))) (.free ⟨names.name a .zero, kind a⟩))
      (.free ⟨names.name a .zero, kind a⟩) := by kernel_rfl

/-! ## What the library proves -/

variable [DecidableEq AtomicTy]

/-- The page derives it from the line: `I x = (λx. x) x = x`. -/
theorem applied_derived (C : GuardedPremises.Interpretation (allConstants (E := standard)).frame) :
    FamilyFormation.Derives (signature standard) allConstants.frame C
      ⟨[a], [everywhere [a] («theorem» (line sort))], «theorem» (applying sort)⟩ := by
  obtain ⟨closed, unfolds, _⟩ := page_parts C
  -- `s = t` on the page is the equality judgment
  have equality {Ω hs} {b : Srt standard} (s t : T (allConstants (E := standard)).frame Ω b) :
      FamilyFormation.Derives (signature standard) allConstants.frame C ⟨Ω, hs, «theorem» (Page.Eq s t)⟩ ↔
        FamilyFormation.Derives (signature standard) allConstants.frame C ⟨Ω, hs, equal s t⟩ :=
    ⟨fun h => closed.destEq hs s t (closed.eqMp hs _ _ (unfolds.eq hs s t) h),
      fun h => closed.eqMp hs _ _ (closed.symm (unfolds.eq hs s t)) (closed.mkEq hs s t h)⟩
  refine (equality _ _).mpr (closed.trans _ _ (Comb (Abs (.var .zero)) (.var .zero)) _
    (closed.mkComb _ _ _ _ _ ?_ (closed.refl _ _)) (closed.beta _ (.var .zero) (.var .zero)))
  exact (equality (I sort) (Abs (.var .zero))).mp (closed.hypothesis (List.mem_singleton.mpr (by kernel_rfl)))

/-- **The checker of the page accepts a proof of `I x = x` from the line `I = λx. x`.** -/
theorem applied_checked (C : GuardedPremises.Interpretation (allConstants (E := standard)).frame)
    (C' : GuardedPremises.Interpretation
      (checkerFrame (signature standard) no_proofs (allConstants (E := standard)).frame)) :
    CheckedByInferences (signature standard) no_proofs C'
      ⟨[a], [everywhere [a] («theorem» (line sort))], «theorem» (applying sort)⟩ :=
  (checkedByInferences_iff standard_fits no_proofs bool C C' _).mpr (applied_derived sort C)

end

variable [DecidableEq AtomicTy]

/-- **So HOL Light proves `I x = x` with this library**, for a variable `x` of any type. -/
theorem applied (x : Name) (ty : Kind) {concl : CanonicalTerm} (written : concl.term =
    equalityDB ty (.app (.const constant (.function ty ty)) (.free ⟨x, ty⟩)) (.free ⟨x, ty⟩)) :
    Proves (Standard ⊔ library (· = definition)) ∅ concl := by
  classical
  have sort : PlainSort (srt (E := standard) atom ty) := plain_srt ty
  let names : Naming [srt (E := standard) atom ty] := {
    name := fun _ _ => x
    plain := fun _ y => match y with | .zero => sort
    distinct := fun _ y z _ => match y, z with | .zero, .zero => rfl }
  let C : GuardedPremises.Interpretation (allConstants (E := standard)).frame :=
    ⟨PremiseValues.canonical _, fun _ => none⟩
  let C' : GuardedPremises.Interpretation (checkerFrame (signature standard) no_proofs allConstants.frame) :=
    ⟨PremiseValues.canonical _, fun _ => none⟩
  have h := (proves_library_iff_checked C C' boolean names [] (applying sort)
    (List.forall_mem_cons.mpr ⟨plain_applying sort, fun _ mem => absurd mem List.not_mem_nil⟩)).mpr
      ⟨[«theorem» (line sort)], fun a mem => List.mem_singleton.mp mem ▸ line_known sort, applied_checked sort C C'⟩
  obtain rfl : names.term allConstants (applying sort) = concl :=
    CanonicalTerm.ext_term (by rw [applying_term, kind_srt, written])
  exact h

/-! ## What it does not prove -/

section
variable {B : Frame (Constructor.signature (Terms standard) AtomicTy)} {Γ : List (Srt standard)}

open Classical in
/-- A valuation at which `I` is `λx. x`. -/
noncomputable def reading (ν : Valuation B Γ) : Valuation B Γ :=
  { ν with
    const := fun c s =>
      if h : c = constant ∧ ∃ a, s = fn a a then ⟨fn h.2.choose h.2.choose, Abs (.var .zero)⟩ else ν.const c s
    equality := fun a => (dite_eq_right fun h => constant_not_equality h.1.symm).trans (ν.equality a)
    known := fun c => (dite_eq_right fun h => constant_new c h.1).trans (ν.known c) }

omit [DecidableEq AtomicTy] in
theorem reading_constant (ν : Valuation B Γ) (a : Srt standard) :
    (reading ν).const constant (fn a a) = ⟨fn a a, Abs (.var .zero)⟩ := by
  classical
  have h : constant = constant ∧ ∃ b, fn a a = fn b b := ⟨rfl, a, rfl⟩
  refine (dite_eq_left h).trans ?_
  have same := (fn_injective h.2.choose_spec).1
  rw [← same]
end

/-- **HOL Light does not prove `F` with this library.** -/
theorem falsity_not_proved {concl : CanonicalTerm} (written : concl.term = falsityDB) :
    ¬ Proves (Standard ⊔ library (· = definition)) ∅ concl := by
  classical
  rw [proves_iff free, written]
  intro proved
  let C : GuardedPremises.Interpretation (allConstants (E := standard)).frame :=
    ⟨PremiseValues.canonical _, fun _ => none⟩
  refine falsity_not_derived C [] (standard_matches.holds_with_library boolean own_atom
    (reading (valuation allConstants noVariables)) (fun t isInstance => ?_) Stands.falsity proved)
  obtain ⟨ty, same⟩ := instances.mp isInstance
  rw [same]
  have closed := (page_parts C).1
  exact ⟨_, .equation inferences_read (srt_function _ ty ty)
    (.const inferences_read (srt_function _ ty ty) (reading_constant _ _)) (.abs inferences_read rfl .newest),
      fun hs => closed.mkEq hs _ _ (closed.refl hs _)⟩

/-- **So the checker accepts no proof of `F` from lines of this library.** -/
theorem falsity_not_checked (C : GuardedPremises.Interpretation (allConstants (E := standard)).frame)
    (C' : GuardedPremises.Interpretation
      (checkerFrame (signature standard) no_proofs (allConstants (E := standard)).frame))
    {used : List (ClosedJudgment (Judged standard) allConstants.frame)}
    (lines : ∀ a ∈ used, Line Standard (· = definition) a) :
    ¬ CheckedByInferences (signature standard) no_proofs C' ⟨[], used.map (everywhere []), «theorem» Page.F⟩ :=
  fun accepted => falsity_not_proved (concl := closedTerm allConstants Page.F) (by kernel_rfl)
    ((proves_library_iff_checked C C' boolean noVariables [] Page.F
      (List.forall_mem_cons.mpr ⟨plain_falsity _, fun _ mem => absurd mem List.not_mem_nil⟩)).mpr
        ⟨used, lines, accepted⟩)

end Identity

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
