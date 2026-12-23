module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.LibraryDefinitions
public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.ConstantsAsTerms

/-!
# HOL Light's check for definitions

HOL Light accepts `c = t` as a definition if `t` is a closed term and every type variable of `t` occurs in the type of
`c` (`checkConstantDefinition`). This file proves that the check is enough.

* `definition_adds_nothing`: let HOL Light accept the definition, let `c` be none of its own constants, and let the
  library not mention `c`. Then with the definition HOL Light proves no further sequent without `c`.
* `definition_checked_iff`: nor does the checker that is computed from its page.

The reason is the hypothesis of the general theorem on libraries (`derivesOf_library_iff`). When the names of `c` on
the page are read as instances of `t`, every line of the library with the definition becomes derivable from the
library without it (`Matches.line_unfolded`). The condition on type variables says that such a reading exists:
otherwise one name would have to be read as several terms, and everything could be proved.

Two conditions are not part of the check, and are assumed here: that `c` is new, for HOL Light and for the library. That
`t` does not mention `c` follows from the check, because a constant carries the text of its definition.

What HOL Light proves with a definition about sequents that mention `c` is not described here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding hiding instantiate
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment instantiate)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.OpenTheory.CanonicalTerm (equalityDB)
open GuardedPremises (Query)
open FamilyFormation (reconstructed DerivesWith)
open JudgmentsWithProofs (ClosedJudgment Lines FromLines)

variable {E : Extension}

/-! ## What HOL Light's check makes sure of -/

/-- `definition` is the theorem `c = body`, as HOL Light returns it for a definition, and `c` is new: it is none of the
constants for which the theory has operations. -/
structure Defines (E : Extension) [Names E] (c : Const) (body definition : CanonicalTerm) : Prop where
  equation : definition.term = equalityDB body.ty (.const c body.ty) body.term
  closed : body.term.HasNoFreeVariables
  bounded : body.term.typeVariables ⊆ body.ty.typeVariables
  omits : body.term.OmitsConstant c
  apart : c ≠ .equality
  new : ∀ k : Names.Known E, Names.constant k ≠ c

theorem Defines.isBool [Names E] {c : Const} {body definition : CanonicalTerm} (defines : Defines E c body definition) :
    definition.IsBool :=
  DBTerm.inferType_unique definition.checked
    (defines.equation ▸ DBTerm.inferType_equalityDB (by simp [DBTerm.inferType]) body.checked)

theorem Defines.definition_closed [Names E] {c : Const} {body definition : CanonicalTerm}
    (defines : Defines E c body definition) : definition.term.HasNoFreeVariables :=
  defines.equation ▸ .app (.app .const .const) defines.closed

/-- **HOL Light's check for a definition.** -/
theorem defines_of_accepted [Names E] {name : Name} {source : SourceTerm} {result : ConstantDefinitionResult}
    (accepted : checkConstantDefinition name source = some result)
    (new : ∀ k : Names.Known E, Names.constant k ≠ result.constant) :
    ∃ body, source.check = some body ∧ Defines E result.constant body result.definitionTheorem.sequent.concl := by
  obtain ⟨body, equality, checked, closed, bounded, named, construction, parts⟩ :=
    checkConstantDefinition_result accepted
  refine ⟨body, checked, ?_, closed, bounded, ?_, ?_, new⟩
  · rw [parts.2.2]
    exact construction.2
  · rw [← (SourceTerm.check_eq_some_iff _ _).mp checked, named]
    exact toDB_omits source [] le_rfl
  · rw [named]
    simp [Const.equality]

/-! ## The library with the definition -/

section Library
variable [Names E] [DecidableEq AtomicTy] {further : List (FamilyFormation.Reading (signature E))}
  {policy : AxiomPolicy}

/-- What stands for a kernel term stands for it when the names of the frame are read. -/
theorem Stands.read (fit : JudgmentsWithProofs.fits (signature E) = true) (nameless : Nameless E)
    {F G : Frame (Constructor.signature (Terms E) AtomicTy)} {C : GuardedPremises.Interpretation F}
    (C' : GuardedPremises.Interpretation G) (a : Assignment F.arity G.arity) {α : AtomicTy → Srt E} {Γ : List (Srt E)}
    {ν : Valuation F Γ} {t : DBTerm} {s : Srt E} {u : T F Γ s} (h : Stands C α ν t u) :
    Stands C' α (ν.read a nameless) t (instantiate a u) := by
  obtain ⟨fits, v, image, equal⟩ := h
  refine ⟨fun y mem => ?_, instantiate a v, ?_, fun hs => ?_⟩
  · have fitting := fits y mem
    cases y <;> exact fitting
  · rw [term_read, image]
    rfl
  · exact JudgmentsWithProofs.derives_read fit C C' a (equal []) fun _ none => (List.not_mem_nil none).elim

/-- Propositions that HOL Light proves equal stand for the same page terms. -/
theorem Matches.stands_same (same : Matches E further policy) {B : Frame (Constructor.signature (Terms E) AtomicTy)}
    {C : GuardedPremises.Interpretation B} {α : AtomicTy → Srt E} (own : Own α) {Γ : List (Srt E)} {ν : Valuation B Γ}
    {t u : CanonicalTerm} (boolean : t.IsBool) (equal : SameProposition policy t u)
    (fits : ∀ y ∈ atoms t.term, ν.Fits α y) {p : T B Γ bool} (stands : Stands C α ν u.term p) :
    Stands C α ν t.term p := by
  obtain ⟨fits', v, image', equal'⟩ := stands
  have sort := term_sort (ν := ν) α boolean.typed fits fun _ _ look => by simp at look
  generalize image : term α ν t.term = value at sort
  obtain ⟨s, w⟩ := value
  obtain rfl : s = bool := sort.trans (srt_bool α)
  obtain ⟨out, derived, sequent⟩ :=
    (kernelProvable_iff_derives_sequent ⟨equalityDB .bool t.term u.term, .bool, equal.inferType⟩).mp equal
  refine ⟨fits, w, image, fun hs => ?_⟩
  have found := image_of_proved α same.reads (same.axioms C) derived own ν (fun x named => by
    rw [Named, sequent] at named
    rcases named with inside | ⟨_, mem, _⟩
    · rcases List.mem_append.mp inside with inside | inside
      · rcases List.mem_append.mp inside with inside | inside
        · obtain rfl := List.mem_singleton.mp (show x ∈ [.inl (Const.equality, Ty.equality .bool)] from inside)
          change (ν.const Const.equality (srt α (Ty.equality .bool))).1 = srt α (Ty.equality .bool)
          rw [srt_equality, ν.equality]
        · exact fits x inside
      · exact fits' x inside
    · exact absurd mem (Finset.notMem_empty _)) hs fun h mem => by
      rw [sequent] at mem
      exact absurd mem (Finset.notMem_empty _)
  rw [sequent] at found
  have closed := derives_closed (B := B) (C := C) same.reads
  exact closed.trans hs _ _ _ (equation α same.reads (srt_bool α) image image' found) (equal' hs)

variable {c : Const} {body definition : CanonicalTerm} {Θ : CanonicalTerm → Prop}
  (C : GuardedPremises.Interpretation (allConstants (E := E)).frame)

/-- **Every closed proposition of HOL Light without `c` stands for a page term**, where `c` is its body. -/
theorem Matches.exists_standing (same : Matches E further policy) (nameless : Nameless E) {t : CanonicalTerm}
    (boolean : t.IsBool) (closed : t.term.HasNoFreeVariables) (omits : t.term.OmitsConstant c) :
    ∃ q : T (allConstants (E := E)).frame [] bool, Plain allConstants q ∧
      SameProposition policy t (closedTerm allConstants q) ∧ Stands C atom (atBody c body nameless) t.term q := by
  obtain ⟨q, plain, equal⟩ := same.exists_written boolean closed
  have stands := (plain.faithful same q).stands (C := C) (names := noVariables)
  obtain ⟨fits, v, image, derived⟩ :=
    same.stands_same own_atom boolean equal (valuation_fits noVariables closed) stands
  exact ⟨q, plain, equal, fun y mem => (atBody_fits nameless).mpr (fits y mem), v,
    (term_atBody nameless boolean.typed closed omits).trans image, derived⟩

/-- The library `Θ` with the theorem `definition`. -/
abbrev withDefinition (Θ : CanonicalTerm → Prop) (definition : CanonicalTerm) : CanonicalTerm → Prop :=
  fun t => Θ t ∨ t = definition

omit [DecidableEq AtomicTy] in
theorem Defines.boolean (defines : Defines E c body definition) (boolean : ∀ t, Θ t → t.IsBool) :
    ∀ t, withDefinition Θ definition t → t.IsBool := fun t known => known.elim (boolean t) (· ▸ defines.isBool)

/-- The theorems of the larger library hold where `c` is its body, if the lines of `Θ` are given. -/
theorem Matches.instance_holds (same : Matches E further policy) (nameless : Nameless E)
    (defines : Defines E c body definition) (boolean : ∀ t, Θ t → t.IsBool)
    (omits : ∀ t, Θ t → t.term.OmitsConstant c) (fit : JudgmentsWithProofs.fits (signature E) = true)
    {t : CanonicalTerm} (isInstance : TypeInstance (closures (withDefinition Θ definition)) t) :
    ∃ q : T (allConstants (E := E)).frame [] bool, Stands C atom (atBody c body nameless) t.term q ∧
      ∀ hs, DerivesWith (reconstructed (signature E)) allConstants.frame C (Lines (Line policy Θ))
        ⟨[], hs, «theorem» q⟩ := by
  obtain ⟨u, ⟨v, old | rfl, closure⟩, types, rfl⟩ := isInstance
  · have known : TypeInstance (closures Θ) ((TypeCorrectTermSubstitution.ofTypes types).apply u) :=
      ⟨u, ⟨v, old, closure⟩, types, rfl⟩
    have closedΘ := closures_closed boolean
    have omitted : ((TypeCorrectTermSubstitution.ofTypes types).apply u).term.OmitsConstant c :=
      DBTerm.OmitsConstant.typeInstance (closure ▸ omits_closure defines.apart (omits v old)) types
    obtain ⟨q, plain, equal, stands⟩ := same.exists_standing C (body := body) nameless
      (DBTerm.inferType_unique (CanonicalTerm.checked _)
        (known.provable (policy := policy) fun t known => (closedΘ t known).1).inferType) (known.closed closedΘ) omitted
    exact ⟨q, stands, fun hs => JudgmentsWithProofs.derivesOf_weaken fit C (hs := [])
      (JudgmentsWithProofs.derivesOf_line fit C (.line plain known equal)) fun _ none => (List.not_mem_nil none).elim⟩
  · let there := (TypeCorrectTermSubstitution.ofTypes types).apply body
    have written : ((TypeCorrectTermSubstitution.ofTypes types).apply u).term =
        equalityDB (types.apply body.ty) (.const c (types.apply body.ty)) there.term := by
      change atTypes types u.term = _
      rw [closure, defines.definition_closed.closure_eq, defines.equation, types_equality, atTypes,
        TermSubst.applyDB_const]
      rfl
    have fits := valuation_fits (E := E) noVariables (defines.closed.applied ⟨types, []⟩)
    have sort := term_sort (ν := valuation (allConstants (E := E)) noVariables) atom there.checked fits
      fun _ _ look => by simp at look
    generalize image : term atom (valuation (allConstants (E := E)) noVariables) there.term = value at sort
    obtain ⟨s, w⟩ := value
    obtain rfl : s = srt atom (types.apply body.ty) := sort
    have constant :=
      (atBody_constant nameless defines.new defines.apart defines.closed defines.bounded types).trans image
    have same_body := (term_atBody (body := body) nameless there.checked (defines.closed.applied _)
      (defines.omits.typeInstance types)).trans image
    have closed := derivesWith_core same.reads allConstants.frame C (Lines (Line policy Θ))
    exact ⟨_, written ▸ .equation same.reads rfl (.const same.reads rfl constant)
      (.exactly same.reads (fun y mem => (atBody_fits nameless).mpr (fits y mem)) same_body),
        fun hs => closed.mkEq hs _ _ (closed.refl hs w)⟩

omit [DecidableEq AtomicTy] in
theorem Line.mono {Θ Θ' : CanonicalTerm → Prop} (part : ∀ t, Θ t → Θ' t)
    {j : ClosedJudgment (Judged E) (allConstants (E := E)).frame} (line : Line policy Θ j) : Line policy Θ' j := by
  obtain ⟨plain, ⟨u, ⟨v, known, closure⟩, types, image⟩, equal⟩ := line
  exact .line plain ⟨u, ⟨v, part v known, closure⟩, types, image⟩ equal

variable (same : Matches E further policy) (nameless : Nameless E) (fit : JudgmentsWithProofs.fits (signature E) = true)
  (defines : Defines E c body definition) (boolean : ∀ t, Θ t → t.IsBool) (omits : ∀ t, Θ t → t.term.OmitsConstant c)
include same nameless fit defines boolean omits

/-- **The hypothesis of the general theorem.** With `c` read as its body, every line of the library with the
definition is derivable from the lines of the library without it. -/
theorem Matches.line_unfolded {j : ClosedJudgment (Judged E) (allConstants (E := E)).frame}
    (line : Line policy (withDefinition Θ definition) j) :
    DerivesWith (reconstructed (signature E)) allConstants.frame C (Lines (Line policy Θ))
      ⟨[], [], j.instantiate (unfolded c body)⟩ := by
  obtain ⟨plain, isInstance, equal⟩ := line
  have proved := (same.lines_present (defines.boolean boolean)).proved _ (.line plain isInstance equal)
  exact same.closed_with_library (defines.boolean boolean) own_atom (atBody c body nameless)
    (derivesWith_core same.reads _ C _) (fun q derived D closed _ => derived D closed)
    (fun t isInstance => same.instance_holds C nameless defines boolean omits fit isInstance)
    ((plain.faithful same _).stands (C := C) (names := noVariables) |>.read fit nameless C (unfolded c body)) proved

/-- **On the page a definition adds nothing.** A sequent in which `c` does not occur is derivable from the lines of the
library with the definition exactly when it is derivable from the lines of the library without it. -/
theorem Matches.derives_definition_iff {q : Query (Judged E) (allConstants (E := E)).frame}
    (omitted : q.instantiate (unfolded c body) = q) :
    DerivesWith (reconstructed (signature E)) allConstants.frame C
        (Lines (Line policy (withDefinition Θ definition))) q ↔
      DerivesWith (reconstructed (signature E)) allConstants.frame C (Lines (Line policy Θ)) q :=
  JudgmentsWithProofs.derivesOf_library_iff fit C (unfolded c body) (fun _ line => line.mono fun _ => .inl)
    (fun _ line => same.line_unfolded C nameless fit defines boolean omits line) omitted

/-- What HOL Light proves with the definition about closed propositions without `c`, it proves without the definition.
-/
theorem Matches.closed_provable {t : CanonicalTerm} (closed : t.term.HasNoFreeVariables)
    (omitted : t.term.OmitsConstant c)
    (proved : KernelProvable (policy ⊔ library (withDefinition Θ definition)) ∅ t.term) :
    KernelProvable (policy ⊔ library Θ) ∅ t.term := by
  obtain ⟨C⟩ := JudgmentsWithProofs.exists_interpretation (allConstants (E := E)).frame
  obtain ⟨q, plain, equal, stands⟩ := same.exists_standing C (body := body) nameless
    (DBTerm.inferType_unique t.checked proved.inferType) closed omitted
  have derived := same.closed_with_library (defines.boolean boolean) own_atom (atBody c body nameless)
    (derivesWith_core same.reads _ C _) (fun q derived D closed _ => derived D closed)
    (fun t isInstance => same.instance_holds C nameless defines boolean omits fit isInstance) stands proved
  have known := (same.library_iff allConstants C boolean (same.lines_present boolean) noVariables [] q
    (List.forall_mem_singleton.mpr plain)).mpr ((JudgmentsWithProofs.derivesOf_lines_iff fit C _).mp derived)
  exact ((equal.with_library Θ).sym.eqMp known).congr_hyp (by simp)

/-- **A definition adds nothing to HOL Light.** With a definition that its check accepts HOL Light proves the same
sequents about the old constants as without it. -/
theorem Matches.definition_adds_nothing {hyp : Finset CanonicalTerm} {concl : DBTerm} (omitted : concl.OmitsConstant c)
    (given : ∀ h ∈ hyp, h.term.OmitsConstant c) :
    KernelProvable (policy ⊔ library (withDefinition Θ definition)) hyp concl ↔
      KernelProvable (policy ⊔ library Θ) hyp concl := by
  constructor
  · intro proved
    induction hyp using Finset.induction_on generalizing concl with
    | empty =>
        exact (KernelProvable.closure_iff proved.inferType).mp
          (same.closed_provable nameless fit defines boolean omits
            (t := ⟨concl.closure, .bool, DBTerm.closure_typed proved.inferType⟩) (DBTerm.closure_closed concl)
            (omits_closure defines.apart omitted) ((KernelProvable.closure_iff proved.inferType).mpr proved))
    | insert h hyp fresh ih =>
        have step := ih (concl := ExcludedMiddle.impAppDB h.term concl)
          ⟨⟨omits_imp defines.apart, given h (Finset.mem_insert_self h hyp)⟩, omitted⟩
          (fun t mem => given t (Finset.mem_insert_of_mem mem))
          ((KernelProvable.disch h (proved.hyp_isBool h (Finset.mem_insert_self h hyp)) proved).congr_hyp
            (Finset.erase_insert fresh))
        exact KernelProvable.undisch h step
  · exact fun proved => proved.of_axioms fun s known boolean =>
      KernelProvable.axiom s (known.imp_right fun known => ⟨known.1, .inl known.2⟩) boolean
end Library

/-! ## HOL Light with its own definitions and axioms -/

section Standard
variable [DecidableEq AtomicTy] {name : Name} {source : SourceTerm} {result : ConstantDefinitionResult}
  {Θ : CanonicalTerm → Prop} (accepted : checkConstantDefinition name source = some result)
  (new : ∀ k : Names.Known standard, Names.constant k ≠ result.constant) (boolean : ∀ t, Θ t → t.IsBool)
  (omits : ∀ t, Θ t → t.term.OmitsConstant result.constant)
include accepted new boolean omits

/-- **A definition that HOL Light accepts adds nothing.** Let the constant be none of HOL Light's own, and let the
library `Θ` not mention it. Then HOL Light proves the same sequents without the constant, with the definition and
without it. -/
theorem definition_adds_nothing {hyp : Finset CanonicalTerm} {concl : CanonicalTerm}
    (omitted : concl.term.OmitsConstant result.constant) (given : ∀ h ∈ hyp, h.term.OmitsConstant result.constant) :
    Proves (Standard ⊔ library (withDefinition Θ result.definitionTheorem.sequent.concl)) hyp concl ↔
      Proves (Standard ⊔ library Θ) hyp concl := by
  obtain ⟨body, _, defines⟩ := defines_of_accepted accepted new
  have free (Θ : CanonicalTerm → Prop) : ∀ s, (Standard ⊔ library Θ) s → s.hyp = ∅ :=
    fun _ start => start.elim (·.cases.1) (·.1)
  rw [proves_iff (free _), proves_iff (free _)]
  exact standard_matches.definition_adds_nothing standard_nameless standard_fits defines boolean omits omitted given

/-- **The checker of the page accepts nothing new either**, from the lines of the library with the definition. -/
theorem definition_checked_iff (C' : GuardedPremises.Interpretation
      (JudgmentsWithProofs.checkerFrame (signature standard) no_proofs (allConstants (E := standard)).frame))
    {Γ : List (Srt standard)} (names : Naming Γ) (hs : List (T allConstants.frame Γ bool))
    (p : T allConstants.frame Γ bool) (plain : ∀ q ∈ p :: hs, Plain allConstants q)
    (omitted : ∀ q ∈ p :: hs, (names.term allConstants q).term.OmitsConstant result.constant) :
    FromLines (Line Standard (withDefinition Θ result.definitionTheorem.sequent.concl))
        (JudgmentsWithProofs.CheckedByInferences (signature standard) no_proofs C') ⟨Γ, hs.map «theorem», «theorem» p⟩ ↔
      FromLines (Line Standard Θ) (JudgmentsWithProofs.CheckedByInferences (signature standard) no_proofs C')
        ⟨Γ, hs.map «theorem», «theorem» p⟩ := by
  obtain ⟨C⟩ := JudgmentsWithProofs.exists_interpretation (allConstants (E := standard)).frame
  obtain ⟨body, _, defines⟩ := defines_of_accepted accepted new
  refine (proves_library_iff_checked C C' (defines.boolean boolean) names hs p plain).symm.trans
    ((definition_adds_nothing accepted new boolean omits (omitted p List.mem_cons_self) fun t mem => ?_).trans
      (proves_library_iff_checked C C' boolean names hs p plain))
  obtain ⟨q, inside, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  exact omitted q (List.mem_cons_of_mem _ inside)
end Standard

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
