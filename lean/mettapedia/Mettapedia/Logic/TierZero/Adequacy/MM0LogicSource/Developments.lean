module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.NewDefinitions
public import Mettapedia.Languages.MM0.Kernel.DerivedTheoremExtension

/-!
# A library adds nothing to MM0

A user of MM0 adds definitions, and theorems with their proofs, and MM0 checks each of them after the ones before it.
What is said in the words of the table is provable with these exactly when it is provable without them
(`library_adds_nothing`). So the axioms of a table decide what is provable, and a proof may use definitions and
theorems freely. The two cases:

* `Definitional.provable_iff`: a definition. More generally, an expression that mentions the new term is provable
  exactly when what it says without the new term is provable without the definition
  (`Definitional.provable_unfolded_iff`).
* `theorem_adds_nothing`: a theorem with its proof.

`page_library_adds_nothing` says the same of pages. The page of the table with the library derives the sequent of a
theorem of the old table exactly when the page of the old table does. It has the conditions of `agreement`.

The conditions on the declarations are those that MM0 checks (`Theory.Runs`), and one more: no term declares that its
result depends on a bound argument (see `Admitted`).

`Provable` is provability up to the names of bound variables. For the kernel without renaming the statement is false,
and `DevelopmentsExample` has an example (`SmallTable.definition_adds_something`): a definition with a dummy variable
gives instances of renaming that the axioms do not give.

Sorts and primitive terms that a library declares are not covered.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory Kernel.Derives)
open Mettapedia.Languages.MM0.GSLTPresentation (regularPositions)
open Mettapedia.Languages.MM0.GSLTCompleteness (AlphaEq AlphaEqUnder DummyAllowedVal GroundRegular)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open FamilyFormation (EqualityLaw DerivesWith)

/-! ## Provability -/

/-- Renaming depends on a table only through the declarations of its terms. -/
theorem alphaEqUnder_mono {T T' : Kernel.Theory}
    (more : ∀ g d, T.termSignature g = some d → T'.termSignature g = some d) {c : Context} {ρ : List (Nat × Nat)}
    {e e' : Preterm} (h : AlphaEqUnder T c ρ e e') : AlphaEqUnder T' c ρ e e' := by
  induction h with
  | bvar hi hj related => exact .bvar hi hj related
  | rvar hi related => exact .rvar hi related
  | term known len len' bound _ ih => exact .term (more _ _ known) len len' bound ih

/-- What is provable from typed hypotheses is typed. -/
theorem Proves.typed {T : Kernel.Theory} (wellFormed : T.WellFormed) {c : Context} {hyps : List Preterm}
    (typed : ∀ h ∈ hyps, ∃ s, HasType T.termSignature c h [] s) {e : Preterm} (h : Proves T c hyps e) :
    ∃ s, HasType T.termSignature c e [] s := by
  induction h with
  | hypothesis member => exact typed _ member
  | theoremApp known instantiates _ _ =>
    obtain ⟨s, _, typed, _⟩ := (wellFormed.theorems _ _ known).conclusion
    exact ⟨s, typed.substitute instantiates.admissible.typed instantiates.conclusion⟩
  | conversion conversion _ _ => exact ⟨_, conversion.typed.2⟩
  | alpha related _ _ _ ih => exact ih.imp (alpha_typed related)

section
variable {T T' : Kernel.Theory} {f : Nat} {d : TermDecl} {body : Definition.Body} (new : Definitional T T' f d body)
  {ctx c : Context} {hyps : List Preterm} {e : Preterm}
include new

/-- What is provable without the definition is provable with it. -/
theorem Definitional.extends (typed : ∀ h ∈ hyps, ∃ s, HasType T.termSignature c h [] s) (h : Proves T c hyps e) :
    Proves T' c hyps e := by
  have more := new.step.extends
  have free : ∀ {e : Preterm} {s : Nat}, HasType T.termSignature c e [] s → DefinitionFree T.definitions e →
      DefinitionFree T'.definitions e := fun typed free => by
    refine (symbolsWithin_and free (typed.symbols_ne new.fresh)).mono fun g h => ?_
    cases new.step
    simpa [Admission.insert, List.lookup_cons, beq_eq_false_iff_ne.mpr h.2] using h.1
  induction h with
  | hypothesis member => exact .hypothesis member
  | theoremApp known instantiates _ ih =>
    exact .theoremApp (more.theorems _ _ known) (instantiates.extendSignature more.terms) ih
  | conversion conversion _ ih =>
    obtain ⟨_, checks⟩ := conversion.certificate_exists
    exact .conversion (checks.extendSignatures more.terms more.definitions).derives ih
  | alpha related free_e free_e' h ih =>
    obtain ⟨s, typed_e⟩ := h.typed new.wellFormed typed
    exact .alpha (alphaEqUnder_mono more.terms related) (free typed_e free_e)
      (free (alpha_typed related s typed_e) free_e') ih

/-- **Whatever is provable with the definition says the same as an expression without the new term that is provable
without the definition.** -/
theorem Definitional.proves (inside : Inside ctx) (ext : Extended (DummyAllowedVal T) ctx c)
    (typed : ∀ h ∈ hyps, ∃ s, HasType T.termSignature ctx h [] s) (h : Proves T' c hyps e) :
    ∃ s, HasType T'.termSignature c e [] s ∧ ∀ c₁, Extended (DummyAllowedVal T) c c₁ →
      ∃ c₂, Extended (DummyAllowedVal T) c₁ c₂ ∧ ∃ e₀, HasType T.termSignature c₂ e₀ [] s ∧
        eval (symbolValue T'.termSignature T'.definitions) (plainReading ctx (regularPositions ctx)) e₀ [] [] =
          eval (symbolValue T'.termSignature T'.definitions) (plainReading ctx (regularPositions ctx)) e [] [] ∧
        Proves T c₂ hyps e₀ := by
  have faithful : ∀ {c'}, Extended (DummyAllowedVal T) ctx c' → Faithful c' (plainReading ctx (regularPositions ctx)) :=
    fun ext => ext.faithful _ fun _ h => h
  induction h with
  | hypothesis member =>
    obtain ⟨s, typed⟩ := typed _ member
    exact ⟨s, (new.typed_iff.mp (ext.typed typed)).1, fun c₁ more =>
      ⟨c₁, .refl _, _, (ext.trans more).typed typed, rfl, .hypothesis member⟩⟩
  | @theoremApp index decl as inst known instantiates _ ih =>
    have known : T.theoremSignature index = some decl := by cases new.step; exact known
    have admitted := new.wellFormed.theorems index decl known
    obtain ⟨s, _, typed_conclusion, _⟩ := admitted.conclusion
    have new_typed := (new.typed_iff.mp typed_conclusion).1
    refine ⟨s, new_typed.substitute instantiates.admissible.typed instantiates.conclusion, fun c₁ more => ?_⟩
    obtain ⟨c₂, more₂, as₀, unfolds⟩ := args_said_without (T' := T') (f := f) (n := c.length) more
      instantiates.admissible.typed fun u a s deps ha hb => new.said_without (ext.inside inside) <| by
        obtain ⟨_, hb', fit⟩ := forall₂_left instantiates.admissible.typed ha
        obtain rfl := Option.some.inj (hb'.symm.trans hb)
        exact FitsBinder.typed fit
    have ext₂ := ext.trans (more.trans more₂)
    have admissible := new.admissible (more.trans more₂) unfolds instantiates.admissible
    obtain ⟨inst₀, instantiates₀⟩ := admitted.instantiates admissible
    obtain ⟨c₃, more₃, _, all⟩ := extend_all (allowed := DummyAllowedVal T)
      (P := fun u c' _ => ∀ h₀, inst₀.hypotheses[u]? = some h₀ →
        Extended (DummyAllowedVal T) ctx c' ∧ Proves T c' hyps h₀)
      (fun u _ _ _ more h h₀ at_u =>
        ⟨(h h₀ at_u).1.trans more, (h h₀ at_u).2.extended more ((h h₀ at_u).1.inside inside)⟩)
      (List.range inst₀.hypotheses.length) c₂ fun u hu c₃ more₃ => by
        have at_u := List.getElem?_eq_getElem (List.mem_range.mp hu)
        generalize inst₀.hypotheses[u]'(List.mem_range.mp hu) = h₀ at at_u
        obtain ⟨g, hg, sub₀⟩ := forall₂_right instantiates₀.hypotheses at_u
        obtain ⟨h, hh, sub⟩ := forall₂_left instantiates.hypotheses hg
        obtain ⟨s, _, typed_g, _⟩ := admitted.hypotheses g (List.mem_of_getElem? hg)
        have new_g := (new.typed_iff.mp typed_g).1
        obtain ⟨s', typed_h, given⟩ := ih h (List.mem_of_getElem? hh)
        obtain rfl := ((new_g.substitute instantiates.admissible.typed sub).deterministic typed_h).2
        obtain ⟨c₄, more₄, e₁, typed₁, same, proves⟩ := given c₃ (more.trans (more₂.trans more₃))
        have typed₀ := (more₃.trans more₄).typed (typed_g.substitute admissible.typed sub₀)
        have equal := same.trans
          (converts_eval new.sound'.defined (faithful ext₂) (unfolds.instances new_g sub sub₀) [] .nil)
        rw [new.value _ (new.typed_iff.mp typed₁).2, new.value _ (new.typed_iff.mp typed₀).2] at equal
        have ext₄ := ext₂.trans (more₃.trans more₄)
        obtain ⟨c₅, more₅, proves⟩ := proves.same_value new.sound inside ext₄ typed₁ typed₀ equal
        exact ⟨c₅, more₄.trans more₅, h₀, fun h₀' at_u' => ⟨ext₄.trans more₅,
          Option.some.inj (at_u.symm.trans at_u') ▸ proves⟩⟩
    refine ⟨c₃, more₂.trans more₃, inst₀.conclusion,
      more₃.typed (typed_conclusion.substitute admissible.typed instantiates₀.conclusion), ?_, ?_⟩
    · exact (converts_eval new.sound'.defined (faithful ext₂)
        (unfolds.instances new_typed instantiates.conclusion instantiates₀.conclusion) [] .nil).symm
    · have premises : ∀ h₀ ∈ inst₀.hypotheses, Proves T c₃ hyps h₀ := fun h₀ member => by
        obtain ⟨u, at_u⟩ := List.mem_iff_getElem?.mp member
        exact (all u (List.mem_range.mpr (List.getElem?_eq_some_iff.mp at_u).1) h₀ at_u).2
      obtain ⟨ds, _, rfl⟩ := more₃
      exact .theoremApp known (instantiates₀.weakenContext _) premises
  | @conversion l r s conversion _ ih =>
    obtain ⟨s', typed_l, given⟩ := ih
    obtain rfl := (conversion.typed.1.deterministic typed_l).2
    refine ⟨s, conversion.typed.2, fun c₁ more => ?_⟩
    obtain ⟨c₂, more₂, e₀, typed₀, same, proves⟩ := given c₁ more
    exact ⟨c₂, more₂, e₀, typed₀,
      same.trans (converts_eval new.sound'.defined (faithful ext) conversion [] .nil), proves⟩
  | @alpha e e' related free free' _ ih =>
    obtain ⟨s, typed_e, given⟩ := ih
    refine ⟨s, alpha_typed related s typed_e, fun c₁ more => ?_⟩
    obtain ⟨c₂, more₂, e₀, typed₀, same, proves⟩ := given c₁ more
    exact ⟨c₂, more₂, e₀, typed₀, same.trans (alpha_eval (faithful ext) related free free' fun _ _ same =>
      congrArg (lookup · []) same), proves⟩

/-- **An expression is provable with the definition exactly when what it says without the new term is provable without
the definition.** -/
theorem Definitional.provable_unfolded_iff (inside : Inside ctx)
    (typed : ∀ h ∈ hyps, ∃ s, HasType T.termSignature ctx h [] s)
    {s : Nat} (typed_e : HasType T'.termSignature ctx e [] s) :
    Provable T' ctx hyps e ↔ ∃ c, Extended (DummyAllowedVal T) ctx c ∧ ∃ e₀,
      SaidWithout T' f ctx.length c e e₀ s ∧ Proves T c hyps e₀ := by
  have sorts : DummyAllowedVal T' = DummyAllowedVal T := by cases new.step; rfl
  constructor
  · rintro ⟨ds, allowed, h⟩
    have ext : Extended (DummyAllowedVal T) ctx (ctx ++ ds.map .bound) := .of_sorts (sorts ▸ allowed)
    obtain ⟨s', typed', given⟩ := new.proves inside ext typed h
    obtain rfl := ((ext.typed typed_e).deterministic typed').2
    obtain ⟨c₂, more, e₁, typed₁, same, proves⟩ := given _ (.refl _)
    obtain ⟨c₃, more', e₀, unfolds⟩ := new.said_without inside typed_e c₂ (ext.trans more)
    have ext₃ := (ext.trans more).trans more'
    have typed₀ := new.typed_iff.mpr ⟨unfolds.converts.typed.2, unfolds.without⟩
    have equal := same.trans (converts_eval new.sound'.defined (ext₃.faithful _ fun _ h => h) unfolds.converts [] .nil)
    rw [new.value _ (new.typed_iff.mp typed₁).2, new.value _ unfolds.without] at equal
    obtain ⟨c₄, more'', proves⟩ :=
      (proves.extended more' ((ext.trans more).inside inside)).same_value new.sound inside ext₃
      (more'.typed typed₁) typed₀ equal
    exact ⟨c₄, ext₃.trans more'', e₀, unfolds.extended more'', proves⟩
  · rintro ⟨_, ⟨ds, allowed, rfl⟩, e₀, unfolds, h⟩
    have ext : Extended (DummyAllowedVal T) ctx (ctx ++ ds.map .bound) := .of_sorts allowed
    exact ⟨ds, sorts ▸ allowed, .conversion unfolds.converts.symm
      (new.extends (fun h member => (typed h member).imp fun _ => ext.typed) h)⟩

/-- **A definition adds nothing to MM0**: what is said without the new term is provable with the definition exactly
when it is provable without it. -/
theorem Definitional.provable_iff (inside : Inside ctx) (typed : ∀ h ∈ hyps, ∃ s, HasType T.termSignature ctx h [] s)
    {s : Nat} (typed_e : HasType T.termSignature ctx e [] s) : Provable T' ctx hyps e ↔ Provable T ctx hyps e := by
  have both := new.typed_iff.mp typed_e
  constructor
  · intro h
    obtain ⟨c, ext, e₀, unfolds, proves⟩ := (new.provable_unfolded_iff inside typed both.1).mp h
    have equal := converts_eval new.sound'.defined (ext.faithful (distinctNames fun i => (regularPositions ctx)[i.val])
      fun _ h => h) unfolds.converts [] .nil
    rw [new.value _ both.2, new.value _ unfolds.without] at equal
    obtain ⟨c', more, proves⟩ := proves.same_value new.sound inside ext
      (new.typed_iff.mpr ⟨unfolds.converts.typed.2, unfolds.without⟩) (ext.typed typed_e) equal.symm
    obtain ⟨ds, allowed, rfl⟩ := ext.trans more
    exact ⟨ds, allowed, proves⟩
  · rintro ⟨ds, allowed, h⟩
    have ext : Extended (DummyAllowedVal T) ctx (ctx ++ ds.map .bound) := .of_sorts allowed
    have sorts : DummyAllowedVal T' = DummyAllowedVal T := by cases new.step; rfl
    exact ⟨ds, sorts ▸ allowed, new.extends (fun h member => (typed h member).imp fun _ => ext.typed) h⟩
end

variable {T T' : Kernel.Theory} {ctx c : Context} {hyps : List Preterm} {e : Preterm}

/-! ## A theorem with its proof -/

section
variable {i : Nat} {decl : TheoremDecl} {dummies : List Nat} {proof : ProofWitness}

/-- Hypotheses that are provable can be left out. -/
theorem Proves.cut {given : List Preterm} (h : Proves T c given e) (proved : ∀ g ∈ given, Proves T c hyps g) :
    Proves T c hyps e := by
  induction h with
  | hypothesis member => exact proved _ member
  | theoremApp known instantiates _ ih => exact .theoremApp known instantiates ih
  | conversion conversion _ ih => exact .conversion conversion ih
  | alpha related free free' _ ih => exact .alpha related free free' ih

/-- Finitely many things that are provable in larger contexts are provable in one. -/
theorem provable_together (inside : Inside c) (es : List Preterm)
    (each : ∀ e ∈ es, ∀ c₁, Extended (DummyAllowedVal T) c c₁ →
      ∃ c₂, Extended (DummyAllowedVal T) c₁ c₂ ∧ Proves T c₂ hyps e)
    {c₁ : Context} (ext : Extended (DummyAllowedVal T) c c₁) :
    ∃ c₂, Extended (DummyAllowedVal T) c₁ c₂ ∧ ∀ e ∈ es, Proves T c₂ hyps e := by
  induction es generalizing c₁ with
  | nil => exact ⟨c₁, .refl _, by simp⟩
  | cons e es ih =>
    obtain ⟨c₂, more, here⟩ := each e (.head _) c₁ ext
    obtain ⟨c₃, more', rest⟩ := ih (fun e member => each e (.tail _ member)) (ext.trans more)
    refine ⟨c₃, more.trans more', fun e' member => ?_⟩
    rcases List.mem_cons.mp member with rfl | member
    exacts [here.extended more' ((ext.trans more).inside inside), rest e' member]

/-- A theorem with its proof is not needed. -/
theorem Proves.without_theorem (step : Theory.Step T (.theoremDecl i decl dummies proof) T') (inside : Inside c)
    (h : Proves T' c hyps e) : ∀ c₁, Extended (DummyAllowedVal T) c c₁ →
      ∃ c₂, Extended (DummyAllowedVal T) c₁ c₂ ∧ Proves T c₂ hyps e := by
  have terms : T'.termSignature = T.termSignature := by cases step; rfl
  have definitions : T'.definitionSignature = T.definitionSignature := by cases step; rfl
  have list : T'.definitions = T.definitions := by cases step; rfl
  have justified := step.theorem_justified
  induction h with
  | hypothesis member => exact fun c₁ _ => ⟨c₁, .refl _, .hypothesis member⟩
  | @theoremApp index decl' as inst known instantiates _ ih =>
    intro c₁ ext
    obtain ⟨c₂, more, premises⟩ := provable_together inside inst.hypotheses ih ext
    have derived : Kernel.Derives T.termSignature T.definitionSignature T'.theoremSignature c₂ inst.hypotheses
        inst.conclusion := by
      obtain ⟨ds, _, rfl⟩ := ext.trans more
      exact .theoremApp known (terms ▸ instantiates.weakenContext _)
        ((derivesList_iff _ _ _ _ _ _).mpr fun h member => .hypothesis member)
    obtain ⟨ds, allowed, derived⟩ := derived.replaceTheoremsWithDummies (base := T.theoremSignature)
      (P := DummyAllowedVal T)
      (fun j other known => by
        cases step with
        | intro authorized => cases authorized with
          | theoremDecl fresh admissible allowed _ =>
            by_cases same : j = i
            · subst same
              obtain rfl : decl = other := by simpa [Theory.theoremSignature, Admission.insert] using known
              refine .inr ⟨dummies, allowed, fun h member => ?_, ?_, justified⟩
              · obtain ⟨_, _, typed, _⟩ := admissible.hypotheses h member
                exact typed.varsBelow
              · obtain ⟨_, _, typed, _⟩ := admissible.conclusion
                exact typed.varsBelow
            · exact .inl (by
                simpa [Theory.theoremSignature, Admission.insert, List.lookup_cons, beq_eq_false_iff_ne.mpr same]
                using known))
      (fun known => ((ext.trans more).inside inside) _ _ _ known)
    have more' : Extended (DummyAllowedVal T) c₂ (c₂ ++ ds.map .bound) := .of_sorts allowed
    exact ⟨_, more.trans more', (Proves.of_derives derived).cut fun h member =>
      (premises h member).extended more' ((ext.trans more).inside inside)⟩
  | conversion conversion _ ih =>
    intro c₁ ext
    obtain ⟨c₂, more, proves⟩ := ih c₁ ext
    exact ⟨c₂, more, .conversion (terms ▸ definitions ▸ (ext.trans more).converts conversion) proves⟩
  | alpha related free free' _ ih =>
    intro c₁ ext
    obtain ⟨c₂, more, proves⟩ := ih c₁ ext
    have related : AlphaEq T c _ _ := alphaEqUnder_mono (fun _ _ known => terms ▸ known) related
    exact ⟨c₂, more, .alpha ((ext.trans more).alpha inside related) (list ▸ free) (list ▸ free') proves⟩

/-- What is provable without the theorem is provable with it. -/
theorem Proves.with_theorem (step : Theory.Step T (.theoremDecl i decl dummies proof) T') (h : Proves T c hyps e) :
    Proves T' c hyps e := by
  have more := step.extends
  have list : T'.definitions = T.definitions := by cases step; rfl
  induction h with
  | hypothesis member => exact .hypothesis member
  | theoremApp known instantiates _ ih =>
    exact .theoremApp (more.theorems _ _ known) (instantiates.extendSignature more.terms) ih
  | conversion conversion _ ih =>
    obtain ⟨_, checks⟩ := conversion.certificate_exists
    exact .conversion (checks.extendSignatures more.terms more.definitions).derives ih
  | alpha related free free' _ ih =>
    exact .alpha (alphaEqUnder_mono more.terms related) (list ▸ free) (list ▸ free') ih

/-- **A theorem that MM0 admits with its proof adds nothing.** -/
theorem theorem_adds_nothing (step : Theory.Step T (.theoremDecl i decl dummies proof) T') (inside : Inside ctx) :
    Provable T' ctx hyps e ↔ Provable T ctx hyps e := by
  have sorts : DummyAllowedVal T' = DummyAllowedVal T := by cases step; rfl
  constructor
  · rintro ⟨ds, allowed, h⟩
    have ext : Extended (DummyAllowedVal T) ctx (ctx ++ ds.map .bound) := .of_sorts (sorts ▸ allowed)
    obtain ⟨_, more, proves⟩ := h.without_theorem step (ext.inside inside) _ (.refl _)
    obtain ⟨ds', allowed', rfl⟩ := ext.trans more
    exact ⟨ds', allowed', proves⟩
  · rintro ⟨ds, allowed, h⟩
    exact ⟨ds, sorts ▸ allowed, h.with_theorem step⟩
end

/-! ## A library -/

/-- The declarations that assume nothing: definitions, and theorems with their proofs. -/
def AssumesNothing : Admission → Prop
  | .definition .. | .theoremDecl .. => True
  | .sort .. | .term .. | .axiomDecl .. => False

/-- **A library adds nothing to MM0.** Take a table that MM0 admits, and definitions and theorems with their proofs
that it admits after it, each with the ones before it. What is said in the words of the table is provable with the
library exactly when it is provable from the table. -/
theorem library_adds_nothing {library : List Admission} (declared : ∃ admissions, Theory.Runs {} admissions T)
    (runs : Theory.Runs T library T') (assumes : ∀ a ∈ library, AssumesNothing a)
    (independent : ∀ {g d}, T'.termSignature g = some d → d.dependencies = ∅) (inside : Inside ctx)
    (typed : ∀ h ∈ e :: hyps, ∃ s, HasType T.termSignature ctx h [] s) :
    Provable T' ctx hyps e ↔ Provable T ctx hyps e := by
  induction runs with
  | nil => exact .rfl
  | @cons T M T' a rest step more ih =>
    have admitted : ∃ admissions, Theory.Runs {} admissions M :=
      declared.elim fun before runs => ⟨before ++ [a], runs.append (.cons step (.nil _))⟩
    refine (ih admitted (fun b member => assumes b (.tail _ member)) independent fun h member =>
      (typed h member).imp fun _ typed => typed.extendSignature step.extends.terms).trans ?_
    match a, assumes a (.head _), step with
    | .definition f d body, _, step =>
      have sound : ∀ {T : Kernel.Theory}, (∃ admissions, Theory.Runs {} admissions T) →
          (∀ {g d}, T.termSignature g = some d → d.dependencies = ∅) → Sound T := fun declared independent =>
        ⟨declared.elim fun _ runs => runs_defined runs independent, fun f body found s member => by
          obtain ⟨_, runs⟩ := declared
          obtain ⟨_, _, admitted⟩ := (runs.wellFormed Theory.empty_wellFormed).definitions f body found
          exact admitted.dummies s member⟩
      have here : ∀ {g d}, M.termSignature g = some d → d.dependencies = ∅ := fun known =>
        independent (more.extends.terms _ _ known)
      have new : Definitional T M f d body := ⟨step,
        declared.elim fun _ runs => runs.wellFormed Theory.empty_wellFormed,
        sound declared fun known => here (step.extends.terms _ _ known), sound admitted here⟩
      obtain ⟨s, typed_e⟩ := typed e (.head _)
      exact new.provable_iff inside (fun h member => typed h (.tail _ member)) typed_e
    | .theoremDecl .., _, step => exact theorem_adds_nothing step inside
/-! ## The pages of the two tables -/

section
variable {H H' : Sorts} {V V' : Type} [DecidableEq V] [DecidableEq V'] {cs : List (Scheme H Constructor)}
  {cs' : List (Scheme H' Constructor)} (L : Layout T.termSignature cs V) (P : Specification T.termSignature)
  (L' : Layout T'.termSignature cs' V') (P' : Specification T'.termSignature)
  {C : GuardedPremises.Interpretation (contextNames L ctx)} {C' : GuardedPremises.Interpretation (contextNames L' ctx)}

/-- **The page of the table with the library derives the same old theorems as the page of the table.** The conditions
on the theorem are those of `agreement`. -/
theorem page_library_adds_nothing {library : List Admission} (runs : Theory.Runs T library T')
    (assumes : ∀ a ∈ library, AssumesNothing a) (admitted : Admitted T) (admitted' : Admitted T') (states : P.States T)
    (states' : P'.States T') (wellFormed : Context.WellFormed T.sortSignature ctx) (ground : GroundRegular ctx)
    {t : Statement T.termSignature ctx} {t' : Statement T'.termSignature ctx} (said : t.States T.definitions hyps e)
    (said' : t'.States T'.definitions hyps e) (closed : ∀ h ∈ hyps, FreeVars T.termSignature ctx h ∅) :
    DerivesWith (FamilyFormation.reconstructed (page cs')) (contextNames L' ctx) C' (EqualityLaw ⊔ P'.Added L' _)
        (t'.sequent L') ↔
      DerivesWith (FamilyFormation.reconstructed (page cs)) (contextNames L ctx) C (EqualityLaw ⊔ P.Added L _)
        (t.sequent L) := by
  refine (agreement L' P' admitted' states' (Context.Extension.extendSorts runs.extends.sorts wellFormed) ground said'
    fun h member => (closed h member).extendSignature runs.extends.terms).trans (.trans ?_
      (agreement L P admitted states wellFormed ground said closed).symm)
  refine library_adds_nothing admitted.runs runs assumes admitted'.independent (inside_of_wellFormed wellFormed)
    fun h member => ?_
  rcases List.mem_cons.mp member with rfl | member
  · exact ⟨_, said.typed⟩
  · obtain ⟨u, here⟩ := List.mem_iff_getElem?.mp member
    exact (forall₂_right said.hypotheses here).elim fun _ h => ⟨_, h.2.1⟩
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
