module

public import Mettapedia.Logic.TierZero.Certification.Systems.MM0
public import Mettapedia.Languages.MM0.Kernel.ContextExtension
public import Mettapedia.Languages.MM0.Kernel.ProofSharing
public import Mettapedia.Languages.MM0.Kernel.SpecificationControls
public import Mettapedia.Languages.MM0.Kernel.SubstitutionStability

/-!
# MM0 proof files: an accepted file proves its specification from its axioms

MM0 separates a trusted specification (sorts, term constructors, definitions, axioms and theorem
statements) from an untrusted proof file that a checker replays against it. This module concerns
`verify?`, the MM0 checker of this library's Lean kernel, run on parsed and resolved proof
declarations; it is not about mm0-c, nor about the MMB byte-stream checker. It proves that
checker **sound**, and only sound, for the meaning of a specification in MM0's own logic
`Kernel.Derives`: whenever `verify?` accepts a proof file, every theorem the specification states
is derivable from the specification's axioms alone.

* **The axiom table** `axiomTable specification` is the theorem table of the specification's
  axioms. It contains no proved theorem, public or local.
* **Eliminating proved theorems** (`derives_replaceTheorems`). If every entry of a table is an
  axiom or is derivable from the axioms in its argument context followed by dummy variables, then
  every derivation from the table in a well-formed context is a derivation from the axioms in that
  context followed by further dummy variables. Each use of a proved theorem is replaced by the
  theorem's derivation, instantiated by the use's substitution on the arguments and by fresh bound
  variables on the dummies (`admissible_appendDummies`); the instantiated hypotheses are then cut.
* **The run** (`runs_justified`). A sequential admission run justifies each theorem against the
  table that precedes it (`Theory.Step.theorem_justified`). By induction on the run, every theorem
  the run admits is derivable from the axioms the run admits.
* **The criterion** (`theorem_derivable_of_accepted`). If
  `verify? specification declarations = some theory`, then every `theoremDecl index declaration`
  of the specification is derivable from `axiomTable specification`, over the final term signature
  and definitions, in the context `declaration.arguments ++ dummies.map Binder.bound` for some list
  `dummies` of sorts that are declared, neither strict nor free. As provability in the judgment
  signature of MM0's three rules at the axiom-only scope: `theorem_provable_of_accepted`.
* **Local declarations.** A local theorem is eliminated like a public one, and is itself derivable
  from the specification's axioms (`proof_derivable_of_accepted`), but it is not a statement of
  the specification. The checker refuses local axioms, sorts and primitive terms, and the axioms of
  an accepted file are exactly those of its specification. So the final table, axioms and proved
  theorems together, is conservative over the axioms (`conservative_iff_of_accepted`).
* **The checker on MM0's own artifacts** (`checker`, `checker_sound`). The claim is a
  specification, the certificate is a proof file, and acceptance is `verify?`. What a
  specification claims (`Meaning`): some definitional extension of it derives every theorem it
  states from its axioms alone. A definitional extension (`DefinitionalExtension`) is a
  well-formed theory with exactly the specification's sorts and primitive terms, with each
  definition the specification declares, carrying the declared body whenever one is supplied, and
  possibly with further definitions. The final theory of an accepted file is one
  (`definitionalExtension_of_accepted`).

**Why the context has dummies.** MM0 checks a theorem's proof in the argument context followed by
dummy bound variables; the statement mentions only the arguments. A dummy cannot be removed by
substitution: a bound slot accepts only a bound variable, and the argument context may have none
of the needed sort. Derivability in the argument context alone is false in general
(`Controls.dummies_needed`): an axiom `⊢ T` with a bound argument proves the closed statement
`⊢ T` only through a dummy. The context with dummies is the one in which MM0 itself checks each
proof, and the dummy sorts are those MM0 admits for dummies.

**Not proved here.** Only soundness is proved. Completeness of the checker, that every
specification with this meaning has an accepted proof file, is not. Definitions are not
eliminated: the derivation may unfold any definition of the final theory, including local
definitions and the bodies a proof file supplies for definitions its specification leaves
abstract. In this resolved representation a statement may name a symbol that only the proof file
defines; name resolution, which keeps specification statements to specification symbols, belongs
to the textual layer. No byte format is read.

Controls (`Controls`): the kernel's accepted specification control holds, and the same proof file
with the proof of its theorem replaced by a citation of that theorem itself is refused; an
accepted file whose theorem needs a dummy separates the criterion from its dummy-free
strengthening, and the same file without the dummy is refused; a specification without axioms
does not hold, so every proof file for it is refused; and a file that adds an axiom is refused.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.MM0.ProofFile

open Mettapedia.Languages.MM0 Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Kernel.SpecificationAdmission
open Mettapedia.GSLT.LanguageDef.KernelAuthority (Checker)

/-! ## Dummy variables -/

/-- Sorts admitted for dummy variables: declared, neither strict nor free. This is the checker's
condition on the dummies of a theorem proof. -/
def DummySorts (sorts : SortSignature) (dummies : List Nat) : Prop :=
  ∀ sort ∈ dummies, ∃ info, sorts sort = some info ∧ info.strict = false ∧ info.free = false

theorem DummySorts.nil (sorts : SortSignature) : DummySorts sorts [] :=
  fun _ member => nomatch member

theorem DummySorts.append {sorts : SortSignature} {first second : List Nat}
    (left : DummySorts sorts first) (right : DummySorts sorts second) :
    DummySorts sorts (first ++ second) := by
  intro sort member
  rcases List.mem_append.mp member with early | late
  exacts [left sort early, right sort late]

theorem DummySorts.mono {before after : SortSignature}
    (preserved : ∀ sort info, before sort = some info → after sort = some info)
    {dummies : List Nat} (allowed : DummySorts before dummies) : DummySorts after dummies := by
  intro sort member
  obtain ⟨info, known, notStrict, notFree⟩ := allowed sort member
  exact ⟨info, preserved sort info known, notStrict, notFree⟩

/-- Appending bound variables of admitted dummy sorts keeps a context well formed. -/
theorem DummySorts.wellFormed {sorts : SortSignature} {context : Context} {dummies : List Nat}
    (formed : Context.WellFormed sorts context) (allowed : DummySorts sorts dummies) :
    Context.WellFormed sorts (context ++ dummies.map Binder.bound) := by
  have extension : ∀ (initial : Context) (remaining : List Nat), DummySorts sorts remaining →
      Context.Extension sorts initial (remaining.map Binder.bound) := by
    intro initial remaining
    induction remaining generalizing initial with
    | nil => intro _; exact .nil initial
    | cons sort remaining ih =>
        intro allowedHere
        obtain ⟨info, known, notStrict, _⟩ := allowedHere sort List.mem_cons_self
        exact .cons (.bound known notStrict)
          (ih _ fun other member => allowedHere other (List.mem_cons_of_mem _ member))
  exact (Context.extension_append_iff sorts [] context _).mpr
    ⟨formed, extension context dummies allowed⟩

/-! ## Fresh dummies extend an admissible substitution -/

/-- The variables `start, start + 1, …, start + count - 1`. -/
def freshVariables (start count : Nat) : List Preterm :=
  (List.range count).map fun offset => .var (start + offset)

theorem freshVariables_length (start count : Nat) : (freshVariables start count).length = count := by
  simp [freshVariables]

theorem freshVariables_getElem? {start count offset : Nat} {expression : Preterm}
    (found : (freshVariables start count)[offset]? = some expression) :
    expression = .var (start + offset) := by
  unfold freshVariables at found
  obtain ⟨_, same⟩ := List.getElem?_eq_some_iff.mp found
  simp only [List.getElem_map, List.getElem_range] at same
  exact same.symm

theorem forall₂_of_getElem? {α β : Type} {relation : α → β → Prop} :
    ∀ {left : List α} {right : List β}, left.length = right.length →
      (∀ (index : Nat) first second, left[index]? = some first → right[index]? = some second →
        relation first second) → List.Forall₂ relation left right
  | [], [], _, _ => .nil
  | first :: left, second :: right, lengths, pointwise =>
      .cons (pointwise 0 first second rfl rfl)
        (forall₂_of_getElem? (by simpa using lengths)
          fun index a b found other => pointwise (index + 1) a b found other)
  | [], _ :: _, lengths, _ => nomatch lengths
  | _ :: _, [], lengths, _ => nomatch lengths

/-- Admissibility from lookups: every argument fits its binder, and every bound image avoids the
arguments of the formals that do not depend on that bound formal. -/
theorem admissible_of_lookups {signature : TermSignature} {formal target : Context}
    {arguments : List Preterm}
    (typed : List.Forall₂ (Preterm.FitsBinder signature target) arguments formal)
    (independent : ∀ (position other sort image : Nat) (binder : Binder) (expression : Preterm),
      formal[position]? = some (.bound sort) → arguments[position]? = some (.var image) →
      formal[other]? = some binder → arguments[other]? = some expression →
      ¬ binder.DependsOn other position → ¬ Preterm.HasVar target image expression) :
    Substitution.Admissible signature formal target arguments := by
  refine ⟨typed, ?_⟩
  rintro ⟨⟨binder, expression⟩, position⟩ member sort image same
    ⟨⟨otherBinder, otherExpression⟩, other⟩ otherMember
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  simp only [Substitution.entries, List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some]
    at member otherMember
  exact independent position other sort image otherBinder otherExpression member.1 member.2
    otherMember.1 otherMember.2

/-- The independence condition of an admissible substitution, read at lookups. -/
theorem admissible_independent {signature : TermSignature} {formal target : Context}
    {arguments : List Preterm} (admitted : Substitution.Admissible signature formal target arguments)
    {position other sort image : Nat} {binder : Binder} {expression : Preterm}
    (formalBound : formal[position]? = some (.bound sort))
    (boundImage : arguments[position]? = some (.var image))
    (formalOther : formal[other]? = some binder) (otherImage : arguments[other]? = some expression)
    (notDepends : ¬ binder.DependsOn other position) : ¬ Preterm.HasVar target image expression := by
  have member : ((Binder.bound sort, Preterm.var image), position) ∈
      Substitution.entries formal arguments := by
    simp [Substitution.entries, List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some,
      formalBound, boundImage]
  have otherMember : ((binder, expression), other) ∈ Substitution.entries formal arguments := by
    simp [Substitution.entries, List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some,
      formalOther, otherImage]
  exact admitted.independent _ member sort image rfl _ otherMember notDepends

/-- **Fresh dummies extend an admissible substitution.** Append bound variables of the sorts
`dummies` to the formal and to the target context, and send the new formal positions, in order,
to the new target positions. The result is admissible when the target is well formed: the new
target variables are distinct and occur in no expression typed in the target. -/
theorem admissible_appendDummies {sorts : SortSignature} {signature : TermSignature}
    {formal target : Context} {arguments : List Preterm}
    (admitted : Substitution.Admissible signature formal target arguments)
    (formed : Context.WellFormed sorts target) (dummies : List Nat) :
    Substitution.Admissible signature (formal ++ dummies.map Binder.bound)
      (target ++ dummies.map Binder.bound)
      (arguments ++ freshVariables target.length dummies.length) := by
  have lengths : arguments.length = formal.length := admitted.length_eq
  have targetLate : ∀ {offset sort}, dummies[offset]? = some sort →
      (target ++ dummies.map Binder.bound)[target.length + offset]? = some (.bound sort) := by
    intro offset sort known
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_map, known]
    rfl
  have formalLate : ∀ {position binder}, formal.length ≤ position →
      (formal ++ dummies.map Binder.bound)[position]? = some binder →
      ∃ sort, binder = .bound sort ∧ dummies[position - formal.length]? = some sort := by
    intro position binder late found
    rw [List.getElem?_append_right late, List.getElem?_map] at found
    cases known : dummies[position - formal.length]? with
    | none => simp [known] at found
    | some sort =>
        simp only [known, Option.map_some, Option.some.injEq] at found
        exact ⟨sort, found.symm, rfl⟩
  have argumentLate : ∀ {position expression}, formal.length ≤ position →
      (arguments ++ freshVariables target.length dummies.length)[position]? = some expression →
      expression = .var (target.length + (position - formal.length)) := by
    intro position expression late found
    rw [List.getElem?_append_right (by omega), lengths] at found
    exact freshVariables_getElem? found
  have occursBelow : ∀ {index expression binder},
      Preterm.FitsBinder signature target expression binder →
      Preterm.HasVar (target ++ dummies.map Binder.bound) index expression →
      index < target.length := by
    intro index expression binder fits occurs
    obtain ⟨support, supported⟩ := fits.support_exists
    have inTarget := (supported.hasVar_append_iff _ index).mp occurs
    obtain ⟨_, known⟩ := supported.bound_lookup formed ((supported.mem_iff_hasVar index).mpr inTarget)
    exact (List.getElem?_eq_some_iff.mp known).1
  have lateVar : ∀ {index offset sort}, dummies[offset]? = some sort →
      Preterm.HasVar (target ++ dummies.map Binder.bound) index (.var (target.length + offset)) →
      index = target.length + offset := by
    intro index offset sort known occurs
    rcases (Preterm.hasVar_var_iff _ _ _).mp occurs with ⟨_, _, same⟩ | ⟨_, _, regular, _⟩
    · exact same
    · rw [targetLate known] at regular
      cases regular
  have freshTyped : List.Forall₂ (Preterm.FitsBinder signature (target ++ dummies.map Binder.bound))
      (freshVariables target.length dummies.length) (dummies.map Binder.bound) := by
    apply forall₂_of_getElem? (by simp [freshVariables_length])
    intro offset expression binder found known
    rw [freshVariables_getElem? found]
    rw [List.getElem?_map] at known
    cases dummy : dummies[offset]? with
    | none => simp [dummy] at known
    | some sort =>
        simp only [dummy, Option.map_some, Option.some.injEq] at known
        subst known
        exact .bound (targetLate dummy)
  refine admissible_of_lookups
    (List.rel_append (Substitution.arguments_weakenContext admitted.typed _) freshTyped) ?_
  intro position other sort image binder expression formalBound boundImage formalOther otherImage
    notDepends occurs
  by_cases early : position < formal.length
  · rw [List.getElem?_append_left early] at formalBound
    rw [List.getElem?_append_left (by omega)] at boundImage
    have imageBelow : image < target.length := by
      have fits := Substitution.typed_lookup admitted.typed formalBound boundImage
      cases fits with
      | bound known => exact (List.getElem?_eq_some_iff.mp known).1
    by_cases otherEarly : other < formal.length
    · rw [List.getElem?_append_left otherEarly] at formalOther
      rw [List.getElem?_append_left (by omega)] at otherImage
      obtain ⟨_, supported⟩ :=
        (Substitution.typed_lookup admitted.typed formalOther otherImage).support_exists
      exact admissible_independent admitted formalBound boundImage formalOther otherImage notDepends
        ((supported.hasVar_append_iff _ image).mp occurs)
    · have otherLate := Nat.le_of_not_lt otherEarly
      obtain ⟨_, _, otherKnown⟩ := formalLate otherLate formalOther
      rw [argumentLate otherLate otherImage] at occurs
      have := lateVar otherKnown occurs
      omega
  · have late := Nat.le_of_not_lt early
    have imageEq := argumentLate late boundImage
    simp only [Preterm.var.injEq] at imageEq
    subst imageEq
    by_cases otherEarly : other < formal.length
    · rw [List.getElem?_append_left otherEarly] at formalOther
      rw [List.getElem?_append_left (by omega)] at otherImage
      have := occursBelow (Substitution.typed_lookup admitted.typed formalOther otherImage) occurs
      omega
    · have otherLate := Nat.le_of_not_lt otherEarly
      obtain ⟨otherSort, rfl, otherKnown⟩ := formalLate otherLate formalOther
      rw [argumentLate otherLate otherImage] at occurs
      have := lateVar otherKnown occurs
      exact notDepends (show position = other by omega)

/-! ## Eliminating proved theorems -/

/-- Values beyond the substituted variables do not change a substitution. -/
theorem substitutes_append_values {values : List Preterm} {source result : Preterm}
    (substituted : Preterm.Substitutes (Substitution.ofList values) source result)
    (more : List Preterm) :
    Preterm.Substitutes (Substitution.ofList (values ++ more)) source result := by
  induction substituted with
  | var found =>
      refine .var ?_
      simp only [Substitution.ofList] at found ⊢
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]
      exact found
  | term index => exact .term index
  | app _ _ ihFunction ihArgument => exact .app ihFunction ihArgument

theorem converts_weaken {signature : TermSignature} {definitions : Definition.Signature}
    {context : Context} {left right : Preterm} {sort : Nat}
    (converted : Converts signature definitions context left right sort) (extra : Context) :
    Converts signature definitions (context ++ extra) left right sort := by
  obtain ⟨_, checked⟩ := converted.certificate_exists
  exact (checked.weakenContext extra).derives

theorem derives_weaken {signature : TermSignature} {definitions : Definition.Signature}
    {theorems : TheoremSignature} {context : Context} {hypotheses : List Preterm}
    {expression : Preterm}
    (derived : Kernel.Derives signature definitions theorems context hypotheses expression)
    (extra : Context) :
    Kernel.Derives signature definitions theorems (context ++ extra) hypotheses expression := by
  obtain ⟨_, checked⟩ := derived.certificate_exists
  exact (checked.weakenContext extra).derives

/-- **Eliminating proved theorems, with dummies.** Suppose every entry of `extended` is an entry
of `base`, or is derivable from `base` in its argument context followed by dummy variables of
admitted sorts. Then a derivation from `extended` in a well-formed context is a derivation from
`base` in that context followed by dummy variables of admitted sorts. This generalizes
`Kernel.Derives.replaceTheorems`, whose justifications have no dummies. -/
theorem derives_replaceTheorems {sorts : SortSignature} {signature : TermSignature}
    {definitions : Definition.Signature} {base extended : TheoremSignature}
    (justified : ∀ index declaration, extended index = some declaration →
      base index = some declaration ∨ ∃ dummies, DummySorts sorts dummies ∧
        Kernel.Derives signature definitions base (declaration.arguments ++ dummies.map Binder.bound)
          declaration.hypotheses declaration.conclusion)
    {context : Context} {hypotheses : List Preterm} {expression : Preterm}
    (derived : Kernel.Derives signature definitions extended context hypotheses expression)
    (formed : Context.WellFormed sorts context) :
    ∃ dummies, DummySorts sorts dummies ∧
      Kernel.Derives signature definitions base (context ++ dummies.map Binder.bound)
        hypotheses expression := by
  have general : ∀ extra : Context, Context.WellFormed sorts (context ++ extra) →
      ∃ dummies, DummySorts sorts dummies ∧
        Kernel.Derives signature definitions base (context ++ extra ++ dummies.map Binder.bound)
          hypotheses expression := by
    induction derived using Kernel.Derives.rec
        (motive_2 := fun expressions _ => ∀ extra : Context,
          Context.WellFormed sorts (context ++ extra) → ∃ dummies, DummySorts sorts dummies ∧
            DerivesList signature definitions base (context ++ extra ++ dummies.map Binder.bound)
              hypotheses expressions) with
    | hypothesis member => exact fun _ _ => ⟨[], DummySorts.nil sorts, .hypothesis member⟩
    | conversion converted _ ih =>
        intro extra formedExtra
        obtain ⟨dummies, allowed, derivedLeft⟩ := ih extra formedExtra
        exact ⟨dummies, allowed,
          .conversion (converts_weaken (converts_weaken converted extra) _) derivedLeft⟩
    | @theoremApp index declaration arguments instantiation known instantiated _ ih =>
        intro extra formedExtra
        obtain ⟨dummies, allowed, premises⟩ := ih extra formedExtra
        have instantiatedHere :=
          (instantiated.weakenContext extra).weakenContext (dummies.map Binder.bound)
        rcases justified index declaration known with
          primitive | ⟨schemaDummies, schemaAllowed, schema⟩
        · exact ⟨dummies, allowed, .theoremApp primitive instantiatedHere premises⟩
        · have admitted := admissible_appendDummies instantiatedHere.admissible
            (allowed.wellFormed formedExtra) schemaDummies
          have moved := admitted.derives
            (instantiated.hypotheses.imp fun _ _ substituted =>
              substitutes_append_values substituted _)
            schema (substitutes_append_values instantiated.conclusion _)
          have cut := moved.replaceHypotheses fun premise member =>
            derives_weaken ((derivesList_iff _ _ _ _ _ _).mp premises premise member) _
          refine ⟨dummies ++ schemaDummies, allowed.append schemaAllowed, ?_⟩
          simpa [List.map_append, List.append_assoc] using cut
    | nil => exact ⟨[], DummySorts.nil sorts, .nil⟩
    | cons _ _ ihHead ihTail =>
        rename_i extra formedExtra
        obtain ⟨first, firstAllowed, head⟩ := ihHead extra formedExtra
        obtain ⟨second, secondAllowed, tail⟩ := ihTail (extra ++ first.map Binder.bound)
          (by simpa [List.append_assoc] using firstAllowed.wellFormed formedExtra)
        refine ⟨first ++ second, firstAllowed.append secondAllowed, .cons ?_ ?_⟩
        · simpa [List.map_append, List.append_assoc] using
            derives_weaken head (second.map Binder.bound)
        · simpa [List.map_append, List.append_assoc] using tail
  obtain ⟨dummies, allowed, result⟩ := general [] (by simpa using formed)
  exact ⟨dummies, allowed, by simpa using result⟩

/-! ## Admission runs -/

theorem lookup_cons_of_ne {α : Type} {entries : List (Nat × α)} {index queried : Nat} {entry : α}
    (different : queried ≠ index) :
    ((index, entry) :: entries).lookup queried = entries.lookup queried := by
  have unequal : (queried == index) = false := by simpa using different
  simp only [List.lookup_cons, unequal]

theorem lookup_cons_cases {α : Type} {entries : List (Nat × α)} {index queried : Nat}
    {entry value : α} (found : ((index, entry) :: entries).lookup queried = some value) :
    (queried = index ∧ value = entry) ∨ entries.lookup queried = some value := by
  by_cases same : queried = index
  · subst same
    rw [List.lookup_cons_self] at found
    exact .inl ⟨rfl, (Option.some.inj found).symm⟩
  · rw [lookup_cons_of_ne same] at found
    exact .inr found

/-- A theorem statement is derivable from the table `base` over a theory: in its argument
context followed by dummy variables of sorts the theory admits for dummies, with the theory's
term signature and definitions. -/
def DerivableFrom (base : TheoremSignature) (theory : Theory) (declaration : TheoremDecl) : Prop :=
  ∃ dummies, DummySorts theory.sortSignature dummies ∧
    Kernel.Derives theory.termSignature theory.definitionSignature base
      (declaration.arguments ++ dummies.map Binder.bound) declaration.hypotheses declaration.conclusion

/-- Every entry of the theory's theorem table is an entry of `base` or derivable from `base`. -/
def Justified (base : TheoremSignature) (theory : Theory) : Prop :=
  ∀ index declaration, theory.theoremSignature index = some declaration →
    base index = some declaration ∨ DerivableFrom base theory declaration

theorem DerivableFrom.extend {base : TheoremSignature} {before after : Theory}
    (extension : Theory.Extends before after) {declaration : TheoremDecl}
    (derivable : DerivableFrom base before declaration) : DerivableFrom base after declaration := by
  obtain ⟨dummies, allowed, derived⟩ := derivable
  exact ⟨dummies, allowed.mono extension.sorts,
    derived.extendSignatures extension.terms extension.definitions fun _ _ known => known⟩

theorem justified_empty (base : TheoremSignature) : Justified base {} := by
  intro index declaration found
  cases found

/-- An entry of the theorem table after a step was there before, or is the axiom or theorem that
the step admits. -/
theorem step_entry {before after : Theory} {admission : Admission}
    (step : Theory.Step before admission after) {index : Nat} {declaration : TheoremDecl}
    (found : after.theoremSignature index = some declaration) :
    before.theoremSignature index = some declaration ∨
      admission = .axiomDecl index declaration ∨
      ∃ dummies proof, admission = .theoremDecl index declaration dummies proof := by
  cases step with
  | intro _ =>
      cases admission with
      | axiomDecl added payload =>
          change ((added, payload) :: before.theorems).lookup index = some declaration at found
          rcases lookup_cons_cases found with ⟨rfl, rfl⟩ | old
          · exact .inr (.inl rfl)
          · exact .inl old
      | theoremDecl added payload dummies proof =>
          change ((added, payload) :: before.theorems).lookup index = some declaration at found
          rcases lookup_cons_cases found with ⟨rfl, rfl⟩ | old
          · exact .inr (.inr ⟨dummies, proof, rfl⟩)
          · exact .inl old
      | sort => exact .inl found
      | term => exact .inl found
      | definition => exact .inl found

/-- The theorem a step admits is derivable from `base` when the table before the step is
justified by `base`. -/
theorem Justified.theorem_step {base : TheoremSignature} {before after : Theory} {index : Nat}
    {declaration : TheoremDecl} {dummies : List Nat} {proof : ProofWitness}
    (justified : Justified base before)
    (step : Theory.Step before (.theoremDecl index declaration dummies proof) after) :
    DerivableFrom base after declaration := by
  have authorized : Admission.Authorized before (.theoremDecl index declaration dummies proof) := by
    cases step with
    | intro authorized => exact authorized
  obtain ⟨formed, allowed⟩ : Context.WellFormed before.sortSignature declaration.arguments ∧
      DummySorts before.sortSignature dummies := by
    cases authorized with
    | theoremDecl _ admissible dummySorts _ => exact ⟨admissible.context, dummySorts⟩
  obtain ⟨more, moreAllowed, derived⟩ :=
    derives_replaceTheorems justified step.theorem_justified (allowed.wellFormed formed)
  refine DerivableFrom.extend step.extends ⟨dummies ++ more, allowed.append moreAllowed, ?_⟩
  simpa [Admission.proofContext, List.map_append, List.append_assoc] using derived

theorem Justified.step {base : TheoremSignature} {before after : Theory} {admission : Admission}
    (justified : Justified base before) (step : Theory.Step before admission after)
    (axioms : ∀ index declaration, admission = .axiomDecl index declaration →
      base index = some declaration) :
    Justified base after := by
  intro index declaration found
  rcases step_entry step found with earlier | rfl | ⟨dummies, proof, rfl⟩
  · exact (justified index declaration earlier).imp id (DerivableFrom.extend step.extends)
  · exact .inl (axioms index declaration rfl)
  · exact .inr (justified.theorem_step step)

/-- **Runs justify their theorems.** Along an admission run whose axioms all belong to `base`,
a table justified by `base` stays justified, and every theorem the run admits is derivable from
`base` over the final theory. -/
theorem runs_justified {base : TheoremSignature} {before after : Theory}
    {admissions : List Admission} (runs : Theory.Runs before admissions after) :
    Justified base before →
    (∀ index declaration, Admission.axiomDecl index declaration ∈ admissions →
      base index = some declaration) →
    Justified base after ∧ ∀ index declaration dummies proof,
      Admission.theoremDecl index declaration dummies proof ∈ admissions →
        DerivableFrom base after declaration := by
  induction runs with
  | nil theory => exact fun justified _ => ⟨justified, fun _ _ _ _ member => nomatch member⟩
  | cons step rest ih =>
      intro justified axioms
      have middle := justified.step step fun index declaration same =>
        axioms index declaration (by rw [← same]; exact List.mem_cons_self)
      obtain ⟨final, proved⟩ := ih middle fun index declaration member =>
        axioms index declaration (List.mem_cons_of_mem _ member)
      refine ⟨final, fun index declaration dummies proof member => ?_⟩
      rcases List.mem_cons.mp member with same | later
      · subst same
        exact (justified.theorem_step step).extend rest.extends
      · exact proved index declaration dummies proof later

/-- Each admission of a run is inserted into a theory that the final theory extends. -/
theorem runs_inserted {before after : Theory} {admissions : List Admission}
    (runs : Theory.Runs before admissions after) {admission : Admission} :
    admission ∈ admissions → ∃ middle, Theory.Extends (admission.insert middle) after := by
  induction runs with
  | nil theory => exact fun member => nomatch member
  | cons step rest ih =>
      intro member
      rcases List.mem_cons.mp member with rfl | later
      · cases step with
        | intro _ => exact ⟨_, rest.extends⟩
      · exact ih later

theorem runs_axiom_retained {before after : Theory} {admissions : List Admission}
    (runs : Theory.Runs before admissions after) {index : Nat} {declaration : TheoremDecl}
    (member : Admission.axiomDecl index declaration ∈ admissions) :
    after.theoremSignature index = some declaration := by
  obtain ⟨_, extension⟩ := runs_inserted runs member
  exact extension.theorems _ _ (by simp [Admission.insert, Theory.theoremSignature])

theorem runs_sort_retained {before after : Theory} {admissions : List Admission}
    (runs : Theory.Runs before admissions after) {index : Nat} {info : SortInfo}
    (member : Admission.sort index info ∈ admissions) : after.sortSignature index = some info := by
  obtain ⟨_, extension⟩ := runs_inserted runs member
  exact extension.sorts _ _ (by simp [Admission.insert, Theory.sortSignature])

theorem runs_definition_retained {before after : Theory} {admissions : List Admission}
    (runs : Theory.Runs before admissions after) {index : Nat} {declaration : TermDecl}
    {body : Definition.Body} (member : Admission.definition index declaration body ∈ admissions) :
    after.termSignature index = some declaration ∧ after.definitionSignature index = some body := by
  obtain ⟨_, extension⟩ := runs_inserted runs member
  exact ⟨extension.terms _ _ (by simp [Admission.insert, Theory.termSignature]),
    extension.definitions _ _ (by simp [Admission.insert, Theory.definitionSignature])⟩

/-- A sort after an insertion was there before, or is the inserted sort. -/
theorem insert_sort {before : Theory} {admission : Admission} {index : Nat} {info : SortInfo}
    (found : (admission.insert before).sortSignature index = some info) :
    before.sortSignature index = some info ∨ admission = .sort index info := by
  cases admission with
  | sort added stored =>
      change ((added, stored) :: before.sorts).lookup index = some info at found
      rcases lookup_cons_cases found with ⟨rfl, rfl⟩ | old
      · exact .inr rfl
      · exact .inl old
  | term => exact .inl found
  | definition => exact .inl found
  | axiomDecl => exact .inl found
  | theoremDecl => exact .inl found

/-- A term after an insertion was there before, or is the inserted primitive term or
definition. -/
theorem insert_term {before : Theory} {admission : Admission} {index : Nat}
    {declaration : TermDecl}
    (found : (admission.insert before).termSignature index = some declaration) :
    before.termSignature index = some declaration ∨ admission = .term index declaration ∨
      ∃ body, admission = .definition index declaration body := by
  cases admission with
  | term added stored =>
      change ((added, stored) :: before.terms).lookup index = some declaration at found
      rcases lookup_cons_cases found with ⟨rfl, rfl⟩ | old
      · exact .inr (.inl rfl)
      · exact .inl old
  | definition added stored body =>
      change ((added, stored) :: before.terms).lookup index = some declaration at found
      rcases lookup_cons_cases found with ⟨rfl, rfl⟩ | old
      · exact .inr (.inr ⟨body, rfl⟩)
      · exact .inl old
  | sort => exact .inl found
  | axiomDecl => exact .inl found
  | theoremDecl => exact .inl found

/-- Every sort of the final theory of a run was there at the start or is admitted by the run. -/
theorem runs_sort_source {before after : Theory} {admissions : List Admission}
    (runs : Theory.Runs before admissions after) {index : Nat} {info : SortInfo} :
    after.sortSignature index = some info →
      before.sortSignature index = some info ∨ Admission.sort index info ∈ admissions := by
  induction runs with
  | nil theory => exact .inl
  | cons step rest ih =>
      intro found
      rcases ih found with earlier | later
      · cases step with
        | intro _ =>
            rcases insert_sort earlier with old | rfl
            · exact .inl old
            · exact .inr List.mem_cons_self
      · exact .inr (List.mem_cons_of_mem _ later)

/-- Every term of the final theory of a run was there at the start, or is admitted by the run as
a primitive term or as a definition. -/
theorem runs_term_source {before after : Theory} {admissions : List Admission}
    (runs : Theory.Runs before admissions after) {index : Nat} {declaration : TermDecl} :
    after.termSignature index = some declaration →
      before.termSignature index = some declaration ∨ Admission.term index declaration ∈ admissions ∨
        ∃ body, Admission.definition index declaration body ∈ admissions := by
  induction runs with
  | nil theory => exact .inl
  | cons step rest ih =>
      intro found
      rcases ih found with earlier | later | ⟨body, later⟩
      · cases step with
        | intro _ =>
            rcases insert_term earlier with old | rfl | ⟨body, rfl⟩
            · exact .inl old
            · exact .inr (.inl List.mem_cons_self)
            · exact .inr (.inr ⟨body, List.mem_cons_self⟩)
      · exact .inr (.inl (List.mem_cons_of_mem _ later))
      · exact .inr (.inr ⟨body, List.mem_cons_of_mem _ later⟩)

/-- A step never gives a definition to a name that is already a term: a definition must be
fresh among the terms. -/
theorem step_definition_none {before after : Theory} {admission : Admission}
    (step : Theory.Step before admission after) {index : Nat} {declaration : TermDecl}
    (declared : before.termSignature index = some declaration)
    (undefined : before.definitionSignature index = none) :
    after.definitionSignature index = none := by
  cases step with
  | intro authorized =>
      cases authorized with
      | @definition added _ _ fresh _ _ _ =>
          have different : index ≠ added := by
            rintro rfl
            rw [declared] at fresh
            cases fresh
          change ((added, _) :: before.definitions).lookup index = none
          rw [lookup_cons_of_ne different]
          exact undefined
      | sort _ => exact undefined
      | term _ _ => exact undefined
      | axiomDecl _ _ => exact undefined
      | theoremDecl _ _ _ _ => exact undefined

theorem runs_definition_stays_none {before after : Theory} {admissions : List Admission}
    (runs : Theory.Runs before admissions after) {index : Nat} {declaration : TermDecl} :
    before.termSignature index = some declaration → before.definitionSignature index = none →
      after.definitionSignature index = none := by
  induction runs with
  | nil theory => exact fun _ undefined => undefined
  | cons step rest ih =>
      exact fun declared undefined =>
        ih (step.extends.terms _ _ declared) (step_definition_none step declared undefined)

/-- A primitive term admitted along a run from a well-formed theory is a term of the final
theory, and has no definition there. -/
theorem runs_primitive {before after : Theory} {admissions : List Admission}
    (runs : Theory.Runs before admissions after) {index : Nat} {declaration : TermDecl} :
    before.WellFormed → Admission.term index declaration ∈ admissions →
      after.termSignature index = some declaration ∧ after.definitionSignature index = none := by
  induction runs with
  | nil theory => exact fun _ member => nomatch member
  | @cons start middle finish head tail step rest ih =>
      intro valid member
      rcases List.mem_cons.mp member with rfl | later
      · cases step with
        | intro authorized =>
            have fresh : start.termSignature index = none := by
              cases authorized with
              | term fresh _ => exact fresh
            have undefined : start.definitionSignature index = none := by
              cases defined : start.definitionSignature index with
              | none => rfl
              | some body =>
                  obtain ⟨_, declared, _⟩ := valid.definitions index body defined
                  rw [fresh] at declared
                  cases declared
            have inserted : ((Admission.term index declaration).insert start).termSignature index =
                some declaration := by
              simp [Admission.insert, Theory.termSignature]
            exact ⟨rest.extends.terms _ _ inserted,
              runs_definition_stays_none rest inserted undefined⟩
      · exact ih (step.wellFormed valid) later

/-! ## The specification's axioms -/

/-- **The axiom-only table**: the theorem table of the specification's axioms; it has no
proved theorem. -/
def axiomTable (specification : List SpecificationEntry) : TheoremSignature :=
  fun index => (specificationAxioms specification).lookup index

theorem mem_declarationAxioms {declarations : List ProofDeclaration} {index : Nat}
    {declaration : TheoremDecl} :
    (index, declaration) ∈ declarationAxioms declarations ↔
      Admission.axiomDecl index declaration ∈ declarations.map ProofDeclaration.admission := by
  induction declarations with
  | nil => simp [declarationAxioms]
  | cons head tail ih =>
      rcases head with ⟨admission, isLocal⟩
      cases admission <;> simp [declarationAxioms, ih]

theorem lookup_of_agrees {α : Type} {entries : List (Nat × α)} {table : Nat → Option α}
    (agrees : ∀ entry ∈ entries, table entry.1 = some entry.2) {index : Nat} {value : α}
    (member : (index, value) ∈ entries) : entries.lookup index = some value := by
  induction entries with
  | nil => cases member
  | cons head tail ih =>
      obtain ⟨key, stored⟩ := head
      by_cases same : index = key
      · subst same
        rw [List.lookup_cons_self]
        have first : table index = some stored := agrees (index, stored) List.mem_cons_self
        have second : table index = some value := agrees (index, value) member
        rw [first] at second
        exact second
      · rw [lookup_cons_of_ne same]
        rcases List.mem_cons.mp member with equal | later
        · exact absurd (Prod.mk.inj equal).1 same
        · exact ih (fun entry inTail => agrees entry (List.mem_cons_of_mem _ inTail)) later

theorem mem_of_lookup {α : Type} {entries : List (Nat × α)} {index : Nat} {value : α}
    (found : entries.lookup index = some value) : (index, value) ∈ entries := by
  obtain ⟨first, second, rfl, _⟩ := List.lookup_eq_some_iff.mp found
  simp

/-- The axioms of an accepted proof file are exactly its specification's, in order. -/
theorem axioms_exact_of_accepted {specification : List SpecificationEntry}
    {declarations : List ProofDeclaration} {theory : Theory}
    (accepted : verify? specification declarations = some theory) :
    declarationAxioms declarations = specificationAxioms specification := by
  simpa [specificationAxioms] using ((verify_eq_some_iff _ _ _).mp accepted).axioms.symm

/-- The axioms of an accepted proof file are entries of the specification's axiom table. -/
theorem axiomTable_of_accepted {specification : List SpecificationEntry}
    {declarations : List ProofDeclaration} {theory : Theory}
    (accepted : verify? specification declarations = some theory) (index : Nat)
    (declaration : TheoremDecl)
    (member : Admission.axiomDecl index declaration ∈ declarations.map ProofDeclaration.admission) :
    axiomTable specification index = some declaration := by
  have runs := ((verify_eq_some_iff _ _ _).mp accepted).theory_run
  show (specificationAxioms specification).lookup index = some declaration
  rw [← axioms_exact_of_accepted accepted]
  refine lookup_of_agrees (table := theory.theoremSignature) ?_ (mem_declarationAxioms.mpr member)
  rintro ⟨key, stored⟩ entry
  exact runs_axiom_retained runs (mem_declarationAxioms.mp entry)

/-- The specification's axioms are in the final table of an accepted file. -/
theorem axiom_retained_of_accepted {specification : List SpecificationEntry}
    {declarations : List ProofDeclaration} {theory : Theory}
    (accepted : verify? specification declarations = some theory) {index : Nat}
    {declaration : TheoremDecl} (found : axiomTable specification index = some declaration) :
    theory.theoremSignature index = some declaration := by
  have listed : (specificationAxioms specification).lookup index = some declaration := found
  have member := mem_of_lookup listed
  rw [← axioms_exact_of_accepted accepted] at member
  exact runs_axiom_retained ((verify_eq_some_iff _ _ _).mp accepted).theory_run
    (mem_declarationAxioms.mp member)

/-- The final table of an accepted file is justified by the specification's axioms, and what
the file proves is derivable from them. -/
theorem justified_of_accepted {specification : List SpecificationEntry}
    {declarations : List ProofDeclaration} {theory : Theory}
    (accepted : verify? specification declarations = some theory) :
    Justified (axiomTable specification) theory ∧ ∀ index declaration dummies proof,
      Admission.theoremDecl index declaration dummies proof ∈
          declarations.map ProofDeclaration.admission →
        DerivableFrom (axiomTable specification) theory declaration :=
  runs_justified ((verify_eq_some_iff _ _ _).mp accepted).theory_run (justified_empty _)
    (axiomTable_of_accepted accepted)

/-! ## Consuming the specification -/

/-- A specification entry is consumed by a matching public declaration, or is still pending. -/
theorem step_pending {before after : SpecificationAdmission.State}
    {declaration : ProofDeclaration} (step : SpecificationAdmission.Step before declaration after) :
    before.pending = after.pending ∨ ∃ entry : SpecificationEntry,
      entry.Matches declaration.admission ∧ before.pending = entry :: after.pending := by
  cases step with
  | auxiliary _ _ => exact .inl rfl
  | publicDecl matched _ => exact .inr ⟨_, matched, rfl⟩

/-- Every pending entry is consumed along a run by a declaration that matches it, or is still
pending at the end. -/
theorem runs_consumes {before after : SpecificationAdmission.State}
    {declarations : List ProofDeclaration}
    (runs : SpecificationAdmission.Runs before declarations after) {entry : SpecificationEntry} :
    entry ∈ before.pending → entry ∈ after.pending ∨
      ∃ declaration ∈ declarations, entry.Matches declaration.admission := by
  induction runs with
  | nil state => exact .inl
  | @cons start middle finish head tail step _ ih =>
      intro pending
      have later : entry ∈ middle.pending → entry ∈ finish.pending ∨
          ∃ declaration ∈ head :: tail, entry.Matches declaration.admission :=
        fun inMiddle => (ih inMiddle).imp id fun ⟨declaration, member, matched⟩ =>
          ⟨declaration, List.mem_cons_of_mem _ member, matched⟩
      rcases step_pending step with same | ⟨consumed, matched, split⟩
      · exact later (by rw [← same]; exact pending)
      · rw [split] at pending
        rcases List.mem_cons.mp pending with rfl | inMiddle
        · exact .inr ⟨head, List.mem_cons_self, matched⟩
        · exact later inMiddle

/-- Every declaration of a run is auxiliary, or matches an entry that was pending at the start. -/
theorem runs_provenance {before after : SpecificationAdmission.State}
    {declarations : List ProofDeclaration}
    (runs : SpecificationAdmission.Runs before declarations after) {declaration : ProofDeclaration} :
    declaration ∈ declarations → ProofDeclaration.Auxiliary declaration.admission ∨
      ∃ entry ∈ before.pending, SpecificationEntry.Matches entry declaration.admission := by
  induction runs with
  | nil state => exact fun member => nomatch member
  | @cons start middle finish head tail step _ ih =>
      intro member
      rcases List.mem_cons.mp member with rfl | later
      · cases step with
        | auxiliary auxiliary _ => exact .inl auxiliary
        | publicDecl matched _ => exact .inr ⟨_, List.mem_cons_self, matched⟩
      · rcases ih later with auxiliary | ⟨entry, pending, matched⟩
        · exact .inl auxiliary
        · refine .inr ⟨entry, ?_, matched⟩
          rcases step_pending step with same | ⟨consumed, _, split⟩
          · rw [same]; exact pending
          · rw [split]; exact List.mem_cons_of_mem _ pending

/-! ## The file-level de Bruijn criterion -/

/-- **The file-level de Bruijn criterion for MM0.** If `verify?` accepts a proof file against a
specification, every theorem the specification states is derivable from the specification's
axioms alone, over the final term signature and definitions, in its argument context followed by
dummy variables of sorts that are declared, neither strict nor free: the context in which MM0
checks the theorem's proof. -/
theorem theorem_derivable_of_accepted {specification : List SpecificationEntry}
    {declarations : List ProofDeclaration} {theory : Theory}
    (accepted : verify? specification declarations = some theory) {index : Nat}
    {declaration : TheoremDecl}
    (stated : SpecificationEntry.theoremDecl index declaration ∈ specification) :
    ∃ dummies, DummySorts theory.sortSignature dummies ∧
      Kernel.Derives theory.termSignature theory.definitionSignature (axiomTable specification)
        (declaration.arguments ++ dummies.map Binder.bound)
        declaration.hypotheses declaration.conclusion := by
  rcases runs_consumes ((verify_eq_some_iff _ _ _).mp accepted) stated with
    remaining | ⟨⟨admission, _⟩, member, paired⟩
  · exact nomatch remaining
  · cases paired with
    | theoremDecl _ _ dummies proof =>
        exact (justified_of_accepted accepted).2 index declaration dummies proof
          (List.mem_map.mpr ⟨_, member, rfl⟩)

/-- Every theorem of an accepted proof file, public or local, is derivable from the
specification's axioms. A local theorem is not a statement of the specification. -/
theorem proof_derivable_of_accepted {specification : List SpecificationEntry}
    {declarations : List ProofDeclaration} {theory : Theory}
    (accepted : verify? specification declarations = some theory) {index : Nat}
    {declaration : TheoremDecl} {dummies : List Nat} {proof : ProofWitness} {isLocal : Bool}
    (proved : (⟨.theoremDecl index declaration dummies proof, isLocal⟩ : ProofDeclaration) ∈
      declarations) :
    DerivableFrom (axiomTable specification) theory declaration :=
  (justified_of_accepted accepted).2 index declaration dummies proof
    (List.mem_map.mpr ⟨_, proved, rfl⟩)

/-- **Conservativity.** Over an accepted file, derivability from the final table, axioms and
proved theorems together, agrees with derivability from the specification's axioms alone, in any
well-formed context followed by dummy variables. -/
theorem conservative_iff_of_accepted {specification : List SpecificationEntry}
    {declarations : List ProofDeclaration} {theory : Theory}
    (accepted : verify? specification declarations = some theory) {context : Context}
    (formed : Context.WellFormed theory.sortSignature context) {hypotheses : List Preterm}
    {expression : Preterm} :
    (∃ dummies, DummySorts theory.sortSignature dummies ∧
      Kernel.Derives theory.termSignature theory.definitionSignature theory.theoremSignature
        (context ++ dummies.map Binder.bound) hypotheses expression) ↔
    (∃ dummies, DummySorts theory.sortSignature dummies ∧
      Kernel.Derives theory.termSignature theory.definitionSignature (axiomTable specification)
        (context ++ dummies.map Binder.bound) hypotheses expression) := by
  constructor
  · rintro ⟨dummies, allowed, derived⟩
    obtain ⟨more, moreAllowed, result⟩ := derives_replaceTheorems (justified_of_accepted accepted).1
      derived (allowed.wellFormed formed)
    exact ⟨dummies ++ more, allowed.append moreAllowed,
      by simpa [List.map_append, List.append_assoc] using result⟩
  · rintro ⟨dummies, allowed, derived⟩
    exact ⟨dummies, allowed, derived.extendSignatures (fun _ _ known => known)
      (fun _ _ known => known) fun _ _ found => axiom_retained_of_accepted accepted found⟩

/-! ## In the judgment signature of MM0's rules -/

/-- The proof scope of a theorem statement over the specification's axioms alone: the final term
signature and definitions, the axiom table, the statement's arguments followed by `dummies`, and
the statement's hypotheses. -/
def axiomScope (specification : List SpecificationEntry) (theory : Theory)
    (declaration : TheoremDecl) (dummies : List Nat) : BorrowedProofCursor.Scope where
  signature := theory.termSignature
  definitions := theory.definitionSignature
  theorems := axiomTable specification
  context := declaration.arguments ++ dummies.map Binder.bound
  hypotheses := declaration.hypotheses

/-- **The criterion as provability.** Every theorem of an accepted specification is provable in
the judgment signature of MM0's three rules (hypothesis, theorem application, conversion) at
the axiom-only scope. -/
theorem theorem_provable_of_accepted {specification : List SpecificationEntry}
    {declarations : List ProofDeclaration} {theory : Theory}
    (accepted : verify? specification declarations = some theory) {index : Nat}
    {declaration : TheoremDecl}
    (stated : SpecificationEntry.theoremDecl index declaration ∈ specification) :
    ∃ dummies, DummySorts theory.sortSignature dummies ∧
      (signature (axiomScope specification theory declaration dummies)).Provable
        declaration.conclusion := by
  obtain ⟨dummies, allowed, derived⟩ := theorem_derivable_of_accepted accepted stated
  exact ⟨dummies, allowed, (provable_iff _ _).mpr derived⟩

/-! ## The proof-file checker -/

/-- A **definitional extension** of a specification: a well-formed theory whose sorts and
primitive terms (terms without a definition) are exactly those the specification declares, and
which has each definition the specification declares, with the declared body whenever the
specification supplies one. Its other terms are definitions. -/
structure DefinitionalExtension (specification : List SpecificationEntry) (theory : Theory) :
    Prop where
  wellFormed : theory.WellFormed
  sorts : ∀ index info,
    theory.sortSignature index = some info ↔ SpecificationEntry.sort index info ∈ specification
  primitives : ∀ index declaration,
    (theory.termSignature index = some declaration ∧ theory.definitionSignature index = none) ↔
      SpecificationEntry.term index declaration ∈ specification
  definitions : ∀ index declaration body,
    SpecificationEntry.definition index declaration body ∈ specification →
      theory.termSignature index = some declaration ∧ ∃ actual,
        theory.definitionSignature index = some actual ∧ (body = none ∨ body = some actual)

/-- The final theory of an accepted proof file is a definitional extension of its
specification: a proof file declares no sort, primitive term or axiom of its own. -/
theorem definitionalExtension_of_accepted {specification : List SpecificationEntry}
    {declarations : List ProofDeclaration} {theory : Theory}
    (accepted : verify? specification declarations = some theory) :
    DefinitionalExtension specification theory := by
  have runs := (verify_eq_some_iff _ _ _).mp accepted
  have theoryRuns : Theory.Runs {} (declarations.map ProofDeclaration.admission) theory :=
    runs.theory_run
  have provenance : ∀ admission ∈ declarations.map ProofDeclaration.admission,
      ProofDeclaration.Auxiliary admission ∨
        ∃ entry ∈ specification, SpecificationEntry.Matches entry admission := by
    intro admission member
    obtain ⟨declaration, inFile, rfl⟩ := List.mem_map.mp member
    exact runs_provenance runs inFile
  have consumed : ∀ entry ∈ specification, ∃ admission ∈ declarations.map ProofDeclaration.admission,
      SpecificationEntry.Matches entry admission := by
    intro entry stated
    rcases runs_consumes runs stated with remaining | ⟨declaration, inFile, paired⟩
    · exact nomatch remaining
    · exact ⟨_, List.mem_map.mpr ⟨declaration, inFile, rfl⟩, paired⟩
  refine ⟨theoryRuns.wellFormed Theory.empty_wellFormed, fun index info => ⟨?_, ?_⟩,
    fun index declaration => ⟨?_, ?_⟩, ?_⟩
  · intro found
    rcases runs_sort_source theoryRuns found with empty | member
    · cases empty
    · rcases provenance _ member with auxiliary | ⟨entry, stated, paired⟩
      · cases auxiliary
      · cases paired
        exact stated
  · intro stated
    obtain ⟨_, member, paired⟩ := consumed _ stated
    cases paired
    exact runs_sort_retained theoryRuns member
  · rintro ⟨found, undefined⟩
    rcases runs_term_source theoryRuns found with empty | member | ⟨body, member⟩
    · cases empty
    · rcases provenance _ member with auxiliary | ⟨entry, stated, paired⟩
      · cases auxiliary
      · cases paired
        exact stated
    · rw [(runs_definition_retained theoryRuns member).2] at undefined
      cases undefined
  · intro stated
    obtain ⟨_, member, paired⟩ := consumed _ stated
    cases paired
    exact runs_primitive theoryRuns Theory.empty_wellFormed member
  · intro index declaration body stated
    obtain ⟨_, member, paired⟩ := consumed _ stated
    cases paired with
    | definition _ _ _ actual agrees =>
        obtain ⟨declared, defined⟩ := runs_definition_retained theoryRuns member
        exact ⟨declared, actual, defined, agrees⟩

/-- **What a specification claims**: some definitional extension of it derives every theorem the
specification states from the specification's axioms alone, in the theorem's arguments followed
by dummy variables of admitted sorts. -/
def Meaning (specification : List SpecificationEntry) : Prop :=
  ∃ theory, DefinitionalExtension specification theory ∧
    ∀ index declaration, SpecificationEntry.theoremDecl index declaration ∈ specification →
      DerivableFrom (axiomTable specification) theory declaration

/-- MM0's checker for whole proof files, on MM0's own artifacts: the claim is a specification,
the certificate a proof file of resolved declarations, and acceptance is `verify?`. -/
def checker : Checker (List SpecificationEntry) (List ProofDeclaration) where
  check specification declarations := (verify? specification declarations).isSome

/-- **Soundness of the proof-file checker.** Whenever `verify?` accepts a proof file against a
specification, the specification holds: the final theory is a definitional extension of it in
which every stated theorem is derivable from the specification's axioms alone. Completeness, that
every specification which holds has an accepted proof file, is not proved. -/
theorem checker_sound : checker.Sound Meaning := by
  intro specification declarations accepted
  obtain ⟨theory, success⟩ := Option.isSome_iff_exists.mp accepted
  exact ⟨theory, definitionalExtension_of_accepted success,
    fun _ _ stated => theorem_derivable_of_accepted success stated⟩

/-! ## Controls -/

namespace Controls

/-- The kernel's specification control is accepted: axiom `10` and theorem `11` both state
`.term 7`, and the proof file proves `11` through the local theorem `20` and the local
definition `9`. -/
theorem control_accepted :
    checker.check SpecificationControls.specification SpecificationControls.declarations = true :=
  SpecificationControls.complete_specification_with_auxiliaries_accepts

/-- So the control specification holds. -/
theorem control_holds : Meaning SpecificationControls.specification :=
  checker_sound _ _ control_accepted

/-- Its axiom table holds the axiom and neither proved theorem. -/
theorem control_axiomTable :
    axiomTable SpecificationControls.specification 10 = some SpecificationControls.claim ∧
      axiomTable SpecificationControls.specification 11 = none ∧
      axiomTable SpecificationControls.specification 20 = none := ⟨rfl, rfl, rfl⟩

/-- The theorem of the control is provable in the signature of MM0's rules at the axiom-only
scope. -/
theorem control_theorem_from_axiom : ∃ theory,
    verify? SpecificationControls.specification SpecificationControls.declarations = some theory ∧
    ∃ dummies, DummySorts theory.sortSignature dummies ∧
      (signature (axiomScope SpecificationControls.specification theory
        SpecificationControls.claim dummies)).Provable (.term 7) := by
  obtain ⟨theory, accepted⟩ := Option.isSome_iff_exists.mp control_accepted
  exact ⟨theory, accepted, theorem_provable_of_accepted accepted
    (index := 11) (by simp [SpecificationControls.specification])⟩

/-- The control's proof file with the proof of the public theorem `11` replaced by a citation
of that same theorem `11`. -/
def circularDeclarations : List ProofDeclaration := SpecificationControls.initialDeclarations ++
  [⟨.definition 9 ⟨[], 0, ∅⟩ ⟨[], .term 7⟩, true⟩,
    ⟨.theoremDecl 20 SpecificationControls.claim [] (.theoremApp 10 [] []), true⟩,
    ⟨.theoremDecl 11 SpecificationControls.claim [] (.theoremApp 11 [] []), false⟩]

/-- It is refused: theorem `11` is not in the table against which its own proof is checked. -/
theorem circular_refused :
    verify? SpecificationControls.specification circularDeclarations = none := by
  decide +kernel

theorem circular_checker_refused :
    checker.check SpecificationControls.specification circularDeclarations = false :=
  congrArg Option.isSome circular_refused

/-- An axiom over a bound variable of sort `1`: `⊢ .term 7` for every `x`. -/
def boundAxiom : TheoremDecl := ⟨[.bound 1], [], .term 7⟩

/-- A provable sort `0`, a sort `1` of bound variables, a constant `.term 7` of sort `0`,
the axiom `boundAxiom`, and the closed theorem `⊢ .term 7`. -/
def dummySpecification : List SpecificationEntry :=
  [.sort 0 { provable := true }, .sort 1 {}, .term 7 ⟨[], 0, ∅⟩,
    .axiomDecl 10 boundAxiom, .theoremDecl 11 SpecificationControls.claim]

def dummyPrefix : List ProofDeclaration :=
  [⟨.sort 0 { provable := true }, false⟩, ⟨.sort 1 {}, false⟩, ⟨.term 7 ⟨[], 0, ∅⟩, false⟩,
    ⟨.axiomDecl 10 boundAxiom, false⟩]

/-- The proof of `⊢ .term 7` declares one dummy of sort `1` and instantiates the axiom with it. -/
def dummyDeclarations : List ProofDeclaration :=
  dummyPrefix ++
    [⟨.theoremDecl 11 SpecificationControls.claim [1] (.theoremApp 10 [.var 0] []), false⟩]

theorem dummy_file_accepted : checker.check dummySpecification dummyDeclarations = true := by
  decide +kernel

/-- Without its dummy the same proof is refused: `.var 0` is not in the empty context. -/
theorem undeclared_dummy_refused :
    verify? dummySpecification (dummyPrefix ++
      [⟨.theoremDecl 11 SpecificationControls.claim [] (.theoremApp 10 [.var 0] []), false⟩]) =
      none := by
  decide +kernel

theorem dummy_axiomTable_entry {index : Nat} {declaration : TheoremDecl}
    (found : axiomTable dummySpecification index = some declaration) : declaration = boundAxiom := by
  have listed : [(10, boundAxiom)].lookup index = some declaration := found
  rcases lookup_cons_cases listed with ⟨_, rfl⟩ | rest
  · rfl
  · cases rest

/-- In the empty context nothing is derivable from the axiom table of `dummySpecification`:
its axiom's bound argument needs a bound variable, the empty context has none, and there are
no hypotheses. -/
theorem no_derivation_without_dummies (signature : TermSignature)
    (definitions : Definition.Signature) (expression : Preterm) :
    ¬ Kernel.Derives signature definitions (axiomTable dummySpecification) [] [] expression := by
  intro derived
  induction derived using Kernel.Derives.rec
      (motive_2 := fun expressions _ => ∀ value ∈ expressions, False) with
  | hypothesis member => exact nomatch member
  | theoremApp known instantiated _ _ =>
      have same := dummy_axiomTable_entry known
      subst same
      have typed := instantiated.admissible.typed
      cases typed with
      | cons fits _ =>
          cases fits with
          | bound lookup => simp at lookup
  | conversion _ _ ih => exact ih
  | nil => rename_i member; exact nomatch member
  | cons _ _ ihHead ihTail =>
      rename_i member
      rcases List.mem_cons.mp member with rfl | member
      · exact ihHead
      · exact ihTail _ member

/-- With one dummy of sort `1` the theorem is derivable from the axiom. -/
theorem dummy_theorem_from_axiom : ∃ theory,
    verify? dummySpecification dummyDeclarations = some theory ∧
    ∃ dummies, DummySorts theory.sortSignature dummies ∧
      Kernel.Derives theory.termSignature theory.definitionSignature (axiomTable dummySpecification)
        (dummies.map Binder.bound) [] (.term 7) := by
  obtain ⟨theory, accepted⟩ := Option.isSome_iff_exists.mp dummy_file_accepted
  exact ⟨theory, accepted, theorem_derivable_of_accepted accepted (index := 11)
    (declaration := SpecificationControls.claim) (by simp [dummySpecification])⟩

/-- **The dummy-free strengthening is false.** Some accepted specification has a theorem that is
not derivable from its axioms in its argument context alone. -/
theorem dummies_needed : ¬ ∀ (specification : List SpecificationEntry)
    (declarations : List ProofDeclaration) (theory : Theory),
    verify? specification declarations = some theory →
    ∀ index declaration, SpecificationEntry.theoremDecl index declaration ∈ specification →
      Kernel.Derives theory.termSignature theory.definitionSignature (axiomTable specification)
        declaration.arguments declaration.hypotheses declaration.conclusion := by
  intro strengthened
  obtain ⟨theory, accepted⟩ := Option.isSome_iff_exists.mp dummy_file_accepted
  exact no_derivation_without_dummies _ _ _ (strengthened _ _ theory accepted 11
    SpecificationControls.claim (by simp [dummySpecification]))

/-- A specification whose theorem rests on no axiom. -/
def axiomFreeSpecification : List SpecificationEntry :=
  [.sort 0 { provable := true }, .term 7 ⟨[], 0, ∅⟩, .theoremDecl 11 SpecificationControls.claim]

/-- **It does not hold**: its theorem would be derivable with no axioms and no hypotheses, and
nothing is. -/
theorem axiomFree_fails : ¬ Meaning axiomFreeSpecification := by
  rintro ⟨theory, _, derivable⟩
  obtain ⟨_, _, derived⟩ := derivable 11 SpecificationControls.claim
    (by simp [axiomFreeSpecification])
  have empty : axiomTable axiomFreeSpecification = fun _ => none := rfl
  rw [empty] at derived
  exact no_derivation_without_hypotheses_or_theorems _ _ _ _ derived

/-- So the checker refuses every proof file for it. -/
theorem axiomFree_refuses_every_file (declarations : List ProofDeclaration) :
    verify? axiomFreeSpecification declarations = none := by
  cases accepted : verify? axiomFreeSpecification declarations with
  | none => rfl
  | some _ =>
      exact absurd (checker_sound _ declarations
        (show (verify? axiomFreeSpecification declarations).isSome = true by rw [accepted]; rfl))
        axiomFree_fails

/-- A proof file that adds the axiom it needs declares axioms the specification does not. -/
def addedAxiomDeclarations : List ProofDeclaration :=
  [⟨.sort 0 { provable := true }, false⟩, ⟨.term 7 ⟨[], 0, ∅⟩, false⟩,
    ⟨.axiomDecl 10 SpecificationControls.claim, false⟩,
    ⟨.theoremDecl 11 SpecificationControls.claim [] (.theoremApp 10 [] []), false⟩]

theorem added_axiom_differs :
    declarationAxioms addedAxiomDeclarations ≠ specificationAxioms axiomFreeSpecification := by
  intro same
  have listed : [(10, SpecificationControls.claim)] = ([] : List (Nat × TheoremDecl)) := same
  cases listed

/-- It is refused: an accepted file's axioms are exactly its specification's. -/
theorem added_axiom_refused : verify? axiomFreeSpecification addedAxiomDeclarations = none := by
  cases accepted : verify? axiomFreeSpecification addedAxiomDeclarations with
  | none => rfl
  | some _ => exact absurd (axioms_exact_of_accepted accepted) added_axiom_differs

end Controls

end Mettapedia.Logic.TierZero.Certification.Systems.MM0.ProofFile
