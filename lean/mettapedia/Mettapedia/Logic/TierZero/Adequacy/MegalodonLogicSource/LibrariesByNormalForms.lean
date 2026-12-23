module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.CheckerByNormalForms
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.ComputedReadings
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Developments

/-!
# Libraries for the checker that compares normal forms

A library is an environment of the kernel: constants, definitions and known theorems. The checker of the core that
derives its equations takes all of these lines as hypotheses (`Developments`), also the definitions, which are
equations. The program that compares normal forms needs no definitions among its hypotheses, because the kernel's
normalizer unfolds them. Its hypotheses are known theorems. A proof cites them by name, each with simple types for its
type variables, and `propositions?` computes what they say.

`accepts_iff_approvedWithCitations`: **for every environment that the kernel admits, it accepts a sequent exactly when
the program approves a proof of it from the propositions of some citations.** The program is the checker that is
computed from the core, and the constants of the environment are further names in its terms.

In the examples a known theorem is used at two types (`nonempty_both_approved`). Without it every proof that `Set` has
an element is refused (`nonempty_refused`). A definition is unfolded, and it is no hypothesis (`definition_unfolded`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.Megalodon MathdataKernel
open JudgmentsWithProofs (ClosedJudgment Lines everywhere withRelated approvesByComparison)
open FamilyFormation (Instances DerivesWith)
open GuardedPremises (Query)

variable {d : Nat} {environment : Environment}

/-! ## Known theorems -/

/-- The lines of an environment that are theorems. The others are definitions. -/
def TheoremLine (environment : Environment) (d : Nat) (j : ClosedJudgment Judged (frame environment d)) : Prop :=
  ∃ k, Line environment d («theorem» k) ∧ «theorem» k = j

theorem exists_theoremLines : ∀ {used : List (ClosedJudgment Judged (frame environment d))},
    (∀ j ∈ used, TheoremLine environment d j) → ∃ ks : List (T (frame environment d) [] prop),
      (∀ k ∈ ks, Line environment d («theorem» k)) ∧ used = ks.map «theorem»
  | [], _ => ⟨[], (fun _ mem => nomatch mem), rfl⟩
  | _ :: _, all => by
      obtain ⟨k, line, rfl⟩ := all _ List.mem_cons_self
      obtain ⟨ks, lines, rfl⟩ := exists_theoremLines fun j mem => all j (List.mem_cons_of_mem _ mem)
      exact ⟨k :: ks, List.forall_mem_cons.mpr ⟨line, lines⟩, rfl⟩

section
variable {D : Query Judged (frame environment d) → Prop}

theorem theorems_of_stored (stored : (Stored environment d).Holds D) : (Lines (TheoremLine environment d)).Holds D := by
  rw [stored_eq] at stored
  rintro _ _ ⟨hs, _, line, rfl⟩ _
  exact stored _ _ (.line hs line) nofun

/-- **The definitions of an environment hold where terms with the same normal form are equal**, since the normalizer
unfolds them. So only the known theorems have to be given. -/
theorem stored_of_theorems (checked : Checked environment)
    (compared : (withRelated (d := signature) (SameNormalForm environment constantTerms)).Holds D)
    (theorems : (Lines (TheoremLine environment d)).Holds D) : (Stored environment d).Holds D := by
  rintro _ _ (@⟨Γ, hs, a, c, _, r, body, reads⟩ | @⟨Γ, hs, _, _, _, s, found, reads⟩) _
  · refine (holds_withRelated.mp compared).2 hs _ _ ?_
    refine (sameNormal_iff_alike checked (codes_write codes_constants _) (codes_write codes_constants _)).mpr ?_
    refine (congrArg₂ Alike (mean_constant Γ c) (mean_inContext _ Γ (onPage constants r))).mpr ?_
    exact definition_alike checked (kind_sort a).symm c body reads (codes_write codes_constants (onPage constants r)) _
  · exact (congrArg (fun j => D ⟨Γ, hs, j⟩) (everywhere_theorem Γ _)).mp
      (theorems _ _ (.line hs ⟨_, .known found reads, rfl⟩) nofun)
end

/-! ## The logic of an environment, with the comparison -/

/-- What the core derives from the known theorems of an environment when it is given the equation of every two terms
with the same normal form. -/
abbrev DerivesFromTheorems (environment : Environment) (C : GuardedPremises.Interpretation (frame environment d)) :
    Query Judged (frame environment d) → Prop :=
  DerivesWith (FamilyFormation.reconstructed signature) (frame environment d) C
    (withRelated (d := signature) (SameNormalForm environment constantTerms) ⊔ Lines (TheoremLine environment d))

/-- **This is the logic of the environment.** -/
theorem presents_theorems (checked : Checked environment) (C : GuardedPremises.Interpretation (frame environment d)) :
    Presents environment (DerivesFromTheorems environment C) constantTerms constants :=
  presents_of_lines core_read (fun _ mem => nomatch mem)
    (fun further => by
      obtain ⟨compared, theorems⟩ := (Instances.holds_sup _ _ _).mp further
      exact (Instances.holds_sup _ _ _).mpr ⟨stable_withRelated checked codes_constants compared,
        theorems_of_stored (stored_stable (stored_of_theorems checked compared theorems))⟩)
    checked codes_constants
    (fun theory => ⟨fun _ mem => (nomatch mem), (Instances.holds_sup _ _ _).mpr
      ⟨holds_withRelated.mpr ⟨(FamilyFormation.equality_iff _).mpr valid_equality, fun _ _ l r same =>
          .of_equation fun _ _ =>
            (sameNormal_iff_alike checked (codes_write codes_constants l) (codes_write codes_constants r)).mp same⟩,
        theorems_of_stored (stored_valid checked theory)⟩⟩)
    (fun closed _ further => by
      obtain ⟨compared, theorems⟩ := (Instances.holds_sup _ _ _).mp further
      exact PageTheory.stores ⟨closed, (FamilyFormation.equality_iff _).mp (holds_withRelated.mp compared).1,
        stored_of_theorems checked compared theorems⟩)
    shown_constants

/-- From theorems and equations it derives only theorems and equations. -/
theorem stated_of_derives (C : GuardedPremises.Interpretation (frame environment d))
    {q : Query Judged (frame environment d)} (derived : DerivesFromTheorems environment C q) : StatedSequent q := by
  refine (derives_iff core_read _ q).mp derived _ stated_closed (fun _ mem => nomatch mem)
    ((Instances.holds_sup _ _ _).mpr ⟨holds_withRelated.mpr
      ⟨(FamilyFormation.equality_iff _).mpr stated_equality, fun _ _ _ _ _ _ => .inr ⟨_, _, _, rfl⟩⟩, ?_⟩)
  rintro _ _ ⟨hs, _, _, rfl⟩ _
  exact fun _ => .inl ⟨_, everywhere_theorem _ _⟩

/-! ## The program -/

deriving instance DecidableEq for Head

/-- Constants are the same when their heads and their types are. -/
instance constantEquality : DecidableEq (frame environment d).Names := fun ⟨_, c⟩ ⟨_, c'⟩ =>
  decidable_of_iff (c.head = c'.head ∧ c.types = c'.types)
    ⟨fun same => c.same c' same.1 same.2, fun same => by cases same; exact ⟨rfl, rfl⟩⟩

/-- The normalizer ends on every term with the constants of the environment. -/
theorem ends_over (checked : Checked environment) {Γ : List (Srt d)} {s : Srt d} (t : T (frame environment d) Γ s) :
    Ends environment (code t) := by
  obtain ⟨C⟩ := exists_interpretation (frame environment d)
  exact (presents checked C).ends t

/-- **The checker computed from the core, over the constants of an environment, which compares the normal forms** of the
two sides of each equation. -/
abbrev approvesWithLibrary (checked : Checked environment) {q : Query Judged (frame environment d)}
    (p : JudgmentsWithProofs.ProofIn (d := signature) no_proofs q) : Bool :=
  approvesByComparison (d := signature) no_proofs prop (comparesNormalForms (ends_over checked)) q p

/-- For every environment that the kernel admits, it accepts a sequent exactly when the program approves a proof of it
from finitely many known theorems of the environment. -/
theorem accepts_iff_approvedWithLibrary (admitted : Admitted environment) {Γ : List (Simple d)}
    (hs : List (T (frame environment d) (Γ.map sort) prop)) (p : T (frame environment d) (Γ.map sort) prop)
    (plain : ∀ q ∈ p :: hs, Plain q) :
    Accepts environment ⟨d, Γ.map reify, hs.map code⟩ (code p) ↔
      ∃ used : List (T (frame environment d) [] prop), (∀ k ∈ used, Line environment d («theorem» k)) ∧ ∃ proof,
        approvesWithLibrary admitted.checked
          (q := ⟨Γ.map sort, (hs ++ used.map (inContext (Γ.map sort))).map «theorem», «theorem» p⟩) proof = true := by
  obtain ⟨C⟩ := exists_interpretation (frame environment d)
  have presents := presents_theorems admitted.checked C
  refine (presents.agreement hs p plain).symm.trans ?_
  refine (JudgmentsWithProofs.derivesWith_library_iff_approves no_proofs prop
    (comparesNormalForms_iff (ends_over admitted.checked)) (sameNormalForm_stable admitted.checked codes_constants)
    core_fits (by kernel_rfl) C (fun _ _ given derived => presents.related_of_stated (stated_of_derives C) given
      (DerivesWith.mono _ _ _ le_sup_left derived)) (TheoremLine environment d) ?_ rfl ?_).trans ?_
  · rintro _ ⟨_, _, rfl⟩
    rfl
  · intro h mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  have same (ks : List (T (frame environment d) [] prop)) :
      hs.map «theorem» ++ (ks.map «theorem»).map (everywhere (Γ.map sort)) =
        (hs ++ ks.map (inContext (Γ.map sort))).map «theorem» := by
    rw [List.map_append, List.map_map, List.map_map]
    exact congrArg _ (List.map_congr_left fun k _ => everywhere_theorem _ k)
  constructor
  · rintro ⟨_, theorems, approved⟩
    obtain ⟨ks, lines, rfl⟩ := exists_theoremLines theorems
    exact ⟨ks, lines, same ks ▸ approved⟩
  · rintro ⟨ks, lines, approved⟩
    refine ⟨ks.map «theorem», fun j mem => ?_, (same ks).symm ▸ approved⟩
    obtain ⟨k, inside, rfl⟩ := List.mem_map.mp mem
    exact ⟨k, lines k inside, rfl⟩

/-- For a closed proposition and no further hypotheses: the page derives it over the environment exactly when the
program approves a proof of it from known theorems. -/
theorem derives_iff_approvedWithLibrary (admitted : Admitted environment)
    (C : GuardedPremises.Interpretation (frame environment d)) (p : T (frame environment d) [] prop) (plain : Plain p) :
    PageDerives environment C ⟨[], [], «theorem» p⟩ ↔
      ∃ used : List (T (frame environment d) [] prop), (∀ k ∈ used, Line environment d («theorem» k)) ∧ ∃ proof,
        approvesWithLibrary admitted.checked (q := ⟨[], (used.map (inContext [])).map «theorem», «theorem» p⟩) proof =
          true :=
  (agreement admitted C (Γ := []) [] p (List.forall_mem_singleton.mpr plain)).trans
    (accepts_iff_approvedWithLibrary admitted (Γ := []) [] p (List.forall_mem_singleton.mpr plain))

/-! ## Citations -/

/-- The proposition of a known theorem on the page: `h` is its name, and `σ` are simple types for its type variables. -/
def theoremAt? (environment : Environment) (h : Name) (σ : List (Simple d)) :
    Option (T (frame environment d) [] prop) :=
  (knownAt? environment h σ).map (onPage constants)

theorem line_iff_theoremAt? {k : T (frame environment d) [] prop} :
    Line environment d («theorem» k) ↔ ∃ h σ, theoremAt? environment h σ = some k := by
  constructor
  · generalize same : «theorem» k = j
    rintro (_ | ⟨found, reads⟩)
    · exact (theorem_ne_equation _ _ _ same).elim
    · exact ⟨_, _, Option.map_eq_some_iff.mpr ⟨_, knownAt?_iff.mpr ⟨_, found, reads⟩, (theorem_injective same).symm⟩⟩
  · rintro ⟨h, σ, computed⟩
    obtain ⟨s, known, rfl⟩ := Option.map_eq_some_iff.mp computed
    obtain ⟨q, found, reads⟩ := knownAt?_iff.mp known
    exact .known found reads

/-- What a proof cites: the names of known theorems, each with simple types for its type variables. -/
abbrev Citations (d : Nat) := List (Name × List (Simple d))

/-- The propositions of the cited theorems, if the environment knows all of them. -/
def propositions? (environment : Environment) (cited : Citations d) :
    Option (List (T (frame environment d) [] prop)) :=
  cited.mapM fun c => theoremAt? environment c.1 c.2

/-- Propositions are known theorems exactly when they can be cited. -/
theorem lines_iff_cited {used : List (T (frame environment d) [] prop)} :
    (∀ k ∈ used, Line environment d («theorem» k)) ↔ ∃ cited, propositions? environment cited = some used := by
  simp only [propositions?, List.mapM_eq_some_iff_forall₂, line_iff_theoremAt?]
  induction used with
  | nil => exact ⟨fun _ => ⟨[], .nil⟩, fun _ _ mem => nomatch mem⟩
  | cons k used ih =>
      rw [List.forall_mem_cons, ih]
      constructor
      · rintro ⟨⟨h, σ, found⟩, cited, rest⟩
        exact ⟨(h, σ) :: cited, .cons found rest⟩
      · rintro ⟨_, both⟩
        cases both with
        | cons found rest => exact ⟨⟨_, _, found⟩, _, rest⟩

/-- **Megalodon, for every environment that the kernel admits**: it accepts a sequent exactly when there are citations
of known theorems from whose propositions the program approves a proof of it. -/
theorem accepts_iff_approvedWithCitations (admitted : Admitted environment) {Γ : List (Simple d)}
    (hs : List (T (frame environment d) (Γ.map sort) prop)) (p : T (frame environment d) (Γ.map sort) prop)
    (plain : ∀ q ∈ p :: hs, Plain q) :
    Accepts environment ⟨d, Γ.map reify, hs.map code⟩ (code p) ↔
      ∃ (cited : Citations d) (used : List (T (frame environment d) [] prop)),
        propositions? environment cited = some used ∧ ∃ proof, approvesWithLibrary admitted.checked
          (q := ⟨Γ.map sort, (hs ++ used.map (inContext (Γ.map sort))).map «theorem», «theorem» p⟩) proof = true := by
  rw [accepts_iff_approvedWithLibrary admitted hs p plain, exists_comm]
  simp only [lines_iff_cited, exists_and_right]

/-! ## Examples -/

/-- **A citation**: at the type `Set`, the known theorem of `inhabited` says that this type has an element. -/
theorem cited_at_sets : theoremAt? (d := d) inhabited "inhabited" [.base (.inr 0)] = some (nonempty sets) := by
  kernel_rfl

/-- This theorem has a type variable. A citation without a type for it has no proposition. -/
theorem cited_without_type : theoremAt? (d := d) inhabited "inhabited" [] = none := by kernel_rfl

/-- **A known theorem at two types.** The environment `inhabited` knows that every type has an element. From this the
program approves a proof of `forall p, (forall x : Set, forall f : Set -> Prop, p) -> p`. -/
theorem nonempty_both_approved : ∃ used : List (T (frame inhabited d) [] prop),
    (∀ k ∈ used, Line inhabited d («theorem» k)) ∧ ∃ proof, approvesWithLibrary inhabited_admitted.checked
      (q := ⟨[], (used.map (inContext [])).map «theorem», «theorem» (All (a := prop) (Imp (All (a := sets)
        (All (a := fn sets prop) (.var (.succ (.succ .zero))))) (.var .zero)))⟩) proof = true := by
  obtain ⟨C⟩ := exists_interpretation (frame inhabited d)
  refine (derives_iff_approvedWithLibrary inhabited_admitted C _ ⟨[prop, sets, fn sets prop], by kernel_rfl, ?_⟩).mp
    (nonempty_both C)
  simp only [List.forall_mem_cons]
  exact ⟨⟨.prop, rfl⟩, ⟨.base (.inr 0), rfl⟩, ⟨.arr (.base (.inr 0)) .prop, rfl⟩, fun _ mem => nomatch mem⟩

/-- **Without a known theorem** the program refuses every proof that `Set` has an element. -/
theorem nonempty_refused (proof : JudgmentsWithProofs.ProofIn (d := signature) no_proofs
    (⟨[], [], «theorem» (nonempty sets)⟩ : Query Judged (frame {} d))) :
    approvesWithLibrary empty_admitted.checked proof = false := by
  refine Bool.eq_false_iff.mpr fun approved => ?_
  obtain ⟨C⟩ := exists_interpretation (frame {} d)
  refine (variable_matters C).2 ((derives_iff_approvedWithLibrary empty_admitted C _
    ⟨[prop, sets], by kernel_rfl, ?_⟩).mpr ⟨[], (fun _ mem => nomatch mem), proof, approved⟩)
  simp only [List.forall_mem_cons]
  exact ⟨⟨.prop, rfl⟩, ⟨.base (.inr 0), rfl⟩, fun _ mem => nomatch mem⟩

/-- **A definition is no hypothesis.** The environment `identity` defines the identity function of every type, and it
knows no theorem. The program approves a proof of `forall p, id p -> p` without any hypothesis. -/
theorem definition_unfolded : ∃ proof, approvesWithLibrary (d := d) identity_admitted.checked (q := ⟨[], [], «theorem»
    (All (a := prop) (Imp (Ap (a := prop) (constant (idAt .prop)) (.var .zero)) (.var .zero)))⟩) proof = true := by
  obtain ⟨C⟩ := exists_interpretation (frame identity d)
  have plain : ∀ a ∈ [prop, prop, prop], PlainSort (d := d) a := by
    simp only [List.forall_mem_cons]
    exact ⟨⟨.prop, rfl⟩, ⟨.prop, rfl⟩, ⟨.prop, rfl⟩, fun _ mem => nomatch mem⟩
  obtain ⟨used, lines, approved⟩ :=
    (derives_iff_approvedWithLibrary identity_admitted C _ ⟨_, by kernel_rfl, plain⟩).mp (identity_derived C)
  have none (k : T (frame identity d) [] prop) : ¬ Line identity d («theorem» k) := by
    generalize same : «theorem» k = j
    rintro (_ | ⟨found, _⟩)
    · exact nomatch congrArg (fun j => j.head.index) same
    · cases found
  obtain rfl : used = [] := List.eq_nil_iff_forall_not_mem.mpr fun k mem => none k (lines k mem)
  exact approved

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
