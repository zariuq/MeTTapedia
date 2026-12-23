module

public import Mettapedia.Languages.OpenTheory.FurtherTheorems
public import Mettapedia.Logic.TierZero.Adequacy.SystemCheckers

/-!
# HOL Light with every library

A user of HOL Light adds constants with their definitions, axioms, and theorems that are already proved. All of these
are theorems without hypotheses, so a library is a set `Θ` of propositions. The checker that is computed from the page
of HOL Light needs nothing new for it.

* `proves_closed_library_iff`: HOL Light proves a sequent with the library exactly when it proves the sequent without
  it, from finitely many type instances of the library's theorems as further hypotheses.
* `proves_library_iff_checked`: this is so exactly when the checker accepts a proof of the sequent from finitely many
  lines of the library. A line (`Line`) is a closed proposition of the page that is a type instance of one of the
  library's theorems, up to an equation that HOL Light proves without the library: the page writes `p ∧ q` and has no
  symbol for `∧` by itself.
* `proves_statements_iff_checked`: the same for lines that somebody writes, if the type instances of a line are lines.
* `exists_question_library`: every sequent of HOL Light can be asked of the checker, with one question for all
  libraries.
* `Primitive.proves_library_iff_checked`: the same for the ten inferences alone, without HOL Light's definitions and
  axioms.
* `Matches.holds_with_library`: a library proves only what holds wherever its own theorems hold. This is a way to show
  that a library does not prove something.

Every library is covered. A theorem may have free variables, and then its universal closure takes its place
(`closures`); without free variables a theorem is its own closure. So the two theorems that a type definition returns
are covered, although each has a free variable. The new type is one of the types that the page has as parameters of its
sorts.

Whether HOL Light accepts a definition is not a question here. A library is any set of propositions, also one that
proves `F`.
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
open GuardedPremises (Query)
open JudgmentsWithProofs (ClosedJudgment everywhere exists_joined checkerFrame CheckedByInferences
  checkedByInferences_iff)

variable {E : Extension}

/-! ## Closed terms of the page -/

section
variable {B : Frame (Constructor.signature (Terms E) AtomicTy)} {Γ : List (Srt E)}

/-- A closed page term in the context `Γ`. -/
def inContext (Γ : List (Srt E)) {a : Srt E} (q : T B [] a) : T B Γ a :=
  rename (fun _ (v : Var [] _) => nomatch v) q

theorem everywhere_theorem (Γ : List (Srt E)) (q : T B [] bool) :
    everywhere Γ («theorem» q) = «theorem» (inContext Γ q) := by kernel_rfl

/-- The proposition `p` of `⊢ p`. -/
def propositionOf : J B Γ → Option (T B Γ bool)
  | ⟨⟨.inl ⟨0, _⟩, _⟩, xs⟩ =>
      match (kernel! xs : Args (ParametricSource.ParameterTerms (Terms E) B) [([], bool)] Γ) with
      | .cons p .nil => some p
  | ⟨⟨.inl ⟨_ + 1, _⟩, _⟩, _⟩ => none
  | ⟨⟨.inr _, _⟩, _⟩ => none

theorem propositionOf_theorem (p : T B Γ bool) : propositionOf («theorem» p) = some p := by kernel_rfl

theorem theorem_injective {p q : T B Γ bool} (h : «theorem» p = «theorem» q) : p = q :=
  Option.some.inj ((propositionOf_theorem p).symm.trans ((congrArg propositionOf h).trans (propositionOf_theorem q)))
end

variable [Names E]

/-- A closed term needs no names. -/
def noVariables : Naming (E := E) [] where
  name _ v := nomatch v
  plain _ v := nomatch v
  distinct _ v := nomatch v

section
variable (S : Constants E)

/-- The kernel term of a closed page term. -/
def closedTerm {a : Srt E} (q : T S.frame [] a) : CanonicalTerm := noVariables.term S q

theorem term_inContext {Γ : List (Srt E)} (names : Naming Γ) {a : Srt E} (q : T S.frame [] a) :
    names.term S (inContext Γ q) = closedTerm S q :=
  CanonicalTerm.ext_term ((congrFun (read_rename S.name _ _ q) 0).trans
    (congrArg (fun ρ => read S.name ρ q 0) (funext fun _ => funext fun (v : Var [] _) => nomatch v)))

theorem closedTerm_closed {a : Srt E} (q : T S.frame [] a) : (closedTerm S q).term.HasNoFreeVariables :=
  read_related (W := Unit) (later := fun _ _ => True) (R := fun _ _ m _ => ∀ n, (m n).HasNoFreeVariables)
    (nm := S.name)
    { mono := fun _ h => h
      const := fun _ _ _ _ => .const
      comb := fun hf hx n => .app (hf n) (hx n)
      abs := fun h n => .abs (h () (level n) (level n) trivial (fun _ => .bound) (n + 1)) }
    (fun _ => trivial) (fun _ _ => trivial) (w := ()) (ρ' := noVariables.point.env)
    (fun _ (v : Var [] _) => nomatch v) q 0

variable {S}

theorem closedTerms_isBool (qs : List (T S.frame [] bool)) : ∀ t ∈ (qs.map (closedTerm S)).toFinset, t.IsBool :=
  fun t mem => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    rfl

mutual
/-- A change of variables keeps the notation. -/
theorem Plain.renamed {Γ Δ : List (Srt E)} (r : Ren (ParametricSource.ParameterTerms (Terms E) S.frame) Γ Δ)
    {a : Srt E} : (t : T S.frame Γ a) → Plain S t → Plain S (rename r t)
  | .var _, _ => trivial
  | .op (.inr (.mk _)) _, new => new
  | .op (.inl ⟨.declared ⟨.inl _, _⟩, _⟩) args, plain => ⟨plain.1, PlainArgs.renamed r args plain.2⟩
  | .op (.inl ⟨.declared ⟨.inr _, _⟩, _⟩) _, plain => plain.elim
  | .op (.inl ⟨.lambda _ _, _⟩) _, plain => plain.elim
  | .op (.inl ⟨.multiLambda _ _ _, _⟩) _, plain => plain.elim
  | .op (.inl ⟨.substitute _ _, _⟩) _, plain => plain.elim
  | .op (.inl ⟨.collection _ _ _, _⟩) _, plain => plain.elim

theorem PlainArgs.renamed {Γ Δ : List (Srt E)} (r : Ren (ParametricSource.ParameterTerms (Terms E) S.frame) Γ Δ)
    {as : List (List (Srt E) × Srt E)} : (ts : Args (ParametricSource.ParameterTerms (Terms E) S.frame) as Γ) →
      PlainArgs S ts → PlainArgs S (renameArgs r ts)
  | .nil, _ => trivial
  | .cons t ts, plain => ⟨Plain.renamed (liftRen r _) t plain.1, PlainArgs.renamed r ts plain.2⟩
end
end

/-! ## Lines that present a library -/

/-- **The lines `A` of the page present the library `Θ`**, for HOL Light with the axioms `policy`. They are theorems,
written with the page's operations; HOL Light proves them with the library; and it proves every type instance of the
library's theorems from finitely many of them. -/
structure Presents (policy : AxiomPolicy) (S : Constants E) (A : ClosedJudgment (Judged E) S.frame → Prop)
    (Θ : CanonicalTerm → Prop) : Prop where
  theorems : ∀ a, A a → ∃ q : T S.frame [] bool, Plain S q ∧ a = «theorem» q
  proved : ∀ q : T S.frame [] bool, A («theorem» q) → KernelProvable (policy ⊔ library Θ) ∅ (closedTerm S q).term
  complete : ∀ t, TypeInstance (closures Θ) t → ∃ qs : List (T S.frame [] bool), (∀ q ∈ qs, A («theorem» q)) ∧
    KernelProvable policy (qs.map (closedTerm S)).toFinset t.term

namespace Presents
variable {policy : AxiomPolicy} {S : Constants E} {A : ClosedJudgment (Judged E) S.frame → Prop}
  {Θ : CanonicalTerm → Prop}

theorem plain (presents : Presents policy S A Θ) {q : T S.frame [] bool} (line : A («theorem» q)) : Plain S q := by
  obtain ⟨q', plain, same⟩ := presents.theorems _ line
  exact theorem_injective same ▸ plain

/-- A list of lines is a list of propositions. -/
theorem propositions (presents : Presents policy S A Θ) : ∀ used : List (ClosedJudgment (Judged E) S.frame),
    (∀ a ∈ used, A a) → ∃ qs : List (T S.frame [] bool), used = qs.map «theorem»
  | [], _ => ⟨[], rfl⟩
  | a :: used, lines => by
      obtain ⟨q, _, rfl⟩ := presents.theorems a (lines a List.mem_cons_self)
      obtain ⟨qs, rfl⟩ := presents.propositions used fun a mem => lines a (List.mem_cons_of_mem _ mem)
      exact ⟨q :: qs, rfl⟩
end Presents

section
variable [DecidableEq AtomicTy] {further : List (FamilyFormation.Reading (signature E))} {policy : AxiomPolicy}

/-- **What HOL Light proves with a library, a theory derives from finitely many lines** that present it. -/
theorem Matches.library_iff (same : Matches E further policy) (S : Constants E)
    (C : GuardedPremises.Interpretation S.frame) {A : ClosedJudgment (Judged E) S.frame → Prop}
    {Θ : CanonicalTerm → Prop} (boolean : ∀ t, Θ t → t.IsBool) (presents : Presents policy S A Θ) {Γ : List (Srt E)}
    (names : Naming Γ) (hs : List (T S.frame Γ bool)) (p : T S.frame Γ bool) (plain : ∀ q ∈ p :: hs, Plain S q) :
    KernelProvable (policy ⊔ library Θ) (hs.map (names.term S)).toFinset (names.term S p).term ↔
      ∃ used : List (ClosedJudgment (Judged E) S.frame), (∀ a ∈ used, A a) ∧
        FamilyFormation.Derives (signature E) S.frame C
          ⟨Γ, hs.map «theorem» ++ used.map (everywhere Γ), «theorem» p⟩ := by
  -- hypotheses that are lines, on the page and in the kernel
  have written (qs : List (T S.frame [] bool)) : hs.map «theorem» ++ (qs.map «theorem»).map (everywhere Γ) =
      (hs ++ qs.map (inContext Γ)).map «theorem» := by
    rw [List.map_append, List.map_map, List.map_map]
    exact congrArg _ (List.map_congr_left fun q _ => everywhere_theorem Γ q)
  have terms (qs : List (T S.frame [] bool)) : ((hs ++ qs.map (inContext Γ)).map (names.term S)).toFinset =
      (hs.map (names.term S)).toFinset ∪ (qs.map (closedTerm S)).toFinset := by
    rw [List.map_append, List.map_map, List.toFinset_append]
    exact congrArg (fun l => _ ∪ List.toFinset l) (List.map_congr_left fun q _ => term_inContext S names q)
  have agree (qs : List (T S.frame [] bool)) (lines : ∀ q ∈ qs, A («theorem» q)) :
      FamilyFormation.Derives (signature E) S.frame C
          ⟨Γ, hs.map «theorem» ++ (qs.map «theorem»).map (everywhere Γ), «theorem» p⟩ ↔
        KernelProvable policy ((hs.map (names.term S)).toFinset ∪ (qs.map (closedTerm S)).toFinset)
          (names.term S p).term := by
    rw [written, ← terms]
    refine same.agreement S C names _ p (List.forall_mem_cons.mpr ⟨plain p List.mem_cons_self, fun q mem => ?_⟩)
    rcases List.mem_append.mp mem with mem | mem
    · exact plain q (List.mem_cons_of_mem _ mem)
    · obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
      exact (presents.plain (lines q inside)).renamed _ q
  have booleans : ∀ t ∈ (hs.map (names.term S)).toFinset, t.IsBool := fun t mem => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    rfl
  have both (qs : List (T S.frame [] bool)) :
      ∀ t ∈ (hs.map (names.term S)).toFinset ∪ (qs.map (closedTerm S)).toFinset, t.IsBool := fun t mem =>
    (Finset.mem_union.mp mem).elim (booleans t) (closedTerms_isBool qs t)
  constructor
  · intro proved
    obtain ⟨used, instances, proved⟩ := (KernelProvable.library_iff boolean).mp proved
    obtain ⟨qs, lines, covers⟩ := exists_joined (A := fun q : T S.frame [] bool => A («theorem» q))
      (P := fun (t : CanonicalTerm) more => KernelProvable policy (more.map (closedTerm S)).toFinset t.term)
      used.toList fun t mem => by
        obtain ⟨qs, lines, proved⟩ := presents.complete t (instances t (Finset.mem_toList.mp mem))
        refine ⟨qs, lines, fun more larger => proved.weaken (fun u mem => ?_) (closedTerms_isBool more)⟩
        obtain ⟨q, inside, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
        exact List.mem_toFinset.mpr (List.mem_map_of_mem (larger q inside))
    refine ⟨qs.map «theorem», fun a mem => ?_, (agree qs lines).mpr (proved.cut (fun t mem => ?_) (both qs))⟩
    · obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
      exact lines q inside
    · rcases Finset.mem_union.mp mem with mem | mem
      · exact (KernelProvable.assume t (booleans t mem)).weaken
          (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ mem)) (both qs)
      · exact (covers qs (fun _ inside => inside) t (Finset.mem_toList.mpr mem)).weaken
          Finset.subset_union_right (both qs)
  · rintro ⟨used, lines, derived⟩
    obtain ⟨qs, rfl⟩ := presents.propositions used lines
    have lines : ∀ q ∈ qs, A («theorem» q) := fun q mem => lines _ (List.mem_map_of_mem mem)
    refine (((agree qs lines).mp derived).with_library Θ).cut (fun t mem => ?_) booleans
    rcases Finset.mem_union.mp mem with mem | mem
    · exact (KernelProvable.assume t (booleans t mem)).weaken (Finset.singleton_subset_iff.mpr mem) booleans
    · obtain ⟨q, inside, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
      exact (presents.proved q (lines q inside)).weaken (Finset.empty_subset _) booleans
end

/-! ### Lines with all their type instances -/

/-- The theorems that the lines `A` state. -/
def statements (S : Constants E) (A : ClosedJudgment (Judged E) S.frame → Prop) : CanonicalTerm → Prop :=
  fun t => ∃ q : T S.frame [] bool, A («theorem» q) ∧ closedTerm S q = t

theorem statements_closed (S : Constants E) (A : ClosedJudgment (Judged E) S.frame → Prop) :
    ClosedPropositions (statements S A) := by
  rintro _ ⟨q, _, rfl⟩
  exact ⟨rfl, closedTerm_closed S q⟩

/-- Lines present the library of the theorems that they state, if the type instances of these are among them. -/
theorem presents_statements {policy : AxiomPolicy} {S : Constants E} {A : ClosedJudgment (Judged E) S.frame → Prop}
    (plain : ∀ a, A a → ∃ q : T S.frame [] bool, Plain S q ∧ a = «theorem» q)
    (instances : ∀ t, TypeInstance (statements S A) t → statements S A t) : Presents policy S A (statements S A) where
  theorems := plain
  proved q line := (TypeInstance.self (q := closedTerm S q) ⟨q, line, rfl⟩).provable fun t known =>
    (statements_closed S A t known).1
  complete t isInstance := by
    rw [(statements_closed S A).closures_eq] at isInstance
    obtain ⟨q, line, rfl⟩ := instances t isInstance
    refine ⟨[q], fun _ mem => List.mem_singleton.mp mem ▸ line, ?_⟩
    exact (KernelProvable.assume (closedTerm S q) rfl).congr_hyp (by simp)

/-! ### The lines of any library -/

/-- **The lines of the library `Θ`**: the closed propositions of the page that are type instances of its theorems, up to
an equation that HOL Light proves. A theorem with free variables stands for its universal closure. -/
inductive Line (policy : AxiomPolicy) (Θ : CanonicalTerm → Prop) :
    ClosedJudgment (Judged E) (allConstants (E := E)).frame → Prop
  | line {q : T (allConstants (E := E)).frame [] bool} {t : CanonicalTerm} : Plain allConstants q →
      TypeInstance (closures Θ) t → SameProposition policy t (closedTerm allConstants q) → Line policy Θ («theorem» q)

section
variable [DecidableEq AtomicTy] {further : List (FamilyFormation.Reading (signature E))} {policy : AxiomPolicy}

/-- Every closed proposition of HOL Light can be written on the page, up to an equation that HOL Light proves. -/
theorem Matches.exists_written (same : Matches E further policy) {t : CanonicalTerm} (boolean : t.IsBool)
    (closed : t.term.HasNoFreeVariables) : ∃ q : T (allConstants (E := E)).frame [] bool, Plain allConstants q ∧
      SameProposition policy t (closedTerm allConstants q) := by
  obtain ⟨⟨_, q⟩, sort, direct, readQ⟩ := exists_direct boolean.typed (noVariables (E := E)).point.env
    (fun v mem => absurd (free_mem_atoms mem) (closed.not_occurs v)) fun i b look => by simp at look
  obtain rfl : _ = bool := sort.trans (srt_bool _)
  obtain ⟨u, plain, equal⟩ := direct.written same
  have h := equal [] (noVariables (E := E)).point ∅ (fun _ mem => absurd mem (Finset.notMem_empty _))
    fun _ mem => absurd mem List.not_mem_nil
  rw [sentence_equal, kind_bool] at h
  obtain rfl : t = closedTerm allConstants q := CanonicalTerm.ext_term readQ.symm
  exact ⟨u, plain, h⟩

/-- **They present it.** -/
theorem Matches.lines_present (same : Matches E further policy) {Θ : CanonicalTerm → Prop}
    (boolean : ∀ t, Θ t → t.IsBool) : Presents policy (allConstants (E := E)) (Line policy Θ) Θ where
  theorems a line := by
    obtain ⟨plain, _, _⟩ := line
    exact ⟨_, plain, rfl⟩
  proved q line := by
    generalize shape : «theorem» q = a at line
    obtain ⟨_, isInstance, equal⟩ := line
    obtain rfl := theorem_injective shape
    refine (KernelProvable.closures_iff boolean).mp (((equal.with_library _).eqMp
      (isInstance.provable fun t known => (closures_closed boolean t known).1)).congr_hyp (Finset.empty_union _))
  complete t isInstance := by
    have closed := closures_closed boolean
    have isBool : t.IsBool := DBTerm.inferType_unique t.checked
      (isInstance.provable (policy := policy) fun t known => (closed t known).1).inferType
    obtain ⟨q, plain, equal⟩ := same.exists_written isBool (isInstance.closed closed)
    refine ⟨[q], fun _ mem => List.mem_singleton.mp mem ▸ .line plain isInstance equal, ?_⟩
    exact (equal.sym.eqMp (KernelProvable.assume (closedTerm allConstants q) rfl)).congr_hyp (by simp)
end

/-! ## HOL Light and the checkers -/

/-- **A library adds hypotheses and nothing else.** HOL Light proves a sequent with a library exactly when it proves the
sequent, without the library, from finitely many type instances of the closures of the library's theorems. -/
theorem proves_library_iff {policy : AxiomPolicy} (free : ∀ s, policy s → s.hyp = ∅) {Θ : CanonicalTerm → Prop}
    (boolean : ∀ t, Θ t → t.IsBool) {hyp : Finset CanonicalTerm} (concl : CanonicalTerm) :
    Proves (policy ⊔ library Θ) hyp concl ↔
      ∃ used : Finset CanonicalTerm, (∀ t ∈ used, TypeInstance (closures Θ) t) ∧ Proves policy (hyp ∪ used) concl :=
  (proves_iff (fun s start => start.elim (free s) (·.1)) concl).trans ((KernelProvable.library_iff boolean).trans
    (exists_congr fun _ => and_congr_right fun _ => (proves_iff free concl).symm))

/-- **For a library of propositions without free variables** these are type instances of the propositions themselves. -/
theorem proves_closed_library_iff {policy : AxiomPolicy} (free : ∀ s, policy s → s.hyp = ∅) {Θ : CanonicalTerm → Prop}
    (closed : ClosedPropositions Θ) {hyp : Finset CanonicalTerm} (concl : CanonicalTerm) :
    Proves (policy ⊔ library Θ) hyp concl ↔
      ∃ used : Finset CanonicalTerm, (∀ t ∈ used, TypeInstance Θ t) ∧ Proves policy (hyp ∪ used) concl := by
  rw [proves_library_iff free fun t known => (closed t known).1, closed.closures_eq]

section
variable [DecidableEq AtomicTy] {further : List (FamilyFormation.Reading (signature E))} {policy : AxiomPolicy}

/-- **HOL Light proves a sequent with a library exactly when the checker computed from the page accepts a proof of it
from finitely many lines** that present the library. -/
theorem Matches.proves_library_iff_checked (same : Matches E further policy) (free : ∀ s, policy s → s.hyp = ∅)
    (fit : JudgmentsWithProofs.fits (signature E) = true) (fresh : E.H "Proof" = none) {S : Constants E}
    (C : GuardedPremises.Interpretation S.frame)
    (C' : GuardedPremises.Interpretation (checkerFrame (signature E) fresh S.frame))
    {A : ClosedJudgment (Judged E) S.frame → Prop} {Θ : CanonicalTerm → Prop} (boolean : ∀ t, Θ t → t.IsBool)
    (presents : Presents policy S A Θ) {Γ : List (Srt E)} (names : Naming Γ) (hs : List (T S.frame Γ bool))
    (p : T S.frame Γ bool) (plain : ∀ q ∈ p :: hs, Plain S q) :
    Proves (policy ⊔ library Θ) (hs.map (names.term S)).toFinset (names.term S p) ↔
      ∃ used : List (ClosedJudgment (Judged E) S.frame), (∀ a ∈ used, A a) ∧
        CheckedByInferences (signature E) fresh C'
          ⟨Γ, hs.map «theorem» ++ used.map (everywhere Γ), «theorem» p⟩ :=
  (proves_iff (fun s start => start.elim (free s) (·.1)) _).trans
    ((same.library_iff S C boolean presents names hs p plain).trans (exists_congr fun _ => and_congr_right fun _ =>
      (checkedByInferences_iff fit fresh bool C C' _).symm))
end

section
variable [DecidableEq AtomicTy]

/-- **HOL Light with any library.** It proves a sequent with its own definitions and axioms and a set `Θ` of further
theorems exactly when the checker computed from its page accepts a proof of the sequent from finitely many lines of
`Θ`. -/
theorem proves_library_iff_checked (C : GuardedPremises.Interpretation (allConstants (E := standard)).frame)
    (C' : GuardedPremises.Interpretation
      (checkerFrame (signature standard) no_proofs (allConstants (E := standard)).frame))
    {Θ : CanonicalTerm → Prop} (boolean : ∀ t, Θ t → t.IsBool) {Γ : List (Srt standard)} (names : Naming Γ)
    (hs : List (T allConstants.frame Γ bool)) (p : T allConstants.frame Γ bool)
    (plain : ∀ q ∈ p :: hs, Plain allConstants q) :
    Proves (Standard ⊔ library Θ) (hs.map (names.term allConstants)).toFinset (names.term allConstants p) ↔
      ∃ used : List (ClosedJudgment (Judged standard) allConstants.frame), (∀ a ∈ used, Line Standard Θ a) ∧
        CheckedByInferences (signature standard) no_proofs C'
          ⟨Γ, hs.map «theorem» ++ used.map (everywhere Γ), «theorem» p⟩ :=
  standard_matches.proves_library_iff_checked (fun _ start => start.cases.1) standard_fits no_proofs C C' boolean
    (standard_matches.lines_present boolean) names hs p plain

/-- **The same for lines that somebody writes**, over any constants. They are closed theorems of the page, and with a
theorem every type instance of it is among them. -/
theorem proves_statements_iff_checked {S : Constants standard} (C : GuardedPremises.Interpretation S.frame)
    (C' : GuardedPremises.Interpretation (checkerFrame (signature standard) no_proofs S.frame))
    {A : ClosedJudgment (Judged standard) S.frame → Prop}
    (theorems : ∀ a, A a → ∃ q : T S.frame [] bool, Plain S q ∧ a = «theorem» q)
    (instances : ∀ t, TypeInstance (statements S A) t → statements S A t) {Γ : List (Srt standard)} (names : Naming Γ)
    (hs : List (T S.frame Γ bool)) (p : T S.frame Γ bool) (plain : ∀ q ∈ p :: hs, Plain S q) :
    Proves (Standard ⊔ library (statements S A)) (hs.map (names.term S)).toFinset (names.term S p) ↔
      ∃ used : List (ClosedJudgment (Judged standard) S.frame), (∀ a ∈ used, A a) ∧
        CheckedByInferences (signature standard) no_proofs C'
          ⟨Γ, hs.map «theorem» ++ used.map (everywhere Γ), «theorem» p⟩ :=
  standard_matches.proves_library_iff_checked (fun _ start => start.cases.1) standard_fits no_proofs C C'
    (fun t known => (statements_closed S A t known).1) (presents_statements theorems instances) names hs p plain

omit [DecidableEq AtomicTy] in
/-- A question keeps its meaning when a library is added. -/
theorem Asks.library_iff {policy : AxiomPolicy} {Γ : List (Srt E)} {names : Naming Γ}
    {hs : List (T allConstants.frame Γ bool)} {p : T allConstants.frame Γ bool} {hyp : Finset CanonicalTerm}
    {concl : CanonicalTerm} (asks : Asks policy names hs p hyp concl) (booleans : ∀ t ∈ hyp, t.IsBool)
    (Θ : CanonicalTerm → Prop) :
    KernelProvable (policy ⊔ library Θ) (hs.map (names.term allConstants)).toFinset (names.term allConstants p).term ↔
      KernelProvable (policy ⊔ library Θ) hyp concl.term := by
  have booleans' : ∀ t ∈ (hs.map (names.term allConstants)).toFinset, t.IsBool := fun t mem => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    rfl
  constructor <;> intro proved
  · refine (((KernelProvable.with_library Θ asks.conclusion).sym.eqMp proved).congr_hyp (Finset.empty_union _)).cut
      (fun t mem => ?_) booleans
    obtain ⟨q, inside, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    obtain ⟨t, member, equal⟩ := asks.only q inside
    exact ((KernelProvable.with_library Θ equal).eqMp (KernelProvable.assume t (booleans t member))).weaken
      (by simpa using member) booleans
  · refine (((KernelProvable.with_library Θ asks.conclusion).eqMp proved).congr_hyp (Finset.empty_union _)).cut
      (fun t mem => ?_) booleans'
    obtain ⟨q, inside, equal⟩ := asks.covers t mem
    exact ((KernelProvable.with_library Θ equal).sym.eqMp
      (KernelProvable.assume (names.term allConstants q) rfl)).weaken
        (by simpa using ⟨q, inside, rfl⟩) booleans'

/-- **Every sequent of HOL Light can be asked of the checker**, with the same question for every library. -/
theorem exists_question_library (hyp : Finset CanonicalTerm) (concl : CanonicalTerm) (isBool : concl.IsBool)
    (booleans : ∀ t ∈ hyp, t.IsBool) :
    ∃ (Γ : List (Srt standard)) (names : Naming Γ) (hs : List (T allConstants.frame Γ bool))
      (p : T allConstants.frame Γ bool), Asks Standard names hs p hyp concl ∧
        ∀ (C' : GuardedPremises.Interpretation (checkerFrame (signature standard) no_proofs allConstants.frame))
          {Θ : CanonicalTerm → Prop}, (∀ t, Θ t → t.IsBool) →
          (Proves (Standard ⊔ library Θ) hyp concl ↔
            ∃ used : List (ClosedJudgment (Judged standard) allConstants.frame), (∀ a ∈ used, Line Standard Θ a) ∧
              CheckedByInferences (signature standard) no_proofs C'
                ⟨Γ, hs.map «theorem» ++ used.map (everywhere Γ), «theorem» p⟩) := by
  classical
  obtain ⟨Γ, names, hs, p, asks, _⟩ := exists_question hyp concl isBool booleans
  refine ⟨Γ, names, hs, p, asks, fun C' {Θ} boolean => ?_⟩
  let C : GuardedPremises.Interpretation (allConstants (E := standard)).frame :=
    ⟨PremiseValues.canonical _, fun _ => none⟩
  have free : ∀ s, (Standard ⊔ library Θ) s → s.hyp = ∅ := fun s start => start.elim (·.cases.1) (·.1)
  rw [← proves_library_iff_checked C C' boolean names hs p asks.plain, proves_iff free, proves_iff free]
  exact (asks.library_iff booleans Θ).symm

/-- **HOL Light's ten inferences with any library.** -/
theorem Primitive.proves_library_iff_checked (fresh : primitive.H "Proof" = none)
    (C : GuardedPremises.Interpretation (allConstants (E := primitive)).frame)
    (C' : GuardedPremises.Interpretation
      (checkerFrame (signature primitive) fresh (allConstants (E := primitive)).frame))
    {Θ : CanonicalTerm → Prop} (boolean : ∀ t, Θ t → t.IsBool) {Γ : List (Srt primitive)} (names : Naming Γ)
    (hs : List (T allConstants.frame Γ bool)) (p : T allConstants.frame Γ bool)
    (plain : ∀ q ∈ p :: hs, Plain allConstants q) :
    Proves ((fun _ => False) ⊔ library Θ) (hs.map (names.term allConstants)).toFinset (names.term allConstants p) ↔
      ∃ used : List (ClosedJudgment (Judged primitive) allConstants.frame), (∀ a ∈ used, Line (fun _ => False) Θ a) ∧
        CheckedByInferences (signature primitive) fresh C'
          ⟨Γ, hs.map «theorem» ++ used.map (everywhere Γ), «theorem» p⟩ :=
  primitive_matches.proves_library_iff_checked (fun _ impossible => impossible.elim) primitive_fits fresh C C' boolean
    (primitive_matches.lines_present boolean) names hs p plain
end

/-! ## What a library does not prove -/

omit [Names E] in
/-- Hypotheses that are theorems are not needed. -/
theorem Closed.without_theorems {B : Frame (Constructor.signature (Terms E) AtomicTy)}
    {D : Query (Judged E) B → Prop} (closed : Closed D) {Γ : List (Srt E)} (p : T B Γ bool) :
    ∀ qs : List (T B Γ bool), (∀ q ∈ qs, ∀ hs, D ⟨Γ, hs, «theorem» q⟩) → D ⟨Γ, qs.map «theorem», «theorem» p⟩ →
      D ⟨Γ, [], «theorem» p⟩
  | [], _, derived => derived
  | q :: qs, given, derived => closed.without_theorems p qs (fun q mem => given q (List.mem_cons_of_mem _ mem))
      (closed.proveHyp derived (given q List.mem_cons_self _) (given q List.mem_cons_self _))

section
variable [DecidableEq AtomicTy] {further : List (FamilyFormation.Reading (signature E))} {policy : AxiomPolicy}

/-- **A library proves only what holds wherever its own theorems hold.** At a valuation every constant has a page term,
also the constants of the library. -/
theorem Matches.holds_with_library (same : Matches E further policy)
    {B : Frame (Constructor.signature (Terms E) AtomicTy)} {C : GuardedPremises.Interpretation B}
    {Θ : CanonicalTerm → Prop} (boolean : ∀ t, Θ t → t.IsBool) {α : AtomicTy → Srt E} (own : Own α)
    {Γ : List (Srt E)} (ν : Valuation B Γ)
    (holds : ∀ t, TypeInstance (closures Θ) t → ∃ q : T B Γ bool, Stands C α ν t.term q ∧
      ∀ hs, FamilyFormation.Derives (signature E) B C ⟨Γ, hs, «theorem» q⟩)
    {concl : DBTerm} {p : T B Γ bool} (stands : Stands C α ν concl p)
    (proved : KernelProvable (policy ⊔ library Θ) ∅ concl) :
    FamilyFormation.Derives (signature E) B C ⟨Γ, [], «theorem» p⟩ := by
  have closed := derives_closed (B := B) (C := C) same.reads
  obtain ⟨used, instances, proved⟩ := (KernelProvable.library_iff boolean).mp proved
  obtain ⟨out, derived, sequent⟩ :=
    (kernelProvable_iff_derives_sequent ⟨concl, .bool, proved.inferType⟩).mp (proved.congr_hyp (Finset.empty_union _))
  have images : ∀ t ∈ used, ∃ v : T B Γ bool, term α ν t.term = ⟨bool, v⟩ ∧
      ∀ hs, FamilyFormation.Derives (signature E) B C ⟨Γ, hs, «theorem» v⟩ := fun t mem => by
    obtain ⟨_, ⟨_, v, image, equal⟩, derived⟩ := holds t (instances t mem)
    exact ⟨v, image, fun hs => closed.eqMp hs _ _ (closed.symm (equal hs)) (derived hs)⟩
  choose image terms theorems using images
  let vs : List (T B Γ bool) := used.attach.toList.map fun t => image t.1 t.2
  have given : ∀ v ∈ vs, ∀ hs, FamilyFormation.Derives (signature E) B C ⟨Γ, hs, «theorem» v⟩ := fun v mem => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp mem
    exact theorems t.1 t.2
  obtain ⟨v, found, derived⟩ := image_of_proved α same.reads (same.axioms C) derived own ν
    (fun x named => by
      rw [Named, sequent] at named
      rcases named with inside | ⟨t, mem, inside⟩
      · exact stands.1 x inside
      · obtain ⟨_, stands, _⟩ := holds t (instances t mem)
        exact stands.1 x inside)
    (vs.map «theorem») fun t mem => by
      rw [sequent] at mem
      exact ⟨image t mem, terms t mem, List.mem_map_of_mem
        (List.mem_map.mpr ⟨⟨t, mem⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)⟩
  rw [sequent] at found
  obtain ⟨_, v', found', equal⟩ := stands
  obtain rfl := same_proposition (found'.symm.trans found)
  exact closed.eqMp [] _ _ (equal []) (closed.without_theorems _ vs given derived)
end

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
