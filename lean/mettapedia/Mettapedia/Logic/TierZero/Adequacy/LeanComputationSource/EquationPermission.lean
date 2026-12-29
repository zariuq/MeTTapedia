module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LogicRange
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Levels
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionConversion
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Levels
import all Init.Data.Repr

/-!
# When the equations of a recursor may be used

The introductions of `equations` are distributed between the inductive
and revision modules. Neither declaring K nor changing the motive grants
a missing permission. The historical declaration has equations even when
its recursor only eliminates into propositions.

This is the permission on the family that supplies the major argument.
It is separate from reconstructing the recursor or registering its
equation. For a nested recursor the relevant family can be a container.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EquationPermission

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill fillFields children lift_nothing)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open CodedDerivations FamilyFormation
open FamilyFormation.WrittenOut (T noSorts)
open Mettapedia.Languages.Lean.Spec
open LogicRange
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

def place : Nat := evaluated% (judgmentNames.idxOf "equations")
def chosen (i : Nat) := Nat.beq i place
def entries : List (Nat × InferenceCode) := evaluated%
  (["EquationsLarge", "EquationsK", "EarlierEquations"].map fun n => (names.idxOf n, codeOf n))

theorem cover : Scattered chosen entries where
  read := by kernel_reflexivity
  only := by kernel_reflexivity

theorem arity : H "Elimination" = some 0 := by decide +kernel
abbrev elimination {V : Type} : Ty H V := .con "Elimination" [] arity
abbrev count : Nat := evaluated% logicText.constructors.length

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  (X : Places V) (M : Places B.Names)

def large : T B Γ elimination := .op (.inl ⟨.declared ⟨.inl (40 : Fin count), noSorts⟩, rfl⟩) .nil

def small : T B Γ elimination := .op (.inl ⟨.declared ⟨.inl (41 : Fin count), noSorts⟩, rfl⟩) .nil

def unbounded : T B Γ elimination := .op (.inl ⟨.declared ⟨.inl (42 : Fin count), noSorts⟩, rfl⟩) .nil

def withK (a : T B Γ elimination) : T B Γ elimination :=
  .op (.inl ⟨.declared ⟨.inl (43 : Fin count), noSorts⟩, rfl⟩) (.cons a .nil)

def inferred (a : T B Γ elimination) : T B Γ elimination :=
  .op (.inl ⟨.declared ⟨.inl (61 : Fin count), noSorts⟩, rfl⟩) (.cons a .nil)

def ask (a : T B Γ elimination) : J B Γ :=
  ⟨⟨.inl (⟨place, by decide +kernel⟩ : Fin judgmentCount), noSorts⟩, .cons a .nil⟩

def kind (a : Features) : T B Γ elimination :=
  if a.impredicative then unbounded else if a.large then large else small

def annotate (v : Revision) (a : T B Γ elimination) : T B Γ elimination :=
  match v with | .v436 => inferred a | .v438 => a

def policy (v : Revision) (a : Features) : T B Γ elimination :=
  if a.k then withK (annotate v (kind a)) else annotate v (kind a)

abbrev tree (a : T B Γ elimination) := (coding numbers X M).tree a

def question (a : Tree) : Tree := .node (.judgment place []) (.cons 0 a .nil)

theorem code_ask (a : T B Γ elimination) :
    codeJudgment numbers X M (plain (ask a)) = question (tree X M a) := rfl

inductive Enabled : Tree → Prop
  | large : Enabled (.node (.operation 40 []) .nil)
  | withK {a} : Enabled a → Enabled (.node (.operation 43 []) (.cons 0 a .nil))
  | inferred (a) : Enabled (.node (.operation 61 []) (.cons 0 a .nil))

def agrees (t : Tree) : Prop := ∀ a, t = question a → Enabled a

def exactAt (q : SequentCode) : Prop :=
  (∀ h ∈ q.hypotheses, agrees h) → agrees q.conclusion

theorem introductions : ∀ r ∈ entries.map Prod.snd, r.Keeps exactAt := by
  simp only [entries, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_⟩
  · intro sorts values Δ hs _ _ a eq
    simp [instanceOf, fill, fillFields, HeadCode.subst, SortCode.substAll, question, place] at eq
    subst a
    exact .large
  · intro sorts values Δ hs premises given a eq
    have earlier := premises _ (List.mem_cons_self) (by simpa [PremiseCode.sequent, lift_nothing] using given)
    simp [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll, question, place, here] at eq
    subst a
    exact .withK (earlier _ (by simp [PremiseCode.sequent, instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll, question, place, here]))
  · intro sorts values Δ hs _ _ a eq
    simp [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll, question, place, here] at eq
    subst a
    exact .inferred _

theorem elsewhere {t : Tree} {i : Nat} (tagged : statedBy t = some i) (outside : chosen i = false) : agrees t := by
  rintro a rfl
  change some place = some i at tagged
  rw [← Option.some.inj tagged] at outside
  exact False.elim (Bool.false_ne_true (outside.symm.trans (Nat.beq_refl place)))

theorem closed :
    (pageOf logicText).Closed B fun q => exactAt (codeSequent X M numbers (allProved q)) := by
  refine Exhausts.closed (p := chosen) (rs := entries.map Prod.snd) cover.contains X M ?_
    (fun _ _ t mem yes => yes t mem) (fun q i tagged outside _ => elsewhere tagged outside) introductions
  rintro (⟨_ | _⟩ | _ | _) <;> decide +kernel

include X M in
theorem available {D : Query Judged B → Prop} (d : (pageOf logicText).Closed B D) (hs : Facts Judged B Γ) :
    D ⟨Γ, hs, ask large⟩ ∧
    (∀ a : T B Γ elimination, D ⟨Γ, hs, ask a⟩ → D ⟨Γ, hs, ask (withK a)⟩) ∧
    ∀ a : T B Γ elimination, D ⟨Γ, hs, ask (inferred a)⟩ := by
  have kept : ∀ r ∈ entries.map Prod.snd, r.KeptBy numbers X M (Recorded D) := by
    intro r mem
    obtain ⟨s, rfl⟩ := cover.site mem
    exact (kept_iff (codeOfSite logicFormers s)).mpr fun σ θ hs premises =>
      ((pageOf logicText).closed_recorded.mpr d).rule s σ θ hs premises fun _ none => (List.not_mem_nil none).elim
  have plainRules : ∀ r ∈ entries.map Prod.snd, r.isPlain = true := by decide +kernel
  have all := fun r mem => (keptBy_iff_plain (plainRules r mem)).mp (kept r mem) hs
  have variableMode {P : List Tree → Prop} {fields : List Arity} :
      ForValues numbers X M Γ P (([], .former 14 []) :: fields) ↔
        ∀ a : T B Γ elimination, ForValues numbers X M Γ (fun us => P (tree X M a :: us)) fields :=
    forValues_cons ([], elimination)
  simp only [entries, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, true_implies, fieldAt, SortCode.substAll, SortCode.subst, variableMode,
    forValues_nil, instanceOf, fill, fillFields, children, HeadCode.subst, here, Nat.reduceAdd,
    List.getElem?_cons_zero, Option.getD_some] at all
  exact ⟨(hasTree_iff (N := numbers) (X := X) (M := M) _).mp all.1,
    fun a h => (hasTree_iff (N := numbers) (X := X) (M := M) _).mp
      (all.2.1 a ((hasTree_iff (N := numbers) (X := X) (M := M) _).mpr h)),
    fun a => (hasTree_iff (N := numbers) (X := X) (M := M) _).mp (all.2.2 a)⟩

set_option smartUnfolding false

/-- Only the historical tag and a request for large elimination
authorize equations. Applying the K modifier preserves that decision. -/
theorem policy_iff (v : Revision) (a : Features)
    (compatible : a.impredicative = true → a.large = false) :
    Enabled (tree (B := B) (Γ := Γ) X M (policy v a)) ↔ v = .v436 ∨ a.large = true := by
  have K (a : T B Γ elimination) :
      Enabled (tree X M (withK a)) ↔ Enabled (tree X M a) := by
    refine ⟨?_, fun h => .withK h⟩
    change Enabled (.node (.operation 43 []) (.cons 0 (tree X M a) .nil)) → _
    intro h
    cases h with | withK h => exact h
  have drop : ∀ (t : T B Γ elimination), Enabled (tree X M (if a.k then withK t else t)) ↔
      Enabled (tree X M t) := by
    intro t
    split
    · exact K t
    · exact Iff.rfl
  rw [policy, drop]
  cases v with
  | v436 => exact ⟨fun _ => .inl rfl, fun _ => .inferred _⟩
  | v438 =>
    simp only [reduceCtorEq, false_or, annotate, kind]
    split
    · next imp =>
      rw [compatible imp]
      exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
    · split
      · next yes => exact ⟨fun _ => yes, fun _ => .large⟩
      · next no => exact ⟨(fun h => nomatch h), fun h => (no h).elim⟩

def separate (j : J B Γ) : Prop := numbers.judgment j.head.index ≠ place

theorem separate_agrees {j : J B Γ} (h : separate j) : agrees (codeJudgment numbers X M (plain j)) :=
  elsewhere (statedBy_code numbers X M (plain j))
    (Bool.eq_false_iff.mpr fun e => h (Nat.eq_of_beq_eq_true e))

theorem separate_lines {A : ClosedJudgment Judged B → Prop} (lines : ∀ j, A j → separate j) :
    ∀ ps q, (EqualityLaw ⊔ Lines A) ps q → separate q.conclusion := by
  rintro ps q (law | ⟨_, line⟩)
  · have quiet (c : Judgments.Claim) : numbers.judgment (.inr c) ≠ place := by
      rcases c with (⟨_ | _⟩ | _ | _) <;> decide +kernel
    cases law <;> exact quiet _
  · exact lines _ line

variable [DecidableEq V] (C : GuardedPremises.Interpretation B)

include X M in
theorem derives_iff {A : ClosedJudgment Judged B → Prop} (lines : ∀ j, A j → separate j)
    {hs : Facts Judged B Γ} (localFacts : ∀ j ∈ hs, separate j)
    (v : Revision) (a : Features) (compatible : a.impredicative = true → a.large = false) :
    DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨Γ, hs, ask (policy v a)⟩ ↔ v = .v436 ∨ a.large = true := by
  constructor
  · intro derived
    have right : exactAt (codeSequent X M numbers
        (allProved (rs := Judged) (B := B) ⟨Γ, hs, ask (policy v a)⟩)) := by
      refine derived (fun q => exactAt (codeSequent X M numbers (allProved q))) ?_ ?_
      · exact (closedOf_split _ C (ofClaims_of_fits fits_logic) _).mp
          (((pageOf logicText).closed_logic B C _).mpr (closed X M))
      · intro ps q rule _ _
        exact separate_agrees X M (separate_lines lines ps q rule)
    refine (policy_iff (B := B) (Γ := Γ) X M v a compatible).mp (right ?_ _ (code_ask X M _))
    intro t mem
    obtain ⟨_, b, rfl⟩ := List.mem_map.mp mem
    obtain ⟨j, c, rfl⟩ := List.mem_map.mp b
    exact separate_agrees X M (localFacts j c)
  · intro ok D under _
    have granted := available X M (((pageOf logicText).closed_logic B C D).mp
      ((closedOf_split _ C (ofClaims_of_fits fits_logic) D).mpr under)) hs
    have bare : D ⟨Γ, hs, ask (annotate v (kind a))⟩ := by
      cases v with
      | v436 => exact granted.2.2 _
      | v438 =>
        have yes := ok.resolve_left nofun
        have pred : a.impredicative ≠ true := fun h => Bool.false_ne_true ((compatible h).symm.trans yes)
        simp only [annotate, kind, ite_eq_right pred, ite_eq_left yes]
        exact granted.1
    unfold policy
    split
    · exact granted.2.1 _ bare
    · exact bare

def origin (v : Revision) (n : Lean.Name) : Revision.Origin :=
  match v with | .v436 => .legacy | .v438 => .recursor n

include X M in
/-- Link the test on the authored permission to the equation selected
by the revision. The caller must separately register that equation. -/
theorem enabled_iff {A : ClosedJudgment Judged B → Prop} (lines : ∀ j, A j → separate j)
    {hs : Facts Judged B Γ} (localFacts : ∀ j ∈ hs, separate j) (t : Revision.Theory)
    (df : Equation) (n : Lean.Name) (a : Features)
    (present : t.revision = .v438 → t.index n = some a)
    (compatible : a.impredicative = true → a.large = false) :
    DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨Γ, hs, ask (policy t.revision a)⟩ ↔ t.enabled df (origin t.revision n) := by
  rw [derives_iff X M C lines localFacts t.revision a compatible]
  cases h : t.revision with
  | v436 => simp [origin, Revision.Theory.enabled, h]
  | v438 => simp [origin, Revision.Theory.enabled, Revision.Theory.allow, h, present h]

include X M in
/-- Registration and the requested capability are independent. If the
major belongs to a nested family, the permission on the outer family
is immaterial. -/
theorem registered {A : ClosedJudgment Judged B → Prop} (lines : ∀ j, A j → separate j)
    {hs : Facts Judged B Γ} (localFacts : ∀ j ∈ hs, separate j) (t : Revision.Theory)
    (df : Equation) (n : Lean.Name) (a : Features)
    (present : t.revision = .v438 → t.index n = some a)
    (compatible : a.impredicative = true → a.large = false)
    (declared : t.registered (origin t.revision n) df)
    (proof : DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨Γ, hs, ask (policy t.revision a)⟩) : t.equations df :=
  ⟨_, declared, (enabled_iff X M C lines localFacts t df n a present compatible).mp proof⟩

include X M in
/-- Even a K family may omit large elimination. A projection request
does not restore the missing equations either. -/
theorem controls {A : ClosedJudgment Judged B → Prop} (lines : ∀ j, A j → separate j)
    {hs : Facts Judged B Γ} (localFacts : ∀ j ∈ hs, separate j) :
    let allows := fun v a => DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨Γ, hs, ask (policy v a)⟩
    allows .v436 ⟨false, false, false, false, false⟩ ∧
    allows .v438 ⟨false, true, true, false, false⟩ ∧
    ¬ allows .v438 ⟨false, false, true, false, false⟩ ∧
    ¬ allows .v438 ⟨false, false, false, true, false⟩ := by
  dsimp only
  refine ⟨(derives_iff X M C lines localFacts _ _ (by decide)).mpr (.inl rfl),
    (derives_iff X M C lines localFacts _ _ (by decide)).mpr (.inr rfl), ?_, ?_⟩
  · rw [derives_iff X M C lines localFacts _ _ (by decide)]
    decide
  · rw [derives_iff X M C lines localFacts _ _ (by decide)]
    decide

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EquationPermission
