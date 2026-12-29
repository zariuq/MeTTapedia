module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldLevels
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr

/-!
# Structural permissions in the two presentations of Lean inductives

A block can be marked as inferred independently of the size of its
recursor. K rules out using that block as a plain nested container,
but preserves the other two observations. These facts concern the
introductions in the authored file logic, including both revisions.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EliminationTags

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
open EquationPermission (elimination large small unbounded withK inferred tree)
open Lean4Lean (VLevel)

inductive Test where
  | bounded
  | plain
  | earlier

def site : Test → Nat
  | .bounded => evaluated% (judgmentNames.idxOf "bounded")
  | .plain => evaluated% (judgmentNames.idxOf "plain")
  | .earlier => evaluated% (judgmentNames.idxOf "inferred")

def entries : List (Nat × InferenceCode) := evaluated%
  (["BoundedLarge", "BoundedSmall", "BoundedK", "EarlierBounded",
    "PlainLarge", "PlainSmall", "PlainUnbounded", "EarlierPlain",
    "InferredPlain", "InferredK"].map fun n => (names.idxOf n, codeOf n))

def chosen (i : Nat) := [site .bounded,site .plain,site .earlier].contains i

theorem cover : Scattered chosen entries where
  read := by kernel_reflexivity
  only := by kernel_reflexivity

namespace Written

def question (q : Test) (e : Tree) : Tree :=
  .node (.judgment (site q) []) (.cons 0 e .nil)

def base (i : Nat) : Tree := .node (.operation i []) .nil
def wrap (i : Nat) (e : Tree) : Tree := .node (.operation i []) (.cons 0 e .nil)

/-- Each constructor states which syntactic wrappers preserve a mark. -/
inductive Holds : Test → Tree → Prop where
  | large : Holds .bounded (base 40)
  | small : Holds .bounded (base 41)
  | k {e} : Holds .bounded e → Holds .bounded (wrap 43 e)
  | old {e} : Holds .bounded e → Holds .bounded (wrap 61 e)
  | data : Holds .plain (base 40)
  | prop : Holds .plain (base 41)
  | any : Holds .plain (base 42)
  | keep {e} : Holds .plain e → Holds .plain (wrap 61 e)
  | origin (e) : Holds .earlier (wrap 61 e)
  | pass {e} : Holds .earlier e → Holds .earlier (wrap 43 e)

def agrees (t : Tree) : Prop := ∀ q e, t = question q e → Holds q e

theorem introductions : ∀ r ∈ entries.map Prod.snd, r.Keeps fun q =>
    (∀ h ∈ q.hypotheses, agrees h) → agrees q.conclusion := by
  simp only [entries, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro sorts values Δ hs premises given test
    cases test <;>
      simp [instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll, question, site, here]
  · exact .large
  · exact .small
  · exact .k (premises _ List.mem_cons_self (by simpa [PremiseCode.sequent, lift_nothing] using given)
      .bounded _ (by simp [PremiseCode.sequent, instanceOf, fill, fillFields, children,
        HeadCode.subst, SortCode.substAll, question, site, here]))
  · exact .old (premises _ List.mem_cons_self (by simpa [PremiseCode.sequent, lift_nothing] using given)
      .bounded _ (by simp [PremiseCode.sequent, instanceOf, fill, fillFields, children,
        HeadCode.subst, SortCode.substAll, question, site, here]))
  · exact .data
  · exact .prop
  · exact .any
  · exact .keep (premises _ List.mem_cons_self (by simpa [PremiseCode.sequent, lift_nothing] using given)
      .plain _ (by simp [PremiseCode.sequent, instanceOf, fill, fillFields, children,
        HeadCode.subst, SortCode.substAll, question, site, here]))
  · exact .origin _
  · exact .pass (premises _ List.mem_cons_self (by simpa [PremiseCode.sequent, lift_nothing] using given)
      .earlier _ (by simp [PremiseCode.sequent, instanceOf, fill, fillFields, children,
        HeadCode.subst, SortCode.substAll, question, site, here]))

def meaning : Isolation.Meaning chosen (entries.map Prod.snd) where
  accepts := agrees
  external := by rintro (⟨_ | _⟩ | _ | _) <;> decide +kernel
  outside := by
    rintro _ i tag outside q e rfl
    change some (site q) = some i at tag
    rw [← Option.some.inj tag] at outside
    have yes : chosen (site q) = true := by cases q <;> decide +kernel
    exact (Bool.false_ne_true (outside.symm.trans yes)).elim
  respects := introductions

end Written

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  (X : Places V) (M : Places B.Names)

def ask (q : Test) (e : T B Γ elimination) : J B Γ :=
  match q with
  | .bounded => ⟨⟨.inl (⟨site .bounded, by decide +kernel⟩ : Fin judgmentCount), noSorts⟩, .cons e .nil⟩
  | .plain => ⟨⟨.inl (⟨site .plain, by decide +kernel⟩ : Fin judgmentCount), noSorts⟩, .cons e .nil⟩
  | .earlier => ⟨⟨.inl (⟨site .earlier, by decide +kernel⟩ : Fin judgmentCount), noSorts⟩, .cons e .nil⟩

theorem code_ask (q : Test) (e : T B Γ elimination) :
    codeJudgment numbers X M (plain (ask q e)) = Written.question q (tree X M e) := by
  cases q <;> rfl

structure Available (D : Query Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  data : D ⟨Γ, hs, ask .bounded large⟩
  small : D ⟨Γ, hs, ask .bounded EquationPermission.small⟩
  k : ∀ e, D ⟨Γ, hs, ask .bounded e⟩ → D ⟨Γ, hs, ask .bounded (withK e)⟩
  old : ∀ e, D ⟨Γ, hs, ask .bounded e⟩ → D ⟨Γ, hs, ask .bounded (inferred e)⟩
  base : D ⟨Γ, hs, ask .plain large⟩
  prop : D ⟨Γ, hs, ask .plain EquationPermission.small⟩
  any : D ⟨Γ, hs, ask .plain unbounded⟩
  keep : ∀ e, D ⟨Γ, hs, ask .plain e⟩ → D ⟨Γ, hs, ask .plain (inferred e)⟩
  origin : ∀ e, D ⟨Γ, hs, ask .earlier (inferred e)⟩
  pass : ∀ e, D ⟨Γ, hs, ask .earlier e⟩ → D ⟨Γ, hs, ask .earlier (withK e)⟩

include X M in
theorem available {D : Query Judged B → Prop} (d : (pageOf logicText).Closed B D) (hs : Facts Judged B Γ) :
    Available D hs := by
  have kept : ∀ r ∈ entries.map Prod.snd, r.KeptBy numbers X M (Recorded D) :=
    fun r mem => Isolation.available X M d (cover.site mem)
  have simple : ∀ r ∈ entries.map Prod.snd, r.isPlain = true := by decide +kernel
  have all := fun r mem => (keptBy_iff_plain (simple r mem)).mp (kept r mem) hs
  have elimMode {P : List Tree → Prop} {fields : List Arity} :
      ForValues numbers X M Γ P (([], .former 14 []) :: fields) ↔
        ∀ a : T B Γ elimination, ForValues numbers X M Γ (fun us => P (tree X M a :: us)) fields :=
    forValues_cons ([], elimination)
  simp only [entries, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, true_implies, fieldAt, SortCode.substAll, SortCode.subst, elimMode,
    forValues_nil, instanceOf, fill, fillFields, children, HeadCode.subst, here, Nat.reduceAdd,
    List.getElem?_cons_zero, Option.getD_some] at all
  have code (j : J B Γ) := hasTree_iff (N := numbers) (X := X) (M := M) (D := D) (hs := hs) j
  obtain ⟨a,b,c,e,f,g,h,i,j,k⟩ := all
  exact {
    data := (code _).mp a
    small := (code _).mp b
    k := fun t ok => (code _).mp (c t ((code _).mpr ok))
    old := fun t ok => (code _).mp (e t ((code _).mpr ok))
    base := (code _).mp f
    prop := (code _).mp g
    any := (code _).mp h
    keep := fun t ok => (code _).mp (i t ((code _).mpr ok))
    origin := fun t => (code _).mp (j t)
    pass := fun t ok => (code _).mp (k t ((code _).mpr ok)) }

set_option smartUnfolding false

/-- The declarations of an earlier edition infer their features from
the shape. A large recursor in such an edition can still have a
propositional source. -/
def allowed (q : Test) (v : Revision) (imp : Bool) (p : Recursors.Policy) : Prop :=
  match q with
  | .bounded => p.large = true ∨ imp = false
  | .plain => p.k = false
  | .earlier => v = .v436

open RecursorTarget (describe mode)

theorem necessary (q : Test) (v : Revision) (imp : Bool) (p : Recursors.Policy)
    (yes : Written.Holds q (tree (B := B) (Γ := Γ) X M (describe v imp p))) : allowed q v imp p := by
  cases q with
  | bounded =>
    change p.large = true ∨ imp = false
    by_cases dataset : p.large = true
    · exact .inl dataset
    have dropK (e : T B Γ elimination) :
        Written.Holds .bounded (tree X M (withK e)) → Written.Holds .bounded (tree X M e) := by
      intro h
      cases h with | k lo => exact lo
    have old (e : T B Γ elimination) :
        Written.Holds .bounded (tree X M (inferred e)) → Written.Holds .bounded (tree X M e) := by
      intro h
      cases h with | old lo => exact lo
    rw [describe] at yes
    have mark := show Written.Holds .bounded (tree (B := B) (Γ := Γ) X M (EquationPermission.annotate v (mode imp p))) from by
      split at yes
      · exact dropK _ yes
      · exact yes
    right
    apply Bool.eq_false_iff.mpr
    intro prop
    rw [mode,ite_eq_right dataset,ite_eq_left prop] at mark
    cases v with
    | v436 => exact nomatch old unbounded mark
    | v438 => exact nomatch mark
  | plain =>
    change p.k = false
    apply Bool.eq_false_iff.mpr
    intro h
    rw [describe, ite_eq_left h] at yes
    exact nomatch yes
  | earlier =>
    change v = .v436
    cases v with
    | v436 => rfl
    | v438 =>
      have dropK (e : T B Γ elimination) :
          Written.Holds .earlier (tree X M (withK e)) → Written.Holds .earlier (tree X M e) := by
        intro h
        cases h with | pass lo => exact lo
      rw [describe] at yes
      have mark : Written.Holds .earlier (tree (B := B) (Γ := Γ) X M (mode imp p)) := by
        split at yes
        · exact dropK _ yes
        · exact yes
      unfold mode at mark
      split at mark
      · exact nomatch mark
      · split at mark <;> exact nomatch mark

theorem Available.sufficient {D : Query Judged B → Prop} {hs : Facts Judged B Γ} (laws : Available D hs)
    (q : Test) (v : Revision) (imp : Bool) (p : Recursors.Policy)
    (yes : allowed q v imp p) :
    D ⟨Γ, hs, ask q (describe v imp p)⟩ := by
  cases q with
  | bounded =>
    have base : D ⟨Γ, hs, ask .bounded (mode imp p)⟩ := by
      unfold mode
      split
      · exact laws.data
      · next no =>
        rw [ite_eq_right (by simp [(show p.large = true ∨ imp = false from yes).resolve_left no])]
        exact laws.small
    have ann : D ⟨Γ, hs, ask .bounded (EquationPermission.annotate v (mode imp p))⟩ := by
      cases v with
      | v436 => exact laws.old _ base
      | v438 => exact base
    unfold describe
    split
    · exact laws.k _ ann
    · exact ann
  | plain =>
    have base : D ⟨Γ, hs, ask .plain (mode imp p)⟩ := by
      unfold mode
      split
      · exact laws.base
      · split
        · exact laws.any
        · exact laws.prop
    have noK : p.k = false := yes
    rw [describe, ite_eq_right (by simp [noK])]
    cases v with
    | v436 => exact laws.keep _ base
    | v438 => exact base
  | earlier =>
    have date : v = .v436 := yes
    rw [date, describe, EquationPermission.annotate]
    split
    · exact laws.pass _ (laws.origin _)
    · exact laws.origin _

variable [DecidableEq V] (C : GuardedPremises.Interpretation B)
    {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}

include X M

theorem derives_iff (lines : ∀ j, A j → Isolation.apart chosen j)
    (localFacts : ∀ j ∈ hs, Isolation.apart chosen j)
    (q : Test) (v : Revision) (imp : Bool) (p : Recursors.Policy) :
    DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨Γ, hs, ask q (describe v imp p)⟩ ↔ allowed q v imp p := by
  constructor
  · intro done
    have ok := Written.meaning.necessary X M cover.contains lines localFacts done
    exact necessary X M q v imp p (ok q _ (code_ask X M _ _))
  · intro yes D under _
    have granted := ((pageOf logicText).closed_logic B C D).mp
      ((closedOf_split _ C (ofClaims_of_fits fits_logic) D).mpr under)
    exact (available X M granted _).sufficient q v imp p yes

theorem declared_iff (lines : ∀ j, A j → Isolation.apart chosen j)
    (localFacts : ∀ j ∈ hs, Isolation.apart chosen j)
    {d : InductDecl} {t : InductiveType} {a : Features} (valid : Features.Permitted d t a)
    (q : Test) :
    DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨Γ, hs, ask q (EquationPermission.policy .v438 a)⟩ ↔
    match q with
    | .bounded => a.impredicative = false
    | .plain => a.k = false
    | .earlier => False := by
  have compatible : a.impredicative = true → a.large = false := by
    intro imp
    apply Bool.eq_false_iff.mpr
    intro big
    exact Bool.false_ne_true ((valid.eliminate big).1.symm.trans imp)
  rw [← RecursorTarget.declared a compatible, derives_iff X M C lines localFacts]
  cases q with
  | bounded =>
    exact ⟨fun h => h.elim (fun big => (valid.eliminate big).1) id, Or.inr⟩
  | plain => rfl
  | earlier => exact ⟨by nofun, False.elim⟩

/-- The inferred marker is observable even before the elimination
strategy for the block has been selected. -/
theorem earlier (e : T B Γ elimination) :
    DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨Γ, hs, ask .earlier (inferred e)⟩ := by
  intro D under _
  have granted := ((pageOf logicText).closed_logic B C D).mp
    ((closedOf_split _ C (ofClaims_of_fits fits_logic) D).mpr under)
  exact (available X M granted _).origin e

theorem excludes_any (lines : ∀ j, A j → Isolation.apart chosen j)
    (localFacts : ∀ j ∈ hs, Isolation.apart chosen j) :
    ¬ DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨Γ, hs, ask .bounded unbounded⟩ := by
  intro impossible
  have ok := Written.meaning.necessary X M cover.contains lines localFacts impossible
  exact nomatch ok .bounded _ (code_ask X M _ _)

section Fields

variable (Δ : List (Ty H V)) {U : Nat}
    {locals : Facts Judged B (LevelAgreement.context Δ U)}
    (lines : ∀ j, A j → Isolation.apart chosen j ∧ FieldLevels.Clear j ∧ LevelAgreement.separate j)
    (safe : ∀ j ∈ locals, Isolation.apart chosen j ∧ FieldLevels.Clear j ∧ LevelAgreement.separate j)
    {e : T B (LevelAgreement.context Δ U) elimination} {u l : VLevel}

omit [DecidableEq V] in
include safe in
theorem clean : ∀ j ∈ FieldLevels.ambient X M Δ locals, Isolation.apart chosen j := by
  intro j hj
  rcases List.mem_append.mp hj with param | other
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp param
    exact show chosen 2 = false by decide +kernel
  · exact (safe j other).1

include lines safe

open FieldLevels (origin ambient)

/-- The bounds read off the actual page imply the mathematical order
on levels. No structure flag is taken on trust. -/
theorem bound_iff (wu : u.WF U) (wl : l.WF U)
    (bounded : DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨LevelAgreement.context Δ U, ambient X M Δ locals, ask .bounded e⟩)
    (modern : ¬ DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨LevelAgreement.context Δ U, ambient X M Δ locals, ask .earlier e⟩) :
    DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨LevelAgreement.context Δ U, ambient X M Δ locals,
        FieldLevels.ask (origin X M Δ U u) (origin X M Δ U l) e⟩ ↔ u ≤ l := by
  rw [FieldLevels.derives_iff X M C Δ (fun j h => (lines j h).2) (fun j h => (safe j h).2) wu wl]
  refine ⟨?_, Or.inl⟩
  rintro (le | rfl | ⟨⟨f,rfl⟩,_⟩)
  · exact le
  · exact (excludes_any X M C (fun j h => (lines j h).1) (clean X M Δ safe) bounded).elim
  · exact (modern (earlier X M C f)).elim

/-- An explicitly marked structure has this guard for *every*
universe substitution, including those making the family a proposition. -/
theorem field_stable {a : Features} (wu : u.WF U) (wl : l.WF U)
    (bounded : DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨LevelAgreement.context Δ U, ambient X M Δ locals,
        ask .bounded (EquationPermission.policy .v438 a)⟩)
    (field : DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨LevelAgreement.context Δ U, ambient X M Δ locals,
        FieldLevels.ask (origin X M Δ U u) (origin X M Δ U l) (EquationPermission.policy .v438 a)⟩)
    (us : List VLevel) : FieldGuard.Pointwise (l.inst us) (u.inst us) := by
  apply FieldGuard.Pointwise.inst
  apply FieldGuard.Pointwise.of_le
  refine (bound_iff X M C Δ lines safe wu wl bounded ?_).mp field
  let p : Recursors.Policy := ⟨a.large && !a.impredicative, a.k, a.large⟩
  have eq : EquationPermission.policy (B := B) (Γ := LevelAgreement.context Δ U) .v438 a =
      describe .v438 a.impredicative p := by
    unfold EquationPermission.policy describe mode EquationPermission.kind p
    cases a.impredicative <;> cases a.large <;> rfl
  rw [eq, derives_iff X M C (fun j m => (lines j m).1) (clean X M Δ safe)]
  exact fun h => nomatch (show Revision.v438 = Revision.v436 from h)

/-- Boundedness and the field-size question alone cannot justify a
cross-edition projection shortcut. The historical large tag on Prop
satisfies both questions at a data field. The independent index or
proof-field check is therefore essential. This asserts only the two
premises, without claiming that the whole hypothetical block is formed. -/
theorem legacy_control :
    let facts := ambient X M Δ locals
    let askHere := fun j => DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨LevelAgreement.context Δ U, facts, j⟩
    askHere (ask .bounded (inferred large)) ∧
    askHere (ask .earlier (inferred large)) ∧
    askHere (FieldLevels.ask (origin X M Δ U (.succ .zero)) (origin X M Δ U .zero)
      (inferred large)) ∧
    ¬ FieldGuard.Pointwise .zero (.succ .zero) := by
  intro facts askHere
  refine ⟨?_, earlier X M C _, ?_, fun h => ?_⟩
  · have legal := derives_iff X M C (fun j h => (lines j h).1)
      (clean X M Δ safe) .bounded .v436 true ⟨true,false,true⟩
    exact legal.mpr (Or.inl rfl)
  · exact (FieldLevels.derives_iff X M C Δ (fun j h => (lines j h).2)
      (fun j h => (safe j h).2) (a := .succ .zero) (b := .zero) trivial trivial _).mpr
      (.inr (.inr ⟨⟨_,rfl⟩,rfl⟩))
  · exact Nat.succ_ne_zero 0 (h [] rfl)

end Fields

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EliminationTags
