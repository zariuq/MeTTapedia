module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Isolation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EquationPermission
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LevelAgreement
public import Mettapedia.Languages.Lean.Spec.Versions.Recursors
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Levels
import all Init.Data.Repr

/-!
# The target universe of a recursor

A recursor with an extra universe parameter can target a sort at every
well-scoped level. Without it the target in its declaration is literally
Prop. This is a question about forming the recursor head, before conversion
of its type. In particular K cannot add a universe parameter, and changing
the permitted equations cannot change the type of the recursor.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorTarget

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

open Lean4Lean (VLevel)
open EquationPermission (elimination large small unbounded withK inferred)
open LevelAgreement (lvl zero equation)
open Recursors (Policy)

def place : Nat := evaluated% (judgmentNames.idxOf "into")
def entries : List (Nat × InferenceCode) := evaluated%
  (["IntoAny", "IntoProp", "IntoUnbounded", "IntoK", "EarlierInto"].map fun n => (names.idxOf n, codeOf n))
def chosen (i : Nat) := Nat.beq i place

theorem cover : Scattered chosen entries where
  read := by kernel_reflexivity
  only := by kernel_reflexivity

namespace Written

def question (e m : Tree) : Tree :=
  .node (.judgment place []) (.cons 0 e (.cons 0 m .nil))

def prop : Tree := .node (.operation 0 []) .nil

inductive Target : Tree → Tree → Prop
  | large (m) : Target (.node (.operation 40 []) .nil) m
  | small : Target (.node (.operation 41 []) .nil) prop
  | unbounded : Target (.node (.operation 42 []) .nil) prop
  | withK {e m} : Target e m → Target (.node (.operation 43 []) (.cons 0 e .nil)) m
  | inferred {e m} : Target e m → Target (.node (.operation 61 []) (.cons 0 e .nil)) m

def agrees (t : Tree) : Prop := ∀ e m, t = question e m → Target e m

theorem introductions : ∀ r ∈ entries.map Prod.snd, r.Keeps fun q =>
    (∀ h ∈ q.hypotheses, agrees h) → agrees q.conclusion := by
  simp only [entries, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro sorts values Δ hs premises given
    simp [agrees, instanceOf, fill, fillFields, children, HeadCode.subst, SortCode.substAll, question, place, here]
  · exact .large _
  · exact .small
  · exact .unbounded
  · exact .withK (premises _ List.mem_cons_self (by simpa [PremiseCode.sequent, lift_nothing] using given) _ _
      (by simp [PremiseCode.sequent, instanceOf, fill, fillFields, children, HeadCode.subst,
                SortCode.substAll, question, place, here]))
  · exact .inferred (premises _ List.mem_cons_self (by simpa [PremiseCode.sequent, lift_nothing] using given) _ _
      (by simp [PremiseCode.sequent, instanceOf, fill, fillFields, children, HeadCode.subst,
                SortCode.substAll, question, place, here]))

def meaning : Isolation.Meaning chosen (entries.map Prod.snd) where
  accepts := agrees
  external := by rintro (⟨_ | _⟩ | _ | _) <;> decide +kernel
  outside := by
    rintro _ i tag outside e m rfl
    change some place = some i at tag
    rw [← Option.some.inj tag] at outside
    contradiction
  respects := introductions

end Written

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  (X : Places V) (M : Places B.Names)

def ask (e : T B Γ elimination) (m : T B Γ lvl) : J B Γ :=
  ⟨⟨.inl (⟨place, by decide +kernel⟩ : Fin judgmentCount), noSorts⟩, .cons e (.cons m .nil)⟩

theorem code_ask (e : T B Γ elimination) (m : T B Γ lvl) :
    codeJudgment numbers X M (plain (ask e m)) =
      Written.question (EquationPermission.tree X M e) (LevelAgreement.tree X M m) := rfl

structure Available (D : Query Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  any : ∀ m, D ⟨Γ, hs, LevelAgreement.equation m m⟩ → D ⟨Γ, hs, ask large m⟩
  prop : D ⟨Γ, hs, ask small zero⟩
  allFields : D ⟨Γ, hs, ask unbounded zero⟩
  k : ∀ e m, D ⟨Γ, hs, ask e m⟩ → D ⟨Γ, hs, ask (withK e) m⟩
  historical : ∀ e m, D ⟨Γ, hs, ask e m⟩ → D ⟨Γ, hs, ask (inferred e) m⟩

include X M in
theorem available {D : Query Judged B → Prop} (d : (pageOf logicText).Closed B D) (hs : Facts Judged B Γ) :
    Available D hs := by
  have kept : ∀ r ∈ entries.map Prod.snd, r.KeptBy numbers X M (Recorded D) :=
    fun r mem => Isolation.available X M d (cover.site mem)
  have plainRules : ∀ r ∈ entries.map Prod.snd, r.isPlain = true := by decide +kernel
  have all := fun r mem => (keptBy_iff_plain (plainRules r mem)).mp (kept r mem) hs
  have elimMode {P : List Tree → Prop} {fields : List Arity} :
      ForValues numbers X M Γ P (([], .former 14 []) :: fields) ↔
        ∀ a : T B Γ elimination, ForValues numbers X M Γ (fun us => P (EquationPermission.tree X M a :: us)) fields :=
    forValues_cons ([], elimination)
  have levelMode {P : List Tree → Prop} {fields : List Arity} :
      ForValues numbers X M Γ P (([], .former 1 []) :: fields) ↔
        ∀ a : T B Γ lvl, ForValues numbers X M Γ (fun us => P (LevelAgreement.tree X M a :: us)) fields :=
    forValues_cons ([], lvl)
  simp only [entries, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, true_implies, fieldAt, SortCode.substAll, SortCode.subst, elimMode,
    levelMode, forValues_nil, instanceOf, fill, fillFields, children, HeadCode.subst, here, Nat.reduceAdd,
    List.getElem?_cons_zero, Option.getD_some] at all
  have code (j : J B Γ) := hasTree_iff (N := numbers) (X := X) (M := M) (D := D) (hs := hs) j
  obtain ⟨a, b, c, e, f⟩ := all
  exact {
    any := fun m ok => (code _).mp (a m ((code _).mpr ok))
    prop := (code _).mp b
    allFields := (code _).mp c
    k := fun t m ok => (code _).mp (e t m ((code _).mpr ok))
    historical := fun t m ok => (code _).mp (f t m ((code _).mpr ok)) }

set_option smartUnfolding false

/-- The extra parameter comes before the original ones. -/
def arguments (q : Policy) (m : VLevel) (ls : List VLevel) : List VLevel :=
  if q.large then m :: ls else ls

theorem arity (d : InductDecl) (q : Policy) (m : VLevel) {ls : List VLevel} (n : ls.length = d.uvars) :
    (arguments q m ls).length = q.arity d := by
  unfold arguments Policy.arity
  split <;> simp [n]

theorem target (q : Policy) (m : VLevel) (ls : List VLevel) :
    q.target.instL (arguments q m ls) = .sort m ↔ q.large = true ∨ m = .zero := by
  unfold Policy.target arguments
  cases q.large <;> simp [Expr.instL, VLevel.inst, eq_comm]

/-- Historical propositional families may be large. In that case the
old rule about the sizes of their fields comes from the revision marker,
not the unbounded tag reserved for small recursors. -/
def mode (imp : Bool) (q : Policy) : T B Γ elimination :=
  if q.large then large else if imp then unbounded else small

def describe (v : Revision) (imp : Bool) (q : Policy) : T B Γ elimination :=
  let e := EquationPermission.annotate v (mode imp q)
  if q.k then withK e else e

theorem declared (a : Features) (compatible : a.impredicative = true → a.large = false) :
    describe (B := B) (Γ := Γ) .v438 a.impredicative (Recursors.declared a) =
      EquationPermission.policy .v438 a := by
  unfold describe Recursors.declared mode EquationPermission.policy EquationPermission.kind
  by_cases h : a.impredicative = true
  · simp [h, compatible h]
  · simp [h]

theorem respect (v : Revision) (imp : Bool) (q : Policy) (t : Tree)
    (h : Written.Target (EquationPermission.tree (B := B) (Γ := Γ) X M (describe v imp q)) t) :
    q.large = true ∨ t = Written.prop := by
  have K (a : T B Γ elimination) :
      Written.Target (EquationPermission.tree X M (withK a)) t → Written.Target (EquationPermission.tree X M a) t := by
    change Written.Target (.node (.operation 43 []) (.cons 0 (EquationPermission.tree X M a) .nil)) t → _
    intro ok
    cases ok with | withK h => exact h
  have I (a : T B Γ elimination) :
      Written.Target (EquationPermission.tree X M (EquationPermission.annotate v a)) t →
        Written.Target (EquationPermission.tree X M a) t := by
    cases v with
    | v436 =>
      change Written.Target (.node (.operation 61 []) (.cons 0 (EquationPermission.tree X M a) .nil)) t → _
      intro ok
      cases ok with | inferred h => exact h
    | v438 => exact fun x => x
  have direct : Written.Target (EquationPermission.tree (B := B) (Γ := Γ) X M (mode imp q)) t := by
    apply I
    simp only [describe] at h
    split at h
    · exact K _ h
    · exact h
  unfold mode at direct
  split at direct
  · exact Or.inl (by assumption)
  · right
    split at direct <;> cases direct <;> rfl

theorem only_zero (Δ : List (Ty H V)) {U : Nat} {m : VLevel} (wf : m.WF U)
    (same : LevelAgreement.tree X M (LevelAgreement.encode (LevelAgreement.parameters X M Δ U) m) = Written.prop) :
    m = .zero := by
  rw [LevelAgreement.tree_encode] at same
  simp only [LevelAgreement.code_parameter] at same
  cases m with
  | zero => rfl
  | param i =>
    have inside : i < U := wf
    simp [write, LevelAgreement.positions, inside, Written.prop] at same
  | succ | max | imax => simp [write, Written.prop] at same

theorem Available.target {D : Query Judged B → Prop} {hs : Facts Judged B Γ} (a : Available D hs)
    (v : Revision) (imp : Bool) (q : Policy) (m : T B Γ lvl) (eq : D ⟨Γ, hs, LevelAgreement.equation m m⟩)
    (permitted : q.large = true ∨ m = zero) : D ⟨Γ, hs, ask (describe v imp q) m⟩ := by
  have body : D ⟨Γ, hs, ask (mode imp q) m⟩ := by
    unfold mode
    split
    · exact a.any m eq
    · next no =>
      rw [permitted.resolve_left no]
      split
      · exact a.allFields
      · exact a.prop
  have marked : D ⟨Γ, hs, ask (EquationPermission.annotate v (mode imp q)) m⟩ := by
    cases v with
    | v436 => exact a.historical _ _ body
    | v438 => exact body
  simp only [describe]
  split
  · exact a.k _ _ marked
  · exact marked

variable [DecidableEq V] (C : GuardedPremises.Interpretation B)

open LevelAgreement (context hypotheses parameters encode)

/-- Read the answer against the actual instantiated result type. A
level parameter of the declaration cannot introduce an "into" fact. -/
theorem derives_iff {A : ClosedJudgment Judged B → Prop} (issued : ∀ j, A j → Isolation.apart chosen j)
    (Δ : List (Ty H V)) {U : Nat} {hs : Facts Judged B (context Δ U)}
    (localFacts : ∀ j ∈ hs, Isolation.apart chosen j)
    (v : Revision) (imp : Bool) (q : Policy) {m : VLevel} (wf : m.WF U) (ls : List VLevel) :
    DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨context Δ U, hypotheses X M Δ U ++ hs,
        ask (describe v imp q) (encode (parameters X M Δ U) m)⟩ ↔
       q.target.instL (arguments q m ls) = .sort m := by
  rw [target]
  constructor
  · intro derived
    have facts : ∀ j ∈ hypotheses X M Δ U ++ hs, Isolation.apart chosen j := by
      intro j hj
      rcases List.mem_append.mp hj with h | h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
        exact show chosen 2 = false by decide +kernel
      · exact localFacts j h
    have ok := Written.meaning.necessary X M cover.contains issued facts derived
    exact (respect (Γ := context Δ U) X M v imp q _ (ok _ _ (code_ask X M _ _))).imp_right
      (only_zero X M Δ wf)
  · intro allowed D under _
    have granted := ((pageOf logicText).closed_logic B C D).mp
      ((closedOf_split _ C (ofClaims_of_fits fits_logic) D).mpr under)
    refine (available X M granted _).target v imp q _ ?_ (allowed.imp_right fun h => ?_)
    · exact LevelAgreement.closed_of_equal X M granted Δ hs
        (LevelInferences.equal_iff.mpr ⟨wf, wf, VLevel.equiv_def.mpr (fun _ => rfl)⟩)
    · rw [h]
      rfl

/-- A request in the later format may omit large elimination.
Use the block's own permission proof to exclude contradictory flags. -/
theorem declared_iff {A : ClosedJudgment Judged B → Prop} (issued : ∀ j, A j → Isolation.apart chosen j)
    (Δ : List (Ty H V)) {U : Nat} {hs : Facts Judged B (context Δ U)}
    (localFacts : ∀ j ∈ hs, Isolation.apart chosen j)
    {d : InductDecl} {t : InductiveType} {a : Features} (valid : Features.Permitted d t a)
    {m : VLevel} (wf : m.WF U) (ls : List VLevel) :
    DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨context Δ U, hypotheses X M Δ U ++ hs,
        ask (EquationPermission.policy .v438 a) (encode (parameters X M Δ U) m)⟩ ↔
      (Recursors.declared a).target.instL (arguments (Recursors.declared a) m ls) = .sort m := by
  have compat : a.impredicative = true → a.large = false := by
    intro imp
    apply Bool.eq_false_iff.mpr
    intro large
    exact Bool.false_ne_true ((valid.eliminate large).1.symm.trans imp)
  rw [← declared a compat]
  exact derives_iff X M C issued Δ localFacts _ _ _ wf ls

/-- K and the equation permission are independent of the arity.
A small recursor may have equations in the earlier release and
none in the later release. Neither permits a nonzero motive level. -/
theorem small_control (d : InductDecl) (k computes : Bool) (ls : List VLevel) :
    let q : Policy := ⟨false,k,computes⟩
    q.arity d = d.uvars ∧ q.target.instL (arguments q .zero ls) = .sort .zero ∧
      q.target.instL (arguments q (.succ .zero) ls) ≠ .sort (.succ .zero) := by
  exact ⟨rfl, (target _ _ _).mpr (.inr rfl), fun h => by
    have := (target _ _ _).mp h
    cases this <;> contradiction⟩

/-- The extra slot is used. Even when the first universe of the
family is zero, a large recursor can have a nonzero target. -/
theorem large_control (d : InductDecl) (k computes : Bool) (ls : List VLevel) :
    let q : Policy := ⟨true,k,computes⟩
    q.arity d = d.uvars + 1 ∧
      q.target.instL (arguments q (.succ .zero) (.zero :: ls)) = .sort (.succ .zero) :=
  ⟨rfl, (target _ _ _).mpr (.inl rfl)⟩

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorTarget
