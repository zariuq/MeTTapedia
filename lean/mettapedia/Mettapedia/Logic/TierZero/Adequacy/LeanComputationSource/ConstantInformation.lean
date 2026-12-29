module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstantSchemes
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalSteps
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# What can an ordinary declaration authorize?

The local calculus of terms and levels survives intact. A library
adds names, type schemes and the transparent bodies of definitions.
No other declaration can be inferred from those observations.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace ConstantInformation

open Mettapedia.GSLT.LanguageDef
open SignatureIndexedABT (Term Fields)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open Lean4Lean (VLevel)
open LocalJudgments (Sound Context)
open ConstantSchemes (EntryAt Same)
open UnseenValues (issuedJudgment saysJudgment operationOf secondOf)

def sameJudgment : Nat := evaluated% (judgmentNames.idxOf "same")
def blockedNames : List Nat := evaluated%
  (["instance","structure","earlierRecord","selectField","representation","numerals","computes","takes"].map
    judgmentNames.idxOf)
def blocked (i : Nat) := blockedNames.contains i
def sensitive (i : Nat) :=
  i == issuedJudgment || i == saysJudgment || i == sameJudgment || blocked i

def query (tag : Nat) (x y : Tree) : Tree :=
  .node (.judgment tag []) (.cons 0 x (.cons 0 y .nil))

abbrev given := query issuedJudgment
abbrev states := query saysJudgment
abbrev same := query sameJudgment

variable {D : ConstantTable.Table} {U n i : Nat} {s t a b h g : Tree}
    {hs : List Tree} {Δ : List SortCode} {Γ : List Spec.LocalDecl} {q : SequentCode}

/-- Tracking these three judgments is enough to rule out an appeal
to a primitive family, quotient or literal in an ordinary library. -/
inductive Information (D : ConstantTable.Table) (U n : Nat) : Tree → Prop
  | outside {t : Tree} {i : Nat} : statedBy t = some i → sensitive i = false → Information D U n t
  | published {i : Nat} {t : Tree} :
      EntryAt D i t → Information D U n (given (LocalSyntax.name i) t)
  | opening {h t : Tree} : ConstantSchemes.Says D U n h t → Information D U n (states h t)
  | agreement {h g : Tree} : Same U n h g → Information D U n (same h g)

structure SupportedQuery (D : ConstantTable.Table) (q : SequentCode) : Prop where
  core : Sound D q
  facts : ∀ U Γ, LocalJudgments.Context D U Γ q.hypotheses →
    Information D U Γ.length q.conclusion

theorem regular (tag : statedBy q.conclusion = some i)
    (other : sensitive i = false) (sound : Sound D q) : SupportedQuery D q :=
  ⟨sound,fun _ _ _ => .outside tag other⟩

theorem hypothesis (mem : t ∈ hs) : SupportedQuery D ⟨Δ,hs,t⟩ := by
  refine ⟨LocalJudgments.hypothesis mem,fun U Γ context => ?_⟩
  have fact := context _ mem
  change Information D _ _ t
  cases fact with
  | parameter => exact .outside (i := 2) rfl rfl
  | family => exact .outside (i := LocalJudgments.memberAt) rfl rfl
  | variableAt => exact .outside (i := 1) rfl rfl
  | valueAt => exact .outside (i := 3) rfl rfl

theorem SupportedQuery.published (h : SupportedQuery D ⟨Δ,hs,given s t⟩) (ctx : LocalJudgments.Context D U Γ hs) :
    ∃ i, s = LocalSyntax.name i ∧ EntryAt D i t := by
  have view : Information D U Γ.length (given s t) := h.facts U Γ ctx
  cases view with
  | outside tag away => cases tag; cases away
  | published known => exact ⟨_,rfl,known⟩

theorem SupportedQuery.opening (p : SupportedQuery D ⟨Δ,hs,states h t⟩) (ctx : LocalJudgments.Context D U Γ hs) :
    ConstantSchemes.Says D U Γ.length h t := by
  have view : Information D U Γ.length (states h t) := p.facts U Γ ctx
  cases view with
  | outside tag away => cases tag; cases away
  | opening known => exact known

theorem SupportedQuery.agreement (p : SupportedQuery D ⟨Δ,hs,same h g⟩) (ctx : LocalJudgments.Context D U Γ hs) :
    Same U Γ.length h g := by
  have view : Information D U Γ.length (same h g) := p.facts U Γ ctx
  cases view with
  | outside tag away => cases tag; cases away
  | agreement known => exact known

theorem SupportedQuery.no_blocked (p : SupportedQuery D ⟨Δ,hs,t⟩) (ctx : LocalJudgments.Context D U Γ hs)
    (tag : statedBy t = some i) (no : blocked i = true) : False := by
  have view : Information D U Γ.length t := p.facts U Γ ctx
  cases view with
  | outside atHead away =>
    cases Option.some.inj (atHead.symm.trans tag)
    simp [sensitive,no] at away
  | published | opening | agreement => cases tag; cases no


theorem shell (yes : ConstantSchemes.Says D U n h t) :
    operationOf t = some UnseenValues.saysOperation ∨
      operationOf t = some UnseenValues.levelsOperation := by
  cases yes with
  | @view _ k _ _ _ _ _ _ _ _ _ =>
    cases k with
    | zero => exact .inl rfl
    | succ => exact .inr rfl

/-- An operation at the root of a scheme survives instantiation,
including instantiation by arbitrary binder bodies. -/
def special : SchemeTree → Bool
  | .node (.inl (.judgment i []))
      (.cons 0 _ (.cons 0 (.node (.inl (.operation label _)) _) .nil)) =>
    i == saysJudgment && !(label == UnseenValues.saysOperation || label == UnseenValues.levelsOperation)
  | _ => false

theorem excluded {p : SchemeTree} (bad : special p = true)
    (sorts : List SortCode) (vs : List Tree)
    (law : SupportedQuery D ⟨Δ,hs,instanceOf sorts vs 0 p⟩)
    (ctx : LocalJudgments.Context D U Γ hs) : False := by
  match p, bad with
  | .node (.inl (.judgment i []))
      (.cons 0 _ (.cons 0 (.node (.inl (.operation label _)) _) .nil)), bad =>
    rw [special,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at bad
    obtain ⟨rfl,bad⟩ := bad
    have allowed := shell (law.opening ctx)
    change some label = some UnseenValues.saysOperation ∨
        some label = some UnseenValues.levelsOperation at allowed
    simp only [Option.some.injEq] at allowed
    exact Bool.false_ne_true (bad.symm.trans (by simpa using allowed))

def obstructed (c : InferenceCode) :=
  c.premises.any fun a => a.binders.isEmpty && a.hypotheses.isEmpty &&
    ((judgmentOf a.judgment).any blocked || special a.judgment)

/-- The decisive premise has the same assumptions and variables as
the conclusion. None of the other premises is needed for exclusion. -/
theorem obstruction {c : InferenceCode} (bad : obstructed c = true)
    (sorts : List SortCode) (vs : List Tree)
    (args : ∀ a ∈ c.premises, SupportedQuery D (a.sequent sorts vs Δ hs))
    (ctx : LocalJudgments.Context D U Γ hs) : False := by
  obtain ⟨p,hit,test⟩ := List.any_eq_true.mp bad
  simp only [Bool.and_eq_true,List.isEmpty_iff,Bool.or_eq_true] at test
  obtain ⟨⟨empty,quiet⟩,fail⟩ := test
  have law := args p hit
  rw [PremiseCode.sequent,empty,quiet,List.length_nil,List.map_nil,List.nil_append,LocalSteps.no_lift] at law
  rcases fail with missing | foreign
  · obtain ⟨_,eq,no⟩ := exists_judgment missing
    exact law.no_blocked ctx (statedBy_instanceOf _ _ _ eq) no
  · exact excluded foreign sorts vs law ctx

theorem obstructed_keeps {c : InferenceCode} (tag : judgmentOf c.conclusion = some i)
    (away : i ≠ 2) (bad : obstructed c = true) : c.Keeps (SupportedQuery D) := by
  intro sorts vs Δ hs args
  have original := statedBy_instanceOf sorts vs 0 tag
  refine ⟨⟨fun ρ _ => LevelAgreement.other original ?_ ρ,?_,fun _ _ ctx => (obstruction bad sorts vs args ctx).elim⟩,
    fun _ _ ctx => (obstruction bad sorts vs args ctx).elim⟩
  · change Nat.beq i 2 = false
    exact Bool.eq_false_iff.mpr (fun x => away (Nat.eq_of_beq_eq_true x))
  · intro _ _ _ noted
    exact (away (Option.some.inj (original.symm.trans noted))).elim

theorem untouched {c : InferenceCode} (tag : judgmentOf c.conclusion = some i)
    (ordinary : sensitive i = false) (covered : c.Keeps (Sound D)) :
    c.Keeps (SupportedQuery D) := by
  intro sorts vs Δ hs args
  exact regular (statedBy_instanceOf sorts vs 0 tag) ordinary
    (covered sorts vs Δ hs (fun a h => (args a h).core))

end ConstantInformation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
