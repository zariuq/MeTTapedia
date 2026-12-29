module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SetsOfSequents
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Portions
public import Mettapedia.GSLT.LanguageDef.SchemeSubstitution
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr

/-!
# A literal is never a projection-stable obstruction

The two judgments about literals and inhibited terms have different
introduction rules. For a bare literal the text requires a structure
without eta. A projection is inhibited only if its receiver is already
inhibited. These statements concern all inferences of the written page,
including the definitions of the further judgments.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef
open SignatureIndexedABT.Scheme (lift_nothing supplied)
open Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

namespace LiteralProtection

def blocked := evaluated% (judgmentNames.idxOf "inhibited")
def bare := evaluated% (judgmentNames.idxOf "bareLiteral")
def record := evaluated% (judgmentNames.idxOf "structure")
def lit := evaluated% (operationNames.idxOf "lean:lit")
def written := evaluated% (operationNames.idxOf "Written")
def field := evaluated% (operationNames.idxOf "Field")
def withoutEta := evaluated% (operationNames.idxOf "WithoutEta")

def claim (tag : Nat) (x : Tree) : Tree := .node (.judgment tag []) (.cons 0 x .nil)
def literal (x : Tree) : Tree := .node (.operation lit []) (.cons 0 x .nil)
def project (c k i v : Tree) : Tree :=
  .node (.operation field []) (.cons 0 c (.cons 0 k (.cons 0 i (.cons 0 v .nil))))

inductive Exposed : Tree → Prop
  | literal (x : Tree) : Exposed (LiteralProtection.literal x)
  | field {x : Tree} (c k i : Tree) : Exposed x → Exposed (project c k i x)

def Safe (t : Tree) := ∀ x, t = claim blocked x → ¬ Exposed x
def Protected (s : SequentCode) := (∀ h ∈ s.hypotheses, Safe h) → Safe s.conclusion

def slot (n : Nat) : SchemeTree := .node (.inr n) .nil

def receiver : PremiseCode := ⟨[],[],
  .node (.inl (.judgment blocked [])) (.cons 0 (slot 3) .nil)⟩

def projection : SchemeTree :=
  .node (.inl (.judgment blocked [])) (.cons 0
    (.node (.inl (.operation field [])) (.cons 0 (slot 0) (.cons 0 (slot 1)
      (.cons 0 (slot 2) (.cons 0 (slot 3) .nil))))) .nil)

def guard : PremiseCode := ⟨[],[],
  .node (.inl (.judgment record [])) (.cons 0 (slot 3) (.cons 0 (slot 16)
    (.cons 0 (slot 17) (.cons 0 (.node (.inl (.operation withoutEta [])) .nil)
      (.cons 0 (slot 18) (.cons 0 (slot 19) .nil))))))⟩

def word : SchemeTree :=
  .node (.inl (.judgment bare [])) (.cons 0
    (.node (.inl (.operation lit [])) (.cons 0
      (.node (.inl (.operation written [])) (.cons 0 (slot 0) (.cons 0 (slot 1) .nil))) .nil)) .nil)

def guarded (c : InferenceCode) :=
  (judgmentOf c.conclusion).any (· != bare) ||
    (c.conclusion.equal word && c.premises.any (guard.same ·))

def independent : SchemeTree → Bool
  | .node (.inl (.judgment _ [])) (.cons 0 (.node (.inl (.operation op [])) _) .nil) =>
    op != lit && op != field
  | _ => false

def separates (c : InferenceCode) :=
  (judgmentOf c.conclusion).any (· != blocked) || independent c.conclusion ||
    (c.conclusion.equal projection && c.premises.any (receiver.same ·))

theorem all_guards : codes.all guarded = true := by kernel_reflexivity
theorem all_projections : codes.all separates = true := by kernel_reflexivity

theorem requires_no_eta {c : InferenceCode} (site : c ∈ codes)
    (target : judgmentOf c.conclusion = some bare) : c.conclusion = word ∧ guard ∈ c.premises := by
  have required := List.all_eq_true.mp all_guards _ site
  simp only [guarded,target,Option.any_some,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
    SignatureIndexedABT.Term.equal_iff,List.any_eq_true,PremiseCode.same_iff] at required
  obtain ⟨same,_,here,rfl⟩ := required
  exact ⟨same,here⟩

theorem other {t : Tree} {i : Nat} (tag : statedBy t = some i) (apart : i ≠ blocked) : Safe t := by
  rintro x rfl
  exact (apart (Option.some.inj tag).symm).elim

def subjectOperation : Tree → Option Nat
  | .node _ (.cons _ (.node (.operation n _) _) _) => some n
  | _ => none

theorem independent_safe {t : SchemeTree} (ok : independent t = true)
    (sorts : List SortCode) (values : List Tree) : Safe (instanceOf sorts values 0 t) := by
  unfold independent at ok
  split at ok
  · obtain ⟨notLit,notField⟩ := Bool.and_eq_true_iff.mp ok
    intro x h bad
    cases bad
    · exact (bne_iff_ne.mp notLit) (Option.some.inj (congrArg subjectOperation h))
    · exact (bne_iff_ne.mp notField) (Option.some.inj (congrArg subjectOperation h))
  · cases ok

theorem inherited {c : InferenceCode} (head : c.conclusion = projection)
    (needs : receiver ∈ c.premises) : c.Keeps Protected := by
  intro sorts values Δ hs premises given
  have active := premises receiver needs
  let val (n : Nat) := (values[n]?.getD (.idx 0)).substituteMany (supplied 0 [])
  have earlier : Safe (claim blocked (val 3)) := by
    exact active (by simpa [receiver,PremiseCode.sequent,lift_nothing] using given)
  intro x eq bad
  change instanceOf sorts values 0 c.conclusion = claim blocked x at eq
  rw [head] at eq
  change claim blocked (project (val 0) (val 1) (val 2) (val 3)) = claim blocked x at eq
  cases eq
  cases bad with
  | field _ _ _ inner => exact earlier _ rfl inner

theorem preserved : ∀ c ∈ codes, c.Keeps Protected := by
  intro c site
  have test := List.all_eq_true.mp all_projections c site
  rcases Bool.or_eq_true_iff.mp test with before | step
  · intro sorts values Δ hs premises given
    rcases Bool.or_eq_true_iff.mp before with apart | head
    · obtain ⟨i,key,off⟩ := exists_judgment apart
      exact other (statedBy_instanceOf _ _ _ key) (bne_iff_ne.mp off)
    exact independent_safe head sorts values
  obtain ⟨same,known⟩ := Bool.and_eq_true_iff.mp step
  obtain ⟨p,mem,eq⟩ := List.any_eq_true.mp known
  obtain rfl := (PremiseCode.same_iff _ _).mp eq
  exact inherited ((SignatureIndexedABT.Term.equal_iff ..).mp same) mem

end LiteralProtection
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
