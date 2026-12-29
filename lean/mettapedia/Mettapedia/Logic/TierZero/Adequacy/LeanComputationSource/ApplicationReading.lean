module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContextualAssumptions
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.RelativeInduction
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering the arguments used in synthesis

When the function type is an explicit product we know which
argument question was answered. Keep the question at its original
scope. Elsewhere conversion may have to expose a product.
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

namespace ApplicationReading

open Mettapedia.GSLT.LanguageDef
open SignatureIndexedABT (Term Fields)
open SignatureIndexedABT.Scheme (supplied fill fillFields children)
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table supplied
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open LocalSyntax (sort sortOp piOp pi app appOp)
open LocalJudgments (known)
open ConstantSchemes (statement)


/-- Only the entry points of application synthesis and their direct
dependencies are observed. Nothing is assumed about conversion of
non-product heads. -/
def typeAt : Nat := evaluated% (judgmentNames.idxOf "type")
def appliesAt : Nat := evaluated% (judgmentNames.idxOf "applies")
def declaredAt : Nat := evaluated% (judgmentNames.idxOf "declared")
def valuedAt : Nat := evaluated% (judgmentNames.idxOf "valued")
def activeAt : Nat := evaluated% (judgmentNames.idxOf "active")
def lookupAt : Nat := evaluated% (judgmentNames.idxOf "lookup")
def valueAtIndex : Nat := evaluated% (judgmentNames.idxOf "vlookup")

def watch (i : Nat) : Bool :=
  [typeAt,appliesAt,declaredAt,valuedAt,activeAt,lookupAt,valueAtIndex].contains i

def synthesizes (e t : Tree) : Tree :=
  .node (.judgment typeAt []) (.cons 0 e (.cons 0 t .nil))

/-- The last port is a function of expressions. Its lambda is
part of the argument, with one body binder. -/
def family (B : Tree) : Tree :=
  .node (.lambda (.former 0 []) (.former 0 [])) (.cons 1 B .nil)

def applies (f a S A B : Tree) : Tree :=
  .node (.judgment appliesAt []) (.cons 0 f (.cons 0 a (.cons 0 S (.cons 0 A (.cons 0 (family B) .nil)))))

def declared (x t : Tree) : Tree :=
  .node (.judgment declaredAt []) (.cons 0 x (.cons 0 t .nil))

def valued (x v t : Tree) : Tree :=
  .node (.judgment valuedAt []) (.cons 0 x (.cons 0 v (.cons 0 t .nil)))

def active (x : Tree) : Tree := .node (.judgment activeAt []) (.cons 0 x .nil)

/-- At a visible product use its actual domain. Computation can
supply a product only at a head that is neither a product nor a sort. -/
def MayCompute (S : Tree) := ∀ A B, S ≠ pi A B ∧ S ≠ sort A

def Opens (S A B : Tree) := S = pi A B ∨ MayCompute S

/-- Keep the subapplication at each step. This recovers the application
premises even when a result type ignores an argument entirely. -/
inductive Spelling (R : Tree → Prop) (hs : List Tree) : Tree → Tree → Prop
  | argument {i T} : known (.idx i) T ∈ hs → Spelling R hs (.idx i) T
  | constant {h S v} : R (saysTree h (statement S v)) → Spelling R hs (constTree h) S
  | apply {f a S A B} : Spelling R hs f S → Opens S A B →
      R (applies f a S A B) → Spelling R hs (app f a) (B.substituteMany (supplied 0 [a]))
  | other {h fs T} : h ≠ appOp → h ≠ constHead → Spelling R hs (.node h fs) T

/-- A local definition records its type and its value separately.
The computation rule for a valued variable requires both observations. -/
def Plain (hs : List Tree) :=
  ∀ t ∈ hs, (statedBy t).any watch = true →
    (∃ i A, t = known (.idx i) A) ∨ ∃ i v A, t = LocalJudgments.defined (.idx i) v A

inductive Observation (R : Tree → Prop) (hs : List Tree) : Tree → Prop
  | lookup {i T} : known (.idx i) T ∈ hs → Observation R hs (known (.idx i) T)
  | value {i v T} : LocalJudgments.defined (.idx i) v T ∈ hs →
      Observation R hs (LocalJudgments.defined (.idx i) v T)
  | definition {i v T} : known (.idx i) T ∈ hs → LocalJudgments.defined (.idx i) v T ∈ hs →
      Observation R hs (valued (.idx i) v T)
  | declaration {i T} : known (.idx i) T ∈ hs → Observation R hs (declared (.idx i) T)
  | computation {S} : MayCompute S → Observation R hs (active S)
  | synthesis {e T} : Spelling R hs e T → Observation R hs (synthesizes e T)
  | application {f a S A B} : Spelling R hs f S → Opens S A B → Observation R hs (applies f a S A B)
  | other {t} : (statedBy t).any watch = false → Observation R hs t

variable {R : Tree → Prop} {hs : List Tree} {f a S A B t v : Tree}

theorem assumed (R : Tree → Prop) (plain : Plain hs) (mem : t ∈ hs) : Observation R hs t := by
  by_cases chosen : (statedBy t).any watch = true
  · rcases plain _ mem chosen with ⟨i,T,rfl⟩ | ⟨i,v,T,rfl⟩
    · exact .lookup mem
    · exact .value mem
  · exact .other (Bool.eq_false_iff.mpr chosen)

theorem Observation.variableAt (ok : Observation R hs (known f S)) :
    ∃ i, f = .idx i ∧ known f S ∈ hs := by
  cases ok with
  | lookup m => exact ⟨_,rfl,m⟩
  | other h => cases h

theorem Observation.variableType (ok : Observation R hs (declared f S)) : Spelling R hs f S := by
  cases ok with
  | declaration m => exact .argument m
  | other h => cases h

theorem Observation.valueAt (ok : Observation R hs (LocalJudgments.defined f v S)) :
    LocalJudgments.defined f v S ∈ hs := by
  cases ok with
  | value m => exact m
  | other h => cases h

theorem Observation.valuedAt (ok : Observation R hs (valued f v S)) :
    ∃ i, f = .idx i ∧ known f S ∈ hs ∧ LocalJudgments.defined f v S ∈ hs := by
  cases ok with
  | definition ty val => exact ⟨_,rfl,ty,val⟩
  | other h => cases h

theorem Observation.no_value (missing : LocalJudgments.defined f v S ∉ hs) :
    ¬ Observation R hs (LocalJudgments.defined f v S) := fun ok => missing ok.valueAt

theorem Observation.no_valued (missing : known f S ∉ hs ∨ LocalJudgments.defined f v S ∉ hs) :
    ¬ Observation R hs (valued f v S) := by
  intro ok
  obtain ⟨_,_,ty,val⟩ := ok.valuedAt
  exact missing.elim (fun h => h ty) (fun h => h val)

theorem Observation.head (ok : Observation R hs (active S)) : MayCompute S := by
  cases ok with
  | computation h => exact h
  | other h => cases h

theorem Observation.type (ok : Observation R hs (synthesizes f S)) : Spelling R hs f S := by
  cases ok with
  | synthesis h => exact h
  | other h => cases h

theorem Observation.applied (ok : Observation R hs (applies f a S A B)) :
    Spelling R hs f S ∧ Opens S A B := by
  cases ok with
  | application typed opens => exact ⟨typed,opens⟩
  | other h => cases h

def Read (R : SequentCode → Prop) (q : SequentCode) :=
  Plain q.hypotheses → Observation (fun t => R {q with conclusion := t}) q.hypotheses q.conclusion


theorem Spelling.lookup {i : Nat} (typed : Spelling R hs (.idx i) S) :
    known (.idx i) S ∈ hs := by
  cases typed with | argument h => exact h

theorem Spelling.named {h : Tree} (typed : Spelling R hs (constTree h) S) :
    ∃ v, R (saysTree h (statement S v)) := by
  cases typed with
  | constant h => exact ⟨_,h⟩
  | other _ bad => exact (bad rfl).elim

theorem Spelling.call (typed : Spelling R hs (app f a) t) :
    ∃ S A B, Spelling R hs f S ∧ Opens S A B ∧ R (applies f a S A B) ∧
      t = B.substituteMany (supplied 0 [a]) := by
  cases typed with
  | apply fn step fact => exact ⟨_,_,_,fn,step,fact,rfl⟩
  | other bad _ => exact (bad rfl).elim

theorem Opens.product {U V : Tree} (ok : Opens (pi A B) U V) : A = U ∧ B = V := by
  rcases ok with same | reduce
  · cases same
    exact ⟨rfl,rfl⟩
  · exact ((reduce A B).1 rfl).elim

theorem Opens.no_sort {l : Tree} : ¬ Opens (sort l) A B := by
  rintro (impossible | reduce)
  · cases impossible
  · exact (reduce l l).2 rfl

end ApplicationReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
