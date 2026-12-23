module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedHeaderDeterminacy
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedRowPartitions
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-!
# A provider with an actual indexed judgment telescope

The operation and judgment sections declare Nat, the indexed family
TagValue, its constructor Tag, and three headers. Both dependent
field maps are checked as typed substitutions in those declarations.
The middle map increases the arity, and the next one changes the
index and constructs a correspondingly changed value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Rows

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Motion

open Mettapedia.GSLT.LanguageDef.ModuleSource
open JudgmentTelescopes (Section Header)

def objects : Section := .objects (.inductives [
  ⟨"Nat",[],[],.name "Type",
    [⟨"Zero",[],.name "Nat"⟩,⟨"Succ",[⟨"n",.name "Nat"⟩],.name "Nat"⟩]⟩,
  ⟨"TagValue",[],[⟨"n",.name "Nat"⟩],.name "Type",
    [⟨"Tag",[⟨"n",.name "Nat"⟩],.app (.name "TagValue") (.name "n")⟩]⟩])

def simple : Header := ⟨"mark",[⟨"",[],.name "Nat"⟩],[],.ordinary,none,false⟩

def indexed (label index value : String) : Header :=
  ⟨label,[⟨index,[],.name "Nat"⟩],[⟨value,[],.app (.name "TagValue") (.name index)⟩],
    .ordinary,none,false⟩

def source := indexed "mark" "n" "v"
def target := indexed "view" "k" "t"

def programFor (h : Header) := DependentJudgments.compile ["Rows"] [objects,.judgments [h]]

def nat {n : Nat} : Term n := .const `Nat
def zero {n : Nat} : Term n := .const `Zero
def succ {n : Nat} (x : Term n) : Term n := .app (.const `Succ) x
def value {n : Nat} (x : Term n) : Term n := .app (.const `TagValue) x
def tag {n : Nat} (x : Term n) : Term n := .app (.const `Tag) x

def plain : Signature := [⟨simple,1,.snoc .nil nat⟩]
def pair (h : Header) : Signature := [⟨h,2,.snoc (.snoc .nil nat) (value (.var 0))⟩]

def mark {n : Nat} (x : Term n) : Call plain n := ⟨⟨0,by decide⟩,fun _ => x⟩
def typedPair {n : Nat} (h : Header) (x y : Term n) : Call (pair h) n :=
  ⟨⟨0,Nat.zero_lt_succ _⟩,Fin.cases y (Fin.cases x Fin.elim0)⟩

def row {n : Nat} (h : Header) (x : Term n) := typedPair h x (tag x)

def expand (fixed : Bool) : Templates plain (pair target) :=
  ⟨id,fun i => match i with
    | ⟨0,_⟩ => row (n:=1) target (if fixed then zero else .var 0)⟩

def shift (h : Header) : Templates (pair h) (pair target) :=
  ⟨id,fun i => match i with
    | ⟨0,_⟩ => row (n:=2) target (succ (.var 1))⟩

set_option maxHeartbeats 0
set_option maxRecDepth 70000

def selected := (DependentJudgments.assemble [objects]).toOption

theorem decoded : selected.isSome := by kernel_reflexivity
def entry := selected.get decoded
def lang (ds : Signature) : Language := ⟨["Rows"],entry,ds,[]⟩

theorem compiled :
    programFor simple = .ok (lang plain) ∧
    programFor source = .ok (lang (pair source)) ∧
    programFor target = .ok (lang (pair target)) := by
  constructor
  · kernel_reflexivity
  · constructor <;> kernel_reflexivity

def tests (qs : List Check) := (propose entry 10 qs).isSome

theorem good {qs : List Check} (ok : tests qs) : Valid entry qs := by
  obtain ⟨_,chosen⟩ := Option.isSome_iff_exists.mp ok
  exact proposed _ _ _ chosen

theorem declared :
    Formed (lang plain) ∧ Formed (lang (pair source)) ∧ Formed (lang (pair target)) := by
  refine ⟨(formed_iff _).mp (good ?_),(formed_iff _).mp (good ?_),(formed_iff _).mp (good ?_)⟩
  all_goals kernel_reflexivity

theorem expand_typed (fixed : Bool) :
    Typed (L := lang plain) (K := lang (pair target)) (expand fixed) := by
  refine ⟨(Typed.identity (lang plain)).constants,?_⟩
  intro i
  have ready : Valid entry (((expand fixed).body i).requirements
      ((plain.get i).telescope.mapConst (expand fixed).names)) := by
    refine good ?_
    match i with
    | ⟨0,_⟩ =>
      change tests ((row target (n := 1) (if fixed then zero else .var 0)).requirements
        (.snoc .nil nat))
      cases fixed <;> kernel_reflexivity
  exact ((slots_iff ..).mp ready).2

theorem shift_typed (h : Header) :
    Typed (L := lang (pair h)) (K := lang (pair target)) (shift h) := by
  refine ⟨(Typed.identity (lang (pair h))).constants,?_⟩
  intro i
  have ready : Valid entry (((shift h).body i).requirements
      (((pair h).get i).telescope.mapConst (shift h).names)) := by
    refine good ?_
    match i with
    | ⟨0,_⟩ =>
      change tests ((row target (n := 2) (succ (.var 1))).requirements
        (.snoc (.snoc .nil nat) (value (.var 0))))
      kernel_reflexivity
  exact ((slots_iff ..).mp ready).2

theorem composed :
    Typed (L := lang plain) (K := lang (pair target)) ((expand false).thenMap (shift target)) :=
  (expand_typed false).compose (shift_typed target)

#print axioms compiled
#print axioms declared
#print axioms expand_typed
#print axioms shift_typed
#print axioms composed

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Rows
