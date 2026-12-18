module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofChecks
public import Mettapedia.GSLT.Compilation.Correctness.DiagramReader
public import Mettapedia.GSLT.Compilation.Correctness.ListedRepresentatives

/-!
# Effective diagrams of typed proof families

Each stage lists the chosen observations of a parsed language. Distinct
positions remain distinct even if they contain identical applications.
A map on the list carries one interpretation of the syntax, and must
send every listed occurrence to the checked image at its selected index.

Path equality here compares receiving occurrence indices. An equality
only of terms, proof lengths or declaration labels cannot license it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapTypeExpr mapTypeExpr_comp mapTypeExpr_id)
open LanguageDef.WellSorted (FreeTypeContext)
open ContextualReduction (Judgment)
open Control.OperatorTemplates (Action term compose applied unit)
open ReplacementInterpretations

open PresentedRoutes (ArrowEquality DiagramReader assemble assemble_iff)
open ListedRepresentatives (ranks ranks_onto)

namespace Table

structure Data where
  stage : Stage
  size : Nat
  rows : Fin size → Record stage

def Data.family (A : Data) : Family :=
  ⟨A.stage,Fin A.size,fun i => (A.rows i).data⟩

abbrev Object := InducedCategory Family Data.family
abbrev underlying := inducedFunctor Data.family

def Data.position (A : Data) (i : Fin A.size) : A.family.Original :=
  ⟨i,(A.rows i).valid⟩

theorem at_position (A : Data) (i : A.family.Original) : A.position i.val = i := rfl

variable {A B C : Object}

abbrev Support (f : A ⟶ B) := {m : Interpretation // Acts m f.hom.pick}

def value (f : A ⟶ B) (i : Fin A.size) : Fin B.size := (f.hom.pick (A.position i)).val

def compare (f g : A ⟶ B) := (List.finRange A.size).all fun i =>
  decide (value f i = value g i)

theorem compare_iff (f g : A ⟶ B) : compare f g ↔ f = g := by
  constructor
  · intro test
    apply InducedCategory.hom_ext
    apply Arrow.ext
    funext x
    have eq : value f x.val = value g x.val :=
      of_decide_eq_true (List.all_eq_true.mp test x.val (List.mem_finRange _))
    exact Subtype.ext eq
  · rintro rfl
    simp [compare]

def equality : ArrowEquality Object where
  Support := Support
  ident _ := ⟨Interpretation.identity,fun i => Interpretation.ident i.property⟩
  combine a b := ⟨a.val.comp b.val,fun i => (a.property i).comp (b.property _)⟩
  compare {_ _ f g} _ _ := compare f g
  exact _ _ := compare_iff _ _

def respects (A B : Data) (m : Interpretation) (positions : Fin A.size → Fin B.size) :=
  (List.finRange A.size).all fun i => Record.check m (A.rows i) (B.rows (positions i))

def choose (A B : Data) (positions : Fin A.size → Fin B.size) (i : A.family.Original) :=
  B.position (positions i.val)

theorem respects_iff (A B : Data) (m : Interpretation) (positions : Fin A.size → Fin B.size) :
    respects A B m positions ↔ Acts m (choose A B positions) := by
  simp only [respects,List.all_eq_true,Record.check_iff]
  exact ⟨fun h i => h i.val (List.mem_finRange _),fun h i _ => h (A.position i)⟩

def issue (A B : Object) (m : Interpretation) (positions : Fin A.size → Fin B.size) :
    Option (equality.Arrow A B) :=
  if yes : respects A B m positions then
    let valid := (respects_iff A B m positions).mp yes
    let f : A.family ⟶ B.family := ⟨choose A B positions,m,valid⟩
    some ⟨InducedCategory.homMk f,m,valid⟩
  else none

theorem issue_iff (A B : Object) (m : Interpretation) (positions : Fin A.size → Fin B.size) :
    (issue A B m positions).isSome ↔ Acts m (choose A B positions) := by
  rw [← respects_iff]
  unfold issue
  split <;> simp_all

structure Specification where
  syntaxMap : Interpretation
  slots : List Nat

def Specification.send (s : Specification) (A B : Object) :
    Option (Fin A.size → Fin B.size) := do
  guard (s.slots.length = A.size)
  assemble fun i => do
    let j ← s.slots[i.val]?
    if h : j < B.size then some ⟨j,h⟩ else none

theorem Specification.sent (s : Specification) (A B : Object) (positions : Fin A.size → Fin B.size) :
    s.send A B = some positions ↔ s.slots = (List.finRange A.size).map (fun i => (positions i).val) := by
  unfold send
  by_cases size : s.slots.length = A.size
  · simp only [guard,size,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def,assemble_iff]
    constructor
    · intro seen
      apply List.ext_getElem (by simp [size])
      intro i hi _
      let k : Fin A.size := ⟨i,by omega⟩
      obtain ⟨j,atSlot,ok⟩ := Option.bind_eq_some_iff.mp (seen k)
      split at ok
      · have given : s.slots[i] = j := by
          exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans atSlot)
        exact given.trans ((congrArg Fin.val (Option.some.inj ok)).trans (by simp [k]))
      · contradiction
    · intro eq i
      rw [eq]
      simp
  · simp [guard,size,show s.slots ≠ (List.finRange A.size).map (fun i => (positions i).val)
      from fun eq => size (by rw [eq];simp)]

def read (A B : Object) (s : Specification) (_ : Nat) :=
  (s.send A B).bind (issue A B s.syntaxMap)

theorem reads_iff (A B : Object) (s : Specification) (n : Nat) :
    (read A B s n).isSome ↔ ∃ positions : Fin A.size → Fin B.size,
      s.slots = (List.finRange A.size).map (fun i => (positions i).val) ∧
        Acts s.syntaxMap (choose A B positions) := by
  simp only [read,Option.isSome_iff_exists,Option.bind_eq_some_iff,s.sent,← issue_iff]
  constructor
  · rintro ⟨f,positions,same,hit⟩
    exact ⟨positions,same,_,hit⟩
  · rintro ⟨positions,same,f,hit⟩
    exact ⟨f,positions,same,hit⟩

#print axioms compare_iff
#print axioms reads_iff

end Table
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
