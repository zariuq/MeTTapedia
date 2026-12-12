module

public import Mettapedia.GSLT.Compilation.IndexedDataFormationGuest
public import Mettapedia.GSLT.LanguageDef.ModuleSource.IndexedNatVecSourceControls
public import Mettapedia.GSLT.Compilation.IndexedDataFormationSource
public meta import Mettapedia.GSLT.Compilation.IndexedDataFormationSource
public meta import Mettapedia.GSLT.Compilation.IndexedDataFormationGuest
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.IndexedNatVecSourceControls

@[expose] public section

/-! # The authored IndexedNatVec module as an executable formation program

The examples retain both layers of vector indexing, including a vector
of length-two vectors. The scope-only family check also admits an
alternative length-preserving constructor, which this specialization
rejects before emitting its rules.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.IndexedDataFormation.Controls

open Mettapedia.GSLT.LanguageDef
open ModuleSource
open InductiveSyntax

def source := IndexedNatVecSourceControls.IndexedNatVec.module
def labels : Labels := ⟨"Nat","Zero","Succ","Vec","Nil","Cons"⟩
def installed : Program := ⟨labels,program⟩

theorem from_file : install source = some installed := by rfl

def apps (s : String) (xs : List Term) : Term := xs.foldl Term.app (.name s)
def num : Nat → Term
  | 0 => .name "Zero"
  | n+1 => apps "Succ" [num n]

def vec (a k : Term) := apps "Vec" [a,k]
def literal (a : Term) : List Term → Term
  | [] => apps "Nil" [a]
  | x :: xs => apps "Cons" [a,num xs.length,x,literal a xs]

def nat := Term.name "Nat"
def pairType := vec nat (num 2)
def pairs := literal pairType [literal nat [num 3,num 1],literal nat [num 0,num 4]]

/-- The positive answer for the actual nested example follows from the
constructor derivations and the exact execution theorem. -/
theorem nested_accepted : installed.answer? pairs (vec pairType (num 2)) = some true := by
  apply (answer_iff from_file ..).mpr
  let a := vector natural (numeral 2)
  let xs := [vectorLiteral natural [numeral 3,numeral 1],vectorLiteral natural [numeral 0,numeral 4]]
  refine ⟨vectorLiteral a xs,vector a (numeral 2),rfl,rfl,?_⟩
  apply literal_formed (.vector .natural (numeral_formed 2)) xs
  intro x member
  simp only [xs,List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl
  · apply literal_formed .natural [numeral 3,numeral 1]
    intro x h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl <;> apply numeral_formed
  · apply literal_formed .natural [numeral 0,numeral 4]
    intro x h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl <;> apply numeral_formed

#guard installed.answer? pairs (vec pairType (num 2)) == some true
#guard installed.answer? pairs (vec pairType (num 1)) == some false
#guard installed.answer? (literal nat [num 3]) (vec nat (num 0)) == some false
#guard installed.answer? (literal nat [literal nat []]) (vec nat (num 1)) == some false
#guard installed.answer? (apps "Cons" [nat,num 1,num 3,apps "Nil" [nat]]) (vec nat (num 2)) == some false
#guard installed.answer? (.arrow nat nat) (.name "Type") == none

def other (indexChanges : Bool) : Module :=
  let n := Term.name "Number"
  let T := Term.name "Type"
  let A := Term.name "Element"
  let k := Term.name "extent"
  let numberFamily : Family := ⟨"Number",[],[],T,
    [⟨"Z",[],n⟩,⟨"S",[⟨"prior",n⟩],n⟩]⟩
  let seqFamily : Family := ⟨"Seq",[⟨"Element",T⟩],[⟨"size",n⟩],T,
    [⟨"Empty",[],apps "Seq" [A,.name "Z"]⟩,
     ⟨"Push",[⟨"extent",n⟩,⟨"value",A⟩,⟨"remaining",apps "Seq" [A,k]⟩],
        apps "Seq" [A,if indexChanges then apps "S" [k] else k]⟩]⟩
  { imports := [], name := "Alternative", theories := [⟨"Data",[],.extend none [.inductives [numberFamily,seqFamily]]⟩],
    entry := some (["Data"],[]) }

def alternateLabels : Labels := ⟨"Number","Z","S","Seq","Empty","Push"⟩

theorem renamed_labels_and_fields : install (other true) = some ⟨alternateLabels,program⟩ := by rfl

theorem scoped_different_dependency :
    IndexedNatVecSource.check ⟨"Number","Z","S","Seq","Element"⟩ (other false) = true ∧
    install (other false) = none := by constructor <;> rfl

#guard ((install (other true)).bind fun p => p.answer?
  (apps "Push" [.name "Number",.name "Z",.name "Z",apps "Empty" [.name "Number"]])
  (apps "Seq" [.name "Number",apps "S" [.name "Z"]])) == some true

end Mettapedia.GSLT.Compilation.IndexedDataFormation.Controls

end
