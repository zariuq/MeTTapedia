module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedIndexedRules
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedTypedDirect
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.Compilation.Correctness.DependentReplay
import all Mettapedia.GSLT.Compilation.Correctness.DependentMapReplay
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-!
# A checked split into two instantiated families

Three proof-bearing source rows admit three dependent logs.
The image supplies two occurrences at the zero index and a single
occurrence at its successor. At the second local rank of the first
table, both the original and the translated proofs refer to Again.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Indexed

open DependentJudgments.Headers
open TypedRows (Fact)
open RowPartitions (positions select)
open Hosting.Premises.ReturnReplay (Move)

def cite : Fin 3 → DependentJudgments.Citation plain
  | ⟨0,_⟩ => .rule ⟨0,by decide⟩ .nil [] Fin.elim0
  | ⟨1,_⟩ => .rule ⟨1,by decide⟩ .nil [] Fin.elim0
  | ⟨2,_⟩ => .rule ⟨2,by decide⟩ .nil [] Fin.elim0

def proposal (i : Fin 3) : Option (DependentJudgments.Record plain) := do
  let ticket ← DependentJudgments.suggest plain 10 (cite i)
  return [.enter ticket,.test,.yield ()]

set_option maxHeartbeats 0
set_option maxRecDepth 70000

theorem prepared (i : Fin 3) : (proposal i).isSome := by
  fin_cases i <;> kernel_reflexivity

def log (i : Fin 3) := (proposal i).get (prepared i)
def input := [log 0,log 1,log 2]

abbrev Source := Fact .presentation plain 0
abbrev Target := Fact .presentation display 0

def read (logs : List (DependentJudgments.Record plain)) : Option (List Source) :=
  TypedRows.pairRows plain .nil written logs

def imageRows (logs : List (DependentJudgments.Record plain)) : Option (List Target) :=
  (read logs).bind (List.mapM (TypedRows.move expansion 10 .nil formation formed))

theorem input_eq (logs : List (DependentJudgments.Record plain)) :
    TypedRows.build catalog batch plain .nil formation logs = read logs := by
  erw [TypedRows.build,ite_eq_left checked_source,published]
  rfl

theorem output_eq (logs : List (DependentJudgments.Record plain)) :
    TypedRows.project catalog batch expansion 10 .nil formation formed logs = imageRows logs := by
  erw [TypedRows.project,input_eq]
  rfl

theorem verified : (read input).isSome := by kernel_reflexivity

theorem transferred : (imageRows input).isSome := by kernel_reflexivity

def prior := (read input).get verified
def result := (imageRows input).get transferred

theorem checked : TypedRows.build catalog batch plain .nil formation input = some prior :=
  (input_eq input).trans (Option.some_get _).symm

theorem sent : TypedRows.project catalog batch expansion 10 .nil formation formed input = some result :=
  (output_eq input).trans (Option.some_get _).symm

theorem wrong_log :
    imageRows [log 0,log 0,log 2] = none ∧ imageRows [log 0,log 1] = none ∧
    imageRows [log 0,log 1,log 2,log 0] = none := by
  constructor
  · kernel_reflexivity
  constructor <;> kernel_reflexivity

theorem split :
    positions TypedRows.key ("mark",[Rows.nat]) prior = [0,1,2] ∧
    positions TypedRows.key Rows.atZero result = [0,2] ∧
    positions TypedRows.key Rows.atSucc result = [1] ∧
    TypedRows.declarations result =
      [(Rows.atZero,[[first,Rows.tag first],[first,Rows.tag first]]),
       (Rows.atSucc,[[next,Rows.tag next]])] := by
  constructor
  · kernel_reflexivity
  constructor
  · kernel_reflexivity
  constructor <;> kernel_reflexivity

def opening {L : DependentJudgments.Language} : DependentJudgments.Record L → Option Nat
  | .enter ticket :: _ =>
    match ticket.citation with
    | .rule i .. => some i.val
    | _ => none
  | _ => none

def history (x : Target) : Nat × Option Nat × Option Nat :=
  (x.origin.2,(input[x.origin.2]?).bind opening,opening x.proof)

theorem proof_positions :
    (select TypedRows.key Rows.atZero result).map history = [(0,some 0,some 0),(2,some 2,some 2)] ∧
    (select TypedRows.key Rows.atSucc result).map history = [(1,some 1,some 1)] := by
  constructor <;> kernel_reflexivity

theorem receipt_order : result.map Fact.origin = written :=
  (TypedRows.order sent).trans published

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Indexed
