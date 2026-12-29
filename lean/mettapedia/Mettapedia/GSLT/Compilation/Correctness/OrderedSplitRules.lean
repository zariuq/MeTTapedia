module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSplitHistory
public import Mettapedia.GSLT.Compilation.Correctness.OrderedBatchUniform
public import Mettapedia.GSLT.Compilation.Correctness.OrderedOpenSchedules
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# The installed declarations of the open job

Only the field x in Together will vary. Its value lies below Box.
The two tests of y are identical, and the second phase consumes the
second occurrence. Both receiving declarations and the original are
read back from the same syntax certificate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native (Image Layout Schedule)

open Native (Mark)
open Substitution (liftBVars liftBVars_zero)
open Batch.Phase (direct front back)

inductive Leg where
  | source
  | early
  | late
  deriving DecidableEq

def beginAt (l : Leg) (u : Pattern) : Pattern :=
  match l with
  | .source => .apply "Step" [u]
  | .early => .apply "Pair" [u,u]
  | .late => .apply "Mid" [u]

def endAt (l : Leg) (u : Pattern) : Pattern :=
  match l with
  | .source => .apply "Return" [u]
  | .early => .apply "Mid" [u]
  | .late => .apply "Result" [u]

def inputName : Leg → String
  | .source => "Run"
  | .early => "Start"
  | .late => "Pending"

def outputName : Leg → String
  | .source => "Out"
  | .early => "Pending"
  | .late => "End"

def name : Leg → String
  | .source => "Together"
  | .early => "Front"
  | .late => "Back"

def leafName : Leg → String
  | .source => "Leaf"
  | .early => "First"
  | .late => "Last"

def rel (l : Leg) := if l = .source then "marked" else "approved"
def env (l : Leg) := if l = .source then Batch.source else Batch.target
def atom (l : Leg) := if l = .source then Batch.b else Batch.sealedA

def rootIndex : Leg → Nat
  | .source => 3
  | .early => 6
  | .late => 7

def leafIndex : Leg → Nat
  | .source => 2
  | .early => 4
  | .late => 5

def test (l : Leg) := Premise.relationQuery (rel l) [.fvar "y"]
def checkPremise := Premise.congruence (.apply "Check" [.fvar "v",.fvar "y"]) Batch.done
def leafPremise (l : Leg) := Premise.congruence (beginAt l (.fvar "x")) (endAt l (.fvar "x"))
def previous : Leg → List Premise
  | .source => [checkPremise,test .source,test .source]
  | .early => [checkPremise,test .early]
  | .late => [test .late]

def rule (l : Leg) : RewriteRule :=
  ⟨name l,[("v",.base "T"),("x",.base "T"),("y",.base "T")],leafPremise l :: previous l,
    .apply (inputName l) [.fvar "v",.fvar "x",.fvar "y"],
    .apply (outputName l) [.fvar "v",.fvar "x",.fvar "y"],none⟩

def apartRule : RewriteRule :=
  ⟨"Apart",[("v",.base "T"),("y",.base "T")],[.freshness ⟨"v",.fvar "y"⟩],
    .apply "Check" [.fvar "v",.fvar "y"],Batch.done,none⟩

def leafRule (l : Leg) : RewriteRule :=
  ⟨leafName l,[("x",.base "T")],[],beginAt l (.fvar "x"),endAt l (.fvar "x"),none⟩

abbrev body := Batch.Uniform.body

def book := [body.written,apartRule,leafRule .source,rule .source,
  leafRule .early,leafRule .late,rule .early,rule .late]

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem rules : entry.language.rewrites = book := by
  apply Option.some.inj
  rw [← Option.map_some (f := fun d : AuthoredCompilation.Declaration => d.language.rewrites),
    ← installed_eq]
  kernel_reflexivity

theorem declared (l : Leg) :
    entry.language.rewrites[rootIndex l]? = some (rule l) ∧
    entry.language.rewrites[leafIndex l]? = some (leafRule l) ∧
    entry.language.rewrites[1]? = some apartRule ∧
    entry.language.rewrites[0]? = some body.written := by
  rw [rules]
  cases l <;> exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms rules
#print axioms declared

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob
