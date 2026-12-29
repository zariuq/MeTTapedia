module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedTypedInstallation
public import Mettapedia.GSLT.Compilation.Correctness.OrderedDependentPartitions
public import Mettapedia.GSLT.Compilation.Correctness.DependentMapReplay
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-!
# Checked dependent declarations for the published rows

The source and receiving signatures share Nat and TagValue.
A judgment image inserts a Tag constructed from the input field.
Each declaration and each of the three inference images is checked
before the particular provider receipts are read.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Indexed

open DependentJudgments (Language Call Term)
open Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentTelescopes (Rule)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments.Headers

def statement (image : Bool) (x : Pattern) : Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Call :=
  if image then ⟨"view",[x,.apply "Tag" [x]]⟩ else ⟨"mark",[x]⟩

def clause (image : Bool) (label : String) (term : Pattern) : Rule :=
  ⟨label,[],[],statement image term,none,[]⟩

def program (image : Bool) :=
  DependentJudgments.compile ["Rows"] [Rows.objects,
    .judgments [if image then Rows.target else Rows.simple],
    .inferences [clause image "First" zero,clause image "Next" one,clause image "Again" zero]]

def reify {ds : DependentJudgments.Signature} (c : Call ds 0) : Call ds 0 :=
  ⟨c.index,(DependentJudgments.vector _ (DependentJudgments.forward c.values)).get
    (Option.isSome_of_eq_some ((DependentJudgments.vector_iff _ c.values).mpr rfl))⟩

theorem reify_eq {ds : DependentJudgments.Signature} (c : Call ds 0) : reify c = c := by
  unfold reify
  have eq := (DependentJudgments.vector_iff (DependentJudgments.forward c.values) c.values).mpr rfl
  exact congrArg (Call.mk c.index) (Option.some.inj ((Option.some_get _).trans eq))

def fact {ds : DependentJudgments.Signature} (label : String) (c : Call ds 0) :
    DependentJudgments.Inference ds :=
  ⟨label,0,.nil,[],reify c⟩

def first : Term 0 := Rows.zero
def next : Term 0 := Rows.succ Rows.zero

def plain : Language :=
  {Rows.lang Rows.plain with instructions :=
    [fact "First" (Rows.mark first),fact "Next" (Rows.mark next),fact "Again" (Rows.mark first)]}

def display : Language :=
  {Rows.lang (Rows.pair Rows.target) with instructions :=
    [fact "First" (Rows.row Rows.target first),fact "Next" (Rows.row Rows.target next),
     fact "Again" (Rows.row Rows.target first)]}

set_option maxHeartbeats 0
set_option maxRecDepth 70000

theorem declarations :
    program false = .ok plain ∧ program true = .ok display := by
  constructor <;> kernel_reflexivity

theorem source_ready : (DependentJudgments.propose plain.entry 10 plain.declarations).isSome := by
  kernel_reflexivity

theorem target_ready : (DependentJudgments.propose display.entry 10 display.declarations).isSome := by
  kernel_reflexivity

def formation := (DependentJudgments.propose plain.entry 10 plain.declarations).get source_ready
def formed := (DependentJudgments.propose display.entry 10 display.declarations).get target_ready

theorem checked_source : DependentJudgments.replay plain.entry plain.declarations formation :=
  by kernel_reflexivity

theorem checked_target : DependentJudgments.replay display.entry display.declarations formed :=
  by kernel_reflexivity

def expansion : DependentJudgments.Direct plain display where
  templates := Rows.expand false
  image i := match i with
    | ⟨0,_⟩ => ⟨⟨0,by decide⟩,Fin.elim0⟩
    | ⟨1,_⟩ => ⟨⟨1,by decide⟩,Fin.elim0⟩
    | ⟨2,_⟩ => ⟨⟨2,by decide⟩,Fin.elim0⟩

theorem expansion_checked : expansion.check 10 := by kernel_reflexivity

theorem realized : DependentJudgments.Realizes (L := plain) (K := display) (Rows.expand false) :=
  expansion.checked ((DependentJudgments.verified plain).mp ⟨_,checked_source⟩) expansion_checked

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Indexed
