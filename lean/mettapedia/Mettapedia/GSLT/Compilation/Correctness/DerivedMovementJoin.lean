module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementOffered
public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameChanged

import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop

/-!
# A genuine rule with an image consisting of an equation

Map the endpoints of Launch to Pending and Resume in the installed
server. A representative change is necessary. A reflexive change,
a different equation position and the reverse direction all fail.
Two accepted proofs will have visibly different request costs.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Join

open Frames
open Ordered.ConvertedJobs (old new pending resume templates middleProof longer)
open Mettapedia.GSLT.Control
open EngineCoded.Schematic.Uniform.Conversion (Claim)

def action := templates pending resume rfl rfl
def term := OperatorTemplates.term action
theorem natural : SyntaxAction term := .templates _

def input : Ticket ⟨Shop.source⟩ := ⟨.fire Shop.input.val,Shop.input.property⟩
def request := Path.single input.val input.property

def permit : Command → Quiet → Option Quiet
  | .fire e,key =>
    match e.place,e.focus.proof with
    | [],.rule 1 _ _ => some key
    | _,_ => none
  | .convert ..,_ => none

def program : Reader ⟨Shop.source⟩ ⟨Shop.target⟩ Quiet :=
  Quiet.reader _ term permit

theorem selected (k : Quiet) : permit input.val k = some k := by
  have source : Shop.input.val = Ordered.ConvertedJobs.requested.event :=
    congrArg Ordered.Call.event (Ordered.ConvertedJobs.call _)
  change permit (.fire Shop.input.val) k = some k
  rw [source]
  rfl

theorem starts : term input.val.first = pending := by kernel_reflexivity
theorem finishes : term input.val.last = resume := by kernel_reflexivity

theorem distinct : term input.val.first ≠ term input.val.last := by
  rw [starts,finishes]
  decide +kernel

theorem no_deletion : program.result request [.erase] = none := by
  apply (Reader.failed program input _).mpr
  change (permit input.val _).bind _ = _
  rw [selected,Option.bind_some]
  erw [Quiet.image,dite_eq_right distinct]
  rfl

abbrev claim := Claim.conv pending resume

def checked (p : Proof) :=
  p.verify Shop.target.provider Shop.target.definition claim

def checks (source dest : AuthoredCompilation.Declaration) :=
  [OperatorTemplates.Typing.signature source.language dest.language action,
    middleProof.verify Ordered.Native.Converted.server dest.language claim,
    longer.verify Ordered.Native.Converted.server dest.language claim,
    (Proof.raw 0 pending resume).verify Ordered.Native.Converted.server dest.language claim,
    Proof.refl.verify Ordered.Native.Converted.server dest.language claim,
    middleProof.reverse.verify Ordered.Native.Converted.server dest.language claim]

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem installed : Ordered.ConvertedJobs.pair checks = some [true,true,true,false,false,false] := by
  kernel_reflexivity

theorem uses (p : Proof) :
    checked p = p.verify Ordered.Native.Converted.server new.definition claim :=
  congrArg₂ (fun e l => p.verify e l claim) Shop.later.provider Shop.later.language

theorem typed_and_tested :
    OperatorTemplates.Typing.signature old.definition new.definition action ∧
    checked middleProof ∧ checked longer ∧
    ¬checked (Proof.raw 0 pending resume) ∧ ¬checked .refl ∧ ¬checked middleProof.reverse := by
  have yes := installed
  simp only [Ordered.ConvertedJobs.pair,Ordered.ConvertedJobs.client_eq,
    Ordered.ConvertedJobs.server_eq,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq,checks,List.cons.injEq,and_true] at yes
  simp only [uses,Bool.not_eq_true]
  exact yes

def response (p : Proof) (ok : checked p) : Path Shop.target :=
  Path.single (.convert pending resume p) ok

theorem respond (p : Proof) (ok : checked p) :
    program.result request [.explain p] = some (response p ok) :=
  Quiet.answer (Y := ⟨Shop.target⟩) input _ p (selected _) starts finishes ok

theorem verify_iff (p : Proof) :
    (program.result request [.explain p]).isSome ↔ checked p :=
  Quiet.offered (Y := ⟨Shop.target⟩) input _ p (selected _) starts finishes

end Join

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
