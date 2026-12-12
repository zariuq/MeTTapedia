module

public import Mettapedia.Languages.MeTTa.HE.RawBindingNarrowing

/-!
# Name support of a raw binding comparison

Representatives are named coordinates even when a class has a value.
The value can refer to a variable not listed as a member of any class.
The support of a read includes the request and every offered frame,
not just the frames retained by the caller's loop check.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation

open Spec.Eval.Entry (Value)
open RawBindingScopeExit (Class Frame)
open RawBindingNarrowing (payloadNames)

def classSupport (group : Class) : List String :=
  group.members ++ group.representative :: payloadNames group

def frameSupport (frame : Frame) : List String :=
  frame.flatMap classSupport

def wordSupport (word : List Frame) : List String :=
  word.flatMap frameSupport

def replySupport (reply : Reply) : List String :=
  reply.elim [] wordSupport

def termSupport (value : Value) : List String := atomVariables value.erase

def Edit.support : Edit → List String
  | .binding name value => name :: termSupport value
  | .equality first second => [first,second]

def Request.support : Request → List String
  | .atoms first second => termSupport first ++ termSupport second
  | .lists first second seeds => first.flatMap termSupport ++ second.flatMap termSupport ++ wordSupport seeds
  | .merge first second => frameSupport first ++ frameSupport second
  | .edit frame changed => frameSupport frame ++ changed.support

def readSupport (event : Request × Reply) : List String :=
  event.1.support ++ replySupport event.2

end Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation
