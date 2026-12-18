module

public import Mettapedia.GSLT.Control.FrameEnumeration
public meta import Mettapedia.GSLT.Control.FrameEnumeration

/-!
# Fresh openings and occurrence choices

A primitive can return a literal name. Trying that name as the binder's
opening would accidentally turn a free result into a bound variable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.FrameEnumeration.Examples

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (openBVar)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames)
open Mettapedia.GSLT.LanguageDef.Pattern (renameFVars)
open FairOccurrenceEnumeration (Enumerates)

def frames : FrameSet where
  argument _ _ _ _ := some ()
  port _ _ _ _ := some fun _ => ()
  element _ _ _ _ _ := some ()
  group _ _ _ _ := some (none,())

def readName : Pattern := .apply "Read" []
def literal : Pattern := .fvar ""
def bind (body : Pattern) : Pattern := .apply "Bind" [.lambda (some "x") body]

def returns (s t : Pattern) : Prop := s = readName ∧ t = literal

def answers (_ : Nat) (s : Pattern) := if s = readName then [literal] else []

theorem exact_answers (s : Pattern) : Enumerates (fun n => answers n s) (returns s) := by
  constructor
  · intro _ _ mem
    unfold answers at mem
    split at mem
    · exact ⟨by assumption,List.mem_singleton.mp mem⟩
    · contradiction
  · rintro _ ⟨rfl,rfl⟩
    exact ⟨0,fun _ _ => by simp [answers]⟩

theorem support : Supported frames returns [""] := by
  refine Or.inr ⟨⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl⟩,?_⟩
  rintro a b ha hb _ _ ⟨rfl,rfl⟩
  simp only [List.mem_singleton] at ha hb
  simp [returns,readName,literal,renameFVars,swapName,Ne.symm ha,Ne.symm hb]

theorem support_needed : ¬ Supported frames returns [] := by
  rintro (ports | ⟨_,symmetry⟩)
  · simpa [frames] using ports "" [] 0
  · have h := (symmetry "" "other" (by simp) (by simp) readName literal ⟨rfl,rfl⟩).2
    simp [literal,renameFVars,swapName] at h

theorem root_result {s t : Pattern} (h : FramedAt frames returns s [] t) :
    t = literal := by
  cases h with
  | root step => exact step.2

theorem no_capture :
    ¬ FramedAt frames returns (bind readName) [.port 0] (bind (.bvar 0)) := by
  generalize eq : bind (.bvar 0) = result
  intro h
  cases h with
  | @port _ _ _ b _ _ body' _ _ avoid _ arg binder opened =>
    obtain rfl : b = .lambda (some "x") readName := (Option.some.inj arg).symm
    simp only [binderOf_lambda,Option.some.injEq,Prod.mk.injEq] at binder
    obtain ⟨rfl,rfl⟩ := binder
    have body : body' = .bvar 0 := by simpa [bind,withBody] using eq.symm
    subst body'
    obtain ⟨n,fresh⟩ := opening_fresh 1 ("" :: avoid)
    obtain ⟨x,one⟩ := List.length_eq_one_iff.mp (opening_length 1 n)
    rw [one] at fresh
    have next := opened [x] rfl (by simp)
      (fun a ha h => fresh a ha (List.mem_cons_of_mem _ h))
    have bad : x = "" := by simpa [openNames,openBVar,literal] using root_result next
    exact fresh x (by simp) (by simp [bad])

theorem search_refuses_capture (n : Nat) :
    bind (.bvar 0) ∉ run frames [""] answers n [.port 0] (bind readName) :=
  fun found => no_capture (sound exact_answers support n _ _ _ found)

#guard run frames [""] answers 0 [.port 0] (bind readName) == []
#guard run frames [""] answers 1 [.port 0] (bind readName) == [bind literal]
#guard run frames [] answers 0 [.port 0] (bind readName) == [bind (.bvar 0)]

def double (p : Pattern) : Pattern := .apply "Pair" [.multiLambda 2 ["x","y"] p]

def emit (_ : Nat) : Pattern → List Pattern
  | .apply "Echo" [x] => [x]
  | _ => []

def pair : Pattern := .apply "Pair" [.bvar 1, .bvar 0]

#guard run frames [] emit 0 [.port 0] (double (.apply "Echo" [pair])) == [double pair]
#guard run frames [] emit 0 [.argument 0] (double (.apply "Echo" [pair])) == []

def three (ct : CollType) := Pattern.collection ct [readName,readName,.bvar 1] none
def emitGroup (_ : Nat) : Pattern → List Pattern
  | .collection _ [.apply "Read" [],.apply "Read" []] none => [literal]
  | _ => []

#guard run frames [""] answers 0 [.consume 0] (three .hashBag) ==
  [.collection .hashBag [literal,readName,.bvar 1] none]
#guard run frames [""] answers 0 [.consume 1] (three .hashBag) ==
  [.collection .hashBag [readName,literal,.bvar 1] none]
#guard run frames [] emitGroup 0 [.group [.retain,.consume,.stay]] (three .hashSet) ==
  [.collection .hashSet [literal,readName,.bvar 1] none]
#guard run frames [] emitGroup 0 [.group [.retain,.consume,.stay]] (three .hashBag) == []
#guard run frames [] emitGroup 0 [.segment 0 2] (three .vec) == [.collection .vec [literal,.bvar 1] none]
#guard run frames [] emitGroup 0 [.segment 0 2] (three .hashBag) == []

#print axioms support_needed
#print axioms search_refuses_capture

end Mettapedia.GSLT.Control.FrameEnumeration.Examples
