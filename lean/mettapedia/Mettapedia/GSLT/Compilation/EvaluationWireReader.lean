module

public import Mettapedia.GSLT.Compilation.EvaluationWirePaths
import all Mettapedia.GSLT.Compilation.EvaluationWirePaths
public import Batteries.Tactic.OpenPrivate

/-! # Reading the object at a compiled evaluation port

The wire has separate forms for constructor applications, strings, binding
metadata and encoded lists. Decoding the current root allows an evaluator
to recover its declaration's demanded position before a low-level edit. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern CollType)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open EvaluationMetagraphValues (tag name name_tag)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (cell)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (kind)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (numeral)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wireOption)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (names)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (text)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (sym)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (form)

def readText : Tree → Option String
  | .leaf (false :: bits) => name bits
  | _ => none
def readNum : Tree → Option Nat
  | .leaf (true :: false :: bits) => if name bits = some "z" then some 0 else none
  | .node h [v] => if name h = some "s" then (readNum v).map Nat.succ else none
  | _ => none
def readNames : Tree → Option (List String)
  | .leaf (true :: false :: bits) => if name bits = some "nil" then some [] else none
  | .node h [v,rest] => if name h = some "cell" then do return (← readText v) :: (← readNames rest) else none
  | _ => none
def readOpt : Tree → Option (Option String)
  | .leaf (true :: false :: bits) => if name bits = some "none" then some none else none
  | .node h [v] => if name h = some "some" then (readText v).map some else none
  | _ => none
def readKind : Tree → Option CollType
  | .leaf (true :: false :: bits) => match name bits with
    | some "vec" => some .vec | some "bag" => some .hashBag | some "set" => some .hashSet | _ => none
  | _ => none

mutual
  def readWire : Tree → Option Pattern
    | .node h [v] => match name h with
      | some "bv" => (readNum v).map .bvar
      | some "fv" => (readText v).map .fvar
      | _ => none
    | .node h [a,b] => match name h with
      | some "ap" => do return .apply (←readText a) (←readSpine b)
      | some "lam" => do return .lambda (←readOpt a) (←readWire b)
      | some "sub" => do return .subst (←readWire a) (←readWire b)
      | _ => none
    | .node h [a,b,c] => match name h with
      | some "mlam" => do return .multiLambda (←readNum a) (←readNames b) (←readWire c)
      | some "coll" => do return .collection (←readKind a) (←readSpine b) (←readOpt c)
      | _ => none
    | _ => none
  def readSpine : Tree → Option (List Pattern)
    | .leaf (true :: false :: bits) => if name bits = some "nil" then some [] else none
    | .node h [a,b] => if name h = some "cell" then do return (← readWire a) :: (← readSpine b) else none
    | _ => none
end

private theorem read_num (n : Nat) : readNum (numeral n) = some n := by
  induction n <;> simp_all [numeral,form,sym,readNum]
private theorem read_names (ss : List String) : readNames (names ss) = some ss := by
  induction ss with
  | nil => simp [names,sym,readNames]
  | cons s ss ih =>
    change readNames (cell (text s) (names ss)) = _
    simp [cell,form,text,readNames,readText,ih]
private theorem read_optional (n : Option String) : readOpt (wireOption n) = some n := by
  cases n <;> simp [wireOption,form,sym,text,readOpt,readText]
private theorem read_kind (k : CollType) : readKind (kind k) = some k := by
  cases k <;> simp [kind,readKind,sym]

mutual
  @[simp] theorem wire_roundtrip : ∀ s : Pattern, readWire (wire s) = some s
    | .bvar n => by simp [wire,form,readWire,read_num]
    | .fvar n => by simp [wire,form,readWire,text,readText]
    | .apply c xs => by simp [wire,form,readWire,text,readText,spine_roundtrip xs]
    | .lambda n b => by simp [wire,form,readWire,read_optional,wire_roundtrip b]
    | .multiLambda n ns b => by simp [wire,form,readWire,read_num,read_names,wire_roundtrip b]
    | .subst b v => by simp [wire,form,readWire,wire_roundtrip b,wire_roundtrip v]
    | .collection k xs rest => by simp [wire,form,readWire,read_kind,read_optional,spine_roundtrip xs]
  theorem spine_roundtrip : ∀ xs : List Pattern, readSpine (spine xs) = some xs
    | [] => by simp [spine,readSpine,sym]
    | x::xs => by simp [spine,cell,form,readSpine,wire_roundtrip x,spine_roundtrip xs]
end

theorem wire_injective : Function.Injective wire := fun _ _ h => Option.some.inj (by
  simpa only [wire_roundtrip] using congrArg readWire h)

/-- The path condition is checked on the current wire before any raw edit.
An administrative field can exist in the storage without being a guest operand. -/
def publish (root : Tree) (p : Path) (v : Tree) : Option Tree := do
  let _ ← focus root p
  replace? root (route p) v

theorem publish_exact (s v : Pattern) (p : Path) :
    publish (wire s) p (wire v) = (EvaluationObjectPorts.put s p v).map wire := by
  unfold publish
  rw [focus_exact]
  have present := EvaluationObjectPorts.put_isSome s v p
  cases src : EvaluationObjectPorts.read s p <;> cases put : EvaluationObjectPorts.put s p v <;>
    simp_all [put_route]

end Mettapedia.GSLT.Compilation.EvaluationWirePaths
