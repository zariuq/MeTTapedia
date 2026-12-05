import Mettapedia.GSLT.Compilation.EvaluationObjectPorts
import Mettapedia.GSLT.Compilation.EvaluationOperandPaths

/-! # Operand paths through the native GSLT object representation

The printed application row is (ap NAME ARGS); each argument cell has
a head value and a tail list. Its public term ports exclude the constructor.
A legal guest position therefore crosses the list field, its preceding
tails, and its head value for each selected operand. The opportunity to
read a raw field does not confer guest evaluation permission at that field.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern CollType)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open EvaluationMetagraphValues (tag)
open KolmogorovComplexity (BinString)

private def sym (s : String) : Tree := .leaf (true :: false :: tag s)
private def text (s : String) : Tree := .leaf (false :: tag s)
private def form (s : String) (fields : List Tree) : Tree := .node (tag s) fields
private def cell (a rest : Tree) := form "cell" [a,rest]
private def names (ss : List String) := ss.foldr (fun s rest => cell (text s) rest) (sym "nil")
private def wireOption : Option String → Tree
  | none => sym "none"
  | some s => form "some" [text s]
private def numeral : Nat → Tree
  | 0 => sym "z"
  | n+1 => form "s" [numeral n]
private def kind : CollType → Tree
  | .vec => sym "vec" | .hashBag => sym "bag" | .hashSet => sym "set"

mutual
  def wire : Pattern → Tree
    | .apply c xs => form "ap" [text c,spine xs]
    | .fvar n => form "fv" [text n]
    | .bvar i => form "bv" [numeral i]
    | .lambda n b => form "lam" [wireOption n,wire b]
    | .multiLambda k ns b => form "mlam" [numeral k,names ns,wire b]
    | .subst b v => form "sub" [wire b,wire v]
    | .collection k xs rest => form "coll" [kind k,spine xs,wireOption rest]
  def spine : List Pattern → Tree
    | [] => sym "nil"
    | x::xs => cell (wire x) (spine xs)
end

def itemPort : Nat → Path
  | 0 => [0]
  | i+1 => 1 :: itemPort i

def route : Path → Path
  | [] => []
  | i::ps => 1 :: itemPort i ++ route ps

/-- See whether it is safe to enter the argument list. For example, the
second field of a lambda or collection has a different interpretation. -/
private def args? : Tree → Option Tree
  | .node h [_,xs] => if h = tag "ap" then some xs else none
  | _ => none

private def item? (xs : Tree) (i : Nat) : Option Tree :=
  match xs,i with
  | .node h [a,_],0 => if h = tag "cell" then some a else none
  | .node h [_,b],i+1 => if h = tag "cell" then item? b i else none
  | _,_ => none

def focus (t : Tree) : Path → Option Tree
  | [] => some t
  | i::ps => do
    let xs ← args? t
    let child ← item? xs i
    focus child ps

private theorem tag_inj : Function.Injective tag := fun a b eq =>
  Option.some.inj (by simpa only [EvaluationMetagraphValues.name_tag] using congrArg EvaluationMetagraphValues.name eq)

private theorem list_cell (xs : List Pattern) (i : Nat) : item? (spine xs) i = xs[i]?.map wire := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => simp [spine,cell,form,item?]
    | succ i => simpa [spine,cell,form,item?] using ih i

theorem focus_exact (s : Pattern) (p : Path) : focus (wire s) p = (EvaluationObjectPorts.read s p).map wire := by
  induction p generalizing s with
  | nil => rfl
  | cons i ps ih =>
    cases s <;> simp only [wire,focus,form,args?,tag_inj.eq_iff,EvaluationObjectPorts.read]
    case apply c xs =>
      simp only [ite_true,Option.bind_eq_bind,Option.bind_some,list_cell]
      cases xs[i]? with | none => rfl | some a => exact ih a
    all_goals rfl

private theorem read_spine (xs : List Pattern) (i : Nat) (tail : Path) :
    part? (spine xs) (itemPort i ++ tail) = xs[i]?.bind (fun x => part? (wire x) tail) := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih => cases i with | zero => rfl | succ i => exact ih i

theorem read_route {s : Pattern} {p : Path} {v : Pattern} (legal : EvaluationObjectPorts.read s p = some v) :
    part? (wire s) (route p) = some (wire v) := by
  induction p generalizing s with
  | nil => obtain rfl := Option.some.inj legal; rfl
  | cons i ps ih =>
    cases s <;> try contradiction
    case apply c xs =>
      obtain ⟨a,at_,next⟩ := Option.bind_eq_some_iff.mp legal
      change part? (spine xs) (itemPort i ++ route ps) = _
      rw [read_spine,at_]
      exact ih next

private theorem put_spine (xs : List Pattern) (i : Nat) {a b : Pattern} (at_ : xs[i]? = some a)
    (tail : Path) (v : Tree) (put : replace? (wire a) tail v = some (wire b)) :
    replace? (spine xs) (itemPort i ++ tail) v = some (spine (xs.set i b)) := by
  induction xs generalizing i with
  | nil => simp at at_
  | cons x xs ih =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj at_
      simp [spine,itemPort,cell,form,replace?,put]
    | succ i =>
      have rec_ := ih i (by simpa using at_)
      simp only [spine,itemPort,List.cons_append,cell,form,replace?,List.getElem?_cons_succ,List.getElem?_cons_zero,
        Option.bind_eq_bind,Option.bind_some,rec_,List.set_cons_succ,List.set_cons_zero,Option.pure_def]

theorem put_route {s t : Pattern} (v : Pattern) {p : Path} (legal : EvaluationObjectPorts.put s p v = some t) :
    replace? (wire s) (route p) (wire v) = some (wire t) := by
  induction p generalizing s t with
  | nil => obtain rfl := Option.some.inj legal; rfl
  | cons i ps ih =>
    cases s <;> try contradiction
    case apply c xs =>
      cases at_ : xs[i]? with
      | none => simp [EvaluationObjectPorts.put,at_] at legal
      | some a =>
        cases next : EvaluationObjectPorts.put a ps v with
        | none => simp [EvaluationObjectPorts.put,at_,next] at legal
        | some b =>
          obtain rfl : Pattern.apply c (xs.set i b) = t := by simpa [EvaluationObjectPorts.put,at_,next] using legal
          have put := put_spine xs i at_ (route ps) (wire v) (ih next)
          change (do let z ← replace? (spine xs) (itemPort i ++ route ps) (wire v); return form "ap" [text c,z]) = _
          rw [put]
          rfl

end Mettapedia.GSLT.Compilation.EvaluationWirePaths
