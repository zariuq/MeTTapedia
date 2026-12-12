module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaStoredApplicationHost

/-! # When can a checked mode compare PeTTa heads without running a goal?

In the SWI translator a `cons` pattern of exactly two arguments is a list
view. Other symbol-headed compound patterns consult the function registry;
a callable can produce a constraint goal, not just a structural test.
Using the registry *as observed when the clause was prepared* matters.
This module describes that lookup boundary; it is not a semantics or an
effect-replay mechanism for arbitrary Prolog goals. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaHeadReplayAdmission
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open PeTTaStoredApplication (named dispatch)
open SpaceSemantics (index)

mutual
def asks : Atom → List String
  | .expression xs =>
    (match xs with
      | [.symbol "cons",_,_] => []
      | .symbol h :: _ => [h]
      | _ => []) ++ arguments xs
  | _ => []
def arguments : List Atom → List String
  | [] => []
  | x::xs => asks x ++ arguments xs
end

/-- Every candidate head is covered, including a candidate the passive
matcher would reject. An effectful constraint can precede its own failure.
Deliberately conservative across arities. Bodies do not enter these reads. -/
def reads (atoms : List Atom) (head : String) : List (Nat × String) :=
  (named atoms head).flatMap (fun (i,e) => (arguments e.arguments).map (i,·))

inductive HeadUse where | data | goal
  deriving DecidableEq, Repr
abbrev Recorded := Nat → String → Option HeadUse

/-- `none` is missing coverage or an active head. It is not zero matches,
partial application, or a fault. A different equation mode (e.g. `=%`)
needs its own evidence; this consumer takes only the ordinary `=` catalogue. -/
def checked (recorded : Recorded) (atoms : List Atom) (head : String) (values : List Atom) : Option Eval.Control :=
  if (reads atoms head).all (fun (i,h) => recorded i h == some .data) then some (dispatch atoms head values)
  else none

theorem exact (recorded : Recorded) (atoms : List Atom) (head : String) (values : List Atom)
    (result : Eval.Control) :
    checked recorded atoms head values = some result ↔
      (∀ i h, (i,h) ∈ reads atoms head → recorded i h = some .data) ∧
      Eval.application (index atoms) head values = result := by
  simp [checked,List.all_eq_true,PeTTaStoredApplication.dispatch_exact]

theorem declines (recorded : Recorded) (atoms : List Atom) (head : String) (values : List Atom) :
    checked recorded atoms head values = none ↔
      ∃ i h, (i,h) ∈ reads atoms head ∧ recorded i h ≠ some .data := by
  simp [checked,List.all_eq_true]

theorem unrelated (a b : Recorded) (atoms : List Atom) (head : String) (values : List Atom)
    (agree : ∀ i h, (i,h) ∈ reads atoms head → a i h=b i h) :
    checked a atoms head values = checked b atoms head values := by
  have eq : (reads atoms head).all (fun x => a x.1 x.2 == some .data) =
      (reads atoms head).all (fun x => b x.1 x.2 == some .data) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,beq_iff_eq]
    exact forall_congr' (fun x => forall_congr' (fun mem => by rw [agree _ _ mem]))
  simp only [checked,eq]

def f (xs : List Atom) := Atom.expression (.symbol "f" :: xs)
def a (b : List Atom) := Atom.expression (.symbol "p" :: b)
def rule (l r : Atom) := Atom.expression [.symbol "=",l,r]

/-- Same raw head, same arguments, different translation observations. Calling
a new zero-argument `p` on the RHS is not the reason for the decline. -/
theorem callable_control :
    let atoms := [rule (f [a []]) (.symbol "yes"),rule (f [.symbol "cooked"]) (.symbol "also")]
    reads atoms "f" = [(0,"p")] ∧
    (checked (fun _ _ => some .data) atoms "f" [.symbol "cooked"]).map ConfigurationEncoding.controlData =
      some (ConfigurationEncoding.controlData (.sequence [.evaluate [] (.symbol "also")] [])) ∧
    (checked (fun _ _ => some .goal) atoms "f" [.symbol "cooked"]).isNone = true ∧
    (checked (fun _ _ => none) atoms "f" [.symbol "cooked"]).isNone = true := by decide +kernel

theorem cons_control :
    asks (.expression [.symbol "cons",.var "x",.var "xs"]) = [] ∧
    asks (.expression [.symbol "cons",a [],.var "xs"]) = ["p"] ∧
    asks (.expression [.symbol "cons",.var "x"]) = ["cons"] ∧
    reads [rule (f [.var "x"]) (a [])] "f" = [] := by decide +kernel

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaHeadReplayAdmission
