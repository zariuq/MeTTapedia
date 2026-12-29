module

public import Mettapedia.GSLT.Compilation.AnswerSearch.PeTTaExecution
public import Mettapedia.GSLT.Compilation.AnswerSearch.Multiplicity

/-!
# Small PeTTa as eleven ordinary PeTTa equations

The domain consists of the ten constructors of the small value language.
The written order puts the true rule before the other-value rule, and the
left projection before the right. Swapping the two arms is a change to the
definition, leaving the matcher, caller and answer observation unchanged.

This is an instance on abstract syntax. The conditional accepts every
non-true value in its else rule. The Boolean-only reading has a different
premise. Neither a source parser nor an operational run is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.SmallPeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst matchAtom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program Equation)
open Eval (Control clauses)
open CompletedEquations
open PeTTaExecution

inductive Term where
  | yes
  | no
  | red
  | blue
  | cond (test left right : Term)
  | either (left right : Term)
  | none
  | loop
  | quote (a : Term)
  | eval (a : Term)
  deriving DecidableEq, Repr

def ask (q : Term) : Clause Term Term :=
  .use q .give

def guardYes (test chosen : Term) : Clause Term Term :=
  .use test fun v => if v = .yes then ask chosen else .fail

def guardOther (test chosen : Term) : Clause Term Term :=
  .use test fun v => if v = .yes then .fail else ask chosen

def valueWhen (condition : Term → Term → Term → Clause Term Term) : Definition Term Term
  | .yes => .give .yes
  | .no => .give .no
  | .red => .give .red
  | .blue => .give .blue
  | .cond c a b => condition c a b
  | .either a b => .alt (ask a) (ask b)
  | .none => .fail
  | .loop => ask .loop
  | .quote a => .give a
  | .eval a => .use a ask

def value (swap : Bool) : Definition Term Term :=
  valueWhen fun c a b =>
    .alt (guardYes c (if swap then b else a)) (guardOther c (if swap then a else b))

theorem positiveWhen {conditional : Term → Term → Term → Clause Term Term}
    (branches : ∀ c a b, Positive (conditional c a b)) (q : Term) :
    Positive (valueWhen conditional q) := by
  have pos (q : Term) : Positive (ask q) := .use (fun _ => .give)
  cases q with
  | yes | no | red | blue | quote => exact .give
  | none => exact .fail
  | loop => exact pos _
  | either => exact .alt (pos _) (pos _)
  | eval => exact .use pos
  | cond c a b => exact branches c a b

theorem positive (swap : Bool) (q : Term) : Positive (value swap q) := by
  unfold value
  apply positiveWhen
  intro c a b
  apply Positive.alt
  · refine .use fun v => ?_
    split
    · exact .use (fun _ => .give)
    · exact .fail
  · refine .use fun v => ?_
    split
    · exact .fail
    · exact .use (fun _ => .give)

/-- Distinguish the data of the object language from the control words of
the host. In particular the syntax of an unexecuted call is just data. -/
def encode : Term → Atom
  | .yes => Effects.boolean true
  | .no => Effects.boolean false
  | .red => .symbol "red"
  | .blue => .symbol "blue"
  | .cond c a b => .expression [.symbol "If", encode c, encode a, encode b]
  | .either a b => .expression [.symbol "Either", encode a, encode b]
  | .none => .symbol "none"
  | .loop => .symbol "loop"
  | .quote a => .expression [.symbol "Quote", encode a]
  | .eval a => .expression [.symbol "Eval", encode a]

theorem encode_injective : Function.Injective encode := by
  intro t
  induction t <;> intro u h <;> cases u <;>
    simp [encode, Effects.boolean] at h ⊢
  all_goals aesop

def layout : Layout Term Term where
  head := fun _ => "value"
  inputs := fun q => [encode q]
  encode := encode

def invoke (arg : Atom) : Atom := .expression [.symbol "value", arg]

def receive (arg : Atom) : Atom :=
  .expression [.symbol "let", .var "v", invoke arg, .var "v"]

def stop : Atom := .expression [.symbol "empty"]

def branch (yes no : Atom) : Atom :=
  .expression [.symbol "if", invoke (.var "c"), yes, no]

def row (pattern body : Atom) : Equation := ⟨"value", [pattern], body⟩

def yesBody (swap : Bool) :=
  branch (receive (.var (if swap then "b" else "a"))) stop

def otherBody (swap : Bool) :=
  branch stop (receive (.var (if swap then "a" else "b")))

def programWith (conditions : List Atom) : Program where
  declarations := []
  equations :=
    [row (encode .yes) (.expression [.symbol "quote", encode .yes]),
     row (encode .no) (.expression [.symbol "quote", encode .no]),
     row (encode .red) (encode .red),
     row (encode .blue) (encode .blue)] ++
    conditions.map (row (.expression [.symbol "If", .var "c", .var "a", .var "b"])) ++
    [row (.expression [.symbol "Either", .var "a", .var "b"]) (receive (.var "a")),
     row (.expression [.symbol "Either", .var "a", .var "b"]) (receive (.var "b")),
     row (encode .loop) (receive (encode .loop)),
     row (.expression [.symbol "Quote", .var "a"]) (.var "a"),
     row (.expression [.symbol "Eval", .var "a"])
       (.expression [.symbol "let", .var "t", invoke (.var "a"), receive (.var "t")])]

def program (swap : Bool) : Program :=
  programWith [yesBody swap, otherBody swap]

/-- The selected occurrences are computed by the ordinary PeTTa matcher.
The right side describes the instantiated alternatives. -/
theorem selected_rows (conditions : List Atom) (q : Term) :
    layout.rows (programWith conditions) q =
      match q with
      | .yes => [.evaluate [] (.expression [.symbol "quote", encode .yes])]
      | .no => [.evaluate [] (.expression [.symbol "quote", encode .no])]
      | .red => [.evaluate [] (encode .red)]
      | .blue => [.evaluate [] (encode .blue)]
      | .cond c a b =>
        let env := [("b", encode b), ("a", encode a), ("c", encode c)]
        conditions.map (.evaluate env)
      | .either a b =>
        let env := [("b", encode b), ("a", encode a)]
        [.evaluate env (receive (.var "a")), .evaluate env (receive (.var "b"))]
      | .none => []
      | .loop => [.evaluate [] (receive (encode .loop))]
      | .quote a => [.evaluate [("a", encode a)] (.var "a")]
      | .eval a => [.evaluate [("a", encode a)]
          (.expression [.symbol "let", .var "t", invoke (.var "a"), receive (.var "t")])] := by
  cases q <;>
    simp [Layout.rows, layout, programWith, row, clauses, encode, Effects.boolean,
      List.filterMap_map, List.filterMap_none,
      SpaceSemantics.matchValue.matchValues, SpaceSemantics.matchValue,
      matchAtom, Subst.lookup, List.find?]

theorem arityWith (conditions : List Atom) (q : Term) :
    OrdinaryCall (programWith conditions) (layout.head q) (layout.inputs q) :=
  ⟨rfl, rfl, rfl, List.mem_cons_self⟩

theorem arity (swap : Bool) (q : Term) :
    OrdinaryCall (program swap) (layout.head q) (layout.inputs q) :=
  arityWith _ _

theorem invoke_var {conditions : List Atom} {q : Term} {env : Subst} {x : String}
    (found : env.lookup x = some (encode q)) :
    Body layout (programWith conditions) (.call q) env (invoke (.var x)) :=
  .call ⟨arityWith conditions q, rfl, .cons (.bound x (encode q) found) (.nil _)⟩

theorem receive_correct {conditions : List Atom} {q : Term} {env : Subst} {operand : Atom}
    (found : Body layout (programWith conditions) (.call q) env (invoke operand))
    (fresh : env.lookup "v" = none) :
    Body layout (programWith conditions) (translate (ask q)) env (receive operand) :=
  .bind fresh found fun _ => .bound rfl

private theorem yes_correct (swap : Bool) (c a b : Term) :
    Body layout (program swap) (translate (guardYes c (if swap then b else a)))
      [("b", encode b), ("a", encode a), ("c", encode c)] (yesBody swap) := by
  refine .branch (invoke_var rfl) (fun v => ?_)
  cases v with
  | yes =>
    cases swap <;> exact receive_correct (invoke_var rfl) rfl
  | _ => exact .empty

private theorem other_correct (swap : Bool) (c a b : Term) :
    Body layout (program swap) (translate (guardOther c (if swap then a else b)))
      [("b", encode b), ("a", encode a), ("c", encode c)] (otherBody swap) := by
  refine .branch (invoke_var rfl) (fun v => ?_)
  cases v with
  | yes => exact .empty
  | _ => cases swap <;> exact receive_correct (invoke_var rfl) rfl

theorem implements_with (conditions : List Atom) (conditional : Term → Term → Term → Clause Term Term)
    (arm : ∀ c a b, Selection layout (programWith conditions) (translate (conditional c a b))
      (conditions.map (.evaluate [("b", encode b), ("a", encode a), ("c", encode c)]))) :
    Implements layout (programWith conditions) (compile (valueWhen conditional)) := by
  refine ⟨arityWith conditions, fun q => ?_⟩
  rw [selected_rows]
  cases q with
  | yes | no => exact .one (.quote rfl)
  | red | blue => exact .one (.literal rfl)
  | none => exact .none
  | cond c a b => exact arm c a b
  | either a b =>
    exact .join (left := [_]) (right := [_])
      (.one (receive_correct (invoke_var rfl) rfl))
      (.one (receive_correct (invoke_var rfl) rfl))
  | loop =>
    have callLoop : Body layout (programWith conditions) (.call Term.loop) [] (invoke (encode .loop)) :=
      .call ⟨arityWith conditions _, rfl, .cons (.symbol "loop") (.nil _)⟩
    exact .one (receive_correct callLoop rfl)
  | quote a => exact .one (.bound rfl)
  | eval a => exact .one (.bind rfl (invoke_var rfl) fun _ => receive_correct (invoke_var rfl) rfl)

theorem implements (swap : Bool) : Implements layout (program swap) (compile (value swap)) := by
  apply implements_with [yesBody swap, otherBody swap] (fun c a b =>
    .alt (guardYes c (if swap then b else a)) (guardOther c (if swap then a else b)))
  intro c a b
  exact .join (left := [_]) (right := [_]) (.one (yes_correct swap c a b))
    (.one (other_correct swap c a b))

/-- Every value and every occurrence, from any initial world. -/
theorem bag_iff (swap : Bool) (q : Term) (w z : World) (m : Multiset Term) :
    ReturnsBag layout (program swap) q w m z ↔ (value swap).Ends .written q m ∧ w = z :=
  compiled_bag_iff (implements swap) encode_injective m

theorem count (swap : Bool) {q : Term} {w z : World} {m : Multiset Term}
    (run : ReturnsBag layout (program swap) q w m z) (v : Term) :
    Finite {t // Derives (value swap) (value swap q) v t} ∧
      m.count v = Nat.card {t // Derives (value swap) (value swap q) v t} := by
  exact count_derivations (positive swap) (((implements swap).bag_iff encode_injective m).mp run).1 v

end Mettapedia.GSLT.Compilation.AnswerSearch.SmallPeTTa
