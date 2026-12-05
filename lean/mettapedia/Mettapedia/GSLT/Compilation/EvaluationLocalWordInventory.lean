import Mettapedia.GSLT.Compilation.EvaluationLocalWordBeta
import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfTree

/-! # Checking installed field plans and physical root selection

The data being checked are taken from the emitted Transform text. Each
constructor plan occurs once per selected strategy. The root rule may
rename its registers, but it must test the actual function field and
retain the entire application, stack, fuel and history on both branches.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Inventory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Control.LocalStrategy (Item Word)
private abbrev sym := Atom.symbol
private abbrev var_ := Atom.var
private def str (s : String) : Atom := .grounded (.string s)
private def form (tag : String) (xs : List Atom) : Atom := .expression (.symbol tag :: xs)
private def cell (x xs : Atom) := form "cell" [x,xs]
private def tag : Atom → String
  | .expression (.symbol h :: _) => h
  | _ => ""
def ruleName : Atom → Option String
  | .expression (.symbol "rule" :: .symbol label :: _) => some label
  | _ => none

def instruction (mode : String) : Item String String → Atom
  | .root => sym "root"
  | .field key sub => form "visit" [str (sub.getD mode),str key]
  | .guarded guard key sub => form "w-guard" [str (if guard.positive then "when" else "unless"),
      str guard.field,str guard.head, form "visit" [str (sub.getD mode),str key]]

def plan (mode head : String) (w : Word) : Atom :=
  form "w-plan" [str mode,str head,(w.map (instruction mode)).foldr cell (sym "nil")]

def expectedPlans (p : Program) := p.catalogue.flatMap fun (mode,compiled) =>
  compiled.rows.map fun (head,w) => plan mode head w

structure Registers where
  mode : String
  first : String
  second : String
  rest : String
  stack : String
  fuel : String
  history : String
  deriving DecidableEq, Repr

private def Registers.all (r : Registers) := [r.mode,r.first,r.second,r.rest,r.stack,r.fuel,r.history]

/-- The nonempty root instruction. The true branch preserves the redex for
guest contraction, and the negative branch resumes after this root. -/
def rootRule (n : Beta.Names) (r : Registers) : Atom :=
  let term := form "ap" [str n.application,cell (var_ r.first) (cell (var_ r.second) (sym "nil"))]
  let k := [var_ r.stack,var_ r.fuel,var_ r.history]
  let cursor (rest : Atom) := form "w-run" ([var_ r.mode,term,rest] ++ k)
  let yes := form "w-contract" ([var_ r.mode,term] ++ k)
  let subject := var_ (if n.functionLast then r.second else r.first)
  form "rule" [sym "words.try",form "read" [cursor (cell (sym "root") (var_ r.rest))],
    form "make" [form "w-test" [subject,str n.abstraction,str "when",yes,cursor (var_ r.rest)]]]

private def readRegisters : Atom → Option Registers
  | .expression [.symbol "rule",.symbol "words.try",
      .expression [.symbol "read",.expression [.symbol "w-run",.var mode,
        .expression [.symbol "ap",_,.expression [.symbol "cell",.var x,.expression [.symbol "cell",.var y,.symbol "nil"]]],
        .expression [.symbol "cell",.symbol "root",.var rest],.var k,.var f,.var w]],_] =>
    some ⟨mode,x,y,rest,k,f,w⟩
  | _ => none

def acceptsRoot (n : Beta.Names) (row : Atom) : Bool :=
  (readRegisters row).any fun r => decide r.all.Nodup && decide (row = rootRule n r)

theorem acceptsRoot_iff (n : Beta.Names) (row : Atom) :
    acceptsRoot n row = true ↔ ∃ r : Registers, r.all.Nodup ∧ row = rootRule n r := by
  constructor
  · intro yes
    obtain ⟨r,_,ok⟩ := (Option.any_eq_true ..).mp yes
    exact ⟨r,by simpa using ok⟩
  · rintro ⟨r,distinct,rfl⟩
    simp [acceptsRoot,rootRule,readRegisters,form,cell,distinct]

/-- Read which child is tested from the emitted rule's own input and
output register names. An unrelated register cannot denote a field. -/
def testedSlot (row : Atom) : Option Nat := do
  let r ← readRegisters row
  let .expression [_,_,_,.expression [_,.expression [.symbol "w-test",.var x,_,_,_,_]]] := row | none
  if x = r.first then return 0
  if x = r.second then return 1
  none

theorem testedSlot_eq {n : Beta.Names} {row : Atom} (checked : acceptsRoot n row = true) :
    testedSlot row = some (if n.functionLast then 1 else 0) := by
  obtain ⟨r,distinct,rfl⟩ := (acceptsRoot_iff ..).mp checked
  have ne : r.second ≠ r.first := by
    have clean := (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).1
    exact fun eq => clean (by simp [eq])
  cases h : n.functionLast <;> simp [testedSlot,readRegisters,rootRule,h,form,cell,ne]


def inspect (p : Program) (n : Beta.Names) (forms : List Atom) : Bool :=
  decide ((forms.filter (fun a => tag a == "w-plan")).Perm (expectedPlans p)) &&
  decide (forms.filter (fun a => tag a == "w-beta") = [form "w-beta" [str n.application,str n.abstraction]]) &&
  match forms.filter (fun a => ruleName a == some "words.try") with
  | [row] => acceptsRoot n row
  | _ => false

/-- Order among plan facts is immaterial. The occurrence count of each
complete plan and the unique physical root discriminator are checkable. -/
theorem inspect_iff (p : Program) (n : Beta.Names) (forms : List Atom) :
    inspect p n forms = true ↔
      (forms.filter (fun a => tag a == "w-plan")).Perm (expectedPlans p) ∧
      forms.filter (fun a => tag a == "w-beta") = [form "w-beta" [str n.application,str n.abstraction]] ∧
      ∃ (row : Atom) (r : Registers), forms.filter (fun a => ruleName a == some "words.try") = [row] ∧
        r.all.Nodup ∧ row = rootRule n r := by
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  cases rows : forms.filter (fun a => ruleName a == some "words.try") with
  | nil => simp
  | cons hd tl =>
    cases tl with
    | nil => simp [acceptsRoot_iff,and_comm]
    | cons => simp

theorem plan_count {p : Program} {n : Beta.Names} {forms : List Atom} (checked : inspect p n forms = true)
    (mode head : String) (word : Word) :
    (forms.filter (fun a => tag a == "w-plan")).count (plan mode head word) = (expectedPlans p).count (plan mode head word) :=
  ((inspect_iff ..).mp checked).1.count_eq _

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Inventory
